import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart058
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart059

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3NonCoprimeMass

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_prime_fibre_card_le {N : ℕ} {δ s : ℝ} {c : Omega3CofactorIndex}
    (he : 0 < omega3CofactorValue c) :
    ((omega3CofactorPrimeFibreLE N δ s c).card : ℝ) ≤
      (N : ℝ) / omega3CofactorValue c := by
  have hsub : omega3CofactorPrimeFibreLE N δ s c ⊆
      Icc 1 (N / omega3CofactorValue c) := by
    intro p hp
    obtain ⟨_, hprime, _, _, hsize⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hprime.one_lt.le,
      (Nat.le_div_iff_mul_le he).mpr (by simpa only [mul_comm] using hsize)⟩
  have hcard : (omega3CofactorPrimeFibreLE N δ s c).card ≤
      N / omega3CofactorValue c := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (show ((omega3CofactorPrimeFibreLE N δ s c).card : ℝ) ≤
      (N / omega3CofactorValue c : ℕ) by exact_mod_cast hcard).trans (Nat.cast_div_le ..)

theorem omega3_non_coprime_mass_le {i N q : ℕ} {δ s t Y C : ℝ}
    (W : Fin i → Finset ℕ) (hY : 0 < Y) (hC : 0 ≤ C)
    (hq : 0 < q) (hqN : q ≤ N)
    (hgeom : ∀ c ∈ omega3CofactorLabels N δ s t W,
      0 < omega3CofactorValue c ∧ omega3CofactorValue c ≤ N ∧
      ∀ p : ℕ, p.Prime → p ∣ omega3CofactorValue c → Y ≤ p)
    (hfibre : ∀ e : ℕ,
      (∑ c ∈ (omega3CofactorLabels N δ s t W).filter
          (fun c => omega3CofactorValue c = e), (convolutionCoeff W c.1 : ℝ)) ≤ C) :
    (∑ c ∈ (omega3CofactorLabels N δ s t W).filter
        (fun c => ¬ (omega3CofactorValue c).Coprime q),
      (convolutionCoeff W c.1 : ℝ) * (omega3CofactorPrimeFibreLE N δ s c).card) ≤
      C * N * ((1 + log N) * log N / (Y * log 2)) := by
  let L := omega3CofactorLabels N δ s t W
  let E := L.image omega3CofactorValue
  have hE : ∀ e ∈ E, 0 < e ∧ e ≤ N := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact ⟨(hgeom c hc).1, (hgeom c hc).2.1⟩
  have hrough : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ e → Y ≤ p := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp he
    exact (hgeom c hc).2.2
  have hinner (e : ℕ) (he : e ∈ E) :
      (∑ c ∈ L.filter (fun c => omega3CofactorValue c = e),
        (convolutionCoeff W c.1 : ℝ) *
          (if ¬ (omega3CofactorValue c).Coprime q then
            ((omega3CofactorPrimeFibreLE N δ s c).card : ℝ) else 0)) ≤
        if ¬ e.Coprime q then C * N * (1 / (e : ℝ)) else 0 := by
    by_cases hbad : ¬ e.Coprime q
    · rw [ite_eq_left hbad]
      calc
        _ ≤ ∑ c ∈ L.filter (fun c => omega3CofactorValue c = e),
            (convolutionCoeff W c.1 : ℝ) * ((N : ℝ) / e) := by
          apply sum_le_sum
          intro c hc
          obtain ⟨hc, hce⟩ := mem_filter.mp hc
          rw [hce, ite_eq_left hbad]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          simpa only [hce] using omega3_prime_fibre_card_le (hgeom c hc).1
        _ = (∑ c ∈ L.filter (fun c => omega3CofactorValue c = e),
            (convolutionCoeff W c.1 : ℝ)) * ((N : ℝ) / e) := (sum_mul ..).symm
        _ ≤ C * ((N : ℝ) / e) :=
          mul_le_mul_of_nonneg_right (hfibre e) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hbad]
      apply le_of_eq
      apply sum_eq_zero
      intro c hc
      rw [(mem_filter.mp hc).2, ite_eq_right hbad, mul_zero]
  calc
    _ = ∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) *
        (if ¬ (omega3CofactorValue c).Coprime q then
          ((omega3CofactorPrimeFibreLE N δ s c).card : ℝ) else 0) := by
      rw [sum_filter]
      simp only [mul_ite, mul_zero, L]
    _ = ∑ e ∈ E, ∑ c ∈ L.filter (fun c => omega3CofactorValue c = e),
        (convolutionCoeff W c.1 : ℝ) *
          (if ¬ (omega3CofactorValue c).Coprime q then
            ((omega3CofactorPrimeFibreLE N δ s c).card : ℝ) else 0) :=
      omega3_cofactor_label_fibres N δ s t W _
    _ ≤ ∑ e ∈ E, if ¬ e.Coprime q then C * N * (1 / (e : ℝ)) else 0 :=
      sum_le_sum hinner
    _ = C * N * ∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ) := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro e _
      split_ifs <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (omega3_rough_non_coprime_reciprocal_le N q E hY hq hqN hE hrough)
      (mul_nonneg hC (Nat.cast_nonneg _))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3NonCoprimeEuler

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_sieve_euler_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ z : ℝ, z ≤ N →
      (∑ q ∈ (ordinarySievePrimeProduct N z).divisors,
        (3 : ℝ) ^ q.primeFactors.card / Nat.totient q) ≤ C * log N ^ 3 := by
  obtain ⟨C, hC⟩ :=
    MathlibNt.SieveTheory.SelbergUpperBound.divisor_sum_bound_squarefree 3 (by norm_num)
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro N hN z hz
  have hP := ordinarySievePrimeProduct_pos N z
  have hbound := hC (ordinarySievePrimeProduct N z) N hP
    (ordinarySievePrimeProduct_squarefree N z) (by
      intro p hp hpd
      have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpd, hP.ne'⟩
      rw [ordinarySievePrimeProduct, Nat.primeFactors_prod
        (fun _r hr => (mem_primeWindow.mp hr).1)] at hmem
      exact_mod_cast (mem_primeWindow.mp hmem).2.2.2.le.trans hz) hN
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at hbound
  exact hbound.trans
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith))
      (pow_nonneg (log_natCast_nonneg N) 3))

theorem omega3_non_coprime_euler_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 3 ≤ N →
      ∀ (i : ℕ) (δ s t z Y B : ℝ) (W : Fin i → Finset ℕ) (M : Finset ℕ),
      z ≤ N → 0 < Y → 0 ≤ B →
      M ⊆ (ordinarySievePrimeProduct N z).divisors →
      (∀ q ∈ M, q ≤ N) →
      (∀ c ∈ omega3CofactorLabels N δ s t W,
        0 < omega3CofactorValue c ∧ omega3CofactorValue c ≤ N ∧
        ∀ p : ℕ, p.Prime → p ∣ omega3CofactorValue c → Y ≤ p) →
      (∀ e : ℕ, (∑ c ∈ (omega3CofactorLabels N δ s t W).filter
        (fun c => omega3CofactorValue c = e), (convolutionCoeff W c.1 : ℝ)) ≤ B) →
      (∑ q ∈ M, ((3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
        ∑ c ∈ (omega3CofactorLabels N δ s t W).filter
          (fun c => ¬ (omega3CofactorValue c).Coprime q),
          (convolutionCoeff W c.1 : ℝ) * (omega3CofactorPrimeFibreLE N δ s c).card) ≤
        C * B * N * ((1 + log N) * log N ^ 4 / (Y * log 2)) := by
  obtain ⟨C, hC, hmass⟩ := omega3_sieve_euler_mass
  refine ⟨C, hC, ?_⟩
  intro N hN i δ s t z Y B W M hz hY hB hM hqN hgeom hfibre
  have hnonneg : 0 ≤ B * N * ((1 + log N) * log N / (Y * log 2)) := by
    have := log_natCast_nonneg N
    positivity
  calc
    _ ≤ ∑ q ∈ M, ((3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
        (B * N * ((1 + log N) * log N / (Y * log 2))) := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact omega3_non_coprime_mass_le W hY hB
        (Nat.pos_of_mem_divisors (hM hq)) (hqN q hq) hgeom hfibre
    _ = (∑ q ∈ M, (3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
        (B * N * ((1 + log N) * log N / (Y * log 2))) := (sum_mul ..).symm
    _ ≤ (C * log N ^ 3) *
        (B * N * ((1 + log N) * log N / (Y * log 2))) := by
      apply mul_le_mul_of_nonneg_right _ hnonneg
      exact (sum_le_sum_of_subset_of_nonneg hM (fun q _ _ => by positivity)).trans
        (hmass N hN z hz)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3NonCoprimeRelative

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem omega3_absolute_power_log_relative (k m : ℕ) {δ ε C ρ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε)
    (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        C * N * log N ^ m / (N : ℝ) ^ ρ ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨c, hc, T1, hT1⟩ := wu_boxTheta_lower k hδ hδhi
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget (m + (5 * k + 2))
      (show 0 < C / (ε * c) by positivity) hρ)
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN i Δ V hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have htheta := hT1 N hN1 i hb.1 Δ hb.2.1 hb.2.2.1 V hb.2.2.2.2.1 hb.2.2.2.2.2
  calc
    _ ≤ C * N * log N ^ m /
        ((C / (ε * c)) * log N ^ (m + (5 * k + 2))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (hT2 N hN2)
    _ = ε * (c * (N : ℝ) / log N ^ (5 * k + 2)) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

theorem omega3_non_coprime_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      ∀ z : ℝ, z ≤ N → ∀ M : Finset ℕ,
      M ⊆ (ordinarySievePrimeProduct N z).divisors → (∀ q ∈ M, q ≤ N) →
      let W := convolutionWuWindows N Δ V
      (∑ q ∈ M, ((3 : ℝ) ^ q.primeFactors.card / Nat.totient q) *
        ∑ c ∈ (omega3CofactorLabels N δ s t W).filter
          (fun c => ¬ (omega3CofactorValue c).Coprime q),
          (convolutionCoeff W c.1 : ℝ) * (omega3CofactorPrimeFibreLE N δ s c).card) ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  let η := wuLocalExponent k δ / 10
  let B := (max 1 (1 / η)) ^ (k + 2)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hB : 0 < B := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  obtain ⟨C, hC, hbound⟩ := omega3_non_coprime_euler_bound
  obtain ⟨T1, hT14, hT1⟩ := omega3_cofactor_labels_geometry k hδ hδhi
  obtain ⟨T2, _, hT2⟩ := omega3_cofactor_labels_fibre_uniform k hδ hδhi
  obtain ⟨T3, _, hT3⟩ := omega3_absolute_power_log_relative k 5 hδ hδhi hε
    (show 0 < 2 * C * B / log 2 by positivity) hη
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max T1 (max T2 (max T3 T4)), hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht z hz M hM hqN
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_left T3 _).trans
    ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN))
  have hN4 := (le_max_right T3 _).trans
    ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN))
  have hN4' : 4 ≤ N := hT14.trans hN1
  have hlog1 := hT4 N hN4
  have hY : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by positivity) _
  have hgeom := hT1 N hN1 i Δ V hb s t hs hst ht
  have hfibre := hT2 N hN2 i Δ V hb s t hs hst ht
  have h := hbound N (by omega) i δ s t z ((N : ℝ) ^ η) B
    (convolutionWuWindows N Δ V) M hz hY hB.le hM hqN
    (fun c hc => ⟨(hgeom c hc).1, (hgeom c hc).2.2.1, (hgeom c hc).2.2.2.2⟩)
    hfibre
  dsimp only
  calc
    _ ≤ C * B * N * ((1 + log N) * log N ^ 4 / ((N : ℝ) ^ η * log 2)) := h
    _ ≤ C * B * N * ((2 * log N) * log N ^ 4 / ((N : ℝ) ^ η * log 2)) := by
      gcongr
      linarith
    _ = (2 * C * B / log 2) * N * log N ^ 5 / (N : ℝ) ^ η := by ring
    _ ≤ _ := hT3 N hN3 i Δ V hb

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3R2Source

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_sieve_R2_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        let Q := (N : ℝ) ^ (1 / 2 - δ)
        omega3SieveR2 N (⌊Q⌋₊ + 1) δ s t (sqrt Q) W ≤ ε * boxTheta N Q W := by
  obtain ⟨T, hT4, hT⟩ := omega3_non_coprime_relative k hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN4 := hT4.trans hN
  have hg := omega3_source_sieve_geometry (show 2 ≤ N by omega) hδ hδhi
  have hm : ∀ q ∈ omega3SieveModuli N (⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊ + 1)
      (sqrt ((N : ℝ) ^ (1 / 2 - δ))), q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hg.2.2.2.2.2.2.1
    omega
  exact hT N hN i Δ V hb s t hs hst ht _ hg.2.2.2.1 _
    (filter_subset _ _) hm

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XErrorBudget

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem omega3_repeated_scalar_budget {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((N : ℝ) / (N : ℝ) ^ η) * (1 + log N) ^ 3 ≤ ε * ((N : ℝ) / log N) := by
  have hlarge : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [box_eventually_log_power_budget 4
    (show 0 < 8 / ε by positivity) hη, hlarge, eventually_ge_atTop 1] with N hb hl hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < log (N : ℝ) := by linarith
  have hcube : (1 + log (N : ℝ)) ^ 3 ≤ 8 * log N ^ 3 := by
    calc
      _ ≤ (2 * log (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = _ := by ring
  calc
    _ ≤ ((N : ℝ) / (N : ℝ) ^ η) * (8 * log N ^ 3) :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    _ ≤ ((N : ℝ) / ((8 / ε) * log N ^ 4)) * (8 * log N ^ 3) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hNr.le (by positivity) hb) (by positivity)
    _ = _ := by field_simp

theorem omega3_repeated_weighted_floor_le {i N : ℕ}
    (W : Fin i → Finset ℕ) (S : ℕ → Finset (ℕ × ℕ × ℕ))
    {Y : ℝ} (hY : 0 < Y)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hS : ∀ d ∈ boxConvolutionSupport W, ∀ a ∈ S d,
      a.1 ∈ Icc 1 N ∧ a.2.1 ∈ Icc 1 N ∧ a.2.2 ∈ Icc 1 N)
    (hlow : ∀ d ∈ boxConvolutionSupport W, ∀ a ∈ S d, Y ≤ (a.1 : ℝ)) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ a ∈ S d, (⌊((N : ℝ) / ((d : ℝ) * a.1 * a.2.1 * a.2.2)) / a.1⌋₊ : ℝ)) ≤
        (((N : ℝ) / Y) * (1 + log N) ^ 3) * boxConvolutionReciprocalMass W := by
  unfold boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hdS
  calc
    _ ≤ (convolutionCoeff W d : ℝ) *
        (((N : ℝ) / ((d : ℝ) * Y)) * (1 + log N) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (omega3_triple_repeated_floor_le N d (S d) (hd d hdS) hY
          (hS d hdS) (hlow d hdS)) (Nat.cast_nonneg _)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XSource

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem omega3XPrimes_mem_Icc {N d : ℕ} {δ s t : ℝ} {a : ℕ × ℕ × ℕ}
    (ha : a ∈ omega3XPrimes N δ s t d) :
    a.1 ∈ Icc 1 N ∧ a.2.1 ∈ Icc 1 N ∧ a.2.2 ∈ Icc 1 N := by
  rcases a with ⟨p1, p2, p3⟩
  obtain ⟨h2, h1, h3N, h3, h23, _⟩ := mem_omega3XPrimes.mp ha
  have h12 : p1 < p2 := by exact_mod_cast (mem_primeWindow.mp h1).2.2.2
  exact ⟨mem_Icc.mpr ⟨(mem_primeWindow.mp h1).1.pos, (h12.le.trans h23.le).trans h3N⟩,
    mem_Icc.mpr ⟨(mem_primeWindow.mp h2).1.pos, h23.le.trans h3N⟩,
    mem_Icc.mpr ⟨h3.pos, h3N⟩⟩

theorem omega3XRepeatedMajorant_source_le {i k N : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    omega3XRepeatedMajorant N δ s t (convolutionWuWindows N Δ V) ≤
      (((N : ℝ) / (N : ℝ) ^ (wuLocalExponent k δ / 10)) * (1 + log N) ^ 3) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold omega3XRepeatedMajorant omega3XScale
  apply omega3_repeated_weighted_floor_le _ _ (rpow_pos_of_pos hNr _)
  · intro d hd
    exact (omega3_source_support_le_Q hN hδ hδhi hb hd).1
  · intro d _ a ha
    exact omega3XPrimes_mem_Icc ha
  · intro d hd a ha
    rcases a with ⟨p1, p2, p3⟩
    have h1 := (mem_omega3XPrimes.mp ha).2.1
    exact (wu_buchstab_prime_window_bounds hN hδ hδhi hb hs hst ht hd).2.2.2.1.trans
      (mem_primeWindow.mp h1).2.2.1

theorem omega3XRepeatedMajorant_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        omega3XRepeatedMajorant N δ s t (convolutionWuWindows N Δ V) ≤
          ε * ((N : ℝ) / log N) *
            boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  have hη : 0 < wuLocalExponent k δ / 10 := by
    have := wuLocalExponent_pos k hδ hδhi
    positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (omega3_repeated_scalar_budget hη hε)
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hsource := omega3XRepeatedMajorant_source_le
    (show 2 ≤ N by omega) hδ hδhi hb hs hst ht
  have hmass : 0 ≤ boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  exact hsource.trans
    (mul_le_mul_of_nonneg_right (hT N ((le_max_right _ _).trans hN)) hmass)

theorem omega3SieveX_le_rough_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
        let W := convolutionWuWindows N Δ V
        omega3SieveX N δ s t W ≤ omega3XRoughMajorant N δ s t W +
          ε * ((N : ℝ) / log N) * boxConvolutionReciprocalMass W := by
  obtain ⟨T, hT4, hT⟩ := omega3XRepeatedMajorant_relative k hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  have hN4 := hT4.trans hN
  exact (omega3SieveX_le_rough_add_repeated N δ s t (convolutionWuWindows N Δ V)
    fun d hd => (omega3_source_support_le_Q (show 2 ≤ N by omega) hδ hδhi hb hd).1).trans
      (add_le_add le_rfl (hT N hN i Δ V hb s t hs hst ht))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR3

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem reboxingR3_parameter_mem {q D Δ t p : ℝ} {i : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ) (ht : 2 ≤ t) (ht10 : t ≤ 10)
    (hDlo : q ≤ D) (hDhi : D ≤ q * Δ ^ i)
    (hmesh : 10 * (i : ℝ) * log Δ ≤ log q)
    (hp : q ^ (1 / t) ≤ p) (hp' : p < D ^ (1 / t)) :
    1 ≤ log D / log p - 1 ∧ log D / log p - 1 ≤ 10 := by
  have hq0 : 0 < q := by linarith
  have hD0 : 0 < D := hq0.trans_le hDlo
  have hΔ0 : 0 < Δ := by linarith
  have ht0 : 0 < t := by linarith
  have hp1 : 1 < p := (one_lt_rpow hq (by positivity : 0 < 1 / t)).trans_le hp
  have hLp : 0 < log p := log_pos hp1
  have hlow : log q / t ≤ log p := by
    have hh := log_le_log (rpow_pos_of_pos hq0 _) hp
    rw [log_rpow hq0] at hh
    convert hh using 1
    ring
  have hhigh : log p ≤ log D / t := by
    have hh := log_le_log (by linarith : 0 < p) hp'.le
    rw [log_rpow hD0] at hh
    convert hh using 1
    ring
  have hLD : log D ≤ log q + (i : ℝ) * log Δ := by
    have hh := log_le_log hD0 hDhi
    simpa [log_mul hq0.ne' (pow_pos hΔ0 i).ne', log_pow] using hh
  constructor
  · have hh := (le_div_iff₀ ht0).1 hhigh
    have hratio : 2 ≤ log D / log p := (le_div_iff₀ hLp).2 (by nlinarith)
    linarith
  · have hLq : 0 < log q := log_pos hq
    have hten : log q / 10 ≤ log p :=
      (div_le_div_of_nonneg_left hLq.le ht0 ht10).trans hlow
    have hratio : log D / log p ≤ 11 := (div_le_iff₀ hLp).2 (by nlinarith)
    linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR3Absolute

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem reboxing_prime_absolute_term_sum_le {N : ℕ} {D Y Z B : ℝ}
    (g : ℕ → ℝ) (hD : 1 < D) (hY : 4 ≤ Y)
    (hZ : Z ≤ D ^ (1 / 2 : ℝ)) (hB : 0 ≤ B)
    (hg : ∀ p ∈ primeWindow N Y Z, |g p| ≤ B) :
    (∑ p ∈ primeWindow N Y Z,
      |g p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log D))|) ≤
        4 * B * ∑ p ∈ primeWindow N Y Z, (1 : ℝ) / p := by
  calc
    _ ≤ ∑ p ∈ primeWindow N Y Z, 4 * B * (1 / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, _, hpY, hpZ⟩ := mem_primeWindow.mp hp
      have hw := reboxing_prime_weight_le_four_div hD (hY.trans hpY) (hpZ.le.trans hZ)
      have hi : 0 ≤ (((p : ℝ) - 2) * (1 - log (p : ℝ) / log D))⁻¹ := by
        simpa only [one_div] using hw.1
      rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hi]
      calc
        _ ≤ B * (4 / (p : ℝ)) :=
          mul_le_mul (hg p hp) (by simpa only [one_div] using hw.2) hi hB
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm

noncomputable def reboxingR3Absolute {i : ℕ} (upper : Bool) (k N0 N : ℕ)
    (δ Δ : ℝ) (V : Fin i → ℝ) (t : ℝ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ((convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
        wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow N (((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / t))
          (((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / t)),
        |wuEffectiveCoefficient upper (k + 1) δ N0
          (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1) /
          (((p : ℝ) - 2) *
            (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))|

theorem reboxingR3Absolute_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ t : ℝ, 2 ≤ t → t ≤ 10 → ∀ upper : Bool,
      0 ≤ reboxingR3Absolute upper k N0 N δ Δ V t ∧
        reboxingR3Absolute upper k N0 N δ Δ V t ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let α := δ ^ (k + 2)
  let K := 2 * ((k : ℝ) + 1)
  let B := 2 * K / α + 2
  have hα : 0 < α := pow_pos hδ _
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  obtain ⟨T3a, hT3a⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven true (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  obtain ⟨T3b, hT3b⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven false (k + 1) (by omega)
      hδ (by linarith : δ < 1 / 2))
  let T3 := max T3a T3b
  have hT3 : ∀ N0 : ℕ, T3 ≤ N0 → ∀ upper : Bool,
      ∀ u ∈ Set.Icc (1 : ℝ) 10,
        |wuEffectiveCoefficient upper (k + 1) δ N0 u| ≤ 11 := by
    intro N0 hN0 upper
    cases upper with
    | false => exact hT3b N0 ((le_max_right _ _).trans hN0)
    | true => exact hT3a N0 ((le_max_left _ _).trans hN0)
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T4, hT4⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨T5, hT5⟩ := eventually_atTop.mp
    (((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hlogt).eventually
      (eventually_ge_atTop (44 * B / ε)))
  refine ⟨max 4 (max T1 (max T2 (max T3 (max T4 T5)))), le_max_left _ _, ?_⟩
  intro N0 hN0 N hN i Δ V hb t ht ht10 upper
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hN01 : T1 ≤ N0 := by omega
  have hN02 : T2 ≤ N0 := by omega
  have hN03 : T3 ≤ N0 := by omega
  have hN04 : T4 ≤ N0 := by omega
  have hN05 : T5 ≤ N0 := by omega
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ j, V j)
  let Y := q ^ (1 / t)
  let Z := fun d : ℕ => (Q / d) ^ (1 / t)
  let g := fun d p : ℕ => wuEffectiveCoefficient upper (k + 1) δ N0
    (log (Q / d) / log p - 1)
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < log (N : ℝ) := log_pos hNreal
  have hNpos : (0 : ℝ) < N := by linarith
  have hQpos : 0 < Q := rpow_pos_of_pos hNpos _
  have hVpos : ∀ j, 0 < V j :=
    fun j => (rpow_pos_of_pos hNpos _).trans_le (hb.2.2.2.2.1 j)
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N (hN02.trans hN) i Δ V hb
  have hΔpos : 0 < Δ := by linarith
  have hqpos : 0 < q := by dsimp [q, Q]; linarith
  have hsupport := fun d hd => reboxing_support_level_bounds hQpos.le hΔpos hVpos
    (N := N) (d := d) hd
  have hheight := hT4 N (hN04.trans hN)
  have hzero : reboxingAlpha q Δ t (0 : ℕ) ≤ q ^ (1 / t) ∧
      q ^ (1 / t) < reboxingAlpha q Δ t ((0 : ℕ) + 1) := by
    constructor
    · simp [reboxingAlpha]
    · simpa [reboxingAlpha] using
        mul_lt_mul_of_pos_left hΔ (rpow_pos_of_pos hqpos (1 / t))
  have hend : ∀ d ∈ boxConvolutionSupport W, (N : ℝ) ^ α ≤ Y ∧ Y ≤ Z d ∧
      log (Z d / Y) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    intro d hd
    have hh := reboxingR1_endpoint_bounds hN4 hδ hδhi hb ht le_rfl ht10 hzero hd
    simpa only [reboxingAlpha_zero, Nat.cast_zero] using hh
  have hprime : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ primeWindow N Y (Z d),
        |g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))|) ≤
          44 * B / log (N : ℝ) ^ (5 : ℕ) := by
    intro d hd
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    have hmass := hT1 N (hN01.trans hN) Y (Z d) (hend d hd).1
      (hend d hd).2.1 (hend d hd).2.2
    have hZupper : Z d ≤ (Q / d) ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hD.le
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) ht)
    calc
      _ ≤ 4 * 11 * ∑ p ∈ primeWindow N Y (Z d), (1 : ℝ) / p := by
        apply reboxing_prime_absolute_term_sum_le (g d) hD
          (hheight.trans (hend d hd).1) hZupper (by norm_num)
        intro p hp
        obtain ⟨_, _, hpY, hpZ⟩ := mem_primeWindow.mp hp
        have hu := reboxingR3_parameter_mem hq hΔ ht ht10 (hsupport d hd).1
          (hsupport d hd).2 hmesh hpY hpZ
        exact hT3 N0 hN03 upper _ hu
      _ ≤ 4 * 11 * (B / log (N : ℝ) ^ (5 : ℕ)) :=
        mul_le_mul_of_nonneg_left hmass (by norm_num)
      _ = _ := by ring
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN4)
  have hw : ∀ d ∈ boxConvolutionSupport W,
      0 ≤ (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log (Q / d)) := by
    intro d hd
    have hd0 := (reboxing_support_product_bounds hΔpos (fun j => (hVpos j).le) hd).1
    have hD : 1 < Q / d := hq.trans_le (hsupport d hd).1
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos hd0 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hD).le)
  have hθ : 0 ≤ boxTheta N Q W := by
    unfold boxTheta
    exact mul_nonneg (mul_nonneg (by norm_num) hli0) (sum_nonneg hw)
  have hfinite : reboxingR3Absolute upper k N0 N δ Δ V t ≤
      (44 * B / log (N : ℝ) ^ (5 : ℕ)) * boxTheta N Q W := by
    unfold reboxingR3Absolute boxTheta
    rw [mul_left_comm (44 * B / log (N : ℝ) ^ (5 : ℕ))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli0)
    calc
      _ ≤ ∑ d ∈ boxConvolutionSupport W,
          ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * log (Q / d))) * (44 * B / log (N : ℝ) ^ (5 : ℕ)) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hprime d hd) (hw d hd)
      _ = _ := by rw [← sum_mul, mul_comm]
  have hpay : 44 * B / log (N : ℝ) ^ (5 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ hε).1 (hT5 N (hN05.trans hN))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  refine ⟨?_, hfinite.trans (mul_le_mul_of_nonneg_right hpay hθ)⟩
  unfold reboxingR3Absolute
  apply mul_nonneg (mul_nonneg (by norm_num) hli0)
  exact sum_nonneg fun d hd => mul_nonneg (hw d hd) (sum_nonneg fun _ _ => abs_nonneg _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XNormalization

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

open MathlibNt.SieveTheory.SingularSeries

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem wuSingularSeries_le_of_dvd {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ∣ n) :
    wuSingularSeries m ≤ wuSingularSeries n := by
  rw [wuSingularSeries, wuSingularSeries,
    oddPrimeDivisors_eq m hm, oddPrimeDivisors_eq n hn, wu_universal_product_eq_liu]
  apply mul_le_mul_of_nonneg_left _ liuUniversalProduct_pos.le
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hp, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpm.trans hmn, hn.ne'⟩, hp2⟩
  · intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp _
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < p - 2)).mpr
    linarith

theorem wuSingularSeries_le_mul {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    wuSingularSeries N ≤ wuSingularSeries (d * N) :=
  wuSingularSeries_le_of_dvd hN (Nat.mul_pos hd hN) (dvd_mul_left N d)

theorem boxTheta_lower_singular_of_support {i N : ℕ} {Q : ℝ}
    (W : Fin i → Finset ℕ) (hN : 4 ≤ N)
    (hpos : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 < Q / d ∧ Q / d ≤ N) :
    2 * wuSingularSeries N * (N : ℝ) / log N ^ 2 *
      boxConvolutionReciprocalMass W ≤ boxTheta N Q W := by
  have hN0 : 0 < N := by omega
  have hC0 := wuSingularSeries_pos N hN0
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hli := box_trueLi_lower hN
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans hli
  have hsum :
      wuSingularSeries N / log N * boxConvolutionReciprocalMass W ≤
        ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * log (Q / d)) := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 := hpos d hd
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have ht0 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have ht : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hu0 : 0 < log (Q / d) := log_pos (hQ d hd).1
    have hu : log (Q / d) ≤ log N :=
      log_le_log (by linarith [(hQ d hd).1]) (hQ d hd).2
    have hC := wuSingularSeries_le_mul hN0 hd0
    have hCd0 : 0 < wuSingularSeries (d * N) := hC0.trans_le hC
    calc
      _ = (convolutionCoeff W d : ℝ) * wuSingularSeries N /
          ((d : ℝ) * log N) := by ring
      _ ≤ _ := by gcongr
  calc
    _ = 4 * ((N : ℝ) / (2 * log N)) *
        (wuSingularSeries N / log N * boxConvolutionReciprocalMass W) := by ring
    _ ≤ 4 * logarithmicIntegral N *
        (wuSingularSeries N / log N * boxConvolutionReciprocalMass W) := by gcongr
    _ ≤ boxTheta N Q W :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hli0)

theorem omega3_source_theta_lower_singular {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    2 * wuSingularSeries N * (N : ℝ) / log N ^ 2 *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ≤
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  apply boxTheta_lower_singular_of_support _ hN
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

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerRelative

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem truncatedSixthLower_AP_relative {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) / log N ^ (3 : ℕ) ≤
        ε * wuSingularSeries N * N / log N ^ (2 : ℕ) := by
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  have hgrowth := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (C / (ε * wuSingularSeries 1)))
  filter_upwards [hgrowth, eventually_ge_atTop (4 : ℕ)] with N hg hN
  change C / (ε * wuSingularSeries 1) ≤ log (N : ℝ) at hg
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := wuSingularSeries_le_of_dvd (by norm_num : 0 < (1 : ℕ))
    hN0 (one_dvd N)
  have hpay : C / log (N : ℝ) ≤ ε * wuSingularSeries 1 := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hC1)).mp hg
    linarith
  calc
    _ = (C / log (N : ℝ)) * (N / log N ^ (2 : ℕ)) := by ring
    _ ≤ (ε * wuSingularSeries 1) * (N / log N ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hpay (by positivity)
    _ ≤ (ε * wuSingularSeries N) * (N / log N ^ (2 : ℕ)) := by gcongr
    _ = _ := by ring

theorem truncatedSixthLower_normalized_masked_relative {δ η ε : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ truncatedSixthLowerPairs N δ →
        truncatedSixthLowerNormalizedMain N δ η S -
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨C, _, T, hT4, hT⟩ := truncatedSixthLower_normalized_masked
    hδ hη hηhi (by norm_num : (0 : ℝ) < 3)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (truncatedSixthLower_AP_relative (C := C) hε)
  refine ⟨max T T1, hT4.trans (le_max_left _ _), ?_⟩
  intro N hN he S hS
  have h := hT N ((le_max_left _ _).trans hN) he S hS
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast] at h
  exact (sub_le_sub_left (hT1 N ((le_max_right _ _).trans hN)) _).trans h

theorem truncatedSixthLower_mask_mass_le {N : ℕ} {δ : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ truncatedSixthLowerPairs N δ) :
    (∑ t ∈ S, (sieveCount N (t.1 * t.2) N
      ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ)) ≤
      (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  unfold truncatedSixthMass
  push_cast
  apply sum_le_sum_of_subset_of_nonneg (hS.trans (truncatedSixthLower_pairs_subset hN hδ))
  intro t _ _
  exact_mod_cast (show (0 : ℤ) ≤ sieveCount N (t.1 * t.2) N
    ((N : ℝ) ^ truncatedSixthLowerAlpha) from Int.natCast_nonneg _)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerAssembly

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

noncomputable def truncatedSixthLowerWedgePairs (N : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  (truncatedSixthLowerPairs N δ).filter
    (fun t => (N : ℝ) ^ (truncatedSixthLowerC δ / 2) < t.2)

noncomputable def truncatedSixthLowerBoxPairs (N : ℕ) (Δ x y : ℝ) : Finset (ℕ × ℕ) :=
  primeWindow N ((N : ℝ) ^ x / Δ) ((N : ℝ) ^ x) ×ˢ
    primeWindow N ((N : ℝ) ^ y / Δ) ((N : ℝ) ^ y)

theorem truncatedSixthLower_box_disjoint_wedge {N : ℕ} {δ Δ x y : ℝ}
    (hN : 1 < N) (hxy : truncatedSixthLowerAdmissibleRegion δ x y) :
    Disjoint (truncatedSixthLowerWedgePairs N δ)
      (truncatedSixthLowerBoxPairs N Δ x y) := by
  apply disjoint_left.mpr
  intro b hw hb
  have hw' := (mem_filter.mp hw).2
  have hb' := (mem_primeWindow.mp (mem_product.mp hb).2).2.2.2
  have hpow := rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN.le : (1 : ℝ) ≤ N) hxy.2
  exact (not_lt_of_ge (hb'.trans_le hpow).le) hw'

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XBuchstabPayment

namespace Wu2008DoubleSieve

open Real

theorem omega3X_scaled_error_le {i k N : ℕ} {δ Δ ε K : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    (ε * ((N : ℝ) / log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) *
      (K * wuSingularSeries N / log N) ≤
      (ε * K / 2) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  calc
    _ = (ε * K / 2) * (2 * wuSingularSeries N * (N : ℝ) / log N ^ 2 *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (omega3_source_theta_lower_singular hN hδ hδhi hb) (by positivity)

theorem omega3X_fixed_density_factor_pos {δ ρ : ℝ}
    (hδhi : δ < 1 / 2) (hρ : 0 < ρ) :
    0 < (1 + ρ) * (1 + ρ * exp (-eulerMascheroniConstant)) *
      (8 / (1 - 2 * δ)) := by
  have : 0 < 1 - 2 * δ := by linarith
  positivity

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthLowerCoefficients

namespace Wu2008DoubleSieve

open Real Set MeasureTheory

open scoped Classical

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem truncatedSixthLower_effective_monotone {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) :
    MonotoneOn (fun s => wuLowerCoefficient s + wuImprovementLimit false δ s)
      (Icc 2 5) := by
  intro s hs t ht hst
  exact wu_effective_lower_limit_mono hδ (by linarith) (by linarith [hs.1])
    hst (by linarith [ht.2])

theorem truncatedSixthLower_effective_bounds {δ s : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 100) (hs : s ∈ Icc 2 5) :
    0 ≤ wuLowerCoefficient s + wuImprovementLimit false δ s ∧
      wuLowerCoefficient s + wuImprovementLimit false δ s ≤ 10 := by
  have hs1 : 1 ≤ s := by linarith [hs.1]
  have hs10 : s ≤ 10 := by linarith [hs.2]
  have hb := wuImprovementLimit_bounds hδ (by linarith) hs1 hs10
  have hf : 0 ≤ jr1965f s := jr1965f_nonneg (by linarith)
  have ha : 0 ≤ wuLowerCoefficient s := by unfold wuLowerCoefficient; positivity
  have hA : wuUpperCoefficient s ≤ 10 := by
    unfold wuUpperCoefficient
    apply (div_le_iff₀ (by positivity : 0 < 2 * exp eulerMascheroniConstant)).mpr
    have hF := mul_le_mul_of_nonneg_left (jr1965F_le_delayConstant hs1) (by linarith : 0 ≤ s)
    unfold jr1965DelayConstant at hF
    nlinarith [exp_pos eulerMascheroniConstant]
  exact ⟨add_nonneg ha hb.2.2.1, (by linarith [hb.2.2.2])⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PrimeCoefficientDivisors

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology

theorem primeWindow_all_sub_coprime (N : ℕ) (z w : ℝ) (g : ℕ → ℝ) :
    (∑ p ∈ primeWindow 1 z w, g p) - (∑ p ∈ primeWindow N z w, g p) =
      ∑ p ∈ (primeWindow 1 z w).filter (fun p => p ∣ N), g p := by
  simpa only [Nat.mul_one] using primeWindow_modulus_sum_difference 1 N z w g

theorem primeCoefficient_N_divisors_abs_sum_le
    {N : ℕ} {q η B z w : ℝ} {g : ℕ → ℝ}
    (hN : 1 < N) (hη : 0 < η) (hB : 0 ≤ B)
    (hlarge : 4 ≤ (N : ℝ) ^ η) (hq : 1 < q)
    (hz : (N : ℝ) ^ η ≤ z) (hw : w ≤ q ^ (1 / 2 : ℝ))
    (hg : ∀ p ∈ primeWindow 1 z w, |g p| ≤ B) :
    (∑ p ∈ (primeWindow 1 z w).filter (fun p => p ∣ N),
      |g p / (((p : ℝ) - 2) * (1 - log p / log q))|) ≤
        4 * B / (η * (N : ℝ) ^ η) := by
  let P := (primeWindow 1 z w).filter (fun p => p ∣ N)
  have hN0 : 0 < N := by omega
  have hpow : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hsub : P ⊆ largePrimeDivisors N ((N : ℝ) ^ η) := by
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpp, _, hpz, _⟩ := mem_primeWindow.mp hp
    exact mem_largePrimeDivisors.mpr ⟨hpp, hpd, hN0.ne', hz.trans hpz⟩
  have hcardP : (P.card : ℝ) ≤ (largePrimeDivisors N ((N : ℝ) ^ η)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hcard : (P.card : ℝ) ≤ 1 / η :=
    hcardP.trans (largePrimeDivisors_card_le_inv hN hN0 le_rfl hη)
  calc
    _ ≤ ∑ _p ∈ P, 4 * B / (N : ℝ) ^ η := by
      apply sum_le_sum
      intro p hp
      have hp' := mem_primeWindow.mp (mem_filter.mp hp).1
      have hp4 := hlarge.trans (hz.trans hp'.2.2.1)
      have hpq := hp'.2.2.2.le.trans hw
      have hker := reboxing_prime_weight_le_four_div hq hp4 hpq
      have hinv : 0 ≤ (((p : ℝ) - 2) * (1 - log p / log q))⁻¹ := by
        simpa only [one_div] using hker.1
      rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hinv]
      calc
        _ ≤ B * (1 / (((p : ℝ) - 2) * (1 - log p / log q))) := by
          simpa only [one_div] using
            mul_le_mul_of_nonneg_right (hg p (mem_filter.mp hp).1) hker.1
        _ ≤ B * (4 / (p : ℝ)) := mul_le_mul_of_nonneg_left hker.2 hB
        _ ≤ B * (4 / (N : ℝ) ^ η) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) hpow (hz.trans hp'.2.2.1)) hB
        _ = _ := by ring
    _ = (P.card : ℝ) * (4 * B / (N : ℝ) ^ η) := by simp
    _ ≤ (1 / η) * (4 * B / (N : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem primeCoefficient_all_to_coprime_abs_le
    {N : ℕ} {q η B z w : ℝ} {g : ℕ → ℝ}
    (hN : 1 < N) (hη : 0 < η) (hB : 0 ≤ B)
    (hlarge : 4 ≤ (N : ℝ) ^ η) (hq : 1 < q)
    (hz : (N : ℝ) ^ η ≤ z) (hw : w ≤ q ^ (1 / 2 : ℝ))
    (hg : ∀ p ∈ primeWindow 1 z w, |g p| ≤ B) :
    |(∑ p ∈ primeWindow 1 z w,
        g p / (((p : ℝ) - 2) * (1 - log p / log q))) -
      (∑ p ∈ primeWindow N z w,
        g p / (((p : ℝ) - 2) * (1 - log p / log q)))| ≤
      4 * B / (η * (N : ℝ) ^ η) := by
  rw [primeWindow_all_sub_coprime]
  exact (abs_sum_le_sum_abs _ _).trans
    (primeCoefficient_N_divisors_abs_sum_le hN hη hB hlarge hq hz hw hg)

theorem primeCoefficient_all_to_coprime_uniform {η B ε : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → ∀ q z w : ℝ, ∀ g : ℕ → ℝ,
      1 < q → (N : ℝ) ^ η ≤ z → w ≤ q ^ (1 / 2 : ℝ) →
      (∀ p ∈ primeWindow 1 z w, |g p| ≤ B) →
      |(∑ p ∈ primeWindow 1 z w,
          g p / (((p : ℝ) - 2) * (1 - log p / log q))) -
        (∑ p ∈ primeWindow N z w,
          g p / (((p : ℝ) - 2) * (1 - log p / log q)))| ≤ ε := by
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 4 ≤ (N : ℝ) ^ η ∧ 4 * B / (η * ε) ≤ (N : ℝ) ^ η := by
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hgrow.eventually (eventually_ge_atTop (4 : ℝ)),
      hgrow.eventually (eventually_ge_atTop (4 * B / (η * ε)))] with N hN h4 hεN
    exact ⟨hN, h4, hεN⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  refine ⟨T, ?_⟩
  intro N hN q z w g hq hz hw hg
  obtain ⟨hN2, h4, hεN⟩ := hT N hN
  apply (primeCoefficient_all_to_coprime_abs_le (by omega) hη hB h4 hq hz hw hg).trans
  have hp : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  apply (div_le_iff₀ (mul_pos hη hp)).2
  have := (div_le_iff₀ (mul_pos hη hε)).1 hεN
  nlinarith

theorem wuEffectiveCoefficient_source_N_divisor_deletion (upper : Bool)
    (k : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ),
        wuSourceBox k δ N i Δ V → ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      |(∑ p ∈ primeWindow 1 (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          wuPrimeCoefficientWeight (wuEffectiveCoefficient upper (k + 1) δ N0)
            ((N : ℝ) ^ (1 / 2 - δ) / d) p) -
        (∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          wuPrimeCoefficientWeight (wuEffectiveCoefficient upper (k + 1) δ N0)
            ((N : ℝ) ^ (1 / 2 - δ) / d) p)| ≤ ε := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1, hT1⟩ := primeCoefficient_all_to_coprime_uniform hη
    (show (0 : ℝ) ≤ 11 by norm_num) hε
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven upper (k + 1) (by omega) hδ hδhi)
  refine ⟨max 4 (max T1 T2), ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht d hd
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hT1N : T1 ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have hT2N0 : T2 ≤ N0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hN0)
  have hgeom := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ hδhi hb hs hst ht hd
  apply hT1 N hT1N _ _ _
    (fun p => wuEffectiveCoefficient upper (k + 1) δ N0
      (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1))
    hgeom.2.2.1 hgeom.2.2.2.1 hgeom.2.2.2.2
  intro p hp
  obtain ⟨hpp, _, hlow, hhigh⟩ := mem_primeWindow.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hshift := buchstab_shifted_parameter hgeom.2.2.1 hp1
    (show 0 < s by linarith) (show 0 < t by linarith) hlow hhigh
  have heq :
      log (((N : ℝ) ^ (1 / 2 - δ) / d) / p) / log p =
        log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1 := by
    rw [log_div (by linarith [hgeom.2.2.1]) (by linarith : (p : ℝ) ≠ 0)]
    rw [sub_div, div_self (log_pos hp1).ne']
  rw [heq] at hshift
  exact hT2 N0 hT2N0 _ ⟨by linarith [hshift.1], by linarith [hshift.2]⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingPrimeIntegral

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem wu_reboxing_prime_integral_relative (upper : Bool) (k : ℕ)
    {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      |reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
          (fun d p => wuEffectiveCoefficient upper (k + 1) δ N0
            (log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)) -
        (∫ u in (s - 1)..(t - 1), wuEffectiveCoefficient upper (k + 1) δ N0 u / u) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)| ≤
      ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨Q0, _, hprime⟩ := primeCoefficient_source_log_uniform
    (show (0 : ℝ) ≤ 11 by norm_num) (half_pos hε)
  have heffective : ∀ᶠ N0 : ℕ in atTop,
      MonotoneOn (wuEffectiveCoefficient upper (k + 1) δ N0) (Set.Icc 1 10) ∧
      ∀ u ∈ Set.Icc (1 : ℝ) 10, |wuEffectiveCoefficient upper (k + 1) δ N0 u| ≤ 11 := by
    filter_upwards [wu_effective_threshold_uniform_monotone upper (k + 1) (by omega) hδ hδhi,
      wuEffectiveCoefficient_uniform_abs_le_eleven upper (k + 1) (by omega) hδ hδhi]
      with N0 hm hb
    exact ⟨hm, hb⟩
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp heffective
  obtain ⟨T2, hdelete⟩ :=
    wuEffectiveCoefficient_source_N_divisor_deletion upper k hδ hδhi (half_pos hε)
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ) ^ (wuLocalExponent k δ)) atTop atTop :=
    (tendsto_rpow_atTop (wuLocalExponent_pos k hδ hδhi)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hgrow.eventually (eventually_ge_atTop Q0))
  refine ⟨max 4 (max T1 (max T2 T3)), le_max_left _ _, ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hT1N0 : T1 ≤ N0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hT2N0 : T2 ≤ N0 := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hT3N : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (hN0.trans hN)))
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let f := wuEffectiveCoefficient upper (k + 1) δ N0
  let I := ∫ u in (s - 1)..(t - 1), f u / u
  have hf := hT1 N0 hT1N0
  have hgeom := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ hδhi hb hs hst ht (d := d) hd
  have hpoint (d : ℕ) (hd : d ∈ boxConvolutionSupport W) :
      |(∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          wuPrimeCoefficientWeight f (Q / d) p) - I| ≤ ε := by
    have hsp := wuLocal_support_bounds (show 1 ≤ N by omega) hδ hδhi
      hb.2.2.2.2.1 ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
    have hp := hprime (Q / d) ((hT3 N hT3N).trans hsp.2.2) f hf.1 hf.2 s t hs hst ht
    have hdif := hdelete N0 hT2N0 N hN i Δ V hb s t hs hst ht d hd
    rw [abs_sub_comm] at hdif
    have h := (abs_sub_le
      (∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        wuPrimeCoefficientWeight f (Q / d) p)
      (∑ p ∈ primeWindow 1 (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        wuPrimeCoefficientWeight f (Q / d) p) I).trans (add_le_add hdif hp)
    linarith
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN4))
  let w : ℕ → ℝ := fun d => (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
      ((Nat.totient d : ℝ) * log (Q / d))
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d := by
    have h := hgeom d hd
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos h.1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos h.2.2.1).le)
  change |4 * logarithmicIntegral N *
      (∑ d ∈ boxConvolutionSupport W, w d *
        ∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          wuPrimeCoefficientWeight f (Q / d) p) -
      I * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)| ≤
    ε * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)
  rw [mul_left_comm I, ← mul_sub, abs_mul, abs_of_nonneg hli, mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ hli
  rw [mul_comm I, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, |w d *
        ((∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          wuPrimeCoefficientWeight f (Q / d) p) - I)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W, w d * ε := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (hw d hd)]
      exact mul_le_mul_of_nonneg_left (hpoint d hd) (hw d hd)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassPrime

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable def truncatedSixthMassPrimeSum (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ)

theorem truncatedSixthMass_divisor_deletion {N : ℕ} {κ z w M : ℝ}
    (hN : 1 < N) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hz : (N : ℝ) ^ κ ≤ z) (g : ℕ → ℝ)
    (hg : ∀ p ∈ primeWindow 1 z w, |g p| ≤ M / p) :
    |(∑ p ∈ primeWindow 1 z w, g p) - ∑ p ∈ primeWindow N z w, g p| ≤
      M / (κ * (N : ℝ) ^ κ) := by
  rw [primeWindow_all_sub_coprime]
  let P := (primeWindow 1 z w).filter (fun p => p ∣ N)
  have hpow : 0 < (N : ℝ) ^ κ :=
    rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hsub : P ⊆ largePrimeDivisors N ((N : ℝ) ^ κ) := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨hp, _, hpz, _⟩ := mem_primeWindow.mp hp
    exact mem_largePrimeDivisors.mpr ⟨hp, hd, by omega, hz.trans hpz⟩
  have hcard : (P.card : ℝ) ≤ 1 / κ :=
    (show (P.card : ℝ) ≤ (largePrimeDivisors N ((N : ℝ) ^ κ)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (largePrimeDivisors_card_le_inv hN (by omega) le_rfl hκ)
  calc
    _ ≤ ∑ p ∈ P, |g p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, M / (N : ℝ) ^ κ := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).1
      exact (hg p hp').trans (div_le_div_of_nonneg_left hM hpow
        (hz.trans (mem_primeWindow.mp hp').2.2.1))
    _ = (P.card : ℝ) * (M / (N : ℝ) ^ κ) := by simp
    _ ≤ (1 / κ) * (M / (N : ℝ) ^ κ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem truncatedSixthMass_closed_endpoint {z w M : ℝ}
    (hz : 0 < z) (hzw : z ≤ w) (hM : 0 ≤ M) (g : ℕ → ℝ)
    (hg : ∀ p ∈ primesIcc z w, |g p| ≤ M / p) :
    |(∑ p ∈ primesIcc z w, g p) - ∑ p ∈ primeWindow 1 z w, g p| ≤ M / z := by
  have hsub : primeWindow 1 z w ⊆ primesIcc z w := by
    intro p hp
    obtain ⟨hp, _, hlo, hhi⟩ := mem_primeWindow.mp hp
    exact (mem_primesIcc (hz.le.trans hzw)).mpr ⟨hp, hlo, hhi.le⟩
  let E := primesIcc z w \ primeWindow 1 z w
  have hsingle : E ⊆ {⌊w⌋₊} := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hpp, hlo, hhi⟩ := (mem_primesIcc (hz.le.trans hzw)).mp hp
    have he : (p : ℝ) = w := by
      by_contra hne
      exact hn (mem_primeWindow.mpr ⟨hpp, Nat.coprime_one_right p, hlo, hhi.lt_of_ne hne⟩)
    simp only [Finset.mem_singleton]
    rw [← he, Nat.floor_natCast]
  have hcard : E.card ≤ 1 := by
    simpa using Finset.card_le_card hsingle
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ p ∈ E, |g p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ E, M / z := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_sdiff.mp hp).1
      exact (hg p hp').trans (div_le_div_of_nonneg_left hM hz
        ((mem_primesIcc (hz.le.trans hzw)).mp hp').2.1)
    _ = (E.card : ℝ) * (M / z) := by simp
    _ ≤ 1 * (M / z) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := one_mul _

noncomputable def truncatedSixthMassPrimeError (N : ℕ) (κ : ℝ) : ℝ :=
  (2 * primeOrderedMertensConstant / κ) / log N +
    (2 + 1 / κ) / (N : ℝ) ^ κ

theorem truncatedSixthMass_prime_error_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun N => truncatedSixthMassPrimeError N κ) atTop (𝓝 0) := by
  have hl := tendsto_const_nhds.div_atTop
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    (a := 2 * primeOrderedMertensConstant / κ)
  have hp := tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop)
    (a := 2 + 1 / κ)
  simpa [truncatedSixthMassPrimeError] using hl.add hp

theorem truncatedSixthMass_prime_discrepancy {N : ℕ} {κ a b : ℝ}
    (hN : 1 < N) (hκ : 0 < κ)
    (hstart : primeOrderedMertensStart ≤ (N : ℝ) ^ κ)
    (ha : κ ≤ a) (hab : a ≤ b) :
    |truncatedSixthMassPrimeSum N a b - log (b / a)| ≤
      truncatedSixthMassPrimeError N κ := by
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog := log_pos hNR
  have ha0 := hκ.trans_le ha
  have hb0 := ha0.trans_le hab
  have hz := rpow_pos_of_pos hN0 a
  have hlow := rpow_le_rpow_of_exponent_le hNR.le ha
  have hpow := rpow_pos_of_pos hN0 κ
  have hzw := rpow_le_rpow_of_exponent_le hNR.le hab
  have hioc := primeOrdered_reciprocal_discrepancy (hstart.trans hlow) hzw
  rw [primeOrdered_exponent_density_integral hNR ha0 hab,
    integral_one_div_of_pos ha0 hb0] at hioc
  have hioc' : |(∑ p ∈ primesIoc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ)) -
      log (b / a)| ≤ (2 * primeOrderedMertensConstant / κ) / log N := by
    apply hioc.trans
    rw [log_rpow hN0]
    calc
      _ ≤ 2 * primeOrderedMertensConstant / (κ * log N) :=
        div_le_div_of_nonneg_left (by positivity [primeOrderedMertensConstant_pos])
          (mul_pos hκ hlog) (mul_le_mul_of_nonneg_right ha hlog.le)
      _ = _ := by ring
  have hiocc : |(∑ p ∈ primesIcc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ)) -
      (∑ p ∈ primesIoc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))| ≤
      1 / (N : ℝ) ^ κ := by
    rw [sum_primesIcc_eq_sum_primesIoc_add (hz.le.trans hzw) (fun x : ℝ => 1 / x)]
    simp only [add_sub_cancel_left]
    split_ifs
    · rw [abs_of_pos (one_div_pos.mpr hz)]
      exact one_div_le_one_div_of_le hpow hlow
    · simpa using (one_div_pos.mpr hpow).le
  have hend := truncatedSixthMass_closed_endpoint hz hzw (by norm_num : (0 : ℝ) ≤ 1)
    (fun p => 1 / (p : ℝ)) (fun p _ => by simp)
  have hdel := truncatedSixthMass_divisor_deletion (w := (N : ℝ) ^ b)
    hN hκ (by norm_num : (0 : ℝ) ≤ 1)
    hlow (fun p => 1 / (p : ℝ))
    (fun p _ => by simp)
  have hend' := hend.trans (one_div_le_one_div_of_le hpow hlow)
  have htri := abs_sub_le
    (∑ p ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (∑ p ∈ primeWindow 1 ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (log (b / a))
  have htri2 := abs_sub_le
    (∑ p ∈ primeWindow 1 ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (∑ p ∈ primesIcc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (log (b / a))
  have htri3 := abs_sub_le
    (∑ p ∈ primesIcc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (∑ p ∈ primesIoc ((N : ℝ) ^ a) ((N : ℝ) ^ b), 1 / (p : ℝ))
    (log (b / a))
  rw [abs_sub_comm] at hdel hend'
  unfold truncatedSixthMassPrimeSum truncatedSixthMassPrimeError
  have he : 1 / (κ * (N : ℝ) ^ κ) + 1 / (N : ℝ) ^ κ + 1 / (N : ℝ) ^ κ =
      (2 + 1 / κ) / (N : ℝ) ^ κ := by ring
  linarith

theorem truncatedSixthMass_prime_uniform {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, κ ≤ a → a ≤ b →
      |truncatedSixthMassPrimeSum N a b - log (b / a)| < ε := by
  have hs := ((tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop primeOrderedMertensStart)
  have he := (truncatedSixthMass_prime_error_tendsto hκ).eventually (gt_mem_nhds hε)
  filter_upwards [hs, he, eventually_ge_atTop (2 : ℕ)] with N hs he hN a b ha hab
  exact (truncatedSixthMass_prime_discrepancy (by omega) hκ hs ha hab).trans_lt he

theorem truncatedSixthMass_prime_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N => truncatedSixthMassPrimeSum N a b) atTop (𝓝 (log (b / a))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (truncatedSixthMass_prime_uniform ha hε)
  exact ⟨T, fun N hN => by simpa [Real.dist_eq] using hT N hN a b le_rfl hab⟩

theorem truncatedSixthMass_rectangle_tendsto {a b c d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    Tendsto (fun N : ℕ =>
      ∑ t ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ×ˢ
        primeWindow N ((N : ℝ) ^ c) ((N : ℝ) ^ d),
          1 / ((t.1 : ℝ) * t.2)) atTop (𝓝 (log (b / a) * log (d / c))) := by
  have he (N : ℕ) : (∑ t ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ b) ×ˢ
      primeWindow N ((N : ℝ) ^ c) ((N : ℝ) ^ d), 1 / ((t.1 : ℝ) * t.2)) =
      truncatedSixthMassPrimeSum N a b * truncatedSixthMassPrimeSum N c d := by
    simp only [truncatedSixthMassPrimeSum, sum_product, sum_mul, mul_sum, one_div_mul_one_div]
    exact sum_comm
  simp_rw [he]
  exact (truncatedSixthMass_prime_tendsto ha hab).mul (truncatedSixthMass_prime_tendsto hc hcd)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthMassGrid

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def truncatedSixthMassDelta (N : ℕ) : ℝ :=
  1 + log (N : ℝ) ^ (-4 : ℝ)

noncomputable def truncatedSixthMassStep (N : ℕ) : ℝ :=
  log (truncatedSixthMassDelta N) / log N

noncomputable def truncatedSixthMassGridSize (N : ℕ) (a b : ℝ) : ℕ :=
  ⌊(b - a) / truncatedSixthMassStep N⌋₊

noncomputable def truncatedSixthMassGridPoint (N : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  a + j * truncatedSixthMassStep N

noncomputable def truncatedSixthMassTerminal (N : ℕ) (a b : ℝ) : ℝ :=
  truncatedSixthMassGridPoint N a (truncatedSixthMassGridSize N a b)

theorem truncatedSixthMass_delta_legal {N : ℕ} (hN : 1 < N) :
    1 < truncatedSixthMassDelta N ∧
      1 + log (N : ℝ) ^ (-4 : ℝ) ≤ truncatedSixthMassDelta N ∧
      truncatedSixthMassDelta N < 1 + 2 * log (N : ℝ) ^ (-4 : ℝ) := by
  have hp := rpow_pos_of_pos (log_pos (by exact_mod_cast hN : (1 : ℝ) < N)) (-4 : ℝ)
  unfold truncatedSixthMassDelta
  exact ⟨by linarith, le_rfl, by linarith⟩

theorem truncatedSixthMass_step_pos {N : ℕ} (hN : 1 < N) :
    0 < truncatedSixthMassStep N :=
  div_pos (log_pos (truncatedSixthMass_delta_legal hN).1)
    (log_pos (by exact_mod_cast hN))

theorem truncatedSixthMass_step_tendsto :
    Tendsto truncatedSixthMassStep atTop (𝓝 0) := by
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun N : ℕ => log (N : ℝ) ^ (-4 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4)).comp hlog
  have hΔ : Tendsto truncatedSixthMassDelta atTop (𝓝 1) := by
    change Tendsto (fun N : ℕ => 1 + log (N : ℝ) ^ (-4 : ℝ)) atTop (𝓝 1)
    simpa only [add_zero] using hp.const_add 1
  have hld : Tendsto (fun N => log (truncatedSixthMassDelta N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, log_one] using
      (continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hΔ
  exact hld.div_atTop hlog

theorem truncatedSixthMass_grid_terminal_bounds {N : ℕ} {a b : ℝ}
    (hN : 1 < N) (hab : a ≤ b) :
    a ≤ truncatedSixthMassTerminal N a b ∧
      truncatedSixthMassTerminal N a b ≤ b ∧
      b < truncatedSixthMassTerminal N a b + truncatedSixthMassStep N := by
  have hh := truncatedSixthMass_step_pos hN
  have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le)
  have hhi := Nat.lt_floor_add_one ((b - a) / truncatedSixthMassStep N)
  have hlo := (le_div_iff₀ hh).mp hf
  have hup := (div_lt_iff₀ hh).mp hhi
  unfold truncatedSixthMassTerminal truncatedSixthMassGridPoint truncatedSixthMassGridSize
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le), ?_, ?_⟩ <;> linarith

theorem truncatedSixthMass_grid_point_mono {N : ℕ} (hN : 1 < N) (a : ℝ) :
    StrictMono (truncatedSixthMassGridPoint N a) := by
  intro i j hij
  unfold truncatedSixthMassGridPoint
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i : ℝ) < j)
      (truncatedSixthMass_step_pos hN)) _

theorem truncatedSixthMass_grid_point_bounds {N j : ℕ} {a b : ℝ}
    (hN : 1 < N) (hab : a ≤ b) (hj : j < truncatedSixthMassGridSize N a b) :
    a ≤ truncatedSixthMassGridPoint N a j ∧
      truncatedSixthMassGridPoint N a (j + 1) ≤ b := by
  have hm := (truncatedSixthMass_grid_point_mono hN a).monotone
  have hz : truncatedSixthMassGridPoint N a 0 = a := by
    simp [truncatedSixthMassGridPoint]
  exact ⟨by simpa only [hz] using hm (Nat.zero_le j),
    (hm (show j + 1 ≤ truncatedSixthMassGridSize N a b by omega)).trans
      (truncatedSixthMass_grid_terminal_bounds hN hab).2.1⟩

theorem truncatedSixthMass_terminal_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N => truncatedSixthMassTerminal N a b) atTop (𝓝 b) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun N => b - truncatedSixthMassStep N) atTop (𝓝 b) by
      simpa using tendsto_const_nhds.sub truncatedSixthMass_step_tendsto)
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have h := (truncatedSixthMass_grid_terminal_bounds (N := N) (by omega) hab).2.2
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (truncatedSixthMass_grid_terminal_bounds (by omega) hab).2.1

theorem truncatedSixthMass_grid_power {N : ℕ} (hN : 1 < N) (a : ℝ) (j : ℕ) :
    (N : ℝ) ^ truncatedSixthMassGridPoint N a j =
      reboxingAlpha ((N : ℝ) ^ a) (truncatedSixthMassDelta N) 1 j := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have hD : 0 < truncatedSixthMassDelta N := by
    linarith [(truncatedSixthMass_delta_legal hN).1]
  have hh : (N : ℝ) ^ truncatedSixthMassStep N = truncatedSixthMassDelta N := by
    rw [rpow_def_of_pos hN0, truncatedSixthMassStep, mul_div_cancel₀ _ hl, exp_log hD]
  rw [truncatedSixthMassGridPoint, rpow_add hN0, mul_comm (j : ℝ),
    rpow_mul hN0.le, hh]
  simp [reboxingAlpha]

theorem truncatedSixthMass_grid_lower_endpoint {N : ℕ} (hN : 1 < N) (a : ℝ) (j : ℕ) :
    (N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1) / truncatedSixthMassDelta N =
      (N : ℝ) ^ truncatedSixthMassGridPoint N a j := by
  rw [truncatedSixthMass_grid_power hN, truncatedSixthMass_grid_power hN]
  push_cast
  rw [reboxingAlpha_step (by linarith [(truncatedSixthMass_delta_legal hN).1]),
    mul_div_cancel_right₀ _ (by linarith [(truncatedSixthMass_delta_legal hN).1])]

theorem truncatedSixthMass_grid_sum {N : ℕ} (hN : 1 < N) (a b : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N ((N : ℝ) ^ a) ((N : ℝ) ^ truncatedSixthMassTerminal N a b), f p) =
      ∑ j ∈ range (truncatedSixthMassGridSize N a b),
        ∑ p ∈ primeWindow N
          ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1) / truncatedSixthMassDelta N)
          ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1)), f p := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp_rw [truncatedSixthMass_grid_lower_endpoint hN]
  simp_rw [truncatedSixthMass_grid_power hN]
  have h := reboxingAlpha_sum_partition (rpow_pos_of_pos hN0 a)
    (truncatedSixthMass_delta_legal hN).1 N (truncatedSixthMassGridSize N a b) f (t := 1)
  simpa [truncatedSixthMassTerminal, reboxingAlpha_zero, truncatedSixthMass_grid_power hN] using h

theorem truncatedSixthMass_grid_disjoint {N : ℕ} (hN : 1 < N) (a : ℝ) :
    Pairwise (fun i j : ℕ => Disjoint
      (primeWindow N
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (i + 1) / truncatedSixthMassDelta N)
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (i + 1)))
      (primeWindow N
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1) / truncatedSixthMassDelta N)
        ((N : ℝ) ^ truncatedSixthMassGridPoint N a (j + 1)))) := by
  intro i j hij
  simp_rw [truncatedSixthMass_grid_lower_endpoint hN]
  have hmono := (truncatedSixthMass_grid_point_mono hN a).monotone
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hi' := mem_primeWindow.mp hi
  have hj' := mem_primeWindow.mp hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hpow := rpow_le_rpow_of_exponent_le hNR (hmono (show i + 1 ≤ j by omega))
    exact (not_lt_of_ge hj'.2.2.1) (hi'.2.2.2.trans_le hpow)
  · have hpow := rpow_le_rpow_of_exponent_le hNR (hmono (show j + 1 ≤ i by omega))
    exact (not_lt_of_ge hi'.2.2.1) (hj'.2.2.2.trans_le hpow)

theorem truncatedSixthMass_trimmed_prime_tendsto {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N => truncatedSixthMassPrimeSum N a (truncatedSixthMassTerminal N a b))
      atTop (𝓝 (log (b / a))) := by
  have he : Tendsto (fun N =>
      truncatedSixthMassPrimeSum N a (truncatedSixthMassTerminal N a b) -
        log (truncatedSixthMassTerminal N a b / a)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp (truncatedSixthMass_prime_uniform ha hε)
    refine ⟨max 2 T, ?_⟩
    intro N hN
    have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
    simpa [Real.dist_eq] using hT N ((le_max_right _ _).trans hN)
      a (truncatedSixthMassTerminal N a b) le_rfl
      (truncatedSixthMass_grid_terminal_bounds (by omega) hab).1
  have hl := ((truncatedSixthMass_terminal_tendsto hab).div_const a).log
    (div_ne_zero (ha.trans_le hab).ne' ha.ne')
  simpa using he.add hl

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2PrimeIntegral

namespace Wu2008DoubleSieve

open Finset Set Filter Real

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem omega2_window_parameter_mem {q p s t : ℝ}
    (hq : 1 < q) (hp : 1 < p) (hs : 2 ≤ s) (_hst : s ≤ t)
    (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hlo : q ^ (1 / t) ≤ p) (hhi : p < q ^ (1 / s)) :
    t * (1 - log p / log q) ∈ Icc (1 : ℝ) 10 := by
  have hshift := buchstab_shifted_parameter hq hp
    (show 0 < s by linarith) (show 0 < t by linarith) hlo hhi
  have heq : log (q / p) / log p = log q / log p - 1 := by
    rw [log_div (by linarith : q ≠ 0) (by linarith : p ≠ 0),
      sub_div, div_self (log_pos hp).ne']
  rw [heq] at hshift
  rw [← omega2_prime_coordinate hq hp]
  exact omega2_coordinate_mem ht ht5 ⟨by linarith [hshift.1], by linarith [hshift.2]⟩

theorem omega2_box_prime_integral_uniform (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ f : ℝ → ℝ, MonotoneOn f (Icc 1 10) →
      (∀ u ∈ Icc (1 : ℝ) 10, |f u| ≤ 11) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V)
          (fun d p => f (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))) -
        (∫ u in (1 - 1 / s)..(1 - 1 / t), f (t * u) / (u * (1 - u))) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)| ≤
      ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨Q0, _, hprime⟩ := omega2_source_prime_integral_uniform
    (show (0 : ℝ) ≤ 11 by norm_num) (half_pos hε)
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1, hdelete⟩ := primeCoefficient_all_to_coprime_uniform hη
    (show (0 : ℝ) ≤ 11 by norm_num) (half_pos hε)
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ) ^ (wuLocalExponent k δ)) atTop atTop :=
    (tendsto_rpow_atTop (wuLocalExponent_pos k hδ hδhi)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp (hgrow.eventually (eventually_ge_atTop Q0))
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN i Δ V hb f hf hfb s t hs hst ht ht5
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hT1N : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hT2N : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let I := ∫ u in (1 - 1 / s)..(1 - 1 / t), f (t * u) / (u * (1 - u))
  let g : ℕ → ℕ → ℝ := fun d p => f (t * (1 - log p / log (Q / d)))
  have hgeom := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ hδhi hb hs hst (show t ≤ 10 by linarith) (d := d) hd
  have hpoint (d : ℕ) (hd : d ∈ boxConvolutionSupport W) :
      |(∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          g d p / (((p : ℝ) - 2) * (1 - log p / log (Q / d)))) - I| ≤ ε := by
    have hsp := wuLocal_support_bounds (show 1 ≤ N by omega) hδ hδhi
      hb.2.2.2.2.1 ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
    have hp := hprime (Q / d) ((hT2 N hT2N).trans hsp.2.2) f hf hfb s t hs hst ht ht5
    have hdif := hdelete N hT1N (Q / d) (wuLocalCutoff N δ d t)
      (wuLocalCutoff N δ d s) (g d) (hgeom d hd).2.2.1
      (hgeom d hd).2.2.2.1 (hgeom d hd).2.2.2.2 (by
        intro p hp
        have hp' := mem_primeWindow.mp hp
        exact hfb _ (omega2_window_parameter_mem (hgeom d hd).2.2.1
          (by exact_mod_cast hp'.1.one_lt) hs hst ht ht5 hp'.2.2.1 hp'.2.2.2))
    rw [abs_sub_comm] at hdif
    exact (abs_sub_le _ _ _).trans ((add_le_add hdif hp).trans_eq (by ring))
  have hli : 0 ≤ 4 * logarithmicIntegral N :=
    mul_nonneg (by norm_num) ((by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans
      (box_trueLi_lower hN4))
  let w : ℕ → ℝ := fun d => (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
      ((Nat.totient d : ℝ) * log (Q / d))
  have hw (d : ℕ) (hd : d ∈ boxConvolutionSupport W) : 0 ≤ w d := by
    have h := hgeom d hd
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos h.1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos h.2.2.1).le)
  change |4 * logarithmicIntegral N *
      (∑ d ∈ boxConvolutionSupport W, w d *
        ∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          g d p / (((p : ℝ) - 2) * (1 - log p / log (Q / d)))) -
      I * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)| ≤
    ε * (4 * logarithmicIntegral N * ∑ d ∈ boxConvolutionSupport W, w d)
  rw [mul_left_comm I, ← mul_sub, abs_mul, abs_of_nonneg hli, mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ hli
  rw [mul_comm I, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, |w d *
        ((∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
          g d p / (((p : ℝ) - 2) * (1 - log p / log (Q / d)))) - I)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ boxConvolutionSupport W, w d * ε := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (hw d hd)]
      exact mul_le_mul_of_nonneg_left (hpoint d hd) (hw d hd)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem omega2_effective_prime_transport_relative (upper : Bool) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
        let W := convolutionWuWindows N Δ V
        let g := fun d p : ℕ => wuEffectiveCoefficient upper (k + 1) δ N0
          (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))
        |reboxingPrimeSum false N δ s t W g - reboxingPrimeSum true N δ s t W g| ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) W := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp
    (wuEffectiveCoefficient_uniform_abs_le_eleven upper (k + 1) (by omega) hδ hδhi)
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 4 (44 / (η * ε)))))
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht ht5
  dsimp only
  have hN4 : 4 ≤ N := (le_max_left _ _).trans (hN0.trans hN)
  have hN01 : T1 ≤ N0 := (le_max_left _ _).trans ((le_max_right _ _).trans hN0)
  have hN2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (hN0.trans hN))
  have hlarge := hT2 N hN2
  simp only [Function.comp_apply] at hlarge
  let g := fun d p : ℕ => wuEffectiveCoefficient upper (k + 1) δ N0
    (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))
  have hg : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), |g d p| ≤ 11 := by
    intro d hd p hp
    have hgeom := wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
      hδ hδhi hb hs hst (show t ≤ 10 by linarith) hd
    have hp' := mem_primeWindow.mp hp
    exact hT1 N0 hN01 _ (omega2_window_parameter_mem hgeom.2.2.1
      (by exact_mod_cast hp'.1.one_lt) hs hst ht ht5 hp'.2.2.1 hp'.2.2.2)
  have hf := reboxingPrimeSum_transport_bound hN4 hδ hδhi hb hs hst (by linarith)
    (by norm_num : (0 : ℝ) ≤ 11) ((le_max_left _ _).trans hlarge) hg
  have hY : 0 < (N : ℝ) ^ η := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hcpos : 0 < 11 * (4 / (η * (N : ℝ) ^ η)) := by positivity
  have hTnon : 0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hf) hcpos
  have hc : 11 * (4 / (η * (N : ℝ) ^ η)) ≤ ε := by
    have hl := (div_le_iff₀ (mul_pos hη hε)).1 ((le_max_right _ _).trans hlarge)
    have h44 : 44 / (η * (N : ℝ) ^ η) ≤ ε :=
      (div_le_iff₀ (mul_pos hη hY)).2 (by nlinarith [hl])
    convert h44 using 1
    ring
  exact hf.trans (mul_le_mul_of_nonneg_right hc hTnon)

theorem omega2_effective_prime_integral_relative (upper : Bool) (k : ℕ)
    {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N0 : ℕ, T ≤ N0 → ∀ N : ℕ, N0 ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 →
      |reboxingPrimeSum true N δ s t (convolutionWuWindows N Δ V)
          (fun d p => wuEffectiveCoefficient upper (k + 1) δ N0
            (t * (1 - log p / log ((N : ℝ) ^ (1 / 2 - δ) / d)))) -
        (∫ u in (1 - 1 / s)..(1 - 1 / t),
          wuEffectiveCoefficient upper (k + 1) δ N0 (t * u) / (u * (1 - u))) *
          boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)| ≤
      ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1, hT14, hT1⟩ := omega2_box_prime_integral_uniform k hδ hδhi (half_pos hε)
  obtain ⟨T2, _, hT2⟩ := omega2_effective_prime_transport_relative upper k hδ hδhi (half_pos hε)
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    ((wu_effective_threshold_uniform_monotone upper (k + 1) (by omega) hδ hδhi).and
      (wuEffectiveCoefficient_uniform_abs_le_eleven upper (k + 1) (by omega) hδ hδhi))
  refine ⟨max T1 (max T2 T3), hT14.trans (le_max_left _ _), ?_⟩
  intro N0 hN0 N hN i Δ V hb s t hs hst ht ht5
  have hm := hT3 N0 ((le_max_right _ _).trans ((le_max_right _ _).trans hN0))
  have hi := hT1 N ((le_max_left _ _).trans (hN0.trans hN)) i Δ V hb
    (wuEffectiveCoefficient upper (k + 1) δ N0) hm.1 hm.2 s t hs hst ht ht5
  have hp := hT2 N0 ((le_max_left _ _).trans ((le_max_right _ _).trans hN0))
    N hN i Δ V hb s t hs hst ht ht5
  dsimp only at hp
  rw [abs_sub_comm] at hp
  exact (abs_sub_le _ _ _).trans ((add_le_add hp hi).trans_eq (by ring))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2EffectiveIntegral

namespace Wu2008DoubleSieve

open Set Real MeasureTheory Filter

open scoped Interval Topology

theorem omega2_integral_domain {s t u : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hu : u ∈ uIcc (1 - 1 / s) (1 - 1 / t)) :
    1 / 2 ≤ u ∧ u ≤ 4 / 5 ∧ t * u ∈ Icc (1 : ℝ) 10 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hab : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le hs0 hst) 1
  rw [uIcc_of_le hab] at hu
  have hsl : 1 / s ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs
  have htr : 1 / 5 ≤ 1 / t := one_div_le_one_div_of_le ht0 ht5
  have hlo : 1 / 2 ≤ u := by linarith [hu.1]
  have hhi : u ≤ 4 / 5 := by linarith [hu.2]
  refine ⟨hlo, hhi, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlo ht0.le]
  · nlinarith [mul_le_mul_of_nonneg_left hhi ht0.le]

theorem omega2_integral_intervalIntegrable {f : ℝ → ℝ} {s t : ℝ}
    (hf : MonotoneOn f (Icc 1 10))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    IntervalIntegrable (fun u => f (t * u) / (u * (1 - u))) volume
      (1 - 1 / s) (1 - 1 / t) := by
  have hm : MonotoneOn (fun u => f (t * u)) (uIcc (1 - 1 / s) (1 - 1 / t)) := by
    intro u hu v hv huv
    exact hf (omega2_integral_domain hs hst ht ht5 hu).2.2
      (omega2_integral_domain hs hst ht ht5 hv).2.2
      (mul_le_mul_of_nonneg_left huv (by linarith))
  have hc : ContinuousOn (fun u : ℝ => (u * (1 - u))⁻¹)
      (uIcc (1 - 1 / s) (1 - 1 / t)) := by
    apply (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).inv₀
    intro u hu
    have h := omega2_integral_domain hs hst ht ht5 hu
    exact mul_ne_zero (by linarith [h.1])
      (by change 1 - u ≠ 0; linarith [h.2.1])
  simpa only [div_eq_mul_inv] using hm.intervalIntegrable.mul_continuousOn hc

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FirstFunctionalGainIntegrals

namespace Wu2008DoubleSieve

open Set Real MeasureTheory Filter

open scoped Interval Topology

theorem firstFunctionalGain_kernel_norm_le {s t u q : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hu : u ∈ uIcc (1 - 1 / s) (1 - 1 / t))
    (hq : ‖q / (t * u)‖ ≤ 10) :
    ‖q / (u * (1 - u))‖ ≤ 250 := by
  obtain ⟨hu2, hu5, _⟩ := omega2_integral_domain hs hst ht ht5 hu
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := by linarith
  have hv0 : 0 < 1 - u := by linarith
  rw [norm_div, Real.norm_eq_abs (t * u),
    abs_of_pos (mul_pos ht0 hu0)] at hq
  have hq' : ‖q‖ ≤ 10 * (t * u) := (div_le_iff₀ (mul_pos ht0 hu0)).mp hq
  rw [norm_div, Real.norm_eq_abs (u * (1 - u)),
    abs_of_pos (mul_pos hu0 hv0)]
  apply (div_le_iff₀ (mul_pos hu0 hv0)).2
  have hweight : 10 * t ≤ 250 * (1 - u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hweight hu0.le]

theorem firstFunctionalGain_coefficient_intervalIntegrable {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    IntervalIntegrable (fun u => wuLowerCoefficient (t * u) / (u * (1 - u)))
      volume (1 - 1 / s) (1 - 1 / t) := by
  have hc : ContinuousOn (fun u => wuLowerCoefficient (t * u))
      (uIcc (1 - 1 / s) (1 - 1 / t)) := by
    apply continuousOn_wuLowerCoefficient.comp (continuous_const.mul continuous_id).continuousOn
    intro u hu
    have h := omega2_integral_domain hs hst ht ht5 hu
    change 0 < t * u
    linarith [h.2.2.1]
  apply (hc.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_).intervalIntegrable
  intro u hu
  have h := omega2_integral_domain hs hst ht ht5 hu
  exact mul_ne_zero (by change u ≠ 0; linarith [h.1])
    (by change 1 - u ≠ 0; linarith [h.2.1])

theorem firstFunctionalGain_eventually_intervalIntegrable (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    ∀ᶠ N0 : ℕ in atTop,
      IntervalIntegrable (fun u =>
        wuImprovementAt false k δ (t * u) N0 / (u * (1 - u)))
        volume (1 - 1 / s) (1 - 1 / t) := by
  filter_upwards [wu_effective_threshold_uniform_monotone false k hk hδ hδhi] with N0 hN0
  have hm : MonotoneOn
      (fun x => wuLowerCoefficient x + wuImprovementAt false k δ x N0) (Icc 1 10) := by
    simpa only [Bool.false_eq_true, ite_false] using hN0
  have hi := omega2_integral_intervalIntegrable hm hs hst ht ht5
  have hc := firstFunctionalGain_coefficient_intervalIntegrable hs hst ht ht5
  convert hi.sub hc using 1
  ext u
  ring

theorem firstFunctionalGain_fixedDepth_intervalIntegrable (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    IntervalIntegrable (fun u =>
      wuImprovementAtInfinity false k δ (t * u) / (u * (1 - u)))
      volume (1 - 1 / s) (1 - 1 / t) := by
  have hm : MonotoneOn
      (fun x => wuLowerCoefficient x + wuImprovementAtInfinity false k δ x) (Icc 1 10) := by
    intro x hx y hy hxy
    exact wu_effective_lower_fixed_depth_mono k hk hδ hδhi hx.1 hxy hy.2
  have hi := omega2_integral_intervalIntegrable hm hs hst ht ht5
  have hc := firstFunctionalGain_coefficient_intervalIntegrable hs hst ht ht5
  convert hi.sub hc using 1
  ext u
  ring

theorem firstFunctionalGain_limit_intervalIntegrable
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    IntervalIntegrable (fun u =>
      wuImprovementLimit false δ (t * u) / (u * (1 - u)))
      volume (1 - 1 / s) (1 - 1 / t) := by
  have hm : MonotoneOn
      (fun x => wuLowerCoefficient x + wuImprovementLimit false δ x) (Icc 1 10) := by
    intro x hx y hy hxy
    exact wu_effective_lower_limit_mono hδ hδhi hx.1 hxy hy.2
  have hi := omega2_integral_intervalIntegrable hm hs hst ht ht5
  have hc := firstFunctionalGain_coefficient_intervalIntegrable hs hst ht ht5
  convert hi.sub hc using 1
  ext u
  ring

theorem firstFunctionalGain_log_intervalIntegrable {s t : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    IntervalIntegrable (fun u => log (t * u - 1) / (u * (1 - u)))
      volume (1 - 1 / s) (1 - 1 / t) := by
  have hab : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hst) 1
  have hc : ContinuousOn (fun u => log (t * u - 1))
      (uIcc (1 - 1 / s) (1 - 1 / t)) := by
    apply ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).log
    intro u hu
    rw [uIcc_of_le hab] at hu
    have hmul := mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ t by linarith)
    have heq : t * (1 - 1 / s) = t - t / s := by ring
    rw [heq] at hmul
    change t * u - 1 ≠ 0
    linarith
  apply (hc.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_).intervalIntegrable
  intro u hu
  have h := omega2_integral_domain hs hst ht ht5 hu
  exact mul_ne_zero (by change u ≠ 0; linarith [h.1])
    (by change 1 - u ≠ 0; linarith [h.2.1])

theorem firstFunctionalGain_integral_eventually_split (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    ∀ᶠ N0 : ℕ in atTop,
      (∫ u in (1 - 1 / s)..(1 - 1 / t),
        (log (t * u - 1) + wuImprovementAt false k δ (t * u) N0) / (u * (1 - u))) =
      (∫ u in (1 - 1 / s)..(1 - 1 / t), log (t * u - 1) / (u * (1 - u))) +
      (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementAt false k δ (t * u) N0 / (u * (1 - u))) := by
  filter_upwards [firstFunctionalGain_eventually_intervalIntegrable k hk hδ hδhi
    hs (hs3.trans ht) ht ht5] with N0 hN0
  simpa only [add_div] using intervalIntegral.integral_add
    (firstFunctionalGain_log_intervalIntegrable hs (hs3.trans ht) ht ht5 hratio) hN0

theorem firstFunctionalGain_integral_threshold_limit (k : ℕ) (hk : 1 ≤ k)
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    Tendsto (fun N0 : ℕ => ∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuImprovementAt false k δ (t * u) N0 / (u * (1 - u)))
      atTop (𝓝 (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementAtInfinity false k δ (t * u) / (u * (1 - u)))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 250)
  · filter_upwards [firstFunctionalGain_eventually_intervalIntegrable k hk hδ hδhi
      hs hst ht ht5] with N0 hN0
    exact hN0.def'.aestronglyMeasurable
  · filter_upwards [wuImprovementAt_uniform_div_norm_bound false k hk hδ hδhi] with N0 hN0
    apply ae_of_all
    intro u hu
    have hu' := uIoc_subset_uIcc hu
    have hdomain := (omega2_integral_domain hs hst ht ht5 hu').2.2
    exact firstFunctionalGain_kernel_norm_le hs hst ht ht5 hu'
      (hN0 (t * u) hdomain.1 hdomain.2)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u hu
    have hdomain := (omega2_integral_domain hs hst ht ht5 (uIoc_subset_uIcc hu)).2.2
    exact (wuImprovementAt_tendsto false k hk hδ hδhi
      hdomain.1 hdomain.2).div_const (u * (1 - u))

theorem firstFunctionalGain_integral_depth_limit
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    Tendsto (fun k : ℕ => ∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuImprovementAtInfinity false (k + 1) δ (t * u) / (u * (1 - u)))
      atTop (𝓝 (∫ u in (1 - 1 / s)..(1 - 1 / t),
        wuImprovementLimit false δ (t * u) / (u * (1 - u)))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 250)
  · exact Eventually.of_forall (fun k =>
      (firstFunctionalGain_fixedDepth_intervalIntegrable (k + 1) (by omega)
        hδ hδhi hs hst ht ht5).def'.aestronglyMeasurable)
  · apply Eventually.of_forall
    intro k
    apply ae_of_all
    intro u hu
    have hu' := uIoc_subset_uIcc hu
    have hdomain := (omega2_integral_domain hs hst ht ht5 hu').2.2
    exact firstFunctionalGain_kernel_norm_le hs hst ht ht5 hu'
      (wuImprovementAtInfinity_div_norm_le_ten false (k + 1) (by omega)
        hδ hδhi hdomain.1 hdomain.2)
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro u hu
    have hdomain := (omega2_integral_domain hs hst ht ht5 (uIoc_subset_uIcc hu)).2.2
    exact (wuImprovementAtInfinity_tendsto false hδ hδhi
      hdomain.1 hdomain.2).div_const (u * (1 - u))

theorem firstFunctionalGain_integral_nonneg
    {δ s t : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : 3 ≤ t) (ht5 : t ≤ 5) :
    0 ≤ ∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuImprovementLimit false δ (t * u) / (u * (1 - u)) := by
  have hab : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hst) 1
  apply intervalIntegral.integral_nonneg hab
  intro u hu
  have hu' : u ∈ uIcc (1 - 1 / s) (1 - 1 / t) := by
    rwa [uIcc_of_le hab]
  have h := omega2_integral_domain hs hst ht ht5 hu'
  exact div_nonneg (wuImprovementLimit_nonneg false hδ hδhi h.2.2.1 h.2.2.2)
    (mul_nonneg (by linarith [h.1]) (by linarith [h.2.1]))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2CanonicalIntegral

namespace Wu2008DoubleSieve

open Set Real

open scoped Interval

theorem omega2_canonical_parameter_mem {s t u : ℝ}
    (hs : 2 ≤ s) (hst : s ≤ t) (ht5 : t ≤ 5) (hratio : 2 ≤ t - t / s)
    (hu : u ∈ uIcc (1 - 1 / s) (1 - 1 / t)) :
    t * u ∈ Icc (2 : ℝ) 4 := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hab : 1 - 1 / s ≤ 1 - 1 / t :=
    sub_le_sub_left (one_div_le_one_div_of_le hs0 hst) 1
  rw [uIcc_of_le hab] at hu
  have hl := mul_le_mul_of_nonneg_left hu.1 ht0.le
  have hh := mul_le_mul_of_nonneg_left hu.2 ht0.le
  have hleft : t * (1 - 1 / s) = t - t / s := by ring
  have hright : t * (1 - 1 / t) = t - 1 := by field_simp
  rw [hleft] at hl
  rw [hright] at hh
  exact ⟨hratio.trans hl, by linarith⟩

theorem omega2_effective_lower_integral_eq_log (k N0 : ℕ) (δ : ℝ)
    {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (ht5 : t ≤ 5)
    (hratio : 2 ≤ t - t / s) :
    (∫ u in (1 - 1 / s)..(1 - 1 / t),
      wuEffectiveCoefficient false (k + 1) δ N0 (t * u) / (u * (1 - u))) =
    ∫ u in (1 - 1 / s)..(1 - 1 / t),
      (log (t * u - 1) + wuImprovementAt false (k + 1) δ (t * u) N0) /
        (u * (1 - u)) := by
  apply intervalIntegral.integral_congr
  intro u hu
  have h := omega2_canonical_parameter_mem hs hst ht5 hratio hu
  have ha : wuLowerCoefficient (t * u) = log (t * u - 1) :=
    jr1965f_normalized_firstInterval h.1 h.2
  simp only [wuEffectiveCoefficient, Bool.false_eq_true, ite_false, ha]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5MassArithmetic

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def gamma5MassAtom (d p : ℕ) : ℝ :=
  if p ∣ d then 1 / (p : ℝ) else 1 / ((p : ℝ) - 2)

noncomputable def gamma5MassCoordinate (R : ℝ) (p : ℕ) : ℝ := log p / log R

noncomputable def gamma5MassOldWeight (N d : ℕ) (Q : ℝ) : ℝ :=
  wuSingularSeries (d * N) / ((Nat.totient d : ℝ) * log (Q / d))

theorem gamma5Mass_two_insertions {N d p q : ℕ} {Q : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hpN : p.Coprime N) (hqN : q.Coprime N)
    (hR : 1 < Q / d) :
    wuSingularSeries ((d * p * q) * N) /
        ((Nat.totient (d * p * q) : ℝ) * log (Q / (d * p * q))) =
      gamma5MassOldWeight N d Q * gamma5MassAtom d p * gamma5MassAtom (d * p) q /
        (1 - gamma5MassCoordinate (Q / d) p - gamma5MassCoordinate (Q / d) q) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hR0 : 0 < Q / d := by linarith
  have hl : log (Q / d) ≠ 0 := (log_pos hR).ne'
  have hlog : log (Q / ((d : ℝ) * p * q)) =
      log (Q / d) * (1 - gamma5MassCoordinate (Q / d) p -
        gamma5MassCoordinate (Q / d) q) := by
    rw [show Q / ((d : ℝ) * p * q) = (Q / d) / ((p : ℝ) * q) by ring,
      log_div hR0.ne' (mul_pos hp0 hq0).ne', log_mul hp0.ne' hq0.ne']
    dsimp [gamma5MassCoordinate]
    field_simp
    ring
  rw [← div_div, wu_inserted_arithmetic_weight hN (Nat.mul_pos hd hp.pos) hq hq2 hqN,
    wu_inserted_arithmetic_weight hN hd hp hp2 hpN]
  rw [hlog]
  simp only [gamma5MassOldWeight, gamma5MassAtom, div_eq_mul_inv, mul_inv]
  ring

theorem gamma5Mass_atom_bilateral {Z : ℝ} {d p : ℕ}
    (hZ : 4 ≤ Z) (hpZ : Z ≤ (p : ℝ)) :
    1 / (p : ℝ) ≤ gamma5MassAtom d p ∧
      gamma5MassAtom d p ≤ (1 + 4 / Z) / p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2 : 0 < (p : ℝ) - 2 := by linarith
  have hZ0 : 0 < Z := by linarith
  have hupper : 1 / ((p : ℝ) - 2) ≤ (1 + 4 / Z) / p := by
    apply (div_le_div_iff₀ hp2 hp0).mpr
    apply (le_of_mul_le_mul_right ?_ hZ0)
    field_simp
    nlinarith
  have hlower := one_div_le_one_div_of_le hp2
    (show (p : ℝ) - 2 ≤ p by linarith)
  unfold gamma5MassAtom
  split_ifs
  · exact ⟨le_rfl, hlower.trans hupper⟩
  · exact ⟨hlower, hupper⟩

theorem gamma5Mass_atoms_bilateral {Z : ℝ} {d p q : ℕ}
    (hZ : 4 ≤ Z) (hpZ : Z ≤ (p : ℝ)) (hqZ : Z ≤ (q : ℝ)) :
    1 / ((p : ℝ) * q) ≤ gamma5MassAtom d p * gamma5MassAtom (d * p) q ∧
      gamma5MassAtom d p * gamma5MassAtom (d * p) q ≤
        (1 + 4 / Z) ^ 2 / ((p : ℝ) * q) := by
  have hp := gamma5Mass_atom_bilateral (d := d) hZ hpZ
  have hq := gamma5Mass_atom_bilateral (d := d * p) hZ hqZ
  have hp0 : 0 ≤ gamma5MassAtom d p := (by positivity : (0 : ℝ) ≤ 1 / p).trans hp.1
  have hq0 : 0 ≤ gamma5MassAtom (d * p) q := (by positivity : (0 : ℝ) ≤ 1 / q).trans hq.1
  constructor
  · simpa only [one_div_mul_one_div] using
      mul_le_mul hp.1 hq.1 (by positivity) hp0
  · have hh := mul_le_mul hp.2 hq.2 hq0 (by positivity : 0 ≤ (1 + 4 / Z) / p)
    exact hh.trans_eq (by ring)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5MassKernel

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory

open scoped Classical Topology Interval

noncomputable def gamma5MassKernel (t u : ℝ) : ℝ := 1 / (t * u * (1 - t - u))

noncomputable def gamma5MassSectionStart (C D t : ℝ) : ℝ := min D (max C t)

theorem gamma5Mass_min_lipschitz (c x y : ℝ) :
    |min c x - min c y| ≤ |x - y| := by
  rcases le_total x c with hx | hx <;> rcases le_total y c with hy | hy
  · simp only [min_eq_right hx, min_eq_right hy, le_refl]
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · simp only [min_eq_left hx, min_eq_left hy, sub_self, abs_zero, abs_nonneg]

theorem gamma5Mass_max_lipschitz (c x y : ℝ) :
    |max c x - max c y| ≤ |x - y| := by
  have h := gamma5Mass_min_lipschitz (-c) (-x) (-y)
  simpa only [min_neg_neg, neg_sub_neg, abs_sub_comm] using h

theorem gamma5Mass_start_bounds {C D : ℝ} (hCD : C ≤ D) (t : ℝ) :
    C ≤ gamma5MassSectionStart C D t ∧ gamma5MassSectionStart C D t ≤ D :=
  ⟨le_min hCD (le_max_left _ _), min_le_left _ _⟩

theorem gamma5Mass_start_lipschitz (C D x y : ℝ) :
    |gamma5MassSectionStart C D x - gamma5MassSectionStart C D y| ≤ |x - y| :=
  (gamma5Mass_min_lipschitz D (max C x) (max C y)).trans
    (gamma5Mass_max_lipschitz C x y)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainKernel

namespace Wu2008DoubleSieve

open Set Real Filter MeasureTheory

open scoped Classical Topology Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def gamma5GainLegal (t u : ℝ) : Prop := 2 * u ≤ 1 ∧ u + 2 * t ≤ 1

noncomputable def gamma5GainClip (s : ℝ) : ℝ := max 1 (min 3 s)

noncomputable def gamma5GainH (δ s : ℝ) : ℝ :=
  wuImprovementLimit true δ (gamma5GainClip s)

theorem gamma5Gain_clip_bounds (s : ℝ) : gamma5GainClip s ∈ Icc 1 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem gamma5Gain_clip_eq {s : ℝ} (hs : s ∈ Icc 1 3) : gamma5GainClip s = s := by
  simp only [gamma5GainClip, min_eq_right hs.2, max_eq_right hs.1]

theorem gamma5Gain_H_bounds {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) (s : ℝ) :
    0 ≤ gamma5GainH δ s ∧ gamma5GainH δ s ≤ 1 := by
  have hs := gamma5Gain_clip_bounds s
  have h := wuImprovementLimit_bounds hδ hδhi hs.1 (by linarith [hs.2])
  have he : wuUpperCoefficient (gamma5GainClip s) = 1 :=
    jr1965F_normalized_initial (by linarith [hs.1]) hs.2
  exact ⟨h.1, h.2.1.trans_eq he⟩

theorem gamma5Gain_H_antitone {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    Antitone (gamma5GainH δ) := by
  intro s t hst
  exact wuImprovementLimit_upper_antitone_initial hδ hδhi
    (gamma5Gain_clip_bounds s) (gamma5Gain_clip_bounds t)
    (max_le_max_left _ (min_le_min_left _ hst))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5MassPrimeFinite

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

noncomputable def gamma5MassPrimes (R A B : ℝ) : Finset ℕ :=
  primesIcc (R ^ A) (R ^ B)

theorem gamma5Mass_coordinate_mem_iff {R A B : ℝ} (hR : 1 < R) (p : ℕ) :
    p ∈ gamma5MassPrimes R A B ↔
      p.Prime ∧ A ≤ gamma5MassCoordinate R p ∧ gamma5MassCoordinate R p ≤ B := by
  have hR0 : 0 < R := by linarith
  rw [gamma5MassPrimes, mem_primesIcc (rpow_nonneg hR0.le _)]
  constructor
  · rintro ⟨hp, hlo, hhi⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hl := log_le_log (rpow_pos_of_pos hR0 _) hlo
    have hu := log_le_log hp0 hhi
    rw [log_rpow hR0] at hl hu
    exact ⟨hp, (le_div_iff₀ (log_pos hR)).mpr hl, (div_le_iff₀ (log_pos hR)).mpr hu⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    refine ⟨hp, ?_, ?_⟩
    · apply (log_le_log_iff (rpow_pos_of_pos hR0 _) hp0).mp
      rw [log_rpow hR0]
      exact (le_div_iff₀ (log_pos hR)).mp hlo
    · apply (log_le_log_iff hp0 (rpow_pos_of_pos hR0 _)).mp
      rw [log_rpow hR0]
      exact (div_le_iff₀ (log_pos hR)).mp hhi

theorem gamma5Mass_coordinate_le_iff {R : ℝ} {p q : ℕ}
    (hR : 1 < R) (hp : p.Prime) (hq : q.Prime) :
    gamma5MassCoordinate R p ≤ gamma5MassCoordinate R q ↔ p ≤ q := by
  unfold gamma5MassCoordinate
  rw [div_le_div_iff_of_pos_right (log_pos hR),
    log_le_log_iff (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)]
  exact_mod_cast Iff.rfl

theorem gamma5Mass_divisor_deletion {N : ℕ} {α M : ℝ}
    (hN : 1 < N) (hα : 0 < α) (hM : 0 ≤ M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ α ≤ (p : ℝ))
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, |g p| ≤ M / p) :
    |(∑ p ∈ P, g p) - ∑ p ∈ P.filter (fun p => p.Coprime N), g p| ≤
      M / (α * (N : ℝ) ^ α) := by
  let E := P.filter (fun p => ¬p.Coprime N)
  have he : (∑ p ∈ P, g p) - ∑ p ∈ P.filter (fun p => p.Coprime N), g p =
      ∑ p ∈ E, g p := by
    have h := sum_filter_add_sum_filter_not P (fun p => p.Coprime N) g
    dsimp [E]
    linarith
  have hsub : E ⊆ largePrimeDivisors N ((N : ℝ) ^ α) := by
    intro p hp
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    obtain ⟨hpp, hlo⟩ := hP p hp
    exact mem_largePrimeDivisors.mpr
      ⟨hpp, by simpa only [hpp.coprime_iff_not_dvd, not_not] using hc, by omega, hlo⟩
  have hcard : (E.card : ℝ) ≤ 1 / α :=
    (show (E.card : ℝ) ≤ (largePrimeDivisors N ((N : ℝ) ^ α)).card by
      exact_mod_cast Finset.card_le_card hsub).trans
        (largePrimeDivisors_card_le_inv hN (by omega) le_rfl hα)
  have hpow : 0 < (N : ℝ) ^ α := rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  rw [he]
  calc
    _ ≤ ∑ p ∈ E, |g p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ E, M / (N : ℝ) ^ α := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).1
      exact (hg p hp').trans
        (div_le_div_of_nonneg_left hM hpow (hP p hp').2)
    _ = (E.card : ℝ) * (M / (N : ℝ) ^ α) := by simp
    _ ≤ (1 / α) * (M / (N : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5MassLabels

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

theorem gamma5Mass_support_geometry {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) {d : ℕ}
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ (N : ℝ) ^ wuLocalExponent k δ ≤ (N : ℝ) ^ (1 / 2 - δ) / d ∧
      1 < (N : ℝ) ^ (1 / 2 - δ) / d ∧
      0 < gamma5MassOldWeight N d ((N : ℝ) ^ (1 / 2 - δ)) := by
  have h := wuLocal_support_bounds (by omega) hδ hδhi hb.2.2.2.2.1
    ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
  have hR : 1 < (N : ℝ) ^ (1 / 2 - δ) / d :=
    (one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
      (wuLocalExponent_pos k hδ hδhi)).trans_le h.2.2
  refine ⟨h.1, h.2.2, hR, ?_⟩
  exact div_pos (wuSingularSeries_pos _ (Nat.mul_pos h.1 (by omega)))
    (mul_pos (by exact_mod_cast Nat.totient_pos.mpr h.1) (log_pos hR))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5MassMain

namespace Wu2008DoubleSieve

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open scoped Classical Topology Interval

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem gamma5Mass_theta_eq {i : ℕ} (N : ℕ) (Q : ℝ) (W : Fin i → Finset ℕ) :
    boxTheta N Q W = 4 * logarithmicIntegral N *
      ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * gamma5MassOldWeight N d Q := by
  simp only [boxTheta, gamma5MassOldWeight, mul_div_assoc]

theorem gamma5Mass_theta_nonneg {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    0 ≤ boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 (by norm_num)
      (by exact_mod_cast hN)
  rw [gamma5Mass_theta_eq]
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro d hd
  exact mul_nonneg (Nat.cast_nonneg _) (gamma5Mass_support_geometry hN hδ hδhi hb hd).2.2.2.le

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Gamma5GainCell

namespace Wu2008DoubleSieve

open Finset Set Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def gamma5GainCell {i : ℕ} (N : ℕ) (Δ P Q : ℝ)
    (W : Fin i → Finset ℕ) : Finset Gamma5ClassicalLabel :=
  boxConvolutionSupport W ×ˢ (primeWindow N (P / Δ) P ×ˢ primeWindow N (Q / Δ) Q)

theorem gamma5Gain_double_sum {i : ℕ} (W : Fin i → Finset ℕ) (P Q : Finset ℕ)
    (F : ℕ → ℝ) :
    (∑ m ∈ boxConvolutionSupport (Fin.cons P (Fin.cons Q W)),
      (convolutionCoeff (Fin.cons P (Fin.cons Q W)) m : ℝ) * F m) =
    ∑ x ∈ boxConvolutionSupport W ×ˢ (P ×ˢ Q),
      (convolutionCoeff W x.1 : ℝ) * F (gamma5ClassicalProduct x) := by
  rw [boxConvolution_sum_cons P (Fin.cons Q W),
    boxConvolution_sum_cons Q W, sum_product]
  apply sum_congr rfl
  intro d _
  rw [sum_product]
  simp only [mul_sum, gamma5ClassicalProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [show d * q * p = d * p * q by ring]

theorem gamma5Gain_sorted_two {i k N : ℕ} {δ Δ P Q : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V)
    (hQlo : ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / 10 : ℝ) ≤ Q)
    (hQhi : Q ≤ ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / 2 : ℝ))
    (hPlo : ((N : ℝ) ^ (1 / 2 - δ) / ((∏ j, V j) * Q)) ^ (1 / 10 : ℝ) ≤ P)
    (hPhi : P ≤ ((N : ℝ) ^ (1 / 2 - δ) / ((∏ j, V j) * Q)) ^ (1 / 2 : ℝ)) :
    ∃ U : Fin (i + 2) → ℝ,
      wuSourceBox (k + 2) δ N (i + 2) Δ U ∧
      ∀ F : ℕ → ℝ,
        (∑ m ∈ boxConvolutionSupport (convolutionWuWindows N Δ U),
          (convolutionCoeff (convolutionWuWindows N Δ U) m : ℝ) * F m) =
        ∑ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
          (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
            F (gamma5ClassicalProduct x) := by
  obtain ⟨e, he, _⟩ := wuSourceBox_sorted_insertion_convolution hN hδ hδhi hb
    (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 10) le_rfl hQlo hQhi
  have hp : (∏ j, (Fin.cons Q V ∘ e) j) = (∏ j, V j) * Q := by
    simp only [Function.comp_apply]
    rw [Equiv.prod_comp, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_comm]
  obtain ⟨f, hf, _⟩ := wuSourceBox_sorted_insertion_convolution (α := P) hN hδ hδhi he
    (by norm_num : (2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 10) le_rfl
    (by rw [hp]; exact hPlo) (by rw [hp]; exact hPhi)
  refine ⟨Fin.cons P (Fin.cons Q V ∘ e) ∘ f, hf, ?_⟩
  intro F
  simp only [convolutionWuWindows_permute, convolutionWuWindows_cons,
    boxConvolutionSupport_permute, convolutionCoeff_permute]
  rw [boxConvolution_sum_cons]
  simp only [boxConvolutionSupport_permute, convolutionCoeff_permute]
  rw [← boxConvolution_sum_cons]
  exact gamma5Gain_double_sum _ _ _ _

theorem gamma5Gain_cell_theta {i N : ℕ} {δ Δ P Q : ℝ}
    {V : Fin i → ℝ} {U : Fin (i + 2) → ℝ}
    (hU : ∀ F : ℕ → ℝ,
      (∑ m ∈ boxConvolutionSupport (convolutionWuWindows N Δ U),
        (convolutionCoeff (convolutionWuWindows N Δ U) m : ℝ) * F m) =
      ∑ x ∈ gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V),
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) * F (gamma5ClassicalProduct x)) :
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ U) =
      gamma5ClassicalMainMass N δ (convolutionWuWindows N Δ V)
        (gamma5GainCell N Δ P Q (convolutionWuWindows N Δ V)) := by
  unfold boxTheta gamma5ClassicalMainMass
  simp only [mul_div_assoc]
  rw [hU]

end Wu2008DoubleSieve

end
