import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart069
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart071

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSieveGeometry

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSieve

open Finset SecondFunctionalUnitPrimeFibre HighUnitPrimeOutput

abbrev Profile (n : ℕ) (R : ℕ → ℝ) := Σ d : ℕ, Fin n → primeSlabPrimes (R d)

def cofactor {n : ℕ} {R : ℕ → ℝ} (c : Profile n R) : ℕ :=
  c.1 * freeProduct c.2

noncomputable def lower {n : ℕ} {R : ℕ → ℝ} (j : Fin n) (c : Profile n R) : ℝ :=
  (c.2 j).val

noncomputable def upper {n : ℕ} {R : ℕ → ℝ} (N : ℕ) (b : ℕ → ℝ)
    (c : Profile n R) : ℝ := min (R c.1 ^ b c.1) ((N : ℝ) / cofactor c)

noncomputable def family {i n : ℕ} {R : ℕ → ℝ} (N : ℕ)
    (W : Fin i → Finset ℕ) (P : ∀ d, Finset (Fin n → primeSlabPrimes (R d)))
    (j : Fin n) (b : ℕ → ℝ) : Finset (Profile n R) :=
  ((boxConvolutionSupport W).sigma P).filter fun c => lower j c ≤ upper N b c

@[simp] theorem mem_family {i n N : ℕ} {R b : ℕ → ℝ}
    {W : Fin i → Finset ℕ} {P : ∀ d, Finset (Fin n → primeSlabPrimes (R d))}
    {j : Fin n} {c : Profile n R} :
    c ∈ family N W P j b ↔ c.1 ∈ boxConvolutionSupport W ∧ c.2 ∈ P c.1 ∧
      lower j c ≤ upper N b c := by
  simp [family, and_assoc]

theorem cofactor_pos {n : ℕ} {R : ℕ → ℝ} (c : Profile n R)
    (hd : 0 < c.1) (hR : 1 < R c.1) : 0 < cofactor c := by
  apply Nat.mul_pos hd
  exact_mod_cast (show (0 : ℝ) < (freeProduct c.2 : ℝ) by
    rw [freeProduct_cast]; exact prefixProduct_pos hR c.2)

theorem physical_interval {n N : ℕ} {R b : ℕ → ℝ} (j : Fin n) (c : Profile n R)
    (hd : 0 < c.1) (hR : 1 < R c.1) :
    physical (prefixProduct c.2) ((N : ℝ) / c.1) (c.2 j).val (R c.1 ^ b c.1) =
      fibre (lower j c) (upper N b c) := by
  rw [physical_eq (prefixProduct_pos hR c.2) (by positivity)
    (Real.rpow_nonneg (by linarith) _)]
  congr 1
  dsimp [upper, cofactor]
  rw [Nat.cast_mul, freeProduct_cast, div_div, min_comm]

theorem upper_nonneg {n N : ℕ} {R b : ℕ → ℝ} (c : Profile n R)
    (hR : 1 < R c.1) : 0 ≤ upper N b c := by
  apply le_min
  · exact Real.rpow_nonneg (by linarith) _
  · positivity

theorem sum_interval {i n N : ℕ} {R b : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (P : ∀ d, Finset (Fin n → primeSlabPrimes (R d)))
    (j : Fin n) (f : Profile n R → ℕ → ℝ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d) :
    (∑ d ∈ boxConvolutionSupport W, ∑ g ∈ P d,
      ∑ q ∈ physical (prefixProduct g) ((N : ℝ)/d) (g j).val (R d ^ b d), f ⟨d,g⟩ q) =
    ∑ c ∈ family N W P j b, ∑ q ∈ fibre (lower j c) (upper N b c), f c q := by
  rw [family, sum_filter]
  rw [sum_sigma']
  apply sum_congr rfl
  intro c hc
  have hdW := (mem_sigma.mp hc).1
  rw [physical_interval j c (hd c.1 hdW) (hR c.1 hdW)]
  split_ifs with h
  · rfl
  · rw [fibre_empty (upper_nonneg c (hR c.1 hdW)) (le_of_lt (lt_of_not_ge h)), sum_empty]

theorem interval_eq_profile {N A : ℕ} {l u : ℝ} (hA : 0 < A)
    (hl : 2 ≤ l) (hlu : l ≤ u) (hu : (A : ℝ) * u ≤ N) :
    fibre l u = omega3ProfilePrimes N l u := by
  have hu0 : 0 ≤ u := by linarith
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have huN : u ≤ N := (le_mul_of_one_le_left hu0 hA1).trans hu
  ext q
  rw [mem_fibre hu0, omega3ProfilePrimes, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have : q ≤ N := by exact_mod_cast h.2.2.trans huN
    omega
  · exact fun h => h.2

noncomputable def family20 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (R a2 a3 b : ℕ → ℝ) : Finset (Profile 4 R) :=
  family N W (fun d => HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d)) (Fin.last 3) b

noncomputable def family21 {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (R a3 b : ℕ → ℝ) : Finset (Profile 5 R) :=
  family N W (fun d => HighUnit.primePrefix21 (R d) (a3 d) (b d)) (Fin.last 4) b

theorem weighted_card_interval {i n N : ℕ} {R b : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (P : ∀ d, Finset (Fin n → primeSlabPrimes (R d)))
    (j : Fin n) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * ∑ g ∈ P d,
      ((physical (prefixProduct g) ((N : ℝ)/d) (g j).val (R d ^ b d)).card : ℝ)) =
    ∑ c ∈ family N W P j b, (convolutionCoeff W c.1 : ℝ) *
      ((fibre (lower j c) (upper N b c)).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_comm, mul_sum, sum_mul] using
    sum_interval W P j (fun c _ => (convolutionCoeff W c.1 : ℝ)) hd hR

theorem weighted_filtered_interval {i n N : ℕ} {R b : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (P : ∀ d, Finset (Fin n → primeSlabPrimes (R d)))
    (j : Fin n) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d) :
    (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) * ∑ g ∈ P d,
      ((filteredPhysical N d g j (R d ^ b d)).card : ℝ)) =
    ∑ c ∈ family N W P j b, (convolutionCoeff W c.1 : ℝ) *
      (((fibre (lower j c) (upper N b c)).filter
        (fun q => (N - cofactor c * q).Prime)).card : ℝ) := by
  have h := sum_interval (N := N) (b := b) W P j
    (fun c q => if (N - cofactor c * q).Prime then (convolutionCoeff W c.1 : ℝ) else 0) hd hR
  simpa only [filteredPhysical, cofactor, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_comm, mul_sum, sum_mul] using h

theorem boxedSigma20_interval {i N : ℕ} {δ : ℝ}
    (W : Fin i → Finset ℕ) (a2 a3 b : ℕ → ℝ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < (N : ℝ) ^ (1/2-δ)/d) :
    HighUnit.boxedSigma20 N δ W a2 a3 b =
    ∑ c ∈ family20 N W (fun d => (N : ℝ) ^ (1/2-δ)/d) a2 a3 b,
      (convolutionCoeff W c.1 : ℝ) *
        ((fibre (lower (Fin.last 3) c) (upper N b c)).card : ℝ) :=
  weighted_card_interval W _ (Fin.last 3) hd hR

theorem boxedSigma21_interval {i N : ℕ} {δ : ℝ}
    (W : Fin i → Finset ℕ) (a3 b : ℕ → ℝ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < (N : ℝ) ^ (1/2-δ)/d) :
    HighUnit.boxedSigma21 N δ W a3 b =
    ∑ c ∈ family21 N W (fun d => (N : ℝ) ^ (1/2-δ)/d) a3 b,
      (convolutionCoeff W c.1 : ℝ) *
        ((fibre (lower (Fin.last 4) c) (upper N b c)).card : ℝ) :=
  weighted_card_interval W _ (Fin.last 4) hd hR

theorem envelope20_interval {i N : ℕ} (W : Fin i → Finset ℕ) (R a2 a3 b : ℕ → ℝ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d) :
    envelope20 N W R a2 a3 b =
    ∑ c ∈ family20 N W R a2 a3 b, (convolutionCoeff W c.1 : ℝ) *
      (((fibre (lower (Fin.last 3) c) (upper N b c)).filter
        (fun q => (N - cofactor c * q).Prime)).card : ℝ) :=
  weighted_filtered_interval W _ (Fin.last 3) hd hR

theorem envelope21_interval {i N : ℕ} (W : Fin i → Finset ℕ) (R a3 b : ℕ → ℝ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (hR : ∀ d ∈ boxConvolutionSupport W, 1 < R d) :
    envelope21 N W R a3 b =
    ∑ c ∈ family21 N W R a3 b, (convolutionCoeff W c.1 : ℝ) *
      (((fibre (lower (Fin.last 4) c) (upper N b c)).filter
        (fun q => (N - cofactor c * q).Prime)).card : ℝ) :=
  weighted_filtered_interval W _ (Fin.last 4) hd hR

def selected {n : ℕ} {R : ℕ → ℝ} (c : Profile n R) (j : Fin n) : ℕ := (c.2 j).val

theorem selected_dvd {n : ℕ} {R : ℕ → ℝ} (c : Profile n R) (j : Fin n) :
    selected c j ∣ cofactor c :=
  (dvd_prod_of_mem (fun j => (c.2 j).val) (mem_univ j)).trans (dvd_mul_left _ _)

theorem selected_lower {i k n N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hb : wuSourceBox k δ N i Δ V)
    (c : Profile n (fun d => (N : ℝ) ^ (1/2-δ)/d))
    (hd : c.1 ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) (j : Fin n) :
    (selected c j).Prime ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ selected c j := by
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hm := (LiLiuPrereqBuchstab.mem_primesIcc
    (Real.rpow_nonneg (by linarith : 0 ≤ (N : ℝ) ^ (1/2-δ)/c.1) _)).mp (c.2 j).property
  refine ⟨hm.1, le_trans ?_ hm.2.1⟩
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) hg.1
    (by norm_num : (0 : ℝ) ≤ 1/10)
  simpa only [← Real.rpow_mul (Nat.cast_nonneg N), div_eq_mul_inv, one_mul] using hp

structure Geometry {n : ℕ} {R : ℕ → ℝ} (N : ℕ) (η : ℝ) (b : ℕ → ℝ)
    (j : Fin n) (c : Profile n R) : Prop where
  positive : 0 < cofactor c
  le_N : cofactor c ≤ N
  power_lower : (N : ℝ) ^ η ≤ cofactor c
  power_upper : (cofactor c : ℝ) ≤ (N : ℝ) ^ (1-η)
  lower_two : 2 ≤ lower j c
  feasible : lower j c ≤ upper N b c
  physical : (cofactor c : ℝ) * upper N b c ≤ N
  selected_large : ∀ t, (selected c t).Prime ∧ selected c t ∣ cofactor c ∧
    (N : ℝ) ^ η ≤ selected c t

theorem source_profile_geometry {i k n N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hb : wuSourceBox k δ N i Δ V)
    (P : ∀ d : ℕ, Finset (Fin n → primeSlabPrimes ((N : ℝ) ^ (1/2-δ)/d)))
    (j : Fin n) (b : ℕ → ℝ)
    {c : Profile n (fun d => (N : ℝ) ^ (1/2-δ)/d)}
    (hc : c ∈ family N (convolutionWuWindows N Δ V) P j b) :
    Geometry N (wuLocalExponent k δ / 10) b j c := by
  obtain ⟨hd, _, hf⟩ := mem_family.mp hc
  have hR := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hd0 : 0 < c.1 := boxConvolutionSupport_pos
    (fun j q hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hA := cofactor_pos c hd0 hR
  have hAr : (0 : ℝ) < cofactor c := by exact_mod_cast hA
  have hsel := selected_lower hN hδ hδhi hb c hd
  have htwo : 2 ≤ lower j c := by
    change (2 : ℝ) ≤ (selected c j : ℝ)
    exact_mod_cast (hsel j).1.two_le
  have hsize : (cofactor c : ℝ) * upper N b c ≤ N := by
    have hu : upper N b c ≤ (N : ℝ) / cofactor c := min_le_right _ _
    have h := (le_div_iff₀ hAr).mp hu
    exact (mul_comm _ _).trans_le h
  have hprod : cofactor c * selected c j ≤ N := by
    have hp : (cofactor c : ℝ) * (selected c j : ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_left hf hAr.le).trans hsize
    exact_mod_cast hp
  have heN : cofactor c ≤ N := (Nat.le_mul_of_pos_right _ (hsel j).1.pos).trans hprod
  refine ⟨hA, heN, (hsel j).2.trans ?_, omega3_cofactor_power_gap (by omega) (hsel j).2 hprod,
    htwo, hf, hsize, fun t => ⟨(hsel t).1, selected_dvd c t, (hsel t).2⟩⟩
  exact_mod_cast Nat.le_of_dvd hA (selected_dvd c j)

theorem product_rough {n : ℕ} {g : Fin n → ℕ} {Y : ℝ}
    (hg : ∀ j, (g j).Prime ∧ Y ≤ (g j : ℝ)) {q : ℕ} (hq : q.Prime)
    (hd : q ∣ ∏ j, g j) : Y ≤ (q : ℝ) := by
  have aux : ∀ s : Finset (Fin n), q ∣ ∏ j ∈ s, g j → Y ≤ (q : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty]; intro h; exact (hq.not_dvd_one h).elim
    | @insert a s ha ih =>
      rw [prod_insert ha]
      intro h
      rcases hq.dvd_mul.mp h with h | h
      · have he : q = g a := ((Nat.dvd_prime (hg a).1).mp h).resolve_left hq.ne_one
        exact he ▸ (hg a).2
      · exact ih h
  exact aux univ hd

theorem source_profile_rough {i k n N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hb : wuSourceBox k δ N i Δ V)
    (hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ))
    (c : Profile n (fun d => (N : ℝ) ^ (1/2-δ)/d))
    (hd : c.1 ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    ∀ q, q.Prime → q ∣ cofactor c → (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
  intro q hq hqc
  rcases hq.dvd_mul.mp hqc with h | h
  · exact omega3_support_prime_lower _ hW hd hq h
  · exact product_rough (selected_lower hN hδ hδhi hb c hd) hq h

theorem source_geometry (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      (∀ j q, q ∈ convolutionWuWindows N Δ V j →
        q.Prime ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ)) ∧
      ∀ (n : ℕ) (P : ∀ d : ℕ, Finset (Fin n → primeSlabPrimes ((N : ℝ) ^ (1/2-δ)/d)))
        (j : Fin n) (b : ℕ → ℝ),
        ∀ c ∈ family N (convolutionWuWindows N Δ V) P j b,
          Geometry N (wuLocalExponent k δ / 10) b j c ∧
          ∀ q, q.Prime → q ∣ cofactor c → (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
  obtain ⟨T, hT, hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T, hT, ?_⟩
  intro N hN i Δ V hb
  have hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ) :=
    fun j q hq => ⟨(hw N hN i Δ V hb j q hq).1, (hw N hN i Δ V hb j q hq).2.2⟩
  refine ⟨hW, ?_⟩
  intro n P j b c hc
  exact ⟨source_profile_geometry (by omega) hδ hδhi hb P j b hc,
    source_profile_rough (by omega) hδ hδhi hb hW c (mem_family.mp hc).1⟩

noncomputable def intervalMass {i n : ℕ} {R : ℕ → ℝ} (N : ℕ)
    (W : Fin i → Finset ℕ) (L : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) : ℝ :=
  ∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) * ((fibre (lower j c) (upper N b c)).card : ℝ)

noncomputable def outputMass {i n : ℕ} {R : ℕ → ℝ} (N : ℕ)
    (W : Fin i → Finset ℕ) (L : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) : ℝ :=
  ∑ c ∈ L, (convolutionCoeff W c.1 : ℝ) *
    (((fibre (lower j c) (upper N b c)).filter (fun q => (N-cofactor c*q).Prime)).card : ℝ)

theorem source_dictionary {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hb : wuSourceBox k δ N i Δ V)
    (a2 a3 b : ℕ → ℝ) :
    let W := convolutionWuWindows N Δ V
    let R := fun d : ℕ => (N : ℝ) ^ (1/2-δ)/d
    HighUnit.boxedSigma20 N δ W a2 a3 b = intervalMass N W (family20 N W R a2 a3 b) (Fin.last 3) b ∧
    HighUnit.boxedSigma21 N δ W a3 b = intervalMass N W (family21 N W R a3 b) (Fin.last 4) b ∧
    envelope20 N W R a2 a3 b = outputMass N W (family20 N W R a2 a3 b) (Fin.last 3) b ∧
    envelope21 N W R a3 b = outputMass N W (family21 N W R a3 b) (Fin.last 4) b := by
  have hd : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V), 0 < d :=
    fun _ hd => boxConvolutionSupport_pos (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hR : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      1 < (N : ℝ) ^ (1/2-δ)/d := fun _ hd => (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  exact ⟨boxedSigma20_interval _ _ _ _ hd hR, boxedSigma21_interval _ _ _ hd hR,
    envelope20_interval _ _ _ _ _ hd hR, envelope21_interval _ _ _ _ hd hR⟩

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSieveMultiplicity

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSieve

open Finset SecondFunctionalUnitPrimeFibre HighUnitPrimeOutput

theorem profile_ext {n : ℕ} {R : ℕ → ℝ} {c c' : Profile n R}
    (hd : c.1 = c'.1) (hg : selected c = selected c') : c = c' := by
  rcases c with ⟨d,g⟩
  rcases c' with ⟨d',g'⟩
  dsimp only at hd
  subst d'
  have he : g = g' := by
    funext j
    exact Subtype.ext (congr_fun hg j)
  subst g'
  rfl

theorem weighted_fibre_le {i k n N e : ℕ} {η : ℝ} {R : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R))
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ) ^ η ≤ (p : ℝ))
    (hprod : ∀ c ∈ S, cofactor c = e)
    (ht : ∀ c ∈ S, ∀ j, (selected c j).Prime ∧ selected c j ∣ e ∧
      (N : ℝ) ^ η ≤ (selected c j : ℝ)) :
    (∑ c ∈ S, (convolutionCoeff W c.1 : ℝ)) ≤ (max 1 (1/η)) ^ (k+n) := by
  let L := S.sigma fun c => (Fintype.piFinset W).filter fun t => ∏ j, t j = c.1
  let labels (a : Σ _ : Profile n R, Fin i → ℕ) : Fin (i+n) → ℕ :=
    Fin.append a.2 (selected a.1)
  have hinj : Set.InjOn labels L := by
    intro a ha a' ha' hh
    obtain ⟨_, _, hatp⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    obtain ⟨_, _, hatp'⟩ := mem_sigma.mp ha' |>.imp_right mem_filter.mp
    have htt : a.2 = a'.2 := by
      funext j
      simpa only [labels, Fin.append_left] using congr_fun hh (Fin.castAdd n j)
    have hs : selected a.1 = selected a'.1 := by
      funext j
      simpa only [labels, Fin.append_right] using congr_fun hh (Fin.natAdd i j)
    have hd : a.1.1 = a'.1.1 :=
      hatp.symm.trans ((congrArg (fun t : Fin i → ℕ => ∏ j, t j) htt).trans hatp')
    exact Sigma.ext (profile_ext hd hs) (heq_of_eq htt)
  have hcard := omega3_prime_labels_card_le L labels hinj hN he heN hη (by
    intro a ha j
    obtain ⟨hc, htW, htd⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hw := hW j (a.2 j) (Fintype.mem_piFinset.mp htW j)
      have hd : a.1.1 ∣ e := by
        rw [← hprod _ hc]
        exact dvd_mul_right _ _
      simpa only [labels, Fin.append_left] using
        (show (a.2 j).Prime ∧ a.2 j ∣ e ∧ (N : ℝ) ^ η ≤ (a.2 j : ℝ) from
          ⟨hw.1, ((htd ▸ dvd_prod_of_mem a.2 (mem_univ j))).trans hd, hw.2⟩)
    · simpa only [labels, Fin.append_right] using ht _ hc j)
  have heq : (L.card : ℝ) = ∑ c ∈ S, (convolutionCoeff W c.1 : ℝ) := by
    simp only [L, card_sigma, Nat.cast_sum, convolutionCoeff]
  rw [heq] at hcard
  exact hcard.trans ((pow_le_pow_left₀ (by positivity) (le_max_right 1 (1/η)) _).trans
    (pow_le_pow_right₀ (le_max_left 1 (1/η)) (Nat.add_le_add_right hik n)))

theorem source_fibres (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      (∀ j q, q ∈ convolutionWuWindows N Δ V j →
        q.Prime ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ)) ∧
      ∀ (n : ℕ) (P : ∀ d : ℕ, Finset (Fin n → primeSlabPrimes ((N : ℝ) ^ (1/2-δ)/d)))
        (j : Fin n) (b : ℕ → ℝ),
        (∀ c ∈ family N (convolutionWuWindows N Δ V) P j b,
          Geometry N (wuLocalExponent k δ / 10) b j c ∧
          ∀ q, q.Prime → q ∣ cofactor c → (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ (q : ℝ)) ∧
        (∀ e, (∑ c ∈ (family N (convolutionWuWindows N Δ V) P j b).filter
          (fun c => cofactor c = e), (convolutionCoeff (convolutionWuWindows N Δ V) c.1 : ℝ)) ≤
          (max 1 (1/(wuLocalExponent k δ / 10))) ^ (k+n)) := by
  obtain ⟨T, hT, hw⟩ := source_geometry k hδ hδhi
  refine ⟨T, hT, ?_⟩
  intro N hN i Δ V hb
  obtain ⟨hW, hG⟩ := hw N hN i Δ V hb
  refine ⟨hW, ?_⟩
  intro n P j b
  refine ⟨hG n P j b, ?_⟩
  intro e
  by_cases hn : ((family N (convolutionWuWindows N Δ V) P j b).filter
      (fun c => cofactor c = e)).Nonempty
  · obtain ⟨c, hc⟩ := hn
    obtain ⟨hc, he⟩ := mem_filter.mp hc
    have hg := (hG n P j b c hc).1
    apply weighted_fibre_le _ _ hb.1 (by omega) (he ▸ hg.positive) (he ▸ hg.le_N)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · exact fun _ hc => (mem_filter.mp hc).2
    · intro c hc t
      obtain ⟨hc, he⟩ := mem_filter.mp hc
      have ht := (hG n P j b c hc).1.selected_large t
      exact ⟨ht.1, he ▸ ht.2.1, ht.2.2⟩
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) _

theorem coefficient_pos {i n N : ℕ} {R b : ℕ → ℝ}
    {W : Fin i → Finset ℕ} {P : ∀ d, Finset (Fin n → primeSlabPrimes (R d))}
    {j : Fin n} {c : Profile n R} (hc : c ∈ family N W P j b) :
    0 < convolutionCoeff W c.1 := mem_boxConvolutionSupport.mp (mem_family.mp hc).1

def FamilyFacts {i n : ℕ} {R : ℕ → ℝ} (k N : ℕ) (η : ℝ)
    (W : Fin i → Finset ℕ) (L : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) : Prop :=
  (∀ c ∈ L, Geometry N η b j c ∧ ∀ q, q.Prime → q ∣ cofactor c → (N : ℝ)^η ≤ (q : ℝ)) ∧
  (∀ e, (∑ c ∈ L.filter (fun c => cofactor c = e), (convolutionCoeff W c.1 : ℝ)) ≤
    (max 1 (1/η)) ^ (k+n))

theorem input_geometry {n N : ℕ} {η : ℝ} {R b : ℕ → ℝ} {j : Fin n} {c : Profile n R}
    (hg : Geometry N η b j c) {q : ℕ} (hq : q ∈ fibre (lower j c) (upper N b c)) :
    q.Prime ∧ (N : ℝ)^η ≤ (q : ℝ) ∧ 0 < cofactor c*q ∧ cofactor c*q ≤ N := by
  have hu : 0 ≤ upper N b c := by linarith [hg.lower_two, hg.feasible]
  obtain ⟨hp, hl, hhi⟩ := (mem_fibre hu).mp hq
  have hlow : (N : ℝ)^η ≤ lower j c := (hg.selected_large j).2.2
  refine ⟨hp, hlow.trans hl.le, Nat.mul_pos hg.positive hp.pos, ?_⟩
  have h : (cofactor c : ℝ) * q ≤ N :=
    (mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)).trans hg.physical
  exact_mod_cast h

noncomputable def smallInputs {n : ℕ} {R : ℕ → ℝ} (N Z : ℕ)
    (j : Fin n) (b : ℕ → ℝ) (c : Profile n R) : Finset ℕ :=
  (fibre (lower j c) (upper N b c)).filter fun q =>
    (N-cofactor c*q).Prime ∧ N-cofactor c*q ≤ Z

noncomputable def smallOutputMass {i n : ℕ} {R : ℕ → ℝ} (N Z : ℕ)
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) : ℝ :=
  ∑ c ∈ S, (convolutionCoeff W c.1 : ℝ) * ((smallInputs N Z j b c).card : ℝ)

theorem small_output_le {i k n N Z : ℕ} {η : ℝ} {R b : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R)) (j : Fin n)
    (hik : i ≤ k) (hN : 1 < N) (hη : 0 < η) (hZ : Z < N)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ (p : ℝ))
    (hG : ∀ c ∈ S, Geometry N η b j c) :
    smallOutputMass N Z W S j b ≤ (max 1 (1/η)) ^ (k+n+1) * Z := by
  let L := S.sigma fun c =>
    ((Fintype.piFinset W).filter fun t => ∏ j, t j = c.1) ×ˢ smallInputs N Z j b c
  let labels (a : Σ _ : Profile n R, (Fin i → ℕ) × ℕ) : Fin (i+n+1) → ℕ :=
    Fin.append (Fin.append a.2.1 (selected a.1)) (fun _ : Fin 1 => a.2.2)
  let out (a : Σ _ : Profile n R, (Fin i → ℕ) × ℕ) : ℕ := cofactor a.1 * a.2.2
  let E := (Icc 1 Z).image (fun ell => N-ell)
  have hinj : Set.InjOn (fun a => (out a, labels a)) L := by
    intro a ha a' ha' hh
    have hh := congrArg Prod.snd hh
    obtain ⟨_, hat, _⟩ := mem_sigma.mp ha |>.imp_right mem_product.mp
    obtain ⟨_, hat', _⟩ := mem_sigma.mp ha' |>.imp_right mem_product.mp
    have htt : a.2.1 = a'.2.1 := by
      funext t
      simpa only [labels, Fin.append_left] using congr_fun hh (Fin.castAdd 1 (Fin.castAdd n t))
    have hs : selected a.1 = selected a'.1 := by
      funext t
      simpa only [labels, Fin.append_left, Fin.append_right] using
        congr_fun hh (Fin.castAdd 1 (Fin.natAdd i t))
    have hq : a.2.2 = a'.2.2 := by
      simpa only [labels, Fin.append_right] using congr_fun hh (Fin.natAdd (i+n) 0)
    have hd : a.1.1 = a'.1.1 := (mem_filter.mp hat).2.symm.trans
      ((congrArg (fun t : Fin i → ℕ => ∏ j, t j) htt).trans (mem_filter.mp hat').2)
    exact Sigma.ext (profile_ext hd hs) (heq_of_eq (Prod.ext htt hq))
  have hinput (a : Σ _ : Profile n R, (Fin i → ℕ) × ℕ) (ha : a ∈ L) :
      a.2.2 ∈ smallInputs N Z j b a.1 ∧
      a.2.2.Prime ∧ (N : ℝ)^η ≤ (a.2.2 : ℝ) ∧ 0 < out a ∧ out a ≤ N := by
    obtain ⟨hc, _, hq⟩ := mem_sigma.mp ha |>.imp_right mem_product.mp
    exact ⟨hq, input_geometry (hG a.1 hc) (mem_filter.mp hq).1⟩
  have hcard := omega3_labels_card_le_outputs L out labels E hinj (by
    intro a ha
    obtain ⟨hq, _, _, _, hmN⟩ := hinput a ha
    have hs := (mem_filter.mp hq).2
    apply mem_image.mpr
    refine ⟨N-out a, mem_Icc.mpr ⟨hs.1.pos, hs.2⟩, ?_⟩
    exact Nat.sub_sub_self hmN) hN hη (by
      intro a ha
      have hmN := (hinput a ha).2.2.2.2
      have hsmall := (mem_filter.mp (hinput a ha).1).2.2
      have hpos : 0 < N - (N-out a) := Nat.sub_pos_of_lt (lt_of_le_of_lt hsmall hZ)
      rw [Nat.sub_sub_self hmN] at hpos
      exact ⟨hpos, hmN⟩) (by
    intro a ha t
    obtain ⟨hc, htW, _⟩ := mem_sigma.mp ha |>.imp_right mem_product.mp
    obtain ⟨htW, htd⟩ := mem_filter.mp htW
    have hAo : cofactor a.1 ∣ out a := dvd_mul_right _ _
    refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
      · have hw := hW t (a.2.1 t) (Fintype.mem_piFinset.mp htW t)
        have hd : a.1.1 ∣ cofactor a.1 := dvd_mul_right _ _
        simpa only [labels, Fin.append_left] using
          (show (a.2.1 t).Prime ∧ a.2.1 t ∣ out a ∧ (N : ℝ)^η ≤ (a.2.1 t : ℝ) from
            ⟨hw.1, ((htd ▸ dvd_prod_of_mem a.2.1 (mem_univ t)).trans hd).trans hAo, hw.2⟩)
      · have hs := (hG a.1 hc).selected_large t
        simpa only [labels, Fin.append_left, Fin.append_right] using
          (show (selected a.1 t).Prime ∧ selected a.1 t ∣ out a ∧ (N : ℝ)^η ≤ selected a.1 t from
            ⟨hs.1, hs.2.1.trans hAo, hs.2.2⟩)
    · have hi := hinput a ha
      simpa only [labels, Fin.append_right] using
        (show a.2.2.Prime ∧ a.2.2 ∣ out a ∧ (N : ℝ)^η ≤ (a.2.2 : ℝ) from
          ⟨hi.2.1, dvd_mul_left _ _, hi.2.2.1⟩))
  have heq : (L.card : ℝ) = smallOutputMass N Z W S j b := by
    simp only [L, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul,
      smallOutputMass, convolutionCoeff]
  rw [heq] at hcard
  have hE : (E.card : ℝ) ≤ (Z : ℝ) := by
    exact_mod_cast (card_image_le.trans_eq (show (Icc 1 Z).card = Z by simp))
  have hpow : (1/η) ^ (i+n+1) ≤ (max 1 (1/η)) ^ (k+n+1) :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 (1/η)) _).trans
      (pow_le_pow_right₀ (le_max_left 1 (1/η)) (by omega))
  exact hcard.trans (mul_le_mul hpow hE (Nat.cast_nonneg _) (by positivity))

noncomputable def smallOutputMassReal {i n : ℕ} {R : ℕ → ℝ} (N : ℕ) (Z : ℝ)
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) : ℝ :=
  ∑ c ∈ S, (convolutionCoeff W c.1 : ℝ) *
    (((fibre (lower j c) (upper N b c)).filter
      (fun q => (N-cofactor c*q).Prime ∧ (N-cofactor c*q : ℕ) ≤ Z)).card : ℝ)

theorem small_real_eq_floor {i n N : ℕ} {R : ℕ → ℝ} {Z : ℝ} (hZ : 0 ≤ Z)
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R)) (j : Fin n) (b : ℕ → ℝ) :
    smallOutputMassReal N Z W S j b = smallOutputMass N ⌊Z⌋₊ W S j b := by
  simp only [smallOutputMassReal, smallOutputMass, smallInputs, Nat.le_floor_iff hZ]

theorem small_output_real_le {i k n N : ℕ} {η Z : ℝ} {R b : ℕ → ℝ}
    (W : Fin i → Finset ℕ) (S : Finset (Profile n R)) (j : Fin n)
    (hik : i ≤ k) (hN : 1 < N) (hη : 0 < η) (hZ0 : 0 ≤ Z) (hZ : Z < N)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ (p : ℝ))
    (hG : ∀ c ∈ S, Geometry N η b j c) :
    smallOutputMassReal N Z W S j b ≤ (max 1 (1/η)) ^ (k+n+1) * Z := by
  rw [small_real_eq_floor hZ0]
  have hf : ⌊Z⌋₊ < N := by exact_mod_cast (Nat.floor_le hZ0).trans_lt hZ
  exact (small_output_le W S j hik hN hη hf hW hG).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hZ0) (by positivity))

theorem source_mother_small_pair (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let W := convolutionWuWindows N Δ V
      let R := fun d : ℕ => (N : ℝ) ^ (1/2-δ)/d
      let a2 := fun _ : ℕ => 1/p.kappa2
      let a3 := fun _ : ℕ => 1/p.kappa3
      let b := fun _ : ℕ => 1/p.s
      let η := wuLocalExponent k δ / 10
      (∀ j q, q ∈ W j → q.Prime ∧ (N : ℝ)^η ≤ (q : ℝ)) ∧
      FamilyFacts k N η W (family20 N W R a2 a3 b) (Fin.last 3) b ∧
      FamilyFacts k N η W (family21 N W R a3 b) (Fin.last 4) b ∧
      (∀ Z : ℝ, 0 ≤ Z → Z < N →
        smallOutputMassReal N Z W (family20 N W R a2 a3 b) (Fin.last 3) b ≤
          (max 1 (1/η)) ^ (k+4+1) * Z ∧
        smallOutputMassReal N Z W (family21 N W R a3 b) (Fin.last 4) b ≤
          (max 1 (1/η)) ^ (k+5+1) * Z) ∧
      HighUnit.boxedSigma20 N δ W a2 a3 b = intervalMass N W (family20 N W R a2 a3 b) (Fin.last 3) b ∧
      HighUnit.boxedSigma21 N δ W a3 b = intervalMass N W (family21 N W R a3 b) (Fin.last 4) b ∧
      envelope20 N W R a2 a3 b = outputMass N W (family20 N W R a2 a3 b) (Fin.last 3) b ∧
      envelope21 N W R a3 b = outputMass N W (family21 N W R a3 b) (Fin.last 4) b := by
  obtain ⟨T, hT, hw⟩ := source_fibres k hδ hδhi
  refine ⟨T, hT, ?_⟩
  intro N hN i Δ V hb p _ _
  obtain ⟨hW, hF⟩ := hw N hN i Δ V hb
  have h20 := hF 4 (fun d => HighUnit.primePrefix20 _ (1/p.kappa2) (1/p.kappa3) (1/p.s))
    (Fin.last 3) (fun _ => 1/p.s)
  have h21 := hF 5 (fun d => HighUnit.primePrefix21 _ (1/p.kappa3) (1/p.s))
    (Fin.last 4) (fun _ => 1/p.s)
  refine ⟨hW, h20, h21, ?_, source_dictionary (by omega) hδ hδhi hb _ _ _⟩
  intro Z hZ0 hZ
  have hη := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num : (0 : ℝ) < 10)
  exact ⟨small_output_real_le _ _ _ hb.1 (by omega) hη hZ0 hZ hW (fun c hc => (h20.1 c hc).1),
    small_output_real_le _ _ _ hb.1 (by omega) hη hZ0 hZ hW (fun c hc => (h21.1 c hc).1)⟩

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitWindowBounds

namespace Wu2008DoubleSieve.HighNonunit

theorem mother_window_lower {k i N d q : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hq : q ∈ primeWindow N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.s)) :
    q.Prime ∧ (N:ℝ)^(wuLocalExponent k δ / 10) ≤ (q:ℝ) := by
  have hS : 0 < p.S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (hp.one_le_s.trans (hp.s_le_kappa3.trans (hp.kappa3_lt_kappa2.le.trans
      (hp.kappa2_lt_kappa1.le.trans hp.kappa1_le_S))))
  have hinv : (1:ℝ)/10 ≤ 1/p.S := one_div_le_one_div_of_le hS hp.S_le_ten
  have hg := omega3XPhi_source_bounds hN hδ hδhi hb hd
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) hg.1
    (by norm_num : (0:ℝ) ≤ 1/10)
  have hstep : (N:ℝ)^(wuLocalExponent k δ / 10) ≤
      ((N:ℝ)^(1/2-δ)/d)^(1/10:ℝ) := by
    simpa only [← Real.rpow_mul (Nat.cast_nonneg N), div_eq_mul_inv, one_mul] using hpow
  exact ⟨(mem_primeWindow.mp hq).1, hstep.trans
    ((Real.rpow_le_rpow_of_exponent_le hg.2.1.le hinv).trans (mem_primeWindow.mp hq).2.2.1)⟩

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitSieveMultiplicity

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighNonunit

open Finset

theorem weighted_labels_le {A : Type*} {i k m N e : ℕ} {η : ℝ}
    (W : Fin i → Finset ℕ) (S : Finset A) (d : A → ℕ) (t : A → Fin m → ℕ)
    (hik : i ≤ k) (hN : 1 < N) (he : 0 < e) (heN : e ≤ N) (hη : 0 < η)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ (p : ℝ))
    (hd : ∀ a ∈ S, d a ∣ e)
    (ht : ∀ a ∈ S, ∀ j, (t a j).Prime ∧ t a j ∣ e ∧ (N : ℝ)^η ≤ (t a j : ℝ))
    (hi : ∀ a ∈ S, ∀ b ∈ S, d a = d b → t a = t b → a = b) :
    (∑ a ∈ S, (convolutionCoeff W (d a) : ℝ)) ≤ (max 1 (1/η))^(k+m) := by
  let L := S.sigma fun a => (Fintype.piFinset W).filter fun u => ∏ j, u j = d a
  let enc (a : Σ _ : A, Fin i → ℕ) : Fin (i+m) → ℕ := Fin.append a.2 (t a.1)
  have hinj : Set.InjOn enc L := by
    intro a ha b hb h
    obtain ⟨ha, hau, had⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    obtain ⟨hb, hbu, hbd⟩ := mem_sigma.mp hb |>.imp_right mem_filter.mp
    have hu : a.2 = b.2 := by
      funext j
      simpa only [enc, Fin.append_left] using congr_fun h (Fin.castAdd m j)
    have htt : t a.1 = t b.1 := by
      funext j
      simpa only [enc, Fin.append_right] using congr_fun h (Fin.natAdd i j)
    have hdd := had.symm.trans ((congrArg (fun u : Fin i → ℕ => ∏ j, u j) hu).trans hbd)
    exact Sigma.ext (hi _ ha _ hb hdd htt) (heq_of_eq hu)
  have hc := omega3_prime_labels_card_le L enc hinj hN he heN hη (by
    intro a ha j
    obtain ⟨ha, hau, had⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hw := hW j (a.2 j) (Fintype.mem_piFinset.mp hau j)
      simpa only [enc, Fin.append_left] using
        (show (a.2 j).Prime ∧ a.2 j ∣ e ∧ (N : ℝ)^η ≤ (a.2 j : ℝ) from
          ⟨hw.1, ((had ▸ dvd_prod_of_mem a.2 (mem_univ j))).trans (hd _ ha), hw.2⟩)
    · simpa only [enc, Fin.append_right] using ht _ ha j)
  have heq : (L.card : ℝ) = ∑ a ∈ S, (convolutionCoeff W (d a) : ℝ) := by
    simp only [L, card_sigma, Nat.cast_sum, convolutionCoeff]
  rw [heq] at hc
  exact hc.trans ((pow_le_pow_left₀ (by positivity) (le_max_right 1 (1/η)) _).trans
    (pow_le_pow_right₀ (le_max_left 1 (1/η)) (Nat.add_le_add_right hik m)))

theorem actual_coefficient_pos {i N : ℕ} {δ : ℝ} {p : SecondFunctionalParameters}
    {W : Fin i → Finset ℕ} {high : Bool} {x : Profile}
    (hx : x ∈ actualProfiles N δ p W high) : 0 < convolutionCoeff W x.1 :=
  mem_boxConvolutionSupport.mp (mem_sigma.mp hx).1

def arity (high : Bool) : ℕ := if high then 5 else 4

def primePrefix (x : Profile) : List ℕ := x.2.1 ++ [x.2.2.1]

def selected (m : ℕ) (x : Profile) : Fin m → ℕ := fun j => (primePrefix x).getD j 0

theorem list_eq_of_getD {m : ℕ} {l l' : List ℕ}
    (hl : l.length = m) (hl' : l'.length = m)
    (h : (fun j : Fin m => l.getD j 0) = fun j : Fin m => l'.getD j 0) : l = l' := by
  apply List.ext_getElem
  · omega
  · intro j hj hj'
    have hh := congr_fun h ⟨j, by omega⟩
    simpa only [List.getD_eq_getElem l 0 hj, List.getD_eq_getElem l' 0 hj'] using hh

theorem profile_recover {m : ℕ} {x y : Profile}
    (hx : (primePrefix x).length = m) (hy : (primePrefix y).length = m)
    (hd : x.1 = y.1) (ht : selected m x = selected m y)
    (hp : 0 < x.1 * (primePrefix x).prod) (hc : cofactor x = cofactor y) : x = y := by
  have hpre := list_eq_of_getD hx hy ht
  have hlen : x.2.1.length = y.2.1.length := by simpa [primePrefix] using congrArg List.length hpre
  have hh := List.append_inj hpre hlen
  have hpen : x.2.2.1 = y.2.2.1 := by simpa using hh.2
  have hn : x.2.2.2 = y.2.2.2 := by
    apply Nat.eq_of_mul_eq_mul_left hp
    change x.1 * x.2.2.2 * (primePrefix x).prod = y.1 * y.2.2.2 * (primePrefix y).prod at hc
    simpa only [← hd, ← hpre, mul_assoc, mul_left_comm, mul_comm] using hc
  rcases x with ⟨d,pre,p,n⟩
  rcases y with ⟨d',pre',p',n'⟩
  dsimp only at hd hh hpen hn
  have hpp := hh.1
  subst d'; subst pre'; subst p'; subst n'
  rfl

theorem actual_profile_data {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (high : Bool) {x : Profile}
    (hx : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high) :
    x.1 ∈ boxConvolutionSupport (convolutionWuWindows N Δ V) ∧
    (primePrefix x).length = arity high ∧
    (∀ r ∈ primePrefix x, r.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (r : ℝ)) ∧
    0 < x.1 * (primePrefix x).prod ∧ 0 < cofactor x ∧ cofactor x ≤ N := by
  obtain ⟨hd,ht,hpn⟩ := mem_sigma.mp hx |>.imp_right mem_sigma.mp
  obtain ⟨hlen,_,hpre⟩ := (secondFunctionalMother_tuple_mem _ _ _).mp ht
  obtain ⟨hpn,hn,_,_,_,hcap⟩ := mem_filter.mp hpn
  have hpen := (mem_product.mp hpn).1
  have hr : ∀ r ∈ primePrefix x, r.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (r : ℝ) := by
    intro r hr
    apply mother_window_lower hN hδ hδhi hb p hp hd
    rcases List.mem_append.mp hr with hr | hr
    · exact hpre r hr
    · have he : r = x.2.2.1 := by simpa using hr
      simpa [he] using hpen
  have hdpos := (omega3_source_support_le_Q hN hδ hδhi hb hd).1
  have hpp : 0 < (primePrefix x).prod := List.prod_pos (fun r hr' => (hr r hr').1.pos)
  have hco : 0 < cofactor x := by
    exact Nat.mul_pos (Nat.mul_pos hdpos (by omega)) hpp
  refine ⟨hd, ?_, hr, Nat.mul_pos hdpos hpp, hco, ?_⟩
  · cases high <;> simp_all [primePrefix, arity, word, HighUnitSource.word20, HighUnitSource.word21]
  · exact (Nat.le_mul_of_pos_right _ (mem_primeWindow.mp hpen).1.pos).trans hcap

theorem actual_fixed_cofactor {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (high : Bool)
    (hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (e : ℕ) :
    (∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter
      (fun x => cofactor x = e), (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ)) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+arity high) := by
  let S := (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter (fun x => cofactor x = e)
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have hg := actual_profile_data hN hδ hδhi hb p hp high (mem_filter.mp hx).1
    have he := (mem_filter.mp hx).2
    apply weighted_labels_le _ S (fun x => x.1) (selected (arity high)) hb.1 (by omega)
      (he ▸ hg.2.2.2.2.1) (he ▸ hg.2.2.2.2.2)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    · intro a ha
      rw [← (mem_filter.mp ha).2]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · intro a ha j
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      have hg := actual_profile_data hN hδ hδhi hb p hp high ha
      have hj : j.val < (primePrefix a).length := by rw [hg.2.1]; exact j.isLt
      have hm : selected (arity high) a j ∈ primePrefix a := by
        simp only [selected, List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj
      have hr := hg.2.2.1 _ hm
      refine ⟨hr.1, ?_, hr.2⟩
      rw [← he]
      exact (List.dvd_prod hm).trans (dvd_mul_left _ _)
    · intro a ha b hb' hd ht
      have ga := actual_profile_data hN hδ hδhi hb p hp high (mem_filter.mp ha).1
      have gb := actual_profile_data hN hδ hδhi hb p hp high (mem_filter.mp hb').1
      exact profile_recover ga.2.1 gb.2.1 hd ht ga.2.2.2.1
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm)
  · change (∑ x ∈ S, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem actual_fixed_output {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (high : Bool)
    (hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) (ell : ℕ) :
    (∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card) ≤
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+arity high+1) := by
  let S := (actualProfiles N δ p (convolutionWuWindows N Δ V) high).sigma fun x =>
    (actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)
  let t (a : Σ _ : Profile, ℕ) : Fin (arity high+1) → ℕ :=
    Fin.append (selected (arity high) a.1) (fun _ : Fin 1 => a.2)
  have data (a : Σ _ : Profile, ℕ) (ha : a ∈ S) :
      a.1 ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high ∧
      a.2.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (a.2 : ℝ) ∧
      cofactor a.1*a.2 = N-ell := by
    obtain ⟨hx,hq,he⟩ := mem_sigma.mp ha |>.imp_right mem_filter.mp
    obtain ⟨_,hpr,ho,_,_,hcap,_⟩ := mem_filter.mp hq
    have hg := actual_profile_data hN hδ hδhi hb p hp high hx
    have hl := (hg.2.2.1 a.1.2.2.1 (by simp [primePrefix])).2
    refine ⟨hx,hpr,hl.trans (by exact_mod_cast ho.le), ?_⟩
    omega
  have heq : (∑ a ∈ S, (convolutionCoeff (convolutionWuWindows N Δ V) a.1.1 : ℝ)) =
      ∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high,
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
        ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card := by
    simp only [S, sum_sigma, sum_const, nsmul_eq_mul, mul_comm]
  rw [← heq]
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    have da := data a ha
    have ga := actual_profile_data hN hδ hδhi hb p hp high da.1
    have hepos : 0 < N-ell := da.2.2.2 ▸ Nat.mul_pos ga.2.2.2.2.1 da.2.1.pos
    have hbound := weighted_labels_le (convolutionWuWindows N Δ V) S (fun a => a.1.1) t
      hb.1 (by omega) hepos (Nat.sub_le N ell)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)) hW
    have hresult : (∑ a ∈ S, (convolutionCoeff (convolutionWuWindows N Δ V) a.1.1 : ℝ)) ≤
        (max 1 (1/(wuLocalExponent k δ / 10)))^(k+(arity high+1)) := by
      apply hbound
      · intro a ha
        rw [← (data a ha).2.2.2]
        exact (dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (dvd_mul_right _ _)
      · intro a ha j
        have da := data a ha
        have ga := actual_profile_data hN hδ hδhi hb p hp high da.1
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · have hj : j.val < (primePrefix a.1).length := by rw [ga.2.1]; exact j.isLt
          have hm : selected (arity high) a.1 j ∈ primePrefix a.1 := by
            simp only [selected, List.getD_eq_getElem _ _ hj]
            exact List.getElem_mem hj
          have hr := ga.2.2.1 _ hm
          have hdv : selected (arity high) a.1 j ∣ N-ell := by
            rw [← da.2.2.2]
            exact ((List.dvd_prod hm).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
          simpa only [t, Fin.append_left] using And.intro hr.1 (And.intro hdv hr.2)
        · have hdv : a.2 ∣ N-ell := by rw [← da.2.2.2]; exact dvd_mul_left _ _
          simpa only [t, Fin.append_right] using And.intro da.2.1 (And.intro hdv da.2.2.1)
      · intro a ha b hb' hd ht
        have da := data a ha
        have db := data b hb'
        have ga := actual_profile_data hN hδ hδhi hb p hp high da.1
        have gb := actual_profile_data hN hδ hδhi hb p hp high db.1
        have hs : selected (arity high) a.1 = selected (arity high) b.1 := by
          funext j
          simpa only [t, Fin.append_left] using congr_fun ht (Fin.castAdd 1 j)
        have hq : a.2 = b.2 := by
          simpa only [t, Fin.append_right] using congr_fun ht (Fin.natAdd (arity high) 0)
        have hc : cofactor a.1 = cofactor b.1 := by
          apply Nat.eq_of_mul_eq_mul_right da.2.1.pos
          exact da.2.2.2.trans (by simpa only [← hq] using db.2.2.2.symm)
        exact Sigma.ext (profile_recover ga.2.1 gb.2.1 hd hs ga.2.2.2.1 hc) (heq_of_eq hq)
    simpa only [Nat.add_assoc] using hresult
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

theorem source_multiplicities (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ high : Bool,
      let W := convolutionWuWindows N Δ V
      let H := max 1 (1/(wuLocalExponent k δ / 10))
      (∀ e, (∑ x ∈ (actualProfiles N δ p W high).filter (fun x => cofactor x = e),
        (convolutionCoeff W x.1 : ℝ)) ≤ H^(k+arity high)) ∧
      (∀ ell, (∑ x ∈ actualProfiles N δ p W high, (convolutionCoeff W x.1 : ℝ) *
        ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card) ≤ H^(k+arity high+1)) := by
  obtain ⟨T,hT,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp high
  have hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
    intro j q hq
    have h := hw N hN i Δ V hb j q hq
    exact ⟨h.1,h.2.2⟩
  exact ⟨actual_fixed_cofactor (by omega) hδ hδhi hb p hp high hW,
    actual_fixed_output (by omega) hδ hδhi hb p hp high hW⟩

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitPhysical

namespace Wu2008DoubleSieve.HighNonunit

open Finset

open scoped Classical

noncomputable def physicalLower (e : ℕ → ℝ) (x : Profile) : ℝ :=
  max (x.2.2.1 : ℝ) ((Nat.ceil (e x.1) : ℝ) - 1)

noncomputable def physicalUpper (N : ℕ) (f : ℕ → ℝ) (x : Profile) : ℝ :=
  min (f x.1) ((N : ℝ) / cofactor x)

noncomputable def rawFibre (N : ℕ) (e f : ℕ → ℝ) (x : Profile) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ x.2.2.1 < q ∧
    e x.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ f x.1 ∧ cofactor x * q ≤ N

theorem fibre_eq_raw_filter (N : ℕ) (e f : ℕ → ℝ) (x : Profile) :
    fibre N e f x = (rawFibre N e f x).filter (fun q => (N-cofactor x*q).Prime) := by
  ext q
  simp only [fibre, rawFibre, mem_filter]
  tauto

theorem ceil_strict_lower (a : ℝ) (q : ℕ) :
    (Nat.ceil a : ℝ) - 1 < (q : ℝ) ↔ a ≤ (q : ℝ) := by
  have hn : (Nat.ceil a : ℝ) - 1 < (q : ℝ) ↔ Nat.ceil a ≤ q := by
    constructor
    · intro h
      have : (Nat.ceil a : ℝ) < (q+1 : ℕ) := by push_cast; linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · intro h
      have : (Nat.ceil a : ℝ) ≤ q := by exact_mod_cast h
      linarith
  exact hn.trans Nat.ceil_le

theorem rawFibre_eq_profile {N : ℕ} (e f : ℕ → ℝ) (x : Profile)
    (hx : 0 < cofactor x) :
    rawFibre N e f x = omega3ProfilePrimes N (physicalLower e x) (physicalUpper N f x) := by
  have hxR : (0 : ℝ) < cofactor x := by exact_mod_cast hx
  ext q
  simp only [rawFibre, omega3ProfilePrimes, mem_filter, physicalLower, physicalUpper,
    max_lt_iff, le_min_iff, ceil_strict_lower, le_div_iff₀ hxR]
  have ho : x.2.2.1 < q ↔ (x.2.2.1 : ℝ) < q := by exact_mod_cast Iff.rfl
  have hc : cofactor x * q ≤ N ↔ (q : ℝ) * cofactor x ≤ N := by
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  rw [ho, hc]
  tauto

theorem profile_data {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} {x : Profile}
    (hx : x ∈ profiles N W a b c e f cs) :
    x.1 ∈ boxConvolutionSupport W ∧
    (∀ r ∈ x.2.1, r ∈ primeWindow N (a x.1) (f x.1)) ∧
    x.2.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧
    2 ≤ x.2.2.2 ∧ Sifted (x.1*x.2.1.prod*N) x.2.2.2 x.2.2.1 ∧
    cofactor x * x.2.2.1 ≤ N := by
  obtain ⟨hd, hpn⟩ := mem_sigma.mp hx
  obtain ⟨ht, hrest⟩ := mem_sigma.mp hpn
  obtain ⟨hmem, hn, hs, _, _, hcap⟩ := mem_filter.mp hrest
  exact ⟨hd, ((secondFunctionalMother_tuple_mem _ _ _).mp ht).2.2,
    (mem_product.mp hmem).1, hn, hs, hcap⟩

theorem profile_cofactor_pos {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) {x : Profile}
    (hx : x ∈ profiles N W a b c e f cs) : 0 < cofactor x := by
  obtain ⟨hxd, hpre, hp, hn, _⟩ := profile_data hx
  apply Nat.mul_pos (Nat.mul_pos (hd _ hxd) (by omega))
  apply List.prod_pos
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (mem_primeWindow.mp (hpre r hr)).1.pos
  · have : r = x.2.2.1 := by simpa using hr
    subst r
    exact (mem_primeWindow.mp hp).1.pos

noncomputable def physicalLabels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset Profile :=
  (profiles N W a b c e f cs).filter fun x => physicalLower e x ≤ physicalUpper N f x

theorem physical_cap {N : ℕ} (f : ℕ → ℝ) (x : Profile) (hx : 0 < cofactor x) :
    (cofactor x : ℝ) * physicalUpper N f x ≤ N := by
  have hxR : (0 : ℝ) < cofactor x := by exact_mod_cast hx
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hxR).mp (min_le_right _ _))

noncomputable def physicalFamily {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) : LabelledPhysical.Family Profile N where
  labels := physicalLabels N W a b c e f cs
  weight := fun x => (convolutionCoeff W x.1 : ℝ)
  cofactor := cofactor
  lower := physicalLower e
  upper := physicalUpper N f
  weight_nonneg := fun _ _ => Nat.cast_nonneg _
  geometry := by
    intro x hx
    obtain ⟨hx, hfeas⟩ := mem_filter.mp hx
    have hpos := profile_cofactor_pos hd hx
    refine ⟨hpos, ?_, hfeas, physical_cap f x hpos⟩
    exact le_trans (by exact_mod_cast (mem_primeWindow.mp (profile_data hx).2.2.1).1.two_le)
      (le_max_left _ _)

theorem rawFibre_empty_of_deleted {N : ℕ} (e f : ℕ → ℝ) (x : Profile)
    (hx : 0 < cofactor x) (hdel : ¬ physicalLower e x ≤ physicalUpper N f x) :
    rawFibre N e f x = ∅ := by
  rw [rawFibre_eq_profile e f x hx]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨_, _, hl, hu⟩ := mem_filter.mp hq
  exact hdel (hl.le.trans hu)

theorem physical_sum_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) (test : Profile → ℕ → ℝ) :
    (∑ x ∈ (physicalFamily N W a b c e f cs hd).labels,
      ∑ q ∈ (physicalFamily N W a b c e f cs hd).primes x, test x q) =
    ∑ x ∈ profiles N W a b c e f cs, ∑ q ∈ rawFibre N e f x, test x q := by
  change (∑ x ∈ physicalLabels N W a b c e f cs,
    ∑ q ∈ omega3ProfilePrimes N (physicalLower e x) (physicalUpper N f x), test x q) = _
  calc
    _ = ∑ x ∈ physicalLabels N W a b c e f cs, ∑ q ∈ rawFibre N e f x, test x q := by
      apply sum_congr rfl
      intro x hx
      rw [rawFibre_eq_profile e f x (profile_cofactor_pos hd (mem_filter.mp hx).1)]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro x hx hdel
      have hh : ¬ physicalLower e x ≤ physicalUpper N f x := by
        intro h
        exact hdel (mem_filter.mpr ⟨hx, h⟩)
      rw [rawFibre_empty_of_deleted e f x (profile_cofactor_pos hd hx) hh, sum_empty]

theorem physical_mass_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (physicalFamily N W a b c e f cs hd).mass =
    ∑ x ∈ profiles N W a b c e f cs,
      (convolutionCoeff W x.1 : ℝ) * (rawFibre N e f x).card := by
  simpa only [LabelledPhysical.Family.mass, physicalFamily, sum_const,
    nsmul_eq_mul, mul_comm] using
    (physical_sum_dictionary (a := a) (b := b) (c := c) (e := e) (f := f)
      (cs := cs) hd (fun x _ => (convolutionCoeff W x.1 : ℝ)))

theorem physical_primeMass_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (physicalFamily N W a b c e f cs hd).primeMass = envelope N W a b c e f cs := by
  have h := physical_sum_dictionary (N := N) (a := a) (b := b) (c := c)
    (e := e) (f := f) (cs := cs) hd
    (fun x q => if (N-cofactor x*q).Prime then (convolutionCoeff W x.1 : ℝ) else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, ← fibre_eq_raw_filter] at h
  simpa only [LabelledPhysical.Family.primeMass, envelope, physicalFamily, mul_comm] using h

theorem penultimate_dvd (x : Profile) : x.2.2.1 ∣ cofactor x := by
  exact (List.dvd_prod (by simp : x.2.2.1 ∈ x.2.1 ++ [x.2.2.1])).trans
    (dvd_mul_left _ _)

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitPhysical

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

noncomputable def lastLower (c e : ℕ → ℝ) (cs : List ℕ) (d : ℕ) : ℝ :=
  if cs.getD 3 0 = 2 then c d else e d

noncomputable def lastUpper (e f : ℕ → ℝ) (cs : List ℕ) (d : ℕ) : ℝ :=
  if cs.getD 3 0 = 2 then e d else f d

noncomputable def physicalLower (c e : ℕ → ℝ) (cs : List ℕ) (x : Gamma16Profile) : ℝ :=
  max (x.2.1 : ℝ) ((Nat.ceil (lastLower c e cs x.1) : ℝ) - 1)

noncomputable def physicalUpper (N : ℕ) (e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) : ℝ :=
  min (lastUpper e f cs x.1) ((N : ℝ) / gamma16Cofactor x)

noncomputable def rawFibre (N : ℕ) (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ x.2.1 < q ∧
    lastLower c e cs x.1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ lastUpper e f cs x.1 ∧
    gamma16Cofactor x * q ≤ N

theorem fibre_eq_raw_filter (N : ℕ) (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) :
    fibre N c e f cs x = (rawFibre N c e f cs x).filter
      (fun q => (N-gamma16Cofactor x*q).Prime) := by
  ext q
  simp only [fibre, rawFibre, mem_filter]
  dsimp only [lastLower, lastUpper]
  tauto

theorem rawFibre_eq_profile {N : ℕ} (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) (hx : 0 < gamma16Cofactor x) :
    rawFibre N c e f cs x =
      omega3ProfilePrimes N (physicalLower c e cs x) (physicalUpper N e f cs x) := by
  have hxR : (0 : ℝ) < gamma16Cofactor x := by exact_mod_cast hx
  ext q
  simp only [rawFibre, omega3ProfilePrimes, mem_filter, physicalLower, physicalUpper,
    max_lt_iff, le_min_iff, HighNonunit.ceil_strict_lower, le_div_iff₀ hxR]
  have ho : x.2.1 < q ↔ (x.2.1 : ℝ) < q := by exact_mod_cast Iff.rfl
  have hc : gamma16Cofactor x * q ≤ N ↔ (q : ℝ) * gamma16Cofactor x ≤ N := by
    rw [mul_comm]
    exact_mod_cast Iff.rfl
  rw [ho, hc]
  tauto

theorem profile_data {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ} {x : Gamma16Profile}
    (hx : x ∈ profiles N W a b c e f cs) :
    x.1 ∈ boxConvolutionSupport W ∧
    x.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧
    x.2.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧
    x.2.2.2.1 ∈ primeWindow N (a x.1) (f x.1) ∧
    x.2.2.2.2 < N+1 ∧ 2 ≤ x.2.2.2.2 ∧
    Sifted (x.1*x.2.2.2.1*x.2.2.1*N) x.2.2.2.2 x.2.1 ∧
    x.2.2.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.1 ∧
    [x.2.2.2.1,x.2.2.1,x.2.1].map
      (secondFunctionalMotherColour (b x.1) (c x.1) (e x.1)) = cs.take 3 ∧
    gamma16Cofactor x * x.2.1 ≤ N := by
  exact mem_profiles.mp hx

theorem profile_cofactor_pos {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) {x : Gamma16Profile}
    (hx : x ∈ profiles N W a b c e f cs) : 0 < gamma16Cofactor x := by
  obtain ⟨hxd,h3,h2,h1,_,hn,_⟩ := profile_data hx
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hd _ hxd) (by omega))
    (mem_primeWindow.mp h1).1.pos) (mem_primeWindow.mp h2).1.pos)
    (mem_primeWindow.mp h3).1.pos

noncomputable def physicalLabels {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ) : Finset Gamma16Profile :=
  (profiles N W a b c e f cs).filter fun x =>
    physicalLower c e cs x ≤ physicalUpper N e f cs x

theorem physical_cap {N : ℕ} (e f : ℕ → ℝ) (cs : List ℕ) (x : Gamma16Profile)
    (hx : 0 < gamma16Cofactor x) :
    (gamma16Cofactor x : ℝ) * physicalUpper N e f cs x ≤ N := by
  have hxR : (0 : ℝ) < gamma16Cofactor x := by exact_mod_cast hx
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hxR).mp (min_le_right _ _))

noncomputable def physicalFamily {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    LabelledPhysical.Family Gamma16Profile N where
  labels := physicalLabels N W a b c e f cs
  weight := fun x => (convolutionCoeff W x.1 : ℝ)
  cofactor := gamma16Cofactor
  lower := physicalLower c e cs
  upper := physicalUpper N e f cs
  weight_nonneg := fun _ _ => Nat.cast_nonneg _
  geometry := by
    intro x hx
    obtain ⟨hx,hfeas⟩ := mem_filter.mp hx
    have hpos := profile_cofactor_pos hd hx
    refine ⟨hpos, ?_, hfeas, physical_cap e f cs x hpos⟩
    exact le_trans (by exact_mod_cast (mem_primeWindow.mp (profile_data hx).2.1).1.two_le)
      (le_max_left _ _)

theorem rawFibre_empty_of_deleted {N : ℕ} (c e f : ℕ → ℝ) (cs : List ℕ)
    (x : Gamma16Profile) (hx : 0 < gamma16Cofactor x)
    (hdel : ¬ physicalLower c e cs x ≤ physicalUpper N e f cs x) :
    rawFibre N c e f cs x = ∅ := by
  rw [rawFibre_eq_profile c e f cs x hx]
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨_,_,hl,hu⟩ := mem_filter.mp hq
  exact hdel (hl.le.trans hu)

theorem physical_sum_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) (test : Gamma16Profile → ℕ → ℝ) :
    (∑ x ∈ (physicalFamily N W a b c e f cs hd).labels,
      ∑ q ∈ (physicalFamily N W a b c e f cs hd).primes x, test x q) =
    ∑ x ∈ profiles N W a b c e f cs, ∑ q ∈ rawFibre N c e f cs x, test x q := by
  change (∑ x ∈ physicalLabels N W a b c e f cs,
    ∑ q ∈ omega3ProfilePrimes N (physicalLower c e cs x)
      (physicalUpper N e f cs x), test x q) = _
  calc
    _ = ∑ x ∈ physicalLabels N W a b c e f cs,
        ∑ q ∈ rawFibre N c e f cs x, test x q := by
      apply sum_congr rfl
      intro x hx
      rw [rawFibre_eq_profile c e f cs x (profile_cofactor_pos hd (mem_filter.mp hx).1)]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro x hx hdel
      have hh : ¬ physicalLower c e cs x ≤ physicalUpper N e f cs x := by
        intro h
        exact hdel (mem_filter.mpr ⟨hx,h⟩)
      rw [rawFibre_empty_of_deleted c e f cs x (profile_cofactor_pos hd hx) hh, sum_empty]

theorem physical_mass_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (physicalFamily N W a b c e f cs hd).mass =
    ∑ x ∈ profiles N W a b c e f cs,
      (convolutionCoeff W x.1 : ℝ) * (rawFibre N c e f cs x).card := by
  simpa only [LabelledPhysical.Family.mass, physicalFamily, sum_const,
    nsmul_eq_mul, mul_comm] using
    (physical_sum_dictionary (a := a) (b := b) (c := c) (e := e) (f := f)
      (cs := cs) hd (fun x _ => (convolutionCoeff W x.1 : ℝ)))

theorem physical_primeMass_dictionary {i N : ℕ} {W : Fin i → Finset ℕ}
    {a b c e f : ℕ → ℝ} {cs : List ℕ}
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (physicalFamily N W a b c e f cs hd).primeMass = envelope N W a b c e f cs := by
  have h := physical_sum_dictionary (N := N) (a := a) (b := b) (c := c)
    (e := e) (f := f) (cs := cs) hd
    (fun x q => if (N-gamma16Cofactor x*q).Prime then (convolutionCoeff W x.1 : ℝ) else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, ← fibre_eq_raw_filter] at h
  simpa only [LabelledPhysical.Family.primeMass, envelope, physicalFamily, mul_comm] using h

theorem penultimate_dvd (x : Gamma16Profile) : x.2.1 ∣ gamma16Cofactor x :=
  dvd_mul_left _ _

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitSieveSmall

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighNonunit

open Finset

noncomputable def closedSmall {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) (Z : ℝ) : ℝ :=
  ∑ x ∈ actualProfiles N δ p W high, (convolutionCoeff W x.1 : ℝ) *
    ((actualFibre N δ p x).filter (fun q => ((N-cofactor x*q : ℕ) : ℝ) ≤ Z)).card

theorem small_card_disintegration (N Z : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (x : Profile) :
    (∑ ell ∈ Icc 1 Z, ((actualFibre N δ p x).filter
      (fun q => N-cofactor x*q = ell)).card) =
      ((actualFibre N δ p x).filter (fun q => N-cofactor x*q ≤ Z)).card := by
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext q
  simp only [mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro h
    have hp : (N-cofactor x*q).Prime := (mem_filter.mp h.1).2.2.2.2.2.2
    exact ⟨h.1,hp.pos,h.2⟩

theorem closedSmall_disintegration {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) {Z : ℝ} (hZ : 0 ≤ Z) :
    closedSmall N δ p W high Z =
      ∑ ell ∈ Icc 1 ⌊Z⌋₊, ∑ x ∈ actualProfiles N δ p W high,
        (convolutionCoeff W x.1 : ℝ) *
          ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card := by
  rw [sum_comm]
  unfold closedSmall
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← Nat.cast_sum, small_card_disintegration]
  simp only [Nat.le_floor_iff hZ]

theorem closedSmall_le_of_output_bound {i N : ℕ} {δ C Z : ℝ}
    (p : SecondFunctionalParameters) (W : Fin i → Finset ℕ) (high : Bool)
    (hZ : 0 ≤ Z) (hC : 0 ≤ C)
    (h : ∀ ell, (∑ x ∈ actualProfiles N δ p W high, (convolutionCoeff W x.1 : ℝ) *
      ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card) ≤ C) :
    closedSmall N δ p W high Z ≤ C*Z := by
  rw [closedSmall_disintegration N δ p W high hZ]
  calc
    _ ≤ ∑ _ell ∈ Icc 1 ⌊Z⌋₊, C := sum_le_sum (fun ell _ => h ell)
    _ = C*(⌊Z⌋₊ : ℝ) := by simp [mul_comm]
    _ ≤ C*Z := mul_le_mul_of_nonneg_left (Nat.floor_le hZ) hC

theorem source_all_multiplicities (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let W := convolutionWuWindows N Δ V
      let H := max 1 (1/(wuLocalExponent k δ / 10))
      (∀ high : Bool,
        (∀ e, (∑ x ∈ (actualProfiles N δ p W high).filter (fun x => cofactor x = e),
          (convolutionCoeff W x.1 : ℝ)) ≤ H^(k+arity high)) ∧
        (∀ ell, (∑ x ∈ actualProfiles N δ p W high, (convolutionCoeff W x.1 : ℝ) *
          ((actualFibre N δ p x).filter (fun q => N-cofactor x*q = ell)).card) ≤ H^(k+arity high+1)) ∧
        (∀ Z : ℝ, 0 ≤ Z → Z < N → closedSmall N δ p W high Z ≤ H^(k+arity high+1)*Z)) ∧
      (∀ Z : ℝ, 0 ≤ Z → Z < N →
        closedSmall N δ p W false Z + closedSmall N δ p W true Z ≤ 2*H^(k+6)*Z) := by
  obtain ⟨T,hT,hm⟩ := source_multiplicities k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  let W := convolutionWuWindows N Δ V
  let H := max 1 (1/(wuLocalExponent k δ / 10))
  have hf (high : Bool) := hm N hN i Δ V hb p hp high
  have hsmall (high : Bool) (Z : ℝ) (hZ : 0 ≤ Z) :
      closedSmall N δ p W high Z ≤ H^(k+arity high+1)*Z :=
    closedSmall_le_of_output_bound p W high hZ (by dsimp [H]; positivity) (hf high).2
  refine ⟨fun high => ⟨(hf high).1, (hf high).2, fun Z hZ _ => hsmall high Z hZ⟩, ?_⟩
  intro Z hZ _
  have h0 := hsmall false Z hZ
  have h1 := hsmall true Z hZ
  have hH : 1 ≤ H := le_max_left _ _
  have hpw : H^(k+arity false+1) ≤ H^(k+6) :=
    pow_le_pow_right₀ hH (by simp [arity])
  have he : k+arity true+1 = k+6 := by simp [arity]
  rw [he] at h1
  have hb0 := h0.trans (mul_le_mul_of_nonneg_right hpw hZ)
  change closedSmall N δ p W false Z + closedSmall N δ p W true Z ≤ 2*H^(k+6)*Z
  calc
    _ ≤ H^(k+6)*Z + H^(k+6)*Z := add_le_add hb0 h1
    _ = _ := by ring

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitActualFamily

namespace Wu2008DoubleSieve.HighNonunit

open Finset

open scoped Classical

noncomputable def actualFamily {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) : LabelledPhysical.Family Profile N :=
  physicalFamily N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word high) hd

noncomputable def actualRawFibre (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters) :
    Profile → Finset ℕ :=
  rawFibre N (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s)

noncomputable def actualRawMass {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) : ℝ :=
  ∑ x ∈ actualProfiles N δ p W high,
    (convolutionCoeff W x.1 : ℝ) * (actualRawFibre N δ p x).card

theorem actualFamily_dictionary {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (actualFamily N δ p W high hd).primeMass = actualEnvelope N δ p W high ∧
    (actualFamily N δ p W high hd).mass = actualRawMass N δ p W high :=
  ⟨physical_primeMass_dictionary hd, physical_mass_dictionary hd⟩

theorem actualFamily_fibres {i N : ℕ} {δ : ℝ} (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    {x : Profile} (hx : x ∈ actualProfiles N δ p W high) :
    (actualFamily N δ p W high hd).primes x = actualRawFibre N δ p x ∧
    ((actualFamily N δ p W high hd).primes x).filter
      (fun q => (N-cofactor x*q).Prime) = actualFibre N δ p x := by
  have hraw : (actualFamily N δ p W high hd).primes x = actualRawFibre N δ p x := by
    exact (rawFibre_eq_profile (N := N)
      (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s)
      x (profile_cofactor_pos hd hx)).symm
  refine ⟨hraw, ?_⟩
  rw [hraw]
  exact (fibre_eq_raw_filter N (fun d => wuLocalCutoff N δ d p.kappa3)
    (fun d => wuLocalCutoff N δ d p.s) x).symm

theorem actualFamily_test_dictionary {i N : ℕ} {δ : ℝ} (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (high : Bool) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (test : Profile → ℕ → ℝ) :
    (∑ x ∈ (actualFamily N δ p W high hd).labels,
      ∑ q ∈ (actualFamily N δ p W high hd).primes x, test x q) =
    ∑ x ∈ actualProfiles N δ p W high, ∑ q ∈ actualRawFibre N δ p x, test x q :=
  physical_sum_dictionary hd test

noncomputable def sourceFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high : Bool) : LabelledPhysical.Family Profile N :=
  actualFamily N δ p (convolutionWuWindows N Δ V) high
    (fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd)

structure PhysicalGeometry (N : ℕ) (η : ℝ) (L : LabelledPhysical.Family Profile N)
    (x : Profile) : Prop where
  positive : 0 < L.cofactor x
  le_N : L.cofactor x ≤ N
  power_lower : (N : ℝ)^η ≤ L.cofactor x
  power_upper : (L.cofactor x : ℝ) ≤ (N : ℝ)^(1-η)
  lower_two : 2 ≤ L.lower x
  lower_large : (N : ℝ)^η ≤ L.lower x
  feasible : L.lower x ≤ L.upper x
  physical : (L.cofactor x : ℝ) * L.upper x ≤ N

theorem actual_source_geometry {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (high : Bool) {x : Profile}
    (hx : x ∈ (sourceFamily N δ Δ V p high).labels) :
    PhysicalGeometry N (wuLocalExponent k δ / 10) (sourceFamily N δ Δ V p high) x := by
  have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high :=
    (mem_filter.mp hx).1
  obtain ⟨hd, _, hm, _, _, hcap⟩ := profile_data hprof
  have hlarge := mother_window_lower hN hδ hδhi hb p hp hd hm
  have hg := (sourceFamily N δ Δ V p high).geometry x hx
  have hpos : 0 < cofactor x := hg.1
  have hle : cofactor x ≤ N := (Nat.le_mul_of_pos_right _ hlarge.1.pos).trans hcap
  have hpow : (N : ℝ)^(wuLocalExponent k δ / 10) ≤ cofactor x :=
    hlarge.2.trans (by exact_mod_cast Nat.le_of_dvd hpos (penultimate_dvd x))
  exact ⟨hpos, hle, hpow, omega3_cofactor_power_gap (by omega) hlarge.2 hcap,
    hg.2.1, hlarge.2.trans (le_max_left _ _), hg.2.2.1, hg.2.2.2⟩

theorem actual_source_relative {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (high : Bool)
    (hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ))
    {x : Profile} (hx : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high) :
    ∀ q, q.Prime → q ∣ cofactor x → q.Coprime N →
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
  obtain ⟨hd, hpre, hm, _, hs, _⟩ := profile_data hx
  have hpen := mother_window_lower hN hδ hδhi hb p hp hd hm
  have hprefix := RelativeRoughness.masked_prefix x.2.1 hs hpen.2
    (fun q hq hqd => omega3_support_prime_lower _ hW hd hq hqd)
    (fun r hr => mother_window_lower hN hδ hδhi hb p hp hd (hpre r hr))
  have hlast : ∀ q : ℕ, q.Prime → q ∣ x.2.2.1 → q.Coprime N →
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
    intro q hq hqd _
    have heq : q = x.2.2.1 := ((Nat.dvd_prime hpen.1).mp hqd).resolve_left hq.ne_one
    simpa only [heq] using hpen.2
  have hfull := RelativeRoughness.mul hprefix hlast
  simpa only [cofactor, List.prod_append, List.prod_singleton, mul_assoc, mul_left_comm,
    mul_comm] using hfull

theorem actual_family_uniform (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      (∀ j q, q ∈ convolutionWuWindows N Δ V j →
        q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ)) ∧
      ∀ (p : SecondFunctionalParameters), p.MotherAdmissible → ∀ high : Bool,
        let L := sourceFamily N δ Δ V p high
        L.primeMass = actualEnvelope N δ p (convolutionWuWindows N Δ V) high ∧
        L.mass = actualRawMass N δ p (convolutionWuWindows N Δ V) high ∧
        ∀ x ∈ L.labels, PhysicalGeometry N (wuLocalExponent k δ / 10) L x ∧
          Sifted (x.1*x.2.1.prod*N) x.2.2.2 x.2.2.1 ∧
          ∀ q, q.Prime → q ∣ L.cofactor x → q.Coprime N →
            (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) := by
  obtain ⟨T, hT, hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T, hT, ?_⟩
  intro N hN i Δ V hb
  have hW : ∀ j q, q ∈ convolutionWuWindows N Δ V j →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ) :=
    fun j q hq => ⟨(hw N hN i Δ V hb j q hq).1, (hw N hN i Δ V hb j q hq).2.2⟩
  refine ⟨hW, ?_⟩
  intro p hp high
  have hdict := actualFamily_dictionary N δ p (convolutionWuWindows N Δ V) high
    (fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd)
  refine ⟨hdict.1, hdict.2, ?_⟩
  intro x hx
  have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) high :=
    (mem_filter.mp hx).1
  exact ⟨actual_source_geometry (by omega) hδ hδhi hb p hp high hx,
    (profile_data hprof).2.2.2.2.1,
    actual_source_relative (by omega) hδ hδhi hb p hp high hW hprof⟩

theorem mother_source_le_family (p : SecondFunctionalParameters) (hp : p.MotherAdmissible)
    (hs : 2 ≤ p.s) {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (high : Bool) :
    actualSource N δ p (convolutionWuWindows N Δ V) high ≤
      (sourceFamily N δ Δ V p high).primeMass := by
  have hd := (actualFamily_dictionary N δ p (convolutionWuWindows N Δ V) high
    (fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd)).1
  change actualSource N δ p (convolutionWuWindows N Δ V) high ≤
    (actualFamily N δ p (convolutionWuWindows N Δ V) high _).primeMass
  rw [hd]
  exact mother_source_le p hp hs hN he hδ hδhi hb high

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitR1Payment

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

noncomputable def r1Family {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (high coprimeOnly : Bool) : LabelledPhysical.Family Profile N :=
  if coprimeOnly then (sourceFamily N δ Δ V p high).coprimePart
  else sourceFamily N δ Δ V p high

theorem r1Family_subset {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (high coprimeOnly : Bool) :
    (r1Family N δ Δ V p high coprimeOnly).labels ⊆ (sourceFamily N δ Δ V p high).labels := by
  cases coprimeOnly
  · exact Subset.rfl
  · exact filter_subset _ _

theorem r1Family_data {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (high coprimeOnly : Bool) (x : Profile) :
    (r1Family N δ Δ V p high coprimeOnly).weight x =
      (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) ∧
    (r1Family N δ Δ V p high coprimeOnly).cofactor x = cofactor x := by
  cases coprimeOnly <;> exact ⟨rfl,rfl⟩

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitSieveInstance

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSieve

open Finset SecondFunctionalUnitPrimeFibre

variable {i k n N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}

variable (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)

variable (hb : wuSourceBox k δ N i Δ V)

variable (P : ∀ d : ℕ, Finset (Fin n → primeSlabPrimes ((N : ℝ) ^ (1/2-δ)/d)))

variable (j : Fin n) (b : ℕ → ℝ)

noncomputable def sourceFamily :
    LabelledPhysical.Family (Profile n (fun d => (N : ℝ) ^ (1/2-δ)/d)) N where
  labels := family N (convolutionWuWindows N Δ V) P j b
  weight := fun c => (convolutionCoeff (convolutionWuWindows N Δ V) c.1 : ℝ)
  cofactor := cofactor
  lower := lower j
  upper := upper N b
  weight_nonneg := fun _ _ => Nat.cast_nonneg _
  geometry := fun c hc => by
    have h := source_profile_geometry hN hδ hδhi hb P j b hc
    exact ⟨h.positive,h.lower_two,h.feasible,h.physical⟩

theorem sourceFamily_primes {c : Profile n (fun d => (N : ℝ) ^ (1/2-δ)/d)}
    (hc : c ∈ family N (convolutionWuWindows N Δ V) P j b) :
    (sourceFamily hN hδ hδhi hb P j b).primes c = fibre (lower j c) (upper N b c) := by
  have h := source_profile_geometry hN hδ hδhi hb P j b hc
  exact (interval_eq_profile h.positive h.lower_two h.feasible h.physical).symm

theorem sourceFamily_mass :
    (sourceFamily hN hδ hδhi hb P j b).mass =
      intervalMass N (convolutionWuWindows N Δ V)
        (family N (convolutionWuWindows N Δ V) P j b) j b := by
  unfold LabelledPhysical.Family.mass intervalMass
  apply sum_congr rfl
  intro c hc
  rw [sourceFamily_primes hN hδ hδhi hb P j b hc]
  rfl

theorem sourceFamily_primeMass :
    (sourceFamily hN hδ hδhi hb P j b).primeMass =
      outputMass N (convolutionWuWindows N Δ V)
        (family N (convolutionWuWindows N Δ V) P j b) j b := by
  unfold LabelledPhysical.Family.primeMass outputMass
  apply sum_congr rfl
  intro c hc
  rw [sourceFamily_primes hN hδ hδhi hb P j b hc]
  rfl

theorem sourceFamily_small_le (Z : ℝ) :
    (sourceFamily hN hδ hδhi hb P j b).small Z ≤
      smallOutputMassReal N Z (convolutionWuWindows N Δ V)
        (family N (convolutionWuWindows N Δ V) P j b) j b := by
  unfold LabelledPhysical.Family.small smallOutputMassReal
  apply sum_le_sum
  intro c hc
  rw [sourceFamily_primes hN hδ hδhi hb P j b hc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hsub :
      (fibre (lower j c) (upper N b c)).filter
        (fun q => (N-cofactor c*q).Prime ∧ ((N-cofactor c*q : ℕ) : ℝ) < Z) ⊆
      (fibre (lower j c) (upper N b c)).filter
        (fun q => (N-cofactor c*q).Prime ∧ ((N-cofactor c*q : ℕ) : ℝ) ≤ Z) := by
    intro q hq
    obtain ⟨hq,hp,hz⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq,hp,hz.le⟩
  exact_mod_cast card_le_card hsub

theorem source_family_prime_upper (heven : Even N) (D : ℕ) (Z : ℝ)
    (hD : 1 < D) (hZD : Z ≤ (D : ℝ)) :
    let W := convolutionWuWindows N Δ V
    let S := family N W P j b
    let L := sourceFamily hN hδ hδhi hb P j b
    outputMass N W S j b ≤ intervalMass N W S j b * ordinaryRosserMainSum true N 1 D Z +
      L.R1 D Z + L.R2 D Z + smallOutputMassReal N Z W S j b := by
  dsimp only
  have h := (sourceFamily hN hδ hδhi hb P j b).prime_upper_finite heven D Z hD hZD
  rw [sourceFamily_mass, sourceFamily_primeMass] at h
  exact h.trans (by linarith [sourceFamily_small_le hN hδ hδhi hb P j b Z])

omit P j b in

theorem mother_prime_pair_upper (p : SecondFunctionalParameters)
    (heven : Even N) (D : ℕ) (Z : ℝ) (hD : 1 < D) (hZD : Z ≤ (D : ℝ)) :
    let W := convolutionWuWindows N Δ V
    let R := fun d : ℕ => (N : ℝ) ^ (1/2-δ)/d
    let a2 := fun _ : ℕ => 1/p.kappa2
    let a3 := fun _ : ℕ => 1/p.kappa3
    let b := fun _ : ℕ => 1/p.s
    let P20 := fun d => HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d)
    let P21 := fun d => HighUnit.primePrefix21 (R d) (a3 d) (b d)
    let L20 := sourceFamily hN hδ hδhi hb P20 (Fin.last 3) b
    let L21 := sourceFamily hN hδ hδhi hb P21 (Fin.last 4) b
    HighUnitPrimeOutput.envelope20 N W R a2 a3 b + HighUnitPrimeOutput.envelope21 N W R a3 b ≤
      (HighUnit.boxedSigma20 N δ W a2 a3 b + HighUnit.boxedSigma21 N δ W a3 b) *
        ordinaryRosserMainSum true N 1 D Z + (L20.R1 D Z + L21.R1 D Z) +
        (L20.R2 D Z + L21.R2 D Z) +
        (smallOutputMassReal N Z W (family20 N W R a2 a3 b) (Fin.last 3) b +
          smallOutputMassReal N Z W (family21 N W R a3 b) (Fin.last 4) b) := by
  dsimp only
  have h20 := source_family_prime_upper hN hδ hδhi hb
    (fun d => HighUnit.primePrefix20 ((N : ℝ) ^ (1/2-δ)/d) (1/p.kappa2) (1/p.kappa3) (1/p.s))
    (Fin.last 3) (fun _ => 1/p.s) heven D Z hD hZD
  have h21 := source_family_prime_upper hN hδ hδhi hb
    (fun d => HighUnit.primePrefix21 ((N : ℝ) ^ (1/2-δ)/d) (1/p.kappa3) (1/p.s))
    (Fin.last 4) (fun _ => 1/p.s) heven D Z hD hZD
  obtain ⟨hM20,hM21,hE20,hE21⟩ := source_dictionary hN hδ hδhi hb
    (fun _ => 1/p.kappa2) (fun _ => 1/p.kappa3) (fun _ => 1/p.s)
  dsimp only at hM20 hM21 hE20 hE21 h20 h21
  rw [hM20,hM21,hE20,hE21]
  change _ ≤ _ at h20 h21
  dsimp only [family20,family21] at *
  nlinarith

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitErrorPayment

open scoped BigOperators Classical

namespace Wu2008DoubleSieve.HighUnitSieve

open Real Filter Finset

theorem source_small_power {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    let β := (1/2-δ)/2
    0 < β ∧ β < 1 ∧
      sqrt ((N : ℝ)^(1/2-δ)) = (N : ℝ)^β ∧
      0 ≤ sqrt ((N : ℝ)^(1/2-δ)) ∧ sqrt ((N : ℝ)^(1/2-δ)) < N ∧
      ∀ C : ℝ, C * sqrt ((N : ℝ)^(1/2-δ)) =
        C * N * log N ^ (0 : ℕ) / (N : ℝ)^(1-β) := by
  dsimp only
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpos : (0 : ℝ) < N := lt_trans zero_lt_one hNr
  have heq : sqrt ((N : ℝ)^(1/2-δ)) = (N : ℝ)^((1/2-δ)/2) := by
    rw [sqrt_eq_rpow, ← rpow_mul hpos.le]
    congr 1
    ring
  refine ⟨by linarith, by linarith, heq, sqrt_nonneg _, ?_, ?_⟩
  · rw [heq]
    simpa only [rpow_one] using
      rpow_lt_rpow_of_exponent_lt hNr (show (1/2-δ)/2 < 1 by linarith)
  · intro C
    rw [heq, pow_zero, mul_one, rpow_sub hpos, rpow_one]
    field_simp

theorem mother_R2_closedSmall_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ (T : ℕ) (hT : 4 ≤ T), ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let hN2 : 2 ≤ N := (show 2 ≤ 4 by omega).trans (hT.trans hN)
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊ + 1
      let Z := sqrt Q
      let R := fun d : ℕ => Q/d
      let a2 := fun _ : ℕ => 1/p.kappa2
      let a3 := fun _ : ℕ => 1/p.kappa3
      let b := fun _ : ℕ => 1/p.s
      let L20 := sourceFamily hN2 hδ hδhi hb
        (fun d => HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d)) (Fin.last 3) b
      let L21 := sourceFamily hN2 hδ hδhi hb
        (fun d => HighUnit.primePrefix21 (R d) (a3 d) (b d)) (Fin.last 4) b
      let E := L20.R2 D Z + L21.R2 D Z
      let S := smallOutputMassReal N Z W (family20 N W R a2 a3 b) (Fin.last 3) b +
        smallOutputMassReal N Z W (family21 N W R a3 b) (Fin.last 4) b
      E ≤ (ε/2) * boxTheta N Q W ∧ S ≤ (ε/2) * boxTheta N Q W ∧
        E + S ≤ ε * boxTheta N Q W := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+5)
  let G := H^(k+6)
  let β := (1/2-δ)/2
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hG : 0 < G := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hρ : 0 < 1-β := by dsimp [β]; linarith
  have heps : 0 < ε/2 := by positivity
  obtain ⟨C, hC, hEuler⟩ := LabelledPhysical.Family.R2_euler.{0}
  obtain ⟨T0, hT04, hT0⟩ := source_mother_small_pair k hδ hδhi
  obtain ⟨T1, _, hT1⟩ := omega3_absolute_power_log_relative k 5 hδ hδhi heps
    (show 0 < 4*C*F/log 2 by positivity) hη
  obtain ⟨T2, _, hT2⟩ := omega3_absolute_power_log_relative k 0 hδ hδhi heps
    (show 0 < 2*G by positivity) hρ
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  have hT4 : 4 ≤ T := hT04.trans (le_max_left _ _)
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb p hp hs
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2' : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN4 : 4 ≤ N := hT4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog1 := hT3 N hN3
  have hgeom := omega3_source_sieve_geometry hN2 hδ hδhi
  have hpow := source_small_power hN2 hδ hδhi
  obtain ⟨_, hf20, hf21, hsmall, _⟩ := hT0 N hN0 i Δ V hb p hp hs
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊ + 1
  let Z := sqrt Q
  let R := fun d : ℕ => Q/d
  let a2 := fun _ : ℕ => 1/p.kappa2
  let a3 := fun _ : ℕ => 1/p.kappa3
  let b := fun _ : ℕ => 1/p.s
  let L20 := sourceFamily hN2 hδ hδhi hb
    (fun d => HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d)) (Fin.last 3) b
  let L21 := sourceFamily hN2 hδ hδhi hb
    (fun d => HighUnit.primePrefix21 (R d) (a3 d) (b d)) (Fin.last 4) b
  have hmod : ∀ q ∈ omega3SieveModuli N D Z, q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hgeom.2.2.2.2.2.2.1
    dsimp only [D, Q] at hqd
    omega
  have hr20 := hEuler N (by omega) _ L20 D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (fun c hc => (hf20.1 c hc).2) (fun e => (hf20.2 e).trans
      (pow_le_pow_right₀ hH (show k+4 ≤ k+5 by omega)))
  have hr21 := hEuler N (by omega) _ L21 D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (fun c hc => (hf21.1 c hc).2) hf21.2
  have hr : L20.R2 D Z + L21.R2 D Z ≤ (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 2*C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) := by linarith
      _ ≤ 2*C*F*N*((2*log N)*log N^4/((N : ℝ)^η*log 2)) := by
        gcongr
        linarith
      _ = (4*C*F/log 2)*N*log N^5/(N : ℝ)^η := by ring
      _ ≤ _ := hT1 N hN1 i Δ V hb
  obtain ⟨hs20, hs21⟩ := hsmall Z hpow.2.2.2.1 hpow.2.2.2.2.1
  have hG20 : H^(k+4+1) ≤ G := pow_le_pow_right₀ hH (by omega)
  have hG21 : H^(k+5+1) = G := by congr 1
  have hs20' := hs20.trans (mul_le_mul_of_nonneg_right hG20 (sqrt_nonneg Q))
  have hs21' : smallOutputMassReal N Z W (family21 N W R a3 b) (Fin.last 4) b ≤ G*Z := by
    simpa only [hG21] using hs21
  have hsmallrel :
      smallOutputMassReal N Z W (family20 N W R a2 a3 b) (Fin.last 3) b +
      smallOutputMassReal N Z W (family21 N W R a3 b) (Fin.last 4) b ≤
      (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 2*G*Z := by linarith
      _ = (2*G)*N*log N^(0 : ℕ)/(N : ℝ)^(1-β) := hpow.2.2.2.2.2 (2*G)
      _ ≤ _ := hT2 N hN2' i Δ V hb
  exact ⟨hr, hsmallrel, by linarith⟩

theorem mother_prime_pair_R2_small_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ (T : ℕ) (hT : 4 ≤ T), ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s → Even N →
      let hN2 : 2 ≤ N := (show 2 ≤ 4 by omega).trans (hT.trans hN)
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊ + 1
      let Z := sqrt Q
      let R := fun d : ℕ => Q/d
      let a2 := fun _ : ℕ => 1/p.kappa2
      let a3 := fun _ : ℕ => 1/p.kappa3
      let b := fun _ : ℕ => 1/p.s
      let L20 := sourceFamily hN2 hδ hδhi hb
        (fun d => HighUnit.primePrefix20 (R d) (a2 d) (a3 d) (b d)) (Fin.last 3) b
      let L21 := sourceFamily hN2 hδ hδhi hb
        (fun d => HighUnit.primePrefix21 (R d) (a3 d) (b d)) (Fin.last 4) b
      HighUnitPrimeOutput.envelope20 N W R a2 a3 b +
        HighUnitPrimeOutput.envelope21 N W R a3 b ≤
        (HighUnit.boxedSigma20 N δ W a2 a3 b + HighUnit.boxedSigma21 N δ W a3 b) *
          ordinaryRosserMainSum true N 1 D Z + (L20.R1 D Z + L21.R1 D Z) +
          ε * boxTheta N Q W := by
  obtain ⟨T, hT, hpay⟩ := mother_R2_closedSmall_payment k hδ hδhi hε
  refine ⟨T, hT, ?_⟩
  intro N hN i Δ V hb p hp hs heven
  have hN2 : 2 ≤ N := (show 2 ≤ 4 by omega).trans (hT.trans hN)
  have hg := omega3_source_sieve_geometry hN2 hδ hδhi
  have hfinite := mother_prime_pair_upper hN2 hδ hδhi hb p heven
    (⌊(N : ℝ)^(1/2-δ)⌋₊+1) (sqrt ((N : ℝ)^(1/2-δ)))
    hg.2.2.2.2.1 hg.2.2.2.2.2.1
  have hpaid := (hpay N hN i Δ V hb p hp hs).2.2
  dsimp only at hfinite hpaid ⊢
  linarith

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitErrorInputs

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real

open scoped Classical

theorem r1Family_primes {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (high good : Bool) (x : Profile) :
    (r1Family N δ Δ V p high good).primes x =
      (sourceFamily N δ Δ V p high).primes x := by
  cases good <;> rfl

theorem r1Family_small_le_closedSmall {i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (p : SecondFunctionalParameters) (high good : Bool) (Z : ℝ) :
    (r1Family N δ Δ V p high good).small Z ≤
      closedSmall N δ p (convolutionWuWindows N Δ V) high Z := by
  let L := r1Family N δ Δ V p high good
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd
  have hsub := r1Family_subset (N := N) (δ := δ) (Δ := Δ) (V := V) p high good
  have hdata := r1Family_data (N := N) (δ := δ) (Δ := Δ) (V := V) p high good
  unfold LabelledPhysical.Family.small closedSmall
  calc
    _ ≤ ∑ x ∈ L.labels, (convolutionCoeff W x.1 : ℝ) *
        ((actualFibre N δ p x).filter (fun q => ((N-cofactor x*q : ℕ) : ℝ) ≤ Z)).card := by
      apply sum_le_sum
      intro x hx
      rw [(hdata x).1]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro q hq
      obtain ⟨hq, hp, hz⟩ := mem_filter.mp hq
      have hpr := (actualFamily_fibres p W high hd (mem_filter.mp (hsub hx)).1).2
      apply mem_filter.mpr
      refine ⟨?_, ?_⟩
      · rw [← hpr]
        apply mem_filter.mpr
        constructor
        · exact (r1Family_primes p high good x) ▸ hq
        · simpa only [(hdata x).2] using hp
      · exact le_of_lt (by simpa only [(hdata x).2] using hz)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun x hx => (mem_filter.mp (hsub hx)).1) (fun _ _ _ => by positivity)

theorem source_error_inputs (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let η := wuLocalExponent k δ / 10
      let H := max 1 (1/η)
      (∀ high good : Bool,
        let L := r1Family N δ Δ V p high good
        (∀ x ∈ L.labels, ∀ q, q.Prime → q ∣ L.cofactor x → q.Coprime N →
          (N : ℝ)^η ≤ (q : ℝ)) ∧
        (∀ e, (∑ x ∈ L.labels.filter (fun x => L.cofactor x = e), L.weight x) ≤ H^(k+5))) ∧
      (∀ Z : ℝ, 0 ≤ Z → Z < N →
        closedSmall N δ p (convolutionWuWindows N Δ V) false Z +
        closedSmall N δ p (convolutionWuWindows N Δ V) true Z ≤ 2*H^(k+6)*Z) := by
  obtain ⟨T0,hT0,hm⟩ := source_all_multiplicities k hδ hδhi
  obtain ⟨T1,_,hu⟩ := actual_family_uniform k hδ hδhi
  refine ⟨max T0 T1, hT0.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb p hp
  have hN0 := (le_max_left T0 T1).trans hN
  have hN1 := (le_max_right T0 T1).trans hN
  have hm' := hm N hN0 i Δ V hb p hp
  have hu' := (hu N hN1 i Δ V hb).2 p hp
  refine ⟨?_, hm'.2⟩
  intro high good
  let L := r1Family N δ Δ V p high good
  have hsub := r1Family_subset (N := N) (δ := δ) (Δ := Δ) (V := V) p high good
  have hdata := r1Family_data (N := N) (δ := δ) (Δ := Δ) (V := V) p high good
  constructor
  · intro x hx q hq hdiv hcop
    rw [(hdata x).2] at hdiv
    exact ((hu' high).2.2 x (hsub hx)).2.2 q hq hdiv hcop
  · intro e
    have hs : L.labels.filter (fun x => L.cofactor x = e) ⊆
        (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter (fun x => cofactor x = e) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp (hsub hx)).1, (hdata x).2.symm.trans he⟩
    calc
      _ = ∑ x ∈ L.labels.filter (fun x => L.cofactor x = e),
          (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) :=
        sum_congr rfl (fun x _ => (hdata x).1)
      _ ≤ ∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) high).filter
          (fun x => cofactor x = e), (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (max 1 (1/(wuLocalExponent k δ / 10)))^(k+arity high) := (hm'.1 high).1 e
      _ ≤ _ := pow_le_pow_right₀ (le_max_left 1 _) (by cases high <;> simp [arity])

end Wu2008DoubleSieve.HighNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighUnitR1

namespace Wu2008DoubleSieve.HighUnitSieve

open Finset Real Filter SecondFunctionalUnitPrimeFibre

open scoped Classical Topology

theorem source_R1_log_saving (k : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∃ hT : 4 ≤ T,
      ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ (n : ℕ), n ≤ 5 →
      ∀ (P : ∀ d : ℕ, Finset (Fin n → primeSlabPrimes ((N : ℝ)^(1/2-δ)/d)))
        (j : Fin n) (b : ℕ → ℝ) (Z : ℝ),
      (sourceFamily (by omega : 2 ≤ N) hδ hδhi hb P j b).R1
        (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z ≤ C*N / log (N : ℝ)^A := by
  have hη := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num : (0 : ℝ) < 10)
  let F : ℝ := (max 1 (1/(wuLocalExponent k δ / 10)))^(k+5)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨C, hC, T1, hT1, hd⟩ :=
    LabelledPhysical.Family.R1_log_saving A (wuLocalExponent k δ / 10) F hA hη hF hδ
  obtain ⟨T2, _, hs⟩ := source_fibres k hδ hδhi
  refine ⟨C, hC, max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb n hn P j b Z
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN4 := hT1.trans hN1
  obtain ⟨_, hG⟩ := hs N hN2 i Δ V hb
  have hg := hG n P j b
  apply hd N hN1 _ (sourceFamily (by omega) hδ hδhi hb P j b) _ _ _ Z
  · intro c hc
    exact ⟨(hg.1 c hc).1.power_lower, (hg.1 c hc).1.power_upper⟩
  · intro c hc
    change (1 : ℝ) ≤ (convolutionCoeff (convolutionWuWindows N Δ V) c.1 : ℝ)
    exact_mod_cast coefficient_pos hc
  · intro e
    exact (hg.2 e).trans (pow_le_pow_right₀ (le_max_left 1 _) (Nat.add_le_add_left hn k))

theorem mother_R1_log_saving (k : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∃ hT : 4 ≤ T,
      ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ (p : SecondFunctionalParameters) (Z : ℝ),
      let R := fun d : ℕ => (N : ℝ)^(1/2-δ)/d
      let b := fun _ : ℕ => 1/p.s
      let L20 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix20 (R d) (1/p.kappa2) (1/p.kappa3) (1/p.s)) (Fin.last 3) b
      let L21 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix21 (R d) (1/p.kappa3) (1/p.s)) (Fin.last 4) b
      L20.R1 (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z + L21.R1 (⌊(N : ℝ)^(1/2-δ)⌋₊+1) Z ≤
        C*N / log (N : ℝ)^A := by
  obtain ⟨C, hC, T, hT, hd⟩ := source_R1_log_saving k hδ hδhi hA
  refine ⟨2*C, by positivity, T, hT, ?_⟩
  intro N hN i Δ V hb p Z
  dsimp only
  have h20 := hd N hN i Δ V hb 4 (by omega)
    (fun d => HighUnit.primePrefix20 _ (1/p.kappa2) (1/p.kappa3) (1/p.s))
    (Fin.last 3) (fun _ => 1/p.s) Z
  have h21 := hd N hN i Δ V hb 5 (by omega)
    (fun d => HighUnit.primePrefix21 _ (1/p.kappa3) (1/p.s))
    (Fin.last 4) (fun _ => 1/p.s) Z
  exact (add_le_add h20 h21).trans_eq (by ring)

theorem mother_R1_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, ∃ hT : 4 ≤ T, ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ (p : SecondFunctionalParameters) (Z : ℝ),
      let Q := (N : ℝ)^(1/2-δ)
      let R := fun d : ℕ => Q/d
      let b := fun _ : ℕ => 1/p.s
      let L20 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix20 (R d) (1/p.kappa2) (1/p.kappa3) (1/p.s)) (Fin.last 3) b
      let L21 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix21 (R d) (1/p.kappa3) (1/p.s)) (Fin.last 4) b
      L20.R1 (⌊Q⌋₊+1) Z + L21.R1 (⌊Q⌋₊+1) Z ≤
        ε * boxTheta N Q (convolutionWuWindows N Δ V) := by
  obtain ⟨C, hC, T1, hT1, hd⟩ := mother_R1_log_saving k hδ hδhi
    (show (0 : ℝ) < (5*k+3 : ℕ) by positivity)
  obtain ⟨c, hc, T2, hTheta⟩ := wu_boxTheta_lower k hδ hδhi
  obtain ⟨T3, hlogT⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (C/(ε*c))))
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb p Z
  dsimp only
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 _).trans ((le_max_right T1 _).trans hN)
  have hlog := log_pos (by exact_mod_cast (show 1 < N by have := hT1.trans hN1; omega) : (1 : ℝ) < N)
  have hr := hd N hN1 i Δ V hb p Z
  dsimp only at hr
  rw [rpow_natCast] at hr
  have htheta := hTheta N hN2 i hb.1 Δ hb.2.1 hb.2.2.1 V
    hb.2.2.2.2.1 hb.2.2.2.2.2
  have hbudget : C / log (N : ℝ) ≤ ε*c := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hc)).mp (hlogT N hN3)
    dsimp only [Function.comp_apply] at h
    nlinarith
  calc
    _ ≤ C*N / log (N : ℝ)^(5*k+3) := hr
    _ = (C/log (N : ℝ))*((N : ℝ)/log (N : ℝ)^(5*k+2)) := by
      rw [show 5*k+3 = (5*k+2)+1 by omega, pow_succ]
      ring
    _ ≤ (ε*c)*((N : ℝ)/log (N : ℝ)^(5*k+2)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = ε*(c*(N : ℝ)/log (N : ℝ)^(5*k+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

theorem mother_R1_sieve_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, ∃ hT : 4 ≤ T, ∀ (N : ℕ) (hN : T ≤ N),
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ) (hb : wuSourceBox k δ N i Δ V),
      ∀ p : SecondFunctionalParameters,
      let Q := (N : ℝ)^(1/2-δ)
      let R := fun d : ℕ => Q/d
      let b := fun _ : ℕ => 1/p.s
      let L20 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix20 (R d) (1/p.kappa2) (1/p.kappa3) (1/p.s)) (Fin.last 3) b
      let L21 := sourceFamily (by omega : 2 ≤ N) hδ hδhi hb
        (fun d => HighUnit.primePrefix21 (R d) (1/p.kappa3) (1/p.s)) (Fin.last 4) b
      L20.R1 (⌊Q⌋₊+1) (sqrt Q) + L21.R1 (⌊Q⌋₊+1) (sqrt Q) ≤
        ε * boxTheta N Q (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT, hd⟩ := mother_R1_relative k hδ hδhi hε
  exact ⟨T, hT, fun N hN i Δ V hb p => hd N hN i Δ V hb p _⟩

end Wu2008DoubleSieve.HighUnitSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitActualFamily

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

open FourPrimeUnit (word)

noncomputable def actualFamily {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    LabelledPhysical.Family Gamma16Profile N :=
  physicalFamily N W (fun d => wuLocalCutoff N δ d p.S)
    (fun d => wuLocalCutoff N δ d p.kappa1) (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j) hd

noncomputable def actualRawFibre (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 4) : Gamma16Profile → Finset ℕ :=
  rawFibre N (fun d => wuLocalCutoff N δ d p.kappa2)
    (fun d => wuLocalCutoff N δ d p.kappa3) (fun d => wuLocalCutoff N δ d p.s) (word j)

noncomputable def actualRawMass {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) : ℝ :=
  ∑ x ∈ actualProfiles N δ p W j,
    (convolutionCoeff W x.1 : ℝ) * (actualRawFibre N δ p j x).card

theorem actualFamily_dictionary {i : ℕ} (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (actualFamily N δ p W j hd).primeMass = actualEnvelope N δ p W j ∧
    (actualFamily N δ p W j hd).mass = actualRawMass N δ p W j :=
  ⟨physical_primeMass_dictionary hd, physical_mass_dictionary hd⟩

theorem actualFamily_fibres {i N : ℕ} {δ : ℝ} (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    {x : Gamma16Profile} (hx : x ∈ actualProfiles N δ p W j) :
    (actualFamily N δ p W j hd).primes x = actualRawFibre N δ p j x ∧
    ((actualFamily N δ p W j hd).primes x).filter
      (fun q => (N-gamma16Cofactor x*q).Prime) = actualFibre N δ p j x := by
  have hraw : (actualFamily N δ p W j hd).primes x = actualRawFibre N δ p j x :=
    (rawFibre_eq_profile (N := N) _ _ _ _ x (profile_cofactor_pos hd hx)).symm
  refine ⟨hraw, ?_⟩
  rw [hraw]
  exact (fibre_eq_raw_filter N _ _ _ _ x).symm

theorem actualFamily_test_dictionary {i N : ℕ} {δ : ℝ} (p : SecondFunctionalParameters)
    (W : Fin i → Finset ℕ) (j : Fin 4) (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d)
    (test : Gamma16Profile → ℕ → ℝ) :
    (∑ x ∈ (actualFamily N δ p W j hd).labels,
      ∑ q ∈ (actualFamily N δ p W j hd).primes x, test x q) =
    ∑ x ∈ actualProfiles N δ p W j, ∑ q ∈ actualRawFibre N δ p j x, test x q :=
  physical_sum_dictionary hd test

noncomputable def sourceFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) :
    LabelledPhysical.Family Gamma16Profile N :=
  actualFamily N δ p (convolutionWuWindows N Δ V) j
    (fun _ hd => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) hd)

structure PhysicalGeometry (N : ℕ) (η : ℝ) (L : LabelledPhysical.Family Gamma16Profile N)
    (x : Gamma16Profile) : Prop where
  positive : 0 < L.cofactor x
  le_N : L.cofactor x ≤ N
  power_lower : (N : ℝ)^η ≤ L.cofactor x
  power_upper : (L.cofactor x : ℝ) ≤ (N : ℝ)^(1-η)
  lower_two : 2 ≤ L.lower x
  lower_large : (N : ℝ)^η ≤ L.lower x
  feasible : L.lower x ≤ L.upper x
  physical : (L.cofactor x : ℝ) * L.upper x ≤ N

theorem actual_source_geometry {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 4) {x : Gamma16Profile}
    (hx : x ∈ (sourceFamily N δ Δ V p j).labels) :
    PhysicalGeometry N (wuLocalExponent k δ / 10) (sourceFamily N δ Δ V p j) x := by
  have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
    (mem_filter.mp hx).1
  obtain ⟨hd,hm,_,_,_,_,_,_,_,_,hcap⟩ := profile_data hprof
  have hlarge := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd hm
  have hg := (sourceFamily N δ Δ V p j).geometry x hx
  have hpos : 0 < gamma16Cofactor x := hg.1
  have hle : gamma16Cofactor x ≤ N :=
    (Nat.le_mul_of_pos_right _ hlarge.1.pos).trans hcap
  have hpow : (N : ℝ)^(wuLocalExponent k δ / 10) ≤ gamma16Cofactor x :=
    hlarge.2.trans (by exact_mod_cast Nat.le_of_dvd hpos (penultimate_dvd x))
  exact ⟨hpos,hle,hpow,omega3_cofactor_power_gap (by omega) hlarge.2 hcap,
    hg.2.1,hlarge.2.trans (le_max_left _ _),hg.2.2.1,hg.2.2.2⟩

theorem sourceFamily_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) :
    (sourceFamily N δ Δ V p j).primeMass =
      actualEnvelope N δ p (convolutionWuWindows N Δ V) j ∧
    (sourceFamily N δ Δ V p j).mass =
      actualRawMass N δ p (convolutionWuWindows N Δ V) j :=
  actualFamily_dictionary N δ p (convolutionWuWindows N Δ V) j _

theorem sourceFamily_test_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (test : Gamma16Profile → ℕ → ℝ) :
    (∑ x ∈ (sourceFamily N δ Δ V p j).labels,
      ∑ q ∈ (sourceFamily N δ Δ V p j).primes x, test x q) =
    ∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j,
      ∑ q ∈ actualRawFibre N δ p j x, test x q :=
  actualFamily_test_dictionary p (convolutionWuWindows N Δ V) j _ test

theorem sourceFamily_mask {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) {x : Gamma16Profile}
    (hx : x ∈ (sourceFamily N δ Δ V p j).labels) :
    2 ≤ x.2.2.2.2 ∧ Sifted (x.1*x.2.2.2.1*x.2.2.1*N) x.2.2.2.2 x.2.1 := by
  have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
    (mem_filter.mp hx).1
  obtain ⟨_,_,_,_,_,hn,hs,_⟩ := profile_data hprof
  exact ⟨hn,hs⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalHighNonunitErrorPayment

namespace Wu2008DoubleSieve.HighNonunit

open Finset Real Filter

open scoped Classical

theorem source_R2_small_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ good0 good1 : Bool,
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊+1
      let Z := sqrt Q
      let L0 := r1Family N δ Δ V p false good0
      let L1 := r1Family N δ Δ V p true good1
      let E := L0.R2 D Z + L1.R2 D Z
      let S := closedSmall N δ p W false Z + closedSmall N δ p W true Z
      1 < D ∧ Z ≤ (D : ℝ) ∧ Z ≤ N ∧
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) ∧
      E ≤ (ε/2)*boxTheta N Q W ∧ S ≤ (ε/2)*boxTheta N Q W ∧
      E + S ≤ ε*boxTheta N Q W ∧
      E + (L0.small Z + L1.small Z) ≤ ε*boxTheta N Q W := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+5)
  let G := H^(k+6)
  let β := (1/2-δ)/2
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hG : 0 < G := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hρ : 0 < 1-β := by dsimp [β]; linarith
  have heps : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hEuler⟩ := LabelledPhysical.Family.R2_euler_relative.{0}
  obtain ⟨T0,hT04,hT0⟩ := source_error_inputs k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 5 hδ hδhi heps
    (show 0 < 4*C*F/log 2 by positivity) hη
  obtain ⟨T2,_,hT2⟩ := omega3_absolute_power_log_relative k 0 hδ hδhi heps
    (show 0 < 2*G by positivity) hρ
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  have hT4 : 4 ≤ T := hT04.trans (le_max_left _ _)
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb p hp good0 good1
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2' : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN4 : 4 ≤ N := hT4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog1 := hT3 N hN3
  have hgeom := omega3_source_sieve_geometry hN2 hδ hδhi
  have hpow := HighUnitSieve.source_small_power hN2 hδ hδhi
  have hin := hT0 N hN0 i Δ V hb p hp
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let L0 := r1Family N δ Δ V p false good0
  let L1 := r1Family N δ Δ V p true good1
  have hmod : ∀ q ∈ omega3SieveModuli N D Z, q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hgeom.2.2.2.2.2.2.1
    dsimp only [D,Q] at hqd
    omega
  have hr0 := hEuler N (by omega) _ L0 D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (hin.1 false good0).1 (hin.1 false good0).2
  have hr1 := hEuler N (by omega) _ L1 D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (hin.1 true good1).1 (hin.1 true good1).2
  have hr : L0.R2 D Z + L1.R2 D Z ≤ (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 2*C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) := by linarith
      _ ≤ 2*C*F*N*((2*log N)*log N^4/((N : ℝ)^η*log 2)) := by
        gcongr
        linarith
      _ = (4*C*F/log 2)*N*log N^5/(N : ℝ)^η := by ring
      _ ≤ _ := hT1 N hN1 i Δ V hb
  have hs : closedSmall N δ p W false Z + closedSmall N δ p W true Z ≤
      (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 2*G*Z := hin.2 Z hpow.2.2.2.1 hpow.2.2.2.2.1
      _ = (2*G)*N*log N^(0 : ℕ)/(N : ℝ)^(1-β) := hpow.2.2.2.2.2 (2*G)
      _ ≤ _ := hT2 N hN2' i Δ V hb
  have hs0 := r1Family_small_le_closedSmall (N := N) (δ := δ) (Δ := Δ) (V := V) p false good0 Z
  have hs1 := r1Family_small_le_closedSmall (N := N) (δ := δ) (Δ := Δ) (V := V) p true good1 Z
  refine ⟨hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.1, hgeom.2.2.2.1, hmod,
    hr, hs, by linarith, ?_⟩
  change L0.R2 D Z + L1.R2 D Z + (L0.small Z + L1.small Z) ≤ ε*boxTheta N Q W
  linarith

end Wu2008DoubleSieve.HighNonunit

end
