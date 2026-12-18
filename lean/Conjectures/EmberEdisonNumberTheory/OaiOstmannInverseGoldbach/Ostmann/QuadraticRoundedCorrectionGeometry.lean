import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticEulerCancellation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMainCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators
open MonoidAlgebra

noncomputable def quadraticMainAlpha (D K w : ℕ) : ℤ :=
  ∑ e ∈ D.divisors, ∑ b ∈ oddSquarefreeRange K,
    if e * b = w then ArithmeticFunction.moebius e else 0

noncomputable def quadraticMainBeta (D K w : ℕ) : ℤ :=
  ∑ u ∈ D.divisors, ∑ v ∈ (oddSquarefreeRange K).filter (D.Coprime ·),
    if u ^ 2 * v = w then ArithmeticFunction.moebius u else 0

noncomputable def quadraticMainGamma (D K w : ℕ) : ℤ :=
  quadraticMainAlpha D K w - quadraticMainBeta D K w

 theorem quadratic_euler_coefficient {D R : ℕ} (hD : Squarefree D)
    (hR : Squarefree R) (hDR : D.Coprime R) (w : ℕ) :
    (∑ e ∈ D.divisors, ∑ b ∈ (D * R).divisors,
      if e * b = w then ArithmeticFunction.moebius e else 0) =
    ∑ u ∈ D.divisors, ∑ v ∈ R.divisors,
      if u ^ 2 * v = w then ArithmeticFunction.moebius u else 0 := by
  have hh := congrArg (fun f : MonoidAlgebra ℤ ℕ => f.coeff w)
    (quadratic_euler_cancellation hD hR hDR)
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    mul_one, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply] at hh
  calc
    _ = ∑ b ∈ (D * R).divisors, ∑ e ∈ D.divisors,
        if e * b = w then ArithmeticFunction.moebius e else 0 := Finset.sum_comm
    _ = _ := hh
    _ = _ := Finset.sum_comm


theorem quadratic_main_coefficient_eq_of_cover {D R K w : ℕ}
    (hD : Squarefree D) (hR : Squarefree R) (hDR : D.Coprime R)
    (hDo : Odd D) (hRo : Odd R)
    (hcover : oddSquarefreeRange K ⊆ (D * R).divisors) (hw : w ≤ K) :
    quadraticMainAlpha D K w = quadraticMainBeta D K w := by
  have hproduct := (Nat.squarefree_mul hDR).mpr ⟨hD, hR⟩
  have hcoverR : (oddSquarefreeRange K).filter (D.Coprime ·) ⊆ R.divisors := by
    intro v hv
    obtain ⟨hv, hcop⟩ := Finset.mem_filter.mp hv
    have hd := Nat.dvd_of_mem_divisors (hcover hv)
    exact Nat.mem_divisors.mpr ⟨hcop.symm.dvd_of_dvd_mul_left hd, hR.ne_zero⟩
  have halpha : quadraticMainAlpha D K w =
      ∑ e ∈ D.divisors, ∑ b ∈ (D * R).divisors,
        if e * b = w then ArithmeticFunction.moebius e else 0 := by
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_subset hcover
    intro b hb hn
    have hbpos := Nat.pos_of_mem_divisors hb
    have hbs := hproduct.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    have hbo := (hDo.mul hRo).of_dvd_nat (Nat.dvd_of_mem_divisors hb)
    have hne : e * b ≠ w := by
      intro heq
      have hbK : b ≤ K := (Nat.le_mul_of_pos_left b (Nat.pos_of_mem_divisors he)).trans
        (heq ▸ hw)
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbpos, hbK⟩, hbo, hbs⟩)
    exact ite_eq_right hne
  have hbeta : quadraticMainBeta D K w =
      ∑ u ∈ D.divisors, ∑ v ∈ R.divisors,
        if u ^ 2 * v = w then ArithmeticFunction.moebius u else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_subset hcoverR
    intro v hv hn
    have hvpos := Nat.pos_of_mem_divisors hv
    have hvs := hR.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)
    have hvo := hRo.of_dvd_nat (Nat.dvd_of_mem_divisors hv)
    have hcop : D.Coprime v := hDR.of_dvd_right (Nat.dvd_of_mem_divisors hv)
    have hne : u ^ 2 * v ≠ w := by
      intro heq
      have hvK : v ≤ K := (Nat.le_mul_of_pos_left v
        (pow_pos (Nat.pos_of_mem_divisors hu) 2)).trans (heq ▸ hw)
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hvpos, hvK⟩, hvo, hvs⟩, hcop⟩)
    exact ite_eq_right hne
  rw [halpha, hbeta]
  exact quadratic_euler_coefficient hD hR hDR w

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCorrectionWeightBalance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_correction_weight_identity {M H : ℝ} {e B : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B) :
    (M / ((e : ℝ) * H)) * quadraticCorrectionBase M H e B =
      Real.sqrt M / (Real.sqrt e * Real.sqrt B) := by
  rw [quadratic_correction_base_formula hM hH he hB]
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hsM := Real.sq_sqrt hM.le
  have hse := Real.sq_sqrt heR.le
  have hsM₀ := (Real.sqrt_pos.mpr hM).ne'
  have hse₀ := (Real.sqrt_pos.mpr heR).ne'
  have hsB₀ := (Real.sqrt_pos.mpr (show (0 : ℝ) < B by exact_mod_cast hB)).ne'
  field_simp
  nlinarith

theorem quadratic_low_weight_balance {M H J : ℝ} {e B D : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B) (hD : 0 < D)
    (hJ : 1 ≤ J) (hcut : (D : ℝ) ≤ 2 * quadraticCorrectionBase M H e B * J) :
    M / ((e : ℝ) * H) ≤
      2 * J * min (M / ((e : ℝ) * H))
        (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D)) := by
  let α := M / ((e : ℝ) * H)
  let β := Real.sqrt M / (Real.sqrt e * Real.sqrt B)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hi : α * quadraticCorrectionBase M H e B = β :=
    quadratic_correction_weight_identity hM hH he hB
  have hh := mul_le_mul_of_nonneg_left hcut hα
  have hab : α ≤ 2 * J * (β / D) := by
    calc
      α ≤ (2 * J * β) / D := (le_div_iff₀ hDR).mpr (by nlinarith [hi])
      _ = _ := by ring
  have hαJ : α ≤ 2 * J * α := by nlinarith
  change α ≤ 2 * J * min α (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D))
  have heq : Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) = β / D := by dsimp [β]; ring
  rw [heq]
  by_cases hle : α ≤ β / D
  · rw [min_eq_left hle]
    exact hαJ
  · rw [min_eq_right (le_of_not_ge hle)]
    exact hab

theorem quadratic_high_weight_balance {M H J : ℝ} {e B D : ℕ}
    (hM : 0 < M) (hH : 0 < H) (he : 0 < e) (hB : 0 < B) (hD : 0 < D)
    (hJ : 1 ≤ J) (hcut : quadraticCorrectionBase M H e B / (8 * J) ≤ (D : ℝ)) :
    Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) ≤
      8 * J * min (M / ((e : ℝ) * H))
        (Real.sqrt M / (Real.sqrt e * Real.sqrt B * D)) := by
  let α := M / ((e : ℝ) * H)
  let β := Real.sqrt M / (Real.sqrt e * Real.sqrt B)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hJpos : 0 < 8 * J := by positivity
  have hi : α * quadraticCorrectionBase M H e B = β :=
    quadratic_correction_weight_identity hM hH he hB
  have hcut' : quadraticCorrectionBase M H e B ≤ (D : ℝ) * (8 * J) :=
    (div_le_iff₀ hJpos).mp hcut
  have hh := mul_le_mul_of_nonneg_left hcut' hα
  have hab : β / D ≤ 8 * J * α := by
    apply (div_le_iff₀ hDR).mpr
    nlinarith [hi]
  have hβJ : β / D ≤ 8 * J * (β / D) := by
    have hn : 0 ≤ β / D := div_nonneg hβ hDR.le
    nlinarith
  have heq : Real.sqrt M / (Real.sqrt e * Real.sqrt B * D) = β / D := by dsimp [β]; ring
  rw [heq]
  change β / D ≤ 8 * J * min α (β / D)
  by_cases hle : α ≤ β / D
  · rw [min_eq_left hle]
    exact hab
  · rw [min_eq_right (le_of_not_ge hle)]
    exact hβJ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSecondDyadic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def quadraticSecondDyadicCore (ρ : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : 1 ≤ |a|)
    (M B N J : ℝ) (e q b : ℕ) : ℂ :=
  let X₀ := Real.sqrt ((e : ℝ) * N ^ 2 / (M * B))
  quadraticSecondPoissonCore q ρ a ha (quadraticSecondScale M e q b)
    (quadraticSecondLower X₀ J) (quadraticSecondUpper X₀ J) (quadraticSecondWindow J)

theorem quadratic_second_dyadic (ρ : 𝓢(ℝ, ℂ)) (a : ℝ)
    (ha : 1 ≤ |a|) (hρ : ∀ t < 1 / 2, ρ t = 0) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M B N J : ℝ,
      0 < M → 0 < B → 0 < N → 1 ≤ J →
      ∀ e q b : ℕ, 0 < e → q ≠ 1 → B ≤ b → (b : ℝ) ≤ 2 * B →
      N ^ 2 ≤ q → (q : ℝ) ≤ 4 * N ^ 2 →
      ‖(∑' c : ℕ+, (1 : DirichletCharacter ℂ q) (c : ZMod q) *
        𝓕 ρ (a * b * (c : ℝ) ^ 2 / ((e : ℝ) * q / M))) -
          quadraticSecondDyadicCore ρ a ha M B N J e q b‖ ≤
        C * quadraticSecondScale M e q b / J ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_second_poisson ρ a ha hρ A
  refine ⟨C, hC, ?_⟩
  intro M B N J hM hB hN hJ e q b he hq1 hb hb' hq hq'
  have hbR : 0 < (b : ℝ) := hB.trans_le hb
  have hqR : 0 < (q : ℝ) := (sq_pos_of_pos hN).trans_le hq
  have hb₀ : 0 < b := by exact_mod_cast hbR
  have hq₀ : 0 < q := by exact_mod_cast hqR
  let : NeZero q := ⟨hq₀.ne'⟩
  let X₀ := Real.sqrt ((e : ℝ) * N ^ 2 / (M * B))
  have hX₀ : 0 < X₀ := Real.sqrt_pos.mpr (by positivity)
  have hX := quadraticSecondScale_pos hM he hq₀ hb₀
  obtain ⟨hlo, hhi⟩ := quadraticSecondScale_dyadic hM hB hN he hb hb' hq hq'
  obtain ⟨hU, hV, hUX, hXV, hL⟩ := quadratic_second_cutoffs hX₀ hJ hlo hhi
  have hh := hc q hq1 (quadraticSecondScale M e q b)
    (quadraticSecondLower X₀ J) (quadraticSecondUpper X₀ J) J
    hX hU hV hJ hUX hXV (quadraticSecondWindow J) hL
  simpa only [quadraticSecondScale_argument hM he hq₀ hb₀,
    quadraticSecondDyadicCore, X₀] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRoundedCorrectionGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem quadratic_correction_base_mono {M H N : ℝ} {e B : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hHN : H ≤ N) (he : 0 < e) (hB : 0 < B) :
    quadraticCorrectionBase M H e B ≤ quadraticCorrectionBase M N e B := by
  rw [quadratic_correction_base_formula hM hH he hB,
    quadratic_correction_base_formula hM (hH.trans_le hHN) he hB]
  gcongr

theorem quadratic_correction_base_double {M H N : ℝ} {e B : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hN : 0 < N) (hNH : N ≤ 2 * H)
    (he : 0 < e) (hB : 0 < B) :
    quadraticCorrectionBase M N e B ≤ 2 * quadraticCorrectionBase M H e B := by
  rw [quadratic_correction_base_formula hM hH he hB,
    quadratic_correction_base_formula hM hN he hB]
  calc
    _ ≤ (2 * H) * Real.sqrt e / (Real.sqrt M * Real.sqrt B) := by gcongr
    _ = _ := by ring

theorem quadratic_rounded_correction_band {M H N J : ℝ} {e B b D d : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hHN : H ≤ N) (hNH : N ≤ 2 * H)
    (he : 0 < e) (hB : 0 < B) (hJ : 1 ≤ J)
    (hb : B ≤ b) (hb' : b ≤ 2 * B) (hd : D < d) (hd' : d ≤ 2 * D) :
    ((d : ℝ) ≤ quadraticSecondUpper (quadraticCorrectionBase M H e b) J →
      (D : ℝ) ≤ 2 * quadraticCorrectionBase M N e B * J) ∧
    (quadraticSecondLower (quadraticCorrectionBase M H e b) J < (d : ℝ) →
      quadraticCorrectionBase M N e B / (8 * (2 * J)) ≤ (D : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := quadratic_correction_divisor_band hM hH he hB hJ hb hb' hd hd'
  have hbase := quadratic_correction_base_mono hM hH hHN he hB
  have hbase' := quadratic_correction_base_double hM hH (hH.trans_le hHN) hNH he hB
  constructor
  · intro h
    apply (hlo h).le.trans
    gcongr
  · intro h
    apply le_trans _ (hhi h).le
    calc
      _ ≤ (2 * quadraticCorrectionBase M H e B) / (8 * (2 * J)) := by gcongr
      _ = _ := by ring

end Ostmann

end OAI

end
