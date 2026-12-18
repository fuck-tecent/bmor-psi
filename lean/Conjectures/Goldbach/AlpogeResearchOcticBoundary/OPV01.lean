import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.MvPolynomialAeval -/
section
noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module


namespace ackBoundThin

def MvPolynomialCardCondition_27 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a ρ : PadicAlgCl p) (w : Valuation F Γ) : Prop :=
  (∀ g, primrecSucc (w g) = 0) ∧ (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) ∧
  (∀ P : (PadicAlgCl p)[X], w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) =
    P.support.sup fun n => w (algebraMap _ F (P.coeff n))) ∧ w η < 1

def PlacePadicAlgClCondition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (z η : F)
    (a : PadicAlgCl p) (u : Valuation F Γ) : Prop :=
  PlaceImpl (PadicAlgCl p) u ∧ primrecSucc (u (z - algebraMap _ F a)) = 1 ∧
    ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ u (η - algebraMap _ F t) < 1

theorem existsFlatVleft {p : ℕ} [Fact p.Prime] {c : PadicAlgCl p} (hc : ‖c‖ < 1) :
    ∃ ρ : PadicAlgCl p, IntegralIdentityLogCondition c 0 ρ := by
  by_cases h0 : c = 0
  · obtain ⟨ρ, h1, h2⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
    refine ⟨ρ, Or.inr rfl, norm_pos_iff.mp h1, h2, ?_⟩
    rw [h0, norm_zero]
    exact lt_max_of_lt_right h1
  · obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
    have h1 : ‖ρ‖ ^ 2 = ‖c‖ := by rw [← norm_pow, hρ]
    have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr h0
    have kInProof : ρ ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hρ]; norm_num)
    have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.mpr kInProof
    refine ⟨ρ, Or.inr rfl, kInProof, ?_, ?_⟩
    · nlinarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      nlinarith

namespace existsValuation_5

def absoluteValuePadicAlgCl (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ := {
  toFun := fun x => ‖x‖
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' := fun _ => norm_eq_zero, add_le' := norm_add_le }

theorem normIdentity_92 (p : ℕ) [Fact p.Prime] (x : PadicAlgCl p) :
    absoluteValuePadicAlgCl p x = ‖x‖ :=
  rfl

theorem isNonarchimedeanInProof_8 (p : ℕ) [Fact p.Prime] :
    IsNonarchimedean (absoluteValuePadicAlgCl p) :=
  PadicAlgCl.isNonarchimedean p

theorem isNonarchimedeanEqCoeff {p : ℕ} [Fact p.Prime] :
    ∃ v : AbsoluteValue (PadicAlgCl p)[X] ℝ, IsNonarchimedean v ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ v P) ∧ ∃ n, v P = ‖P.coeff n‖ := by
  have hna := isNonarchimedeanInProof_8 p
  have hI := gaussNorm_isAbsoluteValue (v := absoluteValuePadicAlgCl p) (c := 1) hna one_pos
  refine ⟨IsAbsoluteValue.toAbsoluteValue (gaussNorm (absoluteValuePadicAlgCl p) 1), ?_, ?_⟩
  · exact isNonarchimedean_gaussNorm (absoluteValuePadicAlgCl p) hna zero_le_one
  · intro P
    refine ⟨fun n => ?_, ?_⟩
    · have h := P.le_gaussNorm (absoluteValuePadicAlgCl p) zero_le_one n
      simpa [normIdentity_92] using h
    · obtain ⟨n, hn⟩ := P.exists_eq_gaussNorm (absoluteValuePadicAlgCl p) 1
      exact ⟨n, by simpa [normIdentity_92] using hn⟩

theorem algebraMapIdentity_606 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) {P Q : K[X]}
    (hQ : Q ≠ 0) :
    v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).num /
      v (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q).denom = v P / v Q := by
  set f := algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q with hf
  have hd := RatFunc.denom_ne_zero f
  have hQ' : algebraMap K[X] (RatFunc K) Q ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hd' : algebraMap K[X] (RatFunc K) f.denom ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have h1 : algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom =
      algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q := RatFunc.num_div_denom f
  rw [div_eq_div_iff hd' hQ', ← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective K h1
  have h3 : v f.num * v Q = v P * v f.denom := by rw [← map_mul, ← map_mul, h2]
  rw [div_eq_div_iff (v.pos hd).ne' (v.pos hQ).ne']
  exact h3


theorem isNonarchimedeanIdentity_5 {K : Type} [Field K] (v : AbsoluteValue K[X] ℝ) (hvImpl : IsNonarchimedean v) :
    ∃ v' : AbsoluteValue (RatFunc K) ℝ, IsNonarchimedean v' ∧
      ∀ P : K[X], v' (algebraMap K[X] (RatFunc K) P) = v P := by
  let g : RatFunc K → ℝ := fun f => v f.num / v f.denom
  have hg : ∀ P Q : K[X], Q ≠ 0 →
      g (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) = v P / v Q :=
    fun P Q hQ => algebraMapIdentity_606 v hQ
  have hrep : ∀ x : RatFunc K, ∃ a b : K[X], b ≠ 0 ∧
      x = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    fun x => ⟨x.num, x.denom, RatFunc.denom_ne_zero x, (RatFunc.num_div_denom x).symm⟩
  have hNeInProof : ∀ b : K[X], b ≠ 0 → algebraMap K[X] (RatFunc K) b ≠ 0 := fun b hb => by
    rwa [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective K)]
  have hnn : ∀ x, 0 ≤ g x := fun x => div_nonneg (v.nonneg _) (v.nonneg _)
  have hmul : ∀ x y, g (x * y) = g x * g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_mul_div_comm, ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), hg _ _ (mul_ne_zero hb hd), hg _ _ hb,
      hg _ _ hd, map_mul v, map_mul v, div_mul_div_comm]
  have hzeroImpl : ∀ x, g x = 0 ↔ x = 0 := by
    intro x
    have hd := v.pos (RatFunc.denom_ne_zero x)
    change v x.num / v x.denom = 0 ↔ x = 0
    rw [div_eq_zero_iff, or_iff_left hd.ne', AbsoluteValue.eq_zero, RatFunc.num_eq_zero_iff]
  have hna : ∀ x y, g (x + y) ≤ g x ⊔ g y := by
    intro x y
    obtain ⟨a, b, hb, rfl⟩ := hrep x
    obtain ⟨c, d, hd, rfl⟩ := hrep y
    rw [div_add_div _ _ (hNeInProof b hb) (hNeInProof d hd), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_mul (algebraMap K[X] (RatFunc K)), ← map_mul (algebraMap K[X] (RatFunc K)),
      ← map_add, hg _ _ (mul_ne_zero hb hd), hg _ _ hb, hg _ _ hd, map_mul v]
    have hb' := v.pos hb
    have hd' := v.pos hd
    rw [div_le_iff₀ (mul_pos hb' hd')]
    refine (hvImpl _ _).trans (max_le ?_ ?_)
    · calc v (a * d) = v a / v b * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_left (mul_pos hb' hd').le
    · calc v (b * c) = v c / v d * (v b * v d) := by rw [map_mul v]; field_simp
        _ ≤ (v a / v b ⊔ v c / v d) * (v b * v d) :=
          mul_le_mul_of_nonneg_right le_sup_right (mul_pos hb' hd').le
  refine ⟨{ toFun := g
            map_mul' := hmul
            nonneg' := hnn
            eq_zero' := hzeroImpl, add_le' := fun x y => (hna x y).trans
              (max_le (le_add_of_nonneg_right (hnn y)) (le_add_of_nonneg_left (hnn x))) },
    fun x y => hna x y, fun P => ?_⟩
  change v (algebraMap K[X] (RatFunc K) P).num / v (algebraMap K[X] (RatFunc K) P).denom = v P
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one v, div_one]

theorem normLeMax_22 {E : Type} [Field E] (v : AbsoluteValue E ℝ) (hvImpl : IsNonarchimedean v) :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (f : E →+* L),
      (∀ x, ‖f x‖ = v x) ∧ ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine ⟨UniformSpace.Completion (WithAbs v), inferInstance, inferInstance,
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom, ?_, ?_⟩
  · intro x
    change ‖((WithAbs.toAbs v x : WithAbs v) : UniformSpace.Completion (WithAbs v))‖ = v x
    rw [UniformSpace.Completion.norm_coe]
    rfl
  · intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact hvImpl a.ofAbs b.ofAbs

theorem transcendentalEqMax {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [Algebra (PadicAlgCl p) L]
    {T : L} (hT : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖)
    {a ρ : PadicAlgCl p} (hρ : ρ ≠ 0) :
    Transcendental (PadicAlgCl p) (algebraMap _ L a + algebraMap _ L ρ * T) ∧
      ‖algebraMap _ L a + algebraMap _ L ρ * T‖ = max ‖a‖ ‖ρ‖ := by
  set Q : (PadicAlgCl p)[X] := C a + C ρ * X with hQ
  have hLogLePow_11 : aeval T Q = algebraMap _ L a + algebraMap _ L ρ * T := by
    simp [hQ]
  have hc : ∀ n, Q.coeff n = if n = 0 then a else if n = 1 then ρ else 0 := by
    intro n
    rcases n with _ | _ | n <;> simp [hQ, coeff_C, coeff_X]
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP0, hP⟩
    have hcomp : aeval T (P.comp Q) = 0 := by
      rw [aeval_comp, hLogLePow_11]
      exact hP
    have hNeInProof : P.comp Q ≠ 0 := by
      rw [Ne, comp_eq_zero_iff]
      rintro (h | ⟨_, h⟩)
      · exact hP0 h
      · have h1 := congrArg (fun R => R.coeff 1) h
        simp only [coeff_C, hc] at h1
        exact hρ (by simpa using h1)
    apply hNeInProof
    ext n
    have h := (hT (P.comp Q)).1 n
    rw [hcomp, norm_zero] at h
    simpa using norm_le_zero_iff.mp h
  · rw [← hLogLePow_11]
    obtain ⟨hle, n, hn⟩ := hT Q
    apply le_antisymm
    · rw [hn, hc n]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp
    · refine max_le ?_ ?_
      · simpa [hc] using hle 0
      · simpa [hc] using hle 1

theorem sumLeR_4 {L : Type} [NormedField L] (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {ι : Type} (s : Finset ι) (f : ι → L) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem normBoundInProof_108 {L : Type} [NormedField L]
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {μ : ℝ} {ξ ζ : L} (hξ : ‖ξ‖ ≤ μ) (hζ : ‖ζ‖ ≤ μ)
    (n : ℕ) : ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ ‖ξ - ζ‖ * μ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hμ : 0 ≤ μ := (norm_nonneg _).trans hξ
    have he : ξ ^ (n + 1 + 1) - ζ ^ (n + 1 + 1) =
        ξ * (ξ ^ (n + 1) - ζ ^ (n + 1)) + (ξ - ζ) * ζ ^ (n + 1) := by ring
    rw [he]
    refine (hu _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖ξ‖ * ‖ξ ^ (n + 1) - ζ ^ (n + 1)‖ ≤ μ * (‖ξ - ζ‖ * μ ^ n) :=
            mul_le_mul hξ ih (norm_nonneg _) hμ
        _ = ‖ξ - ζ‖ * μ ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hζ _) (norm_nonneg _)

theorem mvPolynomialIdentity_681 {p : ℕ} [Fact p.Prime] {L : Type} [NormedField L] [CompleteSpace L]
    [Algebra (PadicAlgCl p) L] (hL : ∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (hzeroImpl : ‖Φ.coeff 0‖ < 1)
    (honeImpl : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) {x y : L} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ∃ ξ : L, ξ = MvPolynomial.aeval ![x, y, ξ] Φ ∧ ‖ξ‖ < 1 := by
  set μ : ℝ := max ‖Φ.coeff 0‖ (max ‖x‖ ‖y‖) with fractionalIdeal_5
  set lam : ℝ := max μ ‖Φ.coeff (Finsupp.single 2 1)‖ with hLamExp
  have hμ1 : μ < 1 := max_lt hzeroImpl (max_lt hx hy)
  have hLamLeOne : lam < 1 := max_lt hμ1 honeImpl
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (le_max_left _ _)
  have hNormEqLeMaxLeft : ‖x‖ ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hNormEqLeMaxRight : ‖y‖ ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hPowIdentity_49 : ‖Φ.coeff 0‖ ≤ μ := le_max_left _ _
  have hLamEqLeMaxLeft : μ ≤ lam := le_max_left _ _
  have hCoeffEqLeMaxRight : ‖Φ.coeff (Finsupp.single 2 1)‖ ≤ lam := le_max_right _ _
  have hLamNonneg_2 : 0 ≤ lam := hμ0.trans hLamEqLeMaxLeft
  let f : L → L := fun ξ => MvPolynomial.aeval ![x, y, ξ] Φ
  have hf : ∀ ξ, f ξ = ∑ d ∈ Φ.support, algebraMap (PadicAlgCl p) L (Φ.coeff d) *
      (x ^ d 0 * y ^ d 1 * ξ ^ d 2) := by
    intro ξ
    simp [f, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_three]
  have hmaps : ∀ ξ : L, ‖ξ‖ ≤ μ → ‖f ξ‖ ≤ μ := by
    intro ξ hξ
    rw [hf]
    refine sumLeR_4 hu _ _ hμ0 fun d _ => ?_
    rw [norm_mul, hL, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    by_cases hd : d = 0
    · subst hd
      simpa using hPowIdentity_49
    · have hs : d 0 + d 1 + d 2 ≠ 0 := by
        intro h
        apply hd
        ext i
        fin_cases i <;> simp <;> omega
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ‖ ^ d 2)
          ≤ 1 * (μ ^ d 0 * μ ^ d 1 * μ ^ d 2) := by
            gcongr
            exact hint d
        _ = μ ^ (d 0 + d 1 + d 2) := by ring
        _ ≤ μ := pow_le_of_le_one hμ0 hμ1.le hs
  have hlip : ∀ ξ ζ : L, ‖ξ‖ ≤ μ → ‖ζ‖ ≤ μ → ‖f ξ - f ζ‖ ≤ lam * ‖ξ - ζ‖ := by
    intro ξ ζ hξ hζ
    rw [hf, hf, ← Finset.sum_sub_distrib]
    refine sumLeR_4 hu _ _ (mul_nonneg hLamNonneg_2 (norm_nonneg _)) fun d _ => ?_
    rw [← mul_sub, norm_mul, hL, ← mul_sub, norm_mul, norm_mul, norm_pow, norm_pow]
    cases hk : d 2 with
    | zero =>
      rw [pow_zero, pow_zero, sub_self, norm_zero, mul_zero, mul_zero]
      exact mul_nonneg hLamNonneg_2 (norm_nonneg _)
    | succ k =>
      have hp := normBoundInProof_108 hu hξ hζ k
      calc ‖Φ.coeff d‖ * (‖x‖ ^ d 0 * ‖y‖ ^ d 1 * ‖ξ ^ (k + 1) - ζ ^ (k + 1)‖)
          ≤ ‖Φ.coeff d‖ * (μ ^ d 0 * μ ^ d 1 * (‖ξ - ζ‖ * μ ^ k)) := by gcongr
        _ = (‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k)) * ‖ξ - ζ‖ := by ring
        _ ≤ lam * ‖ξ - ζ‖ := by
          gcongr
          by_cases he : d 0 + d 1 + k = 0
          · have hd : d = Finsupp.single 2 1 := by
              ext i
              fin_cases i <;> simp <;> omega
            rw [he, pow_zero, mul_one, hd]
            exact hCoeffEqLeMaxRight
          · calc ‖Φ.coeff d‖ * μ ^ (d 0 + d 1 + k) ≤ 1 * μ :=
                mul_le_mul (hint d) (pow_le_of_le_one hμ0 hμ1.le he) (by positivity) zero_le_one
              _ ≤ lam := by rw [one_mul]; exact hLamEqLeMaxLeft
  let B : Set L := Metric.closedBall (0 : L) μ
  have hB : ∀ ξ : L, ξ ∈ B ↔ ‖ξ‖ ≤ μ := fun ξ => mem_closedBall_zero_iff
  have : CompleteSpace B :=
    completeSpace_coe_iff_isComplete.mpr Metric.isClosed_closedBall.isComplete
  have : Nonempty B := ⟨⟨0, (hB 0).2 (by simpa using hμ0)⟩⟩
  let g : B → B := fun ξ => ⟨f ξ, (hB _).2 (hmaps ξ ((hB _).1 ξ.2))⟩
  have hK : ContractingWith (⟨lam, hLamNonneg_2⟩ : NNReal) g := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · exact NNReal.coe_lt_coe.mp (by rw [NNReal.coe_one]; exact hLamLeOne)
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hlip a b ((hB _).1 a.2) ((hB _).1 b.2)
  let hOneIdentity_16 : B := ContractingWith.fixedPoint g hK
  have hfix : g hOneIdentity_16 = hOneIdentity_16 := ContractingWith.fixedPoint_isFixedPt hK
  refine ⟨(hOneIdentity_16 : L), ?_, lt_of_le_of_lt ((hB _).1 hOneIdentity_16.2) hμ1⟩
  exact (congrArg Subtype.val hfix).symm

theorem mvPolynomialEqSupport_20 {K F : Type} [Field K] [Field F] [Algebra K F]
    (Φ : MvPolynomial (Fin 3) K) (a b : F) :
    (MvPolynomial.aeval ![C a, C b, X] Φ : F[X]).coeff 1 =
      ∑ m ∈ Φ.support.filter (fun m => m 2 = 1),
        algebraMap K F (Φ.coeff m) * a ^ m 0 * b ^ m 1 := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq',
    finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_apply, ← C_pow, ← mul_assoc, ← C_mul,
    coeff_C_mul_X_pow]
  by_cases h : m 2 = 1
  · simp [h]
  · simp [h, Ne.symm h]

theorem mvPolynomialNeZero_70 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) :
    (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0 := by
  intro h
  have hz : z ≠ 0 := fun h0 => hE.free (h0 ▸ isAlgebraic_zero)
  have h1 := congrArg (fun P : F[X] => P.coeff 1) h
  simp only [coeff_sub, coeff_X_one, coeff_zero, mvPolynomialEqSupport_20] at h1
  set S := Φ.support.filter (fun m => m 2 = 1) with hSdef
  set N := S.sum (fun m => m 1) with hXIdentity_2
  have hle : ∀ m ∈ S, m 1 ≤ N := fun m hm =>
    Finset.single_le_sum (f := fun m : Fin 3 →₀ ℕ => m 1) (fun _ _ => Nat.zero_le _) hm
  set Q : (PadicAlgCl p)[X] :=
    X ^ N - ∑ m ∈ S, C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1)) with hQEqAdd
  have hQ : aeval z Q = 0 := by
    have e : ∑ m ∈ S, algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
        (algebraMap (PadicAlgCl p) F c / z) ^ m 1 = 1 := by linear_combination -h1
    have htermImpl : ∀ m ∈ S, aeval z (C (Φ.coeff m * c ^ m 1) * X ^ (m 0 + (N - m 1))) =
        z ^ N * (algebraMap (PadicAlgCl p) F (Φ.coeff m) * z ^ m 0 *
          (algebraMap (PadicAlgCl p) F c / z) ^ m 1) := by
      intro m hm
      have integerInProof_16 : z ^ N = z ^ m 1 * z ^ (N - m 1) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle m hm)]
      rw [integerInProof_16, map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, pow_add, div_pow]
      field_simp
    rw [hQEqAdd, map_sub, map_pow, aeval_X, map_sum, Finset.sum_congr rfl htermImpl, ← Finset.mul_sum,
      e, mul_one, sub_self]
  have hAevalGtElim : Q = 0 := by
    by_contra hNeInProof
    exact hE.free ⟨Q, hNeInProof, hQ⟩
  have hN := congrArg (fun P : (PadicAlgCl p)[X] => P.coeff N) hAevalGtElim
  simp only [hQEqAdd, coeff_sub, coeff_X_pow_self, finsetSum_coeff, coeff_C_mul_X_pow,
    coeff_zero] at hN
  have hlt : ‖∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)‖ < 1 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨m, hm, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hS
      (fun m => if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0)
    refine lt_of_le_of_lt hle' ?_
    split_ifs with hc
    · have hm2Impl : m 2 = 1 := (Finset.mem_filter.mp hm).2
      have h01Impl : m 0 = m 1 := by have := hle m hm; omega
      rcases Nat.eq_zero_or_pos (m 1) with h0 | hpos
      · have hm1 : m = Finsupp.single 2 1 := by
          ext i
          fin_cases i <;> simp [h0, h01Impl, hm2Impl]
        rw [h0, pow_zero, mul_one, hm1]
        exact hE.one
      · rw [norm_mul, norm_pow]
        calc ‖Φ.coeff m‖ * ‖c‖ ^ m 1 ≤ 1 * ‖c‖ ^ m 1 :=
              mul_le_mul_of_nonneg_right (hE.int m) (by positivity)
          _ < 1 := by
            rw [one_mul]
            exact pow_lt_one₀ (norm_nonneg _) hE.thin hpos.ne'
    · simp
  have hs : ∑ m ∈ S, (if N = m 0 + (N - m 1) then Φ.coeff m * c ^ m 1 else 0) = 1 := by
    linear_combination -hN
  rw [hs, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem adjoinSimpleEqZ {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} (hz : Transcendental (PadicAlgCl p) z) {L : Type} [Field L] [Algebra (PadicAlgCl p) L]
    {Z : L} (hZImpl : Transcendental (PadicAlgCl p) Z) :
    ∃ ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L, ψ (AdjoinSimple.gen (PadicAlgCl p) z) = Z := by
  refine ⟨(IntermediateField.val _).comp
    ((RatFunc.algEquivOfTranscendental Z hZImpl).toAlgHom.comp
      (RatFunc.algEquivOfTranscendental z hz).symm.toAlgHom), ?_⟩
  have h1 : (RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen (PadicAlgCl p) z) =
      RatFunc.X := by
    have := RatFunc.algEquivOfTranscendental_symm_aeval z hz (X : (PadicAlgCl p)[X])
    rw [aeval_X] at this
    rw [this, RatFunc.algebraMap_X]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1]
  exact RatFunc.algEquivOfTranscendental_X Z hZImpl

theorem mvPolynomialIdentity_458 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (σ : A →ₐ[R] B) (Φ : MvPolynomial (Fin 3) R) (x y : A) :
    (X - MvPolynomial.aeval ![C x, C y, X] Φ : A[X]).map (σ : A →+* B) =
      X - MvPolynomial.aeval ![C (σ x), C (σ y), X] Φ := by
  rw [Polynomial.map_sub, map_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C x, C y, X] (Polynomial.mapAlgHom σ))
  simp only [AlgHom.comp_apply, coe_mapAlgHom] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem mvPolynomialIdentity_492 {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Φ : MvPolynomial (Fin 3) R) (a b ξ : B) :
    (X - MvPolynomial.aeval ![C a, C b, X] Φ : B[X]).eval ξ =
      ξ - MvPolynomial.aeval ![a, b, ξ] Φ := by
  rw [eval_sub, eval_X]
  congr 1
  have h := congrArg (fun q => q Φ)
    (MvPolynomial.comp_aeval ![C a, C b, X] ((Polynomial.aeval ξ).restrictScalars R))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f Φ) ?_
  funext i
  fin_cases i <;> simp

theorem adjoinSimpleIdentity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ)
    (hf : (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) ≠ 0)
    {L : Type} [Field L] [Algebra (PadicAlgCl p) L] (ψ : (PadicAlgCl p)⟮z⟯ →ₐ[PadicAlgCl p] L)
    {ξ : L} (hξ : ξ = MvPolynomial.aeval ![ψ (AdjoinSimple.gen (PadicAlgCl p) z),
      algebraMap _ L c / ψ (AdjoinSimple.gen (PadicAlgCl p) z), ξ] Φ) :
    ∃ φ : F →ₐ[PadicAlgCl p] L, φ z = ψ (AdjoinSimple.gen (PadicAlgCl p) z) ∧ φ η = ξ := by
  classical
  let padicAlgClToRingHom : Algebra (PadicAlgCl p)⟮z⟯ L := ψ.toRingHom.toAlgebra
  have : IsScalarTower (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ L :=
    IsScalarTower.of_algebraMap_eq fun k => (ψ.commutes k).symm
  set g := AdjoinSimple.gen (PadicAlgCl p) z with hg
  set submoduleZMod : ((PadicAlgCl p)⟮z⟯)[X] :=
    X - MvPolynomial.aeval ![C g, C (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g), X] Φ
    with hfE
  have hgzImpl : algebraMap (PadicAlgCl p)⟮z⟯ F g = z := AdjoinSimple.algebraMap_gen _ z
  have hF : submoduleZMod.map (algebraMap (PadicAlgCl p)⟮z⟯ F) =
      (X - MvPolynomial.aeval ![C z, C (algebraMap _ F c / z), X] Φ : F[X]) := by
    have h := mvPolynomialIdentity_458 (IsScalarTower.toAlgHom (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ F) Φ g
      (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [IsScalarTower.coe_toAlgHom] at h
    rw [hfE, h]
    simp only [IsScalarTower.toAlgHom_apply, map_div₀, hgzImpl,
      ← IsScalarTower.algebraMap_apply]
  have hL : submoduleZMod.map (algebraMap (PadicAlgCl p)⟮z⟯ L) =
      (X - MvPolynomial.aeval ![C (ψ g), C (algebraMap _ L c / ψ g), X] Φ : L[X]) := by
    have h := mvPolynomialIdentity_458 ψ Φ g (algebraMap (PadicAlgCl p) (PadicAlgCl p)⟮z⟯ c / g)
    rw [map_div₀ ψ, AlgHom.commutes] at h
    exact h
  have oneLeExpExp : aeval η submoduleZMod = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hF, mvPolynomialIdentity_492, ← hE.root, sub_self]
  have hNeInProof : submoduleZMod ≠ 0 := fun h => hf (by rw [← hF, h, Polynomial.map_zero])
  have hdegImpl : submoduleZMod.natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← natDegree_map_eq_of_injective (algebraMap (PadicAlgCl p)⟮z⟯ F).injective, hF]
    exact hE.least
  have hpos : 0 < finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← hdegImpl]
    apply Nat.pos_of_ne_zero
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0] at oneLeExpExp hNeInProof
    rw [aeval_C, map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ F).injective] at oneLeExpExp
    exact hNeInProof (by rw [oneLeExpExp, map_zero])
  have : FiniteDimensional (PadicAlgCl p)⟮z⟯ F := FiniteDimensional.of_finrank_pos hpos
  have hint : IsIntegral (PadicAlgCl p)⟮z⟯ η := IsIntegral.of_finite _ η
  have htop : ((PadicAlgCl p)⟮z⟯)⟮η⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (PadicAlgCl p)
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hE.gen
  have hminImpl : (minpoly (PadicAlgCl p)⟮z⟯ η).natDegree = finrank (PadicAlgCl p)⟮z⟯ F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  obtain ⟨q, hq⟩ := minpoly.dvd (PadicAlgCl p)⟮z⟯ η oneLeExpExp
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    exact hNeInProof (by rw [hq, mul_zero])
  have hPolynomialIntegral : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) hq0Impl, hdegImpl, hminImpl] at h
    omega
  have hMinpolyEqBy_9 : ξ ∈ (minpoly (PadicAlgCl p)⟮z⟯ η).aroots L := by
    rw [mem_aroots']
    refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
    have h1 : aeval ξ submoduleZMod = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hL, mvPolynomialIdentity_492, ← hξ, sub_self]
    rw [hq, eq_C_of_natDegree_eq_zero hPolynomialIntegral, map_mul, aeval_C, mul_eq_zero] at h1
    refine h1.resolve_right ?_
    rw [map_eq_zero_iff _ (algebraMap (PadicAlgCl p)⟮z⟯ L).injective]
    intro h
    exact hq0Impl (by rw [eq_C_of_natDegree_eq_zero hPolynomialIntegral, h, C_0])
  let e := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let toOverBaseChange : ((PadicAlgCl p)⟮z⟯)⟮η⟯ →ₐ[(PadicAlgCl p)⟮z⟯] L :=
    (algHomAdjoinIntegralEquiv (PadicAlgCl p)⟮z⟯ hint).symm ⟨ξ, hMinpolyEqBy_9⟩
  let isFractionRingLift : F →ₐ[(PadicAlgCl p)⟮z⟯] L := toOverBaseChange.comp e.symm.toAlgHom
  have hgen : e.symm η = AdjoinSimple.gen (PadicAlgCl p)⟮z⟯ η := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨isFractionRingLift.restrictScalars (PadicAlgCl p), ?_, ?_⟩
  · have h := isFractionRingLift.commutes g
    rw [hgzImpl] at h
    rw [AlgHom.restrictScalars_apply, h]
    rfl
  · rw [AlgHom.restrictScalars_apply]
    show toOverBaseChange (e.symm η) = ξ
    rw [hgen]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen _ hint _

def multiplicativeOfAdd_14 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_436 (r : ℝ) : multiplicativeOfAdd_14 r ≠ 0 := WithZero.coe_ne_zero

theorem iffUnfoldWithZero_4 (r s : ℝ) : multiplicativeOfAdd_14 r ≤ multiplicativeOfAdd_14 s ↔ r ≤ s := by
  unfold multiplicativeOfAdd_14
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem addEqMul_54 (r s : ℝ) :
    multiplicativeOfAdd_14 (r + s) = multiplicativeOfAdd_14 r * multiplicativeOfAdd_14 s := by
  unfold multiplicativeOfAdd_14
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem primrecSuccIdentity_200 (r : ℝ) :
    logLeNatAbs (multiplicativeOfAdd_14 r) = r ∧ primrecSucc (multiplicativeOfAdd_14 r) = 0 := by
  unfold multiplicativeOfAdd_14 logLeNatAbs primrecSucc
  simp

def logInProof_146 {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g : F) : Γ :=
  if g = 0 then 0 else multiplicativeOfAdd_14 (Real.log ‖φ g‖)

theorem logIffNorm {F L : Type} [Field F] [NormedField L] (φ : F →+* L) (g h : F) :
    logInProof_146 φ g ≤ logInProof_146 φ h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  unfold logInProof_146
  by_cases hg : g = 0
  · subst hg
    simp
  by_cases hh : h = 0
  · subst hh
    have : 0 < ‖φ g‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hg)
    simp only [hg, ite_false, ite_true, map_zero, norm_zero]
    constructor
    · intro h1
      exact absurd (le_zero_iff.mp h1) (valueNeZero_436 _)
    · intro h1
      linarith
  · simp only [hg, hh, ite_false]
    rw [iffUnfoldWithZero_4]
    exact Real.log_le_log_iff (norm_pos_iff.mpr ((map_ne_zero φ).mpr hg))
      (norm_pos_iff.mpr ((map_ne_zero φ).mpr hh))

theorem primrecSuccIffNorm {F L : Type} [Field F] [NormedField L] (φ : F →+* L)
    (hu : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ w : Valuation F Γ, (∀ g, primrecSucc (w g) = 0) ∧ (∀ g, logLeNatAbs (w g) = Real.log ‖φ g‖) ∧
      ∀ g h, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := by
  refine ⟨{ toFun := logInProof_146 φ
            map_zero' := by simp [logInProof_146]
            map_one' := by
              simp only [logInProof_146, one_ne_zero, ite_false, map_one, norm_one, Real.log_one]
              rfl
            map_mul' := ?_
            map_add_le_max' := ?_ }, ?_, ?_, ?_⟩
  · intro g h
    simp only [logInProof_146]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [ite_eq_right (mul_ne_zero hg hh), ite_eq_right hg, ite_eq_right hh, map_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hg))
        (norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr hh)), addEqMul_54]
  · intro g h
    show logInProof_146 φ (g + h) ≤ max (logInProof_146 φ g) (logInProof_146 φ h)
    rw [le_max_iff, logIffNorm, logIffNorm]
    have := hu (φ g) (φ h)
    rw [← map_add] at this
    exact le_max_iff.mp this
  · intro g
    show primrecSucc (logInProof_146 φ g) = 0
    unfold logInProof_146
    split_ifs
    · simp [primrecSucc]
    · exact (primrecSuccIdentity_200 _).2
  · intro g
    show logLeNatAbs (logInProof_146 φ g) = Real.log ‖φ g‖
    unfold logInProof_146
    split_ifs with hg
    · simp [logLeNatAbs, hg]
    · exact (primrecSuccIdentity_200 _).1
  · exact logIffNorm φ

theorem padicAlgClEqCoeff (p : ℕ) [Fact p.Prime] :
    ∃ (L : Type) (_ : NormedField L) (_ : CompleteSpace L) (_ : Algebra (PadicAlgCl p) L) (T : L),
      (∀ t : PadicAlgCl p, ‖algebraMap (PadicAlgCl p) L t‖ = ‖t‖) ∧
      (∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖) ∧
      ∀ P : (PadicAlgCl p)[X], (∀ n, ‖P.coeff n‖ ≤ ‖aeval T P‖) ∧ ∃ n, ‖aeval T P‖ = ‖P.coeff n‖ := by
  obtain ⟨v0, hv0Impl, hP0⟩ := isNonarchimedeanEqCoeff (p := p)
  obtain ⟨v, hvImpl, mvPolynomialInProof_37⟩ := isNonarchimedeanIdentity_5 v0 hv0Impl
  have hP : ∀ P : (PadicAlgCl p)[X],
      (∀ n, ‖P.coeff n‖ ≤ v (algebraMap _ (RatFunc (PadicAlgCl p)) P)) ∧
        ∃ n, v (algebraMap _ (RatFunc (PadicAlgCl p)) P) = ‖P.coeff n‖ := fun P => by
    rw [mvPolynomialInProof_37]
    exact hP0 P
  obtain ⟨L, iN, iC, f, hf, hu⟩ := normLeMax_22 v hvImpl
  let _ : Algebra (PadicAlgCl p) L :=
    (f.comp (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))).toAlgebra
  have hC : ∀ t : PadicAlgCl p, algebraMap (PadicAlgCl p) L t =
      f (algebraMap _ (RatFunc (PadicAlgCl p)) (C t)) := by
    intro t
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rfl
  have key : ∀ P : (PadicAlgCl p)[X],
      aeval (f RatFunc.X) P = f (algebraMap _ (RatFunc (PadicAlgCl p)) P) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
    | monomial n t =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_X, hC]
  refine ⟨L, iN, iC, inferInstance, f RatFunc.X, ?_, hu, ?_⟩
  · intro t
    obtain ⟨h1, n, h2⟩ := hP (C t)
    rw [hC, hf]
    refine le_antisymm ?_ ?_
    · rw [h2, coeff_C]
      split_ifs <;> simp
    · simpa using h1 0
  · intro P
    rw [key, hf]
    exact hP P

end existsValuation_5

theorem existsValuation_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) :
    ∃ w : Valuation F Γ, MvPolynomialCardCondition_27 z η a ρ w := by
  classical
  obtain ⟨L, _, _, _, T, hL, hu, hT⟩ := existsValuation_5.padicAlgClEqCoeff p
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨htrImpl, hZImpl⟩ := existsValuation_5.transcendentalEqMax hT (a := a) hρ
  have hr : max ‖a‖ ‖ρ‖ < 1 := by
    refine max_lt ?_ ha.2.2.1
    rcases ha.1 with h | h
    · exact h.1
    · simp [h]
  have hAlgebraMapEqBy_3 : 0 < ‖algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T‖ := by
    rw [hZImpl]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hρ) (le_max_right _ _)
  have hy : ‖algebraMap (PadicAlgCl p) L c /
      (algebraMap (PadicAlgCl p) L a + algebraMap (PadicAlgCl p) L ρ * T)‖ < 1 := by
    rw [norm_div, hL, div_lt_one hAlgebraMapEqBy_3, hZImpl]
    exact ha.2.2.2
  obtain ⟨ξ, hξ, hValueEqZero_25⟩ := existsValuation_5.mvPolynomialIdentity_681 hL hu hE.int hE.zero hE.one (hZImpl ▸ hr) hy
  obtain ⟨ψ, hψ⟩ := existsValuation_5.adjoinSimpleEqZ hE.free htrImpl
  obtain ⟨φ, expInProof_152, hGInProof_13⟩ :=
    existsValuation_5.adjoinSimpleIdentity hE (existsValuation_5.mvPolynomialNeZero_70 hE) ψ (ξ := ξ) (by rw [hψ]; exact hξ)
  obtain ⟨w, hw0, hExistsValuationToRingHom, hValuationEqBy_2⟩ := existsValuation_5.primrecSuccIffNorm φ.toRingHom hu
  have hnorm : ∀ t : PadicAlgCl p, ‖φ (algebraMap _ F t)‖ = ‖t‖ := fun t => by
    rw [AlgHom.commutes, hL]
  have isIntegralIntermediateField_3 : algebraMap (PadicAlgCl p) L ρ ≠ 0 := by
    rw [← norm_pos_iff, hL]
    exact norm_pos_iff.mpr hρ
  have hAlgebraMapIdentity_140 : φ ((z - algebraMap _ F a) / algebraMap _ F ρ) = T := by
    rw [map_div₀, map_sub, AlgHom.commutes, AlgHom.commutes, expInProof_152, hψ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ isIntegralIntermediateField_3]
  have hle : ∀ g h : F, w g ≤ w h ↔ ‖φ g‖ ≤ ‖φ h‖ := hValuationEqBy_2
  refine ⟨w, hw0, fun t => ?_, fun P => ?_, ?_⟩
  · rw [hExistsValuationToRingHom]
    exact congrArg Real.log (hnorm t)
  · have hAevalIdentity_13 : φ (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) = aeval T P := by
      rw [← hAlgebraMapIdentity_140]
      exact (Polynomial.aeval_algHom_apply φ _ P).symm
    obtain ⟨h1, n, h2⟩ := hT P
    apply le_antisymm
    · have hn0Impl : w (aeval ((z - algebraMap _ F a) / algebraMap _ F ρ) P) ≤
          w (algebraMap _ F (P.coeff n)) := by
        rw [hle, hAevalIdentity_13, hnorm, h2]
      by_cases hn : n ∈ P.support
      · exact hn0Impl.trans (Finset.le_sup (f := fun n => w (algebraMap _ F (P.coeff n))) hn)
      · rw [Polynomial.mem_support_iff, not_not] at hn
        rw [hn, map_zero, map_zero] at hn0Impl
        exact hn0Impl.trans zero_le
    · exact Finset.sup_le fun m _ => by
        rw [hle, hAevalIdentity_13, hnorm]
        exact h1 m
  · have h1 : ¬ w 1 ≤ w η := by
      rw [hle, map_one, hGInProof_13, norm_one]
      exact not_le.mpr hValueEqZero_25
    rw [map_one] at h1
    exact lt_of_not_ge h1

theorem multiplicativeIdentity_11 {γ : Γ} (h : γ ≠ 0) (ho : primrecSucc γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [primrecSucc, dite_eq_right h, WithZero.unzero_coe] at ho
    omega
  simp only [logLeNatAbs, dite_eq_right h, WithZero.unzero_coe]
  congr 1
  rw [← h2]
  rfl

theorem iffWithZeroCoeLeCoe_2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ ≤ δ ↔ logLeNatAbs γ ≤ logLeNatAbs δ := by
  have e1 := multiplicativeIdentity_11 hγ h1
  have e2 := multiplicativeIdentity_11 hδ h2
  constructor
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff] at h
    simp only [ofLex_toLex] at h
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  · intro h
    rw [e1, e2, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff]
    simp only [ofLex_toLex, le_refl, and_true]
    exact lt_or_eq_of_le h

theorem iffNotLe {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : primrecSucc γ = 0) (h2 : primrecSucc δ = 0) :
    γ < δ ↔ logLeNatAbs γ < logLeNatAbs δ := by
  rw [← not_le, ← not_le, iffWithZeroCoeLeCoe_2 hδ hγ h2 h1]

theorem powStrictBound_62 {γ ε : Γ} (h : γ < 1) (ho : primrecSucc γ = 0) (hε : ε ≠ 0) :
    ∃ N : ℕ, γ ^ N < ε := by
  by_cases h0 : γ = 0
  · exact ⟨1, by rw [h0, pow_one]; exact zero_lt_iff.mpr hε⟩
  have hr : logLeNatAbs γ < 0 := by
    have h1 : primrecSucc (1 : Γ) = 0 := by simp [primrecSucc]; rfl
    have hl : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
    have := (iffNotLe h0 one_ne_zero ho h1).1 h
    rwa [hl] at this
  obtain ⟨e, rfl⟩ := WithZero.ne_zero_iff_exists.mp hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((ofLex (Multiplicative.toAdd e)).1 / logLeNatAbs γ)
  refine ⟨N, ?_⟩
  rw [multiplicativeIdentity_11 h0 ho, ← WithZero.coe_pow, WithZero.coe_lt_coe, ← ofAdd_nsmul,
    ← ofAdd_toAdd e, Multiplicative.ofAdd_lt, Prod.Lex.lt_iff]
  left
  have := (div_lt_iff_of_neg hr).1 hN
  simpa [nsmul_eq_mul] using this

theorem algebraMapBound_48 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) : v (algebraMap _ F s) ≤ v (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.1 (by simpa using h))
  rw [iffWithZeroCoeLeCoe_2 ((Valuation.ne_zero_iff v).2 ((octic_map_nonzero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((octic_map_nonzero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem algebraMapStrictBound_13 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact (not_lt.2 (norm_nonneg s)) h
  by_cases hs : s = 0
  · simp only [hs, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ((octic_map_nonzero _).2 ht))
  rw [iffNotLe ((Valuation.ne_zero_iff v).2 ((octic_map_nonzero _).2 hs))
    ((Valuation.ne_zero_iff v).2 ((octic_map_nonzero _).2 ht)) (h1 _) (h1 _), h2, h2]
  exact Real.log_lt_log (norm_pos_iff.2 hs) h

theorem algebraMapIdentity_597 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v v' : Valuation F Γ} (h1 : ∀ g, primrecSucc (v g) = 0)
    (h2 : ∀ t : PadicAlgCl p, logLeNatAbs (v (algebraMap _ F t)) = Real.log ‖t‖)
    (h1Impl : ∀ g, primrecSucc (v' g) = 0)
    (h2' : ∀ t : PadicAlgCl p, logLeNatAbs (v' (algebraMap _ F t)) = Real.log ‖t‖)
    (t : PadicAlgCl p) : v (algebraMap _ F t) = v' (algebraMap _ F t) := by
  by_cases ht : t = 0
  · simp [ht]
  have a1 := (Valuation.ne_zero_iff v).2 ((octic_map_nonzero (algebraMap (PadicAlgCl p) F)).2 ht)
  have a2 := (Valuation.ne_zero_iff v').2 ((octic_map_nonzero (algebraMap (PadicAlgCl p) F)).2 ht)
  apply le_antisymm
  · rw [iffWithZeroCoeLeCoe_2 a1 a2 (h1 _) (h1Impl _), h2, h2']
  · rw [iffWithZeroCoeLeCoe_2 a2 a1 (h1Impl _) (h1 _), h2, h2']

theorem aevalLeSupport_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {y : F} (hy : v y ≤ 1) (P : (PadicAlgCl p)[X]) :
    v (aeval y P) ≤ P.support.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  apply Valuation.map_sum_le
  intro n hn
  rw [map_mul, map_pow]
  exact le_trans (mul_le_of_le_one_right' (pow_le_one' hy n))
    (Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n))) hn)

theorem algebraMapEqOne_51 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w) :
    w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
  have := hw.2.2.1 X
  simpa using this

theorem aevalBound_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hw' : MvPolynomialCardCondition_27 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ ≤ ‖σ‖) (hab : ‖a - b‖ ≤ ‖σ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) ≤ w' (aeval z P) := by
  have hσ' : algebraMap (PadicAlgCl p) F σ ≠ 0 := (octic_map_nonzero _).2 hσ
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).2 hρ
  have hx := algebraMapEqOne_51 hw
  have hy : w ((z - algebraMap _ F b) / algebraMap _ F σ) ≤ 1 := by
    have e : z - algebraMap _ F b = algebraMap _ F ρ * ((z - algebraMap _ F a) /
        algebraMap _ F ρ) + algebraMap _ F (a - b) := by
      rw [map_sub]; field_simp; ring
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hσ')), e]
    apply Valuation.map_add_le
    · rw [map_mul, hx, mul_one]
      exact algebraMapBound_48 hw.1 hw.2.1 hr
    · exact algebraMapBound_48 hw.1 hw.2.1 hab
  have ez : aeval ((z - algebraMap _ F b) / algebraMap _ F σ) (P.comp (C b + C σ * X)) =
      aeval z P := by
    rw [aeval_comp]
    congr 1
    simp only [map_add, aeval_C, map_mul, aeval_X]
    field_simp
    rw [add_sub_cancel]
  rw [← ez, hw'.2.2.1]
  exact le_trans (aevalLeSupport_7 hy _) (le_of_eq (Finset.sup_congr rfl fun n _ =>
    algebraMapIdentity_597 hw.1 hw.2.1 hw'.1 hw'.2.1 _))

theorem aevalIdentity_691 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ b σ : PadicAlgCl p} {w w' : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (hw' : MvPolynomialCardCondition_27 z η b σ w') (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) (P : (PadicAlgCl p)[X]) :
    w (aeval z P) = w' (aeval z P) :=
  le_antisymm (aevalBound_9 hw hw' hρ hσ hr.le (hab.trans hr.le) P)
    (aevalBound_9 hw' hw hσ hρ hr.ge (by rw [norm_sub_rev]; exact hab) P)

theorem algebraMapStrictBound_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {v : Valuation F Γ}
    (hvImpl : MvPolynomialCardCondition_27 z η a ρ v) (ha : IntegralIdentityLogCondition c a ρ) :
    v z < 1 ∧ v (algebraMap _ F c / z) < 1 := by
  obtain ⟨hinImpl, kInProof, algebraMapInProof_148, hc⟩ := ha
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).2 kInProof
  have ez : z = algebraMap _ F a + algebraMap _ F ρ *
      ((z - algebraMap _ F a) / algebraMap _ F ρ) := by
    field_simp
    ring_nf
  have hG := hvImpl.2.2.1 (C a + C ρ * X)
  simp only [map_add, aeval_C, map_mul, aeval_X] at hG
  rw [← ez] at hG
  have hAlgebraMapEqBy_75 : v (algebraMap _ F ρ) ≤ v z := by
    rw [hG]
    exact Finset.le_sup_of_le (b := 1) (by simp [Polynomial.mem_support_iff, kInProof]) (by simp)
  have hle_a : v (algebraMap _ F a) ≤ v z := by
    by_cases h0 : a = 0
    · simp [h0]
    rw [hG]
    exact Finset.le_sup_of_le (b := 0) (by simp [Polynomial.mem_support_iff, h0]) (by simp)
  have ha1Impl : ‖a‖ < 1 := by
    rcases hinImpl with h | rfl
    · exact h.1
    · simp
  have hz : v z < 1 := by
    rw [ez]
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    rw [max_lt_iff, map_mul, algebraMapEqOne_51 hvImpl, mul_one]
    constructor
    · have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := a) (t := 1) (by simpa using ha1Impl)
      simpa using this
    · have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := ρ) (t := 1) (by simpa using algebraMapInProof_148)
      simpa using this
  refine ⟨hz, ?_⟩
  have hcz : v (algebraMap _ F c) < v z := by
    rcases lt_max_iff.1 hc with h | h
    · exact lt_of_lt_of_le (algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 h) hle_a
    · exact lt_of_lt_of_le (algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 h) hAlgebraMapEqBy_75
  rw [Valuation.map_div, div_lt_one₀ (lt_of_le_of_lt zero_le hcz)]
  exact hcz

theorem mvPolynomialEqSupport_43 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (s t y : F) :
    MvPolynomial.aeval ![s, t, y] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) := by
  conv_lhs => rw [Φ.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_three]
  simp

theorem powLeOne_15 {x l : Γ} (hx : x ≤ l) (hl : l ≤ 1) (n : ℕ) : x ^ n ≤ 1 :=
  pow_le_one' (hx.trans hl) n

theorem powLeL_2 {x y l : Γ} (hx : x ≤ l) (hy : y ≤ l) (hl : l ≤ 1) {a b : ℕ}
    (h : a ≠ 0 ∨ b ≠ 0) : x ^ a * y ^ b ≤ l := by
  rcases h with h | h
  · calc x ^ a * y ^ b ≤ l * 1 :=
          mul_le_mul' ((pow_le_of_le_one zero_le (hx.trans hl) h).trans hx)
            (powLeOne_15 hy hl b)
      _ = l := mul_one l
  · calc x ^ a * y ^ b ≤ 1 * l :=
          mul_le_mul' (powLeOne_15 hx hl a) ((pow_le_of_le_one zero_le (hy.trans hl) h).trans hy)
      _ = l := one_mul l

theorem mvPolynomialLeL_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l) : v (MvPolynomial.aeval ![s, t, y] Φ) ≤ l := by
  rw [mvPolynomialEqSupport_43]
  apply Valuation.map_sum_le
  intro m _
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  by_cases hm : m = 0
  · subst hm
    simpa using h0
  have h3 : (m 0 ≠ 0 ∨ m 1 ≠ 0) ∨ m 2 ≠ 0 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    apply hm
    ext i
    fin_cases i <;> simp [hc.1.1, hc.1.2, hc.2]
  calc v (algebraMap _ F (Φ.coeff m)) * (v s ^ m 0 * v t ^ m 1 * v y ^ m 2)
      ≤ 1 * l := by
        apply mul_le_mul' (hint m)
        rcases h3 with h3 | h3
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ l * 1 :=
                mul_le_mul' (powLeL_2 hs ht hl h3) (powLeOne_15 hy hl _)
            _ = l := mul_one l
        · calc v s ^ m 0 * v t ^ m 1 * v y ^ m 2 ≤ 1 * l :=
                mul_le_mul' (mul_le_one' (powLeOne_15 hs hl _) (powLeOne_15 ht hl _))
                  ((pow_le_of_le_one zero_le (hy.trans hl) h3).trans hy)
            _ = l := one_mul l
    _ = l := one_mul l

theorem rangeBound_77 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    {v : Valuation F Γ} {l : Γ} (hl : l ≤ 1) {x y : F} (hx : v x ≤ l) (hy : v y ≤ l) (k : ℕ) :
    v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ 1 ∧
      (2 ≤ k → v (∑ i ∈ Finset.range k, y ^ i * x ^ (k - 1 - i)) ≤ l) := by
  constructor
  · apply Valuation.map_sum_le
    intro i _
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (powLeOne_15 hy hl _) (powLeOne_15 hx hl _)
  · intro hk
    apply Valuation.map_sum_le
    intro i hi
    rw [map_mul, map_pow, map_pow]
    apply powLeL_2 hy hx hl
    rw [Finset.mem_range] at hi
    omega

theorem mvPolynomialLeMul_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t x y : F} (hs : v s ≤ l) (ht : v t ≤ l) (hx : v x ≤ l) (hy : v y ≤ l)
    (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) :
    v (MvPolynomial.aeval ![s, t, y] Φ - MvPolynomial.aeval ![s, t, x] Φ) ≤ l * v (y - x) := by
  rw [mvPolynomialEqSupport_43, mvPolynomialEqSupport_43, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro m _
  have e : algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * y ^ m 2) -
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1 * x ^ m 2) =
      algebraMap _ F (Φ.coeff m) * (s ^ m 0 * t ^ m 1) *
        (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) * (y - x) := by
    rw [mul_assoc _ _ (y - x), Commute.geom_sum₂_mul (Commute.all _ _)]
    ring
  rw [e, map_mul (v) _ (y - x)]
  refine mul_le_mul' ?_ le_rfl
  have hst : v (s ^ m 0 * t ^ m 1) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (powLeOne_15 hs hl _) (powLeOne_15 ht hl _)
  obtain ⟨g1, g2⟩ := rangeBound_77 (p := p) hl hx hy (m 2)
  rw [map_mul, map_mul]
  by_cases hk0Impl : m 2 = 0
  · simp [hk0Impl]
  by_cases hk1Impl : m 2 = 1
  · have hG : (∑ i ∈ Finset.range (m 2), y ^ i * x ^ (m 2 - 1 - i)) = 1 := by simp [hk1Impl]
    rw [hG, Valuation.map_one, mul_one]
    by_cases hab : m 0 = 0 ∧ m 1 = 0
    · have hm : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [hab.1, hab.2, hk1Impl]
      rw [hm] at hst ⊢
      exact (mul_le_mul' h1 hst).trans (le_of_eq (mul_one l))
    · have h2 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by tauto
      have := powLeL_2 hs ht hl h2
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_mul' (hint m) this).trans (le_of_eq (one_mul l))
  · have := g2 (by omega)
    calc _ ≤ 1 * 1 * l := mul_le_mul' (mul_le_mul' (hint m) hst) this
      _ = l := by rw [one_mul, one_mul]

theorem mvPolynomialBound_60 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {v : Valuation F Γ} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} {l : Γ} (hl : l ≤ 1)
    {s t η : F} (oneLeExpExp : η = MvPolynomial.aeval ![s, t, η] Φ) (hs : v s ≤ l) (ht : v t ≤ l)
    (hη : v η ≤ l) (hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1)
    (h0 : v (algebraMap _ F (Φ.coeff 0)) ≤ l)
    (h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ l) (N : ℕ) :
    v ((fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ∧
      v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) ≤ l ^ N := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, id, map_zero, sub_zero, pow_zero]
    exact ⟨zero_le, hη.trans hl⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨mvPolynomialLeL_2 hl hs ht ih.1 hint h0, ?_⟩
    have := mvPolynomialLeMul_15 hl hs ht ih.1 hη hint h1
    rw [← oneLeExpExp] at this
    calc _ ≤ l * v (η - (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0) := this
      _ ≤ l * l ^ N := mul_le_mul' le_rfl ih.2
      _ = l ^ (N + 1) := (pow_succ' l N).symm

theorem mvPolynomialMemA_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) {s t : F}
    (hs : s ∈ A) (ht : t ∈ A) (N : ℕ) :
    (fun y => MvPolynomial.aeval ![s, t, y] Φ)^[N] 0 ∈ A := by
  induction N with
  | zero => exact zero_mem A
  | succ N ih =>
    rw [Function.iterate_succ_apply', mvPolynomialEqSupport_43]
    exact sum_mem fun m _ => mul_mem (IntermediateField.algebraMap_mem A _)
      (mul_mem (mul_mem (pow_mem hs _) (pow_mem ht _)) (pow_mem ih _))

theorem primrecSuccEqZero_15 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqMvPolynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {v : Valuation F Γ}
    (hvImpl : MvPolynomialCardCondition_27 z η a ρ v) :
    ∃ l : Γ, l < 1 ∧ primrecSucc l = 0 ∧ ∀ N, v (η -
      (fun y => MvPolynomial.aeval ![z, algebraMap _ F c / z, y] Φ)^[N] 0) ≤ l ^ N := by
  obtain ⟨hz, hcz⟩ := algebraMapStrictBound_9 hvImpl ha
  have h0 : v (algebraMap _ F (Φ.coeff 0)) < 1 := by
    have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := Φ.coeff 0) (t := 1) (by simpa using hE.zero)
    simpa using this
  have h1 : v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    have := algebraMapStrictBound_13 hvImpl.1 hvImpl.2.1 (s := Φ.coeff (Finsupp.single 2 1)) (t := 1)
      (by simpa using hE.one)
    simpa using this
  have hint : ∀ m, v (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => by
    have := algebraMapBound_48 hvImpl.1 hvImpl.2.1 (s := Φ.coeff m) (t := 1) (by simpa using hE.int m)
    simpa using this
  refine ⟨max (max (v z) (v (algebraMap _ F c / z))) (max (v η)
    (max (v (algebraMap _ F (Φ.coeff 0))) (v (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))))),
    max_lt (max_lt hz hcz) (max_lt hvImpl.2.2.2 (max_lt h0 h1)),
    primrecSuccEqZero_15 (primrecSuccEqZero_15 (hvImpl.1 _) (hvImpl.1 _))
      (primrecSuccEqZero_15 (hvImpl.1 _) (primrecSuccEqZero_15 (hvImpl.1 _) (hvImpl.1 _))), fun N => ?_⟩
  have hl := (max_lt (max_lt hz hcz) (max_lt hvImpl.2.2.2 (max_lt h0 h1))).le
  exact (mvPolynomialBound_60 hl hE.root
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) hint
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) N).2

theorem subLtMul {F : Type} [Field F] (v : Valuation F Γ) (g1 g2 : F) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h1 h2 : F, v (g1 - h1) < δ → v (g2 - h2) < δ →
      v (g1 * g2 - h1 * h2) < ε := by
  have hM1 : (1 : Γ) ≤ max 1 (max (v g1) (v g2)) := le_max_left _ _
  have hM : max 1 (max (v g1) (v g2)) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have key : ∀ d, d < ε * (max 1 (max (v g1) (v g2)))⁻¹ →
      max 1 (max (v g1) (v g2)) * d < ε := by
    intro d hd
    calc max 1 (max (v g1) (v g2)) * d
        < max 1 (max (v g1) (v g2)) * (ε * (max 1 (max (v g1) (v g2)))⁻¹) :=
          mul_lt_mul_of_pos_left hd (zero_lt_iff.2 hM)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
  refine ⟨min 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹), ?_, ?_⟩
  · rcases min_choice 1 (ε * (max 1 (max (v g1) (v g2)))⁻¹) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact mul_ne_zero hε (inv_ne_zero hM)
  intro h1 h2 d1 d2
  have e : g1 * g2 - h1 * h2 = g1 * (g2 - h2) + (g1 - h1) * h2 := by ring
  have hh2Impl : v h2 ≤ max 1 (max (v g1) (v g2)) := by
    have : h2 = g2 - (g2 - h2) := by ring
    rw [this]
    apply Valuation.map_sub_le
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_of_lt (lt_of_lt_of_le d2 (min_le_left _ _))) hM1
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc v g1 * v (g2 - h2) ≤ max 1 (max (v g1) (v g2)) * v (g2 - h2) :=
          mul_le_mul' (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl
      _ < ε := key _ (lt_of_lt_of_le d2 (min_le_right _ _))
  · rw [map_mul, mul_comm]
    calc v h2 * v (g1 - h1) ≤ max 1 (max (v g1) (v g2)) * v (g1 - h1) :=
          mul_le_mul' hh2Impl le_rfl
      _ < ε := key _ (lt_of_lt_of_le d1 (min_le_right _ _))

theorem hNeSub {F : Type} [Field F] (v : Valuation F Γ) {g : F} (hg : g ≠ 0) {ε : Γ}
    (hε : ε ≠ 0) : ∃ δ : Γ, δ ≠ 0 ∧ ∀ h : F, v (g - h) < δ → h ≠ 0 ∧ v (g⁻¹ - h⁻¹) < ε := by
  have hm : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
  refine ⟨min (v g) (ε * (v g * v g)), ?_, ?_⟩
  · rcases min_choice (v g) (ε * (v g * v g)) with h | h <;> rw [h]
    · exact hm
    · exact mul_ne_zero hε (mul_ne_zero hm hm)
  intro h d
  have hDegIdentity_2 : v h = v g := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact lt_of_lt_of_le d (min_le_left _ _)
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hDegIdentity_2
    exact hm hDegIdentity_2.symm
  refine ⟨hh, ?_⟩
  rw [inv_sub_inv hg hh, div_eq_mul_inv, map_mul, map_inv₀, map_mul, hDegIdentity_2,
    Valuation.map_sub_swap]
  exact mul_inv_lt_of_lt_mul₀ (lt_of_lt_of_le d (min_le_right _ _))

theorem subDistinct_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (A : IntermediateField (PadicAlgCl p) F) (w w' : Valuation F Γ) (T : Set F)
    (hT : ∀ g ∈ T, ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε) :
    ∀ g ∈ IntermediateField.adjoin (PadicAlgCl p) T, ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε := by
  have hzeroImpl : ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w ((0 : F) - h) < ε ∧ w' ((0 : F) - h) < ε :=
    fun ε hε => ⟨0, zero_mem A, by simp [zero_lt_iff.2 hε]⟩
  have hminImpl : ∀ naturalInProof_38 derivationInProof_10 : Γ, naturalInProof_38 ≠ 0 → derivationInProof_10 ≠ 0 → min naturalInProof_38 derivationInProof_10 ≠ 0 := by
    intro naturalInProof_38 derivationInProof_10 h1 h2
    rcases min_choice naturalInProof_38 derivationInProof_10 with h | h <;> rw [h] <;> assumption
  let S : IntermediateField (PadicAlgCl p) F :=
    { carrier := {g | ∀ ε : Γ, ε ≠ 0 → ∃ h ∈ A, w (g - h) < ε ∧ w' (g - h) < ε}
      mul_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨naturalInProof_38, hδ1, k1Impl⟩ := subLtMul w g1 g2 hε
        obtain ⟨derivationInProof_10, hδ2, k2Impl⟩ := subLtMul w' g1 g2 hε
        obtain ⟨h1, m1, a1, b1Impl⟩ := hg1 _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        obtain ⟨h2, prodEqMul, a2, b2Impl⟩ := hg2 _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        exact ⟨h1 * h2, mul_mem m1 prodEqMul,
          k1Impl h1 h2 (lt_of_lt_of_le a1 (min_le_left _ _)) (lt_of_lt_of_le a2 (min_le_left _ _)),
          k2Impl h1 h2 (lt_of_lt_of_le b1Impl (min_le_right _ _)) (lt_of_lt_of_le b2Impl (min_le_right _ _))⟩
      one_mem' := by
        intro ε hε
        exact ⟨1, one_mem A, by simp [zero_lt_iff.2 hε]⟩, add_mem' := by
        intro g1 g2 hg1 hg2 ε hε
        obtain ⟨h1, m1, a1, b1Impl⟩ := hg1 _ hε
        obtain ⟨h2, prodEqMul, a2, b2Impl⟩ := hg2 _ hε
        have e : g1 + g2 - (h1 + h2) = (g1 - h1) + (g2 - h2) := by ring
        exact ⟨h1 + h2, add_mem m1 prodEqMul, by rw [e]; exact Valuation.map_add_lt _ a1 a2,
          by rw [e]; exact Valuation.map_add_lt _ b1Impl b2Impl⟩
      zero_mem' := hzeroImpl
      algebraMap_mem' := by
        intro t ε hε
        exact ⟨algebraMap _ F t, IntermediateField.algebraMap_mem A t,
          by simp [zero_lt_iff.2 hε]⟩
      inv_mem' := by
        intro g hg ε hε
        by_cases h0 : g = 0
        · rw [h0, inv_zero]
          exact hzeroImpl ε hε
        obtain ⟨naturalInProof_38, hδ1, k1Impl⟩ := hNeSub w h0 hε
        obtain ⟨derivationInProof_10, hδ2, k2Impl⟩ := hNeSub w' h0 hε
        obtain ⟨h, m, a, b⟩ := hg _ (hminImpl naturalInProof_38 derivationInProof_10 hδ1 hδ2)
        obtain ⟨hh, a'⟩ := k1Impl h (lt_of_lt_of_le a (min_le_left _ _))
        exact ⟨h⁻¹, inv_mem m, a', (k2Impl h (lt_of_lt_of_le b (min_le_right _ _))).2⟩ }
  intro g hg
  have hle : IntermediateField.adjoin (PadicAlgCl p) T ≤ S :=
    IntermediateField.adjoin_le_iff.2 (fun g hg => hT g hg)
  exact hle hg

theorem wIdentity_52 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ b σ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) (hb : IntegralIdentityLogCondition c b σ)
    (hr : ‖ρ‖ = ‖σ‖) (hab : ‖a - b‖ ≤ ‖ρ‖) {w w' : Valuation F Γ} (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (hw' : MvPolynomialCardCondition_27 z η b σ w') : w = w' := by
  have kInProof : ρ ≠ 0 := ha.2.1
  have algebraMapInProof_146 : σ ≠ 0 := hb.2.1
  have hzAImpl : z ∈ (PadicAlgCl p)⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ z
  have hCNotMemAdjoin : algebraMap (PadicAlgCl p) F c / z ∈ (PadicAlgCl p)⟮z⟯ :=
    div_mem (IntermediateField.algebraMap_mem _ c) hzAImpl
  have hA : ∀ h ∈ (PadicAlgCl p)⟮z⟯, w h = w' h := by
    intro h hh
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ h).1 hh
    rw [map_div₀, map_div₀, aevalIdentity_691 hw hw' kInProof algebraMapInProof_146 hr hab r,
      aevalIdentity_691 hw hw' kInProof algebraMapInProof_146 hr hab s]
  obtain ⟨l1, hl1Impl, hPrimrecSuccIdentity, k1Impl⟩ := primrecSuccEqMvPolynomial hE ha hw
  obtain ⟨l2Impl, hl2Impl, hPrimrecSuccIdentity_2, k2Impl⟩ := primrecSuccEqMvPolynomial hE hb hw'
  have hT : ∀ g ∈ ({z, η} : Set F), ∀ ε : Γ, ε ≠ 0 →
      ∃ h ∈ (PadicAlgCl p)⟮z⟯, w (g - h) < ε ∧ w' (g - h) < ε := by
    intro g hg ε hε
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with hg | hg
    · refine ⟨z, hzAImpl, ?_⟩
      rw [hg, sub_self]
      simp [zero_lt_iff.2 hε]
    · rw [hg]
      obtain ⟨submoduleMatrix, hN1⟩ := powStrictBound_62 hl1Impl hPrimrecSuccIdentity hε
      obtain ⟨N2, hN2⟩ := powStrictBound_62 hl2Impl hPrimrecSuccIdentity_2 hε
      refine ⟨_, mvPolynomialMemA_3 _ Φ hzAImpl hCNotMemAdjoin (max submoduleMatrix N2), ?_, ?_⟩
      · exact lt_of_le_of_lt ((k1Impl _).trans
          (pow_le_pow_right_of_le_one' hl1Impl.le (le_max_left _ _))) hN1
      · exact lt_of_le_of_lt ((k2Impl _).trans
          (pow_le_pow_right_of_le_one' hl2Impl.le (le_max_right _ _))) hN2
  refine Valuation.ext fun g => ?_
  by_cases hg0 : g = 0
  · simp [hg0]
  have hgmem : g ∈ (PadicAlgCl p)⟮z, η⟯ := by
    rw [hE.gen]
    exact IntermediateField.mem_top
  have hm : min (w g) (w' g) ≠ 0 := by
    rcases min_choice (w g) (w' g) with h | h <;> rw [h]
    · exact (Valuation.ne_zero_iff w).2 hg0
    · exact (Valuation.ne_zero_iff w').2 hg0
  obtain ⟨h, submoduleSubfield_5, d1, d2⟩ := subDistinct_3 _ w w' _ hT g hgmem _ hm
  have e1 : w h = w g := Valuation.map_eq_of_sub_lt w
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d1 (min_le_left _ _))
  have e2 : w' h = w' g := Valuation.map_eq_of_sub_lt w'
    (by rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le d2 (min_le_right _ _))
  rw [← e1, ← e2, hA h submoduleSubfield_5]

def multiplicativeOfAdd_11 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem addEqMul_91 (r s : ℝ) : multiplicativeOfAdd_11 (r + s) = multiplicativeOfAdd_11 r * multiplicativeOfAdd_11 s := by
  unfold multiplicativeOfAdd_11
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem iffUnfoldWithZero_6 (r s : ℝ) : multiplicativeOfAdd_11 r < multiplicativeOfAdd_11 s ↔ r < s := by
  unfold multiplicativeOfAdd_11
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem iffNotLt (r s : ℝ) : multiplicativeOfAdd_11 r ≤ multiplicativeOfAdd_11 s ↔ r ≤ s := by
  rw [← not_lt, iffUnfoldWithZero_6, not_lt]

theorem valueNeZero_563 (r : ℝ) : multiplicativeOfAdd_11 r ≠ 0 := WithZero.coe_ne_zero

theorem oneIdentity_383 : multiplicativeOfAdd_11 0 = 1 := rfl

theorem powEqMul_124 (r : ℝ) (n : ℕ) : multiplicativeOfAdd_11 r ^ n = multiplicativeOfAdd_11 (n * r) := by
  induction n with
  | zero => simp [oneIdentity_383]
  | succ n ih =>
    rw [pow_succ, ih, ← addEqMul_91]
    congr 1
    push_cast
    ring

theorem withZeroNeZeroIffExistsEq (γ : Γ) (h0 : γ ≠ 0) (h : primrecSucc γ = 0) : γ = multiplicativeOfAdd_11 (logLeNatAbs γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold primrecSucc at h
  unfold logLeNatAbs multiplicativeOfAdd_11
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  congr 1
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by omega
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · exact h2

theorem existsZeroLe (γ : Γ) (h : primrecSucc γ = 0) : ∃ a : ℝ, γ ≤ multiplicativeOfAdd_11 a := by
  by_cases h0 : γ = 0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  · exact ⟨logLeNatAbs γ, (withZeroNeZeroIffExistsEq γ h0 h).le⟩

theorem mulStrictBound_46 {x y c : Γ} (hc : c ≠ 0) (h : x < y) : x * c < y * c :=
  mul_lt_mul_of_pos_right h (zero_lt_iff.2 hc)

theorem powStrictBound_139 (L : Γ) (hL : L < 1) (subgroupZMod_3 : primrecSucc L = 0) (s : ℝ) :
    ∃ n : ℕ, L ^ (n + 1) < multiplicativeOfAdd_11 s := by
  by_cases h0 : L = 0
  · exact ⟨0, by rw [h0, zero_pow (by norm_num)]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  have hL' := withZeroNeZeroIffExistsEq L h0 subgroupZMod_3
  have hneg : logLeNatAbs L < 0 := by
    rw [hL', ← oneIdentity_383, iffUnfoldWithZero_6] at hL
    exact hL
  obtain ⟨n, hn⟩ := exists_nat_gt (s / logLeNatAbs L)
  refine ⟨n, ?_⟩
  rw [hL', powEqMul_124, iffUnfoldWithZero_6]
  have h1 : s = s / logLeNatAbs L * logLeNatAbs L := (div_mul_cancel₀ s hneg.ne).symm
  have h2 : (n : ℝ) * logLeNatAbs L < s / logLeNatAbs L * logLeNatAbs L := mul_lt_mul_of_neg_right hn hneg
  push_cast
  linarith

def intermediateFieldInProof_111 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (R : IntermediateField K F) : IntermediateField K F := {
  carrier := {g | ∀ s : ℝ, ∃ r ∈ R, w (g - r) < multiplicativeOfAdd_11 s}
  mul_mem' := by
    intro g h hg hh s
    obtain ⟨A1, hA1⟩ := existsZeroLe _ (subgroupZMod_3 g)
    obtain ⟨A2, hA2⟩ := existsZeroLe _ (subgroupZMod_3 h)
    set A := max A1 A2
    have hgA : w g ≤ multiplicativeOfAdd_11 A := hA1.trans ((iffNotLt _ _).2 (le_max_left _ _))
    have submoduleSubfield_5 : w h ≤ multiplicativeOfAdd_11 A := hA2.trans ((iffNotLt _ _).2 (le_max_right _ _))
    obtain ⟨r2, hMinInProof_21, hr2Impl⟩ := hh (min (s - A) A)
    have hSubIdentity_46 : w (h - r2) < multiplicativeOfAdd_11 (s - A) :=
      hr2Impl.trans_le ((iffNotLt _ _).2 (min_le_left _ _))
    have hSubIdentity_15 : w (h - r2) < multiplicativeOfAdd_11 A :=
      hr2Impl.trans_le ((iffNotLt _ _).2 (min_le_right _ _))
    have hByIdentity_336 : w r2 ≤ multiplicativeOfAdd_11 A := by
      have : r2 = h - (h - r2) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le submoduleSubfield_5 hSubIdentity_15.le)
    obtain ⟨r1, hPadicAlgCl_31, hr1⟩ := hg (s - A)
    refine ⟨r1 * r2, mul_mem hPadicAlgCl_31 hMinInProof_21, ?_⟩
    have e : g * h - r1 * r2 = g * (h - r2) + r2 * (g - r1) := by ring
    have hs : multiplicativeOfAdd_11 A * multiplicativeOfAdd_11 (s - A) = multiplicativeOfAdd_11 s := by
      rw [← addEqMul_91]; congr 1; ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc w g * w (h - r2) ≤ multiplicativeOfAdd_11 A * w (h - r2) := mul_le_mul' hgA le_rfl
        _ = w (h - r2) * multiplicativeOfAdd_11 A := mul_comm _ _
        _ < multiplicativeOfAdd_11 (s - A) * multiplicativeOfAdd_11 A := mulStrictBound_46 (valueNeZero_563 _) hSubIdentity_46
        _ = multiplicativeOfAdd_11 s := by rw [mul_comm, hs]
    · rw [map_mul]
      calc w r2 * w (g - r1) ≤ multiplicativeOfAdd_11 A * w (g - r1) := mul_le_mul' hByIdentity_336 le_rfl
        _ = w (g - r1) * multiplicativeOfAdd_11 A := mul_comm _ _
        _ < multiplicativeOfAdd_11 (s - A) * multiplicativeOfAdd_11 A := mulStrictBound_46 (valueNeZero_563 _) hr1
        _ = multiplicativeOfAdd_11 s := by rw [mul_comm, hs]
  one_mem' := fun s => ⟨1, one_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩, add_mem' := by
    intro g h hg hh s
    obtain ⟨r1, hPadicAlgCl_31, hr1⟩ := hg s
    obtain ⟨r2, hMinInProof_21, hr2Impl⟩ := hh s
    refine ⟨r1 + r2, add_mem hPadicAlgCl_31 hMinInProof_21, ?_⟩
    have e : g + h - (r1 + r2) = (g - r1) + (h - r2) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hr1 hr2Impl
  zero_mem' := fun s => ⟨0, zero_mem _, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  algebraMap_mem' := fun t s => ⟨algebraMap K F t, R.algebraMap_mem t, by
    rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
  inv_mem' := by
    intro g hg s
    by_cases g0Impl : g = 0
    · exact ⟨0, zero_mem _, by
        rw [g0Impl, inv_zero, sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
    have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
    set b := logLeNatAbs (w g)
    have hb : w g = multiplicativeOfAdd_11 b := withZeroNeZeroIffExistsEq _ hw0 (subgroupZMod_3 g)
    obtain ⟨r, hrR, hr⟩ := hg (min b (s + b + b))
    have hr1 : w (g - r) < w g := by
      rw [hb]; exact hr.trans_le ((iffNotLt _ _).2 (min_le_left _ _))
    have hr2Impl : w (r - g) < multiplicativeOfAdd_11 (s + b + b) := by
      rw [Valuation.map_sub_swap]
      exact hr.trans_le ((iffNotLt _ _).2 (min_le_right _ _))
    have hrw : w r = w g := Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hr1)
    have tendstoGtAtTop : r ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrw; exact hw0 hrw.symm
    refine ⟨r⁻¹, inv_mem hrR, ?_⟩
    have e : g⁻¹ - r⁻¹ = (r - g) * (g⁻¹ * r⁻¹) := by field_simp
    have hinv : (multiplicativeOfAdd_11 b)⁻¹ = multiplicativeOfAdd_11 (-b) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← addEqMul_91, add_neg_cancel, oneIdentity_383]
    have hvImpl : w (g⁻¹ * r⁻¹) = multiplicativeOfAdd_11 (-b - b) := by
      rw [map_mul, map_inv₀, map_inv₀, hrw, hb, hinv, ← addEqMul_91]
      exact congrArg _ (by ring)
    rw [e, map_mul, hvImpl]
    calc w (r - g) * multiplicativeOfAdd_11 (-b - b) < multiplicativeOfAdd_11 (s + b + b) * multiplicativeOfAdd_11 (-b - b) :=
          mulStrictBound_46 (valueNeZero_563 _) hr2Impl
      _ = multiplicativeOfAdd_11 s := by rw [← addEqMul_91]; congr 1; ring }

theorem powBoundInProof_1811 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (X Y : F)
    (hX : w X ≤ L) (hY : w Y ≤ L) (k : ℕ) : w (X ^ (k + 1) - Y ^ (k + 1)) ≤ w (X - Y) * L ^ k := by
  rw [← (Commute.all X Y).geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul' le_rfl
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow]
  calc w X ^ i * w Y ^ (k + 1 - 1 - i) ≤ L ^ i * L ^ (k + 1 - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hX i) (pow_le_pow_left' hY _)
    _ = L ^ k := by rw [← pow_add]; congr 1; omega

theorem powLeL_4 {L x : Γ} (hL : L ≤ 1) (hx : x ≤ L) {n : ℕ} (hn : n ≠ 0) : x ^ n ≤ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  calc x ^ m * x ≤ 1 * L := mul_le_mul' (pow_le_one' (hx.trans hL) m) hx
    _ = L := one_mul L

theorem powLeMul_49 {F : Type} [Field F] (w : Valuation F Γ) {L : Γ} (hL : L ≤ 1)
    (κ a b X Y : F) (i j k : ℕ) (hκ : w κ ≤ 1) (ha : w a ≤ L) (hb : w b ≤ L) (hX : w X ≤ L)
    (hY : w Y ≤ L) (hc : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 1 ∨ w κ ≤ L) :
    w (κ * a ^ i * b ^ j * (X ^ k - Y ^ k)) ≤ L * w (X - Y) := by
  cases k with
  | zero => simp
  | succ k =>
    have key : w κ * w a ^ i * w b ^ j * L ^ k ≤ L := by
      have h1 : w a ^ i ≤ 1 := pow_le_one' (ha.trans hL) i
      have h2 : w b ^ j ≤ 1 := pow_le_one' (hb.trans hL) j
      have h3 : L ^ k ≤ 1 := pow_le_one' hL k
      rcases hc with hi | hj | hk | hκ'
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * L * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ (powLeL_4 hL ha hi)) h2) h3
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ 1 * 1 * L * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) (powLeL_4 hL hb hj)) h3
          _ = L := by simp
      · have hk0Impl : k ≠ 0 := by omega
        calc w κ * w a ^ i * w b    ^ j * L ^ k ≤ 1 * 1 * 1 * L :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ h1) h2) (powLeL_4 hL le_rfl hk0Impl)
          _ = L := by simp
      · calc w κ * w a ^ i * w b ^ j * L ^ k ≤ L * 1 * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' hκ' h1) h2) h3
          _ = L := by simp
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w κ * w a ^ i * w b ^ j * w (X ^ (k + 1) - Y ^ (k + 1))
        ≤ w κ * w a ^ i * w b ^ j * (w (X - Y) * L ^ k) :=
          mul_le_mul' le_rfl (powBoundInProof_1811 w X Y hX hY k)
      _ = (w κ * w a ^ i * w b ^ j * L ^ k) * w (X - Y) := by ac_rfl
      _ ≤ L * w (X - Y) := mul_le_mul' key le_rfl

theorem mvPolynomialLeMul_9 {R F : Type} [CommRing R] [Field F] [Algebra R F] (w : Valuation F Γ)
    {L : Γ} (hL : L ≤ 1) (Φ : MvPolynomial (Fin 3) R)
    (hcoefImpl : ∀ m, w (algebraMap R F (Φ.coeff m)) ≤ 1)
    (h1 : w (algebraMap R F (Φ.coeff (Finsupp.single 2 1))) ≤ L) (z c' X Y : F) (hz : w z ≤ L)
    (hc : w c' ≤ L) (hX : w X ≤ L) (hY : w Y ≤ L) :
    w (MvPolynomial.aeval ![z, c', X] Φ - MvPolynomial.aeval ![z, c', Y] Φ) ≤ L * w (X - Y) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro d _
  have e : algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', X] i ^ d i) -
      algebraMap R F (Φ.coeff d) * (∏ i, ![z, c', Y] i ^ d i) =
      algebraMap R F (Φ.coeff d) * z ^ d 0 * c' ^ d 1 * (X ^ d 2 - Y ^ d 2) := by
    simp [Fin.prod_univ_three]; ring
  rw [e]
  apply powLeMul_49 w hL _ _ _ _ _ _ _ _ (hcoefImpl d) hz hc hX hY
  by_cases h0 : d 0 ≠ 0
  · exact Or.inl h0
  by_cases h1Impl : d 1 ≠ 0
  · exact Or.inr (Or.inl h1Impl)
  by_cases h2 : d 2 ≠ 1
  · exact Or.inr (Or.inr (Or.inl h2))
  push Not at h0 h1Impl h2
  have hd : d = Finsupp.single 2 1 := by
    ext i
    fin_cases i <;> simp [h0, h1Impl, h2]
  exact Or.inr (Or.inr (Or.inr (hd ▸ h1)))

theorem aevalLtAlgebraMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) : ∀ g (t : PadicAlgCl p), t ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
      w (g - aeval z P / aeval z Q) < w (algebraMap _ F t) := by
  intro g t ht
  obtain ⟨subgroupZMod_3, hnorm, mvPolynomialInProof_1021, hη⟩ := hw
  have hNeInProof : ∀ s : PadicAlgCl p, s ≠ 0 → w (algebraMap _ F s) ≠ 0 := fun s hs =>
    (Valuation.ne_zero_iff _).2 ((octic_map_nonzero _).2 hs)
  have hvalImpl : ∀ s : PadicAlgCl p, s ≠ 0 →
      w (algebraMap _ F s) = multiplicativeOfAdd_11 (Real.log ‖s‖) := by
    intro s hs
    rw [withZeroNeZeroIffExistsEq _ (hNeInProof s hs) (subgroupZMod_3 _), hnorm]
  have hmono : ∀ s u : PadicAlgCl p, ‖s‖ < ‖u‖ →
      w (algebraMap _ F s) < w (algebraMap _ F u) := by
    intro s u h
    have hu : u ≠ 0 := norm_pos_iff.mp ((norm_nonneg s).trans_lt h)
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_lt_iff.2 (hNeInProof u hu)
    rw [hvalImpl s hs, hvalImpl u hu, iffUnfoldWithZero_6]
    exact Real.log_lt_log (norm_pos_iff.mpr hs) h
  have hle1 : ∀ s : PadicAlgCl p, ‖s‖ ≤ 1 → w (algebraMap _ F s) ≤ 1 := by
    intro s h
    by_cases hs : s = 0
    · rw [hs, map_zero, map_zero]; exact zero_le
    rw [hvalImpl s hs, ← oneIdentity_383, iffNotLt]
    exact Real.log_nonpos (norm_nonneg _) h
  have hlt1 : ∀ s : PadicAlgCl p, ‖s‖ < 1 → w (algebraMap _ F s) < 1 := by
    intro s h
    have := hmono s 1 (by rwa [norm_one])
    rwa [map_one, map_one] at this
  have ha1Impl : ‖a‖ < 1 := by
    rcases ha.1 with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have kInProof : ρ ≠ 0 := ha.2.1
  have hAlgebraMapNeRoot_3 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).2 kInProof
  have hZ1 : w ((z - algebraMap _ F a) / algebraMap _ F ρ) = 1 := by
    have := mvPolynomialInProof_1021 Polynomial.X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_one] at this
    exact this
  have hzeq : z = algebraMap _ F ρ * ((z - algebraMap _ F a) / algebraMap _ F ρ) +
      algebraMap _ F a := by
    field_simp; ring
  have hz1Impl : w z < 1 := by
    rw [hzeq]
    apply Valuation.map_add_lt
    · rw [map_mul, hZ1, mul_one]; exact hlt1 _ ha.2.2.1
    · exact hlt1 _ ha1Impl
  have hzρ : z = z / algebraMap _ F ρ * algebraMap _ F ρ := by field_simp
  have hP := mvPolynomialInProof_1021 (Polynomial.X + Polynomial.C (a / ρ))
  have logHeightLeFinrank : aeval ((z - algebraMap _ F a) / algebraMap _ F ρ)
      (Polynomial.X + Polynomial.C (a / ρ)) = z / algebraMap _ F ρ := by
    rw [map_add, aeval_X, aeval_C, map_div₀]; field_simp; ring
  rw [logHeightLeFinrank] at hP
  have hb1 : 1 ≤ w (z / algebraMap _ F ρ) := by
    have hmem1Impl : 1 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp
    have := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) hmem1Impl
    rw [← hP] at this
    simpa using this
  have hAlgebraMapEqBy_68 : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    have hmem0 : 0 ∈ (Polynomial.X + Polynomial.C (a / ρ)).support := by
      rw [Polynomial.mem_support_iff]; simp [ha0, kInProof]
    have hb0Impl := Finset.le_sup
      (f := fun n => w (algebraMap _ F ((Polynomial.X + Polynomial.C (a / ρ)).coeff n))) hmem0
    rw [← hP] at hb0Impl
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add] at hb0Impl
    calc w (algebraMap _ F a) = w (algebraMap _ F (a / ρ)) * w (algebraMap _ F ρ) := by
          rw [← map_mul, ← map_mul, div_mul_cancel₀ _ kInProof]
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb0Impl le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hAlgebraMapEqBy_54 : w (algebraMap _ F ρ) ≤ w z := by
    calc w (algebraMap _ F ρ) = 1 * w (algebraMap _ F ρ) := (one_mul _).symm
      _ ≤ w (z / algebraMap _ F ρ) * w (algebraMap _ F ρ) := mul_le_mul' hb1 le_rfl
      _ = w z := by rw [← map_mul, ← hzρ]
  have hc' : w (algebraMap _ F c / z) < 1 := by
    have hcz : w (algebraMap _ F c) < w z := by
      rcases lt_max_iff.1 ha.2.2.2 with h | h
      · exact (hmono _ _ h).trans_le hAlgebraMapEqBy_68
      · exact (hmono _ _ h).trans_le hAlgebraMapEqBy_54
    have hz0Impl : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hcz
      exact (not_lt.2 zero_le) hcz
    by_contra hgeImpl
    have hAlgebraMapEqNotLt : 1 ≤ w (algebraMap _ F c / z) := not_lt.1 hgeImpl
    have : w z ≤ w (algebraMap _ F c) := by
      calc w z = 1 * w z := (one_mul _).symm
        _ ≤ w (algebraMap _ F c / z) * w z := mul_le_mul' hAlgebraMapEqNotLt le_rfl
        _ = w (algebraMap _ F c) := by rw [← map_mul, div_mul_cancel₀ _ hz0Impl]
    exact (not_lt.2 this) hcz
  have hmxImpl : ∀ x y : F, ∃ u, max (w x) (w y) = w u := fun x y => by
    rcases max_choice (w x) (w y) with h | h
    exacts [⟨x, h⟩, ⟨y, h⟩]
  obtain ⟨u1, hu1⟩ := hmxImpl z (algebraMap _ F c / z)
  obtain ⟨primrecGtUnpair, hu2⟩ := hmxImpl η (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))
  obtain ⟨u, hu⟩ := hmxImpl u1 primrecGtUnpair
  set L := max (max (w z) (w (algebraMap _ F c / z)))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with hLdef
  have hL1Impl : L < 1 := max_lt (max_lt hz1Impl hc') (max_lt hη (hlt1 _ hE.one))
  have hPrimrecSuccEqHLdef : primrecSucc L = 0 := by rw [hLdef, hu1, hu2, hu]; exact subgroupZMod_3 u
  have logDiscr_23 : L ≤ 1 := hL1Impl.le
  have hIntermediateFieldMembership : w z ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hAlgebraMapLeT : w (algebraMap _ F c / z) ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLBound_2 : w η ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have lAlgebraMap : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ L :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hcoefImpl : ∀ m, w (algebraMap _ F (Φ.coeff m)) ≤ 1 := fun m => hle1 _ (hE.int m)
  let f : F → F := fun X => MvPolynomial.aeval ![z, algebraMap _ F c / z, X] Φ
  let x : ℕ → F := fun n => f^[n] 0
  have hxs : ∀ n, x (n + 1) = f (x n) := fun n => Function.iterate_succ_apply' f n 0
  have hx0 : x 0 = 0 := rfl
  have oneLeExpExp : f η = η := hE.root.symm
  have hx : ∀ n, w (η - x n) ≤ L ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [hx0] using hLBound_2
    | succ n ih =>
      have hxn : w (x n) ≤ L := by
        have e : x n = η - (η - x n) := by ring
        rw [e]
        exact (Valuation.map_sub _ _ _).trans
          (max_le hLBound_2 (ih.trans (powLeL_4 logDiscr_23 le_rfl (Nat.succ_ne_zero n))))
      rw [hxs]
      calc w (η - f (x n)) = w (f η - f (x n)) := by rw [oneLeExpExp]
        _ ≤ L * w (η - x n) :=
          mvPolynomialLeMul_9 w logDiscr_23 Φ hcoefImpl lAlgebraMap z _ η (x n) hIntermediateFieldMembership hAlgebraMapLeT hLBound_2 hxn
        _ ≤ L * L ^ (n + 1) := mul_le_mul' le_rfl ih
        _ = L ^ (n + 1 + 1) := by rw [pow_succ' L (n + 1)]
  have hxR : ∀ n, x n ∈ (PadicAlgCl p)⟮z⟯ := by
    intro n
    induction n with
    | zero => rw [hx0]; exact zero_mem _
    | succ n ih =>
      rw [hxs]
      have hsub : Algebra.adjoin (PadicAlgCl p) (Set.range ![z, algebraMap _ F c / z, x n]) ≤
          ((PadicAlgCl p)⟮z⟯).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact mem_adjoin_simple_self _ z
        · show _ ∈ (PadicAlgCl p)⟮z⟯
          exact div_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ z)
        · exact ih
      exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨Φ, rfl⟩)
  have hclImpl : (PadicAlgCl p)⟮z, η⟯ ≤ intermediateFieldInProof_111 w subgroupZMod_3 (PadicAlgCl p)⟮z⟯ := by
    rw [adjoin_le_iff]
    intro y hy
    rcases hy with rfl | hy
    · show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮y⟯, w (y - r) < multiplicativeOfAdd_11 s
      intro s
      exact ⟨y, mem_adjoin_simple_self _ y, by
        rw [sub_self, map_zero]; exact zero_lt_iff.2 (valueNeZero_563 s)⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (η - r) < multiplicativeOfAdd_11 s
      intro s
      obtain ⟨n, hn⟩ := powStrictBound_139 L hL1Impl hPrimrecSuccEqHLdef s
      exact ⟨x n, hxR n, (hx n).trans_lt hn⟩
  have hg : g ∈ intermediateFieldInProof_111 w subgroupZMod_3 (PadicAlgCl p)⟮z⟯ :=
    hclImpl (by rw [hE.gen]; exact IntermediateField.mem_top)
  obtain ⟨r, hrR, hr⟩ := (show ∀ s : ℝ, ∃ r ∈ (PadicAlgCl p)⟮z⟯, w (g - r) < multiplicativeOfAdd_11 s
    from hg) (Real.log ‖t‖)
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff _ r).1 hrR
  refine ⟨P, Q, ?_⟩
  rw [← hPQ, hvalImpl t ht]
  exact hr

theorem ofLexIdentity_4 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_13 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem mulEqAdd_156 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_4, ofLexIdentity_4, ofLexIdentity_4]
  rfl

theorem xLtY_10 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_4, ofLexIdentity_4] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem xLeY_13 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : primrecSucc x = primrecSucc y)
    (h : logLeNatAbs x ≤ logLeNatAbs y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_4, ofLexIdentity_4] at h
  rw [primrecSuccEqOfLex_13, primrecSuccEqOfLex_13, neg_inj] at ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, ho.le⟩

theorem valueNeg_6 {x : Γ} (hx : x ≠ 0) (ho : primrecSucc x = 0) (h : x < 1) : logLeNatAbs x < 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [ofLexIdentity_4]
  rw [primrecSuccEqOfLex_13, neg_eq_zero] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨_, h⟩
  · simpa using h
  · simp [ho] at h

theorem valueEqZero_1452 : logLeNatAbs (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_4]; rfl

theorem powEqMul_117 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero => simp [valueEqZero_1452]
  | succ n ih => rw [pow_succ, mulEqAdd_156 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem lamStrictBound_2 {lam : Γ} (hAlgebraMapNeZero : lam ≠ 0) (hl : logLeNatAbs lam < 0) (M : Γ) {γ : Γ} (hγ : γ ≠ 0) :
    ∃ N : ℕ, lam ^ N * M < γ := by
  by_cases hM : M = 0
  · exact ⟨0, by rw [hM, mul_zero]; exact zero_lt_iff.mpr hγ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((logLeNatAbs γ - logLeNatAbs M) / logLeNatAbs lam)
  refine ⟨N, xLtY_10 (mul_ne_zero (pow_ne_zero _ hAlgebraMapNeZero) hM) hγ ?_⟩
  rw [mulEqAdd_156 (pow_ne_zero _ hAlgebraMapNeZero) hM, powEqMul_117 hAlgebraMapNeZero]
  have := (div_lt_iff_of_neg hl).mp hN
  linarith

theorem algebraMapBound_21 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ ≤ ‖t‖) : w (algebraMap _ F s) ≤ w (algebraMap _ F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    exact hs (norm_le_zero_iff.mp (by simpa using h))
  apply xLeY_13 ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr ht)) (by rw [h0, h0])
  rw [h1, h1]
  exact Real.log_le_log (norm_pos_iff.mpr hs) h

theorem algebraMapStrictBound_15 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {w : Valuation F Γ}
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : w (algebraMap _ F s) < w (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr ht))
  apply xLtY_10 ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr hs))
    ((Valuation.ne_zero_iff w).mpr ((octic_map_nonzero _).mpr ht))
  rw [h1, h1]
  exact Real.log_lt_log (norm_pos_iff.mpr hs) h

theorem oneBound_283 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (v.map_add _ _).trans (max_le ih v.map_one.le)

theorem aevalBound_18 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) (P : (PadicAlgCl p)[X]) :
    w (D (aeval z P) * algebraMap _ F ρ) ≤ w (aeval z P) * w (D z) := by
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hz : aeval T (C ρ * X + C a) = z := by
    simp only [map_add, map_mul, aeval_C, aeval_X, hT]
    field_simp
    ring
  set P' := P.comp (C ρ * X + C a)
  have hP : aeval z P = aeval T P' := by rw [aeval_comp, hz]
  have hbalanced : D T * algebraMap _ F ρ = D z := by
    have e : T = algebraMap _ F ρ⁻¹ * (z - algebraMap _ F a) := by
      rw [hT, map_inv₀, div_eq_inv_mul]
    rw [e, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_sub, D.map_algebraMap, sub_zero,
      map_inv₀, mul_comm, ← mul_assoc, mul_inv_cancel₀ hLamBound_4, one_mul]
  rw [hP, D.map_aeval, smul_eq_mul, mul_assoc, hbalanced, map_mul]
  gcongr
  rw [hw.2.2.1, hw.2.2.1]
  apply Finset.sup_le
  intro n _
  rw [coeff_derivative]
  calc w (algebraMap _ F (P'.coeff (n + 1) * (n + 1)))
      = w (algebraMap _ F (P'.coeff (n + 1))) * w ((n + 1 : ℕ) : F) := by
        rw [map_mul, map_mul]; push_cast; rfl
    _ ≤ w (algebraMap _ F (P'.coeff (n + 1))) * 1 := by gcongr; exact oneBound_283 w _
    _ = w (algebraMap _ F (P'.coeff (n + 1))) := mul_one _
    _ ≤ _ := by
        by_cases hc : P'.coeff (n + 1) = 0
        · simp [hc]
        · exact Finset.le_sup (f := fun n => w (algebraMap _ F (P'.coeff n)))
            (mem_support_iff.mpr hc)

theorem mulBoundInProof_453 {K F : Type} [Field K] [Field F] [Algebra K F] {w : Valuation F Γ}
    (D : Derivation K F F) (s : F) (d : Γ) {A B : F}
    (hA : w (D A * s) ≤ w A * d) (hB : w (D B * s) ≤ w B * d) :
    w (D (A / B) * s) ≤ w (A / B) * d := by
  by_cases hB0 : B = 0
  · simp [hB0]
  have hwB : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  have e : D (A / B) * s = B⁻¹ ^ 2 * (B * (D A * s) - A * (D B * s)) := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have h2 : w (B * (D A * s) - A * (D B * s)) ≤ w B * (w A * d) := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul_right hA _
    · rw [map_mul]
      calc w A * w (D B * s) ≤ w A * (w B * d) := mul_le_mul_right hB _
        _ = w B * (w A * d) := mul_left_comm _ _ _
  rw [e, map_mul, map_pow, map_div₀, map_inv₀]
  calc (w B)⁻¹ ^ 2 * w (B * (D A * s) - A * (D B * s))
      ≤ (w B)⁻¹ ^ 2 * (w B * (w A * d)) := mul_le_mul_right h2 _
    _ = w A / w B * d := by
        rw [pow_two, mul_assoc, ← mul_assoc (w B)⁻¹ (w B), inv_mul_cancel₀ hwB, one_mul,
          div_eq_mul_inv]
        ac_rfl

theorem algebraMapLeMul_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {a ρ : PadicAlgCl p} {w : Valuation F Γ} (hρ : ρ ≠ 0) (hw : MvPolynomialCardCondition_27 z η a ρ w)
    (D : Derivation (PadicAlgCl p) F F) :
    ∀ r ∈ IntermediateField.adjoin (PadicAlgCl p) {z},
      w (D r * algebraMap _ F ρ) ≤ w r * w (D z) := by
  intro r hr
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ r).mp hr
  exact mulBoundInProof_453 D _ _ (aevalBound_18 hρ hw D P) (aevalBound_18 hρ hw D Q)

theorem algebraMapNeZero_33 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z η : F} {c a ρ : PadicAlgCl p} {w : Valuation F Γ} (ha : IntegralIdentityLogCondition c a ρ)
    (hw : MvPolynomialCardCondition_27 z η a ρ w) :
    w z < 1 ∧ w (algebraMap _ F c / z) < 1 ∧ w z ≠ 0 := by
  obtain ⟨_, h1, hg, -⟩ := hw
  obtain ⟨haI, hρ, algebraMapInProof_148, hc⟩ := ha
  have hLamBound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (octic_map_nonzero _).mpr hρ
  set T := (z - algebraMap _ F a) / algebraMap _ F ρ with hT
  have hzT : z = algebraMap _ F a + algebraMap _ F ρ * T := by rw [hT]; field_simp; ring
  have coefficientNormInProof : w T = 1 := by simpa [support_X] using hg X
  have ha1Impl : ‖a‖ < 1 := by
    rcases haI with h | h
    · exact h.1
    · rw [h, norm_zero]; exact one_pos
  have w1Impl : ∀ t : PadicAlgCl p, ‖t‖ < 1 → w (algebraMap _ F t) < 1 := fun t ht => by
    simpa using algebraMapStrictBound_15 h1 (t := 1) (by simpa using ht)
  have hzρ : w (algebraMap _ F ρ) ≤ w z := by
    have e : z = algebraMap _ F ρ * aeval T (X + C (a / ρ)) := by
      simp only [map_add, aeval_X, aeval_C, map_div₀]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 1 ∈ (X + C (a / ρ)).support := by rw [Polynomial.mem_support_iff]; simp [coeff_X]
    calc (1 : Γ) = w (algebraMap _ F ((X + C (a / ρ)).coeff 1)) := by simp [coeff_X]
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((X + C (a / ρ)).coeff n))) hm
  have hza : w (algebraMap _ F a) ≤ w z := by
    by_cases ha0 : a = 0
    · simp [ha0]
    have ha' : algebraMap (PadicAlgCl p) F a ≠ 0 := (octic_map_nonzero _).mpr ha0
    have e : z = algebraMap _ F a * aeval T (C (ρ / a) * X + 1) := by
      simp only [map_add, map_mul, aeval_X, aeval_C, map_div₀, map_one]; rw [hT]; field_simp; ring
    rw [e, map_mul]
    apply le_mul_of_one_le_right'
    rw [hg]
    have hm : 0 ∈ (C (ρ / a) * X + 1).support := by rw [Polynomial.mem_support_iff]; simp
    calc (1 : Γ) = w (algebraMap _ F ((C (ρ / a) * X + 1).coeff 0)) := by simp
      _ ≤ _ := Finset.le_sup (f := fun n => w (algebraMap _ F ((C (ρ / a) * X + 1).coeff n))) hm
  have hz0Impl : w z ≠ 0 := by
    intro h0
    have := hzρ
    rw [h0, le_zero_iff, Valuation.zero_iff] at this
    exact hLamBound_4 this
  refine ⟨?_, ?_, hz0Impl⟩
  · rw [hzT]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt (w1Impl a ha1Impl) ?_)
    rw [map_mul, coefficientNormInProof, mul_one]; exact w1Impl ρ algebraMapInProof_148
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr hz0Impl)]
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · rw [max_eq_right h] at hc; exact lt_of_lt_of_le (algebraMapStrictBound_15 h1 hc) hzρ
    · rw [max_eq_left h] at hc; exact lt_of_lt_of_le (algebraMapStrictBound_15 h1 hc) hza

theorem powLeLam_12 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {lam : Γ}
    (hx : v x ≤ lam) (hy : v y ≤ lam) (n : ℕ) :
    v (x ^ n - y ^ n) ≤ v (x - y) * lam ^ (n - 1) := by
  rw [← geom_sum₂_mul, map_mul, mul_comm]
  apply mul_le_mul_right _ _
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow, map_pow]
  have hi' : i ≤ n - 1 := by simp at hi; omega
  calc v x ^ i * v y ^ (n - 1 - i) ≤ lam ^ i * lam ^ (n - 1 - i) :=
        mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
    _ = lam ^ (n - 1) := by rw [← pow_add]; congr 1; omega

theorem powLeLam_14 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {α N x y : F} {lam M : Γ} (k : ℕ) (hl : lam ≤ 1)
    (hα : v α ≤ 1) (hValueEqZero_33 : D α = 0) (hN : v N ≤ 1) (hDN : v (D N) ≤ M) (hx : v x ≤ lam)
    (hy : v y ≤ lam) (hDy : v (D y) ≤ M) (h1 : k = 1 → v (α * N) ≤ lam) :
    v (α * N * (x ^ k - y ^ k)) ≤ lam * v (x - y) ∧
    v (D (α * N * (x ^ k - y ^ k))) ≤ max (lam * v (D x - D y)) (v (x - y) * M) := by
  have hD : ∀ W, D (α * N * W) = α * N * D W + α * W * D N := by
    intro W; rw [D.leibniz, D.leibniz, hValueEqZero_33]; simp only [smul_eq_mul]; ring
  have hAddSubgroupIdentity : v (α * N) ≤ 1 := by rw [map_mul]; exact mul_le_one' hα hN
  have finsuppSingle_53 : ∀ X, v (α * N * X) ≤ v X := fun X => by
    rw [map_mul]; exact mul_le_of_le_one_left' hAddSubgroupIdentity
  have hIsUnitIdentity_2 : ∀ X, v (α * X * D N) ≤ v X * M := fun X => by
    rw [map_mul, map_mul]
    exact mul_le_mul' (mul_le_of_le_one_left' hα) hDN
  rcases k with _ | _ | k
  · simp
  · simp only [zero_add, pow_one]
    refine ⟨by rw [map_mul]; exact mul_le_mul_left (h1 rfl) _, ?_⟩
    rw [hD, map_sub D]
    refine (v.map_add _ _).trans (max_le_max ?_ (hIsUnitIdentity_2 _))
    rw [map_mul]; exact mul_le_mul_left (h1 rfl) _
  · have hAlgebraMapNeZero : lam ^ (k + 2 - 1) ≤ lam := pow_le_of_le_one zero_le hl (by omega)
    have hW : v (x ^ (k + 2) - y ^ (k + 2)) ≤ v (x - y) * lam :=
      (powLeLam_12 v hx hy _).trans (mul_le_mul_right hAlgebraMapNeZero _)
    refine ⟨(finsuppSingle_53 _).trans (by rw [mul_comm]; exact hW), ?_⟩
    have hDW : D (x ^ (k + 2) - y ^ (k + 2)) =
        ((k + 2 : ℕ) : F) * (x ^ (k + 1) * (D x - D y) + (x ^ (k + 1) - y ^ (k + 1)) * D y) := by
      rw [map_sub D, D.leibniz_pow, D.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul]
      rw [show k + 2 - 1 = k + 1 by omega]
      ring
    rw [hD]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · refine (finsuppSingle_53 _).trans ?_
      rw [hDW, map_mul]
      refine (mul_le_of_le_one_left' (oneBound_283 v _)).trans ((v.map_add _ _).trans ?_)
      refine max_le_max ?_ ?_
      · rw [map_mul, map_pow]
        refine mul_le_mul_left ?_ _
        exact (pow_le_pow_left' hx _).trans (pow_le_of_le_one zero_le hl (by omega))
      · rw [map_mul]
        refine mul_le_mul' ?_ hDy
        refine (powLeLam_12 v hx hy _).trans ?_
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hl)
    · refine (hIsUnitIdentity_2 _).trans (le_max_of_le_right ?_)
      exact mul_le_mul_left (hW.trans (mul_le_of_le_one_right' hl)) _

theorem powLeM_13 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x : F} {M : Γ} (hx : v x ≤ 1) (hD : v (D x) ≤ M) (n : ℕ) :
    v (D (x ^ n)) ≤ M := by
  rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (oneBound_283 v n)).trans ?_
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans hD

theorem mulLeM_9 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (D : Derivation K F F) {x y : F} {M : Γ} (hx : v x ≤ 1) (hy : v y ≤ 1) (hDx : v (D x) ≤ M)
    (hDy : v (D y) ≤ M) : v (D (x * y)) ≤ M := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine v.map_add_le ?_ ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hx).trans hDy
  · rw [map_mul]; exact (mul_le_of_le_one_left' hy).trans hDx

theorem mvPolynomialLeLam {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (h0 : ∀ g, primrecSucc (w g) = 0)
    (h1 : ∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖)
    (D : Derivation (PadicAlgCl p) F F) {z c' : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) {lam M : Γ} (hl : lam ≤ 1)
    (honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam)
    (hz : w z ≤ lam) (hc : w c' ≤ lam) (hDz : w (D z) ≤ M) (hDrestrict : w (D c') ≤ M)
    {x y : F} (hx : w x ≤ lam) (hy : w y ≤ lam) (hDy : w (D y) ≤ M) :
    w (MvPolynomial.aeval ![z, c', x] Φ - MvPolynomial.aeval ![z, c', y] Φ) ≤ lam * w (x - y) ∧
    w (D (MvPolynomial.aeval ![z, c', x] Φ) - D (MvPolynomial.aeval ![z, c', y] Φ)) ≤
      max (lam * w (D x - D y)) (w (x - y) * M) := by
  have e : ∀ t : F, MvPolynomial.aeval ![z, c', t] Φ = ∑ m ∈ Φ.support,
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * t ^ m 2 := by
    intro t
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hsplit : ∀ m, algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * x ^ m 2 -
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * y ^ m 2 =
      algebraMap _ F (Φ.coeff m) * (z ^ m 0 * c' ^ m 1) * (x ^ m 2 - y ^ m 2) := fun m => by ring
  have hT : ∀ m, _ := fun m => powLeLam_14 w D (α := algebraMap _ F (Φ.coeff m))
      (N := z ^ m 0 * c' ^ m 1) (x := x) (y := y) (lam := lam) (M := M) (m 2) hl
      (by simpa using algebraMapBound_21 h0 h1 (t := 1) (by simpa using hint m))
      (D.map_algebraMap _)
      (by rw [map_mul, map_pow, map_pow]
          exact mul_le_one' (pow_le_one₀ zero_le (hz.trans hl)) (pow_le_one₀ zero_le (hc.trans hl)))
      (mulLeM_9 w D (by rw [map_pow]; exact pow_le_one₀ zero_le (hz.trans hl))
        (by rw [map_pow]; exact pow_le_one₀ zero_le (hc.trans hl))
        (powLeM_13 w D (hz.trans hl) hDz _) (powLeM_13 w D (hc.trans hl) hDrestrict _))
      hx hy hDy (fun hm => ?_)
  · rw [e, e]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).1
    · rw [← map_sub D, ← Finset.sum_sub_distrib, map_sum D]
      refine w.map_sum_le fun m _ => ?_
      rw [hsplit]; exact (hT m).2
  · have hα : w (algebraMap _ F (Φ.coeff m)) ≤ 1 := by
      simpa using algebraMapBound_21 h0 h1 (t := 1) (by simpa using hint m)
    by_cases h00Impl : m 0 = 0 ∧ m 1 = 0
    · have hm' : m = Finsupp.single 2 1 := by
        ext i
        fin_cases i <;> simp [h00Impl.1, h00Impl.2, hm]
      rw [h00Impl.1, h00Impl.2, pow_zero, pow_zero, mul_one, mul_one, hm']
      exact honeImpl
    · rw [map_mul, map_mul, map_pow, map_pow]
      refine mul_le_of_le_one_left' hα |>.trans ?_
      rcases not_and_or.mp h00Impl with h | h
      · exact mul_le_of_le_one_right' (pow_le_one₀ zero_le (hc.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hz.trans hl) h).trans hz)
      · exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (hz.trans hl)) |>.trans
          ((pow_le_of_le_one zero_le (hc.trans hl) h).trans hc)

theorem mulStrictBound_27 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) {h1 h2 : F}
    (a1 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 - r) < γ ∧ w (D h1 - D r) < γ)
    (a2 : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h2 - r) < γ ∧ w (D h2 - D r) < γ) :
    ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h1 * h2 - r) < γ ∧ w (D (h1 * h2) - D r) < γ := by
  intro γ hγ
  set W := max (max (max (w h1) (w h2)) (max (w (D h1)) (w (D h2)))) 1 with hW
  have hW1Impl : 1 ≤ W := le_max_right _ _
  have hPolynomialGtAlgebraMap : W ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hW1Impl)
  set g' := min 1 (γ / W) with hg'
  have hg0 : g' ≠ 0 := by
    rw [hg']; rcases min_choice (1 : Γ) (γ / W) with h | h <;> rw [h]
    · exact one_ne_zero
    · exact div_ne_zero hγ hPolynomialGtAlgebraMap
  have hTotalDegreeLeG : W * g' ≤ γ := by
    calc W * g' ≤ W * (γ / W) := mul_le_mul_right (min_le_right _ _) _
      _ = γ := by rw [mul_div_cancel₀ _ hPolynomialGtAlgebraMap]
  have hprodImpl : ∀ x y : F, w x ≤ W → w y < g' → w (x * y) < γ := fun x y hx hy => by
    rw [map_mul]
    exact lt_of_lt_of_le (lt_of_le_of_lt (mul_le_mul_left hx _)
      (mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr hPolynomialGtAlgebraMap))) hTotalDegreeLeG
  have hEquivIdentity_3 : ∀ x y : F, w x < g' → w y ≤ W → w (x * y) < γ := fun x y hx hy => by
    rw [mul_comm]; exact hprodImpl y x hy hx
  have hsub : ∀ x y : F, w x < γ → w y < γ → w (x - y) < γ := fun x y hx hy => by
    rw [sub_eq_add_neg]; exact w.map_add_lt hx (by rwa [w.map_neg])
  have hle : ∀ x : F, w x < g' → w x ≤ W := fun x hx =>
    (hx.le.trans (min_le_left _ _)).trans hW1Impl
  obtain ⟨r1, hr1, e1, f1⟩ := a1 g' hg0
  obtain ⟨r2, hr2Impl, e2, f2⟩ := a2 g' hg0
  have b1Impl : w h1 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have b2Impl : w h2 ≤ W := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have b3Impl : w (D h1) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have b4Impl : w (D h2) ≤ W := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  refine ⟨r1 * r2, L.mul_mem hr1 hr2Impl, ?_, ?_⟩
  · have e : h1 * h2 - r1 * r2 = h1 * (h2 - r2) + (h1 - r1) * h2 - (h1 - r1) * (h2 - r2) := by ring
    rw [e]
    exact hsub _ _ (w.map_add_lt (hprodImpl _ _ b1Impl e2) (hEquivIdentity_3 _ _ e1 b2Impl)) (hEquivIdentity_3 _ _ e1 (hle _ e2))
  · have e : D (h1 * h2) - D (r1 * r2) = D h1 * (h2 - r2) + h1 * (D h2 - D r2) +
        (D h1 - D r1) * h2 + (h1 - r1) * D h2 - (D h1 - D r1) * (h2 - r2) -
        (h1 - r1) * (D h2 - D r2) := by
      rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine hsub _ _ (hsub _ _ (w.map_add_lt (w.map_add_lt (w.map_add_lt (hprodImpl _ _ b3Impl e2)
      (hprodImpl _ _ b1Impl f2)) (hEquivIdentity_3 _ _ f1 b2Impl)) (hEquivIdentity_3 _ _ e1 b4Impl)) (hEquivIdentity_3 _ _ f1 (hle _ e2)))
      (hEquivIdentity_3 _ _ e1 (hle _ f2))

theorem mulBoundInProof_308 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (D : Derivation K F F) (L : IntermediateField K F) (s : F) (d : Γ)
    (hL : ∀ r ∈ L, w (D r * s) ≤ w r * d) {h : F}
    (decreasingByInProof : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ) :
    w (D h * s) ≤ w h * d := by
  by_cases hD : D h = 0
  · simp [hD]
  by_cases hh : h = 0
  · simp [hh]
  have derivationInProof_133 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have hDerivativeEqPos : w (D h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hD
  obtain ⟨r, hr, e, f⟩ := decreasingByInProof (min (w h) (w (D h))) (by
    rcases min_choice (w h) (w (D h)) with h' | h' <;> rw [h'] <;> assumption)
  have erImpl : w r = w h :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact e.trans_le (min_le_left _ _))
  have fr : w (D r) = w (D h) :=
    w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact f.trans_le (min_le_right _ _))
  rw [map_mul, ← fr, ← map_mul, ← erImpl]
  exact hL r hr

theorem algebraMapLeMul_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {z : F} {c : PadicAlgCl p} {η : F} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) {a ρ : PadicAlgCl p} (ha : IntegralIdentityLogCondition c a ρ) {w : Valuation F Γ}
    (hw : MvPolynomialCardCondition_27 z η a ρ w) (D : Derivation (PadicAlgCl p) F F) :
    ∀ g, w (D g * algebraMap _ F ρ) ≤ w g * w (D z) := by
  intro g
  have hρ : ρ ≠ 0 := ha.2.1
  obtain ⟨hz1Impl, hc1, hz0Impl⟩ := algebraMapNeZero_33 ha hw
  have h0 := hw.1
  have h1 := hw.2.1
  have hη := hw.2.2.2
  set c' := algebraMap (PadicAlgCl p) F c / z with hc'
  set L := IntermediateField.adjoin (PadicAlgCl p) ({z} : Set F) with hL
  have hIntermediateFieldMembership : z ∈ L := IntermediateField.mem_adjoin_simple_self _ _
  have hDivMemIdentity_2 : c' ∈ L := L.div_mem (L.algebraMap_mem c) hIntermediateFieldMembership
  set lam := max (max (w z) (w c'))
    (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with hlam
  have honeImpl : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) < 1 := by
    simpa using algebraMapStrictBound_15 h1 (t := 1) (by simpa using hE.one)
  have hl1Impl : lam < 1 := max_lt (max_lt hz1Impl hc1) (max_lt hη honeImpl)
  have hzlImpl : w z ≤ lam := le_max_of_le_left (le_max_left _ _)
  have hclImpl : w c' ≤ lam := le_max_of_le_left (le_max_right _ _)
  have hLamEqLeMaxOfLeRight : w η ≤ lam := le_max_of_le_right (le_max_left _ _)
  have differentiableAtGtTop : w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))) ≤ lam :=
    le_max_of_le_right (le_max_right _ _)
  have hAlgebraMapNeZero : lam ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hz0Impl) hzlImpl)
  have hPrimrecSuccIdentity_61 : primrecSucc lam = 0 := by
    rcases max_choice (max (w z) (w c'))
        (max (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1))))) with h | h <;>
      rw [hlam, h]
    · rcases max_choice (w z) (w c') with h' | h' <;> rw [h'] <;> exact h0 _
    · rcases max_choice (w η) (w (algebraMap _ F (Φ.coeff (Finsupp.single 2 1)))) with h' | h' <;>
        rw [h'] <;> exact h0 _
  have hlg : logLeNatAbs lam < 0 := valueNeg_6 hAlgebraMapNeZero hPrimrecSuccIdentity_61 hl1Impl
  set M := max (max (w (D z)) (w (D c'))) (w (D η)) with hM
  set Ψ : F → F := fun x => MvPolynomial.aeval ![z, c', x] Φ with hΨ
  have oneLeExpExp : Ψ η = η := hE.root.symm
  have hByIdentity_870 : ∀ x ∈ L, Ψ x ∈ L := by
    intro x hx
    have key : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval ![z, c', x] P ∈ L :=
      fun P => MvPolynomial.induction_on (motive := fun P => MvPolynomial.aeval ![z, c', x] P ∈ L) P
        (fun a => by rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem a)
        (fun P Q hP hQ => by rw [map_add]; exact L.add_mem hP hQ)
        (fun P i hP => by
          rw [map_mul, MvPolynomial.aeval_X]
          refine L.mul_mem hP ?_
          fin_cases i
          · exact hIntermediateFieldMembership
          · exact hDivMemIdentity_2
          · exact hx)
    exact key Φ
  have hitImpl : ∀ N : ℕ, Ψ^[N] 0 ∈ L ∧ w (Ψ^[N] 0) ≤ lam ∧ w (Ψ^[N] 0 - η) ≤ lam ^ (N + 1) ∧
      w (D (Ψ^[N] 0) - D η) ≤ lam ^ N * M := by
    intro N
    induction N with
    | zero =>
      simp only [Function.iterate_zero, id, zero_add, pow_one, pow_zero, one_mul, zero_sub,
        map_zero, Valuation.map_neg]
      exact ⟨L.zero_mem, zero_le, hLamEqLeMaxOfLeRight, le_max_right _ _⟩
    | succ N ih =>
      obtain ⟨hxL, hx, he, hf⟩ := ih
      have hC := mvPolynomialLeLam w h0 h1 D hE.int hl1Impl.le differentiableAtGtTop hzlImpl hclImpl
        (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _)) hx hLamEqLeMaxOfLeRight
        (le_max_right _ _)
      rw [Function.iterate_succ_apply']
      have e1 : w (Ψ (Ψ^[N] 0) - η) ≤ lam ^ (N + 1 + 1) := by
        calc w (Ψ (Ψ^[N] 0) - η) = w (Ψ (Ψ^[N] 0) - Ψ η) := by rw [oneLeExpExp]
          _ ≤ lam * w (Ψ^[N] 0 - η) := hC.1
          _ ≤ lam * lam ^ (N + 1) := mul_le_mul_right he _
          _ = lam ^ (N + 1 + 1) := by rw [pow_succ' lam (N + 1)]
      refine ⟨hByIdentity_870 _ hxL, ?_, e1, ?_⟩
      · have e2 : Ψ (Ψ^[N] 0) = η + (Ψ (Ψ^[N] 0) - η) := by ring
        rw [e2]
        exact w.map_add_le hLamEqLeMaxOfLeRight (e1.trans (pow_le_of_le_one zero_le hl1Impl.le (by omega)))
      · calc w (D (Ψ (Ψ^[N] 0)) - D η) = w (D (Ψ (Ψ^[N] 0)) - D (Ψ η)) := by rw [oneLeExpExp]
          _ ≤ max (lam * w (D (Ψ^[N] 0) - D η)) (w (Ψ^[N] 0 - η) * M) := hC.2
          _ ≤ lam ^ (N + 1) * M := by
            refine max_le ?_ (mul_le_mul_left he _)
            calc lam * w (D (Ψ^[N] 0) - D η) ≤ lam * (lam ^ N * M) := mul_le_mul_right hf _
              _ = lam ^ (N + 1) * M := by rw [pow_succ', mul_assoc]
  have hPowEqFieldSimp : ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (η - r) < γ ∧ w (D η - D r) < γ := by
    intro γ hγ
    obtain ⟨N, hN⟩ := lamStrictBound_2 hAlgebraMapNeZero hlg (max M 1) hγ
    obtain ⟨hxL, -, he, hf⟩ := hitImpl N
    have hb : lam ^ N ≤ lam ^ N * max M 1 := le_mul_of_one_le_right' (le_max_right _ _)
    refine ⟨_, hxL, ?_, ?_⟩
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt
        (he.trans ((pow_le_pow_right_of_le_one' hl1Impl.le (Nat.le_succ N)).trans hb)) hN
    · rw [w.map_sub_swap]
      exact lt_of_le_of_lt (hf.trans (mul_le_mul_right (le_max_left _ _) _)) hN
  let S : Subalgebra (PadicAlgCl p) F :=
    { carrier := {h | ∀ γ : Γ, γ ≠ 0 → ∃ r ∈ L, w (h - r) < γ ∧ w (D h - D r) < γ}
      mul_mem' := fun {a b} ha hb => mulStrictBound_27 w D L ha hb
      one_mem' := fun γ hγ => ⟨1, L.one_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩, add_mem' := fun {a b} ha hb γ hγ => by
        obtain ⟨r1, hr1, e1, f1⟩ := ha γ hγ
        obtain ⟨r2, hr2Impl, e2, f2⟩ := hb γ hγ
        refine ⟨r1 + r2, L.add_mem hr1 hr2Impl, ?_, ?_⟩
        · rw [show a + b - (r1 + r2) = (a - r1) + (b - r2) by ring]
          exact w.map_add_lt e1 e2
        · rw [map_add D, map_add D,
            show D a + D b - (D r1 + D r2) = (D a - D r1) + (D b - D r2) by ring]
          exact w.map_add_lt f1 f2
      zero_mem' := fun γ hγ => ⟨0, L.zero_mem, by simpa using zero_lt_iff.mpr hγ,
        by simpa using zero_lt_iff.mpr hγ⟩
      algebraMap_mem' := fun t γ hγ => ⟨algebraMap _ F t, L.algebraMap_mem t,
        by simpa using zero_lt_iff.mpr hγ, by simpa using zero_lt_iff.mpr hγ⟩ }
  have hallImpl : ∀ h ∈ Algebra.adjoin (PadicAlgCl p) ({z, η} : Set F),
      w (D h * algebraMap _ F ρ) ≤ w h * w (D z) := by
    intro h hh
    have hS : h ∈ S := Algebra.adjoin_le (S := S) (by
      rintro x (rfl | rfl)
      · exact fun γ hγ => ⟨x, hIntermediateFieldMembership, by simpa using zero_lt_iff.mpr hγ,
          by simpa using zero_lt_iff.mpr hγ⟩
      · exact hPowEqFieldSimp) hh
    exact mulBoundInProof_308 w D L _ _ (algebraMapLeMul_2 hρ hw D) hS
  have hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) ({z, η} : Set F) := by
    rw [hE.gen]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hg
  exact mulBoundInProof_453 D _ _ (hallImpl r hr) (hallImpl s hs)

def mvPolynomialAeval_64 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (PadicAlgCl p) R]
    (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) (x y : R) : R[X] :=
  X - MvPolynomial.aeval ![C x, C y, X] Φ


theorem sumLtOne_12 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h j (Finset.mem_insert_self _ _)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)
end ackBoundThin
end Arithmetic.PadicValuationGraphs
end
end
