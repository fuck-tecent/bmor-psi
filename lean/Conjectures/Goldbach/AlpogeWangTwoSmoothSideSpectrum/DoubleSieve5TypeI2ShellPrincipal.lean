import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierPrincipal
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMasks
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMoments
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSBudget
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxContinuous
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxSide
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5Perron

private alias wangPackAddLeAdd := add_le_add

/- DoubleSieve5TypeI2ShellPrincipal -/
section SourceDoubleSieve5TypeI2ShellPrincipal

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellPrincipal to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan DoubleSieve5LocalFourier
open scoped Classical

noncomputable section

theorem q_le_X {X q : ℕ} (hX : 1 ≤ X) (hq : q ≤ Q X) : q ≤ X := by
  apply hq.trans
  apply Nat.floor_le_of_le
  exact Real.sqrt_le_self_iff.mpr (Or.inr (by unfold x; exact_mod_cast hX))

/-- The reduced principal denominator pays for an entire factor of the original modulus. -/
theorem principal_denominator {q D d : ℕ} [NeZero q] (hd : 1 ≤ d) (hD : 0 < D) :
    let h := q / q.gcd D
    (q : ℝ) ≤ (D : ℝ) * d * (h.totient : ℝ) ^ 2 * (h.divisors.card : ℝ) := by
  let g := q.gcd D
  let h := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos q)
  have hgq : g ∣ q := Nat.gcd_dvd_left q D
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hgq) hg
  have hq : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast (Nat.mul_div_cancel_left' hgq).symm
  have hgd : (g : ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD (Nat.gcd_dvd_right q D)
  have hφ : 1 ≤ (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hφτ : (h : ℝ) ≤ (h.totient : ℝ) * (h.divisors.card : ℝ) := by
    rw [mul_comm]
    exact_mod_cast Linnik4Model.le_card_divisors_mul_totient h hh
  change (q : ℝ) ≤ (D : ℝ) * d * (h.totient : ℝ) ^ 2 * (h.divisors.card : ℝ)
  calc
    _ = (g : ℝ) * h := hq
    _ ≤ (D : ℝ) * ((h.totient : ℝ) * (h.divisors.card : ℝ)) :=
      mul_le_mul hgd hφτ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
      have hs : (h.totient : ℝ) ≤ (h.totient : ℝ) ^ (2 : ℕ) := by nlinarith
      rw [mul_assoc (D : ℝ) d, ← mul_assoc (D : ℝ) (h.totient : ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (calc
          (h.totient : ℝ) ≤ (h.totient : ℝ) ^ (2 : ℕ) := hs
          _ ≤ (d : ℝ) * (h.totient : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hd')
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

def activeTriples (b : TwoSmoothBox) (q : ℕ) : Finset DivisorTriple :=
  (divisorTriples q).filter fun d =>
    (d.1 : ℝ) ≤ 2 * b.short ∧ (d.2.1 : ℝ) ≤ 2 * b.left ∧ (d.2.2 : ℝ) ≤ 2 * b.right

/-- The centered principal term on one exact stratum, with its harmonic factor exposed. -/
theorem principal_stratum_le (H : DirichletLZerosOnLine) (K ε : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hε : 0 < ε)
    (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q] (d : DivisorTriple),
        b ∈ family X → FixedBox X b K → q ≤ Q X → d ∈ activeTriples b q →
        (q : ℝ) * (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q), ‖principalError X q b d β‖ ^ 2) ≤
          C * (Real.sqrt (x X) * b.short / q) * x X ^ ε := by
  obtain ⟨C, hC, X₁, hX₁, h₁⟩ := ds5_principal_estimates H K (ε / 2) family hK (by positivity) hf
  obtain ⟨X₂, _, h₂⟩ := sr_divisor_budget_of (ε / 2) (by positivity)
  refine ⟨2 * C, by positivity, max X₁ X₂, by omega, ?_⟩
  intro X hX b q _ d hb hfix hq hd
  obtain ⟨hd, h₀, hd₁, hd₂⟩ := mem_filter.mp hd
  have hdiv := mem_divisorTriples.mp hd
  have hMain := (h₁ X (by omega) b q d hb hfix hq hdiv h₀ hd₁ hd₂).1
  let D := tripleProduct d
  let h := q / q.gcd D
  have hqp := NeZero.pos q
  have hdp : 0 < d.1 := Nat.pos_of_dvd_of_pos hdiv.1 hqp
  have hD : 0 < D := Nat.mul_pos
    (Nat.mul_pos hdp (Nat.pos_of_dvd_of_pos hdiv.2.1 hqp)) (Nat.pos_of_dvd_of_pos hdiv.2.2 hqp)
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hqp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hqp)
  have hhX : h ≤ 4 * X := (Nat.div_le_self _ _).trans <|
    (q_le_X (by omega) hq).trans (by omega)
  have hτ := h₂ X (by omega) h hh hhX
  have hx : 0 < x X := by unfold x; exact_mod_cast (show 0 < X by omega)
  have hφ : 0 < (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hden : (q : ℝ) ≤ D * (d.1 : ℝ) * (h.totient : ℝ) ^ 2 * x X ^ (ε / 2) :=
    (principal_denominator hdp hD).trans
      (mul_le_mul_of_nonneg_left hτ (by positivity))
  have hs := Real.sqrt_pos.mpr hx
  have hdR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hd₀ : 0 < (d.1 : ℝ) := by exact_mod_cast hdp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqp
  have hinv : 1 / ((D : ℝ) * (d.1 : ℝ) * (h.totient : ℝ) ^ 2) ≤ x X ^ (ε / 2) / q :=
    (div_le_div_iff₀ (by positivity) hqR).2 (by rw [one_mul]; simpa [mul_comm] using hden)
  have hrew :
      C * q * deltaQ X q * (x X / D) * (b.short / d.1) /
        (h.totient : ℝ) ^ 2 * x X ^ (ε / 2) =
      (2 * C * (Real.sqrt (x X) * b.short) * x X ^ (ε / 2)) *
        (1 / ((D : ℝ) * (d.1 : ℝ) * (h.totient : ℝ) ^ 2)) := by
    unfold deltaQ
    field_simp [ne_of_gt hs, ne_of_gt hdR, ne_of_gt hd₀, ne_of_gt hqR, ne_of_gt hφ]
    rw [Real.sq_sqrt hx.le]
  have hshort : 0 ≤ b.short := zero_le_one.trans hfix.1
  calc
    _ ≤ C * q * deltaQ X q * (x X / D) * (b.short / d.1) /
        (h.totient : ℝ) ^ 2 * x X ^ (ε / 2) := hMain
    _ = _ := hrew
    _ ≤ (2 * C * (Real.sqrt (x X) * b.short) * x X ^ (ε / 2)) * (x X ^ (ε / 2) / q) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by
      rw [show ε = ε / 2 + ε / 2 by ring, Real.rpow_add hx]
      ring

theorem continuous_principalError {X q : ℕ} {b : TwoSmoothBox} {K : ℝ}
    (d : DivisorTriple) (hfix : FixedBox X b K) :
    Continuous (principalError X q b d) := by
  obtain ⟨_, hv, hw, _, _, _, ⟨l₁, r₁, h₁⟩, ⟨l₂, r₂, h₂⟩, l, r, hl, hr, hcut⟩ := hfix
  have hx : 0 ≤ x X := by unfold x; positivity
  have hsub : b.productCut ⊆ Set.Icc (x X / 16) (4 * x X) := by
    rw [hcut]
    intro x hx'
    exact ⟨by linarith only [hx, hl, hx'.1], by linarith only [hx, hr, hx'.2]⟩
  obtain ⟨μ, g, _, hg, _, hrep, _⟩ := centeredPrincipal_measure X q b d
    (zero_lt_one.trans_le hv) (zero_lt_one.trans_le hw) (h₁ ▸ measurableSet_Ioc)
    (h₂ ▸ measurableSet_Ioc) (hcut ▸ measurableSet_Ioc) hsub
  have he : Continuous e := by unfold e; fun_prop
  have hcont : Continuous fun β => ∫ y, g y * e (β * y) ∂μ := by
    refine continuous_of_dominated (bound := fun y => ‖g y‖) ?_ ?_ hg.norm ?_
    · intro β
      exact hg.aestronglyMeasurable.mul
        (he.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · intro β
      exact Filter.Eventually.of_forall fun y => by simp [ModelMajor.norm_e]
    · exact Filter.Eventually.of_forall fun y =>
        continuous_const.mul (he.comp (continuous_id.mul continuous_const))
  have hrepr (β : ℝ) :
      principalError X q b d β =
        ((srMu (q / q.gcd (tripleProduct d)) / (Nat.totient (q / q.gcd (tripleProduct d)) : ℝ) : ℝ) : ℂ) *
          ∫ y, g y * e (β * y) ∂μ := by
    have hm : Measurable (fun y : ℝ => e (β * y)) :=
      (he.comp (continuous_const.mul continuous_id)).measurable
    rw [principalError_test, hrep (fun y => e (β * y)) hm (fun _ => (ModelMajor.norm_e _).le)]
    rfl
  rw [funext hrepr]
  exact continuous_const.mul hcont

/-- The all-centered principal error is summed over the full arcs before selecting a spectrum. -/
theorem principal_centered_sum_le (H : DirichletLZerosOnLine) (K ε : ℝ)
    (family : ℕ → Set TwoSmoothBox) (hK : 1 ≤ K) (hε : 0 < ε)
    (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox), b ∈ family X → FixedBox X b K →
        (∑ q ∈ Icc 1 (Q X), (q : ℝ) * (∫ β in Set.Icc (-deltaQ X q) (deltaQ X q),
          ‖∑ d ∈ activeTriples b q, principalError X q b d β‖ ^ 2)) ≤
          C * Real.sqrt (x X) * b.short * x X ^ ε := by
  obtain ⟨C, hC, X₁, hX₁, h₁⟩ := principal_stratum_le H K (ε / 4) family hK (by positivity) hf
  obtain ⟨X₂, _, h₂⟩ := sr_divisor_budget_of (ε / 12) (by positivity)
  obtain ⟨X₃, _, h₃⟩ := ps_log_budget_of 1 (ε / 4) 1 (by positivity)
  refine ⟨C, hC, max X₁ (max X₂ X₃), by omega, fun X hX b hb hfix => ?_⟩
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hp := zero_lt_one.trans_le hx
  have hshort : 0 ≤ b.short := zero_le_one.trans hfix.1
  let J (q : ℕ) := Set.Icc (-deltaQ X q) (deltaQ X q)
  let E (q : ℕ) (β : ℝ) := ∑ d ∈ activeTriples b q, principalError X q b d β
  have hQ : (∑ q ∈ Icc 1 (Q X), (q : ℝ)⁻¹) ≤ L X := by
    have he : (harmonic (Q X) : ℝ) = ∑ q ∈ Icc 1 (Q X), (q : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [← he]
    have hs := Real.one_le_sqrt.mpr hx
    have hle := harmonic_floor_le_one_add_log (Real.sqrt (x X)) hs
    refine hle.trans ?_
    unfold L
    have hh : Real.sqrt (x X) ≤ 2 * x X := by
      have h := Real.sqrt_le_self_iff.mpr (Or.inr hx)
      linarith only [h, hx]
    exact add_le_add (le_refl _) (Real.log_le_log (by positivity) hh)
  have hτ (q : ℕ) (hq : q ∈ Icc 1 (Q X)) :
      ((activeTriples b q).card : ℝ) ≤ x X ^ (ε / 4) := calc
    _ ≤ ((divisorTriples q).card : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    _ = (q.divisors.card : ℝ) ^ 3 := by rw [card_divisorTriples, Nat.cast_pow]
    _ ≤ (x X ^ (ε / 12)) ^ (3 : ℕ) := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact h₂ X (by omega) q (mem_Icc.mp hq).1 <|
        (q_le_X (by omega) (mem_Icc.mp hq).2).trans (by omega)
    _ = _ := by rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  have hbound (q : ℕ) (hq : q ∈ Icc 1 (Q X)) :
      (q : ℝ) * (∫ β in J q, ‖E q β‖ ^ 2) ≤
        (C * Real.sqrt (x X) * b.short * x X ^ (3 * ε / 4)) * (q : ℝ)⁻¹ := by
    have hq' := (mem_Icc.mp hq)
    let : NeZero q := ⟨by omega⟩
    let M := C * (Real.sqrt (x X) * b.short / q) * x X ^ (ε / 4)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let S := activeTriples b q
    have hf₁ (i : DivisorTriple) :
        IntegrableOn (fun β => ‖principalError X q b i β‖ ^ (2 : ℕ)) (J q) :=
      ((continuous_principalError i hfix).norm.pow 2).integrableOn_Icc
    have hfi : IntegrableOn (fun β => ‖E q β‖ ^ (2 : ℕ)) (J q) :=
      ((continuous_finsetSum S (fun i _ => continuous_principalError (q := q) i hfix)).norm.pow 2).integrableOn_Icc
    have hfs : IntegrableOn (fun β => ∑ i ∈ S, ‖principalError X q b i β‖ ^ (2 : ℕ)) (J q) :=
      integrable_finsetSum S (fun i _ => hf₁ i)
    have hcomp : (∫ β in J q, ‖E q β‖ ^ (2 : ℕ)) ≤
        (S.card : ℝ) * ∑ i ∈ S, ∫ β in J q, ‖principalError X q b i β‖ ^ 2 := by
      rw [← integral_finsetSum S fun i _ => hf₁ i, ← integral_const_mul]
      apply integral_mono hfi (hfs.const_mul _)
      intro β
      simpa only [E, S] using norm_sum_sq_le (activeTriples b q)
        (fun i => principalError X q b i β)
    calc
      _ ≤ (q : ℝ) * ((S.card : ℝ) * ∑ i ∈ S, ∫ β in J q, ‖principalError X q b i β‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
      _ = (S.card : ℝ) * ∑ i ∈ S, (q : ℝ) * ∫ β in J q, ‖principalError X q b i β‖ ^ 2 := by
        rw [← mul_sum]; ring
      _ ≤ (S.card : ℝ) * ∑ _i ∈ S, M := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
        exact h₁ X (by omega) b q i hb hfix hq'.2 hi
      _ = (S.card : ℝ) ^ 2 * M := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (x X ^ (ε / 4)) ^ (2 : ℕ) * M := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ q hq) 2) hM
      _ = _ := by
        dsimp [M]
        rw [← Real.rpow_mul_natCast hp.le]
        have he : (x X ^ (ε / 4 * (2 : ℕ))) * x X ^ (ε / 4) = x X ^ (3 * ε / 4) := by
          rw [← Real.rpow_add hp]
          congr 1
          push_cast
          ring
        rw [← he]
        ring
  have hlog : L X ≤ x X ^ (ε / 4) := by simpa using h₃ X (by omega)
  calc
    _ ≤ ∑ q ∈ Icc 1 (Q X), (C * Real.sqrt (x X) * b.short * x X ^ (3 * ε / 4)) * (q : ℝ)⁻¹ := by
      exact sum_le_sum hbound
    _ ≤ (C * Real.sqrt (x X) * b.short * x X ^ (3 * ε / 4)) * x X ^ (ε / 4) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hQ.trans hlog) (by positivity)
    _ = _ := by
      rw [mul_assoc (C * Real.sqrt (x X) * b.short), ← Real.rpow_add hp]
      congr 2
      ring

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellPrincipal

/- DoubleSieve5TypeI2ShellTwists -/
section SourceDoubleSieve5TypeI2ShellTwists

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellTwists to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan DoubleSieve5LocalFourier ModelMajor
open scoped Classical

noncomputable section

private def dividedAtoms (v : ℕ) (l r : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊r⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v)

private theorem mem_dividedAtoms {v u : ℕ} {l r : ℝ} :
    u ∈ dividedAtoms v l r ↔ 1 ≤ u ∧ l < (u : ℝ) ∧ (u : ℝ) ≤ r ∧ u.Coprime v := by
  by_cases hu : u = 0
  · simp [hu, dividedAtoms]
  · simp only [dividedAtoms, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff' hu]
    tauto

private theorem mem_scaledAtoms {d v n : ℕ} (hd : 0 < d) {a b : ℝ} :
    n ∈ (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) ↔
      1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hu₀, ha, hb, hm⟩ := mem_dividedAtoms.mp hu
    rw [div_lt_iff₀ hdR] at ha
    rw [le_div_iff₀ hdR] at hb
    refine ⟨Nat.mul_pos hd hu₀, dvd_mul_right d u, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
  · rintro ⟨hn, ⟨u, rfl⟩, hm, ha, hb⟩
    have hu : 1 ≤ u := by
      by_contra! h
      have he : u = 0 := by omega
      simp [he] at hn
    refine Finset.mem_image.mpr ⟨u, mem_dividedAtoms.mpr ⟨hu, ?_, ?_, ?_⟩, rfl⟩
    · apply (div_lt_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using ha
    · apply (le_div_iff₀ hdR).mpr
      simpa only [Nat.cast_mul, mul_comm (d : ℝ)] using hb
    · simpa only [Nat.mul_div_cancel_left _ hd] using hm

private theorem endpoint_atom_difference (X d v : ℕ) (hX : 3 ≤ X) (D l r : ℝ) (hd : 0 < d)
    (logWeight : Bool) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    let a := max D l
    let b := min (min (2 * D) (x (Y X))) r
    ‖atomicSide X d v D (Set.Ioc l r) logWeight (fun y => χ ((⌊y⌋₊ / d : ℕ) : ZMod q) * DS5Plan.mellin (y / D) t) -
      ∑ u ∈ dividedAtoms v (a / d) (b / d),
        smooth logWeight ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)‖ ≤ 2 * L X := by
  let a := max D l
  let b := min (min (2 * D) (x (Y X))) r
  let A := maskedAtoms X d v D (Set.Ioc l r)
  let B := (dividedAtoms v (a / d) (b / d)).image (fun u => d * u)
  let w (n : ℕ) := smooth logWeight n * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)
  have hb (n : ℕ) : n ∈ B ↔ 1 ≤ n ∧ d ∣ n ∧ (n / d).Coprime v ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b :=
    mem_scaledAtoms hd
  have hA (n : ℕ) : n ∈ A ↔
      1 ≤ n ∧ n ≤ Y X ∧ D ≤ (n : ℝ) ∧ (n : ℝ) < 2 * D ∧
        l < (n : ℝ) ∧ (n : ℝ) ≤ r ∧ d ∣ n ∧ (n / d).Coprime v := by
    simp only [A, maskedAtoms, dyad, Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc]
    tauto
  have hAb (n : ℕ) (hn : n ∈ A \ B) : (n : ℝ) = D := by
    obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnY, hnD, hn2D, hnl, hnr, hnd, hnv⟩ := (hA n).mp hnA
    apply le_antisymm _ hnD
    by_contra! H
    apply hnB
    exact (hb n).mpr ⟨hn₀, hnd, hnv, max_lt H hnl,
      le_min (le_min hn2D.le (by unfold x; exact_mod_cast hnY)) hnr⟩
  have hBa (n : ℕ) (hn : n ∈ B \ A) : (n : ℝ) = 2 * D := by
    obtain ⟨hnB, hnA⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₀, hnd, hnv, hna, hnb⟩ := (hb n).mp hnB
    have h2D := hnb.trans ((min_le_left _ _).trans (min_le_left _ _))
    apply le_antisymm h2D
    by_contra! H
    apply hnA
    have hnY := hnb.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (hA n).mpr ⟨hn₀, by unfold x at hnY; exact_mod_cast hnY,
      (le_max_left _ _).trans hna.le, H, lt_of_le_of_lt (le_max_right _ _) hna, hnb.trans (min_le_right _ _),
      hnd, hnv⟩
  have hAcard : (A \ B).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hAb n hn).trans (hAb m hm).symm)
  have hBcard : (B \ A).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun {n m} hn hm => by exact_mod_cast (hBa n hn).trans (hBa m hm).symm)
  have hnorm (n : ℕ) (hn₀ : 1 ≤ n) (hnY : (n : ℝ) ≤ x (Y X)) : ‖w n‖ ≤ L X := by
    simp only [w, norm_mul, DS5Plan.mellin, ModelMajor.norm_e, mul_one]
    exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
      (by simpa only [mul_one] using smooth_weight_le X logWeight (by exact_mod_cast hn₀) hnY)
  have hsum (S : Finset ℕ) (hc : S.card ≤ 1) (hS : ∀ n ∈ S, ‖w n‖ ≤ L X) :
      ‖∑ n ∈ S, w n‖ ≤ L X := by
    calc
      _ ≤ ∑ n ∈ S, ‖w n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, L X := Finset.sum_le_sum hS
      _ = (S.card : ℝ) * L X := by simp
      _ ≤ 1 * L X := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (zero_le_one.trans (smooth_height_le_log X hX))
      _ = _ := one_mul _
  have hA₁ := hsum _ hAcard (fun n hn => by
    have hnA := (hA n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnA.1 (by unfold x; exact_mod_cast hnA.2.1))
  have hB₁ := hsum _ hBcard (fun n hn => by
    have hnB := (hb n).mp (Finset.mem_sdiff.mp hn).1
    exact hnorm n hnB.1 (hnB.2.2.2.2.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hBsum : (∑ n ∈ B, w n) = ∑ u ∈ dividedAtoms v (a / d) (b / d),
      smooth logWeight ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t) := by
    rw [show B = (dividedAtoms v (a / d) (b / d)).image (fun u => d * u) from rfl, sum_image]
    · apply Finset.sum_congr rfl
      intro u _
      simp only [w, Nat.mul_div_cancel_left _ hd, Nat.cast_mul, div_div_eq_mul_div, mul_comm (d : ℝ)]
    · exact (mul_right_injective₀ hd.ne').injOn
  simp only [atomicSide, Nat.floor_natCast]
  change ‖(∑ n ∈ A, w n) -
    ∑ u ∈ dividedAtoms v (a / d) (b / d), smooth logWeight ((d : ℝ) * u) *
      (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)‖ ≤ _
  rw [← hBsum, ← Finset.sum_sdiff_sub_sum_sdiff]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The nonprincipal GRH estimate with the exact original-unit dyad conventions.
Either endpoint adjustment can cost at most one atom. -/
theorem smooth_atomic_twist (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q d v : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (D l r : ℝ) (withLog : Bool) (t : ℝ),
      3 ≤ X → χ ≠ 1 → (q : ℝ) ≤ x X ^ (4 : ℕ) →
      1 ≤ d → 1 ≤ v → (d : ℝ) ≤ x X ^ (4 : ℕ) → (v : ℝ) ≤ x X ^ (4 : ℕ) →
      1 ≤ D → (d : ℝ) ≤ 2 * D → |t| ≤ x X ^ (4 : ℕ) →
      ‖∑ n ∈ maskedAtoms X d v D (Set.Ioc l r),
        smooth withLog n * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)‖ ≤
        C * Real.sqrt (D / d) * x X ^ ε := by
  obtain ⟨C, hC, hc⟩ := ds5_smooth_twist H ε 4 hε (by norm_num)
  obtain ⟨C₁, hC₁, hL⟩ := height_subpower ε hε
  refine ⟨C + 4 * C₁, by positivity,
    fun X q d v _ χ D l r withLog t hX hχ hq hd hv hdX hvX hD hdD ht => ?_⟩
  have hx : 0 ≤ x X := by unfold x; positivity
  let l' := max D l
  let r' := min (min (2 * D) (x (Y X))) r
  have hd₀ : 0 < d := hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd₀
  have hD' : 1 / 2 ≤ D / (d : ℝ) := (le_div_iff₀ hd').mpr (by linarith)
  have hs : 1 / 2 ≤ Real.sqrt (D / (d : ℝ)) := by
    have HH : (1 / 2 : ℝ) ^ 2 ≤ D / (d : ℝ) := by linarith
    simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))] using Real.sqrt_le_sqrt HH
  have hdiff := endpoint_atom_difference X d v hX D l r hd₀ withLog χ t
  simp only [atomicSide, Nat.floor_natCast] at hdiff
  let U := ∑ u ∈ dividedAtoms v (l' / d) (r' / d),
    smooth withLog ((d : ℝ) * u) * (χ (u : ZMod q) * DS5Plan.mellin ((u : ℝ) / (D / d)) t)
  let F := ∑ n ∈ maskedAtoms X d v D (Set.Ioc l r),
    smooth withLog (n : ℝ) * (χ ((n / d : ℕ) : ZMod q) * DS5Plan.mellin ((n : ℝ) / D) t)
  have hU : ‖U‖ ≤ C * Real.sqrt (D / d) * x X ^ ε := by
    by_cases hlr : l' ≤ r'
    · have hX' : 3 ≤ x X := by unfold x; exact_mod_cast hX
      have he : 2 * x X ≤ x X ^ (4 : ℕ) := calc
        _ ≤ (x X) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
      have hll : D / (d : ℝ) ≤ l' / (d : ℝ) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hd'.le
      have hrr : r' / (d : ℝ) ≤ 2 * (D / (d : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hd'.le
      have hr' : r' / (d : ℝ) ≤ x X ^ (4 : ℕ) := calc
        _ ≤ r' := div_le_self (by dsimp [l'] at hlr; linarith [le_max_left D l]) (by exact_mod_cast hd)
        _ ≤ x (Y X) := (min_le_left _ _).trans (min_le_right _ _)
        _ = 2 * x X := by simp [x, Y]
        _ ≤ _ := he
      have hLr := div_le_div_of_nonneg_right hlr hd'.le
      have hn := hc X q v d χ withLog (D / d) (l' / d) (r' / d) t hX
        (by simpa [Real.rpow_ofNat] using hq) hv (by simpa [Real.rpow_ofNat] using hvX) hd
        (by simpa [Real.rpow_ofNat] using hdX) hD' hll hLr hrr
        (by simpa [Real.rpow_ofNat] using hr') (by simpa [Real.rpow_ofNat] using ht)
      simpa only [U, dividedAtoms, ite_eq_right hχ, sub_zero, mul_assoc, smooth, DS5Plan.mellin] using hn
    · have hEmpty : dividedAtoms v (l' / d) (r' / d) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hu' := mem_dividedAtoms.mp hu
        exact hlr ((div_le_div_iff_of_pos_right hd').mp (hu'.2.1.le.trans hu'.2.2.1))
      simp only [U, hEmpty, Finset.sum_empty, norm_zero]
      positivity
  have hE : 2 * L X ≤ (4 * C₁) * Real.sqrt (D / d) * x X ^ ε := by
    have HH := mul_le_mul_of_nonneg_right hs (show 0 ≤ x X ^ ε by positivity)
    nlinarith only [hL X hX, mul_le_mul_of_nonneg_left HH (show 0 ≤ 4 * C₁ by positivity)]
  change ‖F‖ ≤ _
  calc
    _ = ‖(F - U) + U‖ := by rw [sub_add_cancel]
    _ ≤ ‖F - U‖ + ‖U‖ := norm_add_le _ _
    _ ≤ (4 * C₁) * Real.sqrt (D / d) * x X ^ ε + C * Real.sqrt (D / d) * x X ^ ε :=
      wangPackAddLeAdd (hdiff.trans hE) hU
    _ = _ := by ring

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellTwists
