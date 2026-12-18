import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Active
import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Windows

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
The unified identity is changed to extract from one factor with arbitrary remaining coefficient c.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

open Finset
noncomputable section

/- The selected factor is u/d. The coefficient c d contains all the other
   variables, their window tests and their earlier-coordinate hit tests. -/
def picked (ε : ℝ) (H K : ℕ) (J' J₀ : Finset ℕ) (n : ℕ) : Prop :=
  smallestK K (B_hit ε H J' n) = J₀

def frozen (ε : ℝ) (H K : ℕ) (J' J₀ : Finset ℕ) (c : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ d ∈ u.divisors, if picked ε H K J' J₀ (u / d)
    then (ArithmeticFunction.moebius (u / d) : ℝ) * c d else 0

def extracted (ε : ℝ) (H K₀ : ℕ) (J J' J₀ : Finset ℕ) (c : ℕ → ℝ) (q : ℕ) : ℝ :=
  let L := Real.log (H : ℝ)
  let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let inInt := fun j p : ℕ =>
    p.Prime ∧ ¬ p ∣ H ∧
      Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
  let pat_q :=
    let S := (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ J₀)
    S.filter (fun j => (S.filter (· < j)).card < J.card) = J
  let D_ram := fun m : ℕ =>
    ∏ j ∈ J₀, ((m.primeFactors.filter (fun p => inInt j p)).card + 1)
  if pat_q then

    ∑ d ∈ q.divisors,
      if smallestK K₀ (J₀ ∪ B_hit ε H J' (q / d)) = J₀ then
        (-1 : ℝ) ^ K₀ * (ArithmeticFunction.moebius (q / d) : ℝ) * c d / (D_ram (q / d) : ℝ)
      else 0
  else 0

set_option maxHeartbeats 4000000 in
lemma sum_tauK_divisors (k u : ℕ) :
    ∑ d ∈ u.divisors, (tauK k d : ℝ) = (tauK (k + 1) u : ℝ) := by
  rw [tauK_succ, Nat.cast_sum]
  exact sum_divisors_comm u fun x _ => (tauK k x : ℝ)

set_option maxHeartbeats 4000000 in
lemma abs_frozen {k : ℕ} (ε : ℝ) (H K : ℕ) (J' J₀ : Finset ℕ) {c : ℕ → ℝ}
    (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (u : ℕ) :
    |frozen ε H K J' J₀ c u| ≤ (tauK (k+1) u : ℝ) := by
  rw [frozen, ← sum_tauK_divisors]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  split
  · rw [abs_mul]
    exact (mul_le_mul (abs_moebius_real_le_one _) (hc d) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp

set_option maxHeartbeats 4000000 in
lemma abs_extracted {k : ℕ} (ε : ℝ) (H K : ℕ) (J J' J₀ : Finset ℕ) {c : ℕ → ℝ}
    (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (q : ℕ) :
    |extracted ε H K J J' J₀ c q| ≤ (tauK (k+1) q : ℝ) := by
  unfold extracted
  dsimp only
  split
  · rw [← sum_tauK_divisors]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    split
    · rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast]
      refine (div_le_self (by positivity) ?_).trans ?_
      · exact_mod_cast (Finset.one_le_prod (fun _ _ => Nat.succ_pos _))
      · exact (mul_le_mul (abs_moebius_real_le_one _) (hc d) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp
  · simp

set_option maxHeartbeats 4000000 in
lemma ramare_window {H K₀ : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hK₀ : 1 ≤ K₀) {J J' J₀ : Finset ℕ}
    (hJ₀ : J₀ ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K₀)
    (hJ₀sub : J₀ ⊆ J') (c : ℕ → ℝ) :
    let L := Real.log (H : ℝ)
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ J₀, inInt j (f j)) ∧ a = ∏ j ∈ J₀, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      frozen ε H K₀ J' J₀ c u =
        ∑ a ∈ u.divisors.filter isActiveProd, extracted ε H K₀ J J' J₀ c (u / a)) ∧
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, extracted ε H K₀ J J' J₀ c (u / a) = 0) := by
  classical
  intro L inInt isActiveProd noActiveSq
  set B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
  let pat_q := fun q : ℕ =>
    let S := (Finset.range B).filter (fun j => hitBlock ε H j q ∨ j ∈ J₀)
    S.filter (fun j => (S.filter (· < j)).card < J.card) = J
  constructor
  · intro u hu1 hpat hnosq
    have hper_a : ∀ a ∈ u.divisors.filter isActiveProd,
        extracted ε H K₀ J J' J₀ c (u / a) =

          ∑ d ∈ (u / a).divisors,
            if picked ε H K₀ J' J₀ (u / d) then
              (ArithmeticFunction.moebius (u / d) : ℝ) * c d /
                (((u / d).divisors.filter isActiveProd).card : ℝ)
            else 0 := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hau, hact⟩
      have hadvd : a ∣ u := (Nat.mem_divisors.mp hau).1
      have hapos : 0 < a := Nat.pos_of_mem_divisors hau
      have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hadvd) hapos
      have haq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
      have hcore := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hq1 hact (haq.symm ▸ hnosq)
      rw [haq] at hcore
      have hpatq : pat_q (u / a) := hcore.2.2.1.mp hpat
      unfold extracted
      dsimp only
      simp only [pat_q, B, L] at hpatq
      simp only [hpatq, ↓reduceIte]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd_q : d ∣ u / a := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have had_dvd : a * d ∣ u := (Nat.dvd_div_iff_mul_dvd hadvd).mp hd_dvd_q
      have hdu : d ∣ u := dvd_trans (dvd_mul_left d a) had_dvd
      have ha_dvd_ud : a ∣ u / d := (Nat.dvd_div_iff_mul_dvd hdu).mpr (by rwa [mul_comm])
      have hdiv_comm : (u / a) / d = (u / d) / a := by
        rw [Nat.div_div_eq_div_mul, mul_comm a d, ← Nat.div_div_eq_div_mul]
      have hm1 : 1 ≤ (u / d) / a := Nat.div_pos (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hu1 hdu) hdpos) ha_dvd_ud) hapos
      have ham_eq : a * ((u / d) / a) = u / d := Nat.mul_div_cancel' ha_dvd_ud
      have hB_eq : J₀ ∪ B_hit ε H J' ((u / a) / d) = B_hit ε H J' (u / d) := by
        rw [hdiv_comm, ← B_hit_mul_activeProd hH hε0 hε1 hK₀ hJ₀ hJ₀sub hact, ham_eq]
      have hnosq_ud : noActiveSq (u / d) := fun p hp hpgt hp2 => hnosq p hp hpgt (dvd_trans hp2 (Nat.div_dvd_of_dvd hdu))
      have hcore_ud := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hm1 hact (ham_eq.symm ▸ hnosq_ud)
      rw [ham_eq] at hcore_ud
      have hD_eq : ((u / d).divisors.filter isActiveProd).card =
          ∏ j ∈ J₀, ((((u / a) / d).primeFactors.filter (fun p => inInt j p)).card + 1) := by
        rw [hdiv_comm]; exact hcore_ud.2.1

      have hmu_eq : (-1 : ℝ) ^ K₀ * (ArithmeticFunction.moebius (u / a / d) : ℝ) =
          (ArithmeticFunction.moebius (u / d) : ℝ) := by
        rw [hdiv_comm]
        exact hcore_ud.2.2.2.symm
      rw [hB_eq, ← hD_eq, hmu_eq]
      unfold picked
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hper_a]
    unfold frozen
    let g_d : ℕ → ℝ := fun d =>
      if picked ε H K₀ J' J₀ (u / d) then
        (ArithmeticFunction.moebius (u / d) : ℝ) * c d /
          (((u / d).divisors.filter isActiveProd).card : ℝ)
      else 0
    have hswap :
        ∑ a ∈ u.divisors.filter isActiveProd, ∑ d ∈ (u / a).divisors, g_d d =
        ∑ d ∈ u.divisors, ∑ _a ∈ (u / d).divisors.filter isActiveProd, g_d d := by
      let Pairs := (u.divisors.filter isActiveProd ×ˢ u.divisors).filter (fun p => p.1 * p.2 ∣ u)
      have hL : ∑ a ∈ u.divisors.filter isActiveProd, ∑ d ∈ (u / a).divisors, g_d d =
          ∑ p ∈ Pairs, g_d p.2 := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hadvd : a ∣ u := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
        have hsub : (u / a).divisors = u.divisors.filter (fun d => a * d ∣ u) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter]
          constructor
          · rintro ⟨hdq, _⟩
            have had : a * d ∣ u := (Nat.dvd_div_iff_mul_dvd hadvd).mp hdq
            exact ⟨⟨dvd_trans (dvd_mul_left d a) had, by omega⟩, had⟩
          · rintro ⟨⟨_, _⟩, had⟩
            have hqne : u / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hu1 hadvd) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1)).ne'
            exact ⟨(Nat.dvd_div_iff_mul_dvd hadvd).mpr had, hqne⟩
        rw [hsub, Finset.sum_filter]
      have hR : ∑ d ∈ u.divisors, ∑ _a ∈ (u / d).divisors.filter isActiveProd, g_d d =
          ∑ p ∈ Pairs, g_d p.2 := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdu : d ∣ u := (Nat.mem_divisors.mp hd).1
        have hsub : (u / d).divisors.filter isActiveProd =
            (u.divisors.filter isActiveProd).filter (fun a => a * d ∣ u) := by
          ext a
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨haud, _⟩, hact⟩
            have had : a * d ∣ u := by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hdu).mp haud
            exact ⟨⟨⟨dvd_trans (dvd_mul_right a d) had, by omega⟩, hact⟩, had⟩
          · rintro ⟨⟨⟨_, _⟩, hact⟩, had⟩
            have hudne : u / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hu1 hdu) (Nat.pos_of_mem_divisors hd)).ne'
            exact ⟨⟨(Nat.dvd_div_iff_mul_dvd hdu).mpr (by rwa [mul_comm]), hudne⟩, hact⟩
        rw [hsub, Finset.sum_filter]
      rw [hL, hR]
    rw [hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [g_d]

    by_cases hc : picked ε H K₀ J' J₀ (u / d)
    · simp only [hc, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have hud1 : 1 ≤ u / d := Nat.div_pos (Nat.le_of_dvd hu1 (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)
      have hcard_pos : 0 < ((u / d).divisors.filter isActiveProd).card := by
        rw [activeProd_div_card_eq_prod (ε := ε) hH J₀ hud1]
        refine Finset.prod_pos fun j hj => ?_
        have hjB : j ∈ B_hit ε H J' (u / d) :=
          smallestK_subset K₀ (B_hit ε H J' (u / d)) ((show smallestK K₀ (B_hit ε H J' (u / d)) = J₀ from hc).symm ▸ hj)
        rcases (Finset.mem_filter.mp hjB).2 with ⟨p, hpr, hpH, hlo, hhi, hpud⟩
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpud, by omega⟩, ⟨hpr, hpH, hlo, hhi⟩⟩⟩
      have hne : (((u / d).divisors.filter isActiveProd).card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
      field_simp
    · simp only [hc, ↓reduceIte, Finset.sum_const_zero]
  · intro u hu1 hnotpat hnosq a ha
    rcases Finset.mem_filter.mp ha with ⟨hau, hact⟩
    have hadvd : a ∣ u := (Nat.mem_divisors.mp hau).1
    have hapos : 0 < a := Nat.pos_of_mem_divisors hau
    have hq1 : 1 ≤ u / a := Nat.div_pos (Nat.le_of_dvd hu1 hadvd) hapos
    have haq : a * (u / a) = u := Nat.mul_div_cancel' hadvd
    have hcore := ramare_active_core (J := J) hH hε0 hε1 hK₀ hJ₀ hq1 hact (haq.symm ▸ hnosq)
    rw [haq] at hcore
    have hnotq : ¬ pat_q (u / a) := fun hq => hnotpat (hcore.2.2.1.mpr hq)
    unfold extracted
    dsimp only
    simp only [pat_q, B, L] at hnotq
    simp only [hnotq, ↓reduceIte]

end

end ShiftedPrimeWindow
