import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs

open Finset BigOperators MeasureTheory

namespace IwaniecLaborde

noncomputable section

/-! ### 1. Continuous Buchstab sifting weight (Iwaniec-Laborde 1981, Eq. (3)) -/

def labordeTerm1 (f : ℝ → ℝ) (Nmax : ℕ) (D a b c : ℝ) : ℝ :=
  (c - b) * ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ D ^ (1 / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (b / a)),
    siftSum f Nmax p ⌈D ^ (1 / a)⌉₊

def labordeTerm2 (f : ℝ → ℝ) (Nmax : ℕ) (D a b : ℝ) : ℝ :=
  a * ∫ s in (1 / a)..((b + 1) / (2 * a)),
    ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / a - s)),
      siftSum f Nmax p ⌈D ^ s⌉₊

def labordeTerm3 (f : ℝ → ℝ) (Nmax : ℕ) (D a b : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ D ^ (1 / a) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / (2 * a))),
    (b + 1 - 2 * a * Real.log (p : ℝ) / Real.log D) * siftSum f Nmax p p

def labordeTerm4Low (f : ℝ → ℝ) (Nmax : ℕ) (D a b c yCut : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < yCut),
    (c - a * Real.log (p : ℝ) / Real.log D) * siftSum f Nmax p ⌈D ^ (1 / a)⌉₊

def labordeTerm4High (f : ℝ → ℝ) (Nmax : ℕ) (D a c yCut : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ yCut ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a)),
    (c - a * Real.log (p : ℝ) / Real.log D) * siftSum f Nmax p ⌈D ^ (1 / a)⌉₊

def labordeW1 (f : ℝ → ℝ) (Nmax : ℕ) (D a b c yCut : ℝ) : ℝ :=
  siftSum f Nmax 1 ⌈D ^ (1 / a)⌉₊ -
    (1 / (2 * c - b - 1)) * (labordeTerm1 f Nmax D a b c + labordeTerm2 f Nmax D a b +
      labordeTerm3 f Nmax D a b + labordeTerm4Low f Nmax D a b c yCut)

def labordeW2 (f : ℝ → ℝ) (Nmax : ℕ) (D a b c yCut : ℝ) : ℝ :=
  (1 / (2 * c - b - 1)) * labordeTerm4High f Nmax D a c yCut

lemma labordeTerm4High_eq_selberg_form (f : ℝ → ℝ) (Nmax : ℕ) {D a c yCut : ℝ}
    (hD : 1 < D) (hc : 0 < c) :
    labordeTerm4High f Nmax D a c yCut =
      ∑ p ∈ (Finset.Icc 1 Nmax).filter (fun p : ℕ => p.Prime ∧ yCut ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a)),
        (c * (1 - Real.log (p : ℝ) / Real.log (D ^ (c / a)))) * siftSum f Nmax p ⌈D ^ (1 / a)⌉₊ := by
  unfold labordeTerm4High
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hDpos : 0 < D := by linarith
  have hlogD : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  rw [Real.log_rpow hDpos (c / a)]
  field_simp [hc.ne', hlogD]

/-! ### 2. Elementary helpers on primorials, logs, and indicator integrals -/

private lemma coprime_primorial_anti {m z₁ z₂ : ℕ} (h : z₁ ≤ z₂)
    (hc : Nat.Coprime m (primorial z₂)) : Nat.Coprime m (primorial z₁) := by
  rw [coprime_primorial_iff] at hc ⊢
  intro p hp hpm
  exact le_trans h (hc p hp hpm)

private lemma coprime_primorial_iff_le_minFac {m z : ℕ} (hm : 2 ≤ m) :
    Nat.Coprime m (primorial z) ↔ z ≤ m.minFac := by
  rw [coprime_primorial_iff]
  have hm1 : m ≠ 1 := by omega
  constructor
  · intro h
    exact h m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
  · intro h p hp hpm
    exact le_trans h (Nat.minFac_le_of_dvd hp.two_le hpm)

private lemma rpow_le_iff_le_log_div {D s y : ℝ} (hD : 1 < D) (hy : 0 < y) :
    D ^ s ≤ y ↔ s ≤ Real.log y / Real.log D := by
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  rw [le_div_iff₀ hlogD, ← Real.log_rpow hDpos s]
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hDpos s) hy).symm

private lemma le_rpow_iff_log_div_le {D s y : ℝ} (hD : 1 < D) (hy : 0 < y) :
    y ≤ D ^ s ↔ Real.log y / Real.log D ≤ s := by
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  rw [div_le_iff₀ hlogD, ← Real.log_rpow hDpos s]
  exact (Real.log_le_log_iff hy (Real.rpow_pos_of_pos hDpos s)).symm

private lemma lt_rpow_iff_log_div_lt {D s y : ℝ} (hD : 1 < D) (hy : 0 < y) :
    y < D ^ s ↔ Real.log y / Real.log D < s := by
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  rw [div_lt_iff₀ hlogD, ← Real.log_rpow hDpos s]
  exact (Real.log_lt_log_iff hy (Real.rpow_pos_of_pos hDpos s)).symm

private lemma rpow_div_le_iff {D a r y : ℝ} (hD : 1 < D) (ha : 0 < a) (hy : 0 < y) :
    D ^ (r / a) ≤ y ↔ r ≤ a * Real.log y / Real.log D := by
  rw [rpow_le_iff_le_log_div hD hy, div_le_iff₀ ha]
  constructor <;> intro h <;> linarith [show Real.log y / Real.log D * a = a * Real.log y / Real.log D by ring]

private lemma le_rpow_div_iff {D a r y : ℝ} (hD : 1 < D) (ha : 0 < a) (hy : 0 < y) :
    y ≤ D ^ (r / a) ↔ a * Real.log y / Real.log D ≤ r := by
  rw [le_rpow_iff_log_div_le hD hy, le_div_iff₀ ha]
  constructor <;> intro h <;> linarith [show Real.log y / Real.log D * a = a * Real.log y / Real.log D by ring]

private lemma lt_rpow_div_iff {D a r y : ℝ} (hD : 1 < D) (ha : 0 < a) (hy : 0 < y) :
    y < D ^ (r / a) ↔ a * Real.log y / Real.log D < r := by
  rw [lt_rpow_iff_log_div_lt hD hy, lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith [show Real.log y / Real.log D * a = a * Real.log y / Real.log D by ring]

private lemma integrableOn_Ioc_ite_le (a₀ b₀ B : ℝ) :
    IntegrableOn (fun s : ℝ => if s ≤ B then (1 : ℝ) else 0) (Set.Ioc a₀ b₀) volume := by
  have heq : (fun s : ℝ => if s ≤ B then (1 : ℝ) else 0) =
      Set.indicator (Set.Iic B) (fun _ : ℝ => (1 : ℝ)) := by
    ext s; simp [Set.indicator, Set.mem_Iic]
  rw [heq]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic

private lemma intervalIntegral_ite_le {a₀ b₀ B : ℝ} (hab : a₀ ≤ b₀) :
    (∫ s in a₀..b₀, if s ≤ B then (1 : ℝ) else 0) = max 0 (min b₀ B - a₀) := by
  have heq : (fun s : ℝ => if s ≤ B then (1 : ℝ) else 0) =
      Set.indicator (Set.Iic B) (fun _ : ℝ => (1 : ℝ)) := by
    ext s; simp [Set.indicator, Set.mem_Iic]
  rw [heq, intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Iic,
    Set.Ioc_inter_Iic, setIntegral_const, smul_eq_mul, mul_one]
  by_cases h : a₀ ≤ min b₀ B
  · rw [Real.volume_real_Ioc_of_le h, max_eq_right (sub_nonneg.mpr h)]
  · push Not at h
    rw [Set.Ioc_eq_empty (not_lt.mpr h.le), measureReal_empty, max_eq_left (by linarith)]

private lemma primeFactors_eq_filter_Icc {Nmax m : ℕ} (hm : m ∈ Finset.Icc 1 Nmax) :
    (Finset.Icc 1 Nmax).filter (fun p => p.Prime ∧ p ∣ m) = m.primeFactors := by
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  have hmN : m ≤ Nmax := (Finset.mem_Icc.mp hm).2
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨_, hp, hpm⟩
    exact ⟨hp, hpm, hm0⟩
  · rintro ⟨hp, hpm, _⟩
    have hple : p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm
    exact ⟨⟨hp.one_lt.le, le_trans hple hmN⟩, hp, hpm⟩

private lemma prod_primeFactors_of_squarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hfac : ∀ p ∈ m.primeFactors, m.factorization p = 1 := fun p hp => by
    have hne : m.factorization p ≠ 0 := by rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    have hle1 : m.factorization p ≤ 1 := by
      by_contra hgt
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ^ 2 ∣ m := (hpp.pow_dvd_iff_le_factorization hm).mpr (by omega)
      exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p (by simpa [pow_two] using hp2)))
    omega
  calc ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
        Finset.prod_congr rfl fun p hp => by rw [hfac p hp, pow_one]
    _ = m := by simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm

private lemma card_primeFactors_eq_length_of_squarefree {m : ℕ} (hm : m ≠ 0) (hsq : Squarefree m) :
    m.primeFactors.card = m.primeFactorsList.length := by
  have hto : m.primeFactors = m.primeFactorsList.toFinset := by
    ext p
    simp [Nat.mem_primeFactors, hm]
  rw [hto]
  exact List.toFinset_card_of_nodup hsq.nodup_primeFactorsList

/-! ### 3. Pure combinatorial inequality for Lemma 1 -/

private lemma laborde_comb_ineq {S : Finset ℕ} {u : ℕ → ℝ} {p₁ : ℕ} {b c : ℝ}
    (hb : 1 ≤ b) (hbc : b ≤ c) (hcard : 3 ≤ S.card)
    (hp₁ : p₁ ∈ S) (hmin : ∀ p ∈ S, u p₁ ≤ u p) (hge1 : ∀ p ∈ S, 1 ≤ u p)
    (hsum : ∑ p ∈ S, u p ≤ b + c + 1) :
    2 * c - b - 1 ≤
      (c - b) * ∑ p ∈ S, (if u p < b then (1 : ℝ) else 0) +
      ∑ p ∈ S, max 0 (min ((b + 1) / 2) (min (u p₁) (b + 1 - u p)) - 1) +
      max 0 (b + 1 - 2 * u p₁) +
      ∑ p ∈ S, (if b ≤ u p ∧ u p < c then c - u p else 0) := by
  let h14 : ℝ → ℝ := fun x => (if x < b then c - b else 0) + (if b ≤ x ∧ x < c then c - x else 0)
  let term : ℕ → ℝ := fun p =>
    h14 (u p) + max 0 (min ((b + 1) / 2) (min (u p₁) (b + 1 - u p)) - 1)
  have hrhs :
      (c - b) * ∑ p ∈ S, (if u p < b then (1 : ℝ) else 0) +
      ∑ p ∈ S, max 0 (min ((b + 1) / 2) (min (u p₁) (b + 1 - u p)) - 1) +
      max 0 (b + 1 - 2 * u p₁) +
      ∑ p ∈ S, (if b ≤ u p ∧ u p < c then c - u p else 0) =
      (∑ p ∈ S, term p) + max 0 (b + 1 - 2 * u p₁) := by
    have hmul : (c - b) * ∑ p ∈ S, (if u p < b then (1 : ℝ) else 0) =
        ∑ p ∈ S, (if u p < b then c - b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hmul]
    simp only [term, h14, Finset.sum_add_distrib]
    ring
  rw [hrhs]
  have hh14_nn : ∀ x : ℝ, 0 ≤ h14 x := fun x => by
    dsimp only [h14]
    split_ifs <;> linarith
  have hterm_nn : ∀ p : ℕ, 0 ≤ term p := fun p =>
    (add_nonneg (hh14_nn (u p)) (le_max_left 0 _))
  have hh14_le_b : ∀ x : ℝ, x ≤ b → h14 x = c - b := fun x hx => by
    dsimp only [h14]
    by_cases h1 : x < b
    · have hnot : ¬ (b ≤ x ∧ x < c) := fun h => not_lt_of_ge h.1 h1
      rw [ite_eq_left h1, ite_eq_right hnot, add_zero]
    · push Not at h1
      rw [ite_eq_right (not_lt.mpr h1), zero_add]
      by_cases h2 : x < c
      · rw [ite_eq_left ⟨h1, h2⟩]; linarith
      · push Not at h2
        rw [ite_eq_right (fun h => not_lt_of_ge h2 h.2)]; linarith
  have hh14_add_max : ∀ x : ℝ, c - x ≤ h14 x + max 0 (b - x) := fun x => by
    dsimp only [h14]
    by_cases h1 : x < b
    · have hnot : ¬ (b ≤ x ∧ x < c) := fun h => not_lt_of_ge h.1 h1
      rw [ite_eq_left h1, ite_eq_right hnot, add_zero, max_eq_right (by linarith)]
      linarith
    · push Not at h1
      rw [ite_eq_right (not_lt.mpr h1), zero_add, max_eq_left (by linarith), add_zero]
      by_cases h2 : x < c
      · rw [ite_eq_left ⟨h1, h2⟩]
      · push Not at h2
        rw [ite_eq_right (fun h => not_lt_of_ge h2 h.2)]
        linarith
  have hsum_c_sub : 2 * c - b - 1 ≤ ∑ p ∈ S, (c - u p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcardR : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    have hc0 : 0 ≤ c := by linarith
    nlinarith
  have hu1_ge1 : 1 ≤ u p₁ := hge1 p₁ hp₁
  by_cases hcase : u p₁ ≤ (b + 1) / 2
  · have hp1_val : term p₁ + max 0 (b + 1 - 2 * u p₁) = c - u p₁ := by
      dsimp only [term]
      have hle_b : u p₁ ≤ b := by linarith
      have hmin1 : min (u p₁) (b + 1 - u p₁) = u p₁ := min_eq_left (by linarith)
      have hmin2 : min ((b + 1) / 2) (u p₁) = u p₁ := min_eq_right hcase
      rw [hh14_le_b (u p₁) hle_b, hmin1, hmin2,
        max_eq_right (by linarith : 0 ≤ u p₁ - 1),
        max_eq_right (by linarith : 0 ≤ b + 1 - 2 * u p₁)]
      ring
    rw [← Finset.add_sum_erase S term hp₁]
    have hrearr : term p₁ + ∑ p ∈ S.erase p₁, term p + max 0 (b + 1 - 2 * u p₁) =
        (term p₁ + max 0 (b + 1 - 2 * u p₁)) + ∑ p ∈ S.erase p₁, term p := by ring
    rw [hrearr, hp1_val]
    by_cases hex : ∃ p₂ ∈ S.erase p₁, u p₂ ≤ b + 1 - u p₁
    · rcases hex with ⟨p₂, hp₂, hu₂⟩
      rw [← Finset.add_sum_erase (S.erase p₁) term hp₂]
      have hp2_val : term p₂ = c - b + u p₁ - 1 := by
        dsimp only [term]
        have hle_b : u p₂ ≤ b := by linarith
        have hmin1 : min (u p₁) (b + 1 - u p₂) = u p₁ := min_eq_left (by linarith)
        have hmin2 : min ((b + 1) / 2) (u p₁) = u p₁ := min_eq_right hcase
        rw [hh14_le_b (u p₂) hle_b, hmin1, hmin2,
          max_eq_right (by linarith : 0 ≤ u p₁ - 1)]
        ring
      have hrest : 0 ≤ ∑ p ∈ (S.erase p₁).erase p₂, term p :=
        Finset.sum_nonneg fun p _ => hterm_nn p
      rw [hp2_val]
      linarith
    · push Not at hex
      have hrest : ∑ p ∈ S.erase p₁, (c - u p) ≤ ∑ p ∈ S.erase p₁, term p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt : b + 1 - u p₁ < u p := hex p hp
        dsimp only [term]
        have hmin1 : min (u p₁) (b + 1 - u p) = b + 1 - u p := min_eq_right (by linarith)
        have hmin2 : min ((b + 1) / 2) (b + 1 - u p) = b + 1 - u p := min_eq_right (by linarith)
        rw [hmin1, hmin2, show b + 1 - u p - 1 = b - u p by ring]
        exact hh14_add_max (u p)
      have hsplit : (c - u p₁) + ∑ p ∈ S.erase p₁, (c - u p) = ∑ p ∈ S, (c - u p) :=
        Finset.add_sum_erase S (fun p => c - u p) hp₁
      linarith
  · push Not at hcase
    have hall : ∑ p ∈ S, (c - u p) ≤ ∑ p ∈ S, term p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hup : u p₁ ≤ u p := hmin p hp
      dsimp only [term]
      have hmin1 : min (u p₁) (b + 1 - u p) = b + 1 - u p := min_eq_right (by linarith)
      have hmin2 : min ((b + 1) / 2) (b + 1 - u p) = b + 1 - u p := min_eq_right (by linarith)
      rw [hmin1, hmin2, show b + 1 - u p - 1 = b - u p by ring]
      exact hh14_add_max (u p)
    have hmax_nn : 0 ≤ max 0 (b + 1 - 2 * u p₁) := le_max_left 0 _
    linarith

/-! ### 4. Rewriting the four Buchstab terms as sums over rough integers -/

private def labordeCoeff1 (D a b c : ℝ) (m : ℕ) : ℝ :=
  (c - b) * ∑ p ∈ m.primeFactors, (if (p : ℝ) < D ^ (b / a) then (1 : ℝ) else 0)

private def labordeCoeff2 (D a b : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors,
    max 0 (min ((b + 1) / 2)
      (min (a * Real.log (m.minFac : ℝ) / Real.log D)
        (b + 1 - a * Real.log (p : ℝ) / Real.log D)) - 1)

private def labordeCoeff3 (D a b : ℝ) (m : ℕ) : ℝ :=
  if 2 ≤ m then max 0 (b + 1 - 2 * a * Real.log (m.minFac : ℝ) / Real.log D) else 0

private def labordeCoeff4 (D a b c : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors,
    (if D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a) then
      c - a * Real.log (p : ℝ) / Real.log D else 0)

private lemma siftSum_eq_sum_rough (f : ℝ → ℝ) (Nmax p z₀ z : ℕ) (hz : z₀ ≤ z) :
    siftSum f Nmax p z =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀)),
        if p ∣ m ∧ Nat.Coprime m (primorial z) then f (m : ℝ) else 0 := by
  unfold siftSum
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hI, hpm, hcz⟩ => ⟨⟨hI, coprime_primorial_anti hz hcz⟩, hpm, hcz⟩,
    fun ⟨⟨hI, _⟩, hpm, hcz⟩ => ⟨hI, hpm, hcz⟩⟩

private lemma siftSum_eq_sum_rough_self (f : ℝ → ℝ) (Nmax p z₀ : ℕ) :
    siftSum f Nmax p z₀ =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀)),
        if p ∣ m then f (m : ℝ) else 0 := by
  unfold siftSum
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter]
  tauto

private lemma labordeTerm1_eq_sum (f : ℝ → ℝ) (Nmax : ℕ) {D a b c : ℝ} :
    labordeTerm1 f Nmax D a b c =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial ⌈D ^ (1 / a)⌉₊)),
        f (m : ℝ) * labordeCoeff1 D a b c m := by
  unfold labordeTerm1 labordeCoeff1
  set z₀ := ⌈D ^ (1 / a)⌉₊
  set M := (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀))
  set P1 := (Finset.Icc 1 Nmax).filter
    (fun p : ℕ => p.Prime ∧ D ^ (1 / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (b / a))
  simp_rw [siftSum_eq_sum_rough_self f Nmax _ z₀]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
  have hm_cop : Nat.Coprime m (primorial z₀) := (Finset.mem_filter.mp hm).2
  have hsum_p : (∑ p ∈ P1, if p ∣ m then f (m : ℝ) else 0) =
      f (m : ℝ) * ∑ p ∈ m.primeFactors, (if (p : ℝ) < D ^ (b / a) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ p : ℕ, f (m : ℝ) * (if (p : ℝ) < D ^ (b / a) then (1 : ℝ) else 0) =
        if (p : ℝ) < D ^ (b / a) then f (m : ℝ) else 0 from fun p => by split_ifs <;> ring]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [← primeFactors_eq_filter_Icc hm_icc]
    ext p
    simp only [P1, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hI, hP, _, hlt⟩, hpm⟩ => ⟨⟨hI, hP, hpm⟩, hlt⟩,
      fun ⟨⟨hI, hP, hpm⟩, hlt⟩ =>
        ⟨⟨hI, hP, Nat.ceil_le.mp ((coprime_primorial_iff.mp hm_cop) p hP hpm), hlt⟩, hpm⟩⟩
  rw [hsum_p]; ring

private lemma labordeTerm2_eq_sum (f : ℝ → ℝ) (Nmax : ℕ) {D a b : ℝ}
    (hb : 1 ≤ b) (ha : 0 < a) (hD : 1 < D) :
    labordeTerm2 f Nmax D a b =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial ⌈D ^ (1 / a)⌉₊)),
        f (m : ℝ) * labordeCoeff2 D a b m := by
  unfold labordeTerm2 labordeCoeff2
  set z₀ := ⌈D ^ (1 / a)⌉₊
  set M := (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀))
  set a₀ : ℝ := 1 / a
  set b₀ : ℝ := (b + 1) / (2 * a)
  have hab : a₀ ≤ b₀ := by
    dsimp only [a₀, b₀]; rw [div_le_div_iff₀ ha (by positivity)]; nlinarith
  let B : ℕ → ℕ → ℝ := fun m p =>
    min (Real.log (m.minFac : ℝ) / Real.log D) ((b + 1) / a - Real.log (p : ℝ) / Real.log D)
  have hintegrand : ∀ s ∈ Set.uIcc a₀ b₀,
      (∑ p ∈ (Finset.Icc 1 Nmax).filter
        (fun p : ℕ => p.Prime ∧ D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / a - s)),
        siftSum f Nmax p ⌈D ^ s⌉₊) =
      ∑ m ∈ M, ∑ p ∈ m.primeFactors,
        (if s ≤ B m p then f (m : ℝ) else 0) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hz_le : z₀ ≤ ⌈D ^ s⌉₊ :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hD.le hs.1)
    simp_rw [siftSum_eq_sum_rough f Nmax _ z₀ ⌈D ^ s⌉₊ hz_le]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [← primeFactors_eq_filter_Icc hm_icc]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have haux : p.Prime → p ∣ m →
        ((D ^ s ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / a - s) ∧
          Nat.Coprime m (primorial ⌈D ^ s⌉₊)) ↔ s ≤ B m p) := by
      intro hpP hpm
      have hm2 : 2 ≤ m :=
        le_trans hpP.two_le (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hm_icc).1; omega) hpm)
      have hmin_pos : (0 : ℝ) < (m.minFac : ℝ) := by
        exact_mod_cast (Nat.minFac_prime (by omega : m ≠ 1)).pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      constructor
      · rintro ⟨_, hpDs, hcs⟩
        have h1 : s ≤ Real.log (m.minFac : ℝ) / Real.log D :=
          (rpow_le_iff_le_log_div hD hmin_pos).mp
            (Nat.ceil_le.mp ((coprime_primorial_iff_le_minFac hm2).mp hcs))
        have h2 : s ≤ (b + 1) / a - Real.log (p : ℝ) / Real.log D := by
          linarith [(le_rpow_iff_log_div_le hD hp_pos).mp hpDs]
        exact le_min h1 h2
      · intro hsB
        have hDsmin : D ^ s ≤ (m.minFac : ℝ) :=
          (rpow_le_iff_le_log_div hD hmin_pos).mpr (le_trans hsB (min_le_left _ _))
        have hmin_le_p : (m.minFac : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast Nat.minFac_le_of_dvd hpP.two_le hpm
        refine ⟨le_trans hDsmin hmin_le_p, ?_,
          (coprime_primorial_iff_le_minFac hm2).mpr (Nat.ceil_le.mpr hDsmin)⟩
        rw [le_rpow_iff_log_div_le hD hp_pos]
        linarith [le_trans hsB (min_le_right _ _)]
    constructor
    · rintro ⟨⟨hpI, hpP, hDsp, hpDs⟩, hpm, hcs⟩
      exact ⟨⟨hpI, hpP, hpm⟩, (haux hpP hpm).mp ⟨hDsp, hpDs, hcs⟩⟩
    · rintro ⟨⟨hpI, hpP, hpm⟩, hsB⟩
      obtain ⟨hDsp, hpDs, hcs⟩ := (haux hpP hpm).mpr hsB
      exact ⟨⟨hpI, hpP, hDsp, hpDs⟩, hpm, hcs⟩
  rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_of_le hab]
  have hfn_eq : ∀ m p, (fun s : ℝ => if s ≤ B m p then f (m : ℝ) else 0) =
      fun s : ℝ => f (m : ℝ) * (if s ≤ B m p then (1 : ℝ) else 0) :=
    fun m p => funext fun s => by split_ifs <;> ring
  have hint_inner : ∀ m ∈ M, ∀ p ∈ m.primeFactors,
      IntegrableOn (fun s : ℝ => if s ≤ B m p then f (m : ℝ) else 0) (Set.Ioc a₀ b₀) volume :=
    fun m _ p _ => hfn_eq m p ▸ (integrableOn_Ioc_ite_le a₀ b₀ (B m p)).const_mul (f (m : ℝ))
  have hint_outer : ∀ m ∈ M,
      IntegrableOn (fun s : ℝ => ∑ p ∈ m.primeFactors, if s ≤ B m p then f (m : ℝ) else 0)
        (Set.Ioc a₀ b₀) volume :=
    fun m hm => MeasureTheory.integrable_finsetSum m.primeFactors (hint_inner m hm)
  rw [MeasureTheory.integral_finsetSum M hint_outer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MeasureTheory.integral_finsetSum m.primeFactors (hint_inner m hm),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hfn_eq m p, ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    intervalIntegral_ite_le hab]
  have hscale : a * max 0 (min b₀ (B m p) - a₀) =
      max 0 (min ((b + 1) / 2)
        (min (a * Real.log (m.minFac : ℝ) / Real.log D)
          (b + 1 - a * Real.log (p : ℝ) / Real.log D)) - 1) := by
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero, mul_sub, mul_min_of_nonneg _ _ ha.le]
    dsimp only [a₀, b₀, B]
    rw [mul_min_of_nonneg _ _ ha.le]
    have h1 : a * ((b + 1) / (2 * a)) = (b + 1) / 2 := by field_simp [ha.ne']
    have h2 : a * (Real.log (m.minFac : ℝ) / Real.log D) =
        a * Real.log (m.minFac : ℝ) / Real.log D := by ring
    have h3 : a * ((b + 1) / a - Real.log (p : ℝ) / Real.log D) =
        b + 1 - a * Real.log (p : ℝ) / Real.log D := by field_simp [ha.ne']
    have h4 : a * (1 / a) = 1 := by field_simp [ha.ne']
    rw [h1, h2, h3, h4]
  calc a * (f (m : ℝ) * max 0 (min b₀ (B m p) - a₀))
      = f (m : ℝ) * (a * max 0 (min b₀ (B m p) - a₀)) := by ring
    _ = f (m : ℝ) * max 0 (min ((b + 1) / 2)
          (min (a * Real.log (m.minFac : ℝ) / Real.log D)
            (b + 1 - a * Real.log (p : ℝ) / Real.log D)) - 1) := by rw [hscale]

private lemma labordeTerm3_eq_sum (f : ℝ → ℝ) (Nmax : ℕ) {D a b : ℝ}
    (ha : 0 < a) (hD : 1 < D) :
    labordeTerm3 f Nmax D a b =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial ⌈D ^ (1 / a)⌉₊)),
        f (m : ℝ) * labordeCoeff3 D a b m := by
  unfold labordeTerm3 labordeCoeff3
  set z₀ := ⌈D ^ (1 / a)⌉₊
  set M := (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀))
  set P3 := (Finset.Icc 1 Nmax).filter
    (fun p : ℕ => p.Prime ∧ D ^ (1 / a) ≤ (p : ℝ) ∧ (p : ℝ) ≤ D ^ ((b + 1) / (2 * a)))
  have hinner : ∀ p ∈ P3,
      (b + 1 - 2 * a * Real.log (p : ℝ) / Real.log D) * siftSum f Nmax p p =
      ∑ m ∈ M, (if p ∣ m ∧ Nat.Coprime m (primorial p) then
        f (m : ℝ) * (b + 1 - 2 * a * Real.log (p : ℝ) / Real.log D) else 0) := by
    intro p hp
    rw [siftSum_eq_sum_rough f Nmax p z₀ p (Nat.ceil_le.mpr (Finset.mem_filter.mp hp).2.2.1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
  have hm_cop : Nat.Coprime m (primorial z₀) := (Finset.mem_filter.mp hm).2
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2]
    have hmfP : m.minFac.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmf_le_N : m.minFac ≤ Nmax :=
      le_trans (Nat.le_of_dvd (by omega) hmf_dvd) (Finset.mem_Icc.mp hm_icc).2
    have hmf_D1 : D ^ (1 / a) ≤ (m.minFac : ℝ) :=
      Nat.ceil_le.mp ((coprime_primorial_iff_le_minFac hm2).mp hm_cop)
    have hmf_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast hmfP.pos
    have hcond : ∀ p ∈ P3, (p ∣ m ∧ Nat.Coprime m (primorial p)) ↔ p = m.minFac := fun p hp => by
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
      exact ⟨fun ⟨hpm, hcp⟩ => le_antisymm ((coprime_primorial_iff_le_minFac hm2).mp hcp)
          (Nat.minFac_le_of_dvd hpP.two_le hpm),
        fun h => h ▸ ⟨hmf_dvd, (coprime_primorial_iff_le_minFac hm2).mpr le_rfl⟩⟩
    have hsum_single :
        (∑ p ∈ P3, if p ∣ m ∧ Nat.Coprime m (primorial p) then
          f (m : ℝ) * (b + 1 - 2 * a * Real.log (p : ℝ) / Real.log D) else 0) =
        if m.minFac ∈ P3 then
          f (m : ℝ) * (b + 1 - 2 * a * Real.log (m.minFac : ℝ) / Real.log D) else 0 := by
      trans (∑ p ∈ P3, if p = m.minFac then
          f (m : ℝ) * (b + 1 - 2 * a * Real.log (p : ℝ) / Real.log D) else 0)
      · exact Finset.sum_congr rfl fun p hp => by simp [hcond p hp]
      · simp [Finset.sum_ite_eq']
    rw [hsum_single]
    have hmem_iff : m.minFac ∈ P3 ↔
        0 ≤ b + 1 - 2 * a * Real.log (m.minFac : ℝ) / Real.log D := by
      simp only [P3, Finset.mem_filter, Finset.mem_Icc]
      have hpart : (1 ≤ m.minFac ∧ m.minFac ≤ Nmax) ∧ m.minFac.Prime ∧
          D ^ (1 / a) ≤ (m.minFac : ℝ) := ⟨⟨hmfP.one_lt.le, hmf_le_N⟩, hmfP, hmf_D1⟩
      have h2a : 0 < 2 * a := by positivity
      have hiff := le_rpow_div_iff hD h2a hmf_pos (r := b + 1)
      have hring : 2 * a * Real.log (m.minFac : ℝ) / Real.log D =
          (2 * a) * Real.log (m.minFac : ℝ) / Real.log D := by ring
      exact ⟨fun h => by linarith [hiff.mp h.2.2.2],
        fun h0 => ⟨hpart.1, hpart.2.1, hpart.2.2, hiff.mpr (by linarith)⟩⟩
    by_cases h0 : 0 ≤ b + 1 - 2 * a * Real.log (m.minFac : ℝ) / Real.log D
    · rw [ite_eq_left (hmem_iff.mpr h0), max_eq_right h0]
    · rw [ite_eq_right (fun hmP => h0 (hmem_iff.mp hmP)), max_eq_left (le_of_not_ge h0), mul_zero]
  · rw [ite_eq_right hm2, mul_zero]
    have hm1 : m = 1 := by have := (Finset.mem_Icc.mp hm_icc).1; omega
    refine Finset.sum_eq_zero fun p hp => ite_eq_right fun ⟨hpm, _⟩ =>
      (Finset.mem_filter.mp hp).2.1.not_dvd_one (hm1 ▸ hpm)

private lemma labordeTerm4_eq_sum (f : ℝ → ℝ) (Nmax : ℕ) {D a b c yCut : ℝ}
    (hyCut1 : D ^ (b / a) ≤ yCut) (hyCut2 : yCut ≤ D ^ (c / a)) :
    labordeTerm4Low f Nmax D a b c yCut + labordeTerm4High f Nmax D a c yCut =
      ∑ m ∈ (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial ⌈D ^ (1 / a)⌉₊)),
        f (m : ℝ) * labordeCoeff4 D a b c m := by
  unfold labordeTerm4Low labordeTerm4High labordeCoeff4
  set z₀ := ⌈D ^ (1 / a)⌉₊
  set M := (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀))
  set PL := (Finset.Icc 1 Nmax).filter
    (fun p : ℕ => p.Prime ∧ D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < yCut)
  set PH := (Finset.Icc 1 Nmax).filter
    (fun p : ℕ => p.Prime ∧ yCut ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a))
  set P4 := (Finset.Icc 1 Nmax).filter
    (fun p : ℕ => p.Prime ∧ D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a))
  have hdisj : Disjoint PL PH := Finset.disjoint_left.mpr fun p hpL hpH => by
    linarith [(Finset.mem_filter.mp hpL).2.2.2, (Finset.mem_filter.mp hpH).2.2.1]
  have hunion : PL ∪ PH = P4 := by
    ext p
    simp only [PL, PH, P4, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hI, hP, h1, h2⟩ | ⟨hI, hP, h1, h2⟩)
      · exact ⟨hI, hP, h1, lt_of_lt_of_le h2 hyCut2⟩
      · exact ⟨hI, hP, le_trans hyCut1 h1, h2⟩
    · rintro ⟨hI, hP, h1, h2⟩
      by_cases hcut : (p : ℝ) < yCut
      · exact Or.inl ⟨hI, hP, h1, hcut⟩
      · exact Or.inr ⟨hI, hP, not_lt.mp hcut, h2⟩
  rw [← Finset.sum_union hdisj, hunion]
  have hinner : ∀ p : ℕ,
      (c - a * Real.log (p : ℝ) / Real.log D) * siftSum f Nmax p z₀ =
      ∑ m ∈ M, (if p ∣ m then f (m : ℝ) * (c - a * Real.log (p : ℝ) / Real.log D) else 0) := by
    intro p
    rw [siftSum_eq_sum_rough_self f Nmax p z₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
  rw [Finset.mul_sum]
  simp_rw [show ∀ p : ℕ,
      f (m : ℝ) * (if D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a) then
        c - a * Real.log (p : ℝ) / Real.log D else 0) =
      if D ^ (b / a) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (c / a) then
        f (m : ℝ) * (c - a * Real.log (p : ℝ) / Real.log D) else 0 from
    fun p => by split_ifs <;> ring]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  rw [← primeFactors_eq_filter_Icc hm_icc]
  ext p
  simp only [P4, Finset.mem_filter]
  tauto

/-! ### 5. Lemma 1 of Iwaniec-Laborde (1981) -/

theorem laborde_weight_le_p2_add_nonsqfree
    (f : ℝ → ℝ) (Nmax : ℕ) {D a b c yCut x y : ℝ}
    (hb : 1 ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (hden : 0 < 2 * c - b - 1)
    (hD : 1 < D) (hx : 1 ≤ x) (hy0 : 0 < y) (hyx : y ≤ x / 2)
    (hyCut1 : D ^ (b / a) ≤ yCut) (hyCut2 : yCut ≤ D ^ (c / a))
    (hlogx : b + c + 1 = a * Real.log x / Real.log D)
    (hNmax : Nmax = ⌊x⌋₊)
    (hf01 : ∀ m : ℕ, 0 ≤ f (m : ℝ) ∧ f (m : ℝ) ≤ 1)
    (hfsupp : ∀ m : ℕ, (m : ℝ) ≤ x - y ∨ x < (m : ℝ) → f (m : ℝ) = 0) :
    labordeW1 f Nmax D a b c yCut - labordeW2 f Nmax D a b c yCut ≤
      (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n : ℕ => n.primeFactorsList.length ≤ 2)).card : ℝ) +
      (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
        (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial ⌈D ^ (1 / a)⌉₊) ∧
          3 ≤ n.primeFactorsList.length)).card : ℝ) := by
  have ha : 0 < a := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  set z₀ := ⌈D ^ (1 / a)⌉₊
  set M := (Finset.Icc 1 Nmax).filter (fun m => Nat.Coprime m (primorial z₀))
  set A1 := (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n : ℕ => n.primeFactorsList.length ≤ 2)
  set A2 := (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
    (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial z₀) ∧ 3 ≤ n.primeFactorsList.length)
  let coeff : ℕ → ℝ := fun m =>
    labordeCoeff1 D a b c m + labordeCoeff2 D a b m + labordeCoeff3 D a b m +
      labordeCoeff4 D a b c m
  have hW_eq : labordeW1 f Nmax D a b c yCut - labordeW2 f Nmax D a b c yCut =
      ∑ m ∈ M, f (m : ℝ) * (1 - coeff m / (2 * c - b - 1)) := by
    unfold labordeW1 labordeW2
    have hcomb :
        siftSum f Nmax 1 z₀ -
          1 / (2 * c - b - 1) * (labordeTerm1 f Nmax D a b c + labordeTerm2 f Nmax D a b +
            labordeTerm3 f Nmax D a b + labordeTerm4Low f Nmax D a b c yCut) -
          1 / (2 * c - b - 1) * labordeTerm4High f Nmax D a c yCut =
        siftSum f Nmax 1 z₀ -
          1 / (2 * c - b - 1) * (labordeTerm1 f Nmax D a b c + labordeTerm2 f Nmax D a b +
            labordeTerm3 f Nmax D a b +
            (labordeTerm4Low f Nmax D a b c yCut + labordeTerm4High f Nmax D a c yCut)) := by
      ring
    rw [hcomb, labordeTerm1_eq_sum f Nmax, labordeTerm2_eq_sum f Nmax hb ha hD,
      labordeTerm3_eq_sum f Nmax ha hD, labordeTerm4_eq_sum f Nmax hyCut1 hyCut2]
    have hsift1 : siftSum f Nmax 1 z₀ = ∑ m ∈ M, f (m : ℝ) := by
      unfold siftSum
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp [M]
    rw [hsift1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeff]
    ring
  rw [hW_eq]
  have hcoeff_nn : ∀ m ∈ M, 0 ≤ coeff m := by
    intro m _
    have h1 : 0 ≤ labordeCoeff1 D a b c m := by
      unfold labordeCoeff1
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num)
    have h2 : 0 ≤ labordeCoeff2 D a b m := by
      unfold labordeCoeff2
      exact Finset.sum_nonneg fun p _ => le_max_left 0 _
    have h3 : 0 ≤ labordeCoeff3 D a b m := by
      unfold labordeCoeff3
      split_ifs
      · exact le_max_left 0 _
      · exact le_rfl
    have h4 : 0 ≤ labordeCoeff4 D a b c m := by
      unfold labordeCoeff4
      refine Finset.sum_nonneg fun p hp => ?_
      split_ifs with hcond
      · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        linarith [(lt_rpow_div_iff hD ha hp_pos).mp hcond.2]
      · exact le_rfl
    dsimp only [coeff]
    linarith
  have hsqfree_ge : ∀ m ∈ M, Squarefree m → 3 ≤ m.primeFactorsList.length →
      2 * c - b - 1 ≤ coeff m := by
    intro m hm hsq hlen
    have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
    have hm_cop : Nat.Coprime m (primorial z₀) := (Finset.mem_filter.mp hm).2
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm_icc).1; omega
    have hcard : 3 ≤ m.primeFactors.card := by
      rwa [card_primeFactors_eq_length_of_squarefree hm0 hsq]
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      rw [hm1] at hcard
      simp at hcard
    have hmf_mem : m.minFac ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.minFac_prime (by omega : m ≠ 1), Nat.minFac_dvd m, hm0⟩
    let u : ℕ → ℝ := fun p => a * Real.log (p : ℝ) / Real.log D
    have hu_min : ∀ p ∈ m.primeFactors, u m.minFac ≤ u p := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hmf_pos : (0 : ℝ) < (m.minFac : ℝ) := by
        exact_mod_cast (Nat.minFac_prime (by omega : m ≠ 1)).pos
      have hle : (m.minFac : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hpP.two_le (Nat.dvd_of_mem_primeFactors hp)
      have hlog : Real.log (m.minFac : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hmf_pos hle
      dsimp only [u]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog ha.le) hlogD.le
    have hu_ge1 : ∀ p ∈ m.primeFactors, 1 ≤ u p := by
      intro p hp
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hzle : z₀ ≤ p :=
        (coprime_primorial_iff.mp hm_cop) p hpP (Nat.dvd_of_mem_primeFactors hp)
      exact (rpow_div_le_iff hD ha hp_pos).mp (Nat.ceil_le.mp hzle)
    have hu_sum : ∑ p ∈ m.primeFactors, u p ≤ b + c + 1 := by
      have hprod_pos : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hlog_sum : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) = Real.log (m : ℝ) := by
        rw [← Real.log_prod hprod_pos, ← Nat.cast_prod, prod_primeFactors_of_squarefree hm0 hsq]
      have hm_le_x : (m : ℝ) ≤ x :=
        (Nat.le_floor_iff (zero_le_one.trans hx)).mp (hNmax ▸ (Finset.mem_Icc.mp hm_icc).2)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hsum_eq : ∑ p ∈ m.primeFactors, u p = a * Real.log (m : ℝ) / Real.log D := by
        dsimp only [u]; rw [← Finset.sum_div, ← Finset.mul_sum, hlog_sum]
      rw [hsum_eq, hlogx]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos hm_le_x) ha.le) hlogD.le
    have hcomb := laborde_comb_ineq hb hbc hcard hmf_mem hu_min hu_ge1 hu_sum
    have heq1 : labordeCoeff1 D a b c m =
        (c - b) * ∑ p ∈ m.primeFactors, (if u p < b then (1 : ℝ) else 0) := by
      unfold labordeCoeff1
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      simp [lt_rpow_div_iff hD ha hp_pos, u]
    have heq2 : labordeCoeff2 D a b m =
        ∑ p ∈ m.primeFactors, max 0 (min ((b + 1) / 2) (min (u m.minFac) (b + 1 - u p)) - 1) := rfl
    have heq3 : labordeCoeff3 D a b m = max 0 (b + 1 - 2 * u m.minFac) := by
      unfold labordeCoeff3; rw [ite_eq_left hm2]; dsimp only [u]; congr 1; ring
    have heq4 : labordeCoeff4 D a b c m =
        ∑ p ∈ m.primeFactors, (if b ≤ u p ∧ u p < c then c - u p else 0) := by
      unfold labordeCoeff4
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      simp only [rpow_div_le_iff hD ha hp_pos, lt_rpow_div_iff hD ha hp_pos, u]
    dsimp only [coeff]
    rw [heq1, heq2, heq3, heq4]
    exact hcomb
  have hpointwise : ∀ m ∈ M,
      f (m : ℝ) * (1 - coeff m / (2 * c - b - 1)) ≤
        (if m ∈ A1 then (1 : ℝ) else 0) + (if m ∈ A2 then (1 : ℝ) else 0) := by
    intro m hm
    have hm_icc : m ∈ Finset.Icc 1 Nmax := (Finset.mem_filter.mp hm).1
    have hm_cop : Nat.Coprime m (primorial z₀) := (Finset.mem_filter.mp hm).2
    have hfm0 : 0 ≤ f (m : ℝ) := (hf01 m).1
    have hfm1 : f (m : ℝ) ≤ 1 := (hf01 m).2
    by_cases hIoc : m ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊
    · have hprod1 : f (m : ℝ) * (1 - coeff m / (2 * c - b - 1)) ≤ 1 := by
        have hle1 : 1 - coeff m / (2 * c - b - 1) ≤ 1 := by
          linarith [div_nonneg (hcoeff_nn m hm) hden.le]
        exact (mul_le_of_le_one_right hfm0 hle1).trans hfm1
      by_cases hlen2 : m.primeFactorsList.length ≤ 2
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨hIoc, hlen2⟩)]
        have hnn2 : (0 : ℝ) ≤ if m ∈ A2 then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · have hlen3 : 3 ≤ m.primeFactorsList.length := by omega
        by_cases hsq : Squarefree m
        · have hdiv : 1 ≤ coeff m / (2 * c - b - 1) := (one_le_div hden).mpr (hsqfree_ge m hm hsq hlen3)
          have hle0 : f (m : ℝ) * (1 - coeff m / (2 * c - b - 1)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hfm0 (by linarith)
          have hnn : (0 : ℝ) ≤ (if m ∈ A1 then 1 else 0) + (if m ∈ A2 then 1 else 0) := by
            split_ifs <;> norm_num
          linarith
        · have hmem2 : m ∈ A2 := Finset.mem_filter.mpr ⟨hIoc, hsq, hm_cop, hlen3⟩
          rw [ite_eq_left hmem2]
          have hnn1 : (0 : ℝ) ≤ if m ∈ A1 then 1 else 0 := by split_ifs <;> norm_num
          linarith
    · have hm_le_fl : m ≤ ⌊x - y⌋₊ := by
        have hmN : m ≤ ⌊x⌋₊ := hNmax ▸ (Finset.mem_Icc.mp hm_icc).2
        by_contra hgt
        push Not at hgt
        exact hIoc (Finset.mem_Ioc.mpr ⟨hgt, hmN⟩)
      have hm_le_xy : (m : ℝ) ≤ x - y :=
        (Nat.le_floor_iff (by linarith)).mp hm_le_fl
      rw [hfsupp m (Or.inl hm_le_xy), zero_mul]
      split_ifs <;> norm_num
  calc ∑ m ∈ M, f (m : ℝ) * (1 - coeff m / (2 * c - b - 1))
      ≤ ∑ m ∈ M, ((if m ∈ A1 then (1 : ℝ) else 0) + (if m ∈ A2 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpointwise
    _ = (∑ m ∈ M, if m ∈ A1 then (1 : ℝ) else 0) + (∑ m ∈ M, if m ∈ A2 then (1 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (A1.card : ℝ) + (A2.card : ℝ) := by
        have hle_card : ∀ A : Finset ℕ, (∑ m ∈ M, if m ∈ A then (1 : ℝ) else 0) ≤ (A.card : ℝ) := by
          intro A
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
        exact add_le_add (hle_card A1) (hle_card A2)

/-! ### 6. Upper bound on rough non-squarefree integers in a short interval -/

private lemma exists_prime_sq_dvd_of_not_squarefree {n : ℕ} (hn : n ≠ 0) (hnsq : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
  unfold Squarefree at hnsq
  push Not at hnsq
  rcases hnsq with ⟨d, hdd, hnu⟩
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdd; exact hn (zero_dvd_iff.mp hdd)
  have hd1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  refine ⟨p, hp, ?_⟩
  rw [pow_two]
  exact dvd_trans (mul_dvd_mul hpd hpd) hdd

private lemma card_multiples_Ioc_le {x y : ℝ} {d : ℕ}
    (hx : 0 ≤ x) (hy0 : 0 < y) (hyx : y ≤ x) (hd : 0 < d) :
    (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n : ℕ => d ∣ n)).card : ℝ) ≤ y / (d : ℝ) + 1 := by
  set S := (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n : ℕ => d ∣ n)
  have hS_eq : S = (Finset.Ioc (⌊x - y⌋₊ / d) (⌊x⌋₊ / d)).image (fun k => d * k) := by
    ext n
    simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using h1)
      · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using h2)
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have := (Nat.div_lt_iff_lt_mul hd).mp h1
        simpa [mul_comm] using this
      · have := (Nat.le_div_iff_mul_le hd).mp h2
        simpa [mul_comm] using this
  have hinj : Function.Injective (fun k : ℕ => d * k) :=
    fun k₁ k₂ h => Nat.eq_of_mul_eq_mul_left hd h
  have hcard : S.card = ⌊x⌋₊ / d - ⌊x - y⌋₊ / d := by
    rw [hS_eq, Finset.card_image_of_injective _ hinj, Nat.card_Ioc]
  rw [hcard]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases h0 : ⌊x⌋₊ / d - ⌊x - y⌋₊ / d = 0
  · rw [h0, Nat.cast_zero]
    positivity
  · set j₁ := ⌊x - y⌋₊ / d + 1
    set j₂ := ⌊x⌋₊ / d
    have hj : j₁ ≤ j₂ := by omega
    have hsub : (⌊x⌋₊ / d - ⌊x - y⌋₊ / d : ℕ) = j₂ - j₁ + 1 := by omega
    have hlt1 : ⌊x - y⌋₊ < d * j₁ := by
      have hdiv := Nat.div_add_mod ⌊x - y⌋₊ d
      have hmod := Nat.mod_lt ⌊x - y⌋₊ hd
      dsimp only [j₁]
      nlinarith
    have hxy_lt : x - y < (d : ℝ) * (j₁ : ℝ) := by
      have := (Nat.floor_lt (by linarith : 0 ≤ x - y)).mp hlt1
      push_cast at this
      exact this
    have hle2 : d * j₂ ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ d
    have hx_ge : (d : ℝ) * (j₂ : ℝ) ≤ x := by
      have := (Nat.le_floor_iff hx).mp hle2
      push_cast at this
      exact this
    have hdiff : (d : ℝ) * ((j₂ : ℝ) - (j₁ : ℝ)) < y := by linarith
    have hdiv_lt : (j₂ : ℝ) - (j₁ : ℝ) < y / (d : ℝ) := (lt_div_iff₀ hdR).mpr (by linarith)
    have hcast : ((⌊x⌋₊ / d - ⌊x - y⌋₊ / d : ℕ) : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) + 1 := by
      rw [hsub, Nat.cast_add, Nat.cast_sub hj, Nat.cast_one]
    rw [hcast]
    linarith

private lemma sum_inv_sq_Icc_le {z P : ℕ} (hz : 2 ≤ z) :
    ∑ p ∈ Finset.Icc z P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / (z : ℝ) := by
  have htel : ∀ n : ℕ,
      ∑ p ∈ Finset.Icc z n, (1 / (((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ)) =
        if z ≤ n then 1 / (((z - 1 : ℕ) : ℝ)) - 1 / (n : ℝ) else 0 := by
    intro n
    induction n with
    | zero =>
      have hlt : ¬ z ≤ 0 := by omega
      rw [ite_eq_right hlt]
      simp [Finset.Icc_eq_empty_of_lt (by omega : 0 < z)]
    | succ k ih =>
      by_cases hzk : z ≤ k
      · have hzk1 : z ≤ k + 1 := by omega
        rw [ite_eq_left hzk1]
        have hins : Finset.Icc z (k + 1) = insert (k + 1) (Finset.Icc z k) := by
          ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc z k := by simp
        rw [hins, Finset.sum_insert hnotmem, ih, ite_eq_left hzk, Nat.add_sub_cancel]
        ring
      · by_cases hzeq : z = k + 1
        · rw [ite_eq_left (by omega : z ≤ k + 1), ← hzeq, Finset.Icc_self, Finset.sum_singleton]
        · have hlt : ¬ z ≤ k + 1 := by omega
          rw [ite_eq_right hlt, Finset.Icc_eq_empty_of_lt (by omega : k + 1 < z), Finset.sum_empty]
  have hterm : ∑ p ∈ Finset.Icc z P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ Finset.Icc z P, (1 / (((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : 2 ≤ p := le_trans hz (Finset.mem_Icc.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hsub_eq : 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) =
        1 / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
      field_simp [hpm1_pos.ne', hp_pos.ne']
      rw [hpm1_eq]; ring
    rw [hsub_eq]
    refine one_div_le_one_div_of_le (mul_pos hpm1_pos hp_pos) ?_
    rw [hpm1_eq, pow_two]
    nlinarith
  rw [htel P] at hterm
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  split_ifs at hterm with hzP
  · have hzm1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
    have hP_nn : (0 : ℝ) ≤ 1 / (P : ℝ) := by positivity
    have h2z : 1 / ((z - 1 : ℕ) : ℝ) ≤ 2 / (z : ℝ) := by
      rw [div_le_div_iff₀ hzm1_pos hz_pos]
      have : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
      have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    linarith
  · exact le_trans hterm (by positivity)

private lemma sq_mul_unique_in_short_interval {x y : ℝ} {k p₁ p₂ : ℕ}
    (hx : 0 < x) (hy0 : 0 ≤ y) (hyx : y ≤ x / 2) (hysq : y ≤ Real.sqrt x) (hk : 1 ≤ k)
    (h1_lo : x - y < (p₁ : ℝ) ^ 2 * (k : ℝ)) (h1_hi : (p₁ : ℝ) ^ 2 * (k : ℝ) ≤ x)
    (h2_lo : x - y < (p₂ : ℝ) ^ 2 * (k : ℝ)) (h2_hi : (p₂ : ℝ) ^ 2 * (k : ℝ) ≤ x) :
    p₁ = p₂ := by
  have hle_eq : ∀ q₁ q₂ : ℕ, q₁ ≤ q₂ →
      x - y < (q₁ : ℝ) ^ 2 * (k : ℝ) → (q₂ : ℝ) ^ 2 * (k : ℝ) ≤ x → q₁ = q₂ := by
    intro q₁ q₂ hle hlo hhi
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hqle : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
    have hq1_nn : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
    have hdenom_pos : 0 < ((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ) := by
      have hsq_pos : 0 < (q₁ : ℝ) ^ 2 * (k : ℝ) := by linarith
      have hq1_pos : 0 < (q₁ : ℝ) := by
        by_contra h0
        have : (q₁ : ℝ) = 0 := by linarith
        rw [this, zero_pow (by norm_num), zero_mul] at hsq_pos
        exact lt_irrefl 0 hsq_pos
      nlinarith
    have hsq_gt : x < (((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ)) ^ 2 := by
      have hlin : 2 * (q₁ : ℝ) * (k : ℝ) ≤ ((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ) := by nlinarith
      have hnn : 0 ≤ 2 * (q₁ : ℝ) * (k : ℝ) := by nlinarith
      have h1 : (2 * (q₁ : ℝ) * (k : ℝ)) ^ 2 ≤ (((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ)) ^ 2 := by
        nlinarith
      have h2 : 4 * (q₁ : ℝ) ^ 2 * (k : ℝ) ≤ (2 * (q₁ : ℝ) * (k : ℝ)) ^ 2 := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hqsq : 0 ≤ (q₁ : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    have hy_sq : y ^ 2 ≤ x := by
      calc y ^ 2 ≤ (Real.sqrt x) ^ 2 := by nlinarith
        _ = x := Real.sq_sqrt hx.le
    have hy_lt : y < ((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ) := by
      nlinarith
    have hdiff_lt : ((q₂ : ℝ) - (q₁ : ℝ)) * (((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ)) <
        ((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ) := by
      have hfactor : ((q₂ : ℝ) - (q₁ : ℝ)) * (((q₂ : ℝ) + (q₁ : ℝ)) * (k : ℝ)) =
          (q₂ : ℝ) ^ 2 * (k : ℝ) - (q₁ : ℝ) ^ 2 * (k : ℝ) := by ring
      linarith
    have hlt1 : (q₂ : ℝ) - (q₁ : ℝ) < 1 := by
      nlinarith
    have hsub_lt : ((q₂ - q₁ : ℕ) : ℝ) < 1 := by
      rwa [Nat.cast_sub hle]
    have hsub0 : q₂ - q₁ = 0 := by
      have : q₂ - q₁ < 1 := by exact_mod_cast hsub_lt
      omega
    omega
  rcases le_total p₁ p₂ with h | h
  · exact hle_eq p₁ p₂ h h1_lo h2_hi
  · exact (hle_eq p₂ p₁ h h2_lo h1_hi).symm

theorem nonSqFree_rough_count_le {x y : ℝ} {z : ℕ}
    (hx : 16 ≤ x) (hy0 : 0 < y) (hyx : y ≤ x / 2) (hysq : y ≤ Real.sqrt x) (hz : 2 ≤ z) :
    (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
      (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial z) ∧
        3 ≤ n.primeFactorsList.length)).card : ℝ) ≤
      4 * y / (z : ℝ) + 4 * x ^ (7 / 20 : ℝ) + 4 * x ^ (3 / 10 : ℝ) := by
  classical
  have hxpos : 0 < x := by linarith
  set S := (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter
    (fun n : ℕ => ¬ Squarefree n ∧ Nat.Coprime n (primorial z) ∧ 3 ≤ n.primeFactorsList.length)
  set P := ⌊x ^ (7 / 20 : ℝ)⌋₊
  set S₁ := S.filter (fun n => ∃ p ∈ Finset.Icc z P, p ^ 2 ∣ n)
  set S₂ := S.filter (fun n => ∃ p : ℕ, P < p ∧ p.Prime ∧ p ^ 2 ∣ n)
  have hcover : S ⊆ S₁ ∪ S₂ := by
    intro n hn
    rw [Finset.mem_union]
    have hmem := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := by
      have hgt := (Finset.mem_Ioc.mp hmem.1).1
      omega
    obtain ⟨p, hpP, hp2⟩ := exists_prime_sq_dvd_of_not_squarefree hn0 hmem.2.1
    have hzp : z ≤ p :=
      (coprime_primorial_iff.mp hmem.2.2.1) p hpP (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
    by_cases hpP_le : p ≤ P
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, ⟨p, Finset.mem_Icc.mpr ⟨hzp, hpP_le⟩, hp2⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hn, ⟨p, not_le.mp hpP_le, hpP, hp2⟩⟩)
  have hS1_bound : (S₁.card : ℝ) ≤ 2 * y / (z : ℝ) + x ^ (7 / 20 : ℝ) := by
    have hsub : S₁ ⊆ (Finset.Icc z P).biUnion
        (fun p => (Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => p ^ 2 ∣ n)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, p, hpI, hp2⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnS).1, hp2⟩⟩
    have hcard_le : (S₁.card : ℝ) ≤
        ∑ p ∈ Finset.Icc z P,
          (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_le :
        ∑ p ∈ Finset.Icc z P,
          (((Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun n => p ^ 2 ∣ n)).card : ℝ) ≤
        ∑ p ∈ Finset.Icc z P, (y / ((p : ℝ) ^ 2) + 1) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hppos : 0 < p ^ 2 := by
        have hpz : 2 ≤ p := le_trans hz (Finset.mem_Icc.mp hp).1
        exact pow_pos (by omega) 2
      have h := card_multiples_Ioc_le hxpos.le hy0 (by linarith) hppos
      simpa [Nat.cast_pow] using h
    have hsplit : ∑ p ∈ Finset.Icc z P, (y / ((p : ℝ) ^ 2) + 1) =
        y * (∑ p ∈ Finset.Icc z P, (1 : ℝ) / ((p : ℝ) ^ 2)) + ((Finset.Icc z P).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    have hinv := sum_inv_sq_Icc_le (P := P) hz
    have hP_le : ((Finset.Icc z P).card : ℝ) ≤ x ^ (7 / 20 : ℝ) := by
      have hcardP : (Finset.Icc z P).card ≤ P := by
        rw [Nat.card_Icc]; omega
      calc ((Finset.Icc z P).card : ℝ) ≤ (P : ℝ) := by exact_mod_cast hcardP
        _ ≤ x ^ (7 / 20 : ℝ) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
    have hy_inv : y * (∑ p ∈ Finset.Icc z P, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 * y / (z : ℝ) := by
      calc y * (∑ p ∈ Finset.Icc z P, (1 : ℝ) / ((p : ℝ) ^ 2))
          ≤ y * (2 / (z : ℝ)) := mul_le_mul_of_nonneg_left hinv hy0.le
        _ = 2 * y / (z : ℝ) := by ring
    linarith
  have hS2_bound : (S₂.card : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
    let chooseP : ℕ → ℕ := fun n =>
      if h : ∃ p : ℕ, P < p ∧ p.Prime ∧ p ^ 2 ∣ n then Classical.choose h else 1
    let g : ℕ → ℕ := fun n => n / (chooseP n) ^ 2
    have hchoose : ∀ n ∈ S₂, P < chooseP n ∧ (chooseP n).Prime ∧ (chooseP n) ^ 2 ∣ n := by
      intro n hn
      have hex : ∃ p : ℕ, P < p ∧ p.Prime ∧ p ^ 2 ∣ n := (Finset.mem_filter.mp hn).2
      dsimp only [chooseP]
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    have hmaps : ∀ n ∈ S₂, g n ∈ Finset.Icc 1 ⌊x ^ (3 / 10 : ℝ)⌋₊ := by
      intro n hn
      obtain ⟨hp_gt, hpP, hp2⟩ := hchoose n hn
      have hnIoc : n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      have hn_mul : (chooseP n) ^ 2 * g n = n := Nat.mul_div_cancel' hp2
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hnIoc).1; omega
      have hg_pos : 1 ≤ g n := by
        by_contra h0
        have hg0 : g n = 0 := by omega
        rw [hg0, mul_zero] at hn_mul
        omega
      have hp_gtR : x ^ (7 / 20 : ℝ) < (chooseP n : ℝ) :=
        (Nat.floor_lt (Real.rpow_nonneg hxpos.le _)).mp hp_gt
      have hp2_gt : x ^ (7 / 10 : ℝ) < (chooseP n : ℝ) ^ 2 := by
        have hpow : (x ^ (7 / 20 : ℝ)) ^ 2 = x ^ (7 / 10 : ℝ) := by
          rw [← Real.rpow_natCast (x ^ (7 / 20 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
          norm_num
        rw [← hpow]
        have hnn : 0 ≤ x ^ (7 / 20 : ℝ) := Real.rpow_nonneg hxpos.le _
        nlinarith
      have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Ioc.mp hnIoc).2
      have hprodR : (chooseP n : ℝ) ^ 2 * (g n : ℝ) ≤ x := by
        have hcast : ((chooseP n : ℝ) ^ 2) * (g n : ℝ) = (n : ℝ) := by
          exact_mod_cast hn_mul
        linarith
      have hx_split : x = x ^ (7 / 10 : ℝ) * x ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      have hg_lt : (g n : ℝ) < x ^ (3 / 10 : ℝ) := by
        have hgR_pos : (0 : ℝ) < (g n : ℝ) := by exact_mod_cast hg_pos
        have hpow7_pos : 0 < x ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hxpos _
        have hstrict : x ^ (7 / 10 : ℝ) * (g n : ℝ) < (chooseP n : ℝ) ^ 2 * (g n : ℝ) :=
          mul_lt_mul_of_pos_right hp2_gt hgR_pos
        have hlt2 : x ^ (7 / 10 : ℝ) * (g n : ℝ) < x ^ (7 / 10 : ℝ) * x ^ (3 / 10 : ℝ) := by
          linarith
        exact lt_of_mul_lt_mul_left hlt2 hpow7_pos.le
      exact Finset.mem_Icc.mpr ⟨hg_pos, Nat.le_floor hg_lt.le⟩
    have hinj : Set.InjOn g S₂ := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hbounds : ∀ n ∈ S₂, (chooseP n) ^ 2 * g n = n ∧
          x - y < (chooseP n : ℝ) ^ 2 * (g n : ℝ) ∧ (chooseP n : ℝ) ^ 2 * (g n : ℝ) ≤ x := by
        intro n hn
        have hmul : (chooseP n) ^ 2 * g n = n := Nat.mul_div_cancel' (hchoose n hn).2.2
        have hnIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hcast : (chooseP n : ℝ) ^ 2 * (g n : ℝ) = (n : ℝ) := by exact_mod_cast hmul
        refine ⟨hmul, ?_, ?_⟩
        · rw [hcast]; exact (Nat.floor_lt (by linarith : 0 ≤ x - y)).mp (Finset.mem_Ioc.mp hnIoc).1
        · rw [hcast]; exact (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Ioc.mp hnIoc).2
      obtain ⟨hm1, h1_lo, h1_hi⟩ := hbounds n₁ hn₁
      obtain ⟨hm2, h2_lo, h2_hi⟩ := hbounds n₂ hn₂
      have hk1 : 1 ≤ g n₁ := (Finset.mem_Icc.mp (hmaps n₁ hn₁)).1
      rw [← heq] at h2_lo h2_hi
      have hp_eq : chooseP n₁ = chooseP n₂ :=
        sq_mul_unique_in_short_interval hxpos hy0.le hyx hysq hk1 h1_lo h1_hi h2_lo h2_hi
      rw [← hm1, ← hm2, hp_eq, heq]
    have hcard_le : S₂.card ≤ (Finset.Icc 1 ⌊x ^ (3 / 10 : ℝ)⌋₊).card :=
      Finset.card_le_card_of_injOn g hmaps hinj
    have hcard_eq : (Finset.Icc 1 ⌊x ^ (3 / 10 : ℝ)⌋₊).card = ⌊x ^ (3 / 10 : ℝ)⌋₊ := by
      rw [Nat.card_Icc]; omega
    calc (S₂.card : ℝ) ≤ (⌊x ^ (3 / 10 : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast hcard_eq ▸ hcard_le
      _ ≤ x ^ (3 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hS_le : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le S₁ S₂)
  have h1 : 2 * y / (z : ℝ) ≤ 4 * y / (z : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg z)
  have hnn2 : 0 ≤ x ^ (7 / 20 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hnn3 : 0 ≤ x ^ (3 / 10 : ℝ) := Real.rpow_nonneg hxpos.le _
  linarith

end

end IwaniecLaborde
