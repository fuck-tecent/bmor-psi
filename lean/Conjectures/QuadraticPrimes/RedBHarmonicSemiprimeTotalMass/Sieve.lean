import Mathlib
import Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Refute359fb2bfba7687230b3e5a26
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.BrunControls
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserCost
import Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMass.TypeII

namespace Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux

open Finset Filter
open scoped BigOperators Classical

noncomputable section

section QuadSieve

open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates

/-! ### Section 4: Even-class quadratic density, Brun presieve, and Mertens bin sum -/

def quadEvenDensity (d : ℕ) : ℝ :=
  if d = 0 then 0 else (rho d : ℝ) / (d : ℝ)

def quadEvenMass (D : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ oddModuli D, f d * quadEvenDensity d

def quadPrimesBelow (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p)

def quadPrimesIco (z₀ z : ℕ) : Finset ℕ :=
  (Finset.Ico z₀ z).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p)

def quadEvenProduct (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - quadEvenDensity p)

lemma quadEvenDensity_one : quadEvenDensity 1 = 1 := by
  simp [quadEvenDensity, rho_one]

lemma quadEvenDensity_nonneg (d : ℕ) : 0 ≤ quadEvenDensity d := by
  unfold quadEvenDensity
  split_ifs
  · exact le_rfl
  · positivity

lemma quadEvenDensity_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    quadEvenDensity (m * n) = quadEvenDensity m * quadEvenDensity n := by
  have hmn : m * n ≠ 0 := (Nat.mul_pos hm hn).ne'
  simp only [quadEvenDensity, ite_eq_right hmn, ite_eq_right hm.ne', ite_eq_right hn.ne']
  rw [rho_mul hm hn h, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

lemma quadEvenDensity_prime {p : ℕ} (hp : p.Prime) :
    quadEvenDensity p = (rho p : ℝ) / (p : ℝ) := by
  simp [quadEvenDensity, hp.ne_zero]

lemma rho_prime_le_two_aux {p : ℕ} (hp : p.Prime) : rho p ≤ 2 := by
  rw [rho_prime_formula hp]
  split_ifs <;> decide

lemma prime_ge_five_of_rho_pos {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hrho : 0 < rho p) : 5 ≤ p := by
  by_contra hlt
  push_neg at hlt
  have hp3 : p = 3 ∨ p = 4 := by omega
  rcases hp3 with rfl | rfl
  · have h := rho_prime_formula (p := 3) (by decide)
    have h0 : rho 3 = 0 := by simpa using h
    omega
  · exact (by decide : ¬ Nat.Prime 4) hp

lemma quadEvenDensity_prime_le_two_fifths {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    quadEvenDensity p ≤ 2 / 5 := by
  rw [quadEvenDensity_prime hp]
  by_cases hr : 0 < rho p
  · have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_five_of_rho_pos hp hp2 hr
    have h2 : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two_aux hp
    calc (rho p : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) := div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
  · have h0 : rho p = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div]; norm_num

lemma quadEvenDensity_prime_pos {p : ℕ} (hp : p.Prime) (hrho : 0 < rho p) :
    0 < quadEvenDensity p := by
  rw [quadEvenDensity_prime hp]
  exact div_pos (by exact_mod_cast hrho) (by exact_mod_cast hp.pos)

lemma quadEvenDensity_sub_rootSievePrimeDensity {p : ℕ} (hp : p.Prime) :
    0 ≤ quadEvenDensity p - rootSievePrimeDensity p ∧
    quadEvenDensity p - rootSievePrimeDensity p ≤ 2 / ((p : ℝ) ^ 2) := by
  rw [quadEvenDensity_prime hp]
  unfold rootSievePrimeDensity
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by linarith only [hp0]
  have heq : (rho p : ℝ) / (p : ℝ) - (rho p : ℝ) / ((p : ℝ) + 1) =
      (rho p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1)) := by
    field_simp [hp0.ne', hp1.ne']; ring
  rw [heq]
  constructor
  · positivity
  · have h2 : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_prime_le_two_aux hp
    have hden : (p : ℝ) ^ 2 ≤ (p : ℝ) * ((p : ℝ) + 1) := by nlinarith only [hp0]
    calc (rho p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1))
        ≤ 2 / ((p : ℝ) * ((p : ℝ) + 1)) := div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ 2 / ((p : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden

lemma quadEvenMass_add (D : ℕ) (f g : ArithmeticFunction ℝ) :
    quadEvenMass D (f + g) = quadEvenMass D f + quadEvenMass D g := by
  simp only [quadEvenMass, add_apply, add_mul, Finset.sum_add_distrib]

lemma quadEvenMass_sub (D : ℕ) (f g : ArithmeticFunction ℝ) :
    quadEvenMass D (f - g) = quadEvenMass D f - quadEvenMass D g := by
  simp only [quadEvenMass, sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma quadEvenMass_convolution {A B D : ℕ} (hD : A * B ≤ D)
    {f g : ArithmeticFunction ℝ}
    (hf : ∀ n, ¬ (Odd n ∧ n ≤ A) → f n = 0)
    (hg : ∀ n, ¬ (Odd n ∧ n ≤ B) → g n = 0)
    (hcop : ∀ a b, f a ≠ 0 → g b ≠ 0 → a.Coprime b) :
    quadEvenMass D (f * g) = quadEvenMass A f * quadEvenMass B g := by
  unfold quadEvenMass
  have h1 : ∑ d ∈ oddModuli D, (f * g) d * quadEvenDensity d =
      ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, (f a * quadEvenDensity a) * (g b * quadEvenDensity b) := by
    have hsplit : ∀ d ∈ oddModuli D, (f * g) d * quadEvenDensity d =
        ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B,
          if a * b = d then (f a * quadEvenDensity a) * (g b * quadEvenDensity b) else 0 := by
      intro d hd
      rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdiv_eq : ∑ x ∈ d.divisorsAntidiagonal, f x.1 * g x.2 * quadEvenDensity d =
          ∑ x ∈ d.divisorsAntidiagonal,
            if x.1 ∈ oddModuli A ∧ x.2 ∈ oddModuli B then
              (f x.1 * quadEvenDensity x.1) * (g x.2 * quadEvenDensity x.2) else 0 := by
        apply Finset.sum_congr rfl; intro x hx
        obtain ⟨hxd, hdne⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1ne : x.1 ≠ 0 := left_ne_zero_of_mul (hxd.symm ▸ hdne)
        have hx2ne : x.2 ≠ 0 := right_ne_zero_of_mul (hxd.symm ▸ hdne)
        by_cases hmem : x.1 ∈ oddModuli A ∧ x.2 ∈ oddModuli B
        · rw [ite_eq_left hmem]
          by_cases hfa : f x.1 = 0
          · simp [hfa]
          · by_cases hgb : g x.2 = 0
            · simp [hgb]
            · rw [← hxd, quadEvenDensity_mul (Nat.pos_of_ne_zero hx1ne) (Nat.pos_of_ne_zero hx2ne) (hcop x.1 x.2 hfa hgb)]
              ring
        · rw [ite_eq_right hmem]
          rw [not_and_or] at hmem
          rcases hmem with h1 | h2
          · have hnot : ¬ (Odd x.1 ∧ x.1 ≤ A) := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx1ne, h.2⟩, h.1⟩)
            rw [hf x.1 hnot, zero_mul, zero_mul]
          · have hnot : ¬ (Odd x.2 ∧ x.2 ≤ B) := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx2ne, h.2⟩, h.1⟩)
            rw [hg x.2 hnot, mul_zero, zero_mul]
      rw [hdiv_eq, ← Finset.sum_filter]
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_product, oddModuli, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hab, _⟩, ⟨⟨ha1, haA⟩, haO⟩, ⟨⟨hb1, hbB⟩, hbO⟩⟩
        exact ⟨⟨⟨⟨ha1, haA⟩, haO⟩, ⟨⟨hb1, hbB⟩, hbO⟩⟩, hab⟩
      · rintro ⟨⟨⟨⟨ha1, haA⟩, haO⟩, ⟨⟨hb1, hbB⟩, hbO⟩⟩, hab⟩
        exact ⟨⟨hab, by omega⟩, ⟨⟨ha1, haA⟩, haO⟩, ⟨⟨hb1, hbB⟩, hbO⟩⟩
    calc ∑ d ∈ oddModuli D, (f * g) d * quadEvenDensity d
        = ∑ d ∈ oddModuli D, ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B,
            if a * b = d then (f a * quadEvenDensity a) * (g b * quadEvenDensity b) else 0 :=
          Finset.sum_congr rfl hsplit
      _ = ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, ∑ d ∈ oddModuli D,
            if a * b = d then (f a * quadEvenDensity a) * (g b * quadEvenDensity b) else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a ∈ oddModuli A, ∑ b ∈ oddModuli B, (f a * quadEvenDensity a) * (g b * quadEvenDensity b) := by
          apply Finset.sum_congr rfl; intro a ha
          apply Finset.sum_congr rfl; intro b hb
          have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
          have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
          have hab_mem : a * b ∈ oddModuli D := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos haI.1 hbI.1, (Nat.mul_le_mul haI.2 hbI.2).trans hD⟩,
              (Finset.mem_filter.mp ha).2.mul (Finset.mem_filter.mp hb).2⟩
          rw [Finset.sum_eq_single_of_mem (a * b) hab_mem, ite_eq_left rfl]
          intro d _ hdne; exact ite_eq_right (Ne.symm hdne)
  rw [h1, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]

lemma presievedRosser_quadEvenMass {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    (smallLower smallUpper largeLower largeUpper : ArithmeticFunction ℝ)
    (hsl : HasPrimeSupport P smallLower) (hsu : HasPrimeSupport P smallUpper)
    (hll : HasPrimeSupport Q largeLower) (hlu : HasPrimeSupport Q largeUpper)
    {A B D : ℕ} (hD : A * B ≤ D)
    (hslA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallLower n = 0)
    (hsuA : ∀ n, ¬ (Odd n ∧ n ≤ A) → smallUpper n = 0)
    (hllB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeLower n = 0)
    (hluB : ∀ n, ¬ (Odd n ∧ n ≤ B) → largeUpper n = 0) :
    quadEvenMass D (presievedLower smallLower smallUpper largeLower largeUpper) =
      quadEvenMass A smallUpper * quadEvenMass B largeLower +
        (quadEvenMass A smallLower - quadEvenMass A smallUpper) * quadEvenMass B largeUpper ∧
    quadEvenMass D (presievedUpper smallUpper largeUpper) =
      quadEvenMass A smallUpper * quadEvenMass B largeUpper := by
  have hdiff : ∀ n, ¬ (Odd n ∧ n ≤ A) → (smallLower - smallUpper) n = 0 := by
    intro n hn; rw [sub_apply, hslA n hn, hsuA n hn, sub_zero]
  have hps_sub : HasPrimeSupport P (smallLower - smallUpper) := by
    intro n hn p hp
    by_cases h : smallLower n = 0
    · apply hsu n _ hp; intro h2; exact hn (by simp [sub_apply, h, h2])
    · exact hsl n h hp
  have h₁ := quadEvenMass_convolution hD hsuA hllB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hll)
  have h₂ := quadEvenMass_convolution hD hdiff hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hps_sub hlu)
  have h₃ := quadEvenMass_convolution hD hsuA hluB
    (fun _ _ => coprime_of_disjoint_prime_support hPQ hsu hlu)
  refine ⟨?_, h₃⟩
  rw [presievedLower, quadEvenMass_add, h₁, h₂, quadEvenMass_sub]

/-- `quadEvenMass` of `brunBlockWeight` equals the `FareyBrun.box` product for `quadEvenDensity`. -/
lemma brunBlockWeight_quadEvenMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    quadEvenMass U (brunBlockWeight P k) = FareyBrun.box P quadEvenDensity k := by
  have hodd_prod : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih => rw [Finset.prod_insert hp]; exact (hs p (Finset.mem_insert_self _ _)).mul (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
  have hsum : quadEvenMass U (brunBlockWeight P k) =
      ∑ f ∈ choices P k, if selectedProduct f ∈ oddModuli U then sign f * quadEvenDensity (selectedProduct f) else 0 := by
    unfold quadEvenMass
    have hstep : ∀ n ∈ oddModuli U, brunBlockWeight P k n * quadEvenDensity n =
        ∑ f ∈ choices P k, (if selectedProduct f = n then sign f else 0) * quadEvenDensity n := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      change (if n = 0 then 0 else ∑ f ∈ choices P k, if selectedProduct f = n then sign f else 0) * quadEvenDensity n = _
      rw [ite_eq_right hn0, Finset.sum_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    by_cases hmem : selectedProduct f ∈ oddModuli U
    · rw [Finset.sum_eq_single_of_mem _ hmem, ite_eq_left hmem, ite_eq_left rfl]
      intro n _ hne; simp [Ne.symm hne]
    · rw [ite_eq_right hmem]
      apply Finset.sum_eq_zero; intro n hn
      have hne : selectedProduct f ≠ n := fun e => hmem (e ▸ hn)
      simp [hne]
  rw [hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply Finset.sum_congr rfl; intro f hf
  have hpr := selected_primes (fun j p hp => (hP j p hp).1) hf
  have hodd : ∀ p ∈ selected f, Odd p := fun p hp => by
    obtain ⟨j, _, hpf⟩ := Finset.mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  have hmem : selectedProduct f ∈ oddModuli U := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨selectedProduct_pos (fun j p hp => (hP j p hp).1) hf,
      by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩,
      hodd_prod _ hodd⟩
  rw [ite_eq_left hmem]
  have hmult : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      quadEvenDensity (∏ p ∈ s, p) = ∏ p ∈ s, quadEvenDensity p := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [quadEvenDensity_one]
    | insert p s hp ih =>
      have hps : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hpp := hs p (Finset.mem_insert_self _ _)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hps q hq)).mpr (fun e => hp (e ▸ hq))
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        quadEvenDensity_mul hpp.pos (Finset.prod_pos fun q hq => (hps q hq).pos) hcop, ih hps]
  have hdis' : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := fun j _ k' _ hjk =>
    Finset.disjoint_left.mpr fun p hpj hpk =>
      Finset.disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k').1 hpk)
  rw [show quadEvenDensity (selectedProduct f) = ∏ j, ∏ p ∈ f j, quadEvenDensity p by
    unfold selectedProduct; rw [hmult _ hpr]; unfold selected; exact Finset.prod_biUnion hdis']

lemma brunWeights_quadEvenMass_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ 2 < p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ U) (e : ℝ)
    (htail : (∑ j, ((∑ p ∈ P j, quadEvenDensity p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - quadEvenDensity p))) ≤ e) :
    let V := ∏ j, ∏ p ∈ P j, (1 - quadEvenDensity p)
    V * (1 - e * Real.exp e) ≤ quadEvenMass U (brunLowerWeight P r) ∧
      quadEvenMass U (brunUpperWeight P r) ≤ V * Real.exp e ∧
      V ≤ quadEvenMass U (brunUpperWeight P r) ∧
      quadEvenMass U (brunLowerWeight P r) ≤ quadEvenMass U (brunUpperWeight P r) := by
  have hPodd : ∀ j p, p ∈ P j → p.Prime ∧ Odd p := fun j p hp =>
    ⟨(hP j p hp).1, Nat.odd_iff.mpr ((hP j p hp).1.eq_two_or_odd.resolve_left (by have := (hP j p hp).2; omega))⟩
  have hw : ∀ j p, p ∈ P j → 0 ≤ quadEvenDensity p ∧ quadEvenDensity p < 1 := fun j p hp =>
    ⟨quadEvenDensity_nonneg p, (quadEvenDensity_prime_le_two_fifths (hP j p hp).1 (hP j p hp).2).trans_lt (by norm_num)⟩
  let k := fun j => 2 * r j
  have hmono : ∀ l : ι → ℕ, (∀ j, l j ≤ 2 * r j + 1) → (∏ j, B j ^ l j) ≤ U := fun l hl =>
    (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (zero_le_one.trans (hB j)) _)
      (fun j _ => pow_le_pow_right₀ (hB j) (hl j))).trans hbudget
  have hbase := brunBlockWeight_quadEvenMass P k hPodd hdisj U B hB hbound (hmono k fun j => Nat.le_succ _)
  have hstep : ∀ j : ι, quadEvenMass U (brunBlockWeight P (Function.update k j (k j + 1))) =
      FareyBrun.box P quadEvenDensity (Function.update k j (k j + 1)) := fun j =>
    brunBlockWeight_quadEvenMass P _ hPodd hdisj U B hB hbound
      (hmono _ fun i => by
        by_cases hi : i = j
        · subst i; simp [k]
        · simp [Function.update_of_ne hi, k])
  have hLower : quadEvenMass U (brunLowerWeight P r) = FareyBrun.lower P quadEvenDensity r := by
    change (∑ d ∈ oddModuli U, (brunBlockWeight P k d - ∑ j,
      (brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d)) * quadEvenDensity d) = _
    simp_rw [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hs : (∑ j, ∑ d ∈ oddModuli U,
        ((brunBlockWeight P k d - brunBlockWeight P (Function.update k j (k j + 1)) d) * quadEvenDensity d)) =
        ∑ j, (quadEvenMass U (brunBlockWeight P k) - quadEvenMass U (brunBlockWeight P (Function.update k j (k j + 1)))) := by
      apply Finset.sum_congr rfl; intro j _
      simp_rw [sub_mul]; exact Finset.sum_sub_distrib _ _
    rw [hs]
    change quadEvenMass U (brunBlockWeight P k) - ∑ j, _ = _
    simp only [hbase, hstep, FareyBrun.lower, k]
  have hUpper : quadEvenMass U (brunUpperWeight P r) = FareyBrun.box P quadEvenDensity k := hbase
  rw [hLower, hUpper]
  have hprod : ∀ j : ι, 0 ≤ ∏ p ∈ P j, (1 - quadEvenDensity p) := fun j =>
    Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hw j p hp).2.le
  have hloc : ∀ j : ι, (∏ p ∈ P j, (1 - quadEvenDensity p)) ≤ truncation (P j) quadEvenDensity (2 * r j) := fun j => by
    simpa [pow_mul, sub_nonneg] using
      (bonferroni (P j) quadEvenDensity (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (2 * r j)).1
  refine ⟨FareyBrun.lower_model P r quadEvenDensity hw e htail, ?_, ?_, ?_⟩
  · exact (product_truncation_upper P quadEvenDensity hw r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) (Finset.prod_nonneg fun j _ => hprod j))
  · exact Finset.prod_le_prod₀ (fun j _ => hprod j) (fun j _ => hloc j)
  · rw [FareyBrun.lower_as_error]
    exact sub_le_self _ (Finset.sum_nonneg fun j _ => mul_nonneg
      (elementary_nonneg _ _ (fun p hp => (hw j p hp).1) _)
      (Finset.prod_nonneg fun i _ => (hprod i).trans (hloc i)))

lemma quadEvenDensity_mertens_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p), quadEvenDensity p) -
        Real.log (Real.log b / Real.log a)| ≤ C / Real.log a := by
  obtain ⟨C₀, hC₀, hM⟩ := root_sieve_mertens_interval_abs
  refine ⟨C₀ + 4, by linarith only [hC₀], fun a b ha hab => ?_⟩
  have ha1 : 1 < a := by linarith only [ha]
  have hla : 0 < Real.log a := Real.log_pos ha1
  have h2_le_a : 2 ≤ ⌊a⌋₊ := Nat.le_floor ha
  have hsame : ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p), rootSievePrimeDensity p =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, rootSievePrimeDensity p := by
    apply Finset.sum_subset (fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
    intro p hp hnot
    have hpI := (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_filter.mp hp).2
    have hp2 : 2 < p := by have := (Finset.mem_Ioc.mp hpI).1; omega
    have hr0 : rho p = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hpI, hpP, hp2, Nat.pos_of_ne_zero hne⟩)
    simp [rootSievePrimeDensity, hr0]
  have hdiff : |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p), quadEvenDensity p) -
      (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, rootSievePrimeDensity p)| ≤ 4 / Real.log a := by
    rw [← hsame, ← Finset.sum_sub_distrib]
    have hnn : ∀ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p),
        0 ≤ quadEvenDensity p - rootSievePrimeDensity p := fun p hp =>
      (quadEvenDensity_sub_rootSievePrimeDensity (Finset.mem_filter.mp hp).2.1).1
    rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
    calc ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p),
            (quadEvenDensity p - rootSievePrimeDensity p)
        ≤ ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (2 : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum fun p hp => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          rw [← div_eq_mul_inv]; exact (quadEvenDensity_sub_rootSievePrimeDensity (Finset.mem_filter.mp hp).2.1).2
      _ = 2 * ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ((p : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 / (⌊a⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by omega)) (by norm_num)
      _ ≤ 4 / Real.log a := by
          have ha_fl : a / 2 ≤ (⌊a⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one a, ha]
          have hlog_le : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith only [ha])).trans (by linarith)
          have hfl_pos : (0 : ℝ) < (⌊a⌋₊ : ℝ) := by linarith only [ha, ha_fl]
          rw [mul_one_div, div_le_div_iff₀ hfl_pos hla]
          nlinarith only [ha_fl, hlog_le, hla]
  have hMab := hM a b ha hab
  have htri : |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p), quadEvenDensity p) -
      Real.log (Real.log b / Real.log a)| ≤
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p), quadEvenDensity p) -
        (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, rootSievePrimeDensity p)| +
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, rootSievePrimeDensity p) -
        Real.log (Real.log b / Real.log a)| := abs_sub_le _ _ _
  calc _ ≤ 4 / Real.log a + C₀ / Real.log a := by linarith only [htri, hdiff, hMab]
    _ = (C₀ + 4) / Real.log a := by ring

/-- Small-prime Brun presieve on `quadPrimesBelow z₀` with arbitrarily small relative error `ε > 0`. -/
lemma quadBrun_presieve {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ (z₀ U : ℕ), 3 ≤ z₀ → ((z₀ : ℝ) ^ (8 * ((L : ℝ) + 1))) ≤ (U : ℝ) →
      ∃ sL sU : ArithmeticFunction ℝ,
        HasPrimeSupport (quadPrimesBelow z₀) sL ∧
        HasPrimeSupport (quadPrimesBelow z₀) sU ∧
        (∀ n, ¬ (Odd n ∧ n ≤ U) → sL n = 0 ∧ sU n = 0) ∧
        (∀ n, |sL n| ≤ 1 ∧ |sU n| ≤ 1) ∧
        (∀ m, m ≠ 0 →
          divisorSum sL m ≤ sieveSetIndicator (quadPrimesBelow z₀) m ∧
          sieveSetIndicator (quadPrimesBelow z₀) m ≤ divisorSum sU m) ∧
        let V := quadEvenProduct (quadPrimesBelow z₀)
        V * (1 - ε * Real.exp ε) ≤ quadEvenMass U sL ∧
        quadEvenMass U sU ≤ V * Real.exp ε ∧
        V ≤ quadEvenMass U sU ∧
        quadEvenMass U sL ≤ quadEvenMass U sU := by
  obtain ⟨CM, hCM, hM⟩ := quadEvenDensity_mertens_interval
  let Cblock : ℝ := Real.log 2 + CM / Real.log 2 + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCblock : 0 ≤ Cblock := by dsimp [Cblock]; positivity
  obtain ⟨L₀, hL₀⟩ := brun_tail_arbitrarily_small Cblock ε hCblock hε
  refine ⟨L₀, fun z₀ U hz₀ hbudget => ?_⟩
  have hz₀R : (3 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
  have hz₀1 : (1 : ℝ) ≤ (z₀ : ℝ) := by linarith only [hz₀R]
  have hlogz : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by linarith only [hz₀R])
  -- Choose M so that `FareyBrun.edge z₀ M < 2`
  obtain ⟨M, hM_big⟩ := exists_nat_ge (Real.log (z₀ : ℝ) / Real.log 2 + 1)
  have hedge_M : FareyBrun.edge (z₀ : ℝ) M < 2 := by
    unfold FareyBrun.edge
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_lt_exp.mpr
    have h2pow : (M : ℝ) < (2 : ℝ) ^ M := by
      have : M < 2 ^ M := Nat.lt_two_pow_self
      exact_mod_cast this
    have h1 : Real.log (z₀ : ℝ) < (M : ℝ) * Real.log 2 := by
      have h := (div_le_iff₀ hlog2).mp (by linarith only [hM_big] : Real.log (z₀ : ℝ) / Real.log 2 ≤ (M : ℝ) - 1)
      linarith only [h, hlog2]
    rw [div_lt_iff₀ (by positivity)]
    have h2eq : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    rw [h2eq]
    nlinarith only [h1, h2pow, hlog2]
  let P : Fin M → Finset ℕ := fun j =>
    (quadPrimesBelow z₀).filter (fun p =>
      FareyBrun.edge (z₀ : ℝ) (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge (z₀ : ℝ) j.val)
  let r : Fin M → ℕ := fun j => L₀ + j.val
  have hP_sub : ∀ j, P j ⊆ quadPrimesBelow z₀ := fun j => Finset.filter_subset _ _
  have hP_prop : ∀ j p, p ∈ P j → p.Prime ∧ 2 < p := fun j p hp => by
    have h := (Finset.mem_filter.mp (hP_sub j hp)).2
    exact ⟨h.1, h.2.1⟩
  have hP_odd : ∀ j p, p ∈ P j → p.Prime ∧ Odd p := fun j p hp =>
    ⟨(hP_prop j p hp).1, Nat.odd_iff.mpr ((hP_prop j p hp).1.eq_two_or_odd.resolve_left (by have := (hP_prop j p hp).2; omega))⟩
  have hdisj : Pairwise (fun i j : Fin M => Disjoint (P i) (P j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (Finset.mem_filter.mp hpi).2
    have hj := (Finset.mem_filter.mp hpj).2
    have hedge_anti : ∀ a b : ℕ, a ≤ b → FareyBrun.edge (z₀ : ℝ) b ≤ FareyBrun.edge (z₀ : ℝ) a := fun a b hab => by
      unfold FareyBrun.edge
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_left hlogz.le (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have := hedge_anti (i.val + 1) j.val (by omega); linarith only [hi.1, hj.2, this]
    · have := hedge_anti (j.val + 1) i.val (by omega); linarith only [hj.1, hi.2, this]
  have hunion : Finset.univ.biUnion P = quadPrimesBelow z₀ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact hP_sub j hj
    · intro hp
      have hp_lt : (p : ℝ) ≤ FareyBrun.edge (z₀ : ℝ) 0 := by
        unfold FareyBrun.edge; simp only [pow_zero, div_one, Real.exp_log (by linarith only [hz₀R] : (0 : ℝ) < (z₀ : ℝ))]
        exact_mod_cast (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
      have hp_gt : FareyBrun.edge (z₀ : ℝ) M < (p : ℝ) := by
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
        linarith only [hedge_M, hp2]
      have hex : ∃ j : Fin M, FareyBrun.edge (z₀ : ℝ) (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge (z₀ : ℝ) j.val := by
        by_contra hall
        push_neg at hall
        have hind : ∀ k : ℕ, k ≤ M → (p : ℝ) ≤ FareyBrun.edge (z₀ : ℝ) k := by
          intro k hk
          induction k with
          | zero => exact hp_lt
          | succ k ih =>
            by_contra hgt; push Not at hgt
            linarith only [ih (by omega), hall ⟨k, by omega⟩ hgt]
        linarith only [hind M le_rfl, hp_gt]
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨hp, hj⟩⟩
  have hB_ge1 : ∀ j : Fin M, 1 ≤ FareyBrun.edge (z₀ : ℝ) j.val := fun j => by
    unfold FareyBrun.edge; exact Real.one_le_exp (by positivity)
  have hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ FareyBrun.edge (z₀ : ℝ) j.val := fun j p hp =>
    (Finset.mem_filter.mp hp).2.2
  have hbud_M : (∏ j : Fin M, FareyBrun.edge (z₀ : ℝ) j.val ^ (2 * r j + 1)) ≤ (U : ℝ) :=
    (brun_geometric_budget (z₀ : ℝ) hz₀1 L₀ M).trans hbudget
  have hblock_sum : ∀ j : Fin M, (∑ p ∈ P j, quadEvenDensity p) ≤ Cblock := by
    intro j
    let a := max (2 : ℝ) (FareyBrun.edge (z₀ : ℝ) (j.val + 1))
    let b := max (2 : ℝ) (FareyBrun.edge (z₀ : ℝ) j.val)
    have ha2 : 2 ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le_max_left 2 (by
      unfold FareyBrun.edge; apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_left hlogz.le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)))
    have hlog_ratio : Real.log (Real.log b / Real.log a) ≤ Real.log 2 := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith only [ha2])
      have hratio : Real.log b / Real.log a ≤ 2 := by
        rw [div_le_iff₀ hla]
        by_cases hb : FareyBrun.edge (z₀ : ℝ) j.val ≤ 2
        · have hb2 : b = 2 := max_eq_left hb
          have ha_ge : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha2
          rw [hb2]; linarith only [ha_ge, hlog2]
        · push_neg at hb
          have hb_eq : b = FareyBrun.edge (z₀ : ℝ) j.val := max_eq_right hb.le
          rw [hb_eq]; unfold FareyBrun.edge; rw [Real.log_exp]
          have ha_ge : Real.log (z₀ : ℝ) / (2 : ℝ) ^ (j.val + 1) ≤ Real.log a := by
            have h1 : FareyBrun.edge (z₀ : ℝ) (j.val + 1) ≤ a := le_max_right _ _
            have h2 := Real.log_le_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at h2
          rw [pow_succ, ← div_div] at ha_ge
          linarith only [ha_ge]
      exact Real.log_le_log (div_pos (Real.log_pos (by linarith only [ha2, hab])) hla) hratio
    have hsub : P j ⊆ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => p.Prime ∧ 2 < p ∧ 0 < rho p) := by
      intro p hp
      have hq := Finset.mem_filter.mp (hP_sub j hp)
      have hbounds := (Finset.mem_filter.mp hp).2
      have hp_gt_a : a < (p : ℝ) := max_lt (by exact_mod_cast hq.2.2.1) hbounds.1
      have hp_le_b : (p : ℝ) ≤ b := hbounds.2.trans (le_max_right _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hp_le_b⟩, hq.2⟩
      by_contra hle; push_neg at hle
      have h1 : (p : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hle
      linarith only [h1, Nat.floor_le (by linarith only [ha2] : (0 : ℝ) ≤ a), hp_gt_a]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => quadEvenDensity_nonneg p
    have h2 := (le_abs_self _).trans (hM a b ha2 hab)
    have hCM_le : CM / Real.log a ≤ CM / Real.log 2 :=
      div_le_div_of_nonneg_left hCM.le hlog2 (Real.log_le_log (by norm_num) ha2)
    dsimp [Cblock]; linarith only [h1, h2, hlog_ratio, hCM_le]
  have htail_bd : (∑ j : Fin M, ((∑ p ∈ P j, quadEvenDensity p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
      (∏ p ∈ P j, (1 - quadEvenDensity p))) ≤ ε := by
    have hw_half : ∀ j p, p ∈ P j → 0 ≤ quadEvenDensity p ∧ quadEvenDensity p ≤ 1 / 2 := fun j p hp =>
      ⟨quadEvenDensity_nonneg p, (quadEvenDensity_prime_le_two_fifths (hP_prop j p hp).1 (hP_prop j p hp).2).trans (by norm_num)⟩
    exact hL₀ M P quadEvenDensity hw_half hblock_sum
  refine ⟨brunLowerWeight P r, brunUpperWeight P r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn p hp; by_contra hnot; exact hn (brunWeights_primeSupport P r (fun j p h => (hP_prop j p h).1) hp (hunion.symm ▸ hnot)).1
  · intro n hn p hp; by_contra hnot; exact hn (brunWeights_primeSupport P r (fun j p h => (hP_prop j p h).1) hp (hunion.symm ▸ hnot)).2
  · exact brunWeights_supported P r hP_odd hdisj U _ hB_ge1 hbound hbud_M
  · intro n; exact ⟨brunLowerWeight_abs_le_one P r (fun j p h => (hP_prop j p h).1) hdisj n,
      brunBlockWeight_abs_le_one P _ (fun j p h => (hP_prop j p h).1) hdisj n⟩
  · intro m hm
    have hpt := brunWeights_pointwise P r (fun j p h => (hP_prop j p h).1) hm
    have hiff : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ (∀ p ∈ quadPrimesBelow z₀, ¬ p ∣ m) := by
      rw [← hunion]; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
      exact ⟨fun h p j hp => h j p hp, fun h j p hp => h p j hp⟩
    simpa only [sieveSetIndicator, hiff] using hpt
  · have hV_eq : (∏ j : Fin M, ∏ p ∈ P j, (1 - quadEvenDensity p)) = quadEvenProduct (quadPrimesBelow z₀) := by
      unfold quadEvenProduct; rw [← hunion, Finset.prod_biUnion (fun i _ j _ hij => hdisj hij)]
    have hbd := brunWeights_quadEvenMass_bounds P r hP_prop hdisj U _ hB_ge1 hbound hbud_M ε htail_bd
    rwa [hV_eq] at hbd

/-! ### Section 5: Quadratic `BoundingSieve` and Rosser lower / upper main terms -/

def quadEvenDensityAF : ArithmeticFunction ℝ :=
  ⟨quadEvenDensity, by simp [quadEvenDensity]⟩

def quadEvenSieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) : BoundingSieve where
  support := (Finset.Icc 1 (∏ p ∈ P, p)).filter fun n => n.Coprime (∏ p ∈ P, p)
  prodPrimes := ∏ p ∈ P, p
  prodPrimes_squarefree := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [Nat.primeFactors_prod fun p h => (hp p h).1] at h
  weights _ := 1
  weights_nonneg _ := zero_le_one
  totalMass := 1
  nu := quadEvenDensityAF
  nu_mult := by
    refine ⟨quadEvenDensity_one, fun {a b} hab => ?_⟩
    change quadEvenDensity (a * b) = quadEvenDensity a * quadEvenDensity b
    by_cases ha : a = 0
    · subst ha; simp [quadEvenDensity]
    · by_cases hb : b = 0
      · subst hb; simp [quadEvenDensity]
      · exact quadEvenDensity_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab
  nu_pos_of_prime p h hd := by
    have h₀ := Finset.prod_pos fun q hq => (hp q hq).1.pos
    have hm := Nat.mem_primeFactors.mpr ⟨h, hd, h₀.ne'⟩
    rw [Nat.primeFactors_prod fun q hq => (hp q hq).1] at hm
    exact quadEvenDensity_prime_pos h (hp p hm).2.2
  nu_lt_one_of_prime p h hd := by
    have h₀ := Finset.prod_pos fun q hq => (hp q hq).1.pos
    have hm := Nat.mem_primeFactors.mpr ⟨h, hd, h₀.ne'⟩
    rw [Nat.primeFactors_prod fun q hq => (hp q hq).1] at hm
    exact (quadEvenDensity_prime_le_two_fifths h (hp p hm).2.1).trans_lt (by norm_num : (2 : ℝ) / 5 < 1)

lemma quadEvenSieve_local_product :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p),
      HasDimensionOneLocalProductBound (quadEvenSieve P hp) K := by
  obtain ⟨K₀, hK₀, hloc⟩ := root_sieve_local_product
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Cexp : ℝ := 12 * Real.exp 6
  let K : ℝ := K₀ + Cexp + K₀ * Cexp / Real.log 2
  refine ⟨K, ?_, ?_⟩
  · dsimp [K]
    have h1 : 0 ≤ Cexp := by positivity
    have h2 : 0 ≤ K₀ * Cexp / Real.log 2 := by positivity
    linarith only [hK₀, h1, h2]
  intro P hp a b ha hab
  have hf : (quadEvenSieve P hp).prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf]
  let B := P.filter fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b
  have hB_prop : ∀ p ∈ B, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b := fun p hp' =>
    ⟨(hp p (Finset.mem_filter.mp hp').1).1, (Finset.mem_filter.mp hp').2⟩
  have hbase := hloc B a b ha hab hB_prop
  have hpt : ∀ p ∈ B, (1 - quadEvenDensity p)⁻¹ ≤
      (1 - rootSievePrimeDensity p)⁻¹ * Real.exp (4 / ((p : ℝ) ^ 2)) := by
    intro p hp'
    have hpp := (hp p (Finset.mem_filter.mp hp').1)
    have h1 := quadEvenDensity_prime_le_two_fifths hpp.1 hpp.2.1
    have hsub := quadEvenDensity_sub_rootSievePrimeDensity hpp.1
    have hpos1 : 0 < 1 - quadEvenDensity p := by linarith only [h1]
    have hpos2 : 0 < 1 - rootSievePrimeDensity p := by linarith only [h1, hsub.1]
    have hratio : (1 - rootSievePrimeDensity p) / (1 - quadEvenDensity p) ≤ 1 + 4 / ((p : ℝ) ^ 2) := by
      rw [div_le_iff₀ hpos1]
      have h12 : (1 / 2 : ℝ) ≤ 1 - quadEvenDensity p := by linarith only [h1]
      have hdiff_le : (1 - rootSievePrimeDensity p) - (1 - quadEvenDensity p) ≤ 2 / ((p : ℝ) ^ 2) := by
        linarith only [hsub.2]
      have hmul : 2 / ((p : ℝ) ^ 2) ≤ (4 / ((p : ℝ) ^ 2)) * (1 - quadEvenDensity p) := by
        have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
        rw [show (2 : ℝ) / ((p : ℝ) ^ 2) = 2 * (1 / ((p : ℝ) ^ 2)) by ring,
            show (4 : ℝ) / ((p : ℝ) ^ 2) = 4 * (1 / ((p : ℝ) ^ 2)) by ring]
        nlinarith only [h12, hnn]
      linarith only [hdiff_le, hmul]
    have hexp : 1 + 4 / ((p : ℝ) ^ 2) ≤ Real.exp (4 / ((p : ℝ) ^ 2)) := by
      linarith only [Real.add_one_le_exp (4 / ((p : ℝ) ^ 2))]
    have h2 : (1 - quadEvenDensity p)⁻¹ = (1 - rootSievePrimeDensity p)⁻¹ *
        ((1 - rootSievePrimeDensity p) / (1 - quadEvenDensity p)) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hratio.trans hexp) (inv_nonneg.mpr hpos2.le)
  have hsum_sq : (∑ p ∈ B, 4 / ((p : ℝ) ^ 2)) ≤ 12 / a := by
    have ha_fl : 1 ≤ ⌊a⌋₊ - 1 := by have : 2 ≤ ⌊a⌋₊ := Nat.le_floor ha; omega
    have hsub : B ⊆ Finset.Ioc (⌊a⌋₊ - 1) ⌈b⌉₊ := by
      intro p hp'
      have hmem := (Finset.mem_filter.mp hp').2
      have h1 : ⌊a⌋₊ - 1 < p := by
        have hfl : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith only [ha])
        have : (⌊a⌋₊ : ℝ) ≤ (p : ℝ) := hfl.trans hmem.1
        have : ⌊a⌋₊ ≤ p := by exact_mod_cast this
        omega
      exact Finset.mem_Ioc.mpr ⟨h1, by exact_mod_cast hmem.2.le.trans (Nat.le_ceil b)⟩
    have h1 : ∑ p ∈ B, 4 / ((p : ℝ) ^ 2) ≤ 4 * ∑ p ∈ Finset.Ioc (⌊a⌋₊ - 1) ⌈b⌉₊, ((p : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p _ => by rw [div_eq_mul_inv]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have h2 := sum_inv_sq_Ioc_le (B := ⌈b⌉₊) ha_fl
    have h3 : a / 3 ≤ ((⌊a⌋₊ - 1 : ℕ) : ℝ) := by
      have hfl2 : 2 ≤ ⌊a⌋₊ := Nat.le_floor ha
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hlt := Nat.lt_floor_add_one a
      by_cases ha3 : 3 ≤ a
      · linarith only [hlt, ha3]
      · have hflR : (2 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hfl2
        linarith only [hflR, ha3]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (by
      rw [mul_one_div, div_le_div_iff₀ (by exact_mod_cast ha_fl) (by linarith only [ha])]
      linarith only [h3]))
  have hla : 0 < Real.log a := Real.log_pos (by linarith only [ha])
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith only [ha, hab])
  have hexp_le : Real.exp (12 / a) ≤ 1 + Cexp / Real.log a := by
    have h12 : 12 / a ≤ 6 := by rw [div_le_iff₀ (by linarith only [ha])]; linarith only [ha]
    have hmv : Real.exp (12 / a) - 1 ≤ (12 / a) * Real.exp 6 := by
      have h1 := Real.add_one_le_exp (-(12 / a))
      -- Better: `Real.exp t - 1 ≤ t * Real.exp t` for `0 ≤ t`!
      have h2 := Real.add_one_le_exp (-(12 / a))
      have h3 : 1 - 12 / a ≤ Real.exp (-(12 / a)) := by linarith only [h2]
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (12 / a)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
      have h5 : Real.exp (12 / a) - 1 ≤ (12 / a) * Real.exp (12 / a) := by linarith only [h4]
      exact h5.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) (by positivity))
    have hloga : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith only [ha])).trans (by linarith)
    have hdiv : (12 / a) * Real.exp 6 ≤ Cexp / Real.log a := by
      dsimp [Cexp]; rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hla hloga
    linarith only [hmv, hdiv]
  have hprod_le : (∏ p ∈ B, (1 - quadEvenDensity p)⁻¹) ≤
      (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * (1 + Cexp / Real.log a) := by
    calc ∏ p ∈ B, (1 - quadEvenDensity p)⁻¹
        ≤ ∏ p ∈ B, ((1 - rootSievePrimeDensity p)⁻¹ * Real.exp (4 / ((p : ℝ) ^ 2))) :=
          Finset.prod_le_prod₀ (fun p hp' => by
            have := quadEvenDensity_prime_le_two_fifths (hp p (Finset.mem_filter.mp hp').1).1 (hp p (Finset.mem_filter.mp hp').1).2.1
            exact inv_nonneg.mpr (by linarith only [this])) hpt
      _ = (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * (∏ p ∈ B, Real.exp (4 / ((p : ℝ) ^ 2))) :=
          Finset.prod_mul_distrib
      _ = (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * Real.exp (∑ p ∈ B, 4 / ((p : ℝ) ^ 2)) := by
          rw [Real.exp_sum]
      _ ≤ (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * Real.exp (12 / a) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_sq)
          exact Finset.prod_nonneg fun p hp' => by
            have h1 := quadEvenDensity_prime_le_two_fifths (hp p (Finset.mem_filter.mp hp').1).1 (hp p (Finset.mem_filter.mp hp').1).2.1
            have h2 := (quadEvenDensity_sub_rootSievePrimeDensity (hp p (Finset.mem_filter.mp hp').1).1).1
            exact inv_nonneg.mpr (by linarith only [h1, h2])
      _ ≤ (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * (1 + Cexp / Real.log a) :=
          mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg fun p hp' => by
            have h1 := quadEvenDensity_prime_le_two_fifths (hp p (Finset.mem_filter.mp hp').1).1 (hp p (Finset.mem_filter.mp hp').1).2.1
            have h2 := (quadEvenDensity_sub_rootSievePrimeDensity (hp p (Finset.mem_filter.mp hp').1).1).1
            exact inv_nonneg.mpr (by linarith only [h1, h2]))
  change (∏ p ∈ B, (1 - quadEvenDensity p)⁻¹) ≤ Real.log b / Real.log a * (1 + K / Real.log a)
  refine hprod_le.trans ?_
  calc (∏ p ∈ B, (1 - rootSievePrimeDensity p)⁻¹) * (1 + Cexp / Real.log a)
      ≤ (Real.log b / Real.log a * (1 + K₀ / Real.log a)) * (1 + Cexp / Real.log a) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = Real.log b / Real.log a * (1 + (K₀ + Cexp + K₀ * Cexp / Real.log a) / Real.log a) := by
        field_simp [hla.ne']; ring
    _ ≤ Real.log b / Real.log a * (1 + K / Real.log a) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hlb hla.le)
        have hloga_ge : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
        have hKC : K₀ * Cexp / Real.log a ≤ K₀ * Cexp / Real.log 2 :=
          div_le_div_of_nonneg_left (by positivity) hlog2 hloga_ge
        have hnum : K₀ + Cexp + K₀ * Cexp / Real.log a ≤ K := by dsimp [K]; linarith only [hKC]
        have hdiv := div_le_div_of_nonneg_right hnum hla.le
        linarith only [hdiv]

lemma quadEvenProduct_ge_inv_log :
    ∃ cV : ℝ, 0 < cV ∧ ∀ z : ℕ, 3 ≤ z → cV / Real.log (z : ℝ) ≤ quadEvenProduct (quadPrimesBelow z) := by
  obtain ⟨K, hK, hloc⟩ := quadEvenSieve_local_product
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let cV : ℝ := Real.log 2 / (1 + K / Real.log 2)
  refine ⟨cV, by dsimp [cV]; positivity, fun z hz => ?_⟩
  have hp : ∀ p ∈ quadPrimesBelow z, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
  have hbound := hloc (quadPrimesBelow z) hp 2 (z : ℝ) le_rfl (by exact_mod_cast (show 2 ≤ z by omega))
  have hf : (quadEvenSieve (quadPrimesBelow z) hp).prodPrimes.primeFactors = quadPrimesBelow z :=
    Nat.primeFactors_prod fun p h => (hp p h).1
  rw [hf] at hbound
  have hfilt : (quadPrimesBelow z).filter (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (z : ℝ)) = quadPrimesBelow z := by
    apply Finset.filter_eq_self.mpr; intro p h
    exact ⟨by exact_mod_cast (hp p h).2.1.le, by exact_mod_cast Finset.mem_range.mp (Finset.mem_filter.mp h).1⟩
  rw [hfilt] at hbound
  have hinv_eq : (∏ p ∈ quadPrimesBelow z, (1 - quadEvenDensity p)⁻¹) = (quadEvenProduct (quadPrimesBelow z))⁻¹ := by
    unfold quadEvenProduct
    exact Finset.prod_inv_distrib (s := quadPrimesBelow z) (f := fun p => 1 - quadEvenDensity p)
  change (∏ p ∈ quadPrimesBelow z, (1 - quadEvenDensity p)⁻¹) ≤ Real.log (z : ℝ) / Real.log 2 * (1 + K / Real.log 2) at hbound
  rw [hinv_eq] at hbound
  have hVpos : 0 < quadEvenProduct (quadPrimesBelow z) :=
    Finset.prod_pos fun p h => by linarith only [quadEvenDensity_prime_le_two_fifths (hp p h).1 (hp p h).2.1]
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hstep := inv_anti₀ (inv_pos.mpr hVpos) hbound
  rw [inv_inv] at hstep
  refine (le_of_eq ?_).trans hstep
  dsimp [cV]; field_simp [hlog2.ne', hlogz.ne', (show 0 < 1 + K / Real.log 2 by positivity).ne']

lemma quadEvenSieve_mainSum_eq_quadEvenMass (P : Finset ℕ) (D : ℕ) (t : Bool)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) :
    (quadEvenSieve P hp).mainSum (rosserArithmeticWeight P D t) =
      quadEvenMass D (rosserArithmeticWeight P D t) := by
  let W := ∏ p ∈ P, p
  let f := rosserArithmeticWeight P D t
  have hprime (p : ℕ) (hp' : p ∈ P) : p.Prime ∧ Odd p :=
    ⟨(hp p hp').1, Nat.odd_iff.mpr ((hp p hp').1.eq_two_or_odd.resolve_left (by have := (hp p hp').2.1; omega))⟩
  have hcover (d : ℕ) (hd : f d ≠ 0) : d ∈ W.divisors ∧ d ∈ oddModuli D := by
    have hs := rosserArithmeticWeight_support P D t hprime hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs.1).1
      (Finset.prod_pos fun p h => (hp p h).1.pos)
    exact ⟨hs.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hs.2.2.1.le⟩, hs.2.1⟩⟩
  unfold BoundingSieve.mainSum quadEvenMass
  change (∑ d ∈ W.divisors, f d * quadEvenDensity d) = ∑ d ∈ oddModuli D, f d * quadEvenDensity d
  have hl : (∑ d ∈ W.divisors ∩ oddModuli D, f d * quadEvenDensity d) =
      ∑ d ∈ W.divisors, f d * quadEvenDensity d := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro d hd hnot
    have h : f d = 0 := by by_contra hf; exact hnot (Finset.mem_inter.mpr ⟨hd, (hcover d hf).2⟩)
    simp [h]
  have hr : (∑ d ∈ W.divisors ∩ oddModuli D, f d * quadEvenDensity d) =
      ∑ d ∈ oddModuli D, f d * quadEvenDensity d := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro d hd hnot
    have h : f d = 0 := by by_contra hf; exact hnot (Finset.mem_inter.mpr ⟨(hcover d hf).1, hd⟩)
    simp [h]
  exact hl.symm.trans hr

lemma suzukiLowerSieveAmplitude_pos : 0 < suzukiLowerSieveAmplitude := by
  unfold suzukiLowerSieveAmplitude
  have hnn : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 := tsum_nonneg suzuki_oddLayer_at_three_nonneg
  linarith only [hnn]

lemma suzuki_lower_first_interval {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiContinuousLowerFactor s = suzukiLowerSieveAmplitude * Real.log (s - 1) / s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval jr1965Section13HatSourceContract hs2 hs4,
    suzukiLowerSieveFactorFirstInterval_eq_log hs2 hs4]

lemma suzuki_upper_first_interval {s : ℝ} (hs1 : 1 < s) (hs3 : s ≤ 3) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude / s := by
  have h := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract hs1 hs3
  unfold suzukiContinuousUpperFactor
  apply (eq_div_iff (by linarith only [hs1] : s ≠ 0)).mpr
  linear_combination h

lemma quadEvenSieve_lower_density {s ε : ℝ} (hs : 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      quadEvenProduct P * (suzukiContinuousLowerFactor s - ε) ≤
        quadEvenMass D (rosserArithmeticWeight P D false) := by
  obtain ⟨K, hK, hlocal⟩ := quadEvenSieve_local_product
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hlo⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLA := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hLA, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hLA hD hD₂
  intro P hp hcut
  let S := quadEvenSieve P hp
  let V := quadEvenProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [Finset.filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    rfl
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have hlower := hlo S K hK (hlocal P hp) D hD₂ s hs (hσ _ hD) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤
    MathlibNt.SieveTheory.LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hlower
  rw [he, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hc] at hlower
  have hmass := quadEvenSieve_mainSum_eq_quadEvenMass P D false hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at hlower
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hLA _).2.le _) hV).trans hlower

lemma quadEvenSieve_upper_density {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (s : ℝ), 3 / 2 ≤ s → s ≤ 4 → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 0 < rho p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      quadEvenMass D (rosserArithmeticWeight P D true) ≤
        quadEvenProduct P * (suzukiContinuousUpperFactor s + ε) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨K, hK, hlocal⟩ := quadEvenSieve_local_product
  obtain ⟨C₁, _, hAll⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, hMain⟩ := hAll C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 4 (by norm_num)
  have hError := eventually_all_odd_depth_suzuki_error_upper_window
    jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
    (C := C) (K := K) (d := 16) (Δ := 1 / 2) (ρ := ε)
    (by linarith) (by norm_num) (by norm_num) hε
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hcast.eventually (eventually_ge_atTop Dσ), hcast.eventually hError]
    with D hD hDσ hErrorD
  intro s hslo hshi P hp hcut
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let S := quadEvenSieve P hp
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow hD1 (by positivity))
  have hc : ∀ p ∈ S.prodPrimes.primeFactors, p < z := fun p h => hcut p (hf ▸ h)
  have hOdd : Odd (2 * S.prodPrimes.primeFactors.card + 1) := ⟨S.prodPrimes.primeFactors.card, by omega⟩
  have hb := hMain S K hK (hlocal P hp) D hD s hslo hshi (hshi.trans (hσ _ hDσ)) hz hc
  have hErr := (hErrorD _ hOdd s hslo hshi).2.le
  have hV_eq : AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S = quadEvenProduct P := by
    unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors quadEvenProduct
    rw [hf]; rfl
  have hV_nn : 0 ≤ quadEvenProduct P :=
    Finset.prod_nonneg fun p h => by linarith only [quadEvenDensity_prime_le_two_fifths (hp p h).1 (hp p h).2.1]
  have hmass := quadEvenSieve_mainSum_eq_quadEvenMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [← hmass]
  rw [hV_eq] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hErr]) hV_nn)

/-- Uniform Rosser upper main term for ALL `s ∈ [1 + 1 / 100, 3]`, lowering the sifting
    cutoff to `⌈D ^ (2/3)⌉₊` when `s < 3 / 2` so `s_eff = 3 / 2` still hits `amplitude / s`. -/
lemma quadEvenSieve_upper_density_extended {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ (s : ℝ), 101 / 100 ≤ s → s ≤ 3 → ∀ z₀ z : ℕ,
      z ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      let z_eff := min z ⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊
      let Q := quadPrimesIco z₀ z
      let Q' := quadPrimesIco z₀ z_eff
      Q' ⊆ Q ∧
      quadEvenMass D (rosserArithmeticWeight Q' D true) ≤
        quadEvenProduct Q * (suzukiLowerSieveAmplitude / s + ε) := by
  obtain ⟨K, hK, hlocal⟩ := quadEvenSieve_local_product
  have hApos := suzukiLowerSieveAmplitude_pos
  have hε2 : 0 < ε / 4 := by linarith only [hε]
  have hUp := quadEvenSieve_upper_density hε2
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hUp, eventually_ge_atTop (1000 : ℕ),
    hcast.eventually ((Real.tendsto_log_atTop).eventually_ge_atTop (12 * K * (suzukiLowerSieveAmplitude + ε) / ε + 100))]
    with D hUpD hD1000 hlogD
  intro s hslo hshi z₀ z hz_le
  dsimp only
  set z_eff := min z ⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊
  set Q := quadPrimesIco z₀ z
  set Q' := quadPrimesIco z₀ z_eff
  have hsub : Q' ⊆ Q := Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (min_le_left _ _))
  refine ⟨hsub, ?_⟩
  have hQ_hp : ∀ p ∈ Q, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => (Finset.mem_filter.mp h).2
  have hQ'_hp : ∀ p ∈ Q', p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => hQ_hp p (hsub h)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith only [hD1]
  by_cases hs32 : 3 / 2 ≤ s
  · have hz_eq : z_eff = z := min_eq_left (hz_le.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hD1.le (by
      rw [div_le_div_iff₀ (by linarith only [hs32]) (by norm_num)]; linarith only [hs32]))))
    have hQ'_eq : Q' = Q := by dsimp [Q', Q]; rw [hz_eq]
    rw [hQ'_eq]
    have hcut : ∀ p ∈ Q, p < ⌈(D : ℝ) ^ (1 / s)⌉₊ := fun p h =>
      (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2.trans_le hz_le
    have hbd := hUpD s hs32 (by linarith only [hshi]) Q hQ_hp hcut
    rw [suzuki_upper_first_interval (by linarith only [hslo]) hshi] at hbd
    have hVnn : 0 ≤ quadEvenProduct Q := Finset.prod_nonneg fun p h => by
      linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
    exact hbd.trans (mul_le_mul_of_nonneg_left (by linarith only [hε]) hVnn)
  · push_neg at hs32
    have hcut' : ∀ p ∈ Q', p < ⌈(D : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ := fun p h => by
      have h1 : p < z_eff := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
      have h2 : z_eff ≤ ⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊ := min_le_right _ _
      have h3 : (1 / (3 / 2 : ℝ)) = 2 / 3 := by norm_num
      rw [h3]; exact h1.trans_le h2
    have hbd := hUpD (3 / 2) le_rfl (by norm_num) Q' hQ'_hp hcut'
    rw [suzuki_upper_first_interval (by norm_num) (by norm_num)] at hbd
    -- Compare `quadEvenProduct Q'` with `quadEvenProduct Q` via `quadEvenSieve_local_product`
    set Qdiff := Q \ Q'
    have hdisj : Disjoint Q' Qdiff := Finset.disjoint_sdiff
    have hunion : Q' ∪ Qdiff = Q := Finset.union_sdiff_of_subset hsub
    have hprod_split : quadEvenProduct Q = quadEvenProduct Q' * quadEvenProduct Qdiff := by
      unfold quadEvenProduct; rw [← hunion, Finset.prod_union hdisj]
    have hVdiff_pos : 0 < quadEvenProduct Qdiff :=
      Finset.prod_pos fun p h => by
        have hp := hQ_hp p (Finset.sdiff_subset h)
        linarith only [quadEvenDensity_prime_le_two_fifths hp.1 hp.2.1]
    have hVQ_nn : 0 ≤ quadEvenProduct Q := Finset.prod_nonneg fun p h => by
      linarith only [quadEvenDensity_prime_le_two_fifths (hQ_hp p h).1 (hQ_hp p h).2.1]
    have hQ'_eq_mul : quadEvenProduct Q' = quadEvenProduct Q * (quadEvenProduct Qdiff)⁻¹ := by
      rw [hprod_split, mul_inv_cancel_right₀ hVdiff_pos.ne']
    -- Bound `(quadEvenProduct Qdiff)⁻¹` by `3 / (2 * s) * (1 + δ)`
    have hz_eff_ge : (D : ℝ) ^ (2 / 3 : ℝ) ≤ (⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hinv_bd : (quadEvenProduct Qdiff)⁻¹ ≤ (3 / (2 * s)) * (1 + ε / (4 * (suzukiLowerSieveAmplitude + ε))) := by
      by_cases hQdiff : Qdiff.Nonempty
      · have hzeff_lt : z_eff < z := by
          obtain ⟨p, hp⟩ := hQdiff
          have hpQ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
          have hpnot := (Finset.mem_sdiff.mp hp).2
          by_contra hge; push_neg at hge
          apply hpnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpQ.1, hpQ.2.trans_le hge⟩, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2⟩
        have hzeff_eq : z_eff = ⌈(D : ℝ) ^ (2 / 3 : ℝ)⌉₊ := by
          dsimp [z_eff]; exact min_eq_right (by omega)
        have ha2 : (2 : ℝ) ≤ (z_eff : ℝ) := by
          rw [hzeff_eq]
          have hD8 : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 8 ≤ D by omega)
          have hpow : (2 : ℝ) ≤ (D : ℝ) ^ (2 / 3 : ℝ) := by
            have : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
              rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
            exact (Real.rpow_le_rpow (by norm_num) hD8 (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num))
          exact hpow.trans (Nat.le_ceil _)
        have hab : (z_eff : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzeff_lt.le
        let hQdiff_hp : ∀ p ∈ Qdiff, p.Prime ∧ 2 < p ∧ 0 < rho p := fun p h => hQ_hp p (Finset.sdiff_subset h)
        have hloc_Q := hlocal Qdiff hQdiff_hp (z_eff : ℝ) (z : ℝ) ha2 hab
        have hf : (quadEvenSieve Qdiff hQdiff_hp).prodPrimes.primeFactors = Qdiff :=
          Nat.primeFactors_prod fun p h => (hQdiff_hp p h).1
        rw [hf] at hloc_Q
        have hfilt : Qdiff.filter (fun p : ℕ => (z_eff : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (z : ℝ)) = Qdiff := by
          apply Finset.filter_eq_self.mpr; intro p hp
          have hpQ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
          have hpnot := (Finset.mem_sdiff.mp hp).2
          have hge : z_eff ≤ p := by
            by_contra hlt; push_neg at hlt
            exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpQ.1, hlt⟩, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2⟩)
          exact ⟨by exact_mod_cast hge, by exact_mod_cast hpQ.2⟩
        rw [hfilt] at hloc_Q
        change (∏ p ∈ Qdiff, (1 - quadEvenDensity p)⁻¹) ≤ Real.log (z : ℝ) / Real.log (z_eff : ℝ) * (1 + K / Real.log (z_eff : ℝ)) at hloc_Q
        rw [Finset.prod_inv_distrib] at hloc_Q
        have hlog_zeff : (2 / 3 : ℝ) * Real.log (D : ℝ) ≤ Real.log (z_eff : ℝ) := by
          rw [hzeff_eq, ← Real.log_rpow hD0]
          exact Real.log_le_log (by positivity) (Nat.le_ceil _)
        have hlog_z : Real.log (z : ℝ) ≤ (1 / s) * Real.log (D : ℝ) + 1 := by
          have hz_leR : (z : ℝ) ≤ (D : ℝ) ^ (1 / s) + 1 := by
            have h1 : (z : ℝ) ≤ (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) := by exact_mod_cast hz_le
            linarith only [h1, Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (D : ℝ) ^ (1 / s) by positivity)]
          have hz_le2 : (z : ℝ) ≤ 2 * (D : ℝ) ^ (1 / s) := by
            have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (1 / s) := Real.one_le_rpow hD1.le (by positivity)
            linarith only [hz_leR, hge1]
          have h1 := Real.log_le_log (by linarith only [ha2, hab]) hz_le2
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hD0] at h1
          have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          linarith only [h1, hlog2_le1]
        have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos hD1
        have hlog_zeff_pos : 0 < Real.log (z_eff : ℝ) := by linarith only [hlog_zeff, hlogD_pos]
        have hratio_log : Real.log (z : ℝ) / Real.log (z_eff : ℝ) ≤ (3 / (2 * s)) * (1 + 2 / Real.log (D : ℝ)) := by
          have h1 : Real.log (z : ℝ) / Real.log (z_eff : ℝ) ≤ ((1 / s) * Real.log (D : ℝ) + 1) / ((2 / 3 : ℝ) * Real.log (D : ℝ)) :=
            div_le_div₀ (by positivity) hlog_z (by positivity) hlog_zeff
          refine h1.trans ?_
          have heq : ((1 / s) * Real.log (D : ℝ) + 1) / ((2 / 3 : ℝ) * Real.log (D : ℝ)) =
              (3 / (2 * s)) * (1 + s / Real.log (D : ℝ)) := by
            field_simp [hlogD_pos.ne', (show s ≠ 0 by linarith only [hslo])]
          rw [heq]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : s / Real.log (D : ℝ) ≤ 2 / Real.log (D : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hs32]) hlogD_pos.le
          linarith only [this]
        have hK_le : K / Real.log (z_eff : ℝ) ≤ (3 * K / 2) / Real.log (D : ℝ) := by
          have h1 : K / Real.log (z_eff : ℝ) ≤ K / ((2 / 3 : ℝ) * Real.log (D : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith only [hK]) (by positivity) hlog_zeff
          exact h1.trans_eq (by field_simp [hlogD_pos.ne'])
        have hprod_err : (1 + 2 / Real.log (D : ℝ)) * (1 + (3 * K / 2) / Real.log (D : ℝ)) ≤
            1 + ε / (4 * (suzukiLowerSieveAmplitude + ε)) := by
          have hD100 : (100 : ℝ) ≤ Real.log (D : ℝ) := by
            have : 0 ≤ 12 * K * (suzukiLowerSieveAmplitude + ε) / ε := by positivity
            linarith only [hlogD, this]
          have h1 : (1 + 2 / Real.log (D : ℝ)) * (1 + (3 * K / 2) / Real.log (D : ℝ)) ≤
              1 + (3 * K) / Real.log (D : ℝ) := by
            have hK2 : 2 ≤ K := hK
            have hsq : (2 / Real.log (D : ℝ)) * ((3 * K / 2) / Real.log (D : ℝ)) = 3 * K / (Real.log (D : ℝ)) ^ 2 := by ring
            have hsq2 : 3 * K / (Real.log (D : ℝ)) ^ 2 ≤ (K / 2) / Real.log (D : ℝ) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hlogD_pos) hlogD_pos]
              have h3K : 3 * K ≤ K / 2 * Real.log (D : ℝ) := by nlinarith only [hD100, hK2]
              nlinarith only [h3K, hlogD_pos]
            have h2K : 2 / Real.log (D : ℝ) ≤ K / Real.log (D : ℝ) :=
              div_le_div_of_nonneg_right hK2 hlogD_pos.le
            have hexp : (1 + 2 / Real.log (D : ℝ)) * (1 + (3 * K / 2) / Real.log (D : ℝ)) =
                1 + 2 / Real.log (D : ℝ) + (3 * K / 2) / Real.log (D : ℝ) +
                (2 / Real.log (D : ℝ)) * ((3 * K / 2) / Real.log (D : ℝ)) := by ring
            have hsum : K / Real.log (D : ℝ) + (3 * K / 2) / Real.log (D : ℝ) + (K / 2) / Real.log (D : ℝ) =
                (3 * K) / Real.log (D : ℝ) := by ring
            linarith only [hexp, hsq, hsq2, h2K, hsum]
          have h2 : (3 * K) / Real.log (D : ℝ) ≤ ε / (4 * (suzukiLowerSieveAmplitude + ε)) := by
            rw [div_le_div_iff₀ hlogD_pos (by positivity)]
            have hstep : 12 * K * (suzukiLowerSieveAmplitude + ε) / ε ≤ Real.log (D : ℝ) := by linarith only [hlogD]
            have := (div_le_iff₀ hε).mp hstep
            linarith only [this]
          linarith only [h1, h2]
        calc (quadEvenProduct Qdiff)⁻¹
            ≤ Real.log (z : ℝ) / Real.log (z_eff : ℝ) * (1 + K / Real.log (z_eff : ℝ)) := hloc_Q
          _ ≤ ((3 / (2 * s)) * (1 + 2 / Real.log (D : ℝ))) * (1 + (3 * K / 2) / Real.log (D : ℝ)) :=
              mul_le_mul hratio_log (by linarith only [hK_le]) (by positivity) (by positivity)
          _ = (3 / (2 * s)) * ((1 + 2 / Real.log (D : ℝ)) * (1 + (3 * K / 2) / Real.log (D : ℝ))) := by ring
          _ ≤ (3 / (2 * s)) * (1 + ε / (4 * (suzukiLowerSieveAmplitude + ε))) :=
              mul_le_mul_of_nonneg_left hprod_err (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hQdiff]
        simp only [quadEvenProduct, Finset.prod_empty, inv_one]
        have h32 : (1 : ℝ) ≤ 3 / (2 * s) := by
          rw [one_le_div (by positivity)]; linarith only [hs32]
        have hge1 : (1 : ℝ) ≤ 1 + ε / (4 * (suzukiLowerSieveAmplitude + ε)) := by
          have : 0 ≤ ε / (4 * (suzukiLowerSieveAmplitude + ε)) := by positivity
          linarith only [this]
        nlinarith only [h32, hge1]
    rw [hQ'_eq_mul] at hbd
    refine hbd.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hVQ_nn
    calc (quadEvenProduct Qdiff)⁻¹ * (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4)
        ≤ (3 / (2 * s)) * (1 + ε / (4 * (suzukiLowerSieveAmplitude + ε))) *
            (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) :=
          mul_le_mul_of_nonneg_right hinv_bd (by positivity)
      _ = suzukiLowerSieveAmplitude / s +
            (3 / (2 * s)) * (ε / 4) +
            (3 / (2 * s)) * (ε / (4 * (suzukiLowerSieveAmplitude + ε))) *
              (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) := by
          field_simp [(show s ≠ 0 by linarith only [hslo])]
      _ ≤ suzukiLowerSieveAmplitude / s + ε := by
          have hs_inv : 3 / (2 * s) ≤ 3 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hslo]
          have hA_rat : (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) / (suzukiLowerSieveAmplitude + ε) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith only [hApos, hε]
          have ht1 : (3 / (2 * s)) * (ε / 4) ≤ 3 * ε / 8 := by nlinarith only [hs_inv, hε]
          have ht2 : (3 / (2 * s)) * (ε / (4 * (suzukiLowerSieveAmplitude + ε))) *
              (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) ≤ 3 * ε / 8 := by
            have heq : (3 / (2 * s)) * (ε / (4 * (suzukiLowerSieveAmplitude + ε))) *
                (suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) =
                ((3 / (2 * s)) * (ε / 4)) * ((suzukiLowerSieveAmplitude / (3 / 2) + ε / 4) / (suzukiLowerSieveAmplitude + ε)) := by
              field_simp [(show suzukiLowerSieveAmplitude + ε ≠ 0 by positivity)]
            rw [heq]
            nlinarith only [ht1, hA_rat, hε, show 0 ≤ (3 / (2 * s)) * (ε / 4) by positivity]
          linarith only [ht1, ht2, hε]

end QuadSieve

end

end Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeTotalMassAux
