import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CollisionDefs

/- The Selberg expansion, squarefree and modulus bounds are adapted from the
   contributors of GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
   The supports vary with the index, and the arguments are signed. -/
namespace GBDiag
noncomputable section
open Finset GreenTao
open scoped BigOperators

variable {ι σ : Type*}

theorem primeCover (W : σ → ℕ) (Z : ℕ) (Pr : Finset ℕ)
    (hPr : ∀ s, ∀ p, p.Prime → p ≤ Z → ¬ p ∣ W s → p ∈ Pr) :
    ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr := by
  intro s d hd p hp hpd
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd
  apply hPr s p hp ((Nat.le_of_dvd hd.1.1 hpd).trans hd.1.2)
  intro h
  have hdiv := Nat.dvd_gcd hpd h
  rw [Nat.Coprime.gcd_eq_one hd.2.2] at hdiv
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hdiv)

namespace Rect

theorem supp_mem {W Z d : ℕ} :
    d ∈ selbergSupp W Z ↔ (1 ≤ d ∧ d ≤ Z) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]

theorem supp_card (W Z : ℕ) : (selbergSupp W Z).card ≤ Z := by
  calc (selbergSupp W Z).card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
    _ = Z := by rw [Nat.card_Icc]; omega

theorem G_le (W Z : ℕ) : selbergG W Z ≤ Z := by
  have h : selbergG W Z = ∑ d ∈ selbergSupp W Z, (1 : ℝ) / (d.totient : ℝ) := rfl
  rw [h]
  calc ∑ d ∈ selbergSupp W Z, 1 / (d.totient : ℝ) ≤ ∑ _d ∈ selbergSupp W Z, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := (supp_mem.mp hd).1.1
        have : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
        rw [div_le_one (by linarith)]
        exact this
    _ = ((selbergSupp W Z).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ Z := by exact_mod_cast supp_card W Z

private theorem sqf_dvd {d M : ℕ} (hd : Squarefree d)
    (h : ∀ q, q.Prime → q ∣ d → q ∣ M) : d ∣ M := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

private theorem square (W Z n : ℕ) :
    selbergSum W Z n ^ 2 =
      ∑ q ∈ selbergSupp W Z ×ˢ selbergSupp W Z,
        selbergLam W Z q.1 * selbergLam W Z q.2 * (if q.1 ∣ n ∧ q.2 ∣ n then 1 else 0) := by
  rw [selbergSum, sq, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h1 : d ∣ n
  · simp only [h1, ↓reduceIte, true_and]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases h2 : d' ∣ n <;> simp [h2]
  · simp [h1]

variable [Fintype σ]

def active (Pr : Finset ℕ) (f : σ → ℕ × ℕ) : Finset ℕ :=
  Pr.filter (fun p => (blk7_Sp p f).Nonempty)

def wt (W : σ → ℕ) (Z : ℕ) (f : σ → ℕ × ℕ) : ℝ :=
  ∏ s, selbergLam (W s) Z (f s).1 * selbergLam (W s) Z (f s).2

def scale (W : σ → ℕ) (Z : ℕ) : ℝ :=
  ∏ s, selbergG (W s) Z

def test (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (f : σ → ℕ × ℕ) (p : ℕ) (z : ι → ZMod p) : ℝ :=
  if ∀ s ∈ blk7_Sp p f, Lp p s z = 0 then 1 else 0

variable [DecidableEq σ]

def choices (W : σ → ℕ) (Z : ℕ) : Finset (σ → ℕ × ℕ) :=
  Fintype.piFinset (fun s => selbergSupp (W s) Z ×ˢ selbergSupp (W s) Z)

variable {W : σ → ℕ} {Z : ℕ} {f : σ → ℕ × ℕ}

theorem mem (hf : f ∈ choices W Z) (s : σ) :
    (f s).1 ∈ selbergSupp (W s) Z ∧ (f s).2 ∈ selbergSupp (W s) Z :=
  Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)

theorem allowed (hf : f ∈ choices W Z) {p : ℕ} (hp : p.Prime) :
    ∀ s ∈ blk7_Sp p f, ¬ p ∣ W s := by
  intro s hs h
  have hcop := fun {n : ℕ} (hn : n ∈ selbergSupp (W s) Z) (hd : p ∣ n) => by
    have hdiv := Nat.dvd_gcd hd h
    rw [Nat.Coprime.gcd_eq_one (supp_mem.mp hn).2.2] at hdiv
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hdiv)
  rcases (Nat.Prime.dvd_lcm hp).mp (Finset.mem_filter.mp hs).2 with h1 | h2
  · exact hcop (mem hf s).1 h1
  · exact hcop (mem hf s).2 h2

private theorem ind_conv (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (y : ι → ℤ) (hf : f ∈ choices W Z) :
    (if ∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs then (1 : ℝ) else 0) =
      ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p)) := by
  have hloc : ∀ p ∈ Pr, ∀ s, Lp p s (fun i => (y i : ZMod p)) = 0 ↔ p ∣ (L s y).natAbs := by
    intro p hp s
    rw [← hcast p hp s y, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  have hiff : (∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs) ↔
      ∀ p ∈ active Pr f, ∀ s ∈ blk7_Sp p f,
        Lp p s (fun i => (y i : ZMod p)) = 0 := by
    constructor
    · intro h p hp s hs
      have hpP := (Finset.mem_filter.mp hp).1
      rw [hloc p hpP]
      rcases (Nat.Prime.dvd_lcm (hPr p hpP)).mp (Finset.mem_filter.mp hs).2 with h1 | h1
      · exact dvd_trans h1 (h s).1
      · exact dvd_trans h1 (h s).2
    · intro h s
      have key : ∀ q, q.Prime → q ∣ Nat.lcm (f s).1 (f s).2 → q ∣ (L s y).natAbs := by
        intro q hq hql
        have hqP : q ∈ Pr := by
          rcases (Nat.Prime.dvd_lcm hq).mp hql with h1 | h1
          · exact hcov s _ (mem hf s).1 q hq h1
          · exact hcov s _ (mem hf s).2 q hq h1
        have hsq : s ∈ blk7_Sp q f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
        have hq' : q ∈ active Pr f := Finset.mem_filter.mpr ⟨hqP, ⟨s, hsq⟩⟩
        exact (hloc q hqP s).mp (h q hq' s hsq)
      constructor
      · exact sqf_dvd (supp_mem.mp (mem hf s).1).2.1
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_left _ _)))
      · exact sqf_dvd (supp_mem.mp (mem hf s).2).2.1
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_right _ _)))
  by_cases h : ∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs
  · rw [ite_eq_left h]
    symm
    exact Finset.prod_eq_one (fun p hp => ite_eq_left (hiff.mp h p hp))
  · rw [ite_eq_right h]
    have hn := mt hiff.mpr h
    rw [not_forall] at hn
    obtain ⟨p, hp⟩ := hn
    obtain ⟨hp, hn⟩ := not_forall.mp hp
    symm
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

theorem expand (W : σ → ℕ) (Z : ℕ)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (y : ι → ℤ) :
    (∏ s, nu (W s) Z (L s y)) = scale W Z *
      ∑ f ∈ choices W Z, wt W Z f *
        ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p)) := by
  unfold nu
  simp_rw [square]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
  unfold scale choices
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.prod_mul_distrib, Finset.prod_boole, ← ind_conv Pr hPr hcov L Lp hcast y hf]
  simp only [Finset.mem_univ, true_imp_iff, wt]

theorem modulus (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime) (hf : f ∈ choices W Z) :
    ∏ p ∈ active Pr f, (p : ℝ) ≤ (Z : ℝ) ^ (2 * Fintype.card σ) := by
  have hdvd : ∏ p ∈ active Pr f, p ∣ ∏ s, Nat.lcm (f s).1 (f s).2 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hPr p (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2
      exact dvd_trans (Finset.mem_filter.mp hs).2
        (Finset.dvd_prod_of_mem (fun s => Nat.lcm (f s).1 (f s).2) (Finset.mem_univ s))
  have hne : ∏ s, Nat.lcm (f s).1 (f s).2 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    apply Nat.lcm_ne_zero
    · exact Nat.ne_of_gt (supp_mem.mp (mem hf s).1).1.1
    · exact Nat.ne_of_gt (supp_mem.mp (mem hf s).2).1.1
  have hle : ∏ s, Nat.lcm (f s).1 (f s).2 ≤ ∏ _s : σ, Z * Z := by
    apply Finset.prod_le_prod
    intro s _
    calc Nat.lcm (f s).1 (f s).2 ≤ (f s).1 * (f s).2 := by
          apply Nat.le_of_dvd _ (Nat.lcm_dvd_mul _ _)
          exact Nat.mul_pos (supp_mem.mp (mem hf s).1).1.1 (supp_mem.mp (mem hf s).2).1.1
      _ ≤ Z * Z := Nat.mul_le_mul (supp_mem.mp (mem hf s).1).1.2
          (supp_mem.mp (mem hf s).2).1.2
  rw [Finset.prod_const, Finset.card_univ, ← sq, ← pow_mul] at hle
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans hle

theorem card (W : σ → ℕ) (Z : ℕ) :
    ((choices W Z).card : ℝ) ≤ (Z : ℝ) ^ (2 * Fintype.card σ) := by
  have h : (choices W Z).card ≤ ∏ _s : σ, Z ^ 2 := by
    rw [choices, Fintype.card_piFinset]
    apply Finset.prod_le_prod
    intro s _
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (supp_card _ _) (supp_card _ _)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at h
  exact_mod_cast h

end Rect

def rectMain [Fintype σ] [DecidableEq σ] (W : σ → ℕ) (Z : ℕ) (Pr : Finset ℕ)
    (α : ℕ → Finset σ → ℝ) : ℝ :=
    (∏ s, selbergG (W s) Z) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) Z ×ˢ selbergSupp (W s) Z),
          (∏ s, selbergLam (W s) Z (f s).1 * selbergLam (W s) Z (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f)

end
end GBDiag
