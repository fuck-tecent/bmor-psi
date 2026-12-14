import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedDefect
import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedMain

namespace KcNestedSieve

open Finset Filter GoldbachRoughFifth MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped BigOperators Topology Classical

noncomputable section

structure RectangleRange (N M L U : ℕ) : Prop where
  product_le : (M : ℝ) * (U : ℝ) ≤ (N : ℝ)
  left_long : Real.log (N : ℝ) ^ (40 : ℕ) ≤ (M : ℝ)
  right_long : Real.log (N : ℝ) ^ (40 : ℕ) ≤ (U : ℝ)
  lower_endpoint : (N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (L : ℝ)
  width : (U : ℝ) ≤ (L : ℝ) * (1 + Real.log (N : ℝ) ^ (-(20 : ℝ)))
  upper_endpoint : (U : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ) ^ (-(20 : ℝ)))

def rectangle_prime_mass (b : ℤ) (d z M L U : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (M * U)).filter (fun n : ℕ =>
    (z : ℤ) ≤ b + (d : ℤ) * (n : ℤ) ∧ (b + (d : ℤ) * (n : ℤ)).toNat.Prime),
    rectangleSequence α M L U n

lemma pan_z_le_pan_D {N : ℕ} (hD : 4 ≤ pan_D N) : pan_z N ≤ pan_D N := by
  unfold pan_z
  apply Nat.ceil_le.mpr
  rw [← Real.sqrt_eq_rpow]
  have h4 : (4 : ℝ) ≤ (pan_D N : ℝ) := by exact_mod_cast hD
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem rectangle_prime_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (b : ℤ) (d M L U r : ℕ) (hd : 0 < d) (T : ℝ) (hT : 1 < T)
        (α : ℕ → ℝ),
        b ≠ 0 → d.Coprime b.natAbs → RectangleRange N M L U →
        (∀ m, M < m → α m = 0) → (∀ m, 0 ≤ α m) → (∀ m, |α m| ≤ 1) →
        (∀ n ∈ Icc 1 (M * U), 0 < rectangleSequence α M L U n →
          n.primeFactors.card ≤ r ∧ ∀ p ∈ n.primeFactors, T ≤ (p : ℝ)) →
        rectangle_prime_mass b d (pan_z N) M L U α ≤
          (∑ n ∈ Icc 1 (M * U), rectangleSequence α M L U n) *
            ((41 / 10) * singular b * rho d / Real.log (N : ℝ) +
              (r : ℝ) * ((T - 1)⁻¹ * (pan_V_full (pan_z N))⁻¹)) +
            C * (N : ℝ) * Real.log (N : ℝ) ^ (-(40 : ℝ)) := by
  obtain ⟨C, hC, hdist⟩ := rectangle_distribution 40 (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdist, switched_main_bound, pan_D_tendsto.eventually_ge_atTop 4]
    with N hdist hmain hD
  intro b d M L U r hd T hT α hb hcop hbox hα₀ hα hα₁ hrough
  let z := pan_z N
  let I := Icc 1 (M * U)
  let w := rectangleSequence α M L U
  let hw := rectangleSequence_nonneg hα M L U
  let S := switchedSieve b d z hd I w hw
  let P := pan_oddProd (b.natAbs * d) z
  have hcert : IsUpperRosserCertificate S.prodPrimes (pan_D N) := by
    exact upperRosserWeight_certificate (pan_oddProd_squarefree _ _)
      (pan_oddProd_squarefree _ _).ne_zero (by omega) (by
        intro p hp
        change p ∈ P.primeFactors at hp
        unfold P at hp
        rw [pan_oddProd_factors] at hp
        exact (pan_mem_oddPrimes hp).2.2.1.trans_le (pan_z_le_pan_D hD))
  let a (q : ℕ) : ℕ :=
    if h : q ∈ P.divisors then Classical.choose (switched_oddProd_residue b h) else 0
  have ha (q : ℕ) (hq : q ∈ P.divisors) :
      a q < q ∧ (a q).Coprime q ∧ ∀ k : ℕ,
        ((q : ℤ) ∣ b + (d : ℤ) * (k : ℤ)) ↔ k ≡ a q [MOD q] := by
    dsimp [a]
    rw [dif_pos hq]
    exact Classical.choose_spec (switched_oddProd_residue b hq)
  have hA : rectangle_prime_mass b d z M L U α ≤ S.siftedSum := by
    unfold rectangle_prime_mass
    apply switchedSieve_accepted_mass b d z hd I w hw (filter_subset _ _)
    intro n hn
    obtain ⟨hz, hpr⟩ := (mem_filter.mp hn).2
    exact ⟨(Int.natCast_nonneg z).trans hz, hpr, hz⟩
  have huv := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := S) (pan_D N) hcert
  have herr := upperErrSum_switched_le b d z M L U (pan_D N) hd hα (fun q hq => (ha q hq).2.2)
  have hQ : P.divisors.filter (fun q => q < pan_D N) ⊆ Icc 1 (pan_D N) := by
    intro q hq
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hq).1, (mem_filter.mp hq).2.le⟩
  have hBV := hdist M L U α (P.divisors.filter (fun q => q < pan_D N)) a hα₀ hα₁
    hbox.product_le hbox.left_long hbox.right_long hbox.lower_endpoint hbox.width
    hbox.upper_endpoint hQ (fun q hq =>
      let h := ha q (mem_filter.mp hq).1
      ⟨h.1, h.2.1⟩)
  have hdef := nonunitMass_bound (B := b.natAbs * d) (z := z) (r := r) hT
    (fun n _ => hw n) (fun n hn hp => ⟨(mem_Icc.mp hn).1, hrough n hn hp⟩)
  have htot : 0 ≤ S.totalMass := by
    change 0 ≤ ∑ n ∈ I, w n
    exact sum_nonneg (fun n _ => hw n)
  have hmain' := mul_le_mul_of_nonneg_left (hmain b d hd hb hcop I w hw) htot
  have hmain'' := hA.trans (huv.trans (add_le_add hmain' (herr.trans (add_le_add hBV hdef))))
  change rectangle_prime_mass b d z M L U α ≤
    (∑ n ∈ I, w n) * (41 / 10 * singular b * rho d / Real.log (N : ℝ)) +
      (C * (N : ℝ) * Real.log (N : ℝ) ^ (-(40 : ℝ)) +
        (∑ n ∈ I, w n) * ((r : ℝ) * ((T - 1)⁻¹ * (pan_V_full z)⁻¹))) at hmain''
  rw [mul_add]
  linarith only [hmain'']

end
end KcNestedSieve

