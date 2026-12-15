import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2ANz

/-!
Layer 2D Part 4D-1 (`BfiS1Case2ASplit`):
Exact `(g₁, g₂)` gcd-fibering (`case2G1Set`, `case2G2Set`, `case2QOf`, shared by BOTH Case 2A & Case 2B!)
and the exact 4-way Poisson decomposition `case2AIn2_eq_four_parts` for Case 2A
(`Diagonal + Zero mode + Tail + Nonzero shells`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

/-! ### 1. Shared `(g₁, g₂)` gcd-fibering on a `(3/2)`-ratio cross-coprime sub-block `S_blk` -/

/-- Odd gcd values `g₁ ∈ [1, 2 R₁ / g]` for `r₁'_1, r₁'_2`. -/
def case2G1Set (R₁ g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊).filter Odd

/-- Odd gcd values `g₂ ∈ [1, 2 R₁ / (g * d₀)]` for `r₂''_1, r₂''_2`. -/
def case2G2Set (R₁ g d₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊).filter Odd

/-- Quotient 4-tuples `q = ((u₁, u₂), (v₁, v₂))` arising from pairs `(x₁, x₂) ∈ S_blk ×ˢ S_blk`
with `gcd(x₁.1, x₂.1) = g₁` and `gcd(x₁.2, x₂.2) = g₂`. -/
def case2QOf (S_blk : Finset (ℕ × ℕ)) (g₁ g₂ : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((S_blk ×ˢ S_blk).filter (fun xy => Nat.gcd xy.1.1 xy.2.1 = g₁ ∧ Nat.gcd xy.1.2 xy.2.2 = g₂)).image
    (fun xy => ((xy.1.1 / g₁, xy.2.1 / g₁), (xy.1.2 / g₂, xy.2.2 / g₂)))

/-- Properties of every quotient 4-tuple `q ∈ case2QOf S_blk g₁ g₂` on a cross-coprime `(3/2)`-ratio sub-block! -/
theorem case2QOf_props {R₁ g d₀ g₁ g₂ : ℕ} {A₁ A₂ : ℝ} {S_blk : Finset (ℕ × ℕ)}
    (hS_odd : ∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2)
    (hS_box : ∀ x ∈ S_blk,
      A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
      A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂)
    (hS_cross : ∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2)
    {q : (ℕ × ℕ) × (ℕ × ℕ)} (hq : q ∈ case2QOf S_blk g₁ g₂) :
    1 ≤ g₁ ∧ Odd g₁ ∧ 1 ≤ g₂ ∧ Odd g₂ ∧
    (g₁ * q.1.1, g₂ * q.2.1) ∈ S_blk ∧ (g₁ * q.1.2, g₂ * q.2.2) ∈ S_blk ∧
    1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2 ∧
    Odd q.1.1 ∧ Odd q.1.2 ∧ Odd q.2.1 ∧ Odd q.2.2 ∧
    q.1.1.Coprime q.1.2 ∧ q.2.1.Coprime q.2.2 ∧
    Odd (g₁ * q.1.1 * q.1.2) ∧ Odd (g₂ * q.2.1 * q.2.2) ∧
    (g₁ * q.1.1 * q.1.2).Coprime (g₂ * q.2.1 * q.2.2) ∧
    (q.1.2 * q.2.2).Coprime (q.1.1 * q.2.1) ∧
    A₁ ≤ ((g₁ * q.1.1 : ℕ) : ℝ) ∧ ((g₁ * q.1.1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
    A₁ ≤ ((g₁ * q.1.2 : ℕ) : ℝ) ∧ ((g₁ * q.1.2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
    A₂ ≤ ((g₂ * q.2.1 : ℕ) : ℝ) ∧ ((g₂ * q.2.1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
    A₂ ≤ ((g₂ * q.2.2 : ℕ) : ℝ) ∧ ((g₂ * q.2.2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂ := by
  obtain ⟨⟨x₁, x₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hP, hg1_eq, hg2_eq⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hP
  have ho₁ := hS_odd x₁ hx₁; have ho₂ := hS_odd x₂ hx₂
  have hb₁ := hS_box x₁ hx₁; have hb₂ := hS_box x₂ hx₂
  have hx11_pos : 1 ≤ x₁.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho₁; exact Nat.not_odd_zero ho₁.1
  have hx21_pos : 1 ≤ x₂.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho₂; exact Nat.not_odd_zero ho₂.1
  have hx12_pos : 1 ≤ x₁.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho₁; exact Nat.not_odd_zero ho₁.2
  have hx22_pos : 1 ≤ x₂.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho₂; exact Nat.not_odd_zero ho₂.2
  have hg1_pos : 1 ≤ g₁ := hg1_eq ▸ Nat.gcd_pos_of_pos_left x₂.1 hx11_pos
  have hg2_pos : 1 ≤ g₂ := hg2_eq ▸ Nat.gcd_pos_of_pos_left x₂.2 hx12_pos
  have hd11 : g₁ ∣ x₁.1 := hg1_eq ▸ Nat.gcd_dvd_left x₁.1 x₂.1
  have hd21 : g₁ ∣ x₂.1 := hg1_eq ▸ Nat.gcd_dvd_right x₁.1 x₂.1
  have hd12 : g₂ ∣ x₁.2 := hg2_eq ▸ Nat.gcd_dvd_left x₁.2 x₂.2
  have hd22 : g₂ ∣ x₂.2 := hg2_eq ▸ Nat.gcd_dvd_right x₁.2 x₂.2
  have hm11 : g₁ * (x₁.1 / g₁) = x₁.1 := Nat.mul_div_cancel' hd11
  have hm21 : g₁ * (x₂.1 / g₁) = x₂.1 := Nat.mul_div_cancel' hd21
  have hm12 : g₂ * (x₁.2 / g₂) = x₁.2 := Nat.mul_div_cancel' hd12
  have hm22 : g₂ * (x₂.2 / g₂) = x₂.2 := Nat.mul_div_cancel' hd22
  have hg1_odd : Odd g₁ := ho₁.1.of_dvd_nat hd11
  have hg2_odd : Odd g₂ := ho₁.2.of_dvd_nat hd12
  have hu1_pos : 1 ≤ x₁.1 / g₁ := Nat.div_pos (Nat.le_of_dvd hx11_pos hd11) hg1_pos
  have hu2_pos : 1 ≤ x₂.1 / g₁ := Nat.div_pos (Nat.le_of_dvd hx21_pos hd21) hg1_pos
  have hv1_pos : 1 ≤ x₁.2 / g₂ := Nat.div_pos (Nat.le_of_dvd hx12_pos hd12) hg2_pos
  have hv2_pos : 1 ≤ x₂.2 / g₂ := Nat.div_pos (Nat.le_of_dvd hx22_pos hd22) hg2_pos
  have hu1_odd : Odd (x₁.1 / g₁) := ho₁.1.of_dvd_nat ⟨g₁, by rw [mul_comm, hm11]⟩
  have hu2_odd : Odd (x₂.1 / g₁) := ho₂.1.of_dvd_nat ⟨g₁, by rw [mul_comm, hm21]⟩
  have hv1_odd : Odd (x₁.2 / g₂) := ho₁.2.of_dvd_nat ⟨g₂, by rw [mul_comm, hm12]⟩
  have hv2_odd : Odd (x₂.2 / g₂) := ho₂.2.of_dvd_nat ⟨g₂, by rw [mul_comm, hm22]⟩
  have hu_cop : (x₁.1 / g₁).Coprime (x₂.1 / g₁) := hg1_eq ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x₂.1 hx11_pos)
  have hv_cop : (x₁.2 / g₂).Coprime (x₂.2 / g₂) := hg2_eq ▸ Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left x₂.2 hx12_pos)
  have hc11 : x₁.1.Coprime x₁.2 := hS_cross x₁ hx₁ x₁ hx₁
  have hc12 : x₁.1.Coprime x₂.2 := hS_cross x₁ hx₁ x₂ hx₂
  have hc21 : x₂.1.Coprime x₁.2 := hS_cross x₂ hx₂ x₁ hx₁
  have hc22 : x₂.1.Coprime x₂.2 := hS_cross x₂ hx₂ x₂ hx₂
  have hcross_rs : (g₁ * (x₁.1 / g₁) * (x₂.1 / g₁)).Coprime (g₂ * (x₁.2 / g₂) * (x₂.2 / g₂)) := by
    rw [hm11, hm12]
    have h1 : x₁.1.Coprime (x₂.2 / g₂) := hc12.coprime_dvd_right ⟨g₂, by rw [mul_comm, hm22]⟩
    have h2 : (x₂.1 / g₁).Coprime x₁.2 := hc21.coprime_dvd_left ⟨g₁, by rw [mul_comm, hm21]⟩
    have h3 : (x₂.1 / g₁).Coprime (x₂.2 / g₂) := (hc22.coprime_dvd_left ⟨g₁, by rw [mul_comm, hm21]⟩).coprime_dvd_right ⟨g₂, by rw [mul_comm, hm22]⟩
    exact (hc11.mul_right h1).mul_left (h2.mul_right h3)
  have hcop_p : ((x₂.1 / g₁) * (x₂.2 / g₂)).Coprime ((x₁.1 / g₁) * (x₁.2 / g₂)) := by
    have h1 : (x₂.1 / g₁).Coprime (x₁.2 / g₂) := (hc21.coprime_dvd_left ⟨g₁, by rw [mul_comm, hm21]⟩).coprime_dvd_right ⟨g₂, by rw [mul_comm, hm12]⟩
    have h2 : (x₂.2 / g₂).Coprime (x₁.1 / g₁) := ((hc12.coprime_dvd_left ⟨g₁, by rw [mul_comm, hm11]⟩).coprime_dvd_right ⟨g₂, by rw [mul_comm, hm22]⟩).symm
    exact (hu_cop.symm.mul_right h1).mul_left (h2.mul_right hv_cop.symm)
  refine ⟨hg1_pos, hg1_odd, hg2_pos, hg2_odd, by simpa [hm11, hm12] using hx₁, by simpa [hm21, hm22] using hx₂,
    hu1_pos, hu2_pos, hv1_pos, hv2_pos, hu1_odd, hu2_odd, hv1_odd, hv2_odd, hu_cop, hv_cop,
    (hg1_odd.mul hu1_odd).mul hu2_odd, (hg2_odd.mul hv1_odd).mul hv2_odd, hcross_rs, hcop_p,
    by simpa [hm11] using hb₁.1, by simpa [hm11] using hb₁.2.1,
    by simpa [hm21] using hb₂.1, by simpa [hm21] using hb₂.2.1,
    by simpa [hm12] using hb₁.2.2.1, by simpa [hm12] using hb₁.2.2.2,
    by simpa [hm22] using hb₂.2.2.1, by simpa [hm22] using hb₂.2.2.2⟩

/-- Exact `(g₁, g₂)` gcd-fibering sum identity on `S_blk ×ˢ S_blk` (used by BOTH Case 2A & Case 2B!). -/
theorem case2_sum_Sblk_sq_eq_gcd_Q {R₁ g d₀ : ℕ} {S_blk : Finset (ℕ × ℕ)}
    (hS_odd : ∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2)
    (hS_rng : ∀ x ∈ S_blk, (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))
    (F : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    (∑ x₁ ∈ S_blk, ∑ x₂ ∈ S_blk, F x₁ x₂) =
      ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
        ∑ q ∈ case2QOf S_blk g₁ g₂, F (g₁ * q.1.1, g₂ * q.2.1) (g₁ * q.1.2, g₂ * q.2.2) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  have hmaps : ∀ xy ∈ S_blk ×ˢ S_blk, (Nat.gcd xy.1.1 xy.2.1, Nat.gcd xy.1.2 xy.2.2) ∈
      case2G1Set R₁ g ×ˢ case2G2Set R₁ g d₀ := fun ⟨x₁, x₂⟩ hxy => by
    obtain ⟨hx₁, _⟩ := Finset.mem_product.mp hxy
    have ho := hS_odd x₁ hx₁; have hr := hS_rng x₁ hx₁
    have h1pos : 1 ≤ x₁.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho; exact Nat.not_odd_zero ho.1
    have h2pos : 1 ≤ x₁.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at ho; exact Nat.not_odd_zero ho.2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left x₂.1 h1pos,
      Nat.le_floor ((by exact_mod_cast Nat.le_of_dvd h1pos (Nat.gcd_dvd_left x₁.1 x₂.1) :
        (Nat.gcd x₁.1 x₂.1 : ℝ) ≤ (x₁.1 : ℝ)).trans hr.1)⟩, ho.1.of_dvd_nat (Nat.gcd_dvd_left x₁.1 x₂.1)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left x₂.2 h2pos,
        Nat.le_floor ((by exact_mod_cast Nat.le_of_dvd h2pos (Nat.gcd_dvd_left x₁.2 x₂.2) :
          (Nat.gcd x₁.2 x₂.2 : ℝ) ≤ (x₁.2 : ℝ)).trans hr.2)⟩, ho.2.of_dvd_nat (Nat.gcd_dvd_left x₁.2 x₂.2)⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨g₁, g₂⟩ _ => ?_
  set Fib := (S_blk ×ˢ S_blk).filter (fun xy => (Nat.gcd xy.1.1 xy.2.1, Nat.gcd xy.1.2 xy.2.2) = (g₁, g₂))
  have hFib_eq : Fib = (S_blk ×ˢ S_blk).filter (fun xy => Nat.gcd xy.1.1 xy.2.1 = g₁ ∧ Nat.gcd xy.1.2 xy.2.2 = g₂) := by
    ext xy; simp only [Fib, Finset.mem_filter, Prod.mk.injEq]
  rw [hFib_eq]; unfold case2QOf
  have hinj : Set.InjOn (fun xy : (ℕ × ℕ) × (ℕ × ℕ) => ((xy.1.1 / g₁, xy.2.1 / g₁), (xy.1.2 / g₂, xy.2.2 / g₂)))
      (((S_blk ×ˢ S_blk).filter (fun xy => Nat.gcd xy.1.1 xy.2.1 = g₁ ∧ Nat.gcd xy.1.2 xy.2.2 = g₂)) : Set _) := by
    intro a ha b hb heq
    obtain ⟨_, ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    have h11 : a.1.1 / g₁ = b.1.1 / g₁ := congrArg (fun q => q.1.1) heq
    have h21 : a.2.1 / g₁ = b.2.1 / g₁ := congrArg (fun q => q.1.2) heq
    have h12 : a.1.2 / g₂ = b.1.2 / g₂ := congrArg (fun q => q.2.1) heq
    have h22 : a.2.2 / g₂ = b.2.2 / g₂ := congrArg (fun q => q.2.2) heq
    have e11 : a.1.1 = b.1.1 := by
      have h1 := Nat.mul_div_cancel' (ha1 ▸ Nat.gcd_dvd_left a.1.1 a.2.1)
      have h2 := Nat.mul_div_cancel' (hb1 ▸ Nat.gcd_dvd_left b.1.1 b.2.1)
      rw [← h1, ← h2, h11]
    have e21 : a.2.1 = b.2.1 := by
      have h1 := Nat.mul_div_cancel' (ha1 ▸ Nat.gcd_dvd_right a.1.1 a.2.1)
      have h2 := Nat.mul_div_cancel' (hb1 ▸ Nat.gcd_dvd_right b.1.1 b.2.1)
      rw [← h1, ← h2, h21]
    have e12 : a.1.2 = b.1.2 := by
      have h1 := Nat.mul_div_cancel' (ha2 ▸ Nat.gcd_dvd_left a.1.2 a.2.2)
      have h2 := Nat.mul_div_cancel' (hb2 ▸ Nat.gcd_dvd_left b.1.2 b.2.2)
      rw [← h1, ← h2, h12]
    have e22 : a.2.2 = b.2.2 := by
      have h1 := Nat.mul_div_cancel' (ha2 ▸ Nat.gcd_dvd_right a.1.2 a.2.2)
      have h2 := Nat.mul_div_cancel' (hb2 ▸ Nat.gcd_dvd_right b.1.2 b.2.2)
      rw [← h1, ← h2, h22]
    exact Prod.ext (Prod.ext e11 e12) (Prod.ext e21 e22)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hxy
  have e11 : g₁ * (xy.1.1 / g₁) = xy.1.1 := Nat.mul_div_cancel' (h1 ▸ Nat.gcd_dvd_left xy.1.1 xy.2.1)
  have e21 : g₁ * (xy.2.1 / g₁) = xy.2.1 := Nat.mul_div_cancel' (h1 ▸ Nat.gcd_dvd_right xy.1.1 xy.2.1)
  have e12 : g₂ * (xy.1.2 / g₂) = xy.1.2 := Nat.mul_div_cancel' (h2 ▸ Nat.gcd_dvd_left xy.1.2 xy.2.2)
  have e22 : g₂ * (xy.2.2 / g₂) = xy.2.2 := Nat.mul_div_cancel' (h2 ▸ Nat.gcd_dvd_right xy.1.2 xy.2.2)
  simp only [e11, e21, e12, e22]

/-! ### 2. Case 2A inner smoothed square `case2AIn2` and exact 4-way Poisson decomposition -/

/-- Case 2A inner smoothed square over `(k₁, f, k₂)` on a single `(3/2)`-ratio cross-coprime sub-block `S_blk`. -/
def case2AIn2 (K₁ v_f : ℕ) (a_eff : ℤ) (F' B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℝ :=
  ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
    ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
      if f.Coprime k₁ then
        ∑ k₂ ∈ Finset.Icc 1 (3 * K₁),
          ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
          dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
          ‖∑ x ∈ S_blk,
            if x.2.Coprime f then
              γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                  (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))
            else 0‖ ^ 2
      else 0

/-- Exact integer numerator `a_eff * 2^{v_f} * f * ((u₂ v₂) h₁ - (u₁ v₁) h₂)` for Case 2A. -/
def case2ANInt (v_f : ℕ) (a_eff : ℤ) (f : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) (h₁ h₂ : ℕ) : ℤ :=
  a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) *
    (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ))

/-- Diagonal (`(u₂ v₂) h₁ = (u₁ v₁) h₂`) part of `case2AIn2` (summed directly over `k₂` BEFORE Poisson!). -/
def case2AIn2Diag (R₁ g d₀ K₁ : ℕ) (F' B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          dispPhiTightS ((f : ℝ) / F') *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
            else 0
        else 0

/-- Zero-frequency (`j = 0`) off-diagonal part of `case2AIn2`. -/
def case2AIn2Zero (R₁ g d₀ K₁ v_f : ℕ) (a_eff : ℤ) (F' B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
          𝓕 (dispPhiS : ℝ → ℂ) 0 *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                (((case2ANInt v_f a_eff f q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
            else 0
        else 0

/-- Smooth-dyadic Poisson tail (`|j| > 2^{L_J g₂}`) part of `case2AIn2`. -/
def case2AIn2Tail (R₁ g d₀ K₁ v_f : ℕ) (L_J : ℕ → ℕ) (a_eff : ℤ) (F' B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
      ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let M := k₁ * (g₂ * q.2.1 * q.2.2)
              let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ((∑' j : ℤ, F_j j) - F_j 0 -
                  ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0
        else 0

/-- Nonzero smooth-dyadic shells (`k_j ≤ L_J g₂`, `s_j ∈ {±1}`, `sign ∈ {+, -}`) of `case2AIn2`. -/
def case2AIn2Nz (R₁ g d₀ K₁ v_a v_f a_odd : ℕ) (L_J : ℕ → ℕ) (s_a : ℤ) (F' B : ℝ)
    (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ) : ℂ :=
  ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
    ∑ k_j ∈ Finset.range (L_J g₂ + 1),
      ∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) +
        (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0))

set_option maxHeartbeats 1200000 in
/-- Exact algebraic 4-way decomposition of `case2AIn2` via `(g₁, g₂)` gcd-fibering + `s1InvPhaseBfi_case2_mul_conj`
+ `s1_b_poisson_kloosterman`! -/
theorem case2AIn2_eq_four_parts {R₁ g d₀ K₁ v_a v_f a_odd : ℕ} {L_J : ℕ → ℕ} {a_eff s_a : ℤ} {A₁ A₂ F' B : ℝ}
    {S_blk : Finset (ℕ × ℕ)} {γ_u : ℕ × ℕ → ℂ} {W_h : ℝ → ℂ}
    (hK₁ : 1 ≤ K₁) (haodd1 : 1 ≤ a_odd)
    (haeff_eq : a_eff = s_a * ((2 : ℕ) ^ v_a * a_odd : ℤ))
    (hS_odd : ∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2)
    (hS_box : ∀ x ∈ S_blk,
      A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
      A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂)
    (hS_rng : ∀ x ∈ S_blk, (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))
    (hS_cross : ∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) :
    ((case2AIn2 K₁ v_f a_eff F' B S_blk γ_u W_h : ℝ) : ℂ) =
      case2AIn2Diag R₁ g d₀ K₁ F' B S_blk γ_u W_h +
      case2AIn2Zero R₁ g d₀ K₁ v_f a_eff F' B S_blk γ_u W_h +
      case2AIn2Tail R₁ g d₀ K₁ v_f L_J a_eff F' B S_blk γ_u W_h +
      case2AIn2Nz R₁ g d₀ K₁ v_a v_f a_odd L_J s_a F' B S_blk γ_u W_h := by
  -- Step 1: Expand `‖...‖²`, fiber by `(g₁, g₂)`, apply `s1InvPhaseBfi_case2_mul_conj`, and pull `∑ k₂` inside!
  have hstep1 :
      ((case2AIn2 K₁ v_f a_eff F' B S_blk γ_u W_h : ℝ) : ℂ) =
      ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                    (case2ANInt v_f a_eff f q h₁ h₂)
            else 0 := by
    unfold case2AIn2
    rw [Complex.ofReal_sum]
    have hper_k1f : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁), ∀ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        (((if f.Coprime k₁ then
            ∑ k₂ ∈ Finset.Icc 1 (3 * K₁),
              ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
              ‖∑ x ∈ S_blk,
                if x.2.Coprime f then
                  γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))
                else 0‖ ^ 2
          else 0 : ℝ) : ℂ)) =
        ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ q ∈ case2QOf S_blk g₁ g₂,
          if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
            (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            dispPhiTightS ((f : ℝ) / F') *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                  (case2ANInt v_f a_eff f q h₁ h₂)
          else 0 := by
      intro k₁ hk₁ f _
      have hk1_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      by_cases hfk1 : f.Coprime k₁
      · rw [ite_eq_left hfk1, Complex.ofReal_sum]
        have hexp_k2 : ∀ k₂ ∈ Finset.Icc 1 (3 * K₁),
            ((((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
              ‖∑ x ∈ S_blk,
                if x.2.Coprime f then
                  γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))
                else 0‖ ^ 2 : ℝ) : ℂ) =
            ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ q ∈ case2QOf S_blk g₁ g₂,
              if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                dispPhiTightS ((f : ℝ) / F') *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                    s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                      (case2ANInt v_f a_eff f q h₁ h₂))
              else 0 := by
          intro k₂ _
          have hnorm :
              ((‖∑ x ∈ S_blk,
                  if x.2.Coprime f then
                    γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                        (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))
                  else 0‖ ^ 2 : ℝ) : ℂ) =
              ∑ x₁ ∈ S_blk, ∑ x₂ ∈ S_blk,
                if x₁.2.Coprime f ∧ x₂.2.Coprime f then
                  (γ_u x₁ * starRingEnd ℂ (γ_u x₂)) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    (s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                      starRingEnd ℂ (s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂)
                        (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))))
                else 0 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            simp only [map_sum]
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ => ?_
            by_cases h1 : x₁.2.Coprime f <;> by_cases h2 : x₂.2.Coprime f
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, map_mul, map_sum]
              calc (γ_u x₁ * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))) *
                    (starRingEnd ℂ (γ_u x₂) * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h : ℝ) *
                      s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))))
                  = (γ_u x₁ * starRingEnd ℂ (γ_u x₂)) *
                    ((∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, W_h (h₁ : ℝ) *
                      s1InvPhaseBfi (k₁ * x₁.2) (x₁.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ))) *
                    (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, starRingEnd ℂ (W_h (h₂ : ℝ) *
                      s1InvPhaseBfi (k₁ * x₂.2) (x₂.1 * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))))) := by ring
                _ = _ := by
                    congr 1
                    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by rw [map_mul]; ring
            · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), (starRingEnd ℂ).map_zero, mul_zero]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 h.1)]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hnorm]
          change (((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) *
              dispPhiTightS ((f : ℝ) / F') * dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) * _ = _
          rw [case2_sum_Sblk_sq_eq_gcd_Q hS_odd hS_rng]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun q hq => ?_
          have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) hS_odd hS_box hS_cross hq
          have hcross := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hf_iff : ((g₂ * q.2.1).Coprime f ∧ (g₂ * q.2.2).Coprime f) ↔ f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) := by
            constructor
            · rintro ⟨hc1, hc2⟩
              have hc_s : f.Coprime (g₂ * q.2.1 * q.2.2) :=
                hc1.symm.mul_right ((Nat.coprime_mul_iff_left.mp hc2).2.symm)
              exact hfk1.mul_right hc_s
            · intro hcf
              have hc_s : f.Coprime (g₂ * q.2.1 * q.2.2) := (Nat.coprime_mul_iff_right.mp hcf).2
              exact ⟨(hc_s.coprime_dvd_right (dvd_mul_right (g₂ * q.2.1) q.2.2)).symm,
                (hc_s.coprime_dvd_right ⟨q.2.1, by ring⟩).symm⟩
          have hr_iff : (g₁ * q.1.1 * q.1.2).Coprime k₁ ↔ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) :=
            ⟨fun h => h.mul_right hcross, fun h => (Nat.coprime_mul_iff_right.mp h).1⟩
          by_cases hcf : (g₂ * q.2.1).Coprime f ∧ (g₂ * q.2.2).Coprime f
          · rw [ite_eq_left hcf]
            have hcf' : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) := hf_iff.mp hcf
            by_cases hrk : (g₁ * q.1.1 * q.1.2).Coprime k₁
            · rw [ite_eq_left ⟨hcf', hr_iff.mp hrk⟩]
              have hph : ∀ h₁ h₂ : ℕ,
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1)) ((g₁ * q.1.1) * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                    starRingEnd ℂ (s1InvPhaseBfi (k₁ * (g₂ * q.2.2)) ((g₁ * q.1.2) * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))) =
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) (case2ANInt v_f a_eff f q h₁ h₂) :=
                fun h₁ h₂ => by
                  have := s1InvPhaseBfi_case2_mul_conj (k₂ := k₂) hk1_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1
                    hqp.2.2.2.2.2.2.2.2.2.1 hcross (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
                  rw [ite_eq_left hrk] at this; exact this
              simp_rw [hph, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => by ring
            · rw [ite_eq_right (fun h => hrk (hr_iff.mpr h.2))]
              have hph0 : ∀ h₁ h₂ : ℕ,
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1)) ((g₁ * q.1.1) * k₂) (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₁ : ℤ)) *
                    starRingEnd ℂ (s1InvPhaseBfi (k₁ * (g₂ * q.2.2)) ((g₁ * q.1.2) * k₂)
                      (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h₂ : ℤ))) = 0 := fun h₁ h₂ => by
                have := s1InvPhaseBfi_case2_mul_conj (k₂ := k₂) hk1_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1
                  hqp.2.2.2.2.2.2.2.2.2.1 hcross (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ)) (h₁ : ℤ) (h₂ : ℤ)
                rw [ite_eq_right hrk] at this; exact this
              simp_rw [hph0, mul_zero, Finset.sum_const_zero, mul_zero]
          · rw [ite_eq_right hcf, mul_zero, ite_eq_right (fun h => hcf (hf_iff.mpr h.1))]
        rw [Finset.sum_congr rfl hexp_k2]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hc : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2))
        · simp_rw [ite_eq_left hc, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => by rw [← Finset.mul_sum]
        · simp_rw [ite_eq_right hc, Finset.sum_const_zero]
      · rw [ite_eq_right hfk1, Complex.ofReal_zero]
        symm; refine Finset.sum_eq_zero fun g₁ _ => Finset.sum_eq_zero fun g₂ _ => Finset.sum_eq_zero fun q _ => ?_
        exact ite_eq_right fun h => hfk1 (Nat.coprime_mul_iff_right.mp h.1).1
    have h1 : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
        (((∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime k₁ then
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁),
                ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) *
                dispPhiTight ((f : ℝ) / F') * dispPhi ((k₂ : ℝ) / (K₁ : ℝ)) *
                ‖∑ x ∈ S_blk,
                  if x.2.Coprime f then
                    γ_u x * ∑ h ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      W_h (h : ℝ) * s1InvPhaseBfi (k₁ * x.2) (x.1 * k₂)
                        (a_eff * (((2 : ℕ) ^ v_f * f : ℕ) : ℤ) * (h : ℤ))
                  else 0‖ ^ 2
            else 0 : ℝ) : ℂ))) =
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ q ∈ case2QOf S_blk g₁ g₂,
            if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                    (case2ANInt v_f a_eff f q h₁ h₂)
            else 0 := Finset.sum_congr rfl fun k₁ hk₁ => by rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun f hf => hper_k1f k₁ hk₁ f hf
    rw [h1]
    have s1 : ∀ k₁, (∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
        ∑ q ∈ case2QOf S_blk g₁ g₂,
          if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
            (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            dispPhiTightS ((f : ℝ) / F') *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                  (case2ANInt v_f a_eff f q h₁ h₂)
          else 0) =
        ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
          ∑ q ∈ case2QOf S_blk g₁ g₂,
            if f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂)
                    (case2ANInt v_f a_eff f q h₁ h₂)
            else 0 := fun k₁ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
    simp_rw [s1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_comm
  -- Step 2: Split each `(g₁, g₂, k₁, f, q)` into Diagonal (`=`) + Off-diagonal (`≠`), then apply `s1_b_poisson_kloosterman`!
  rw [hstep1]
  unfold case2AIn2Diag case2AIn2Zero case2AIn2Tail case2AIn2Nz
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₁ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₂ _ => ?_
  -- Pull `(k_j, s_j)` inside `(k₁, f, q)` in the `Nz` summand so all 4 parts share outer `∑ k₁, ∑ f, ∑ q`!
  have hnz_pull :
      (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ((∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) +
        (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0))) =
      ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ q ∈ case2QOf S_blk g₁ g₂,
        if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let M := k₁ * (g₂ * q.2.1 * q.2.2)
              let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0
        else 0 := by
    conv_lhs =>
      arg 2; ext k_j; arg 2; ext s_j
      rw [← Finset.sum_add_distrib]
      arg 2; ext k₁
      rw [← Finset.sum_add_distrib]
      arg 2; ext f
      rw [← Finset.sum_add_distrib]
    have hsw_sj : ∀ k_j : ℕ,
        (∑ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ q ∈ case2QOf S_blk g₁ g₂,
            ((if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) +
            (if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              dispPhiTightS ((f : ℝ) / F') *
              (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0))) =
        ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ q ∈ case2QOf S_blk g₁ g₂,
          if hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
              (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
              k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
            letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
            (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
            ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
            dispPhiTightS ((f : ℝ) / F') *
            (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ) *
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let M := k₁ * (g₂ * q.2.1 * q.2.2)
                let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊, dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0
          else 0 := by
      intro k_j
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
          (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
          k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
      · simp_rw [dite_eq_left hcop]
        have : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
        rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
        set pref : ℂ := (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
          ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
          dispPhiTightS ((f : ℝ) / F') *
          (((K₁ : ℝ) / ((k₁ * (g₂ * q.2.1 * q.2.2) : ℕ) : ℝ) : ℝ) : ℂ)
        have hpos_eq : ∀ s_j : ℤ, ∀ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
            ∀ h₁ h₂ : ℕ, a_odd * (q.1.1 * q.2.1) * h₂ < a_odd * (q.1.2 * q.2.2) * h₁ →
              (((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                  ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                    ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) =
              (case2ANInt v_f a_eff f q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))) := fun s_j j _ h₁ h₂ hlt => by
          congr 1; unfold case2ANInt; rw [haeff_eq, Int.ofNat_sub hlt.le]; push_cast; rw [pow_add]; ring
        have hneg_eq : ∀ s_j : ℤ, ∀ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
            ∀ h₁ h₂ : ℕ, a_odd * (q.1.2 * q.2.2) * h₁ < a_odd * (q.1.1 * q.2.1) * h₂ →
              (((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                  ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                    ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) =
              (case2ANInt v_f a_eff f q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))) := fun s_j j _ h₁ h₂ hlt => by
          congr 1; unfold case2ANInt; rw [haeff_eq, Int.ofNat_sub hlt.le]; push_cast; rw [pow_add]; ring
        set M := k₁ * (g₂ * q.2.1 * q.2.2)
        have hcomb (s_j : ℤ) :
            (pref * ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) +
            (pref * ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) =
            pref * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) *
                  (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      (((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)))
              else 0 := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          have h1 : ∀ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
              (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) +
              (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) * dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) * (f : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) : ZMod M)) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
                  else 0) =
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (dyadPart k_j (j : ℝ) *
                    (𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / (M : ℝ)) *
                      kloostermanSum M ((s_j * (j : ℤ) : ℤ) : ZMod M)
                        (((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))))
                else 0 := by
            intro j hj
            rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₂ _ => ?_
            rcases lt_trichotomy (q.1.2 * q.2.2 * h₁) (q.1.1 * q.2.1 * h₂) with hlt | heq | hgt
            · have ha_lt : a_odd * (q.1.2 * q.2.2) * h₁ < a_odd * (q.1.1 * q.2.1) * h₂ := by
                rw [mul_assoc a_odd, mul_assoc a_odd]; exact Nat.mul_lt_mul_of_pos_left hlt haodd1
              rw [ite_eq_right (not_lt.mpr ha_lt.le), ite_eq_left ha_lt, ite_eq_left hlt.ne, zero_add,
                hneg_eq s_j j hj h₁ h₂ ha_lt]; ring
            · have ha_eq : a_odd * (q.1.2 * q.2.2) * h₁ = a_odd * (q.1.1 * q.2.1) * h₂ := by
                rw [mul_assoc a_odd, mul_assoc a_odd, heq]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_not.mpr heq), add_zero, mul_zero]
            · have ha_gt : a_odd * (q.1.1 * q.2.1) * h₂ < a_odd * (q.1.2 * q.2.2) * h₁ := by
                rw [mul_assoc a_odd, mul_assoc a_odd]; exact Nat.mul_lt_mul_of_pos_left hgt haodd1
              rw [ite_eq_left ha_gt, ite_eq_right (not_lt.mpr ha_gt.le), ite_eq_left hgt.ne', add_zero,
                hpos_eq s_j j hj h₁ h₂ ha_gt]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
          · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
          · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
        rw [hcomb 1, hcomb (-1), ← mul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
        · rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Int.cast_natCast]; ring
        · rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, add_zero]
      · simp_rw [dite_eq_right hcop, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun k_j _ => hsw_sj k_j]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
    · simp_rw [dite_eq_left hcop, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
      · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
      · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
    · simp_rw [dite_eq_right hcop, Finset.sum_const_zero]
  rw [hnz_pull, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hk1_pos : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
  have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) hS_odd hS_box hS_cross hq
  have hM_pos : 1 ≤ k₁ * (g₂ * q.2.1 * q.2.2) :=
    Nat.mul_pos hk1_pos (Nat.mul_pos (Nat.mul_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1) hqp.2.2.2.2.2.2.2.2.2.1)
  have hM_ne : k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 := by omega
  by_cases hc : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2))
  · have hcop : f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 := ⟨hc.1, hc.2, hM_ne⟩
    rw [ite_eq_left hc, ite_eq_left hc, dite_eq_left hcop, dite_eq_left hcop, dite_eq_left hcop]
    have : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hM_ne⟩
    set M := k₁ * (g₂ * q.2.1 * q.2.2)
    set pref0 : ℂ := (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
      ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
      dispPhiTightS ((f : ℝ) / F')
    have hRHS_eq :
        pref0 * (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
            W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
            ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
              s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) 0
          else 0) +
        pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              kloostermanSum M 0 (((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
            else 0) +
        pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ((∑' j : ℤ, F_j j) - F_j 0 -
                  ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0) +
        pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
              let F_j : ℤ → ℂ := fun j =>
                𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0) =
        pref0 * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
          ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
            s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) (case2ANInt v_f a_eff f q h₁ h₂) := by
      have h3_comb :
          pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                kloostermanSum M 0 (((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M))
              else 0) +
          pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ((∑' j : ℤ, F_j j) - F_j 0 -
                    ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0) +
          pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) *
            (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                let N' : ZMod M := ((case2ANInt v_f a_eff f q h₁ h₂ : ZMod M)) *
                  (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                let F_j : ℤ → ℂ := fun j =>
                  𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (M : ℝ)) * kloostermanSum M (j : ZMod M) N'
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  (∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
              else 0) =
          pref0 * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi M ((g₁ * q.1.1 * q.1.2) * k₂) (case2ANInt v_f a_eff f q h₁ h₂)
            else 0 := by
        rw [mul_assoc (pref0 * (((K₁ : ℝ) / (M : ℝ) : ℝ) : ℂ)), ← mul_add, ← mul_add, mul_assoc pref0]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
        · rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, ite_eq_left hne]
          have hpois := s1_b_poisson_kloosterman hK₁ hM_pos hcop.2.1 (case2ANInt v_f a_eff f q h₁ h₂)
          rw [hpois]; push_cast; simp only [Int.cast_zero, zero_mul, zero_div]; ring
        · rw [ite_eq_right hne, ite_eq_right hne, ite_eq_right hne, ite_eq_right hne]; ring
      rw [add_assoc, add_assoc, ← add_assoc (pref0 * _ * _ * _), h3_comb, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases heq : q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂
      · rw [ite_eq_left heq, ite_eq_right (not_not.mpr heq), add_zero]
        have hN0 : case2ANInt v_f a_eff f q h₁ h₂ = 0 := by
          unfold case2ANInt
          have hsub : ((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ) = 0 := by
            have : ((q.1.2 * q.2.2 * h₁ : ℕ) : ℤ) = ((q.1.1 * q.2.1 * h₂ : ℕ) : ℤ) := by exact_mod_cast heq
            push_cast; push_cast at this; linarith only [this]
          rw [hsub, mul_zero]
        rw [hN0]
      · rw [ite_eq_right heq, ite_eq_left heq, zero_add]
    exact hRHS_eq.symm
  · have hnc : ¬ (f.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
        (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0) :=
      fun h => hc ⟨h.1, h.2.1⟩
    rw [ite_eq_right hc, ite_eq_right hc, dite_eq_right hnc, dite_eq_right hnc, dite_eq_right hnc]; ring

end
end Bfi47
