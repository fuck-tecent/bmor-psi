import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RadiusSchur

open MeasureTheory
variable {n : ℕ}

private lemma young (q x y : ℝ) (hq : 0 < q) :
    2 * x * y ≤ q * x ^ 2 + y ^ 2 / q := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  nlinarith [sq_nonneg (q * x - y)]

private lemma scalar (γ L c g : Fin n → ℝ) (Δ d z v : ℝ)
    (hγ : ∀ i, 0 < γ i) (hΔ : 0 < Δ) (hd : 0 < d) :
    2 * (v * z + ∑ i, γ i * c i * (g i * z)) ≤
      (Δ + ∑ i, γ i * (c i + L i) ^ 2) *
        ((∑ i, γ i * g i ^ 2) + (v - ∑ i, γ i * L i * g i) ^ 2 / Δ) / d +
      d * z ^ 2 := by
  let D := Δ + ∑ i, γ i * (c i + L i) ^ 2
  have hD : 0 < D := add_pos_of_pos_of_nonneg hΔ
    (Finset.sum_nonneg fun i _ => mul_nonneg (hγ i).le (sq_nonneg _))
  let q := D / d
  have hq : 0 < q := div_pos hD hd
  let r := v - ∑ i, γ i * L i * g i
  have hr : 2 * r * z ≤ q * (r ^ 2 / Δ) + z ^ 2 / q * Δ := by
    refine (young (q / Δ) r z (div_pos hq hΔ)).trans_eq ?_
    field_simp
  have hs : 2 * (∑ i, γ i * c i * (g i * z)) + 2 * (∑ i, γ i * L i * g i) * z ≤
      q * (∑ i, γ i * g i ^ 2) + z ^ 2 / q * (∑ i, γ i * (c i + L i) ^ 2) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (young q (g i) ((c i + L i) * z) hq) (hγ i).le
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hz : z ^ 2 / q * D = d * z ^ 2 := by unfold q; field_simp
  calc
    _ ≤ q * ((∑ i, γ i * g i ^ 2) + r ^ 2 / Δ) + z ^ 2 / q * D := by
      unfold r at hr ⊢
      unfold D
      linarith only [hs,hr]
    _ = _ := by rw [hz]; unfold q D r; ring

private lemma pair (μ : Measure ℝ) (u p₀ p₁ z : ℝ → ℝ) (l j : ℝ)
    (hu : MemLp u 2 μ) (hp₀ : MemLp p₀ 2 μ) (hp₁ : MemLp p₁ 2 μ)
    (hz : MemLp z 2 μ) (h₀ : (∫ t, p₀ t * z t ∂μ) = 1)
    (h₁ : (∫ t, p₁ t * z t ∂μ) = 0) :
    (∫ t, (u t + l * p₀ t + j * p₁ t) * z t ∂μ) =
      (∫ t, u t * z t ∂μ) + l := by
  have h (w : ℝ → ℝ) (hw : MemLp w 2 μ) : Integrable (fun t => w t * z t) μ :=
    hw.integrable_mul hz
  simp only [add_mul, mul_assoc]
  have hu₀ : Integrable (fun t => u t * z t + l * (p₀ t * z t)) μ :=
    (h u hu).add ((h p₀ hp₀).const_mul l)
  rw [integral_add hu₀ ((h p₁ hp₁).const_mul j),
    integral_add (h u hu) ((h p₀ hp₀).const_mul l), integral_const_mul, integral_const_mul, h₀, h₁]
  ring

private lemma energy (μ : Measure ℝ) (γ L : Fin n → ℝ) (Δ : ℝ)
    (g : Fin n → ℝ → ℝ) (v d : ℝ → ℝ)
    (hg : ∀ i, MemLp (g i) 2 μ) (hv : MemLp v 2 μ)
    (hd : AEStronglyMeasurable d μ) {a : ℝ} (ha : 0 < a) (hl : ∀ᵐ t ∂μ, a ≤ d t) :
    Integrable (fun t => ((∑ i, γ i * g i t ^ 2) +
      (v t - ∑ i, γ i * L i * g i t) ^ 2 / Δ) / d t) μ := by
  have hs : MemLp (fun t => ∑ i, γ i * L i * g i t) 2 μ :=
    memLp_finsetSum _ (f := fun i t => γ i * L i * g i t)
      fun i _ => (hg i).const_mul _
  have he : Integrable (fun t => ∑ i, γ i * g i t ^ 2) μ :=
    integrable_finsetSum _ (f := fun i t => γ i * g i t ^ 2)
      fun i _ => (hg i).integrable_sq.const_mul _
  have hi : ∀ᵐ t ∂μ, ‖(d t)⁻¹‖ ≤ a⁻¹ := by
    filter_upwards [hl] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha.trans_le ht))]
    simpa only [one_div] using one_div_le_one_div_of_le ha ht
  simp only [div_eq_mul_inv]
  exact (he.add ((hv.sub hs).integrable_sq.mul_const Δ⁻¹)).mul_bdd hd.inv₀ hi

private lemma integrated (μ : Measure ℝ) (γ L c : Fin n → ℝ) (Δ : ℝ)
    (g : Fin n → ℝ → ℝ) (v d z : ℝ → ℝ)
    (hγ : ∀ i, 0 < γ i) (hΔ : 0 < Δ)
    (hg : ∀ i, MemLp (g i) 2 μ) (hv : MemLp v 2 μ) (hz : MemLp z 2 μ)
    (hd : AEStronglyMeasurable d μ) {a b : ℝ} (ha : 0 < a)
    (h : ∀ᵐ t ∂μ, a ≤ d t ∧ d t ≤ b) :
    2 * ((∫ t, v t * z t ∂μ) + ∑ i, γ i * c i * (∫ t, g i t * z t ∂μ)) ≤
      (Δ + ∑ i, γ i * (c i + L i) ^ 2) *
        (∫ t, ((∑ i, γ i * g i t ^ 2) +
          (v t - ∑ i, γ i * L i * g i t) ^ 2 / Δ) / d t ∂μ) +
      ∫ t, d t * z t ^ 2 ∂μ := by
  let D := Δ + ∑ i, γ i * (c i + L i) ^ 2
  let e := fun t => ((∑ i, γ i * g i t ^ 2) +
      (v t - ∑ i, γ i * L i * g i t) ^ 2 / Δ) / d t
  have hvz : Integrable (fun t => v t * z t) μ := hv.integrable_mul hz
  have hgz (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun t => γ i * c i * (g i t * z t)) μ :=
    ((hg i).integrable_mul hz).const_mul _
  have hs : Integrable (fun t => ∑ i, γ i * c i * (g i t * z t)) μ :=
    integrable_finsetSum _ hgz
  have he : Integrable e μ :=
    energy μ γ L Δ g v d hg hv hd ha (h.mono fun _ ht => ht.1)
  have hdz : Integrable (fun t => d t * z t ^ 2) μ := by
    apply hz.integrable_sq.bdd_mul (c := b) hd
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (ha.trans_le ht.1)]
    exact ht.2
  have main : (∫ t, 2 * (v t * z t + ∑ i, γ i * c i * (g i t * z t)) ∂μ) ≤
      ∫ t, D * e t + d t * z t ^ 2 ∂μ := by
    apply integral_mono_ae ((hvz.add hs).const_mul _) ((he.const_mul D).add hdz)
    filter_upwards [h] with t ht
    change 2 * (v t * z t + ∑ i, γ i * c i * (g i t * z t)) ≤ D * e t + d t * z t ^ 2
    unfold e
    rw [← mul_div_assoc]
    exact scalar γ L c (fun i => g i t) Δ (d t) (z t) (v t) hγ hΔ (ha.trans_le ht.1)
  rw [integral_const_mul, integral_add hvz hs, integral_finsetSum _ hgz,
    integral_add (he.const_mul D) hdz, integral_const_mul] at main
  simp only [integral_const_mul] at main
  exact main

private lemma finish (γ L c : Fin n → ℝ) (L₀ KZ DZ τ Δ : ℝ) (hγ : ∀ i, 0 < γ i)
    (hΔ : Δ = 2 * L₀ - ∑ i, γ i * L i ^ 2) (hτ : τ ≤ 1)
    (h : 2 * (L₀ - KZ / 2 + ∑ i, γ i * c i * (c i + L i)) ≤
      (Δ + ∑ i, γ i * (c i + L i) ^ 2) * τ + DZ) :
    (1 - τ) * Δ ≤ DZ + KZ - ∑ i, γ i * c i ^ 2 := by
  have hs : (∑ i, γ i * (c i + L i) ^ 2) + (∑ i, γ i * c i ^ 2) =
      2 * (∑ i, γ i * c i * (c i + L i)) + ∑ i, γ i * L i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn : 0 ≤ ∑ i, γ i * (c i + L i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hγ i).le (sq_nonneg _)
  linarith only [h, hs, hΔ, mul_le_mul_of_nonneg_left hτ hn]

end RadiusSchur

open MeasureTheory RadiusSchur

theorem Conjectures.Tfc.RadiusSchurMultiplierLowerBound : (by
    classical
    exact
      ∀ (n : ℕ) (γ L J : Fin n → ℝ) (L₀ J₀ : ℝ)
        (d p₀ p₁ K z : ℝ → ℝ) (φ : Fin n → ℝ → ℝ),
        let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Ioo 0 1)
        let Δ := 2 * L₀ - Finset.sum Finset.univ (fun i => γ i * L i ^ 2)
        let g₀ := fun t => L₀ * p₀ t + J₀ * p₁ t - K t / 2
        let g := fun i t => φ i t + L i * p₀ t + J i * p₁ t
        let τ := ∫ t, (Finset.sum Finset.univ (fun i => γ i * g i t ^ 2) +
          (g₀ t - Finset.sum Finset.univ (fun i => γ i * L i * g i t)) ^ 2 / Δ) / d t ∂μ
        let Q := (∫ t, d t * z t ^ 2 ∂μ) + (∫ t, K t * z t ∂μ) -
          Finset.sum Finset.univ (fun i => γ i * (∫ t, φ i t * z t ∂μ) ^ 2)
        (∀ i, 0 < γ i) → 0 < Δ → MeasureTheory.AEStronglyMeasurable d μ →
        (∃ a b : ℝ, 0 < a ∧ (∀ᵐ t ∂μ, a ≤ d t ∧ d t ≤ b)) →
        MeasureTheory.MemLp p₀ 2 μ → MeasureTheory.MemLp p₁ 2 μ → MeasureTheory.MemLp K 2 μ →
        (∀ i, MeasureTheory.MemLp (φ i) 2 μ) → MeasureTheory.MemLp z 2 μ →
        (∫ t, p₀ t * z t ∂μ) = 1 → (∫ t, p₁ t * z t ∂μ) = 0 →
        τ ≤ 1 → (1 - τ) * Δ ≤ Q) := by
  classical
  intro n γ L J L₀ J₀ d p₀ p₁ K z φ μ Δ g₀ g τ Q hγ hΔ hd hb hp₀ hp₁ hK hφ hz h₀ h₁ hτ
  obtain ⟨a,b,ha,hab⟩ := hb
  let c := fun i => ∫ t, φ i t * z t ∂μ
  have hg (i : Fin n) : MemLp (g i) 2 μ :=
    ((hφ i).add (hp₀.const_mul (L i))).add (hp₁.const_mul (J i))
  have he : g₀ = fun t => (-1 / 2 : ℝ) * K t + L₀ * p₀ t + J₀ * p₁ t := by
    funext t
    unfold g₀
    ring
  have hv : MemLp g₀ 2 μ := by
    rw [he]
    exact ((hK.const_mul (-1 / 2)).add (hp₀.const_mul L₀)).add (hp₁.const_mul J₀)
  have hgv (i : Fin n) : (∫ t, g i t * z t ∂μ) = c i + L i :=
    RadiusSchur.pair μ _ _ _ _ _ _ (hφ i) hp₀ hp₁ hz h₀ h₁
  have hg₀ : (∫ t, g₀ t * z t ∂μ) = L₀ - (∫ t, K t * z t ∂μ) / 2 := by
    rw [he, RadiusSchur.pair μ (fun t => (-1 / 2 : ℝ) * K t) p₀ p₁ z L₀ J₀
      (hK.const_mul _) hp₀ hp₁ hz h₀ h₁]
    simp only [mul_assoc, integral_const_mul]
    ring
  have h := RadiusSchur.integrated μ γ L c Δ g g₀ d z hγ hΔ hg hv hz hd ha hab
  rw [hg₀] at h
  have eq : (∑ i, γ i * c i * (∫ t, g i t * z t ∂μ)) =
      ∑ i, γ i * c i * (c i + L i) :=
    Finset.sum_congr rfl fun i _ => by rw [hgv]
  rw [eq] at h
  exact RadiusSchur.finish γ L c L₀ (∫ t, K t * z t ∂μ)
    (∫ t, d t * z t ^ 2 ∂μ) τ Δ hγ rfl hτ h
