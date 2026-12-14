import Conjectures.Goldbach.Ogp12FiWeighted.Core

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwModuli (X θ σ : ℝ) := (moduli X (θ - σ) ×ˢ moduli X σ).image (fun z => z.1 * z.2)

lemma fw_all {X θ σ : ℝ} (hx : 1 ≤ X) : fwModuli X θ σ ⊆ moduli X θ := by
  intro q hq
  obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨ha,ha'⟩ := (mem_moduli hx).mp ha
  obtain ⟨hb,hb'⟩ := (mem_moduli hx).mp hb
  apply (mem_moduli hx).mpr
  refine ⟨Nat.mul_pos ha hb, ?_⟩
  rw [Nat.cast_mul]
  refine (mul_le_mul ha' hb' (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by linarith : 0 < X), sub_add_cancel]

lemma fw_mono {X Y θ σ η ξ γ : ℝ} (hx : 1 ≤ X) (hy : X ^ η ≤ Y)
    (hξ : γ ≤ ξ) (hγ : 0 ≤ γ) (ha : θ - σ ≤ η * (ξ - γ)) (hb : σ ≤ η * γ) :
    fwModuli X θ σ ⊆ fwModuli Y ξ γ := by
  have step {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ η * b) : moduli X a ⊆ moduli Y b := by
    apply Icc_subset_Icc le_rfl
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow_of_exponent_le hx h).trans ?_
    rw [Real.rpow_mul (by linarith : 0 ≤ X)]
    exact Real.rpow_le_rpow (by positivity) hy hb
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  exact mem_image.mpr ⟨p,mem_product.mpr ⟨step (sub_nonneg.mpr hξ) ha hl, step hγ hb hr⟩,rfl⟩

structure Region (θ σ : ℝ) : Prop where
  left : 1/8 ≤ θ
  right : θ < 3/22
  lower : 4*θ - 1/2 < σ
  upper : σ < 1/4 - 3*θ/2

lemma Region.pos {θ σ : ℝ} (h : Region θ σ) : 0 < σ := by
  linarith [h.left,h.lower]

lemma Region.sub_bound {θ σ : ℝ} (h : Region θ σ) : 1/16 < θ - σ := by
  linarith [h.left,h.upper]

lemma Region.enlarge {θ σ : ℝ} (h : Region θ σ) :
    ∃ η ξ γ : ℝ, 0 < η ∧ η < 1 ∧ Region ξ γ ∧ θ - σ ≤ η * (ξ - γ) ∧ σ ≤ η * γ := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  have h : max (22*θ/3) (max (8*θ-2*σ) (4*σ+6*θ)) < 1 := by
    rw [max_lt_iff, max_lt_iff]
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨η,hm,he⟩ := exists_between h
  rw [max_lt_iff,max_lt_iff] at hm
  obtain ⟨ha,hb,hc⟩ := hm
  have hp : 0 < η := by linarith
  refine ⟨η,θ/η,σ/η,hp,he,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> field_simp <;> linarith

lemma Region.cutoffs {θ σ : ℝ} (h : Region θ σ) :
    ∃ α β : ℝ, 9/16 < α ∧ 0 < β ∧ θ + β < 7/48 ∧
       α + β + 3*θ < 1 ∧ 1/2 + (θ - σ) < α := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  let m := σ + 1/2 - 4*θ
  refine ⟨1-3*θ-m/2, m/8, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold m <;> linarith

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
