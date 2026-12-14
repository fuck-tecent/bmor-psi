import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAllowed

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

lemma fwRough_intro {P : ℝ} {s : ℕ} (hp : 2 ≤ P)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → P < (p:ℝ)) : PDisp.Rough P s := by
  intro p hpr hd
  have he := h p hpr hd
  exact ⟨by exact_mod_cast hp.trans_lt he,he.le⟩

set_option maxRecDepth 4096 in
theorem fwSelector {X θ σ G F L : ℝ} (hx : 1 ≤ X) (hg : 2 ≤ G) (hl : 1000000 ≤ L)
    (hsel : (G^8)^3 * (L^100)^(4*Real.log (G^8) / Real.log 2) ≤ F) (c : ℕ) :
    ∃ d : ℕ → ℕ, ∀ q ∈ fwGoodQ X θ σ G c, 1 ≤ d q ∧ d q ∣ q ∧
      (d q:ℝ) ≤ X^(θ-σ)*F ∧ ((q / d q:ℕ):ℝ) ≤ X^σ ∧ (d q).Coprime (q / d q) ∧
      Squarefree (q / d q) ∧ PDisp.Rough (L^100) (q / d q) := by
  have hg' : 2 ≤ G^8 := hg.trans (le_self_pow₀ (by linarith) (by decide))
  have hl' : 2 ≤ L^100 :=
    (show 2 ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have hF : 0 ≤ F := le_trans (by positivity) hsel
  have he : ∀ q ∈ fwGoodQ X θ σ G c, ∃ r : ℕ, 1 ≤ r ∧ r ∣ q ∧
      (r:ℝ) ≤ X^(θ-σ)*F ∧ ((q / r:ℕ):ℝ) ≤ X^σ ∧ r.Coprime (q / r) ∧
      Squarefree (q / r) ∧ PDisp.Rough (L^100) (q / r) := by
    intro q hq
    obtain ⟨hu,ht,hb⟩ := mem_filter.mp hq
    obtain ⟨hm,_⟩ := mem_filter.mp hu
    obtain ⟨⟨r₀,s₀⟩,h₀,he⟩ := mem_image.mp hm
    obtain ⟨hr₀,hs₀⟩ := mem_product.mp h₀
    obtain ⟨hr₁,hr₂⟩ := (mem_moduli hx).mp hr₀
    obtain ⟨hs₁,hs₂⟩ := (mem_moduli hx).mp hs₀
    change r₀*s₀ = q at he
    have hpos : 1 ≤ q := he ▸ Nat.mul_pos hr₁ hs₁
    have ht' : PDisp.T q ≤ (G^8)^4 := ht.trans
      (pow_le_pow_left₀ (by linarith) (le_self_pow₀ (by linarith) (by decide)) 4)
    obtain ⟨r,s,hr,_,hrs,_,hds,hcop,hsf,hrough,hrb⟩ :=
      fwSelect hg' hl' hpos ht' hb he
    have he' : q / r = s := by rw [← hrs, Nat.mul_div_cancel_left _ hr]
    refine ⟨r,hr,⟨s,hrs.symm⟩,?_,?_⟩
    · rw [mul_assoc] at hrb
      exact hrb.trans (mul_le_mul hr₂ hsel (by positivity) (by positivity))
    · rw [he']
      refine ⟨(Nat.cast_le.mpr (Nat.le_of_dvd hs₁ hds)).trans hs₂,hcop,hsf,?_⟩
      exact fwRough_intro (P := L^100) (s := s) hl' hrough
  choose! d hd using he
  exact ⟨d,hd⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
