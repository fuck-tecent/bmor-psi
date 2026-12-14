import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Factor
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Arc
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Tail

/-!
# Uniform control of the sum over rational centers at each offset
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {ε : ℝ}

lemma factor_block (hr : Regime f D X Y Q) (hf : f.ready W) (hw : 81^16 ≤ W)
    (hn : 0 < n) (hc : f.m.Coprime n) (hr₀ : r ∈ tors K f.m) (hh : near Q X h)
    (he : ∑ b ∈ (tors K n).erase 0, cost b ≤ ε) :
    ‖(∑ b ∈ tors K n, if r+b ∈ centers K Q then factor f X Y h (r+b) else 0) -
      (density f.m:ℂ)^2 * star (quad f X Y h)‖ ≤ (density f.m)^2 * weylC * ε := by
  rw [← add_sum_erase _ _ (zero_mem_tors K hn),add_zero,
      ite_eq_left (main_center hf.1 hr.mult hr₀),factor_main hf hr₀,add_sub_cancel_left]
  have := weylC_pos
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨hb',hb⟩ := mem_erase.mp hb
  split_ifs with hq
  · rw [factor_other hf hn hc hr₀ hb]
    refine (mul_le_mul_of_nonneg_left (remote_quad hr hf hw hn hc hr₀ hb hb' hq hh)
      (by positivity)).trans ?_
    rw [cost]
    exact le_of_eq (by ring)
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (cost_nonneg b)

theorem sum_rational (hr : Regime f D X Y Q) (hf : f.ready W) (hw : 81^16 ≤ W)
    (hh : near Q X h) (he : ∑ b ∈ (tors K (modulus f.m Q)).erase 0, cost b ≤ ε) :
    ‖(∑ r ∈ centers K Q, factor f X Y h r) - (weight f.m:ℂ) * star (quad f X Y h)‖ ≤
      weight f.m * weylC * ε := by
  have hn := modulus_pos f.m Q
  have hc := modulus_coprime f.m Q
  have h₁ : (weight f.m:ℂ) * star (quad f X Y h) =
      ∑ _r ∈ tors K f.m, (density f.m:ℂ)^2 * star (quad f X Y h) := by
    rw [sum_const,nsmul_eq_mul,card_tors K hf.1,deg_eq,rankTwo,weight]
    push_cast
    ring
  rw [factor_sum hf.1,Local.tors_coprime hf.1 hn hc,h₁,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    fun r hr₀ => factor_block hr hf hw hn hc hr₀ hh he).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_tors K hf.1,deg_eq,rankTwo,weight]
  push_cast
  exact le_of_eq (by ring)

end SLEis
end
