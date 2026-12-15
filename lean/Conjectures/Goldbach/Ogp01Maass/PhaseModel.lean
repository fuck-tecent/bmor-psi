import Conjectures.Goldbach.Ogp01Maass.PhaseAverage
import Conjectures.Goldbach.Ogp01Maass.PhaseError
import Conjectures.Goldbach.Ogp01Maass.CrtFinal
import Conjectures.Goldbach.Ogp01Maass.PhaseBudget
noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift Filter
open scoped ComplexConjugate

variable {N R : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

set_option maxHeartbeats 900000 in
lemma model_to_grid (H : Form χ f a) (hl : CuspLipschitz f) :
    ∃ L : ℕ, ∀ R : ℕ, L ≤ R → ∀ J : ℝ, 1 ≤ J → (∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J) →
      ∀ T : ℕ, T ≤ 2*R^430 → ∀ W : ℝ → ℝ, Model f 1 R J 1 (packet a T 1 W) →
        ∀ d : ℕ, 0 < d → d.Coprime N → d ≤ R → ∀ b c : ℕ, b.Coprime d → c.Coprime d →
          ‖fourierMass (Icc 1 T) (packetWeight a W) d b -
            fourierMass (Icc 1 T) (packetWeight a W) d c‖ ≤ 2*(R:ℝ)^394 := by
  obtain ⟨K,hK,hcrt⟩ := crt_average H hl
  refine ⟨4000+N+⌈K⌉₊,?_⟩
  intro R hr J hj hj' T ht W hw d hd hcop hdR b c hb hc
  have hR : 4000 ≤ R := by omega
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hu := model_uniform hj' one_pos hw
  obtain ⟨t,he,ht'⟩ := phase_grid a T W d b c (T+1) (by omega)
  rw [he]
  have h1 : 0 < R^430 := pow_pos (by omega) _
  refine phase_budget (D := T+1) hR (by omega) (by omega) t ?_ ?_
  · intro q m _
    rw [ht',phaseProduct,norm_mul,Complex.norm_conj]
    exact (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hu _) (hu _))) (hu _)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [← two_mul,mul_assoc,← pow_add])
  intro q hq hlq huq
  rw [ht']
  obtain ⟨s,z,u,hz,hx,hj₁,hj₂⟩ := hw
  let V := fun x : ℝ => ∑ i ∈ s, u i * f ((-x:ℝ) + z i)
  have hv (x : ℝ) : ‖packet a T 1 W (-x) - V (-x)‖ ≤ 1 := by
    simpa only [V,neg_neg,Nat.cast_one,one_mul] using hx x
  refine (avg_close hq.pos (product_close (one_le_pow₀ hR') hu hv d b c q)).trans ?_
  have ha : (∑ i ∈ s, ‖u i‖) ≤ (R:ℝ)^216 := by
    refine le_trans ?_ ((le_add_of_nonneg_left zero_le_one).trans hj₁)
    exact sum_le_sum fun i _ => le_mul_of_one_le_right (norm_nonneg _) hj
  have hqR : R < q := (Nat.le_self_pow (by decide) R).trans_lt hlq
  have hqN : N < q := by omega
  have hwq := hj₂ q hq.pos huq
  simp only [one_mul] at hwq
  have ham := model_average (L := K*d/Real.sqrt q) (by positivity) hz ha hwq
    (hcrt q d hq hqN (hdR.trans_lt hqR) hd hcop b c hb hc)
  exact (add_le_add_right ham _).trans (avg_budget (by exact_mod_cast hR) hK
    ((Nat.le_ceil K).trans (Nat.cast_le.mpr (by omega))) (by positivity)
    (by exact_mod_cast hdR) (by exact_mod_cast hlq.le))

end MaassReduction.Harcos
end
