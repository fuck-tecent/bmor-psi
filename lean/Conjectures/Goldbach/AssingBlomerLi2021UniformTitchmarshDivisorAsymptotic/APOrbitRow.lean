import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitResidue

/-! Power saving for a single row in the two short residue labels. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame

private theorem row_cost {x M Q g w C U : ℝ}
    (hw : 100 ≤ w) (hw' : w ≤ x) (h₁ : w^19000 ≤ x)
    (hm : 1 ≤ M) (hq : 0 < Q) (hg : g ≤ w)
    (hc' : C ≤ x^2) (hu : 0 < U) (hu' : U ≤ x) :
    3*C*(4*U)*(1/x^22) + M*g/Q^2*(Q^2/w^19000) ≤ M/w^18000 := by
  have hw₁ : 1 ≤ w := by linarith
  have hx : 1 ≤ x := hw₁.trans hw'
  have h₀ : 3*C*(4*U)*(1/x^22) ≤ M/w^19000 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 3*x^2*(4*x)*x := by gcongr
      _ = 12*x^4 := by ring
      _ ≤ x*x^4 := by gcongr; linarith
      _ = 1*x^5 := by ring
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ M/w^19000 + M*g/Q^2*(Q^2/w^19000) := by gcongr
    _ = (1+g)*(M/w^19000) := by field_simp
    _ ≤ w^1000*(M/w^19000) := by
      have hh : 1+g ≤ w^2 := by nlinarith
      exact mul_le_mul_of_nonneg_right
        (hh.trans (pow_le_pow_right₀ hw₁ (by decide))) (by positivity)
    _ = _ := by field_simp

theorem row_bound : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 → ∀ {i j : ℕ},
    n.Coprime g → m.Coprime g → n.Coprime e → i.Coprime d →
    ‖row M Q c n m g e f d s a S r i j‖ ≤ (M:ℝ)/W x^18000 := by
  filter_upwards [estimate,residual] with x ha hb
  intro M N Q c n m g e f d s a Δ p S r hs hp hr i j hn hm he hi
  have ht : ‖panel x M N Q c n m g e f d s a Δ S r i j‖ ≤ (Q:ℝ)^2/W x^19000 := by
    refine ha p hs hp hr (fun l => l = j) i j (spin a g e d i j) ?_
      (fun h => (p.spin_norm i j h).le)
    exact fun t ht => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (strip_class ht)
  have h₀ := hb p (lt_of_lt_of_le zero_lt_one hs) hr (j:=j) hn hm he hi
  have hg : ‖gain M Q g‖ = (M:ℝ)*g/(Q:ℝ)^2 := by
    rw [gain,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₀ ?_).trans
    (row_cost (Q:=Q) p.tall p.wx (p.w_le (by decide)) (by exact_mod_cast p.box.hm)
      (by exact_mod_cast p.qpos) p.ghi p.c_le p.upos (p.u_le.trans p.qx)))
  rw [norm_mul,hg]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Frame

end TDAP.Complete
end
