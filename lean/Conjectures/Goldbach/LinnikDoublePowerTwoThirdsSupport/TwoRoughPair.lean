import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTypeITag
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSchurDyad
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagDigit
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceError
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTruncError

/- TwoRoughPair -/
section

/-! Pairing the rough divisor profile against a test function on a digital band.
The three contributions are bounded with one extra logarithm. -/
namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate

private theorem pair_three {A : Set ℝ} (ha : A ⊆ line) {f g g₁ g₂ g₃ : ℝ → ℂ}
    (hf : Continuous f) (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h₃ : Continuous g₃)
    (hg : ∀ x, g x = g₁ x - g₂ x + g₃ x) {δ : ℝ}
    (hI : ‖∫ x in A, conj (f x) * g₁ x‖ ≤ δ)
    (hII : ‖∫ x in A, conj (f x) * g₂ x‖ ≤ δ)
    (hE : ‖∫ x in A, conj (f x) * g₃ x‖ ≤ δ) :
    ‖∫ x in A, conj (f x) * g x‖ ≤ 3 * δ := by
  have hi {u : ℝ → ℂ} (hu : Continuous u) :
      IntegrableOn (fun x => conj (f x) * u x) A :=
    ((continuous_star.comp hf).mul hu).integrableOn_Icc.mono_set
      (ha.trans Set.Ioc_subset_Icc_self)
  simp only [hg, mul_add, mul_sub]
  have hsub : IntegrableOn (fun x => conj (f x) * g₁ x - conj (f x) * g₂ x) A :=
    (hi h₁).sub (hi h₂)
  rw [integral_add hsub (hi h₃), integral_sub (hi h₁) (hi h₂)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add hI hII)) hE).trans (by linarith))

private theorem pair_save {N k : ℕ} (hl : 3 ≤ logScale N) :
    3 * ((N:ℝ) / logScale N ^ (k+1)) ≤ (N:ℝ) / logScale N ^ k := by
  have hp : 0 < logScale N := by linarith
  rw [pow_succ, ← div_div, ← mul_div_assoc, div_le_iff₀ hp, mul_comm 3]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem rough_pair (R : Tag.Row) (hR : R.Valid) (H : ℕ) (hH : 0 < H)
    (F : ℝ) (hF : 0 ≤ F) {r : ℝ} (hd : Digital R.alpha r) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, let A := minor H N ∩ band (len N) r;
      ∀ {f : ℝ → ℂ}, Continuous f →
      (∀ x ∈ A, ‖f x‖ ≤ F * ∑ i ∈ range H, ‖SΛ N (x+(i:ℝ)/H)‖) →
      ∀ j : ℤ, ‖∫ x in A, conj (f x) * sharpSum N
        (fun n => R.g N n * Trunc.sift ⌈(N:ℝ)^R.alpha⌉₊ n)
        (x+(j:ℝ)/H)‖ ≤ (N:ℝ) / logScale N ^ k := by
  obtain ⟨η, hη, hη', hdet⟩ := hd
  filter_upwards [hdet, Trunc.y_le (Tag.Row.alpha_pos hR),
    typeI_tag R hR H hH F hF η hη hη' (k+1),
    typeII H hH F 10000 η hF (by norm_num) hη hη' (k+1),
    Trunc.error_bound H F 10000 (k+1), eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3:ℝ))] with N hd hy hI hII hE hn hl
  intro A f hf hs j
  have hm : MeasurableSet A :=
    (measurableSet_minor H N).inter (measurableSet_band (len N) r)
  have ha : A ⊆ minor H N := Set.inter_subset_left
  have hline := ha.trans (minor_subset H N)
  have hb : A ⊆ band (len N) r := Set.inter_subset_right
  let X := ⌈(N:ℝ)^R.alpha⌉₊
  have hy' : Trunc.y N ≤ X := by exact_mod_cast hy.trans (Nat.le_ceil _)
  have hx : X ≤ ⌈(N:ℝ)^(1/3:ℝ)⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega)) (Tag.Row.alpha_bounds hR).2)
  have hp (Z : ℕ) (hz : Trunc.y N ≤ 2*Z) (hz' : (Z:ℝ) ≤ (N:ℝ)^R.alpha) :
      ∃ P : Detector N A, P.good Z η := by
    obtain ⟨P,hP⟩ := hd Z hz hz'
    exact ⟨P.restrict hb, hP.restrict hb⟩
  -- The strict inequality Z < ceil(N^α) keeps every block below the
  -- digital cutoff. The Type I bound uses the endpoint floor(N^α).
  have hbii (Z : ℕ) (hz : Z ∈ Trunc.blocks N X) : ∃ P : Detector N A, P.good Z η :=
    hp Z (Trunc.blocks_spec hz).2.2.1 (Nat.lt_ceil.mp (Trunc.blocks_spec hz).2.2.2).le
  have hyf := Nat.le_floor hy
  obtain ⟨P,hP⟩ := hp ⌊(N:ℝ)^R.alpha⌋₊ (by omega) (Nat.floor_le (by positivity))
  have hg (m : ℕ) (hm : m ∈ Icc 1 N) : |R.g N m| ≤ 10000 :=
    Tag.Row.g_bound hR hn (mem_Icc.mp hm).2
  have hshift : Continuous (fun x : ℝ => x + (j:ℝ)/H) := continuous_id'.add continuous_const
  have hn' : 0 < N := by omega
  refine le_trans ?_ (pair_save (show 3 ≤ logScale N from le_trans hl (log_le_logScale hn' le_rfl)))
  refine pair_three hline hf ?_ ?_ ?_ ?_ (hI hm ha P hP hf hs j)
    (hII hm ha hf hs hx hbii hg j) (hE hm hline hf hs hg ((j:ℝ)/H))
  · exact (continuous_sharpSum _ _).comp hshift
  · exact continuous_finsetSum _ fun Z _ => (Trunc.box_continuous _ _ _ _).comp hshift
  · exact (continuous_sharpSum _ _).comp hshift
  · exact fun x => Trunc.expand_error hy' (R.g N) (fun p hp _ hs => R.g_mul p hp hs) _

end Lin2

end
