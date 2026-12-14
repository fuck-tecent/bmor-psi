import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEWeights
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDotDef

/-! Summing the mixed estimate by Cauchy–Schwarz in the level.
Both auxiliary losses enter under the square root. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

private lemma weighted_cross {s : Finset ℕ} {f g t : ℕ → ℝ} {M K : ℝ} (hK : 0 < K)
    (hm : ∀ r ∈ s, (r : ℝ) ≤ M) (hf : ∀ r ∈ s, 0 ≤ f r) (hg : ∀ r ∈ s, 0 ≤ g r)
    (h : ∀ r ∈ s, t r ^ 2 ≤ K * r * f r * g r) :
    (∑ r ∈ s, t r) ^ 2 ≤ K * M * (∑ r ∈ s, f r) * ∑ r ∈ s, g r := by
  rw [mul_sum s f (K * M)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s ?_ hg fun r hr => ?_
  · exact fun r hr => mul_nonneg (mul_nonneg hK.le ((Nat.cast_nonneg r).trans (hm r hr))) (hf r hr)
  · exact (h r hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm r hr) hK.le) (hf r hr)) (hg r hr))

private lemma mixed_cost {K D B Q V U H M ε S F G : ℝ}
    (hk : 0 < K) (hd : 0 < D) (hb : 0 < B) (hq : 0 < Q) (hv : 0 < V)
    (hu : 0 < U) (hh : 0 < H) (hm : 0 < M) (he : 0 < ε) (hUQ : U ≤ Q)
    (hG : 0 ≤ G) (hf : F ≤ D * U ^ ε * H ^ 2 * U ^ 2)
    (hg : G ≤ B * Q ^ ε * (Q * V) * M) (hs : S ^ 2 ≤ K * M * F * G) :
    S ≤ Real.sqrt (K * D * B) * Q ^ ε * (Real.sqrt (Q * V) * M * H * U) := by
  apply le_of_sq_le_sq _ (by positivity)
  have hf' : F ≤ D * Q ^ ε * H ^ 2 * U ^ 2 := hf.trans (by gcongr)
  calc
    _ ≤ K * M * (D * Q ^ ε * H ^ 2 * U ^ 2) * (B * Q ^ ε * (Q * V) * M) :=
      hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf' (by positivity)) hg hG (by positivity))
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ K * D * B by positivity),
        Real.sq_sqrt (show 0 ≤ Q * V by positivity)]
      ring

theorem sum_crossed_of_bounds {a : ℤ}
    (hcross : ∃ K : ℝ, 0 < K ∧ ∀ (r : ℕ) (C M : ℝ) (s : Finset ℤ) (b : ℤ → ℂ),
      2 ≤ r → 0 < C → 32 ≤ M →
      ‖crossed r C β₀ β₀ (trig s b) (fc M)‖ ^ 2 ≤ K * r * (∑ n ∈ s, ‖b n‖ ^ 2) *
        (dot r (seed (C ^ 2) (fc M) β₀) (seed (C ^ 2) (fc M) β₀)).re)
    (hcoeff : ∀ {ε : ℝ}, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ U H : ℕ, 1 ≤ H → H ≤ U →
      ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
        (∑ r ∈ rows U, ‖cSum a U H α r 0‖) ≤ K * (U : ℝ) ^ ε * H * U ∧
        (∑ r ∈ rows U, ∑ n ∈ ns a U H, ‖cSum a U H α r n‖ ^ 2) ≤
          K * (U : ℝ) ^ ε * (H : ℝ) ^ 2 * (U : ℝ) ^ 2 ∧
        (∑ r ∈ rows U, ∑ n ∈ ns a U H, ‖cSum a U H α r n‖) ≤
          K * (U : ℝ) ^ ε * (H : ℝ) ^ 2 * (U : ℝ) ^ 2)
    (hmass : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ Q V U : ℕ,
      1 ≤ V → 256 * V ≤ Q → 1 ≤ U → U ≤ V → Q ≤ U ^ 2 * V →
      (∑ r ∈ rows U, (dot r (seed ((Q : ℝ) ^ 2) (fc ((Q : ℝ) / (4 * V))) β₀)
        (seed ((Q : ℝ) ^ 2) (fc ((Q : ℝ) / (4 * V))) β₀)).re) ≤
        K * (Q : ℝ) ^ ε * ((Q : ℝ) * V) * max ((U : ℝ) ^ 2) Q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q V H U : ℕ, 1 ≤ V → 256 * V ≤ Q → 1 ≤ H → H ≤ U →
      U ≤ V → Q ≤ U ^ 2 * V → ∀ α : ℕ → ℕ → ℂ, (∀ h x, ‖α h x‖ ≤ 1) →
      (∑ r ∈ rows U, ‖crossed r Q β₀ β₀ (trig (ns a U H) (cSum a U H α r))
        (fc ((Q : ℝ) / (4 * V)))‖) ≤
        K * (Q : ℝ) ^ ε * (Real.sqrt ((Q : ℝ) * V) * max ((U : ℝ) ^ 2) Q * H * U) := by
  obtain ⟨K,hK,hk⟩ := hcross
  obtain ⟨D,hD,hd⟩ := hcoeff hε
  obtain ⟨B,hB,hb⟩ := hmass ε hε
  refine ⟨Real.sqrt (K * D * B), by positivity, ?_⟩
  intro Q V H U hV hQV hH hHU hUV hQU α hα
  have hU : 1 ≤ U := hH.trans hHU
  have hq : 0 < Q := by omega
  have hq' : (0 : ℝ) < Q := by positivity
  have hv' : (0 : ℝ) < V := by positivity
  have hUQ : U ≤ Q := by omega
  have hu2 : 256 ≤ U ^ 2 := Nat.le_of_mul_le_mul_right (hQV.trans hQU) hV
  let M := (Q : ℝ) / (4 * V)
  have hm : 32 ≤ M := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * V)).mpr
    have hh : (256 : ℝ) * V ≤ Q := by exact_mod_cast hQV
    linarith only [hh,hv']
  let F := seed ((Q : ℝ) ^ 2) (fc M) β₀
  have hr (r : ℕ) (hr : r ∈ rows U) : 2 ≤ r := by
    have := (mem_filter.mp hr).2
    omega
  have hg (r : ℕ) (hr' : r ∈ rows U) : 0 ≤ (dot r F F).re := by
    have hr₁ := hr r hr'
    have h := (sq_nonneg _).trans (hk r Q M {1} (fun _ => 1) hr₁ hq' hm)
    simp only [sum_singleton, norm_one, one_pow, mul_one] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have hf := (hd U H hH hHU α hα).2.1
  have hmass' := hb Q V U hV hQV hU hUV hQU
  refine mixed_cost hK hD hB hq' hv' (by positivity) (by positivity) (by positivity) hε
    (by exact_mod_cast hUQ) (sum_nonneg hg) hf hmass' ?_
  refine weighted_cross hK (fun r h => ?_) (fun _ _ => by positivity) hg (fun r h => ?_)
  · exact (show (r : ℝ) ≤ (U : ℝ) ^ 2 by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).2).trans (le_max_left _ _)
  · exact hk r Q M (ns a U H) (cSum a U H α r) (hr r h) hq' hm

end Dwork.Tau.Mean.Geom
