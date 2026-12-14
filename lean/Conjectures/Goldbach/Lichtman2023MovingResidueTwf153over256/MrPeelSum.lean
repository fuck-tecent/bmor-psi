import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeel

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
namespace MR
namespace Peel

private theorem tags_card {k : ℕ} (hl : 3 ≤ Real.log ((2^k:ℕ):ℝ)) :
    ((tags k).card:ℝ) ≤ (Real.log ((2^k:ℕ):ℝ))^8 := by
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlog : (k:ℝ) ≤ 2 * Real.log ((2^k:ℕ):ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hh : ((powers k).card:ℝ) ≤ Real.log ((2^k:ℕ):ℝ)^2 := by
    have h : (powers k).card ≤ k+1 := card_image_le.trans_eq (card_range _)
    exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add, Nat.cast_one]; nlinarith)
  simp only [tags, card_product, Nat.cast_mul]
  exact (mul_le_mul hh (mul_le_mul hh (mul_le_mul hh hh (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

private theorem within {q a k : ℝ} {x : Shell} {f g j : ℕ → ℝ}
    (he : q*a*k = x.D) (hf : Supported q f) (hg : Supported a g) (hj : Supported k j) :
    Within x f g j := by
  intro u v z hu hv hz
  rw [← he]
  apply Nat.le_floor
  push_cast
  have h₁ : (u:ℝ) ≤ q := le_of_not_gt fun h => hu ((hf u).2 (Or.inr h))
  have h₂ : (v:ℝ) ≤ a := le_of_not_gt fun h => hv ((hg v).2 (Or.inr h))
  have h₃ : (z:ℝ) ≤ k := le_of_not_gt fun h => hz ((hj z).2 (Or.inr h))
  have hq := (Nat.cast_nonneg u).trans h₁
  have ha := (Nat.cast_nonneg v).trans h₂
  gcongr

end Peel

open Peel

theorem medium_of_peel {ε : ℝ} (h : PeelBound ε) : MediumBound ε := by
  intro p
  obtain ⟨u,hu⟩ := h (p+1+8)
  refine ⟨u, ?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hu,ht.eventually rate_ready,ht.eventually (loss_bound (p+1)),
    ht.eventually r4_two_mem,hlog.eventually_ge_atTop 3]
      with k h₁ hh h₂ h₃ hl H x hx M N B α hr ha
  obtain ⟨q,w,t,cap⟩ := capacity hx hr
  obtain ⟨f,g,j,hf,hg,hj,he⟩ := hx.twf q w t cap.qp cap.wp cap.kp cap.prod
  have hf' := fun n => (hf n).1
  have hg' := fun n => (hg n).1
  have hj' := fun n => (hj n).1
  have hi := within cap.prod hf hg hj
  have hL : 3 ≤ Real.log H := hl
  unfold action
  rw [split_entries (f := f) (g := g) (j := j) hx.le he,reindex (k := k) hx.le h₃ hi]
  refine (abs_add_le _ _).trans ((add_le_add ?_ (h₂ hx hr f g j hf' hg' hj')).trans
    (BB.Blocks.save_join (by linarith only [hL] : 2 ≤ Real.log H) p))
  apply BB.Blocks.sum_save _ _ (by linarith only [hL]) (tags_card hL)
  intro T _
  by_cases hn : block H T.1 T.2.1 T.2.2.1 T.2.2.2 x f g j
      (fun q => centered H x.J q (α*B)) = 0
  · rw [hn,abs_zero]
    exact BB.Blocks.save_nonneg _ _
  exact h₁ x hx M N B α hr ha _ _ _ _
    (live_params (T := T) hx hr cap hf hg hj hh hi hn) f g j hf' hg' hj'

end MR
end
