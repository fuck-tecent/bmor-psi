import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Level

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed MidpointDebit Euler
open scoped Classical Topology
noncomputable section

def cap (H s : ℝ) := 2 * Real.exp Real.eulerMascheroniConstant / s * (1+H)

lemma cap_cont (H : ℝ) : ContinuousOn (cap H) (Set.Icc (3/2) 4) := by
  unfold cap
  exact (continuousOn_const.div continuousOn_id (fun x hx => by
    change x ≠ 0; linarith [hx.1])).mul continuousOn_const

lemma first_cont : ContinuousOn firstFactor (Set.Icc 2 4) := by
  unfold firstFactor
  have ht : ContinuousOn (fun s : ℝ => Real.log (s-1)) (Set.Icc 2 4) :=
    (continuousOn_id.sub continuousOn_const).log fun x hx => by
      change x-1 ≠ 0; linarith [hx.1]
  exact (continuousOn_const.mul ht).div continuousOn_id fun x hx => by
    change x ≠ 0; linarith [hx.1]

lemma base_estimate (B H : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r : ℕ, ∀ a s : ℝ, Form N q r r a s → 3/2+1/100 ≤ s → s ≤ 4 →
      (N:ℝ)^a ≤ baseCut N r →
      (∀ d : ℝ, 0 < d → d ≤ 1/100 → bigF (s-d) ≤ cap H (s-d)) →
      ((baseSet N q r).card:ℝ) ≤ (cap H s * amp / a + ε)*scale N q r + costError B N q r r := by
  obtain ⟨δ,hd,hmax,hpert⟩ := perturb (show 0 < ε/20 by positivity) (cap_cont H)
  obtain ⟨K,hK⟩ := upper_density hd
  filter_upwards [prepare_level B K hd hmax] with N h
  intro hev q inst hq r a s hf h1 h2 hcut hcap
  have hh := h q hq r r a s hf (by linarith)
  have hn : 2 ≤ N := by have := hh.hn; omega
  have ha := hf.lo
  unfold cutoff at ha
  have ha' : 0 < a := by linarith
  let X := (N:ℝ)^a
  let D := level X (s-δ)
  let w := upperRosserSetWeight D
  have hp : 1 < X := lt_of_lt_of_le one_lt_two hh.hX
  have hpa : 0 < X := by linarith
  have hlog : s-δ = Real.log (X^(s-δ))/Real.log X := by
    rw [Real.log_rpow hpa,mul_div_cancel_right₀ _ (Real.log_pos hp).ne']
  have hm := hK N q hev X hh.big hh.hU D (X^(s-δ)) (s-δ)
    (by positivity) rfl hlog (by linarith) (by linarith)
  have hu := rosser_upper hh.params
  have hu' : Majorant N (seedLevel B N) r r (baseCut N r)
      (liftWeight N (marked r r) D X w) := by
    refine ⟨hu.1,fun n hn hn' => le_trans ?_ (hu.2 n hn hn')⟩
    have himp : sift N r r n (baseCut N r) → sift N r r n ((N:ℝ)^a) :=
      fun h => ⟨h.1,h.2.1,fun p hp => hcut.trans (h.2.2 p hp)⟩
    split_ifs <;> norm_num <;> tauto
  apply (base_bound (q := q) hn hu').trans
  rw [density_eq hh.params]
  apply add_le_add_left
  have hb := hm.trans (mul_le_mul_of_nonneg_right (add_le_add (hcap δ hd hmax) le_rfl) (prod_nn X))
  apply (mul_le_mul_of_nonneg_left hb (count_nn hh.hn q _)).trans
  rw [model_factor hn hq ha' hh.hq hh.params.pos hf.cop]
  have ht := (abs_le.mp (hpert s _ _ δ h1 h2 hh.hR hh.hy (abs_of_pos hd).le)).2
  have hs : (cap H (s-δ)+δ)*ratio N X*inflation (marked r r)/a ≤ cap H s*amp/a + ε := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ ha']
    exact ht.trans (by linarith only [mul_le_mul_of_nonneg_left ha he.le])
  rw [show marked r r = r by simp [marked]] at hs ⊢
  exact mul_le_mul_of_nonneg_right hs (scale_nonneg hn hq.1 r)

lemma pair_estimate (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r ∈ active N q, ∀ t ∈ inner N r, ∀ a s : ℝ, Form N q r t a s →
      2+1/100 ≤ s → s ≤ 4 → aCut N r = (N:ℝ)^a →
      (firstFactor s * amp / a - ε)*(bq N q * U N / (marked r t:ℝ)) ≤
        ((creditSet N q r t).card:ℝ) + costError B N q r t := by
  obtain ⟨δ,hd,hmax,hpert⟩ := perturb (show 0 < ε/20 by positivity) first_cont
  obtain ⟨K,hK⟩ := lower_density hd
  filter_upwards [prepare_level B K hd hmax] with N h
  intro hev q inst hq r hr t ht a s hf h1 h2 hcut
  have hh := h q hq r t a s hf (by linarith)
  have hn : 2 ≤ N := by have := hh.hn; omega
  have ha := hf.lo
  unfold cutoff at ha
  have ha' : 0 < a := by linarith
  let X := (N:ℝ)^a
  let D := level X (s-δ)
  have hD : K ≤ D := by exact_mod_cast hh.big.trans hh.params.level
  have hs : 0 < s-δ := by linarith
  have hX : X ≤ (D:ℝ)^(1/(s-δ)) := by
    have hxd : X^(s-δ) ≤ (D:ℝ) := by
      unfold D level
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hpow := Real.rpow_le_rpow (by unfold X; positivity) hxd (show 0 ≤ 1/(s-δ) by positivity)
    rw [← Real.rpow_mul (by unfold X; positivity),mul_one_div_cancel hs.ne',Real.rpow_one] at hpow
    exact hpow
  have hm := hK N q hev X hh.hX hh.hU D hD (s-δ) (by linarith) (by linarith) hX
  have hu := rosser_lower hh.params
  rw [← hcut] at hu
  have hv := credit_bound hn hr ht hu
  rw [hcut,density_eq hh.params] at hv
  apply le_trans _ (sub_le_iff_le_add.mp hv)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (count_nn hh.hn q _))
  rw [model_factor hn hq ha' hh.hq hh.params.pos hf.cop]
  have hy := (abs_le.mp (hpert s _ _ (-δ) h1 h2 hh.hR hh.hy (by rw [abs_neg,abs_of_pos hd]))).1
  have hb : 0 ≤ bq N q := (by norm_num : (0:ℝ) ≤ 2/5).trans (bq_lower N q hq.1)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg hb (U_pos hn).le) (Nat.cast_nonneg _))
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ ha']
  unfold X at *
  linarith only [hy,mul_le_mul_of_nonneg_left ha he.le]

end
end SignedDebit.Sieve
