import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack063
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack086
import Conjectures.TwinPrimes.RefinedChenCount1715218.BdPack056
import Conjectures.TwinPrimes.RefinedChenCount1715218.CenterPack087
import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack075
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack066
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section ReboundZeroPack088

noncomputable section
open Finset Filter Real TwinSwitch.RChenDisp
open scoped Classical
namespace Chen1715.High

open Chen1715.High.Zero

theorem Zero.absorb {L D m n : ℝ} (hL : 24576 ≤ L) (hd : 0 < D)
    (hm : 0 ≤ m) (A J : ℕ) :
    24 * (1024*m*n^2 * L^J) / (D*L^(J+1+A)) ≤ m*n^2 / (D*L^A) := by
  have hl : 0 < L := by linarith
  rw [pow_add,pow_succ]
  field_simp
  rw [pow_succ L J]
  linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ m*n^2 * L^J)]

theorem zero_error (A B : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S E : ℕ, 0 < N → N ≤ H → 0 < Q → 0 < R → R ≤ H → 0 < S → S ≤ H →
      0 < E → (Q:ℝ)*(H:ℝ)^(1/10^7:ℝ) ≤ N → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) →
      ∀ (β : ℕ → ℂ) (F : ℕ → ℝ), ColumnWeight H R S B u β → ShortWeight H N K F →
        ∑ e ∈ aux E, ‖fullZero M N Q (bulkT R S) β F e -
          weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖ ≤
        (M:ℝ)*(N:ℝ)^2/(Q*log H ^ A) := by
  let J := shortCost + logCost B
  let K₀ := J + 1 + A
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [eventual_room K₀ hu] with H h
  intro M N Q R S E hN hN' hQ hR hR' hS hS' hE hQ' hE' β F hb hf
  obtain ⟨hH,hl,hb',hd⟩ := h
  have hl₁ : 1 ≤ log H := by linarith
  have hl₅ : 5 ≤ log H := by linarith
  have hw : 1 ≤ log H ^ K₀ := one_le_pow₀ hl₁
  have hf' : log H ^ K₀ ≤ log H ^ K := pow_le_pow_right₀ hl₁ hK
  have hl' : 0 < log H := zero_lt_one.trans_le hl₁
  simp_rw [full_expand,weighted_expand hN,← sum_sub_distrib]
  refine le_trans ?_ (Zero.absorb hl (Nat.cast_pos.mpr hQ) (Nat.cast_nonneg M) A J)
  apply aggregate (by positivity) (zero_lt_one.trans_le hw) hQ hE
  intro e he q hq
  have hqe := moduli_room (zero_lt_one.trans_le hw) hd hq he hQ' hE'
  exact block_estimate hH hl₅ hN hN' (Nat.mul_pos hR hS) (Nat.mul_le_mul hR' hS')
    (outer_mem hq).1 (hE.trans_le (aux_mem he).1) hw hqe hf' hb' hf hb M Q

end Chen1715.High
end

end ReboundZeroPack088

section ReboundVariancePack089

noncomputable section
open Finset Filter Real TwinSwitch.RChenDisp Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Chen1715.High

theorem variance_of_pairs (A B : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
      ∀ (M N Q R S E : ℕ), Geometry.Physical H M N Q R S →
      M*N ≤ H → 0 < E → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) →
      ∀ (β : ℕ → ℂ) (F : ℕ → ℝ), ColumnWeight H R S B u β → ShortWeight H N K F →
      R4BDHAt H N 12 1 (A+1+2*2^B+1) (1/(2*10^7):ℝ) (fun n => (F n:ℂ)) →
      (∑ e ∈ aux E, ‖weightedPairs N Q (bulkT R S) β F e (pairCount M) -
        weightedPairs N Q (bulkT R S) β F e (fun q t u _ _ => jointZero M q t u)‖) ≤
        2*((M:ℝ)*N^2/(Q*log H^(A+1))) →
      (∑ e ∈ aux E, smoothVariance M N Q (bulkT R S) β F e) ≤ (M:ℝ)*N^2/(Q*log H^A) := by
  obtain ⟨K₀,hzero⟩ := zero_error (A+1) B hu
  obtain ⟨K₁,hactual⟩ := actual_error (A+1) B hu
  refine ⟨max K₀ (max K₁ 1),?_⟩
  intro K hK
  obtain ⟨hK₀,hK₁,hKpos⟩ := (show K₀ ≤ K ∧ K₁ ≤ K ∧ 1 ≤ K from by simpa using hK)
  have hlog := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hzero K hK₀, hactual K hK₁, center_bound (A+1) B,
    Cross.eventually_high_mixed_budget (A+1) B K u,
    hlog.eventually (eventually_ge_atTop (11:ℝ)),
    hlog.eventually (eventually_ge_atTop ((2:ℝ)^(2*2^B:ℕ)))]
    with H hz ha hc hm hl hblog
  intro M N Q R S E h hMN hE he β F hb hf hBD hp
  obtain ⟨hEN,_,hQM,hQE⟩ := variance_scales h he
  have hH : 0 < H := h.mPos.trans h.mLe
  have hr : (4*(R*S:ℕ):ℝ) ≤ H := by
    exact_mod_cast (show 4*(R*S) ≤ H by rw [← mul_assoc]; exact h.linkedUpper)
  have hs : ((R*S:ℕ):ℝ)*sqrt N*(H:ℝ)^(1/1000:ℝ) ≤ M := by
    rw [Nat.cast_mul]; exact h.linkedSaving
  have ho := variance_odd hl hKpos hf
  refine variance_combine hl ?_ ?_ ?_ ?_ ?_ hp
  · exact ha M N Q R S E h.mPos hMN h.nPos h.nLe h.qPos h.rPos h.rLe h.sPos h.sLe hE
      h.shortSlack he β F hb hf
  · exact hz M N Q R S E h.nPos h.nLe h.qPos h.rPos h.rLe h.sPos h.sLe hE
      h.shortSlack he β F hb hf
  · exact zero_sum_le (M := M) (A := A+1) (J := B) hH hE h.qPos hQE
      (bulkT R S) (variance_linked h) β F hb.size hblog hBD
  · exact hm M N Q R S E β F h.qPos h.rPos h.sPos hE h.shortOrder hMN h.shortSlack
      he hr hs hf hb ho
  · exact hc M N Q R S E (bulkT R S) β F h.mPos h.qPos (Nat.mul_pos h.rPos h.sPos)
      hE hEN h.nLe h.qLe h.rLe h.sLe hQM (Subset.refl _) hf.size hb.size

end Chen1715.High
end

end ReboundVariancePack089
