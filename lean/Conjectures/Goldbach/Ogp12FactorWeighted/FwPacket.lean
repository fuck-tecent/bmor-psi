import Conjectures.Goldbach.Ogp12FactorWeighted.FwCost
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSRowsScarce

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

variable {X R A B F L θ U : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ}

set_option maxRecDepth 4096 in
theorem fw_packet_saving (s : ExtScale X R A B F L) (p : FwBlock X θ R (B ^ 2) L (packetWidth R A B L) Q c W f)
    (hphy : physLoss X ≤ L * X) (hcore : ∀ q∈Q, HasCore F q)
    (hs : diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) f)
    (ha : (∑' z, ‖f z‖ ^ 2) ≤ 60 * A ^ 2) :
    totalEnergy Q c W (bandKernel X (packetWidth R A B L)) f ≤ X / L := by
  obtain ⟨hl, _, hb, hr, ha', hx⟩ := s.ones
  have hv := one_le_pow₀ hl (n := 320)
  have hρ : 0 < L ^ 320 / A := by positivity
  have hc : 0 ≤ packetDiskCost A L := by unfold packetDiskCost; positivity
  refine le_trans ?_ (s.final_cost hphy)
  rcases lt_or_ge (R * L ^ 16) B with h | h
  · have hlog : 0 ≤ 1 + Real.log (10 * X) := by linarith [Real.log_nonneg (by linarith : 1 ≤ 10 * X)]
    apply le_add_of_le_of_nonneg _ (by unfold physLoss; positivity)
    refine (long_energy p.toPacket (s.long h) hv hρ hs ha).trans (add_le_add
      (mul_le_mul_of_nonneg_right (s.long_cost p h) (by positivity)) ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ((s.cap h).trans ?_) hc) s.disk_cost
    gcongr; exact le_self_pow₀ hl (by decide)
  have hbudget (U : ℝ) (ho : AdmissibleOrder R A B F U) (keep : ℝ × ℝ → Prop)
      (hg : FwCaptured (B ^ 2) (packetWidth R A B L) U (F ^ 5 * R / A) (L ^ 20)
        (L ^ 320) (L ^ 320 / A) Q c W keep)
      (hk : scarce (B ^ 2 / L ^ 20) (packetWidth R A B L) Q W keep) :
      totalEnergy Q c W (bandKernel X (packetWidth R A B L)) f ≤
        B ^ 2 / L ^ 5 * (60 * A ^ 2) + X / L ^ 3 + physLoss X / L ^ 4 := by
    have he : 8 * L ^ 5 * B ^ 2 * packetDiskCost A L ≤ X / L ^ 3 :=
      (mul_le_mul_of_nonneg_right (by gcongr; norm_num : 8 * L ^ 5 * B ^ 2 ≤ 12 * L ^ 5 * B ^ 2) hc).trans s.disk_cost
    exact (fw_cut_energy p (s.crowd ho) hg (by positivity : 0 < L ^ 4) (by positivity) hk hv hρ hs ha).trans
      (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (s.block_cost p ho)
        (by positivity : 0 ≤ 60 * A ^ 2)) he) (physLoss X / L ^ 4))
  rcases le_or_gt (B^3) (R^2) with hm | hm
  · rcases lt_or_ge (2 * R * L ^ 20) (B ^ 2) with hw | hw
    · have hrb : R ≤ B ^ 2 := le_trans (by linarith : R ≤ 2*R)
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans hw.le)
      exact hbudget _ (s.medium_order hm hrb) (fun t => t ∈ boxUnit)
        (fun q hq t => Or.inr (fw_medium_capture p (s.medium h hm hw) q hq t)) (fun _ ht hn => (hn ht).elim)
    · exact hbudget _ (s.small_order hm) (covered (R*F^4) (L^24/A))
        (fun q hq t => Or.inr (fw_short_capture p (s.short h hm) q hq t))
        (fw_rows_scarce s p.toPacket p.prim hw)
  · exact hbudget _ (s.big_order hm.le) _ (fw_capture p (s.amplified hm.le (s.wide hm.le))
      (fun q hq => by rw [Real.sqrt_sq (by linarith : 0 ≤ B)]; exact s.suitable h hm.le (p.moduli q hq).1.1 ((p.moduli q hq).1.2.trans p.upper) (hcore q hq)))
      (fun _ ht hn => (hn ht).elim)


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
