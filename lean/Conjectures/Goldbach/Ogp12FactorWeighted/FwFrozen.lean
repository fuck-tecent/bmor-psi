import Conjectures.Goldbach.Ogp12FactorWeighted.FwAssemble
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBand
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAFrozenSum
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPLifts
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSource

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section


variable {X θ α δ G F L R A B : ℝ} {c : ℕ} {Q : Finset ℕ} {W : Finset (ℤ × ℤ)} {d : ℕ → ℕ}

lemma ExtScale.thin (s : ExtScale X R A B F L) : packetWidth R A B L ≤ 1/L^100 := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  rw [packetWidth,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht : L ^ 101 ≤ F ^ 100 :=
    (pow_le_pow_right₀ hl (by decide : 101 ≤ 1000)).trans (s.big.trans (le_self_pow₀ hf (by decide)))
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ R*B)]) s.width

lemma ExtScale.side_le (s : ExtScale X R A B F L) : B ≤ A := by
  obtain ⟨_,hf,hb,hr,_,_⟩ := s.ones
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hf) hr)).trans s.width

lemma fw_height (e : FwEnv X α δ G F L) (s : ExtScale X R A B F L)
    {r : ℕ} (hr' : (r:ℝ) ≤ R) :
    4 * (66*Real.log X / packetWidth R A B L) * r * B ≤ 4*A := by
  obtain ⟨hl,hf,hb,hr,ha,_⟩ := s.ones
  have hx := e.logs
  rw [packetWidth]
  exact le_trans (by gcongr; exact e.log : 4 * (66*Real.log X / (L*R*B/A)) * r * B ≤
    4 * (L / (L*R*B/A)) * R * B) (by field_simp; exact le_rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem fw_block_energy (e : FwEnv X α δ G F L) (s : ExtScale X R A B F L)
    (hcore : ∀ r ∈ Q.image d, HasCore F r)
    (hmain : X ^ (1/2:ℝ) ≤ A^2)
    (p : FwBlock X θ R (B^2) L (packetWidth R A B L) (Q.image d) (fun _ => c) W (fwBand X α A))
    (hn : Q.Nonempty) (hw : W.Nonempty)
    (hfac : d = id ∨ FwFactors X B (L^100) G Q c d)
    (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) :
    (∑ r ∈ Q.image d, ∑ w ∈ W, fwEnergy r w (bandKernel X (packetWidth R A B L))
      (fwFrozen Q c η d r w (fwBand X α A))) ≤ 4*G^2*(X/L) := by
  obtain ⟨hl,_,hb,hr,ha,hx⟩ := s.ones
  have hmain' := fw_packet_saving s p e.physical hcore (e.major A (by positivity) hmain)
    ((band_energy _ _ _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (sq_nonneg A)) (by norm_num)))
  rcases hfac with rfl | hfac
  · rw [image_id] at hmain'
    refine (fwFrozen_direct Q (Q.image id) c W η hη _ _).trans (le_trans hmain' ?_)
    have hg : 1 ≤ G := by linarith [e.fine]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hg))
  obtain ⟨C,hc,hc',hs⟩ := e.spec
  obtain ⟨q,hq⟩ := hn
  obtain ⟨w,hw⟩ := hw
  have hp := p.normal (d q) (mem_image_of_mem d hq) w hw
  let D := packetWidth R A B L
  have hd : 0 < D := p.width
  have hx' := e.logs
  have he : 1 / (1/D) = D := one_div_one_div _
  refine fwFrozen_bound hfac s.size.le e.logG e.million e.save PDisp.circleBound PDisp.intersections
    hc hc' hs (by positivity : 0 < 1/D) (by positivity : 0 ≤ 66*Real.log X/D)
    (by rw [he];exact s.thin) ?_ hb s.side_le (fun r hr => fw_height e s (p.moduli r hr).1.2)
    _ p.coeff (fw_band_box (by positivity)) _ hp.1.1 hp.2.le ?_
    (fun _ hk => fwBand_support e.logs hd s.width_le hk) η hη
    (fun _ h => fw_rad_box (by positivity) (p.norms _ h).2.1) hmain' _
  · rw [div_div_div_cancel_right₀ hd.ne',div_one]
    exact e.log
  · intro k _
    rw [he]
    exact fwBand_norm e.logs hd k


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
