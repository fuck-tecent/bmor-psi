import Conjectures.Goldbach.Ogp12FactorWeighted.FwAdmit
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPacket
import Conjectures.Goldbach.Ogp12FactorWeighted.FwABox

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open scoped Classical
variable {X θ σ α β δ G F L R A B : ℝ} {c : ℕ} {Q : Finset ℕ} {W : Finset (ℤ × ℤ)}

lemma fw_good_core (e : FwEnv X α δ G F L) {q : ℕ} (hq : q ∈ fwGoodQ X θ σ G c) : HasCore F q := by
  obtain ⟨m,hd,hp,hs,hc⟩ := fwSquarePart (fw_good_bounds e.size hq).1 (mem_filter.mp hq).2.2
  have hl : 1 ≤ L := by linarith [e.large]
  have hg : 1 ≤ G := by linarith [e.fine]
  refine ⟨m,hp,hs,hd,hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hg (by decide : 8*2 ≤ 100)).trans
    (e.save.trans ((le_self_pow₀ hl (by decide)).trans e.big))

lemma fw_rad_box {z : ℤ × ℤ} (ha : 0 ≤ A) (hs : (rad z : ℝ) ≤ A ^ 2) : z ∈ fwBox A := by
  rw [rad_real] at hs
  rw [fwBox_mem]
  constructor <;> apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) ha <;>
    rw [sq_abs] <;> linarith [sq_nonneg (z.1 : ℝ),sq_nonneg (z.2 : ℝ)]

lemma fw_band_box (ha : 0 ≤ A) (z : ℤ × ℤ) (hz : z ∉ fwBox A) : fwBand X α A z = 0 := by
  by_contra hn
  have h := mem_disc.mp (band_support_disc true (fwLargeCut X α) (Nat.floor_le (sq_nonneg A)) hn)
  exact hz (fw_rad_box ha ((Nat.cast_le.mpr h).trans (Nat.floor_le (sq_nonneg A))))

lemma fw_frozen_support {α : ℝ} (hs : A ^ 2 * B ^ 2 = X) {w z : ℤ × ℤ} (hw : (rad w : ℝ) ≤ B ^ 2)
    (hz : fwBand X α A z ≠ 0) : (rad w : ℝ) * rad z ≤ X := by
  have hn := mem_disc.mp (band_support_disc true (fwLargeCut X α) (Nat.floor_le (sq_nonneg A)) hz)
  exact (mul_le_mul hw ((Nat.cast_le.mpr hn).trans (Nat.floor_le (sq_nonneg A))) (by positivity)
    (sq_nonneg _)).trans_eq ((mul_comm _ _).trans hs)

lemma fw_assemble_block (e : FwEnv X α δ G F L) (hθ : θ < 3 / 22) (s : ExtScale X R A B F L)
    (hQ : Q ⊆ fwGoodQ X θ σ G c) (hW : W ⊆ fwGoodW X α β G)
    (hr : ∀ q ∈ Q, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hR : R ≤ X)
    (hb : ∀ w ∈ W, (rad w : ℝ) ≤ B ^ 2) :
    FwBlock X θ R (B ^ 2) L (packetWidth R A B L) Q (fun _ => c) W (fwBand X α A) := by
  obtain ⟨hl, _, hb', hr', ha, hx⟩ := s.ones
  have hg := e.fine
  have hw : W ⊆ fwDirections X α β := hW.trans (filter_subset _ _)
  have hq : Q ⊆ unitModuli X θ (fun _ => c) := fun _ h => fw_good_unit hx (hQ h)
  have hf (w : ℤ × ℤ) (hw : w ∈ W) (z : ℤ × ℤ) (hz : fwBand X α A z ≠ 0) :=
    fw_frozen_support s.size (hb w hw) hz
  have he : 0 < packetWidth R A B L := by unfold packetWidth; positivity
  refine ⟨⟨hx, by positivity, sq_nonneg _, by positivity, he, ?_, ?_, ?_, ?_, ?_⟩,
    hθ, hR, hq, (fun _ h => (mem_filter.mp (hw h)).2.2.1), (fun _ h => fwDirection_size (hw h)),
    band_bound _ _ _, hf⟩
  · exact fun w h => ⟨(fwDirection_size (hw h)).1, hb w h,
      (mem_filter.mp (hW h)).2.trans ((le_self_pow₀ (by linarith : 1 ≤ G) (by decide : (4 : ℕ) ≠ 0)).trans e.cutoff)⟩
  · exact fun q h => ⟨hr q h, (mem_filter.mp (hq h)).2, (mem_filter.mp (hQ h)).2.1.trans e.cutoff⟩
  · intro q h w h'
    apply bandKernel_normal e.logs he s.width_le _ (by positivity)
    have hsq : Real.sqrt X = A * B := by rw [← s.size, ← mul_pow, Real.sqrt_sq (by positivity)]
    rw [hsq, packetWidth]
    have := e.logs
    exact (mul_le_mul (mul_le_mul e.log (hr q h).2 (by positivity) (by positivity)) (hb w h')
      (by positivity) (by positivity)).trans_eq (by field_simp)
  · apply band_support_disc
    exact (Nat.floor_le (sq_nonneg A)).trans ((le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ hb')).trans_eq s.size)
  · intro q _ w h
    refine ⟨fun z => ?_, fun z hz => ⟨hf w h z (mask_ne hz).2, (mask_ne hz).1⟩⟩
    unfold mask; split
    · exact band_bound _ _ _ _
    · simp


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
