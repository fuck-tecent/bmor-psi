import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.PacketRows
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.PacketCost

/-! Transfer from a quadratic mean with arbitrary bounded coefficients
to a packet of rows. For Q below 256 V the length of the frequency
sum is already small enough to use the triangle inequality alone. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean

private lemma packet_sqrt {S E P T W Q V R C : ℝ} (hc : 0 < C)
    (hq : 0 < Q) (hv : 0 < V) (ht : 0 ≤ T)
    (hs : S ^ 2 ≤ Q * V * E) (he : E ≤ C * R * P)
    (hp : (W / Q) ^ 2 * (Q * V) * R * P ≤ 5 * T ^ 2) :
    W / Q * S ≤ Real.sqrt (5 * C) * T := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (W / Q) ^ 2 * (Q * V * (C * R * P)) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left he (by positivity)))
        (by positivity)
    _ = C * ((W / Q) ^ 2 * (Q * V) * R * P) := by ring
    _ ≤ C * (5 * T ^ 2) := mul_le_mul_of_nonneg_left hp hc.le
    _ = _ := by ring

theorem packet_of_energy {a : ℤ} {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 1000000)
    (h : EnergyBound a) : PacketBound a e := by
  obtain ⟨C,hC,hE⟩ := h e he
  refine ⟨max 256 (Real.sqrt (5 * C)), by positivity, ?_⟩
  intro X Q u U v V w W H hX hQ _hQlo hQhi hc hu hH hHhi β hβ
  obtain ⟨huU,hvV,hwW,huv,_,hp,hU,hW,_⟩ := hc
  have hU1 : 1 ≤ U := by omega
  have hV1 : 1 ≤ V := by omega
  have hW1 : 1 ≤ W := by omega
  have hq : (0 : ℝ) < Q := by positivity
  have hv : (0 : ℝ) < V := by positivity
  obtain ⟨hqX,hHU,hqUV,hsmall,hcost⟩ := Packet.budget
    (by exact_mod_cast (show 1 ≤ X by omega)) hq (by positivity) hv (by positivity)
    (by positivity) he he' hQhi (by exact_mod_cast huv) (by exact_mod_cast hp) hU hW hHhi
  by_cases hsep : 256 * V ≤ Q
  · have henergy := hE X Q V H U hX hQ (by exact_mod_cast hqX) hV1 hsep hH
      (by exact_mod_cast hHU) hU1 huv (by exact_mod_cast hqUV) (Packet.cut u β) (Packet.cut_le u hβ)
    exact (packet_sqrt hC hq hv (by positivity) (Packet.quadratic a hu Q v V H β) henergy hcost).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hsep' : (Q : ℝ) ≤ 256 * V := by exact_mod_cast (le_of_not_ge hsep)
    exact ((mul_le_mul_of_nonneg_left (Packet.crude a Q u U v V H hβ) (by positivity)).trans
      (hsmall hsep')).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Dwork.Tau.Mean
