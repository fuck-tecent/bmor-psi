import Conjectures.Tfc.Tf081.SmallCompare
import Conjectures.Tfc.Tf081.SmallPairObstruction

open MeasureTheory Filter Topology Set Tf086LocalProof
open DotSpherical TF082 TF086compact
namespace TF085

set_option maxHeartbeats 900000 in
theorem unique : UniqueSmall := by
  apply of_sequences
  intro τ hτ ht f g hne
  obtain ⟨sharp,j,hj,hl,hr⟩ := pairLimit hτ ht
    (fun n => (f n).valid) (fun n => (f n).max) (fun n => (f n).rep)
    (fun n => (f n).dec.mono Ioi_subset_Ici_self)
    (fun n => (g n).valid) (fun n => (g n).max) (fun n => (g n).rep)
    (fun n => (g n).dec.mono Ioi_subset_Ici_self)
  have sf (n : ℕ) := pairSingle (hτ n).1 (f n).valid (f n).max (f n).rep
    ((f n).dec.mono Ioi_subset_Ici_self) sharp
  have sg (n : ℕ) := pairSingle (hτ n).1 (g n).valid (g n).max (g n).rep
    ((g n).dec.mono Ioi_subset_Ici_self) sharp
  choose H δ hH hN hK hV hT hd hD using fun n =>
    TF085.compare (f n) (g n) (sf n) (sg n) (hne n)
  obtain ⟨ha,haL,han,hen,_⟩ := trialBubble_mellin
  exact pairObstruction (A:=fun n => ampl (f (j n)).r) (B:=fun n => ampl (g (j n)).r)
    (L:=fun n => logs (f (j n)).r) (J:=fun n => logs (g (j n)).r)
    (H:=fun n => H (j n)) (δ:=fun n => δ (j n))
    (F:=fun n => physicalValue (τ (j n)) (f (j n)).f) (cM:=mellinConst)
    (c:=Real.log (Real.sqrt σ)) (J₀:=J physicalKappa trialBubble)
    (d:=Real.log trialR) (a:=ampl trialProfile) (ℓ:=logs trialProfile)
    (fun n => hτ (j n)) (ht.comp hj.tendsto_atTop)
    (fun n => (sf (j n)).hA) (fun n => (sg (j n)).hA)
    (fun n => (sf (j n)).hAL) (fun n => (sg (j n)).hAL) ha haL
    (fun n => (sf (j n)).hAe) (fun n => (sg (j n)).hAe) trialBubble_exp
    (fun n => (sf (j n)).hLm) (fun n => (sg (j n)).hLm) hl hr
    (fun n => (sf (j n)).hAn) (fun n => (sg (j n)).hAn)
    (fun n => (sf (j n)).hEn) (fun n => (sg (j n)).hEn) han hen
    (fun n => (sf (j n)).hF) (fun n => (sf (j n)).hFu)
    (fun n => (sf (j n)).hM) (fun n => (sg (j n)).hM)
    (fun n => hH (j n)) (fun n => hN (j n)) (fun n => hK (j n))
    (fun n => hV (j n)) (fun n => hT (j n)) (fun n => hd (j n))
    (fun n => hD (j n)) trialBubble_centered (.of_forall ground_row_variation)
    trialBubble_exact.le

end TF085
