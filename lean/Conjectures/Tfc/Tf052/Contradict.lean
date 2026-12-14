import Conjectures.Tfc.Tf052.Extract
import Conjectures.Tfc.Tf052.Apply
import Conjectures.Tfc.Tf052.Coeff
import Conjectures.Tfc.Tf052.Radius
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof TF45
namespace TF52
variable {N : ℕ} {m p t A K : ℝ} {f g R : Profile N}

open Tf042Selection.Selection033 (maxer)
open Dot042

variable {f g d : ℕ → Profile N} {u h : Profile N} {t s : ℕ → ℝ}


set_option maxHeartbeats 900000 in
theorem contradictPair (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (ht : ∀ i,0 ≤ t i) (tt : Tendsto t atTop (𝓝 0))
    (hf : ∀ i,Champion p (t i) (f i)) (hg : ∀ i,Champion p (t i) (g i))
    (hne : ∀ i, ¬ g i =ᵐ[volume] f i)
    (hmax : maxer (offset N) (2/p) u) (sf : Strong f u) (sg : Strong g u)
    (tj : Tendsto (fun i=>J (t i) (f i)) atTop (𝓝 (criticalForm u))) : False := by
  have hN : 1 ≤ N := by omega
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  obtain ⟨_,hS,hs',_⟩ := noPlateau hN hm hm' hmax
  have pos : ∀ᵐ x ∂volume, 0 < u x := hS.mono fun x hx => hs' x hx
  obtain ⟨R,c,C,hc,_,hR,tr⟩ := radius hn hp hu hf hg (pos.and (sf.point.and sg.point))
  obtain ⟨K,_,hk⟩ := scalar hm hm'
  choose d s hd nd hs he hr using fun i => direction (hf i) (hg i) (hne i)
  have ts := subMass sf sg (fun i => (hf i).l2) (fun i => (hg i).l2)
  obtain ⟨ev,td,tb⟩ := coefficients hn hp hu tt ts K
  let D := lam N (2/p)*(2/p-1)
  let a i := strength p (t i) K (f i) (g i)
  have hD : 0 < D := mul_pos
    (div_pos (zero_lt_one.trans hm) (mul_pos (by exact_mod_cast hN : 0 < (N:ℝ)) (sub_pos.mpr hm')))
    (sub_pos.mpr hm)
  let W i := fun x => a i*(R i x^(2/p-2)+C)
  let l i := a i*C-(J (t i) (f i)+liftB N p (t i))
  refine reject (W:=W) (l:=l) (C:=C) hN hm hm' hf hg hmax sf sg hd nd hs he hr
    (mul_pos (half_pos hD) hc) ?_ ?_ ?_
  · rw [sub_eq_add_neg (criticalForm u)]
    exact (td.mul_const C).sub (tj.add tb)
  · filter_upwards [pos,tr] with x hx tx
    exact td.mul ((tx.rpow_const (Or.inl hx.ne')).add_const C)
  filter_upwards [ev] with i hi
  constructor
  · filter_upwards [(hR i).2] with x hx
    unfold W
    rw [mul_assoc]
    exact mul_le_mul hi.2 (sub_le_iff_le_add.mp hx.2.2.2) (by positivity)
      ((half_pos hD).le.trans hi.2)
  exact testPair52 hn hp hu (ht i) (hf i) (hg i) (hd i) (nd i) (hs i) (he i) (hR i).1
    ((hR i).2.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩) hk hi.1 C
end TF52
