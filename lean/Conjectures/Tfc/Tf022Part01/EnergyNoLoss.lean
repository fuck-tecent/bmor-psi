import Conjectures.Tfc.Tf022Part01.NoLoss
import Conjectures.Tfc.Tf022Part01.GroundMassCost
import Conjectures.Tfc.Tf022Part01.FatouFloor
open TfcTf000 HardCap MeasureTheory Filter Topology
namespace CriticalScale
set_option maxHeartbeats 1000000 in
theorem scaled_energy_no_loss {N : ℕ} {α p r : ℝ} (hn : 0<(N:ℝ)) (ha : 0<α) (hp : 1<p)
    (hr : r=2*N*p/((N:ℝ)+α)) (hr2 : 2<r)
    {q M : ℕ → ℝ} (hqr : ∀ n, r<q n) (hM : ∀ n, 0<M n) (hMt : Tendsto M atTop atTop)
    {v : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (v n)) {b : Profile N}
    (hJ : 0<localLq r b) (hb : Integrable (absPow r b) (lebesgue N))
    {e : ℝ} (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (v n)) atTop (𝓝 e))
    (hceil : e≤α/(2*N*p)*localLq r b) :
    let w := fun n x => v n ((M n)^((q n-2*p)/α) • x)/M n
    (∀ n, Integrable (absPow r (w n)) (lebesgue N)) →
    (∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) →
    (2*p*N/α)*e=localLq r b ∧ Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r b)) ∧
    Tendsto (fun n => (q n-r)*Real.log (M n)) atTop (𝓝 0) := by
  intro w hi hl
  let S := fun n => massL2 (v n)+localLq (q n) (v n)
  let c := 2*p*N/α
  have hc : 0<c := div_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans hp)) hn) ha
  have hcost (n : ℕ) : S n = c*energy ⟨N,α,p,q n⟩ (v n) := ground_mass_cost (a:=⟨N,α,p,q n⟩) (v:=v n) (hg n) hp (hr2.trans (hqr n)).le
  have hS : Tendsto S atTop (𝓝 (c*e)) := by
    have eqS : S=fun n => c*energy ⟨N,α,p,q n⟩ (v n) := funext hcost
    rw [eqS]
    exact he.const_mul c
  have htop : c*e≤localLq r b := by
    have hinv : c*(α/(2*N*p))=1 := by change (2*p*(N:ℝ)/α)*(α/(2*(N:ℝ)*p))=1; field_simp [ha.ne',hn.ne',(zero_lt_one.trans hp).ne'] <;> ring
    calc
      _ ≤ c*(α/(2*N*p)*localLq r b) := mul_le_mul_of_nonneg_left hceil hc.le
      _ = _ := by rw [←mul_assoc,hinv,one_mul]
  obtain ⟨L,hL,hLt⟩ := moment_floor (zero_lt_two.trans hr2) hi hb hl
  have H := no_loss (a:=(N:ℝ)/α) (m:=fun n => localLq r (w n)) (U:=fun n => localLq r (v n))
    (div_pos hn ha) hJ htop hMt (fun n => (sub_pos.mpr (hqr n)).le) (Eventually.of_forall hL) hLt
    (fun n => ⟨localLq_nonneg _ _,intermediate_moment hr2 (hqr n) (hg n)⟩) hS
    (fun n => critical_moment_identity (q:=q n) ha hn hr (hM n) (v n))
  exact H
end CriticalScale
