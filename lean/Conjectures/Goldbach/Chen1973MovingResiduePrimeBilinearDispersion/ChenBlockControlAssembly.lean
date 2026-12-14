import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenOccupiedBlockBound
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenFinalMassOrthogonality
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem block_control_from_clip (clip : ∀ X j : ℕ, 1 ≤ X → (finalBlock X j).Nonempty →
    ∃ L U:ℕ, finalBlock X j = (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime X) ∧
      U ≤ 2*2^j ∧ Ioc L U ⊆ Ioc (2^j-1) (2^j-1+2^j)) : BlockControl := by
  intro a ha
  obtain ⟨C,hC,save⟩ := occupied_mass_budget a ha
  refine ⟨a+3,C,by linarith,hC,?_⟩
  filter_upwards [save,eventually_ge_atTop (1:ℕ)] with X hs hx
  intro even β hβ j hn
  obtain ⟨L,U,hS,hU,span⟩ := clip X j hx hn
  obtain ⟨p,hp⟩ := hn
  have band : p∈finalBand X := (mem_filter.mp hp).1
  have hlog : Nat.log 2 p = j := (mem_filter.mp hp).2
  have hpr : p.Prime := (mem_filter.mp band).2.1
  have lo : 2^j ≤ p := by rw [←hlog]; exact Nat.pow_log_le_self _ hpr.ne_zero
  have hi : p < 2*2^j := by
    rw [←hlog]; simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have pos : 0<2^j := by positivity
  have bounds := terminal_level_bounds pos (lo.trans (mem_finalBand_le hx band))
  have hpu := mem_Ioc.mp (mem_filter.mp (hS ▸ hp)).1
  have hK (q:ℕ) (hq:q∈(Ioc L U).filter (fun q=>q.Prime ∧ q.Coprime X)) :
      (X-1)/q ≤ 2^terminalLevel X (2^j) := by
    have qlo := (mem_Ioc.mp (span (mem_filter.mp hq).1)).1
    exact bounds.2.2 q ((X-1)/q) (by omega) le_rfl
  rw [hS]
  exact (finalMass_le_smallPairMass X (finalLevel X (a+3)) L U (2^terminalLevel X (2^j)) β even hK).trans
    (hs L U j p β hβ (mem_filter.mp band).1 lo hi hpu.2 (hpu.1.le.trans hpu.2) hU span)

end ChenMoving
