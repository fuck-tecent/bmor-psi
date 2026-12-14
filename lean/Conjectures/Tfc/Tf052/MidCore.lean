import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf042.Obstruction

open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
namespace TF52

private theorem objectiveMid {N : ℕ} {p t : ℝ} {f w : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (ht : 0 ≤ t) (hf : Champion p t f)
    (hw : Raw p w) (hw' : Proper t w) :
    massL2 w * liftA N p t * (1-localLq (2/p) w) + J t w ≤
      massL2 w * J t f + liftB N p t * (massL2 w - 1) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp' : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 2 - 2/p := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
  have hA : 0 ≤ liftA N p t := by unfold liftA; positivity
  have hB : liftB N p t ≤ 0 := by
    unfold liftB liftA
    apply sub_nonpos.mpr
    rw [le_div_iff₀ hd]
    have := div_pos two_pos hp'
    field_simp
    nlinarith [mul_nonneg ht (mul_pos hn' hp').le]
  have hh := hf.win w hw hw'
  unfold objective at hh
  rw [sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ hw.sq_pos] at hh
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hw.mass_pos)
    (mul_nonneg hw.sq_pos.le hA)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hw.sq_pos)) hw.sq_pos.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hw.sq_pos.ne',mul_one] at h2
  have h3 := mul_le_mul_of_nonpos_left h2 hB
  linarith only [hh,h1,h3]

theorem midCore {N : ℕ} {p t : ℝ} {f g : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (ht : 0 ≤ t) (hf : Champion p t f) (hg : Champion p t g) :
    let w := fun x => (f x+g x)/2
    Raw p w → Proper t w →
    massL2 w = 1-massL2 (f-g)/4 ∧ Proper t w ∧
    massL2 w*liftA N p t*(1-localLq (2/p) w)+t*((entropy f+entropy g)/2-entropy w) ≤
      (criticalForm (f-g)-(J t f+liftB N p t)*massL2 (f-g))/4 := by
  intro w hw hw'
  have hn' : 1 ≤ N := by omega
  have hp' : 0 < p := zero_lt_one.trans hp
  have hm := div_pos two_pos hp'
  have hu := (div_lt_iff₀ hp').mpr (by linarith : (2:ℝ) < 2*p)
  have df : Dot042.Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have dg : Dot042.Domain (2/p) g := ⟨hg.lm,hg.l2,hg.near⟩
  have ew : w = fun x => (1/2:ℝ)*(f+g) x := by ext; simp only [w,Pi.add_apply]; ring
  have eq : massL2 w = 1-massL2 (f-g)/4 := by
    have h1 := Dot042.mass_parallelogram hf.l2 hg.l2
    rw [hf.unit,hg.unit] at h1
    have h2 : massL2 w = (1/2:ℝ)^2*massL2 (f+g) := by
      rw [ew]; exact P2Mass.massL2_amplitude (1/2) (f+g)
    linarith
  refine ⟨eq,hw',?_⟩
  have he : criticalForm w + criticalForm (f-g)/4 = (criticalForm f+criticalForm g)/2 := by
    rw [ew, Dot042.energy_scale hn' hm hu (df.add dg)]
    linarith only [Dot042.energy_parallelogram hn' hm hu df dg]
  have he' : J t f ≤ J t g := by
    rw [← hf.toBase.objective_unit (t:=t) hf.mass]
    exact hg.win f (hf.toBase.raw hp) hf.proper
  have h := objectiveMid hn hp ht hf hw hw'
  have hcost := congrArg (fun x => x*J t f + liftB N p t*(x-1)) eq
  rw [hcost] at h
  unfold J at h he' ⊢
  linarith only [h,he,he']
end TF52
