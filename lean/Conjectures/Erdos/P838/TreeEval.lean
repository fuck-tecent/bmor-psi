import Conjectures.Erdos.P838.TreeReserve

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {C : Setup} {X : State} {a : Trace} {B : Finset ℕ}
    {Z : Sensor X} {r : ℕ} {A : Plan X} {F : Finset CutBit}

def Setup.fee (C : Setup) :=
  (2 * (C.m : ℝ) * C.T + 1)^2 * ((C.m : ℝ)^2 * leak C.p C.η C.L)

lemma Setup.fee_nonneg (C : Setup) : 0 ≤ C.fee := by
  unfold fee leak
  positivity

def Trace.adjusted (a : Trace) (C : Setup) (X : State) :=
  a.V C X + (2*C.p^2 / C.u) * reserve X a.J

namespace Ready

lemma worthB_nonneg (h : Ready C X a) (hB : B ⊆ C.I) :
    0 ≤ a.worthB C X B := by
  rw [Trace.worthB]
  split
  · exact value_nonneg _ _ _ _ (fun _ hw => (h.ρ_pos hB hw).le)
  · exact le_rfl

lemma V_nonneg (h : Ready C X a) : 0 ≤ a.V C X := by
  rw [← Random.expect_const C.p C.I 0]
  exact Random.expect_le C.sm.pos.le C.sm.prob (fun _ hB => h.worthB_nonneg hB)

lemma adjusted_ge (h : Ready C X a) : a.V C X ≤ a.adjusted C X :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) C.sm.young.le) (reserve_nonneg h.sub h.bits))

lemma adjusted_idle (h : Ready C X a) (Z : Sensor X) :
    Z.E (fun o => a.idle.adjusted C (Z.step o)) ≤ a.adjusted C X := by
  have hV : Z.E (fun o => a.idle.V C (Z.step o)) ≤ a.V C X := by
    unfold Trace.V
    rw [Random.expect_sensor]
    apply Random.expect_le C.sm.pos.le C.sm.prob
    intro B hB
    by_cases hf : C.fits B
    · simp only [Trace.worthB,ite_eq_left hf]
      exact Z.inactive _ _ _ (fun _ hw => (h.ρ_pos hB hw).le)
    · simp only [Trace.worthB,ite_eq_right hf,Z.E_const,le_refl]
  unfold Trace.adjusted
  rw [Z.E_add,Z.E_scale]
  apply add_le_add hV
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) C.sm.young.le)
  exact (le_add_of_nonneg_right
    (sum_nonneg (s := a.J) (fun b _ => Z.delta_nonneg b.2))).trans_eq (reserve_eq Z a.J)

lemma cost_bound (h : Ready C X a) (t : Trial C Z r A F) (hB : B ⊆ C.I) (ht : a.t ≤ C.T) :
    ((X.s.image (a.W B)).card : ℝ) * (A.cells.card * leak C.p C.η C.L) ≤ C.fee := by
  have hn : 0 ≤ leak C.p C.η C.L := by unfold leak; positivity
  have hm : (A.cells.card : ℝ) ≤ (C.m : ℝ)^2 := by exact_mod_cast t.cells
  have hw : ((X.s.image (a.W B)).card : ℝ) ≤ (2 * (C.m : ℝ) * C.T + 1)^2 := by
    have h' := h.size.trans (Nat.mul_le_mul_left (2*C.m) ht)
    have hle := (h.records_le hB).trans (Nat.pow_le_pow_left (Nat.add_le_add_right h' 1) 2)
    exact_mod_cast hle
  exact mul_le_mul hw (mul_le_mul_of_nonneg_right hm hn) (by positivity) (sq_nonneg _)

lemma push_worth (h : Ready C X a) (t : Trial C Z r A F) (ht : a.t ≤ C.T) (hB : B ⊆ C.I) :
    Z.E (fun o => (a.push C A r F).worthB C (Z.step o) B) ≤
      a.worthB C X B + pairLoss Z C.u a.J r B + C.fee := by
  have h0 := pairLoss_nonneg Z a.J r B C.sm.young
  have h1 := C.fee_nonneg
  by_cases hf : C.fits B
  · simp only [Trace.worthB,ite_eq_left hf]
    by_cases hr : r ∈ B
    · simp only [Trace.push,ite_eq_left hr]
      have hh : r < bandCount C.P C.step := mem_range.mp t.mem
      have hl : A.Lifts (C.rules B) := by
        intro i hi j hj he
        have hx := C.d.reversal_onBand ⟨r,hh⟩ (h.sub hi) (h.sub hj) (t.lift i hi j hj he)
        exact ⟨hx.1,r,hr,hx⟩
      have ha := A.active Z ((C.thin B).mono h.sub) hl (a.D B) (a.W B)
        (fun _ hw => h.ρ_pos hB hw) (fun _ hw => h.ρ_leak hB hw)
      have hb : A.spread (a.W B) ≤ pairLoss Z C.u a.J r B :=
        A.spread_bound t.cal (covered h t hB hr)
          (fun b hb => C.d.bit_polarized X h.sub A ⟨r,hh⟩ t.lift (h.bits b (mem_filter.mp hb).1))
          C.sm.young
      exact ha.trans (add_le_add (add_le_add_right hb _) (h.cost_bound t hB ht))
    · simp only [Trace.push,ite_eq_right hr]
      exact (Z.inactive _ _ _ (fun _ hw => (h.ρ_pos hB hw).le)).trans
        ((le_add_of_nonneg_right h0).trans (le_add_of_nonneg_right h1))
  · simp only [Trace.worthB,ite_eq_right hf,Z.E_const,zero_add]
    exact add_nonneg h0 h1

lemma V_push (h : Ready C X a) (t : Trial C Z r A F) (ht : a.t ≤ C.T) :
    Z.E (fun o => (a.push C A r F).V C (Z.step o)) ≤ a.V C X +
      2*C.p^2 * (2*C.m*C.T*C.u + (∑ b ∈ a.J, Z.delta b.2) / C.u) + C.fee := by
  unfold Trace.V
  rw [Random.expect_sensor]
  refine (Random.expect_le C.sm.pos.le C.sm.prob (fun _ hB => h.push_worth t ht hB)).trans ?_
  rw [Random.expect_add,Random.expect_add,Random.expect_const]
  exact add_le_add_left (add_le_add_right (pairLoss_avg h t.mem ht) _) _

lemma adjusted_push (h : Ready C X a) (t : Trial C Z r A F) (ht : a.t ≤ C.T) :
    Z.E (fun o => (a.push C A r F).adjusted C (Z.step o)) ≤ a.adjusted C X + C.loss := by
  have hh := mul_le_mul_of_nonneg_left (reserve_drop h t)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg C.p)) C.sm.young.le)
  have hv := h.V_push t ht
  unfold Trace.adjusted
  rw [Z.E_add,Z.E_scale]
  change _ + _ * Z.E (fun o => reserve (Z.step o) (a.J ∪ F)) ≤
    _ + (2*C.p^2 * (2*C.m*C.T*C.u + 2*C.m / C.u) + C.fee)
  simp only [div_eq_mul_inv] at hh hv ⊢
  linarith only [hv,hh]

end Ready
end Erdos838.Tree
