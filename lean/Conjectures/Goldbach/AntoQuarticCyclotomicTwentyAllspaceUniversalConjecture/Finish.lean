import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Reduction
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WindowFinish
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Sift

/- Adapted from @zhengjieji, Seven, 31 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- SevenFinish
section
open Filter
open scoped Classical BigOperators

namespace Twenty
noncomputable section
namespace Aux
open Twenty.ConeSelection

def HighEstimate : Prop :=
  ∀ {z : O} {θ : ℝ}, z ≠ 0 → 0 < θ →
    ∀ᶠ Y : ℕ in atTop, ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
        (a : UnitGridChoice q) [Fintype (Γ a.n)],
      (𝔼 ξ,highLoss (gridMap a.n) z (positions realPeriod) (unitPool (freezeStep Y) (scaleT t))
        (q.F a.n) θ ξ) ≤ 39/10 * q.density * totalMass (q.F a.n)

def Last : Prop :=
  ∀ z : O, z ≠ 0 → ∃ E : ℝ, 0 < E ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c → 0 < C →
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell (freezeStep Y) z ε δ c C t)
      (g : UnitGridChoice q), PreScreen q g E

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem represents_of_last (hi : HighEstimate) (h : Last) (z : O) : Represents z := by
  by_cases hz : z = 0
  · rw [hz]
    exact represents_zero
  obtain ⟨E,hE,hs⟩ := h z hz
  obtain ⟨θ,hθ,_,hb⟩ := bridge_eventually E hE
  obtain ⟨Y,hY,hhi⟩ := (hs.and (hi hz hθ)).exists
  have hm := freezeStep_pos Y
  have he : 0 < (1:ℝ)/1000 := by norm_num
  obtain ⟨δ,c,C,hd,hc,hC,hshell⟩ := scaleT_unit_grid hm hz he le_rfl
  have hbridge := hb (C:=C) hm hz he le_rfl hd hc
  have hmiddle := reduce_middle hm hz he le_rfl hd hc hC
  obtain ⟨t,ht,⟨⟨q,⟨g⟩⟩,hp,hh,hb',hm'⟩⟩ := good_late
    (hshell.and ((hY he le_rfl hd hc hC).and
      ((hhi (C:=C) he le_rfl hd hc).and (hbridge.and hmiddle))))
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  apply hm' ht q g
  exact (hb' ht q g (hp q g)).trans ((add_le_add (hh q g) le_rfl).trans_eq (by ring))


end Aux
end
end Twenty
end
-- SiftFinish
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

open Twenty.ConeSelection Twenty.WedgeGrid
namespace Sift

lemma stepW_compare {l i : ℕ} (h : l ≤ i) : 1/(stepW i:ℝ) ≤ 1/(stepW l:ℝ) := by
  have hh : stepW l ≤ stepW i := Nat.ceil_mono (exp_le_exp.mpr
    (pow_le_pow_right₀ (by norm_num) h))
  exact one_div_le_one_div_of_le ((exp_pos _).trans_le (stepW_left _)) (Nat.cast_le.mpr hh)

lemma price {E a D M p R X Y H β : ℝ} (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hY : Y ≤ (exp (1+4*D)+1)*β*(X+p*M))
    (hb : H * β ≤ E/sqrt (sqrt a)*p*R) :
    H*Y ≤ ((exp (1+4*D)+1)*E)/sqrt (sqrt a)*p*R*(X+p*M) := by
  apply (mul_le_mul_of_nonneg_left hY hH).trans
  convert mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (exp (1+4*D)+1)*(X+p*M) by positivity) using 1 <;> ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem last : Last := by
  intro z hz
  obtain ⟨B,hB,hchoice⟩ := pre_layers_eventually
  obtain ⟨D,hD,hpack⟩ := step_pack hB
  obtain ⟨start,hs⟩ := eventually_atTop.mp hpack
  obtain ⟨l₀,h₀,hst,E,hE,hch⟩ := ((eventually_ge_atTop start).and
    ((stage_eventually hz).and (hchoice (D+1) (by linarith)))).exists
  refine ⟨(exp (1+4*D)+1)*E,by positivity,?_⟩
  filter_upwards [hst,hch] with Y h₁ h₂ ε δ c C he he' hd hc hC
  filter_upwards [h₁ (C:=C) he he' hd hc,h₂ (ε:=ε) (δ:=δ) (c:=c) (C:=C) hz,
    pre_lift (m:=freezeStep Y) (z:=z) (ε:=ε) (δ:=δ) (C:=C) hc,
    eventually_ge_atTop (1:ℝ)] with t hstage hget hlift ht
  intro q g a ha hu e f hef j
  obtain ⟨l,u,I,hl,hlu,ha',hbudget,htop,hh,hgood,hlog,hband,hβ⟩ := hget q a ha hu
  obtain ⟨k,A,ν,hall,hdis,hmon,hvalid,hsq,hpay⟩ := hs l (h₀.trans hl) u hlu I hlog hband
  have hseen : seen A k = I := hall
  have rows : Rows A ν k l u D := ⟨hdis,hmon,by rw [hseen]; exact hvalid,hsq⟩
  rw [← hseen] at hgood hβ
  have hrun {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (i : ℕ) (hi : l ≤ i) (hi' : i ≤ u) : Stage q N e f j a i :=
    hstage q g hn hn' i (hl.trans hi) ((stepLog_mono hi').trans htop)
      a ((stepW_compare hi).trans ha') hu e f hef j
  have hrow {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (b : ℕ) (hb : b < k) : Stage q N e f j a (ν b) := by
    obtain ⟨hi,hi'⟩ := mem_Ico.mp (hvalid b hb).1
    exact hrun hn hn' (ν b) hi hi'.le
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hsp : D * stepLog u ≤ highK t * log (t^100) := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only : D ≤ D+1) (stepLog_pos u).le) hbudget
  obtain ⟨N,hN,hn,hn',W,hW,J,hJ,hF,hsize,hinside⟩ :=
    hlift q g j k A (fun b => stepLog (ν b+1))
      (fun b hb => rows.group hb (hrow le_rfl le_rfl b hb) hgood) (hpay.trans hsp)
  refine ⟨N,hN,hn,hn',W,hW,J,hJ,hF,?_⟩
  have top := hrun hn hn' u hlu le_rfl
  have hh' : 10*(highK t*log (t^100)) ≤ exp ((2:ℝ)^u) := by
    rw [← mul_assoc];exact hh
  have ans := rows.both (hrow hn hn') top hh' hgood hsize hinside
  have hlog' : 0 ≤ log (t^100) := log_nonneg (one_le_pow₀ ht)
  exact price (by unfold highStart;positivity) top.ready.density.le top.ready.mass
    (sum_nonneg fun _ _ => sq_nonneg _) ans hβ

end Sift

end Aux
end
end Twenty
end
