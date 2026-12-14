import Conjectures.Tfc.Tf081.ConfineTail
import Conjectures.Tfc.Tf081.ConfineInt
import Conjectures.Tfc.Tf081.PotBound

namespace TF081
open Real Filter Set Topology

private lemma floorPot (D : ℝ) {k e t Q m s x y : ℝ}
    (hk : 1/2≤k) (hk' : k≤2) (he : 0<e) (ht : 0<t) (he' : e≤1/3) (ht' : t≤1) (hp : 0<Q) (hx : 0<x) (hy : 0<y) :
    D-pot k e t Q m s x y ≤
    2*Q*((((m-1)/(k*e^2)-(Q-1)/(k*e^2))+D/2)/Q+10+(s+2/3*log (max x y))) := by
  have h : (k*e^2)*(-10-(s+2/3*log (max x y)))+1 ≤ exp (-((k*e^2))*s)*sec k e t x y := by
    apply (add_one_le_exp _).trans
    rw [show (k*e^2)*(-10-(s+2/3*log (max x y))) =
        -((k*e^2))*s+(k*e^2)*(-10-2/3*log (max x y)) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (sec_bound hk hk' he he' ht ht' hx hy) (exp_pos _).le
  have h' := mul_le_mul_of_nonneg_left h hp.le
  unfold pot
  have hk0 : 0 < k := by linarith
  field_simp
  rw [neg_mul] at h'
  linarith only [h']

theorem confineAll {k e t Q m : ℕ→ℝ} {x y : ℕ→ℝ→ℝ} {F c : ℝ}
    (hk : ∀ n,1/2≤k n) (hk' : ∀ n,k n≤2) (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n) (he0 : Tendsto e atTop (𝓝 0))
    (_ht0 : Tendsto t atTop (𝓝 0)) (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 F))
    (hm : Tendsto (fun n => (m n-1)/(k n*e n^2)) atTop (𝓝 c))
    (he' : ∀ n,e n≤1/3) (ht' : ∀ n,t n≤1) (hp : ∀ n,0<Q n) (hx : Tight x) (hy : Tight y) (D : ℝ) :
    ∃ C R : ℝ, ∀ n s, D-C ≤ pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) ∧
      (s ∉ Icc (-R) R → D ≤ pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s)) := by
  have hq := q_seq hk hk' he he0 hQ
  obtain ⟨B,hB⟩ := hq.bddAbove_range
  obtain ⟨K,hK⟩ := (((hm.sub hQ).add_const (D/2)).div hq one_ne_zero).bddAbove_range
  obtain ⟨R₁,h₁⟩ := hx.tail (-K-10)
  obtain ⟨R₂,h₂⟩ := hy.tail (-K-10)
  refine ⟨2*B*(|K|+11),max R₁ R₂, fun n s => ?_⟩
  have hl := floorPot D (s:=s) (m:=m n) (hk n) (hk' n) (he n) (ht n) (he' n) (ht' n) (hp n)
    (hx.pos n s) (hy.pos n s)
  have hk := hK (mem_range_self n)
  have hb := hB (mem_range_self n)
  have hpn := hp n
  have hlog (d : ℝ) (h1 : s+2/3*log (x n s) ≤ d) (h2 : s+2/3*log (y n s) ≤ d) :
      D-pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) ≤ 2*Q n*(K+10+d) := by
    apply hl.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add_left hk _) (by rcases max_choice (x n s) (y n s) with h|h <;> rwa [h])
  constructor
  · apply sub_le_comm.mp
    exact (hlog 1 (hx.upper n s) (hy.upper n s)).trans
      ((mul_le_mul_of_nonneg_left (by linarith [le_abs_self K] : K+10+1 ≤ |K|+11)
        (by positivity : 0≤2*Q n)).trans (by gcongr))
  · intro h
    have hR := lt_of_not_ge (fun h' => h (abs_le.mp h'))
    have h' := hlog _ (h₁ n s (max_lt_iff.mp hR).1) (h₂ n s (max_lt_iff.mp hR).2)
    linarith only [h']

theorem confine {k e t Q m : ℕ→ℝ} {x y : ℕ→ℝ→ℝ} {F c : ℝ}
    (hk : ∀ n,1/2≤k n) (hk' : ∀ n,k n≤2) (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n) (he0 : Tendsto e atTop (𝓝 0))
    (ht0 : Tendsto t atTop (𝓝 0)) (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 F))
    (hm : Tendsto (fun n => (m n-1)/(k n*e n^2)) atTop (𝓝 c))
    (he' : ∀ n,e n≤1/3) (ht' : ∀ n,t n≤1) (hp : ∀ n,0<Q n) (hx : Tight x) (hy : Tight y) :
    ∃ C R : ℝ, ∀ n s, 1-C ≤ pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) ∧
      (s ∉ Icc (-R) R → 1 ≤ pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s)) :=
  confineAll hk hk' he ht he0 ht0 hQ hm he' ht' hp hx hy 1

end TF081
