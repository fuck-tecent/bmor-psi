import Conjectures.Tfc.Tf081.Obstruction
import Conjectures.Tfc.Tf081.Confine
import Conjectures.Tfc.Tf081.ConfineInt
import Conjectures.Tfc.Tf081.MellinUnit
import Conjectures.Tfc.Tf081.Moment

open MeasureTheory Filter Topology Real
open Tf086LocalProof.TF086compact (ν)
open Tf086LocalProof.DotSpherical
namespace TF081
set_option maxHeartbeats 900000 in
theorem contradiction {k t e δ Q : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {C : ℝ}
    (hk : ∀ n,1/2≤k n) (hk' : ∀ n,k n≤2)
    (ht : ∀ n, 0<t n) (ht' : ∀ n, t n≤1/100) (he : ∀ n, 0<e n) (he' : ∀ n, e n≤t n/256)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (qh : ∀ n, 0<Q n) (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 jet))
    (X : Tight x) (Y : Tight y)
    (hc : 0 ≤ C) (hx : ∀ n, MM (e n) (t n) C (x n)) (hy : ∀ n, MM (e n) (t n) C (y n))
    (hx0 : ∀ᵐ s ∂volume, Tendsto (fun n => x n s) atTop (𝓝 (trialProfile (exp s))))
    (hy0 : ∀ᵐ s ∂volume, Tendsto (fun n => y n s) atTop (𝓝 (trialProfile (exp s))))
    (hd : ∀ n s, H n s=exp (k n*e n^2*s/2)*(rootRad s*(x n s-y n s))/δ n)
    (hi : ∀ n, MemLp (H n) 2 volume) (hn : ∀ n, (∫ s,(H n s)^2)=1)
    (hj : ∀ n, Integrable (Ek (k n*e n^2) (H n)) ν)
    (hV : ∀ n, Integrable (fun s => pot (k n) (e n) (t n) (Q n) (∫ d,K (k n*e n^2) d) s
      (x n s) (y n s) * H n s^2) volume)
    (hE : ∀ n, (∫ z, Ek (k n*e n^2) (H n) z ∂ν) + (∫ s, pot (k n) (e n) (t n) (Q n)
      (∫ d,K (k n*e n^2) d) s (x n s) (y n s)*H n s^2) = 0) : False := by
  have he3 (n) : e n ≤ 1/3 := by linarith [he' n,ht' n]
  have ht1 (n) : t n ≤ 1 := by linarith [ht' n]
  have ha (n) : 0 < k n*e n^2 ∧ k n*e n^2 < 1 :=
    ⟨mul_pos (by linarith [hk n]) (sq_pos_of_pos (he n)),by
      nlinarith [he3 n,he n,mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg (e n))]⟩
  have hat : Tendsto (fun n => k n*e n^2) atTop (𝓝 0) := by
    have hm := (he0.pow 2).const_mul 2
    norm_num at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun n => (ha n).1.le) (fun n => mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg _))
  let m := fun n => ∫ d,K (k n*e n^2) d
  have hm : Tendsto (fun n => (m n-1)/(k n*e n^2)) atTop (𝓝 (-mellinConst/2)) :=
    K_mass.comp (show Tendsto (fun n => k n*e n^2) atTop (𝓝[>] (0:ℝ)) from
      tendsto_nhdsWithin_iff.mpr ⟨hat,.of_forall fun n => (ha n).1⟩)
  have hl := confineAll hk hk' he ht he0 ht0 hQ hm he3 ht1 qh X Y
  have hv := passV hk hk' he ht he0 ht0 hQ hm X.pos Y.pos hx0 hy0
  obtain ⟨j,h,hj',hh,hh0,hne,hN,hK,hP,hL⟩ := extract_unit ha hat hi hn hj hV
    (fun n => (hE n).le) hl hv
  obtain ⟨L,hp⟩ := secIntegral (t:=t) (x:=x) (y:=y) hk hk' he he0 hQ hm qh hi hn hV
    (fun n => by linarith only [hE n,integral_nonneg (μ:=ν) (Ek_nonneg (ha n) (H n))])
  have hs (n s) : s ≤ -2/3*log (max (x n s) (y n s)) + 1 := by
    rcases le_total (x n s) (y n s) with h|h
    · rw [max_eq_right h]; linarith [Y.upper n s]
    · rw [max_eq_left h]; linarith [X.upper n s]
  obtain ⟨h₁,h₂⟩ := moments (k:=k ∘ j) (t:=t ∘ j) (e:=e ∘ j) (x:=x ∘ j) (y:=y ∘ j)
    (δ:=δ ∘ j) (H:=H ∘ j) (L:=2*|L|)
    (fun n => hk _) (fun n => hk' _)
    (fun n => ht _) (fun n => ht' _) (fun n => he _) (fun n => he' _)
    (ht0.comp hj'.tendsto_atTop) (he0.comp hj'.tendsto_atTop) hc (fun n => hx _)
    (fun n => hy _) (fun n => hs _) (hx0.mono fun _ h => h.comp hj'.tendsto_atTop)
    (hy0.mono fun _ h => h.comp hj'.tendsto_atTop) (fun n => hd _) (fun n => hi _)
    (fun n => hn _) (fun n => ⟨(hp (j n)).1,(hp (j n)).2.trans (by
      simp only [Function.comp_apply]
      rw [← mul_assoc]
      have hk0 : 0 ≤ k (j n) := by linarith [hk (j n)]
      have hb := mul_le_mul (le_abs_self L) (hk' (j n)) hk0 (abs_nonneg L)
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (e (j n)))])⟩) hh hN hh0
  exact forbid hh hne hK hP hL h₁ h₂
end TF081
