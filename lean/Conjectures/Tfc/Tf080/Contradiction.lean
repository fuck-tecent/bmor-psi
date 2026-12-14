import Conjectures.Tfc.Tf080.Obstruction
import Conjectures.Tfc.Tf080.Confine
import Conjectures.Tfc.Tf080.ConfineInt
import Conjectures.Tfc.Tf080.MellinUnit
import Conjectures.Tfc.Tf080.Moment

open MeasureTheory Filter Topology Real
open Tf086LocalProof.TF086compact (ν)
open Tf086LocalProof.DotSpherical
namespace TF080
set_option maxHeartbeats 900000 in
theorem contradiction {t e δ Q : ℕ → ℝ} {x y H : ℕ → ℝ → ℝ} {C : ℝ}
    (ht : ∀ n, 0<t n) (ht' : ∀ n, t n≤1/100) (he : ∀ n, 0<e n) (he' : ∀ n, e n≤t n/64)
    (ht0 : Tendsto t atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (qh : ∀ n, 0<Q n) (hQ : Tendsto (fun n => (Q n-1)/e n^2) atTop (𝓝 jet))
    (X : Tight x) (Y : Tight y)
    (hc : 0 ≤ C) (hx : ∀ n, MM (e n) (t n) C (x n)) (hy : ∀ n, MM (e n) (t n) C (y n))
    (hx0 : ∀ᵐ s ∂volume, Tendsto (fun n => x n s) atTop (𝓝 (trialProfile (exp s))))
    (hy0 : ∀ᵐ s ∂volume, Tendsto (fun n => y n s) atTop (𝓝 (trialProfile (exp s))))
    (hd : ∀ n s, H n s=exp (e n^2*s/2)*(rootRad s*(x n s-y n s))/δ n)
    (hi : ∀ n, MemLp (H n) 2 volume) (hn : ∀ n, (∫ s,(H n s)^2)=1)
    (hj : ∀ n, Integrable (Ek (e n^2) (H n)) ν)
    (hV : ∀ n, Integrable (fun s => pot (e n) (t n) (Q n) (∫ d,K (e n^2) d) s
      (x n s) (y n s) * H n s^2) volume)
    (hE : ∀ n, (∫ z, Ek (e n^2) (H n) z ∂ν) + (∫ s, pot (e n) (t n) (Q n)
      (∫ d,K (e n^2) d) s (x n s) (y n s)*H n s^2) = 0) : False := by
  have he3 (n) : e n ≤ 1/3 := by linarith [he' n,ht' n]
  have ht1 (n) : t n ≤ 1 := by linarith [ht' n]
  have ha (n) : 0 < e n^2 ∧ e n^2 < 1 :=
    ⟨pow_pos (he n) 2,by nlinarith [he3 n,he n]⟩
  have hat : Tendsto (fun n => e n^2) atTop (𝓝 0) := by simpa using he0.pow 2
  let m := fun n => ∫ d,K (e n^2) d
  have hm : Tendsto (fun n => (m n-1)/e n^2) atTop (𝓝 (-mellinConst/2)) :=
    K_mass.comp (show Tendsto (fun n => e n^2) atTop (𝓝[>] (0:ℝ)) from
      tendsto_nhdsWithin_iff.mpr ⟨hat,.of_forall fun n => (ha n).1⟩)
  have hl := confineAll he ht he0 ht0 hQ hm he3 ht1 qh X Y
  have hv := passV he ht he0 ht0 hQ hm X.pos Y.pos hx0 hy0
  obtain ⟨j,h,hj',hh,hh0,hne,hN,hK,hP,hL⟩ := extract_unit ha hat hi hn hj hV
    (fun n => (hE n).le) hl hv
  obtain ⟨L,hp⟩ := secIntegral (t:=t) (x:=x) (y:=y) he he0 hQ hm qh hi hn hV
    (fun n => by linarith only [hE n,integral_nonneg (μ:=ν) (Ek_nonneg (ha n) (H n))])
  have hs (n s) : s ≤ -2/3*log (max (x n s) (y n s)) + 1 := by
    rcases le_total (x n s) (y n s) with h|h
    · rw [max_eq_right h]; linarith [Y.upper n s]
    · rw [max_eq_left h]; linarith [X.upper n s]
  obtain ⟨h₁,h₂⟩ := moments (t:=t ∘ j) (e:=e ∘ j) (x:=x ∘ j) (y:=y ∘ j)
    (δ:=δ ∘ j) (H:=H ∘ j) (L:=L)
    (fun n => ht _) (fun n => ht' _) (fun n => he _) (fun n => he' _)
    (ht0.comp hj'.tendsto_atTop) (he0.comp hj'.tendsto_atTop) hc (fun n => hx _)
    (fun n => hy _) (fun n => hs _) (hx0.mono fun _ h => h.comp hj'.tendsto_atTop)
    (hy0.mono fun _ h => h.comp hj'.tendsto_atTop) (fun n => hd _) (fun n => hi _)
    (fun n => hn _) (fun n => hp _) hh hN hh0
  exact forbid hh hne hK hP hL h₁ h₂
end TF080
