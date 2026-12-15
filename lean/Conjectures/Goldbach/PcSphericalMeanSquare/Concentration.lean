import Conjectures.Goldbach.PcSphericalMeanSquare.Statistics

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real Filter PCSphere PCDist
variable {h b d K s : ℕ} {A c m M : ℝ} {t : Tune}
variable {J : Finset (Fin h)} {σ : Fin h → ℤ} {l o : Fin h → ℕ} {e : ℤ}

theorem frac_eq {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ((S.filter P).card:ℝ) / S.card = mean S (fun r => if P r then 1 else 0) := by
  rw [mean,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_inv_mul]

theorem shell_ne (hc : Cases b d K) (ho : ∀ i, o i ≤ K) (hl : ∀ i, Caps b d K (l i))
    (hs : 1 ≤ s) (hj : 2*s ≤ J.card) : (shell K J o s).Nonempty := by
  obtain ⟨h1,h2,_⟩ := probability hs hj
  let a : Cfg h := ⟨0,b,d,K,J,l,o,(s:ℝ)/J.card,hc,hl,ho,h1,h2⟩
  apply card_pos.mp
  change 0 < (shell a.K a.J a.o s).card
  rw [a.shell_card]
  exact Nat.mul_pos (Nat.choose_pos (show s ≤ a.J.card from by change s ≤ J.card; omega))
    (pow_pos a.hk _)

theorem mean_conclude (hc : Cases b d K) (hI : Inputs b d h t)
    (hM : 0 < M) (hP : ∃ B, Suitable b d K B ∧ Prices B M)
    (ha : 0 < A) (hc' : 0 < c) (happ : Approx b d K h A c) (hp : 0 < h)
    (hJ : (1-delta)*h ≤ J.card) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (ho : ∀ i, o i ≤ K) (hl : ∀ i, Caps b d K (l i)) (he : e = -1 ∨ e = 1)
    (hs : 1 ≤ s) (hj : 2*s ≤ J.card) {L : ℝ}
    (hL : 4 * pref b K t M ≤ L) (hL' : 4 * A^2 ≤ L) :
    mean (shell K J o s) (errSq b d hp σ l e) ≤
      L * (exp (-Cfg.decay b K t * s) + exp (-c * sqrt (logX b h))) := by
  have h0 := shell_ne hc ho hl hs hj
  have h1 := residual_mean hI hc hM hP hJ hσ ho hl he hs hj
  have hb : tailE b h A c ^ 2 ≤ A^2 * exp (-c * sqrt (logX b h)) := by
    rw [tailE,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) (sqrt_nonneg _))) (by decide)
  refine (mean_le (s := shell K J o s) (fun r hr => err_le happ hp hσ
    (shell_le hr) hl he)).trans ?_
  rw [mean_add,mean_mul,mean_add,mean_const h0,mul_add L]
  linarith only [h1 false,h1 true,hb,
    mul_le_mul_of_nonneg_right hL (exp_pos (-Cfg.decay b K t * s)).le,
    mul_le_mul_of_nonneg_right hL' (exp_pos (-c * sqrt (logX b h))).le]

theorem frac_conclude (hc : Cases b d K) (hI : Inputs b d h t)
    (hM : 0 < M) (hP : ∃ B, Suitable b d K B ∧ Prices B M)
    (hm : 0 < m) (happ : Approx b d K h A c) (htail : tailE b h A c ≤ m/4) (hp : 0 < h)
    (hJ : (1-delta)*h ≤ J.card) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (ho : ∀ i, o i ≤ K) (hl : ∀ i, Caps b d K (l i)) (he : e = -1 ∨ e = 1)
    (hs : 1 ≤ s) (hj : 2*s ≤ J.card)
    (hlb : ∀ r ∈ shell K J o s, N_of b d σ l r e ≠ 0 → m ≤ sing_of b d hp σ l r e)
    {L : ℝ} (hL : 1 + (4/m)^2 * pref b K t M ≤ L) :
    (((shell K J o s).filter (poorly b d hp σ l e)).card:ℝ) / (shell K J o s).card ≤
      L * exp (-Cfg.decay b K t * s) := by
  let S := shell K J o s
  have hz : ((S.filter fun r => N_of b d σ l r e = 0).card:ℝ) / S.card ≤
      exp (-log 2 * s) :=
    zero_target_frac (J:=J) (eps:=e) hc hσ ho hl (by omega)
  have h1 := residual_mean hI hc hM hP hJ hσ ho hl he hs hj false
  have h2 : exp (-log 2 * s) ≤ exp (-Cfg.decay b K t * s) := by
    have h3 : Cfg.mainRate b K t ≤ 1/8000000 := min_le_right ..
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold Cfg.decay; linarith [log_two_ge_half]) (by positivity))
  rw [frac_eq] at hz ⊢
  refine (mean_le (s:=S) (fun r hr => cheb_point hc hm happ htail hp hσ
    (shell_le hr) hl he (hlb r hr))).trans ?_
  rw [mean_add,mean_mul]
  refine (add_le_add (hz.trans h2)
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg (4/m)))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hL (exp_pos _).le)

end
end SphMS.SpherePC
