import Conjectures.Goldbach.PcSphericalMeanSquare.Concentration

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real Filter PCSphere PCDist CarryGap

theorem fixed_family (t : Tune)
    (ht : ∀ b d K : ℕ, Cases b d K → ∀ᶠ h : ℕ in atTop, Inputs b d h t)
    (b d K : ℕ) (hc : Cases b d K) :
    ∃ a c c' C : ℝ, ∃ H : ℕ, 0 < a ∧ 0 < c ∧ 0 < c' ∧ 0 < C ∧ 2 ≤ H ∧
    ∀ (h n : ℕ) (J : Finset (Fin h)) (σ : Fin h → ℤ) (l o : Fin h → ℕ) (e : ℤ),
      H ≤ h → ∀ hp : 0 < h, (1-delta)*h ≤ J.card →
      (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, o i ≤ K) → (∀ i, Caps b d K (l i)) →
      (e = -1 ∨ e = 1) → 1 ≤ n → n ≤ J.card →
      let s := if K = 1 then min n (J.card-n) else n
      1 ≤ s → (K ≠ 1 → n ≤ J.card/2) →
      (∀ r ∈ shell K J o n, N_of b d σ l r e ≠ 0 → 0 < sing_of b d hp σ l r e) →
      (mean (shell K J o n) (errSq b d hp σ l e) ≤
        C * (exp (-c*s) + exp (-c' * sqrt (logX b h)))) ∧
      (((shell K J o n).filter (fun r => N_of b d σ l r e = 0 ∨ R_of b d σ l r e <
        a * sing_of b d hp σ l r e * ((box_of b d σ l r).card:ℝ) / logX b h ^ 2)).card:ℝ) /
        (shell K J o n).card ≤ C * exp (-c*s) := by
  have hb := base_large hc
  let m := 1/(2*(b:ℝ))
  have hm : 0 < m := by
    unfold m
    have : 0 < b := by omega
    positivity
  obtain ⟨A,c,ha,hc',happ⟩ := approximation hc hm
  let B := max b (2*K) + 1
  obtain ⟨M,hM,hprice⟩ := prices (by unfold B; omega : 2 ≤ B)
  have hP : ∃ B, Suitable b d K B ∧ Prices B M := ⟨B,Or.inl le_rfl,hprice⟩
  let P := pref b K t M
  let C := max (max (4*P) (4*A^2)) (1 + (4/m)^2 * P)
  have h1 : 4*P ≤ C := (le_max_left ..).trans (le_max_left ..)
  have h2 : 4*A^2 ≤ C := (le_max_right ..).trans (le_max_left ..)
  have h3 : 1+(4/m)^2*P ≤ C := le_max_right ..
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((ht b d K hc).and happ)
  refine ⟨1/2,Cfg.decay b K t,c,C,max H 2,by norm_num,Cfg.decay_pos ..,hc',
    lt_of_lt_of_le (by positivity) h2,le_max_right ..,?_⟩
  intro h n J σ l o e hh hp hJ hσ ho hl he _ hn s hs hhalf hsing
  obtain ⟨hi,hap,hE⟩ := hH h (by omega)
  obtain ⟨hj,v,hv,heq⟩ := recenter ho hn hhalf
  change shell K J o n = shell K J v s at heq
  rw [heq] at hsing ⊢
  refine ⟨mean_conclude hc hi hM hP ha hc' hap hp hJ hσ hv hl he hs hj h1 h2,?_⟩
  refine frac_conclude hc hi hM hP hm hap hE hp hJ hσ hv hl he hs hj ?_ h3
  exact fun r hr hN => sing_of_lower_part1 hc hσ (shell_le hr) hl (hsing r hr hN)

theorem prime_family (t : Tune)
    (ht : ∀ b d K : ℕ, Cases b d K → ∀ᶠ h : ℕ in atTop, Inputs b d h t) :
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ b K : ℕ, 4001 ≤ b → Nat.Prime b → b/100 ≤ K → K ≤ b/50 →
    ∃ H : ℕ, 2 ≤ H ∧
    ∀ (h n : ℕ) (J : Finset (Fin h)) (σ : Fin h → ℤ) (l o : Fin h → ℕ) (e : ℤ),
      H ≤ h → ∀ hp : 0 < h, (1-delta)*h ≤ J.card →
      (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, o i ≤ K) → (∀ i, l i + K ≤ b/50) →
      (e = -1 ∨ e = 1) → 1 ≤ n → n ≤ J.card/2 →
      (∀ r ∈ shell K J o n, N_of b 2 σ l r e ≠ 0 → 0 < sing_of b 2 hp σ l r e) →
      (((shell K J o n).filter (fun r => N_of b 2 σ l r e = 0 ∨ R_of b 2 σ l r e <
        a * sing_of b 2 hp σ l r e * ((box_of b 2 σ l r).card:ℝ) / logX b h ^ 2)).card:ℝ) /
        (shell K J o n).card ≤ C * exp (-c*n) := by
  obtain ⟨M,hM,hprice⟩ := prices (by decide : 2 ≤ 301)
  let c := Cfg.decay 100 1 t
  have hc0 : 0 < c := Cfg.decay_pos ..
  let P := Cfg.cost (cellCost 2) M c
  have hP0 : 0 < P := Cfg.cost_pos _ hM hc0
  let m := (1/2:ℝ)
  have hm : 0 < m := by norm_num [m]
  refine ⟨1/2,c,1+(4/m)^2*P,by norm_num,hc0,by positivity,?_⟩
  intro b K hb hpr hk hk'
  have hc := prime_regime_cases hb hpr hk hk'
  have hP : ∃ B, Suitable b 2 K B ∧ Prices B M :=
    ⟨301,Or.inr ⟨hpr,rfl,hk,hk',le_rfl⟩,hprice⟩
  have heq : Cfg.decay b K t = c := by
    simp only [c,Cfg.decay,Cfg.mainRate,Params.fee,ite_eq_left hk,
      ite_eq_left (by decide : (100:ℕ)/100 ≤ 1)]
  have heq' : pref b K t M = P := by
    rw [pref,heq,Pc4.inflation,ite_eq_left hpr]
  obtain ⟨A,c',_,_,happ⟩ := approximation hc hm
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((ht b 2 K hc).and happ)
  refine ⟨max H 2,le_max_right ..,?_⟩
  intro h n J σ l o e hh hp hJ hσ ho hl he hn hn' hsing
  obtain ⟨hi,hap,hE⟩ := hH h (by omega)
  have hcaps : ∀ i, Caps b 2 K (l i) := fun i => prime_regime_caps (by omega) (hl i)
  have hlb : ∀ r ∈ shell K J o n, N_of b 2 σ l r e ≠ 0 → m ≤ sing_of b 2 hp σ l r e :=
    fun r hr hN => sing_of_lower_part2 hb hpr hk hk' hσ (shell_le hr) hl he (hsing r hr hN)
  have Hf := frac_conclude hc hi hM hP hm hap hE hp hJ hσ ho hcaps he hn (by omega) hlb
    (le_refl _)
  rw [heq,heq'] at Hf
  exact Hf

end
end SphMS.SpherePC
