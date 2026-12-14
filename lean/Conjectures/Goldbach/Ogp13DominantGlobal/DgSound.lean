import Conjectures.Goldbach.Ogp13DominantGlobal.DgSelect
import Conjectures.Goldbach.Ogp13DominantGlobal.DgCut
import Conjectures.Goldbach.Ogp13DominantGlobal.DgPos
import Conjectures.Goldbach.Ogp13DominantGlobal.DgCorrect

namespace DG
open OG Filter

variable {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : Data} {α : ℝ} {u : ℕ → ℝ} {j : ℕ}

theorem active_of_valid (hp : Irreducible (poly P)) (ha : Root P l r d α)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u) (hpr : Promise u)
    (hj : j < AP.period (width P c)) : Active (P,l,r,d,c,v) j := by
  obtain ⟨β,f,hpre,hm⟩ := OG.Effective.has_valid hp ha hd hk hu hpr
  change ∀ i < AP.period (width P c), Witness 0 0 (width P c) (sub f (width P c) i) at hm
  obtain ⟨m,hm,t,ht,ρ,a,w,b,y,hb,_⟩ := hm j hj
  exact ⟨hp.ne_zero,hd,hk,hj,β,f,hpre,m,hm,t,ht,ρ,a,w,b,y,hb,fun h => (h rfl).elim⟩

set_option maxHeartbeats 600000 in
theorem after_cert (hpow : APos.PowerEstimate) {H : ℕ × List ℤ → ℕ} {B : ℕ × ℕ → ℕ} (hB : Dominates H B)
    (hp : Irreducible (poly P)) (ha : Root P l r d α)
    (huniq : ∀ x, Root P l r d x → x = α) (hd : 0 < d) (hk : 0 < c.length)
    (hu : Rec α d c v u) (he : ∃ N, ∀ n ≥ N, 0 ≤ u n) (hj : j < AP.period (width P c))
    (p : Cert) (h : Ready (P,l,r,d,c,v) j p (H (p.1,p.2.1))) (n : ℕ)
    (hn : B (width P c,p.2.2) < n) :
    0 ≤ u (width P c+j+AP.period (width P c)*n) := by
  let K := width P c
  have hK : 0 < K := Nat.mul_pos (Nat.succ_pos _) hk
  obtain ⟨hs,hc,hD,hcap,β,f,hpre,m,hm,t,ht,ρ,a,w,b,y,hb,hT⟩ := h
  have hα := huniq β hpre.1
  subst β
  have hfg := pre_eq hd hu hpre
  have matchSeq (i : ℕ) (hi : i < bound K) : sub f K j i = seq u K j i :=
    hfg _ (idx_lt hj hi)
  change Block K (sub f K j) ρ a w b y at hb
  have hb' : Block K (seq u K j) ρ a w b y := by
    simpa (config := {contextual := true}) only [Block, matchSeq] using hb
  obtain ⟨s,z,Q,hcanon⟩ := canonical hp ha.1 hd hk hu j
  obtain ⟨hsep,hw,haa,heq⟩ := identify hK hcanon hm ht hb' (seq_alg hp ha.1 hd hu _ j)
  change 0 ≤ (seq u K j n).re
  rw [heq]
  rcases Nat.eq_zero_or_pos m with hm0 | hm'
  · have ht0 := hb'.2.1 hm0
    subst m t
    simp [AP.powerSum, expSum]
  have hdom := hB p K m t ρ a w b y _ hs hc hD hcap hm' hm ht hsep hb' (hT hs.ne') n hn
  obtain ⟨hr,_,_,_,haw,hby,_⟩ := hb'
  refine pos hpow hr hm' (fun i => (haw i).2) (fun i => (hby i).2.1)
    (fun i => (haw i).1) hsep haa hw ?_ ?_ hdom
  · intro k
    rw [← heq]
    exact Complex.ofReal_im _
  · obtain ⟨N,hN⟩ := he
    filter_upwards [eventually_ge_atTop N] with k hNk
    rw [← heq]
    have hle := Nat.le_mul_of_pos_left k (show 0 < AP.period K from Nat.factorial_pos _)
    exact hN _ (hNk.trans (hle.trans (Nat.le_add_left _ _)))

end DG
