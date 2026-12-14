import Conjectures.Goldbach.Ogp13DominantTail.OgSequence
import Conjectures.Goldbach.Ogp13DominantTail.OgBlock
import Conjectures.Goldbach.Ogp13DominantTail.OgPromise
import Conjectures.Goldbach.Ogp13DominantTail.OgIdentify
import Conjectures.Goldbach.Ogp13DominantTail.OgCanon
import Conjectures.Goldbach.Ogp13DominantTail.OgCongr
import Conjectures.Goldbach.Ogp13DominantTail.OgTail
import Conjectures.Goldbach.Anon13Positive.Decay
import Conjectures.Goldbach.Anon13Eventual.ApGood

/- Adapted from Ogp13DominantTail.OgCorrect (Apache-2.0).
Use the uniform effective estimate also for the qualitative bound. -/
namespace OG.Effective
open Filter Finset

-- The decomposition starts after the rational matrix's nilpotent part vanishes.
private theorem split_eventual (u : ℕ → ℝ) (K : ℕ) {p : ℕ} (hp : 0 < p) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ u n) ↔
    ∀ r < p, ∀ᶠ n : ℕ in atTop, 0 ≤ u (K + r + p*n) := by
  constructor
  · intro h r _
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop N] with n hn
    apply hN
    have : n ≤ p*n := Nat.le_mul_of_pos_left n hp
    omega
  · intro h
    have hs : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range p, 0 ≤ u (K + r + p*n) :=
      (eventually_all_finset _).2 fun r hr => h r (mem_range.mp hr)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hs
    filter_upwards [eventually_ge_atTop (p*N + K)] with n hn
    have hdiv : N ≤ (n-K)/p := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; omega)
    have he := Nat.mod_add_div (n-K) p
    have heq : K + (n-K) % p + p*((n-K)/p) = n := by omega
    simpa only [heq] using hN _ hdiv _ (mem_range.mpr (Nat.mod_lt (n-K) hp))


variable {P : List ℤ} {l r : ℤ} {d : ℕ} {c v : Data} {α : ℝ} {u : ℕ → ℝ}

theorem has_valid (hp : Irreducible (poly P)) (ha : Root P l r d α)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u) (hpr : Promise u) :
    Has 0 0 (P,l,r,d,c,v) := by
  refine ⟨α, fun n => (u n : ℂ), ⟨ha,hu.1,fun n _ => hu.2 n⟩, ?_⟩
  change ∀ j < AP.period (width P c), Witness 0 0 (width P c) (seq u (width P c) j)
  intro j _
  obtain ⟨s,z,Q,h⟩ := canonical hp ha.1 hd hk hu j
  obtain ⟨m,hm,t,ht,ρ,a,w,b,y,hb⟩ := block_exists h (simple_top hpr h)
  exact ⟨m,hm,t,ht,ρ,a,w,b,y,hb,trivial⟩

private theorem eventual_iff (hpow : APos.PowerEstimate) (hp : Irreducible (poly P)) (ha : val α P = 0)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u)
    {m t j : ℕ} {ρ : ℝ} {a w : Fin m → ℂ} {b : Fin t → Polynomial ℂ} {y : Fin t → ℂ}
    (hm : m ≤ width P c) (ht : t ≤ width P c)
    (hb : Block (width P c) (seq u (width P c) j) ρ a w b y) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ u (width P c+j+AP.period (width P c)*n)) ↔
    ∀ M, AP.Pass a w M := by
  have hK : 0 < width P c := Nat.mul_pos (Nat.succ_pos _) hk
  obtain ⟨s,z,Q,h⟩ := canonical hp ha hd hk hu j
  obtain ⟨hs,hz,haa,he⟩ := identify hK h hm ht hb (seq_alg hp ha hd hu _ j)
  have real (n : ℕ) : ((ρ : ℂ)^n * AP.powerSum a w n + expSum y b n).im = 0 := by
    rw [← he n]
    exact Complex.ofReal_im _
  have hiff : (∀ᶠ n : ℕ in atTop, 0 ≤ u (width P c+j+AP.period (width P c)*n)) ↔
      ∀ᶠ n : ℕ in atTop, 0 ≤ ((ρ : ℂ)^n * AP.powerSum a w n + expSum y b n).re := by
    simp only [← he, seq, Complex.ofReal_re]
  rw [hiff]
  obtain ⟨hr, hmt, _, _, hw, hy, _⟩ := hb
  rcases Nat.eq_zero_or_pos m with h0 | hm'
  · specialize hmt h0
    subst m t
    simp [AP.Pass, AP.powerSum, expSum]
  exact tail_iff hr hm' (fun i => (hw i).2) (fun i => (hy i).2.1)
    (APos.decay hpow hm' a w hs (fun i => (hw i).1) haa hz (fun i => (hw i).2)) real

private theorem true_model (huniq : ∀ x, Root P l r d x → x = α)
    (hd : 0 < d) (hu : Rec α d c v u)
    {mode M : ℕ} (h : Has mode M (P,l,r,d,c,v)) :
    Match mode M (width P c) (fun n => (u n : ℂ)) := by
  obtain ⟨β,w,hb,hm⟩ := h
  have he := huniq β hb.1
  subst β
  exact (match_congr (pre_eq hd hu hb)).1 hm

theorem yes_sound (hpow : APos.PowerEstimate) (hp : Irreducible (poly P)) (ha : Root P l r d α)
    (huniq : ∀ x, Root P l r d x → x = α)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u)
    {M : ℕ} (h : Has 1 M (P,l,r,d,c,v)) : ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  have hf := true_model huniq hd hu h
  change ∀ j < AP.period (width P c), Witness 1 M (width P c) (seq u (width P c) j) at hf
  apply (split_eventual u (width P c) (show 0 < AP.period (width P c) from Nat.factorial_pos _)).2
  intro j hj
  obtain ⟨m,hm,t,ht,ρ,a,w,b,y,hb,hg⟩ := hf j hj
  exact (eventual_iff hpow hp ha.1 hd hk hu hm ht hb).2
    ((AP.good_iff a w fun i => (hb.2.2.2.2.1 i).2).1 ⟨M,hg⟩)

theorem no_sound (hpow : APos.PowerEstimate) (hp : Irreducible (poly P)) (ha : Root P l r d α)
    (huniq : ∀ x, Root P l r d x → x = α)
    (hd : 0 < d) (hk : 0 < c.length) (hu : Rec α d c v u)
    {M : ℕ} (h : Has 2 M (P,l,r,d,c,v)) : ¬ ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  intro he
  have hf := true_model huniq hd hu h
  change ∃ j < AP.period (width P c), Witness 2 M (width P c) (seq u (width P c) j) at hf
  obtain ⟨j,hj,m,hm,t,ht,ρ,a,w,b,y,hb,hg⟩ := hf
  have he' := (split_eventual u (width P c) (show 0 < AP.period (width P c) from Nat.factorial_pos _)).1 he j hj
  exact hg ((eventual_iff hpow hp ha.1 hd hk hu hm ht hb).1 he' M)

end OG.Effective
