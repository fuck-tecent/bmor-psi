import Conjectures.Goldbach.Ogp13DominantTail.OgInput
import Conjectures.Goldbach.Anon13Eventual.ApGood

namespace OG
open Finset Filter

private theorem good_mono {m : ℕ} {a w : Fin m → ℂ} {M N : ℕ}
    (h : AP.Good a w M) (hMN : M ≤ N) : AP.Good a w N :=
  fun u hu hc => h u hu fun e f he hf =>
    hc e f (fun i => (he i).trans hMN) (fun i => (hf i).trans hMN)

/-- Finite models suffice for termination. Neither the presentation of the real
number nor the promise on the top degree needs to be decided. -/
theorem total (x : Input) : ∃ M, (¬ Has 0 0 x) ∨ Has 1 M x ∨ Has 2 M x := by
  classical
  obtain ⟨P,l,r,d,c,v⟩ := x
  by_cases h : Has 0 0 (P,l,r,d,c,v)
  case neg => exact ⟨0,Or.inl h⟩
  by_cases hn : ∃ n, Has 2 n (P,l,r,d,c,v)
  case pos =>
    obtain ⟨n,hn⟩ := hn
    exact ⟨n,Or.inr (Or.inr hn)⟩
  obtain ⟨α,u,hu,hw⟩ := h
  let K := width P c
  change ∀ j < AP.period K, Witness 0 0 K (sub u K j) at hw
  have hp : ∀ᶠ M : ℕ in atTop, ∀ j ∈ range (AP.period K), Witness 1 M K (sub u K j) := by
    refine (eventually_all_finset _).2 ?_
    intro j hj
    obtain ⟨m,hm,t,ht,ρ,a,w,b,y,hb,_⟩ := hw j (mem_range.mp hj)
    have ht' : ∀ M, AP.Pass a w M := by
      intro M
      by_contra he
      apply hn
      refine ⟨M,α,u,hu,?_⟩
      change ∃ i < AP.period K, Witness 2 M K (sub u K i)
      exact ⟨j,mem_range.mp hj,m,hm,t,ht,ρ,a,w,b,y,hb,he⟩
    obtain ⟨s,hs⟩ := (AP.good_iff a w fun i => (hb.2.2.2.2.1 i).2).2 ht'
    filter_upwards [eventually_ge_atTop s] with M hM
    exact ⟨m,hm,t,ht,ρ,a,w,b,y,hb,good_mono hs hM⟩
  obtain ⟨M,hM⟩ := hp.exists
  refine ⟨M,Or.inr (Or.inl ⟨α,u,hu,?_⟩)⟩
  change ∀ j < AP.period K, Witness 1 M K (sub u K j)
  exact fun j hj => hM j (mem_range.mpr hj)

end OG
