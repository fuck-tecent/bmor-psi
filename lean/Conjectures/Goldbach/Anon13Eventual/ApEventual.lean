import Conjectures.Goldbach.Anon13Eventual.ApCriterion
import Conjectures.Goldbach.Anon13Eventual.ApRec

namespace AP
open Filter Finset

private theorem split_eventual (u : ℕ → ℤ) {p : ℕ} (hp : 0 < p) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ u n) ↔
    ∀ r < p, ∀ᶠ n : ℕ in atTop, 0 ≤ u (1 + r + p*n) := by
  constructor
  · intro h r _
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop N] with n hn
    apply hN
    have : n ≤ p*n := Nat.le_mul_of_pos_left n hp
    omega
  · intro h
    have hs : ∀ᶠ n : ℕ in atTop, ∀ r ∈ range p, 0 ≤ u (1 + r + p*n) :=
      (eventually_all_finset _).2 fun r hr => h r (mem_range.mp hr)
    obtain ⟨N,hN⟩ := eventually_atTop.1 hs
    filter_upwards [eventually_ge_atTop (p*N + 1)] with n hn
    have hdiv : N ≤ (n-1)/p := (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; omega)
    have he := Nat.mod_add_div (n-1) p
    have heq : 1 + (n-1) % p + p*((n-1)/p) = n := by omega
    simpa only [heq] using hN _ hdiv _ (mem_range.mpr (Nat.mod_lt (n-1) hp))

variable {c v : List ℤ} {u : ℕ → ℤ}

theorem accept_sound (hu : Rec c v u) {M : ℕ} (h : Accept c v M) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  obtain ⟨A,Z,hb,hg⟩ := h
  apply (split_eventual u (period_pos c.length)).2
  intro r hr
  obtain ⟨m,_,d,_,ρ,a,w,b,y,hq,hw⟩ := hg r hr
  exact (eventual_iff hb hu hq).2 ((good_iff a w
    (fun i => (hq.2.2.2.2.1 i).2.1)).1 ⟨M,hw⟩)

theorem reject_sound (hu : Rec c v u) {M : ℕ} (h : Reject c v M) :
    ¬ ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  obtain ⟨A,Z,hb,r,hr,m,_,d,_,ρ,a,w,b,y,hq,hw⟩ := h
  intro he
  exact hw ((eventual_iff hb hu hq).1 ((split_eventual u
    (period_pos c.length)).1 he r hr) M)

private theorem good_mono {m : ℕ} {a w : Fin m → ℂ} {M N : ℕ}
    (h : Good a w M) (hMN : M ≤ N) : Good a w N :=
  fun u hu hc => h u hu fun e f he hf =>
    hc e f (fun i => (he i).trans hMN) (fun i => (hf i).trans hMN)

/-- The search terminates even when the input fails the promise. -/
theorem total (c v : List ℤ) :
    ∃ M, (¬ ∃ A Z : Fin c.length → ℂ, Base c v A Z) ∨ Accept c v M ∨ Reject c v M := by
  classical
  by_cases h : ∃ A Z : Fin c.length → ℂ, Base c v A Z
  · obtain ⟨A,Z,hb⟩ := h
    obtain ⟨u,hu⟩ := rec_exists c v
    by_cases he : ∀ᶠ n : ℕ in atTop, 0 ≤ u n
    · have hgood : ∀ᶠ M : ℕ in atTop, ∀ r ∈ range (period c.length),
          GoodAt (@Good) M r A Z := by
        refine (eventually_all_finset _).2 ?_
        intro r hr
        obtain ⟨m,hm,d,hd,ρ,a,w,b,y,hq⟩ := block_exists r A Z
        have hp := (eventual_iff hb hu hq).1
          ((split_eventual u (period_pos c.length)).1 he r (mem_range.mp hr))
        obtain ⟨t,ht⟩ := (good_iff a w fun i => (hq.2.2.2.2.1 i).2.1).2 hp
        filter_upwards [eventually_ge_atTop t] with M hM
        exact ⟨m,hm,d,hd,ρ,a,w,b,y,hq,good_mono ht hM⟩
      obtain ⟨M,hM⟩ := hgood.exists
      exact ⟨M, Or.inr (Or.inl ⟨A,Z,hb,fun r hr => hM r (mem_range.mpr hr)⟩)⟩
    · rw [split_eventual u (period_pos c.length)] at he
      obtain ⟨r,hr⟩ := not_forall.mp he
      obtain ⟨hr,hr'⟩ := not_imp.mp hr
      obtain ⟨m,hm,d,hd,ρ,a,w,b,y,hq⟩ := block_exists r A Z
      obtain ⟨M,hM⟩ := not_forall.mp (mt (eventual_iff hb hu hq).2 hr')
      exact ⟨M, Or.inr (Or.inr ⟨A,Z,hb,r,hr,m,hm,d,hd,ρ,a,w,b,y,hq,hM⟩)⟩
  · exact ⟨0,Or.inl h⟩

end AP
