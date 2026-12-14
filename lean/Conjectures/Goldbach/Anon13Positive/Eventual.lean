import Conjectures.Goldbach.Anon13Positive.Decay
import Conjectures.Goldbach.Anon13Eventual.ApTail
import Conjectures.Goldbach.Anon13Eventual.ApBase
import Conjectures.Goldbach.Anon13Eventual.ApMatch
import Conjectures.Goldbach.Anon13Eventual.ApAlgebraic
import Conjectures.Goldbach.Anon13Eventual.ApMerge
import Conjectures.Goldbach.Anon13Eventual.ApGood
import Conjectures.Goldbach.Anon13Eventual.ApRec
import Conjectures.Goldbach.Anon13Eventual.ApSearch
import Conjectures.Goldbach.Anon13Eventual.ApDecide
import Conjectures.Goldbach.Anon13Eventual.ApGatePR
import Conjectures.Goldbach.Anon13Eventual.ApClassify

/- Adapted from Anon13Eventual.ApCriterion, ApEventual and ApAlgorithm.
The estimate for nondegenerate sums is now an argument of the decision procedure. -/

namespace AP
open Filter Finset

theorem eventual_iff (hp : APos.PowerEstimate) {c v : List ℤ} {u : ℕ → ℤ} {m d r : ℕ}
    {A Z : Fin c.length → ℂ} {ρ : ℝ} {a w : Fin m → ℂ} {b y : Fin d → ℂ}
    (h : Base c v A Z) (hu : Rec c v u) (hb : Block r A Z ρ a w b y) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ u (1 + r + period c.length * n)) ↔ ∀ M, Pass a w M := by
  have eq (n : ℕ) : (ρ : ℂ)^n * powerSum a w n + powerSum b y n =
      (u (1 + r + period c.length * n) : ℂ) := by
    rw [← block_eq hb, base_eq h hu]
  have real (n : ℕ) : ((ρ : ℂ)^n * powerSum a w n + powerSum b y n).im = 0 := by
    rw [eq, Complex.intCast_im]
  have he : (∀ᶠ n : ℕ in atTop, 0 ≤ u (1 + r + period c.length * n)) ↔
      ∀ᶠ n : ℕ in atTop, 0 ≤ ((ρ : ℂ)^n * powerSum a w n + powerSum b y n).re := by
    simp only [eq, Complex.intCast_re]
    apply Filter.eventually_congr
    filter_upwards with n
    norm_cast
  rw [he]
  obtain ⟨hs, hz, haa⟩ := block_alg hb h.1 (roots_alg h.1) (by
    intro n
    rw [eq]
    exact isAlgebraic_intCast _)
  obtain ⟨hr, hd, _, _, hw, hy, _⟩ := hb
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · specialize hd h0
    subst m d
    simp [Pass, powerSum]
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact tail_iff hr hm (fun i => (hw i).2.1) (fun i => (hy i).1)
    (APos.decay hp hm a w hs (fun i => (hw i).1) haa hz (fun i => (hw i).2.1)) real

end AP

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

theorem accept_sound (hp : APos.PowerEstimate) (hu : Rec c v u) {M : ℕ} (h : Accept c v M) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  obtain ⟨A,Z,hb,hg⟩ := h
  apply (split_eventual u (period_pos c.length)).2
  intro r hr
  obtain ⟨m,_,d,_,ρ,a,w,b,y,hq,hw⟩ := hg r hr
  exact (eventual_iff hp hb hu hq).2 ((good_iff a w
    (fun i => (hq.2.2.2.2.1 i).2.1)).1 ⟨M,hw⟩)

theorem reject_sound (hp : APos.PowerEstimate) (hu : Rec c v u) {M : ℕ} (h : Reject c v M) :
    ¬ ∀ᶠ n : ℕ in atTop, 0 ≤ u n := by
  obtain ⟨A,Z,hb,r,hr,m,_,d,_,ρ,a,w,b,y,hq,hw⟩ := h
  intro he
  exact hw ((eventual_iff hp hb hu hq).1 ((split_eventual u
    (period_pos c.length)).1 he r hr) M)

private theorem good_mono {m : ℕ} {a w : Fin m → ℂ} {M N : ℕ}
    (h : Good a w M) (hMN : M ≤ N) : Good a w N :=
  fun u hu hc => h u hu fun e f he hf =>
    hc e f (fun i => (he i).trans hMN) (fun i => (hf i).trans hMN)

/-- The search terminates even when the input fails the promise. -/
theorem total (hp : APos.PowerEstimate) (c v : List ℤ) :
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
        have hp := (eventual_iff hp hb hu hq).1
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
      obtain ⟨M,hM⟩ := not_forall.mp (mt (eventual_iff hp hb hu hq).2 hr')
      exact ⟨M, Or.inr (Or.inr ⟨A,Z,hb,r,hr,m,hm,d,hd,ρ,a,w,b,y,hq,hM⟩)⟩
  · exact ⟨0,Or.inl h⟩

end AP

namespace AP
open Filter Q Primrec

private abbrev Input := List ℤ × List ℤ

private def yes (p : Input) (n : ℕ) := checkC (classifyC true (p,n))
private def finished (p : Input) (n : ℕ) :=
  checkC (orC (notC (validC p)) (orC (classifyC true (p,n)) (classifyC false (p,n))))

private theorem yes_rec : Primrec₂ yes :=
  pr_checkC.comp (pr_classifyC.comp (const true) Primrec.id)

private theorem finished_rec : Primrec₂ finished :=
  pr_checkC.comp (pr_orC.comp (pr_notC.comp (pr_validC.comp fst))
    (pr_orC.comp (pr_classifyC.comp (const true) Primrec.id)
      (pr_classifyC.comp (const false) Primrec.id)))

private theorem yes_iff (c v : List ℤ) (n : ℕ) :
    yes (c,v) n = true ↔ Accept c v n := by
  rw [yes, checkC_iff, sat_yesC]

private theorem finished_iff (c v : List ℤ) (n : ℕ) :
    finished (c,v) n = true ↔ (¬ ∃ A Z : Fin c.length → ℂ, Base c v A Z) ∨
      Accept c v n ∨ Reject c v n := by
  rw [finished, checkC_iff, sat_orC, sat_notC, sat_validC, sat_orC, sat_yesC, sat_noC]

/-- Increasing bounds enumerate positive relation certificates and negative witnesses.
A failed root-system test terminates the search even off the promised domain. -/
theorem algorithm (hp : APos.PowerEstimate) :
    ∃ alg : List ℤ × List ℤ → Bool, Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length →
    Rec c v u → Squarefree (charP c) →
    (alg (c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n) := by
  have ht : ∀ p : Input, ∃ n, finished p n = true := by
    rintro ⟨c,v⟩
    simp only [finished_iff]
    exact total hp c v
  obtain ⟨alg,hrec,h⟩ := search yes finished yes_rec finished_rec ht
  refine ⟨alg,hrec,?_⟩
  intro c v u hc _ hu hs
  obtain ⟨n,hn,ha⟩ := h (c,v)
  rw [ha, yes_iff, ← eventually_atTop]
  refine ⟨accept_sound hp hu,?_⟩
  intro he
  rcases (finished_iff c v n).1 hn with hbad | hy | hn
  · exact (hbad (base_exists c v hc hs)).elim
  · exact hy
  · exact (reject_sound hp hu hn he).elim

end AP
