import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairTransfer
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairWindow
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairCRT
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerDensity

/-! Average over the three root differences. Coincident roots are included
in the exceptional set, where we use the unrestricted Euler product. -/

noncomputable section
namespace ShortAP.Pairs
open Finset Filter
open scoped BigOperators Classical

private def flag (X : ℕ) (δ : ℝ) (v : ℤ) : ℝ :=
  if EulerGood X δ v then 0 else 1

private def pen (X : ℕ) (δ : ℝ) (N M : ℕ) : ℝ :=
  flag X δ N + flag X δ M + flag X δ ((N:ℤ)-M)

private structure EulerData (X B : ℕ) (δ ε : ℝ) : Prop where
  one : Control X 1 ε
  rough : ∀ V : ℕ, Control X V ((L X:ℝ)^B)
  fine : ∀ v : ℤ, EulerGood X (3*δ) v → Control X v.natAbs ε

variable {X A q a b N₀ B : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ} {δ ε : ℝ}

private theorem data_eventually (he : 0 < ε) :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ X in atTop, EulerData X B δ ε := by
  have hC : 0 ≤ coeff := by unfold coeff; positivity
  obtain ⟨δ,hδ,hg⟩ := corrEuler_good hC he
  obtain ⟨B,_,hr⟩ := FixedCluster.corrEuler_le_log_pow hC
  refine ⟨2*B,δ/3,by positivity,?_⟩
  filter_upwards [hg,hr,eventually_eulerGood_short 0 hδ,L_tendsto.eventually
    (eventually_ge_atTop 2)] with X hf hp hshort hL
  refine ⟨fun M _ => hf M 1 (hshort 1 one_ne_zero (by simp)), ?_, ?_⟩
  · intro V M hM
    refine (hp (D X) M V hM).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    rw [pow_mul]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have hl : 2 ≤ (L X:ℝ) := by exact_mod_cast hL
    change ((1+L X:ℕ):ℝ) ≤ _
    push_cast
    nlinarith
  · intro v hv M _
    exact hf M v (hv.mono (by linarith))

private theorem inc {V : ℕ} {x y : ℝ} (h : Control X V x) (hxy : x ≤ y) :
    Control X V y := fun M hm => (h M hm).trans (by gcongr)

private theorem all_control (he : 0 < ε) (hδ : 0 < δ) (u : EulerData X B δ ε) (N M : ℕ) :
    let d := ε + pen X δ N M * (L X:ℝ)^B
    Control X 1 d ∧ Control X N d ∧ Control X M d ∧ Control X (cross N M) d := by
  dsimp only
  by_cases hp : 1 ≤ pen X δ N M
  · have hle : (L X:ℝ)^B ≤ ε + pen X δ N M * (L X:ℝ)^B :=
      le_add_of_nonneg_of_le he.le (le_mul_of_one_le_left (by positivity) hp)
    exact ⟨inc (u.rough _) hle, inc (u.rough _) hle, inc (u.rough _) hle, inc (u.rough _) hle⟩
  have hall : EulerGood X δ N ∧ EulerGood X δ M ∧ EulerGood X δ ((N:ℤ)-M) := by
    unfold pen flag at hp
    split_ifs at hp <;> norm_num at hp
    exact ⟨by assumption,by assumption,by assumption⟩
  obtain ⟨hn,hm,hd⟩ := hall
  simp only [pen, flag, ite_eq_left hn, ite_eq_left hm, ite_eq_left hd, add_zero, zero_mul]
  refine ⟨u.one, u.fine N (hn.mono (by linarith)), u.fine M (hm.mono (by linarith)), ?_⟩
  simpa only [cross,Int.natAbs_mul,Int.natAbs_natCast] using
    u.fine _ (((hn.mul hm).mul hd).mono (by linarith))

private theorem pen_eventually (A B : ℕ) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} {E : Finset ℕ}, Sample X A q a b N₀ E →
      (𝔼 N ∈ E, 𝔼 M ∈ E, pen X δ N M) * (L X:ℝ)^B ≤ ε := by
  have hl : Tendsto (fun X => (L X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp L_tendsto
  filter_upwards [euler_density (A+2) (B+1) hδ,euler_density₂ (A+2) (B+1) hδ,
    hl.eventually (eventually_ge_atTop (3 / ε))] with X h₁ h₂ hL
  intro q a b N₀ E s
  have hpos : 0 < (L X:ℝ) := lt_of_lt_of_le (by positivity) hL
  have hu := h₁ E s.many (fun n : ℕ => (n:ℤ))
    (by intro i _ j _ heq; dsimp at heq; exact_mod_cast heq)
    (by intro i hi; have := mem_Icc.mp (s.sub hi); rw [abs_le]; omega)
  have hv := h₂ E E s.many (fun n m : ℕ => (n:ℤ)-m)
    (by intro n _ i _ j _ heq; dsimp at heq; omega)
    (by
      intro i hi j hj
      have := mem_Icc.mp (s.sub hi)
      have := mem_Icc.mp (s.sub hj)
      rw [abs_le]
      omega)
  calc
    _ ≤ (3 * (1 / (L X:ℝ)^(B+1))) * (L X:ℝ)^B := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp only [pen, flag, expect_add_distrib, expect_const s.ne]
      linarith only [hu,hv]
    _ = 3 / (L X:ℝ) := by rw [pow_succ]; field_simp
    _ ≤ ε := (div_le_iff₀ hpos).mpr (by linarith only [(div_le_iff₀ he).mp hL])

set_option maxRecDepth 4096 in
private theorem variance (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (hν : Sieve X ν) (hδ : 0 < δ) (u : EulerData X B δ tol)
    (hp : (𝔼 N ∈ E, 𝔼 M ∈ E, pen X δ N M) * (L X:ℝ)^B ≤ tol) :
    (𝔼 n ∈ I X b, ν n * ((𝔼 N ∈ E, reflect X N n) - 1)^2) ≤ c0 / 16 := by
  rw [variance_eq (I X b) E s.ne (fun n => ν n) (reflect X)]
  calc
    _ ≤ 𝔼 N ∈ E, 𝔼 M ∈ E, 4 * (tol + 16 * (tol + pen X δ N M * (L X:ℝ)^B)) := by
      refine expect_le_expect fun N hN => expect_le_expect fun M hM => ?_
      obtain ⟨h1,h2,h3,h4⟩ := all_control tol_positive hδ u N M
      exact cov_bound r s hν hN hM h1 h2 h3 h4
    _ ≤ _ := by
      simp only [← mul_expect, ← expect_mul, expect_add_distrib, expect_const s.ne]
      unfold tol at hp ⊢
      linarith only [hp,pos]

set_option maxRecDepth 4096 in
theorem model_estimate (A : ℕ) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} {E : Finset ℕ}, Sample X A q a b N₀ E →
      ∀ {ν : ℤ → ℝ}, Sieve X ν →
      |(𝔼 n ∈ I X b, model X n) - 1| ≤ 1/4 ∧
        (𝔼 n ∈ I X b, ν n * ((𝔼 N ∈ E, reflect X N n) - 1)^2) ≤ c0 / 16 := by
  obtain ⟨B,δ,hδ,hu⟩ := data_eventually tol_positive
  filter_upwards [sizes_eventually A,hu,pen_eventually A B hδ tol_positive] with X r u hp
  intro q a b N₀ E s ν hν
  exact ⟨(model_first r s u.one).trans (by linarith only [tol_small]),
    variance r s hν hδ u (hp s)⟩

end ShortAP.Pairs

namespace ShortAP
open Filter Finset Pairs
open scoped BigOperators

theorem pair_positive (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {q a b N₀ : ℕ} {E : Finset ℕ}, Sample X A q a b N₀ E →
      ∀ {ν : ℤ → ℝ}, Sieve X ν →
      c0^2 / 20 ≤ 𝔼 ω ∈ windows X b E, f X ω.2 * f X ((ω.1:ℤ) - ω.2) := by
  filter_upwards [sizes_eventually A,transfer_eventual,model_estimate A] with X r ht hm
  intro q a b N₀ E s ν hν
  obtain ⟨h1,h2⟩ := hm s hν
  refine positive_of_means (ν := ν) ?_ (first_mean r s ht.1 ht.2 h1) h2
    (transfer_pair r s ht.1 hν)
  intro n hn
  obtain ⟨hf,hfν,_⟩ := majorized hν hn
  exact ⟨hf,hfν⟩

theorem pair_density (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {q : ℕ} [NeZero q] {a b N₀ : ℕ} {E : Finset ℕ},
      Sample X A q a b N₀ E → ∀ {ν : ℤ → ℝ}, Sieve X ν →
      c0^2 / 200 ≤ 𝔼 ω ∈ windows X b E, density (F (q:=q) X ω) := by
  filter_upwards [sizes_eventually A,pair_positive A] with X r hp
  intro q _ a b N₀ E s ν hν
  exact window_of_positive r s hν (hp s hν)

end ShortAP
