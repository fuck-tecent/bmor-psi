import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntry
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileGrid

/-! Lift the orbital estimate for a constant coefficient to the rectangular
step functions. The profile conventions and basic integrability come from
CrossEntry, with the coordinates of Goldbach-Proofs #2711 GeomDefs. -/

noncomputable section
open Finset Dwork.Tau.Mean.Geom MeasureTheory
open scoped Classical ComplexConjugate
namespace TDAP.Geo.Grid

abbrev Domain := (ℝ × ℝ) × ℝ

def chart (z : ℝ) (t : Domain) : Quad :=
  ![t.1.1, t.2, t.1.2, t.2 - z/(t.1.1*t.1.2)]

def weight (β₁ β₂ : Beta) (T Y : ℝ) (l m : ℤ) (z : ℝ) (t : Domain) : ℂ :=
  β₁ (t.1.1,t.2) * conj (β₂ (t.1.2,t.2-z/(t.1.1*t.1.2))) *
    expo (-(l:ℝ)*t.1.2/(T*z*t.1.1) - (m:ℝ)*t.1.1/(Y*z*t.1.2))

def inside (κ : ℝ) (β₁ β₂ : Beta) : Prop :=
  GoodBeta β₁ ∧ GoodBeta β₂ ∧ ∀ t, β₂ t ≠ 0 → |t.2| ≤ κ

def line (T Y : ℝ) (l σ : ℤ) (f : Family) (β₁ β₂ : Beta) (n : ℕ) (z : ℝ)
    (t : Domain) : ℂ :=
  f n (chart z t) * weight β₁ β₂ T Y l (σ*n) z t

private theorem cut_good {β : Beta} (h : GoodBeta β) (s : Set ℝ) (hs : MeasurableSet s)
    {p : ℝ × ℝ → ℝ} (hp : Measurable p) :
    GoodBeta (fun x => if p x ∈ s then β x else 0) := by
  refine ⟨h.measurable.ite (hp hs) measurable_const, ?_, ?_⟩
  · intro x
    split
    · exact h.bound _
    · simp
  · intro x hx
    exact h.support _ (fun e => by simp [e] at hx)

private theorem cut_line {κ : ℝ} {β₁ β₂ : Beta} (hb : inside κ β₁ β₂)
    (T Y : ℝ) (l σ : ℤ) (i : Fin 4) (s : Set ℝ) (hs : MeasurableSet s) (f : Family) :
    ∃ γ₁ γ₂ : Beta, inside κ γ₁ γ₂ ∧
      line T Y l σ (gateAt i s f) β₁ β₂ = line T Y l σ f γ₁ γ₂ := by
  have h₁ (p : ℝ × ℝ → ℝ) (hp : Measurable p)
      (h : ∀ z t, chart z t i = p (t.1.1,t.2)) :
      ∃ γ₁ γ₂ : Beta, inside κ γ₁ γ₂ ∧
        line T Y l σ (gateAt i s f) β₁ β₂ = line T Y l σ f γ₁ γ₂ := by
    refine ⟨_, _, ⟨cut_good hb.1 s hs hp, hb.2⟩, ?_⟩
    funext n z t
    simp only [line,gateAt,weight,h]
    split <;> simp
  have h₂ (p : ℝ × ℝ → ℝ) (hp : Measurable p)
      (h : ∀ z t, chart z t i = p (t.1.2,t.2-z/(t.1.1*t.1.2))) :
      ∃ γ₁ γ₂ : Beta, inside κ γ₁ γ₂ ∧
        line T Y l σ (gateAt i s f) β₁ β₂ = line T Y l σ f γ₁ γ₂ := by
    refine ⟨_, _, ⟨hb.1,cut_good hb.2.1 s hs hp, ?_⟩, ?_⟩
    · intro x hx
      exact hb.2.2 x fun e => by simp [e] at hx
    · funext n z t
      simp only [line,gateAt,weight,h]
      split <;> simp
  fin_cases i
  · exact h₁ Prod.fst measurable_fst (fun _ _ => rfl)
  · exact h₁ Prod.snd measurable_snd (fun _ _ => rfl)
  · exact h₂ Prod.fst measurable_fst (fun _ _ => rfl)
  · exact h₂ Prod.snd measurable_snd (fun _ _ => rfl)

def integralSum (cs : Finset ℤ) (S : Finset ℕ) (w : ℤ → ℕ → ℂ) (z : ℤ → ℝ)
    (g : ℕ → ℝ → Domain → ℂ) : ℂ :=
  ∑ c ∈ cs, ∑ n ∈ S, w c n * ∫ t, g n (z c) t

def BasicBound (cs : Finset ℤ) (S : Finset ℕ) (w : ℤ → ℕ → ℂ) (z : ℤ → ℝ)
    (T Y : ℝ) (l σ : ℤ) (κ A : ℝ) : Prop :=
  ∀ β₁ β₂, inside κ β₁ β₂ → ∀ b : ℕ → ℂ, ∀ M : ℝ, 0 ≤ M → (∀ n ∈ S, ‖b n‖ ≤ M) →
    ‖∑ c ∈ cs, ∑ n ∈ S, w c n * (b n * profile β₁ β₂ T Y l (σ*n) (z c))‖ ≤ A * M

variable {cs : Finset ℤ} {S : Finset ℕ} {w : ℤ → ℕ → ℂ} {z : ℤ → ℝ}
    {T Y : ℝ} {l σ : ℤ} {κ A M : ℝ} {f : Family}

theorem Steps.evaluate (h : Steps S f M) (hb : BasicBound cs S w z T Y l σ κ A)
    (β₁ β₂ : Beta) (hg : inside κ β₁ β₂) :
    (∀ n ∈ S, ∀ u : ℝ, Integrable (line T Y l σ f β₁ β₂ n u)) ∧
      ‖integralSum cs S w z (line T Y l σ f β₁ β₂)‖ ≤ A * M := by
  induction h generalizing β₁ β₂ with
  | base b B hB h =>
    refine ⟨fun n _ u => (profile_integrable hg.1 hg.2.1 T Y l (σ*n) u).const_mul (b n), ?_⟩
    have he (n : ℕ) (u : ℝ) : (∫ t, line T Y l σ (fun n _ => b n) β₁ β₂ n u t) =
        b n * profile β₁ β₂ T Y l (σ*n) u := by
      simp only [line,weight,integral_const_mul,profile_eq_integral hg.1 hg.2.1]
    unfold integralSum
    simp_rw [he]
    exact hb β₁ β₂ hg b B hB h
  | @add f g B D _ _ ih₁ ih₂ =>
    obtain ⟨hf,hf'⟩ := ih₁ β₁ β₂ hg
    obtain ⟨hh,hh'⟩ := ih₂ β₁ β₂ hg
    have he (n : ℕ) (u : ℝ) :
        line T Y l σ (fun n x => f n x + g n x) β₁ β₂ n u =
          line T Y l σ f β₁ β₂ n u + line T Y l σ g β₁ β₂ n u := by
      funext t
      exact add_mul _ _ _
    refine ⟨fun n hn u => by rw [he]; exact (hf n hn u).add (hh n hn u), ?_⟩
    have he' : integralSum cs S w z (line T Y l σ (fun n x => f n x + g n x) β₁ β₂) =
        integralSum cs S w z (line T Y l σ f β₁ β₂) +
        integralSum cs S w z (line T Y l σ g β₁ β₂) := by
      unfold integralSum
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun c _ => ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun n hn => ?_)
      simp only [he, Pi.add_apply]
      rw [integral_add (hf n hn _) (hh n hn _), mul_add]
    rw [he',mul_add]
    exact (norm_add_le _ _).trans (add_le_add hf' hh')
  | gate i s hs _ ih =>
    obtain ⟨γ₁,γ₂,hγ,he⟩ := cut_line hg T Y l σ i s hs _
    rw [he]
    exact ih _ _ hγ

theorem Steps.norm_le (h : Steps S f M) (n : ℕ) (hn : n ∈ S) (x : Quad) :
    0 ≤ M ∧ ‖f n x‖ ≤ M := by
  induction h with
  | base b B hB h => exact ⟨hB,h n hn⟩
  | add _ _ ih₁ ih₂ =>
    exact ⟨add_nonneg ih₁.1 ih₂.1,(norm_add_le _ _).trans (add_le_add ih₁.2 ih₂.2)⟩
  | gate i s _ _ ih =>
    refine ⟨ih.1,?_⟩
    unfold gateAt
    split
    · exact ih.2
    · simpa only [norm_zero] using ih.1

end TDAP.Geo.Grid
end
