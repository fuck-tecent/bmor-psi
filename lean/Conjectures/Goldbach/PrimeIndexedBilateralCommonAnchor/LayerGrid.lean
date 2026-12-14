import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LocalBilinear

open Filter

namespace BilateralAnchor

/-- The last level before the first failure. Later levels need not fail. -/
def isLastLevel (P : ℤ → Prop) (l : ℤ) : Prop :=
  (∀ i ≤ l, P i) ∧ ¬ P (l+1)

theorem exists_last_level {P : ℤ → Prop} (hlo : ∀ᶠ i : ℤ in atBot, P i)
    (hbad : ∃ i, ¬ P i) : ∃ l, isLastLevel P l := by
  obtain ⟨b, hb⟩ := eventually_atBot.mp hlo
  have hbound : ∃ j : ℤ, ∀ i, ¬ P i → j ≤ i :=
    ⟨b, fun i hi => (lt_of_not_ge (fun h => hi (hb i h))).le⟩
  obtain ⟨j, hj, hmin⟩ := Int.exists_least_of_bdd (P := fun i => ¬ P i) hbound hbad
  refine ⟨j-1, ?_, ?_⟩
  · intro i hi
    by_contra h
    have := hmin i h
    omega
  · rwa [sub_add_cancel]

variable {P Q R : ℤ → Prop} {a b c : ℤ}

theorem isLastLevel.unique (ha : isLastLevel P a) (hb : isLastLevel P b) : a = b := by
  have h₁ : ¬ a + 1 ≤ b := fun h => ha.2 (hb.1 _ h)
  have h₂ : ¬ b + 1 ≤ a := fun h => hb.2 (ha.1 _ h)
  omega

theorem isLastLevel.shift (ha : isLastLevel P a) (d : ℤ) :
    isLastLevel (fun i => P (i+d)) (a-d) := by
  refine ⟨fun i hi => ha.1 _ (by omega), ?_⟩
  change ¬ P (a-d+1+d)
  rw [show a-d+1+d = a+1 by omega]
  exact ha.2

/-- If both input predicates hold through level i, the output holds there
as well. In particular the first output failure forces an input failure. -/
theorem isLastLevel.propagate (ha : isLastLevel P a) (hb : isLastLevel Q b)
    (hc : isLastLevel R c) (h : ∀ i, P i → Q i → R i) : a ≤ c ∨ b ≤ c := by
  by_contra! hlt
  exact hc.2 (h _ (ha.1 _ (by omega)) (hb.1 _ (by omega)))

/-- Applying the propagation rule in all three directions forces the
minimum of the three levels to occur at least twice. -/
theorem isLastLevel.minimum_twice (ha : isLastLevel P a) (hb : isLastLevel Q b)
    (hc : isLastLevel R c) (hp : ∀ i, Q i → R i → P i) (hq : ∀ i, R i → P i → Q i)
    (hr : ∀ i, P i → Q i → R i) :
    (a = b ∧ a ≤ c) ∨ (a = c ∧ a ≤ b) ∨ (b = c ∧ b ≤ a) := by
  have h₁ := hb.propagate hc ha hp
  have h₂ := hc.propagate ha hb hq
  have h₃ := ha.propagate hb hc hr
  omega

end BilateralAnchor

namespace BilateralAnchor

/-- The least of the three entries occurs at least twice. -/
def tied (a b c : ℤ) : Prop :=
  (a ≤ b ∨ c ≤ b) ∧ (b ≤ a ∨ c ≤ a) ∧ (a ≤ c ∨ b ≤ c)

private theorem tied_fall {a b c : ℤ} (h : tied a (b - 1) c) (hba : b ≤ a) :
    c = b - 1 := by
  unfold tied at h
  omega

private theorem tied_reverse {a b c : ℤ} (h : tied a b c) : tied c b a :=
  ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

private theorem grid_right (m : ℕ → ℤ)
    (h : ∀ d ∈ Finset.Icc 3 5, d % 2 = 1 → ∀ i : ℕ, i + d + d ≤ 60 →
      tied (m i) (m (i+d) - 1) (m (i+d+d)))
    (h33 : m 33 ≤ m 30 - 1) : False := by
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h36 : m 36 = m 33 - 1 := tied_fall (h3 30 (by decide)) (by omega)
  have h39 : m 39 = m 36 - 1 := tied_fall (h3 33 (by decide)) (by omega)
  have h42 : m 42 = m 39 - 1 := tied_fall (h3 36 (by decide)) (by omega)
  have h45 : m 45 = m 42 - 1 := tied_fall (h3 39 (by decide)) (by omega)
  have h48 : m 48 = m 45 - 1 := tied_fall (h3 42 (by decide)) (by omega)
  have h51 : m 51 = m 48 - 1 := tied_fall (h3 45 (by decide)) (by omega)
  have h54 : m 54 = m 51 - 1 := tied_fall (h3 48 (by decide)) (by omega)
  have h57 : m 57 = m 54 - 1 := tied_fall (h3 51 (by decide)) (by omega)
  have h60 : m 60 = m 57 - 1 := tied_fall (h3 54 (by decide)) (by omega)
  -- A drop from 30 to 45 forces the last step of length five to descend.
  have h40 : m 45 ≤ m 40 := by
    have h₁ : m 30 ≤ m 35 - 1 ∨ m 40 ≤ m 35 - 1 := (h5 30 (by decide)).1
    have h₂ : m 35 ≤ m 40 - 1 ∨ m 45 ≤ m 40 - 1 := (h5 35 (by decide)).1
    omega
  have h50 : m 50 = m 45 - 1 := tied_fall (h5 40 (by decide)) h40
  have h55 : m 55 = m 50 - 1 := tied_fall (h5 45 (by decide)) (by omega)
  have h60' : m 60 = m 55 - 1 := tied_fall (h5 50 (by decide)) (by omega)
  omega

/-- On a grid of 61 points the minimum cannot be tied at both step sizes. -/
theorem grid_impossible (m : ℕ → ℤ)
    (h : ∀ d ∈ Finset.Icc 3 5, d % 2 = 1 → ∀ i : ℕ, i + d + d ≤ 60 →
      tied (m i) (m (i+d) - 1) (m (i+d+d))) : False := by
  rcases (h 3 (by decide) (by decide) 27 (by decide)).1 with h27 | h33
  · refine grid_right (fun i => m (60-i)) ?_ (by norm_num at h27 ⊢; exact h27)
    intro d hd ho i hi
    have hr := tied_reverse (h d hd ho (60-(i+d+d)) (by omega))
    rw [show 60-(i+d+d)+d+d = 60-i by omega,
      show 60-(i+d+d)+d = 60-(i+d) by omega] at hr
    exact hr
  · exact grid_right m h h33

end BilateralAnchor

namespace BilateralAnchor

/-- Only monotonicity and finite subadditivity of the probability law
are needed below. This also allows the use of outer probabilities. -/
structure LayerLaw (Ω : Type) where
  mass : Set Ω → ℝ
  mono : Monotone mass
  subadd : ∀ A B, mass (A ∪ B) ≤ mass A + mass B

def atMostLayer {Ω : Type} (a : Ω → ℤ) (z : ℤ) := {s | a s ≤ z}

def belowLayer {Ω : Type} (a : Ω → ℤ) (z : ℤ) := {s | a s < z}

def LayerMix {Ω : Type} (p : LayerLaw Ω) (a b : Ω → ℤ) (u v : ℤ) : Prop :=
  let A := atMostLayer a u
  let B := belowLayer b v
  p.mass (A ∩ B) ≤ p.mass A * p.mass B + 2/1000

def LayerTail {Ω : Type} (p : LayerLaw Ω) (a : Ω → ℤ) (u : ℤ) : Prop :=
  98/1000 ≤ p.mass (atMostLayer a u) ∧ p.mass (belowLayer a u) ≤ 102/1000

/-- If the low tail of a is covered by the strictly low tails of b,c
apart from the exceptional event, then its mass violates the mixing bound. -/
theorem layer_comparison {Ω : Type} (p : LayerLaw Ω)
    {a b c : Ω → ℤ} {u v w : ℤ} (ha : LayerTail p a u)
    (hb : LayerTail p b v) (hc : LayerTail p c w)
    (hab : LayerMix p a b u v) (hac : LayerMix p a c u w)
    (bad : Set Ω) (he : p.mass bad ≤ 9/1000)
    (h : ∀ s ∉ bad, b s ≤ a s ∨ c s ≤ a s) :
    v ≤ u ∨ w ≤ u := by
  let A := atMostLayer a u
  let B := belowLayer b v
  let C := belowLayer c w
  by_contra! hmin
  have hs : A ⊆ ((A ∩ B) ∪ (A ∩ C)) ∪ bad := by
    intro s hs
    change a s ≤ u at hs
    by_cases he' : s ∈ bad
    · exact Or.inr he'
    left
    rcases h s he' with h' | h'
    · exact Or.inl ⟨hs,h'.trans_lt (hs.trans_lt hmin.1)⟩
    · exact Or.inr ⟨hs,h'.trans_lt (hs.trans_lt hmin.2)⟩
  have h0 : 98/1000 ≤ p.mass A := ha.1
  have hp : 0 ≤ p.mass A := by linarith only [h0]
  have hm := (p.mono hs).trans ((p.subadd _ _).trans
    (add_le_add (p.subadd _ _) he))
  have h₁ : p.mass (A ∩ B) ≤ p.mass A * (102/1000) + 2/1000 :=
    le_trans hab (add_le_add_left (mul_le_mul_of_nonneg_left hb.2 hp) _)
  have h₂ : p.mass (A ∩ C) ≤ p.mass A * (102/1000) + 2/1000 :=
    le_trans hac (add_le_add_left (mul_le_mul_of_nonneg_left hc.2 hp) _)
  linarith only [hm,h₁,h₂,h0]

/-- A joint law with all six pair estimates. Its three integer variables
already incorporate the unit shift at the central vertex. -/
def CompatibleLaw (u v w : ℤ) : Prop :=
  ∃ (Ω : Type) (p : LayerLaw Ω) (a b c : Ω → ℤ) (bad : Set Ω),
    LayerTail p a u ∧ LayerTail p b v ∧ LayerTail p c w ∧
    LayerMix p a b u v ∧ LayerMix p a c u w ∧
    LayerMix p b a v u ∧ LayerMix p b c v w ∧
    LayerMix p c a w u ∧ LayerMix p c b w v ∧
    p.mass bad ≤ 9/1000 ∧
    (∀ s ∉ bad, (a s ≤ b s ∨ c s ≤ b s) ∧
      (b s ≤ a s ∨ c s ≤ a s) ∧ (a s ≤ c s ∨ b s ≤ c s))

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

theorem levels_tied {P Q R : ℤ → Prop} {a b c : ℤ}
    (ha : isLastLevel P a) (hb : isLastLevel Q b) (hc : isLastLevel R c)
    (hp : ∀ i, Q (i+1) → R i → P i)
    (hq : ∀ i, R i → P i → Q (i+1))
    (hr : ∀ i, P i → Q (i+1) → R i) : tied a (b - 1) c := by
  have := ha.minimum_twice (hb.shift 1) hc hp hq hr
  unfold tied
  omega

theorem law_tied {u v w : ℤ} (h : CompatibleLaw u v w) : tied u v w := by
  obtain ⟨_,p,a,b,c,bad,ha,hb,hc,hab,hac,hba,hbc,hca,hcb,he,h⟩ := h
  exact ⟨layer_comparison p hb ha hc hba hbc bad he (fun s hs => (h s hs).1),
    layer_comparison p ha hb hc hab hac bad he (fun s hs => (h s hs).2.1),
    layer_comparison p hc ha hb hca hcb bad he (fun s hs => (h s hs).2.2)⟩

/-- Each surviving residue at any of the three sites must extend to
a triple with compatible marginal quantiles. The extension may depend on
the site, residue and step. We store only the sets of attained values. -/
def layerExtensions (A B C : Finset ℤ) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, CompatibleLaw a (b-1) c) ∧
  (∀ b ∈ B, ∃ a ∈ A, ∃ c ∈ C, CompatibleLaw a (b-1) c) ∧
  (∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, CompatibleLaw a (b-1) c)

theorem extensions_tied {A B C : Finset ℤ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hc : C.Nonempty) (h : layerExtensions A B C) :
    tied (A.min' ha) (B.min' hb - 1) (C.min' hc) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha',c,hc',h'⟩ := h.2.1 _ (min'_mem B hb)
    have := (law_tied h').1
    have h₁ := min'_le A a ha'
    have h₂ := min'_le C c hc'
    omega
  · obtain ⟨b,hb',c,hc',h'⟩ := h.1 _ (min'_mem A ha)
    have := (law_tied h').2.1
    have h₁ := min'_le B b hb'
    have h₂ := min'_le C c hc'
    omega
  · obtain ⟨a,ha',b,hb',h'⟩ := h.2.2 _ (min'_mem C hc)
    have := (law_tied h').2.2
    have h₁ := min'_le A a ha'
    have h₂ := min'_le B b hb'
    omega

theorem no_layer_grid (S : ℕ → Finset ℤ) (hne : ∀ i ≤ 60, (S i).Nonempty)
    (h : ∀ d ∈ Icc 3 5, d % 2 = 1 → ∀ i : ℕ, i+d+d ≤ 60 →
      layerExtensions (S i) (S (i+d)) (S (i+d+d))) : False := by
  let m := fun i => if hi : i ≤ 60 then (S i).min' (hne i hi) else 0
  apply grid_impossible m
  intro d hd ho i hi
  have hi' : i + d ≤ 60 := by omega
  have hi₀ : i ≤ 60 := by omega
  simp only [m, dite_eq_left hi₀, dite_eq_left hi', dite_eq_left hi]
  exact extensions_tied (hne _ hi₀) (hne _ hi') (hne _ hi) (h d hd ho i hi)

end BilateralAnchor
