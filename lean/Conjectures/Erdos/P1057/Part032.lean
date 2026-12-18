import Conjectures.Erdos.P1057.Part031

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} {P Z : G → Type*} {t : G → ℕ} {b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_target_of_local_ne_zero
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t b s)
    (hw : ∀ g, boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) b (s g) (e g) ≠ 0) :
    coupledGhostJointEventTarget t B (productStateCapEmbed h s) (coupledGhostEventCapEmbed h s e) =
      productStateCapEmbed h (coupledGhostJointEventTarget t b s e) := by
  funext g
  exact boundedGhostEventCapEmbed_target_of_ne_zero h (A g) (D g) (C g) (ν g) (s g) (e g) (hw g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_target_of_ne_zero [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t b s)
    (hw : coupledGhostJointEventWeight A D C ν t b s e ≠ 0) :
    coupledGhostJointEventTarget t B (productStateCapEmbed h s) (coupledGhostEventCapEmbed h s e) =
      productStateCapEmbed h (coupledGhostJointEventTarget t b s e) := by
  exact coupledGhostEventCapEmbed_target_of_local_ne_zero h A D C ν s e
    (coupledGhostJointEventWeight_support A D C ν s e hw).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_weight_of_ne_zero [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t b s)
    (hw : coupledGhostJointEventWeight A D C ν t b s e ≠ 0) :
    coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s) (coupledGhostEventCapEmbed h s e) =
      coupledGhostJointEventWeight A D C ν t b s e := by
  obtain ⟨hc, hl⟩ := coupledGhostJointEventWeight_support A D C ν s e hw
  have ht := coupledGhostEventCapEmbed_target_of_ne_zero h A D C ν s e hw
  unfold coupledGhostJointEventWeight
  rw [ht, productStateCapEmbed_totalMemory, productStateCapEmbed_totalMemory,
    if_pos ⟨hc.1.trans h, hc.2.trans h⟩, if_pos hc]
  apply prod_congr rfl
  intro g _
  exact boundedGhostEventCapEmbed_weight_of_ne_zero h (A g) (D g) (C g) (ν g) (s g) (e g) (hl g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_small_weight_of_large_ne_zero [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (hs : productTotalMemory s ≤ b) (e : CoupledGhostEvent t b s)
    (hw : coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s)
      (coupledGhostEventCapEmbed h s e) ≠ 0)
    (ht : productTotalMemory (coupledGhostJointEventTarget t B (productStateCapEmbed h s)
      (coupledGhostEventCapEmbed h s e)) ≤ b) :
    coupledGhostJointEventWeight A D C ν t b s e =
      coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s) (coupledGhostEventCapEmbed h s e) := by
  obtain ⟨hc, hl⟩ := coupledGhostJointEventWeight_support A D C ν
    (productStateCapEmbed h s) (coupledGhostEventCapEmbed h s e) hw
  have htlocal : ∀ g, (boundedGhostEventTarget (t g) B (boundedStateCapEmbed h (s g))
      (boundedGhostEventCapEmbed h (s g) (e g))).2.1.val ≤ b := by
    intro g
    exact (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ g)).trans ht
  have hsmall : ∀ g, boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) b (s g) (e g) ≠ 0 := by
    intro g
    exact (boundedGhostEventCapEmbed_support h (A g) (D g) (C g) (ν g) (s g) (e g)).mpr ⟨hl g, htlocal g⟩
  have htarget := coupledGhostEventCapEmbed_target_of_local_ne_zero h A D C ν s e hsmall
  have htsmall : productTotalMemory (coupledGhostJointEventTarget t b s e) ≤ b := by
    rw [htarget, productStateCapEmbed_totalMemory] at ht
    exact ht
  unfold coupledGhostJointEventWeight
  rw [if_pos ⟨hs, htsmall⟩, if_pos hc]
  apply prod_congr rfl
  intro g _
  exact (boundedGhostEventCapEmbed_weight_of_ne_zero h (A g) (D g) (C g) (ν g) (s g) (e g) (hsmall g)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_surjective_of_ne_zero [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (e : CoupledGhostEvent t B (productStateCapEmbed h s))
    (hw : coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s) e ≠ 0)
    (ht : productTotalMemory (coupledGhostJointEventTarget t B (productStateCapEmbed h s) e) ≤ b) :
    ∃ d : CoupledGhostEvent t b s, coupledGhostEventCapEmbed h s d = e := by
  have hl := (coupledGhostJointEventWeight_support A D C ν (productStateCapEmbed h s) e hw).2
  have hd : ∀ g, ∃ d : BoundedGhostEvent (t g) b (s g), boundedGhostEventCapEmbed h (s g) d = e g := by
    intro g
    apply boundedGhostEventCapEmbed_surjective_of_ne_zero h (A g) (D g) (C g) (ν g) (s g) (e g) (hl g)
    exact (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ g)).trans ht
  choose d hd using hd
  exact ⟨d, funext hd⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostEventCapEmbed_weight [Fintype G]
    (A D C ν : ∀ g, Z g → ℝ) (s : ProductBoundedOrderedState P Z t b)
    (hs : productTotalMemory s ≤ b) (e : CoupledGhostEvent t b s) :
    coupledGhostJointEventWeight A D C ν t b s e =
      if productTotalMemory (coupledGhostJointEventTarget t B (productStateCapEmbed h s)
          (coupledGhostEventCapEmbed h s e)) ≤ b then
        coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s)
          (coupledGhostEventCapEmbed h s e)
      else 0 := by
  by_cases ht : productTotalMemory (coupledGhostJointEventTarget t B (productStateCapEmbed h s)
      (coupledGhostEventCapEmbed h s e)) ≤ b
  · rw [if_pos ht]
    by_cases hw : coupledGhostJointEventWeight A D C ν t B (productStateCapEmbed h s)
        (coupledGhostEventCapEmbed h s e) = 0
    · rw [hw]
      by_contra hwsmall
      exact hwsmall ((coupledGhostEventCapEmbed_weight_of_ne_zero h A D C ν s e hwsmall).symm.trans hw)
    · exact coupledGhostEventCapEmbed_small_weight_of_large_ne_zero h A D C ν s hs e hw ht
  · rw [if_neg ht]
    by_contra hwsmall
    have htarget := coupledGhostEventCapEmbed_target_of_ne_zero h A D C ν s e hwsmall
    apply ht
    rw [htarget, productStateCapEmbed_totalMemory]
    exact (coupledGhostJointEventWeight_support A D C ν s e hwsmall).1.2
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedJointEventCapEquiv {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (t : G → ℕ) {b B : ℕ} (h : b ≤ B)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t b) :
    UnrestrictedJointEvent n Δ D t b s ≃
      UnrestrictedJointEvent n Δ D t B (productStateCapEmbed h s) := Equiv.refl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedJointEventTarget_cap_of_local_weights {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (t : G → ℕ) {b B : ℕ} (h : b ≤ B)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t b)
    (e : UnrestrictedJointEvent n Δ D t b s)
    (hw : ∀ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g)
      (t g) b (s g) (e g) ≠ 0) :
    productStateCapEmbed h (unrestrictedJointEventTarget n Δ D t b s e) =
      unrestrictedJointEventTarget n Δ D t B (productStateCapEmbed h s)
        (unrestrictedJointEventCapEquiv n Δ D t h s e) := by
  funext g
  exact unrestrictedBoundedEventTarget_cap_of_weight_ne_zero (n g) (Δ g) (D g) (μ g)
    ρ (V g) (t g) h (s g) (e g) (hw g)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Type*}
  (n : ∀ g, P g → ℕ)
  (Δ D : G → ℤ)
  (μ : ∀ g, P g → ℝ)
  (ρ : ℝ)
  (V : G → ℝ)
  (t : G → ℕ)
  {b B : ℕ}
  (h : b ≤ B)
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t b)
include G sharedInstance1 P n Δ D μ ρ V t b B h s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedJointEventTarget_cap_of_weight_ne_zero
    (e : UnrestrictedJointEvent n Δ D t b s)
    (hw : unrestrictedJointCutoffEventWeight n Δ D μ ρ V t b s e ≠ 0) :
    productStateCapEmbed h (unrestrictedJointEventTarget n Δ D t b s e) =
      unrestrictedJointEventTarget n Δ D t B (productStateCapEmbed h s)
        (unrestrictedJointEventCapEquiv n Δ D t h s e) := by
  apply unrestrictedJointEventTarget_cap_of_local_weights n Δ D μ ρ V t h s e
  have hp : (∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g)
      (t g) b (s g) (e g)) ≠ 0 := by
    intro hz
    exact hw (by simp only [unrestrictedJointCutoffEventWeight, hz, ite_self])
  intro g
  exact (prod_ne_zero_iff.mp hp) g (mem_univ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedJointCutoffEventWeight_cap
    (hs : productTotalMemory s ≤ b) (e : UnrestrictedJointEvent n Δ D t b s) :
    unrestrictedJointCutoffEventWeight n Δ D μ ρ V t b s e =
      if productTotalMemory (unrestrictedJointEventTarget n Δ D t B (productStateCapEmbed h s)
          (unrestrictedJointEventCapEquiv n Δ D t h s e)) ≤ b
      then unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B (productStateCapEmbed h s)
        (unrestrictedJointEventCapEquiv n Δ D t h s e)
      else 0 := by
  have hsB : productTotalMemory (productStateCapEmbed h s) ≤ B := hs.trans h
  by_cases ht : productTotalMemory (unrestrictedJointEventTarget n Δ D t B (productStateCapEmbed h s)
      (unrestrictedJointEventCapEquiv n Δ D t h s e)) ≤ b
  · rw [if_pos ht]
    have hw (g : G) :
        unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) b (s g) (e g) =
        unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B
          (boundedStateCapEmbed h (s g)) (unrestrictedBoundedEventCapEquiv (n g) (Δ g) (D g) (t g) h (s g) (e g)) := by
      rw [unrestrictedBoundedEventWeight_cap (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) h (s g) (e g)]
      apply if_pos
      apply le_trans _ ht
      exact single_le_sum
        (f := fun j => (unrestrictedJointEventTarget n Δ D t B (productStateCapEmbed h s)
          (unrestrictedJointEventCapEquiv n Δ D t h s e) j).2.1.val)
        (fun _ _ => Nat.zero_le _) (mem_univ g)
    have hp := prod_congr (s₁ := (univ : Finset G)) rfl (fun g _ => hw g)
    by_cases hz : (∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g)
        (t g) b (s g) (e g)) = 0
    · have hzB : (∏ g, unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g)
          (t g) B (productStateCapEmbed h s g)
          (unrestrictedJointEventCapEquiv n Δ D t h s e g)) = 0 := hp.symm.trans hz
      simp only [unrestrictedJointCutoffEventWeight, hz, hzB, ite_self]
    · have htarget := unrestrictedJointEventTarget_cap_of_local_weights n Δ D μ ρ V t h s e
        (fun g => (prod_ne_zero_iff.mp hz) g (mem_univ g))
      have hsmall : productTotalMemory (unrestrictedJointEventTarget n Δ D t b s e) ≤ b := by
        have he := congrArg productTotalMemory htarget
        exact he.trans_le ht
      have htB := ht.trans h
      simp only [unrestrictedJointCutoffEventWeight, hs, hsB, hsmall, htB, and_self, if_true]
      exact hp
  · rw [if_neg ht]
    by_contra hw
    have he := unrestrictedJointEventTarget_cap_of_weight_ne_zero n Δ D μ ρ V t h s e hw
    have hsmall : productTotalMemory (unrestrictedJointEventTarget n Δ D t b s e) ≤ b := by
      by_contra hn
      exact hw (by simp only [unrestrictedJointCutoffEventWeight, hn, and_false, if_false])
    apply ht
    rw [← he, productStateCapEmbed_totalMemory]
    exact hsmall
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev finiteNonzeroEventFintype {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) [∀ k x, Fintype (E k x)]
    (w : ∀ k x, E k x → ℝ) (k : K) (x : X) : Fintype (FiniteNonzeroEvent E w k x) :=
  inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_nonzero_path_forget_injective {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (x : X) : Function.Injective (finiteNonzeroPathForget E t w ks x) := by
  intro p q hpq
  apply (finiteNonzeroPathEquiv E t w ks x).injective
  exact Subtype.ext hpq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_action_nonzero {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) [∀ k x, Fintype (E k x)]
    (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (phase : ∀ x, FiniteEventPath E t ks x → ℂ)
    (f : X → ℂ) (x : X) :
    let _ : ∀ k x, Fintype (FiniteNonzeroEvent E w k x) := finiteNonzeroEventFintype E w
    finiteEventPathAction E t w ks phase f x =
      finiteEventPathAction (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w)
        (fun k x a => w k x a.val) ks
        (fun x p => phase x (finiteNonzeroPathForget E t w ks x p)) f x := by
  let _ : ∀ k x, Fintype (FiniteNonzeroEvent E w k x) := finiteNonzeroEventFintype E w
  let _ := finiteEventPathFintype E t ks x
  let _ := finiteEventPathFintype (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x
  have h := Fintype.sum_of_injective (finiteNonzeroPathForget E t w ks x)
    (finite_nonzero_path_forget_injective E t w ks x)
    (fun p => (finiteEventPathWeight (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w)
      (fun k x a => w k x a.val) ks x p : ℂ) *
      phase x (finiteNonzeroPathForget E t w ks x p) *
      f (finiteEventPathTerminal (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x p))
    (fun p => (finiteEventPathWeight E t w ks x p : ℂ) * phase x p *
      f (finiteEventPathTerminal E t ks x p))
    (by
      intro p hp
      have hw : finiteEventPathWeight E t w ks x p = 0 := by
        by_contra hne
        exact hp ⟨finiteNonzeroPathLift E t w ks x p hne,
          finite_nonzero_path_forget_lift E t w ks x p hne⟩
      simp only [hw, Complex.ofReal_zero, zero_mul])
    (by
      intro p
      rw [finite_nonzero_path_weight, finite_nonzero_path_terminal])
  exact h.symm
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev finiteSelectedEventFintype {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) [∀ k x, Fintype (E k x)]
    (Q : ∀ k x, E k x → Prop) (k : K) (x : X) : Fintype (FiniteSelectedEvent E Q k x) :=
  inferInstance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_selected_path_forget_injective {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop)
    (ks : List K) (x : X) : Function.Injective (finiteSelectedPathForget E t Q ks x) := by
  intro p q hpq
  apply (finiteSelectedPathEquiv E t Q ks x).injective
  exact Subtype.ext hpq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_action_selected {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) [∀ k x, Fintype (E k x)]
    (t : ∀ k x, E k x → X) (Q : ∀ k x, E k x → Prop)
    (w : ∀ k x, E k x → ℝ) (ks : List K) (phase : ∀ x, FiniteEventPath E t ks x → ℂ)
    (f : X → ℂ) (x : X) :
    let _ : ∀ k x, Fintype (FiniteSelectedEvent E Q k x) := finiteSelectedEventFintype E Q
    finiteEventPathAction E t w ks
        (fun x p => if FiniteEventPathSelected E t Q ks x p then phase x p else 0) f x =
      finiteEventPathAction (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q)
        (fun k x a => w k x a.val) ks
        (fun x p => phase x (finiteSelectedPathForget E t Q ks x p)) f x := by
  let _ : ∀ k x, Fintype (FiniteSelectedEvent E Q k x) := finiteSelectedEventFintype E Q
  let _ := finiteEventPathFintype E t ks x
  let _ := finiteEventPathFintype (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x
  have h := Fintype.sum_of_injective (finiteSelectedPathForget E t Q ks x)
    (finite_selected_path_forget_injective E t Q ks x)
    (fun p => (finiteEventPathWeight (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q)
      (fun k x a => w k x a.val) ks x p : ℂ) *
      phase x (finiteSelectedPathForget E t Q ks x p) *
      f (finiteEventPathTerminal (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x p))
    (fun p => (finiteEventPathWeight E t w ks x p : ℂ) *
      (if FiniteEventPathSelected E t Q ks x p then phase x p else 0) *
      f (finiteEventPathTerminal E t ks x p))
    (by
      intro p hp
      have hn : ¬ FiniteEventPathSelected E t Q ks x p := by
        intro hsel
        exact hp ⟨finiteSelectedPathLift E t Q ks x p hsel,
          finite_selected_path_forget_lift E t Q ks x p hsel⟩
      simp only [if_neg hn, mul_zero, zero_mul])
    (by
      intro p
      rw [if_pos (finite_selected_path_selected E t Q ks x p),
        finite_selected_path_weight, finite_selected_path_terminal])
  exact h.symm
end Bounty
end
section
open Filter
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_arbitrary_test_comparison
    (hZ : PrimitiveZeroFreeHalfPlane) (c κ s z v B : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hz : 0 ≤ z) (hB : 0 ≤ B) :
    let A := B + 2 * (s + 1)
    let q := 2 * κ + (s + 1) + 2 * A + 3
    let w := 4 * q + max z q + A + 2
    let x := (s + w + 2) + 2 * A + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    L ^ (-v) ≤ V i → L ^ (-v) ≤ W j →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    Real.exp (L ^ c) ≤ a → 0 ≤ b → Real.exp (L ^ c) ≤ a' → 0 ≤ b' →
    (∀ t : (∀ k, P k), Real.log (∏ k, (t k).val : ℕ) ≤ L ^ s) →
    (∀ t : (∀ k, R k), Real.log (∏ k, (t k).val : ℕ) ≤ L ^ s) →
    (∀ m : ℕ, (∑ t ∈ Finset.univ.filter (fun t : (∀ k, P k) => (∏ k, (t k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) t) ≤ L ^ κ / (m : ℝ)) →
    (∀ m : ℕ, (∑ t ∈ Finset.univ.filter (fun t : (∀ k, R k) => (∏ k, (t k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) t) ≤ L ^ κ / (m : ℝ)) →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    ∀ α ζ : ℝ, |ζ| ≤ L ^ z →
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (t : ∀ k, P k) (r : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (t k).val : ℕ) : ℝ) * (∏ k, (r k).val : ℕ)) +
        2 * Real.pi * (α * (((∏ k, (t k).val : ℕ) : ℝ) * (∏ k, (r k).val : ℕ))) : ℝ))
    ‖∑ t, ∑ r, ((μ t * ν r : ℝ) : ℂ) *
      ((phase t r - finiteTwoKernelAverage μ ν KA KB t r phase) * f t * g r)‖ ≤
      L ^ (-B) * Real.sqrt ((∑ t, μ t * ‖f t‖ ^ 2) * ∑ r, ν r * ‖g r‖ ^ 2) := by
  intro A q w x
  let n := s + w + 2
  let d := q + A + 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hw : 1 ≤ w := by
    have hmax : 0 ≤ max z q := hz.trans (le_max_left _ _)
    dsimp only [w]
    linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨CM, CE, hCM, hCE, hbound⟩ := prime_all_frequency_dyadic_pairing.{u} hZ
  filter_upwards [eventually_ge_atTop (512 : ℝ),
    eventually_prime_kernel_error_and_energy_small c CM q v x d hc hCM hd,
    eventually_prime_kernel_error_and_energy_small c CE q v x d hc hCE hd,
    eventually_prime_band_product_scale.{u} hc q] with L hL hM hE hprod
  intro Q h ξ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR hVi hWj
    a b a' b' hPi hRj ha hb ha' hb' hmaxP hmaxR hμatom hνatom f g α ζ hζ
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let π := fun t : ∀ k, P k => (∏ k, (t k).val : ℕ)
  let τ := fun t : ∀ k, R k => (∏ k, (t k).val : ℕ)
  let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
  let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
  let phase := fun (t : ∀ k, P k) (r : ∀ k, R k) => Complex.exp (Complex.I *
    (ζ * Real.log ((π t : ℝ) * τ r) + 2 * Real.pi * (α * ((π t : ℝ) * τ r)) : ℝ))
  let K := fun t r => phase t r - finiteTwoKernelAverage μ ν KA KB t r phase
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hQ : 0 < Q := Nat.floor_pos.mpr (Real.one_le_rpow hL1 hq)
  have hQb : (Q : ℝ) ≤ L ^ q := Nat.floor_le (Real.rpow_pos_of_pos hL0 q).le
  have hh : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hL0 _
  have hh2 : h ≤ Real.log 2 := polynomial_width_le_log_two (by linarith) hw
  have ha2 : 2 ≤ a := by
    have he : 2 ≤ Real.exp (L ^ c) := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL1 hc.le)
    exact he.trans ha
  have ha2' : 2 ≤ a' := by
    have he : 2 ≤ Real.exp (L ^ c) := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL1 hc.le)
    exact he.trans ha'
  have hμ (t : ∀ k, P k) : 0 ≤ μ t :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (t k))
  have hν (t : ∀ k, R k) : 0 ≤ ν t :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (t k))
  have hπ (t : ∀ k, P k) : 0 < π t :=
    Finset.prod_pos (fun k _ => (hP k (t k).val (t k).property).1.pos)
  have hτ (t : ∀ k, R k) : 0 < τ t :=
    Finset.prod_pos (fun k _ => (hR k (t k).val (t k).property).1.pos)
  have hlogP (t : ∀ k, P k) : 0 ≤ Real.log (π t) ∧ Real.log (π t) ≤ L ^ s :=
    ⟨Real.log_nonneg (by exact_mod_cast hπ t), hmaxP t⟩
  have hlogR (t : ∀ k, R k) : 0 ≤ Real.log (τ t) ∧ Real.log (τ t) ≤ L ^ s :=
    ⟨Real.log_nonneg (by exact_mod_cast hτ t), hmaxR t⟩
  have hcells := two_upper_log_cell_cards_polynomial
    (fun t => Real.log (π t)) (fun t => Real.log (τ t)) (by linarith : 4 ≤ L) hs
    (show 0 ≤ w by linarith) hlogP hlogR
  have hminP := hprod P i (fun k p hp => (hP k p hp).1.pos) a b hPi ha hb
  have hminR := hprod R j (fun k p hp => (hR k p hp).1.pos) a' b' hRj ha' hb'
  have hMP := (hM Q (V i) ξ a hQ hQb hVi le_rfl ha).1
  have hMR := (hM Q (W j) ξ a' hQ hQb hWj le_rfl ha').1
  have hEP := (hE Q (V i) ξ a hQ hQb hVi le_rfl ha).2
  have hER := (hE Q (W j) ξ a' hQ hQb hWj le_rfl ha').2
  change ‖∑ t, ∑ r, ((μ t * ν r : ℝ) : ℂ) * (K t r * f t * g r)‖ ≤ _
  rw [finite_weighted_pairing_reorder]
  apply finite_dyadic_pairing_polynomial_bound π τ μ ν hμ hν f g K hL0
    (finite_dyadic_card_polynomial π hπ (by linarith) hs hmaxP)
    (finite_dyadic_card_polynomial τ hτ (by linarith) hs hmaxR)
  intro k _ l _
  by_cases hfk : ∃ t, finiteDyadicTest π k f t ≠ 0
  · by_cases hgl : ∃ r, finiteDyadicTest τ l g r ≠ 0
    · have hU := finite_dyadic_endpoint_scales π f hπ (fun t _ => hminP t) hmaxP hfk
      have hT := finite_dyadic_endpoint_scales τ g hτ (fun t _ => hminR t) hmaxR hgl
      have hlog := dyadic_log_product_polynomial
        (show (0 : ℝ) < (2 ^ k : ℕ) by positivity)
        (show (0 : ℝ) < (2 ^ l : ℕ) by positivity) (by linarith : 2 ≤ L) hU.2 hT.2
      have hp := hbound L q κ (s + 1) n x w z d A hL hq (by positivity) hd
        (by dsimp only [q]; linarith) (by dsimp only [x, n]; linarith)
        (by dsimp only [w]; linarith) (by dsimp only [d]; linarith) Q rfl hQ
        P V i R W j hV hW hP hR hVP hWR a b a' b' hPi hRj ha2 hb ha2' hb'
        h ξ hh hh2 hξ le_rfl le_rfl hEP hER hMP hMR hcells (2 ^ k) (2 ^ l) hU.1 hT.1 hlog
        (finiteDyadicTest π k f) (finiteDyadicTest τ l g)
        (finite_dyadic_test_range π f (fun t _ => hπ t) k)
        (finite_dyadic_test_range τ g (fun r _ => hτ r) l)
        (L ^ κ) (L ^ κ) (by positivity) (by positivity) le_rfl le_rfl hμatom hνatom α ζ hζ
      have he : -B - (s + 1) - (s + 1) = -A := by dsimp only [A]; ring
      rw [he, ← finite_weighted_pairing_reorder]
      exact hp
    · have hg0 : ∀ r, finiteDyadicTest τ l g r = 0 := by
        intro r
        by_contra hn
        exact hgl ⟨r, hn⟩
      simp [hg0]
  · have hf0 : ∀ t, finiteDyadicTest π k f t = 0 := by
      intro t
      by_contra hn
      exact hfk ⟨t, hn⟩
    simp [hf0]
end Bounty
end
section
namespace Bounty
section Schedule
variable {K X O : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (phase : ∀ k x, E k x → ℂ)
  (tag : ℕ → K) (observe : ∀ i x, E (tag i) x → O)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteRecordedSchedulePhase (steps : ℕ) (initial : X → List O)
    (F : List O → X → ℂ) (x : X)
    (p : FiniteEventPath E target ((List.range steps).map tag) x) : ℂ :=
  finiteRecordedPathPhase (fun i => E (tag i)) (fun i => target (tag i))
    (fun i => phase (tag i)) observe (List.range steps) initial F x
    ((finiteEventPathMapEquiv E target tag (List.range steps) x).symm p)
variable [∀ k x, Fintype (E k x)] (weight : ∀ k x, E k x → ℝ)
end Schedule
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {K X O : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (observe : ∀ k x, E k x → O)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_observations_forall₂ (test : K → O → Prop)
    (ks : List K) (x : X) (p : FiniteEventPath E target ks x) :
    List.Forall₂ test ks (finiteEventPathObservations E target observe ks x p) ↔
      finiteEventPathAllowed E target (fun k x e => test k (observe k x e)) ks x p := by
  induction ks generalizing x with
  | nil => simp [finiteEventPathObservations, finiteEventPathAllowed]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    simpa only [finiteEventPathObservations, List.forall₂_cons, finiteEventPathAllowed] using
      and_congr Iff.rfl (ih (target k x e) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit observe in
theorem finite_event_local_phase_filter (phase : ∀ k x, E k x → ℂ)
    (allowed : ∀ k x, E k x → Prop) (ks : List K) (x : X)
    (p : FiniteEventPath E target ks x) :
    finiteEventLocalPhase E target (fun k x e => if allowed k x e then phase k x e else 0) ks x p =
      if finiteEventPathAllowed E target allowed ks x p then finiteEventLocalPhase E target phase ks x p else 0 := by
  induction ks generalizing x with
  | nil => simp [finiteEventLocalPhase, finiteEventPathAllowed]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    simp only [finiteEventLocalPhase, finiteEventPathAllowed, ih]
    split_ifs <;> simp_all
variable [∀ k x, Fintype (E k x)]
end
end Bounty
end
section
namespace Bounty
open OAI.Ostmann
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_smoothed_estimate_right_of (b σ : ℝ) (hb : 7 / 8 ≤ b)
    (hbσ : b < σ) (hσ1 : σ < 1) (hZ : PrimitiveZeroFreeRightOf b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖smoothedTwistedPsi χ.character x‖ ≤
        C * x ^ σ * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨D, hD, hbound⟩ := character_riesz_bound_right_of b σ hb hbσ hσ1 hZ
  refine ⟨12 * D, by positivity, ?_⟩
  intro χ x hx
  rw [smoothedTwistedPsi_eq_riesz χ (by linarith)]
  have hl := riesz_conductor_log_bound (q := (χ.modulus : ℝ))
    (by exact_mod_cast χ.positive) hx
  calc
    _ ≤ D * x ^ σ * (1 + Real.log (24 * (χ.modulus : ℝ) * (x ^ 2 + 2))) :=
      hbound χ x hx
    _ ≤ D * x ^ σ * (12 * Real.log ((χ.modulus : ℝ) * x)) := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedPsi_power_saving_right_of (b : ℝ) (hb : 7 / 8 ≤ b)
    (hb1 : b < 1) (hZ : PrimitiveZeroFreeRightOf b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖twistedPsi χ.character x‖ ≤
        C * x ^ ((3 + b) / 4) * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨C, hC, hbound⟩ := primitive_smoothed_estimate_right_of b ((1 + b) / 2)
    hb (by linarith) (by linarith) hZ
  refine ⟨28 * C + 6, by positivity, ?_⟩
  intro χ x hx
  have heq : (1 + (1 + b) / 2) / 2 = (3 + b) / 4 := by ring
  have h := twistedPsi_bound_of_smoothed_exponent (θ := (1 + b) / 2)
    (by linarith) (by linarith) χ.character χ.positive hC (hbound χ) hx
  simpa only [heq] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedPsi_power_saving_23_24
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : PrimitiveComplexCharacter) (x : ℝ), 2 ≤ x →
      ‖twistedPsi χ.character x‖ ≤
        C * x ^ ((95 : ℝ) / 96) * Real.log ((χ.modulus : ℝ) * x) := by
  have h := primitive_twistedPsi_power_saving_right_of (23 / 24)
    (by norm_num) (by norm_num) hZ
  norm_num only at h ⊢
  exact h
end Bounty
end
section
open Finset
open scoped BigOperators Classical
namespace Bounty
variable {I : Type*} {X : I → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_nonempty_of_mass_one [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1) : Nonempty (∀ i, X i) := by
  have hx (i : I) : Nonempty (X i) := by
    by_contra h
    letI : IsEmpty (X i) := not_nonempty_iff.mp h
    have hm := hmass i
    simp [Fintype.sum_empty] at hm
  exact ⟨fun i => Classical.choice (hx i)⟩
variable [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_function_factors_shared_b {Y : Type*} (shared A B tail : Finset I)
    (hsA : Disjoint shared A) (hsB : Disjoint shared B) (hsT : Disjoint shared tail)
    (hAB : Disjoint A B) (hAT : Disjoint A tail) (hBT : Disjoint B tail)
    (hcover : shared ∪ A ∪ B ∪ tail = univ)
    (f : (∀ i, X i) → Y) (x0 : ∀ i, X i)
    (hf : ∀ i ∈ A ∪ tail, ∀ x v, f (Function.update x i v) = f x) :
    ∃ F : (∀ i : shared, X i.1) → (∀ i : B, X i.1) → Y,
      ∀ x, f x = F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict B x) := by
  let E := finiteFourPartitionEquiv (X := X) shared A B tail hsA hsB hsT hAB hAT hBT hcover
  refine ⟨fun s b => f (E.symm (s, finiteCoordinateRestrict A x0, b,
    finiteCoordinateRestrict tail x0)), ?_⟩
  intro x
  apply finite_function_eq_of_coordinate_invariance (shared ∪ B) f
  · intro i hi y v
    have hall : i ∈ shared ∪ A ∪ B ∪ tail := by rw [hcover]; exact mem_univ i
    have hsi : i ∉ shared := fun hs => hi (mem_union_left B hs)
    have hbi : i ∉ B := fun hb => hi (mem_union_right shared hb)
    have hait : i ∈ A ∪ tail := by simpa [hsi, hbi] using hall
    exact hf i hait y v
  · intro i hi
    have he := E.apply_symm_apply (finiteCoordinateRestrict shared x,
      finiteCoordinateRestrict A x0, finiteCoordinateRestrict B x, finiteCoordinateRestrict tail x0)
    rcases mem_union.mp hi with hs | hb
    · exact (congrFun (congrArg Prod.fst he) ⟨i, hs⟩).symm
    · exact (congrFun (congrArg (fun q => q.2.2.1) he) ⟨i, hb⟩).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_function_factors_shared_a {Y : Type*} (shared A B tail : Finset I)
    (hsA : Disjoint shared A) (hsB : Disjoint shared B) (hsT : Disjoint shared tail)
    (hAB : Disjoint A B) (hAT : Disjoint A tail) (hBT : Disjoint B tail)
    (hcover : shared ∪ A ∪ B ∪ tail = univ)
    (f : (∀ i, X i) → Y) (x0 : ∀ i, X i)
    (hf : ∀ i ∈ B ∪ tail, ∀ x v, f (Function.update x i v) = f x) :
    ∃ F : (∀ i : shared, X i.1) → (∀ i : A, X i.1) → Y,
      ∀ x, f x = F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict A x) := by
  let E := finiteFourPartitionEquiv (X := X) shared A B tail hsA hsB hsT hAB hAT hBT hcover
  refine ⟨fun s a => f (E.symm (s, a, finiteCoordinateRestrict B x0,
    finiteCoordinateRestrict tail x0)), ?_⟩
  intro x
  apply finite_function_eq_of_coordinate_invariance (shared ∪ A) f
  · intro i hi y v
    have hall : i ∈ shared ∪ A ∪ B ∪ tail := by rw [hcover]; exact mem_univ i
    have hsi : i ∉ shared := fun hs => hi (mem_union_left A hs)
    have hai : i ∉ A := fun ha => hi (mem_union_right shared ha)
    have hbit : i ∈ B ∪ tail := by simpa [hsi, hai] using hall
    exact hf i hbit y v
  · intro i hi
    have he := E.apply_symm_apply (finiteCoordinateRestrict shared x,
      finiteCoordinateRestrict A x, finiteCoordinateRestrict B x0, finiteCoordinateRestrict tail x0)
    rcases mem_union.mp hi with hs | ha
    · exact (congrFun (congrArg Prod.fst he) ⟨i, hs⟩).symm
    · exact (congrFun (congrArg (fun q => q.2.1) he) ⟨i, ha⟩).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_component_factors_shared_b [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1)
    (shared A B tail : Finset I)
    (hsA : Disjoint shared A) (hsB : Disjoint shared B) (hsT : Disjoint shared tail)
    (hAB : Disjoint A B) (hAT : Disjoint A tail) (hBT : Disjoint B tail)
    (hcover : shared ∪ A ∪ B ∪ tail = univ)
    (U S0 : Finset I) (hA : A ⊆ U \ S0) (f : (∀ i, X i) → ℂ) :
    ∃ F : (∀ i : shared, X i.1) → (∀ i : B, X i.1) → ℂ,
      ∀ x, finiteCoordinateComponent μ S0 U.toList
        (finiteCoordinateComponent μ ∅ tail.toList f) x =
          F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict B x) := by
  obtain ⟨x0⟩ := finite_product_nonempty_of_mass_one μ hmass
  apply finite_four_function_factors_shared_b shared A B tail hsA hsB hsT hAB hAT hBT hcover
    (finiteCoordinateComponent μ S0 U.toList (finiteCoordinateComponent μ ∅ tail.toList f)) x0
  intro i hi x v
  rcases mem_union.mp hi with hiA | hiT
  · exact finite_component_missing_invariant μ hmass U S0 i (hA hiA)
      (finiteCoordinateComponent μ ∅ tail.toList f) x v
  · exact finite_component_tail_invariant μ hmass U S0 tail i hiT f x v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_component_factors_shared_a [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1)
    (shared A B tail : Finset I)
    (hsA : Disjoint shared A) (hsB : Disjoint shared B) (hsT : Disjoint shared tail)
    (hAB : Disjoint A B) (hAT : Disjoint A tail) (hBT : Disjoint B tail)
    (hcover : shared ∪ A ∪ B ∪ tail = univ)
    (V T0 : Finset I) (hB : B ⊆ V \ T0) (f : (∀ i, X i) → ℂ) :
    ∃ F : (∀ i : shared, X i.1) → (∀ i : A, X i.1) → ℂ,
      ∀ x, finiteCoordinateComponent μ T0 V.toList
        (finiteCoordinateComponent μ ∅ tail.toList f) x =
          F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict A x) := by
  obtain ⟨x0⟩ := finite_product_nonempty_of_mass_one μ hmass
  apply finite_four_function_factors_shared_a shared A B tail hsA hsB hsT hAB hAT hBT hcover
    (finiteCoordinateComponent μ T0 V.toList (finiteCoordinateComponent μ ∅ tail.toList f)) x0
  intro i hi x v
  rcases mem_union.mp hi with hiB | hiT
  · exact finite_component_missing_invariant μ hmass V T0 i (hB hiB)
      (finiteCoordinateComponent μ ∅ tail.toList f) x v
  · exact finite_component_tail_invariant μ hmass V T0 tail i hiT f x v
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_source_energy {C A B : Type*} [Fintype C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (hμ : ∑ a, μ a = 1) (F : C → B → ℂ) :
    finiteWeightedEnergy (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
      (fun x => F x.1 x.2.2) = ∑ c, ρ c * finiteWeightedEnergy ν (F c) := by
  simp only [finiteWeightedEnergy, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b _
  calc
    _ = (∑ a, μ a) * (ρ c * (ν b * ‖F c b‖ ^ 2)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [hμ, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_target_energy {C A B : Type*} [Fintype C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (hν : ∑ b, ν b = 1) (G : C → A → ℂ) :
    finiteWeightedEnergy (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
      (fun x => G x.1 x.2.1) = ∑ c, ρ c * finiteWeightedEnergy μ (G c) := by
  simp only [finiteWeightedEnergy, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∑ b, ν b) * (ρ c * (μ a * ‖G c a‖ ^ 2)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [hν, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_pairing_error_identity {C A B : Type*} [Fintype C] [DecidableEq C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ b, ν b = 1)
    (KA : A → A → ℂ) (KB : B → B → ℂ) (phase : C → A → B → ℂ)
    (F : C → B → ℂ) (G : C → A → ℂ) :
    cleanRawPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (fun x => phase x.1 x.2.1 x.2.2) (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1) -
      cleanKernelPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (finiteThreeWayKernel μ ν (fun c a b => finiteTwoKernelAverage μ ν KA KB a b (phase c)))
        (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1) =
      ∑ c, (ρ c : ℂ) * finiteTwoKernelPairingError μ ν KA KB (phase c) (G c)
        (fun b => (starRingEnd ℂ) (F c b)) := by
  rw [finite_three_way_raw_pairing, finite_three_way_kernel_pairing ρ μ ν hμ hν,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [← mul_sub]
  congr 1
  rw [← sum_sub_distrib]
  unfold finiteTwoKernelPairingError
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_three_way_pairing_error_le {C A B : Type*} [Fintype C] [DecidableEq C]
    [Fintype A] [Fintype B] (ρ : C → ℝ) (μ : A → ℝ) (ν : B → ℝ)
    (hρ : ∀ c, 0 ≤ ρ c) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    (hmμ : ∑ a, μ a = 1) (hmν : ∑ b, ν b = 1)
    (KA : A → A → ℂ) (KB : B → B → ℂ) (phase : C → A → B → ℂ)
    (F : C → B → ℂ) (G : C → A → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ c, ‖finiteTwoKernelPairingError μ ν KA KB (phase c) (G c)
        (fun b => (starRingEnd ℂ) (F c b))‖ ≤
      ε * Real.sqrt (finiteWeightedEnergy μ (G c)) * Real.sqrt (finiteWeightedEnergy ν (F c))) :
    ‖cleanRawPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (fun x => phase x.1 x.2.1 x.2.2) (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1) -
      cleanKernelPairing (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (finiteThreeWayKernel μ ν (fun c a b => finiteTwoKernelAverage μ ν KA KB a b (phase c)))
        (fun x => F x.1 x.2.2) (fun x => G x.1 x.2.1)‖ ≤
      ε * Real.sqrt (finiteWeightedEnergy (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (fun x => F x.1 x.2.2)) *
      Real.sqrt (finiteWeightedEnergy (fun x : C × A × B => ρ x.1 * μ x.2.1 * ν x.2.2)
        (fun x => G x.1 x.2.1)) := by
  rw [finite_three_way_pairing_error_identity ρ μ ν hmμ hmν,
    finite_three_way_source_energy ρ μ ν hmμ, finite_three_way_target_energy ρ μ ν hmν]
  have hb := finite_shared_two_kernel_error_bound ρ μ ν hρ hμ hν KA KB phase G
    (fun c b => (starRingEnd ℂ) (F c b)) ε hε (by simpa only [finiteWeightedEnergy, Complex.norm_conj] using herr)
  simpa only [finiteWeightedEnergy, Complex.norm_conj, mul_assoc, mul_comm, mul_left_comm] using hb
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_four_partition_compl_shared {I : Type*} [Fintype I] [DecidableEq I]
    (S A B T : Finset I) (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hcover : S ∪ A ∪ B ∪ T = univ) : Sᶜ = A ∪ B ∪ T := by
  ext i
  constructor
  · intro hi
    have hc : i ∈ S ∪ A ∪ B ∪ T := by rw [hcover]; exact mem_univ i
    simpa only [mem_union, mem_compl.mp hi, false_or] using hc
  · intro hi
    apply mem_compl.mpr
    intro hs
    rcases mem_union.mp hi with hab | ht
    · rcases mem_union.mp hab with ha | hb
      · exact disjoint_left.mp hSA hs ha
      · exact disjoint_left.mp hSB hs hb
    · exact disjoint_left.mp hST hs ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fresh_mass_four_partition {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ) (x : ∀ i, X i) :
    finiteFreshMass μ S x =
      finiteProductWeight (fun i : A => μ i.1) (finiteCoordinateRestrict A x) *
      finiteProductWeight (fun i : B => μ i.1) (finiteCoordinateRestrict B x) *
      finiteProductWeight (fun i : T => μ i.1) (finiteCoordinateRestrict T x) := by
  unfold finiteFreshMass finiteProductWeight finiteCoordinateRestrict
  rw [finite_four_partition_compl_shared S A B T hSA hSB hST hcover,
    prod_union (disjoint_union_left.mpr ⟨hAT, hBT⟩), prod_union hAB]
  rw [prod_coe_sort A (fun i => μ i (x i)), prod_coe_sort B (fun i => μ i (x i)),
    prod_coe_sort T (fun i => μ i (x i))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_compatible_iff_restrict {I : Type*} {X : I → Type*}
    (S : Finset I) (x y : ∀ i, X i) :
    finiteSharedCompatible S x y ↔ finiteCoordinateRestrict S x = finiteCoordinateRestrict S y := by
  constructor
  · intro h
    funext i
    exact h i.val i.property
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_kernel_four_fill {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (S A B T : Finset I)
    (hSA : Disjoint S A) (hSB : Disjoint S B) (hST : Disjoint S T)
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hcover : S ∪ A ∪ B ∪ T = univ)
    (H : (∀ i : S, X i.1) → (∀ i : A, X i.1) → (∀ i : B, X i.1) → ℂ)
    (s s' : ∀ i : S, X i.1) (a a' : ∀ i : A, X i.1)
    (b b' : ∀ i : B, X i.1) (t t' : ∀ i : T, X i.1) :
    finiteAsymmetricKernel μ S A B H
      (finiteFourPartitionFill S A B T hcover s a b t)
      (finiteFourPartitionFill S A B T hcover s' a' b' t') =
    finiteThreeWayKernel (finiteProductWeight (fun i : A => μ i.1))
      (fun bt => finiteProductWeight (fun i : B => μ i.1) bt.1 *
        finiteProductWeight (fun i : T => μ i.1) bt.2)
      (fun s a bt => H s a bt.1) (s, a, b, t) (s', a', b', t') := by
  unfold finiteAsymmetricKernel finiteThreeWayKernel
  rw [finite_shared_compatible_iff_restrict, finite_four_partition_fill_s, finite_four_partition_fill_s]
  split_ifs
  · rw [finite_fresh_mass_four_partition μ S A B T hSA hSB hST hAB hAT hBT hcover]
    simp only [finite_four_partition_fill_a S A B T hcover hSA,
      finite_four_partition_fill_b S A B T hcover hSB hAB,
      finite_four_partition_fill_t S A B T hcover hST hAT hBT, mul_assoc]
  · rfl
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughLogarithmicCellMainTerm (L S Y : ℝ) : ℝ :=
  (Real.exp (L^(-S)) * Y - Y) *
    (∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1 - 1 / (p : ℝ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_logarithmic_cell_count {a : ℝ} (ha : 0 < a) (S B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a * L) ≤ Y →
      |((roughBand Y (Real.exp (L^(-S)) * Y) (Real.exp (Real.sqrt L))).card : ℝ) -
          roughLogarithmicCellMainTerm L S Y| ≤
        roughLogarithmicCellMainTerm L S Y * L^(-B) := by
  obtain ⟨K, hK, hcount⟩ := exists_real_rough_integer_interval_count
  let C : ℝ := 4 * primeEulerProductUpperConstant
  have hC : 0 < C := mul_pos (by norm_num) primeEulerProductUpperConstant_pos
  have hKC : 0 ≤ K * (C + 1) := by positivity
  filter_upwards [eventually_rough_cell_sieve_parameters ha,
    eventually_rough_cell_error_profile_le ha hKC S B,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 2)]
    with L hpar hprofile hL hlog
  intro Y hY
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  let M := roughLogarithmicCellMainTerm L S Y
  let E := Real.exp (-L^(1/8 : ℝ))
  let T := L^(S + 1) * Real.exp (-(a/2)*L)
  have hMlo : Y / (C * L^(S + 1)) ≤ M :=
    rough_logarithmic_cell_main_term_lower hL hlog hY0.le S
  have hden : 0 < C * L^(S + 1) := by positivity
  have hM0 : 0 ≤ M := (div_pos hY0 hden).le.trans hMlo
  have hMexp : Real.exp (a*L) / (C * L^(S + 1)) ≤ M :=
    (div_le_div_of_nonneg_right hY hden.le).trans hMlo
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hlevel :
      (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ) + 2) ≤ M * (C*T) := by
    apply hpar.2.2.2.1.trans
    have hm := mul_le_mul_of_nonneg_right hMexp (mul_nonneg hC.le hT0)
    have hid : (Real.exp (a*L) / (C * L^(S + 1))) * (C*T) =
        Real.exp ((a/2)*L) := by
      dsimp [T]
      calc
        _ = Real.exp (a*L) * Real.exp (-(a/2)*L) := by field_simp
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rwa [hid] at hm
  have hlength : Y ≤ Real.exp (L^(-S)) * Y := by
    have h := logarithmic_cell_length_lower (L := L) hY0.le S
    have hp : 0 ≤ Y * L^(-S) := by positivity
    linarith
  have hbase := hcount hY0.le hlength hpar.2.2.1 hpar.1 hpar.2.1
  change |((roughBand Y (Real.exp (L^(-S)) * Y) (Real.exp (Real.sqrt L))).card : ℝ) - M| ≤
    K * (M * Real.exp (-(roughCellSieveOrder L : ℝ)) +
      (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ) + 2)) at hbase
  have he : Real.exp (-(roughCellSieveOrder L : ℝ)) ≤ E := hpar.2.2.2.2
  have hsmall : E + C*T ≤ (C + 1) * (E + T) := by nlinarith
  calc
    _ ≤ K * (M * Real.exp (-(roughCellSieveOrder L : ℝ)) +
        (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ) + 2)) := hbase
    _ ≤ K * (M*E + M*(C*T)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left he hM0) hlevel) hK.le
    _ = M * (K * (E + C*T)) := by ring
    _ ≤ M * (K * ((C+1)*(E+T))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall hK.le) hM0
    _ = M * ((K*(C+1))*(E+T)) := by ring
    _ ≤ M * L^(-B) := mul_le_mul_of_nonneg_left hprofile hM0
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_residue_prime_avoidance_count :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) (A B r u : ℕ) {z : ℝ} {h : ℕ},
      1 < z → A ≤ B → 0 < r → 1 ≤ h → Even h →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      (∀ p ∈ P, ¬p ∣ r) →
      |((((Ioc A B).filter (fun n => n % r = u % r)).filter
          (fun n => ∀ p ∈ P, ¬p ∣ n)).card : ℝ) -
        (((B : ℝ) - A) / r) * (∏ p ∈ P, (1 - 1 / (p : ℝ)))| ≤
        (((B : ℝ) - A) / r) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) *
          K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hsieve⟩ := exists_reciprocal_prime_sieve_events
  refine ⟨K, hK, ?_⟩
  intro P A B r u z h hz hAB hr hh heven hP hPz hPr
  have hX : 0 ≤ ((B : ℝ) - A) / r :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hAB)) (Nat.cast_nonneg r)
  have hcount := hsieve P ((Ioc A B).filter (fun n => n % r = u % r))
    (fun _ => 1) (fun n p => p ∣ n) (intervalResidueDivisibilityRemainder A B r u)
    hz hX hh heven hP hPz (by intros; norm_num)
    (fun S hS => interval_residue_prime_intersection_moment P hP A B r u S (mem_powerset.mp hS))
  have hrem := interval_residue_divisibility_remainder_sum_le P hP r hPr A B u hAB hr
    (z^(4 * (h : ℝ) + 2)) (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
  have hresult := hcount.trans (add_le_add le_rfl hrem)
  simpa only [sum_const, nsmul_eq_mul, mul_one] using hresult
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_residue_avoids_modulus_primes (r u n p : ℕ) (hu : u.Coprime r)
    (hn : n % r = u % r) (hp : p.Prime) (hpr : p ∣ r) : ¬p ∣ n := by
  intro hpn
  have hpmod : p ∣ u % r := hn ▸ Nat.dvd_mod_iff hpr |>.mpr hpn
  have hpu : p ∣ u := (Nat.dvd_mod_iff hpr).mp hpmod
  have hg := Nat.dvd_gcd hpu hpr
  rw [hu.gcd_eq_one] at hg
  exact hp.not_dvd_one hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_residue_small_prime_avoidance (r u n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hu : u.Coprime r) (hn : n % r = u % r) (hn0 : n ≠ 0) :
    (∀ p ∈ (primeBand 0 z).filter (fun p => ¬p ∣ r), ¬p ∣ n) ↔
      ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
  rw [← small_prime_avoidance_iff_rough hz hn0]
  constructor
  · intro h p hp
    by_cases hpr : p ∣ r
    · exact unit_residue_avoids_modulus_primes r u n p hu hn (small_prime_pool_prime hp) hpr
    · exact h p (mem_filter.mpr ⟨hp, hpr⟩)
  · intro h p hp
    exact h p (mem_filter.mp hp).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_unit_residue_rough_count :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B r u : ℕ) {z : ℝ} {h : ℕ},
      1 < z → A ≤ B → 0 < r → u.Coprime r →
      (∀ p ∈ r.primeFactors, (p : ℝ) ≤ z) → 1 ≤ h → Even h →
      |(((Ioc A B).filter (fun n => n % r = u % r ∧
          ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ) -
        (((B : ℝ) - A) / r.totient) *
          (∏ p ∈ primeBand 0 z, (1 - 1 / (p : ℝ)))| ≤
        (((B : ℝ) - A) / r.totient) *
          (∏ p ∈ primeBand 0 z, (1 - 1 / (p : ℝ))) *
            K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hcount⟩ := exists_residue_prime_avoidance_count
  refine ⟨K, hK, ?_⟩
  intro A B r u z h hz hAB hr hu hpf hh heven
  have hz0 : 0 ≤ z := (zero_lt_one.trans hz).le
  have h := hcount ((primeBand 0 z).filter (fun p => ¬p ∣ r)) A B r u hz hAB hr hh heven
    (fun _ hp => small_prime_pool_prime (mem_filter.mp hp).1)
    (fun _ hp => small_prime_pool_le hz0 (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2)
  have hset : ((Ioc A B).filter (fun n => n % r = u % r)).filter
        (fun n => ∀ p ∈ (primeBand 0 z).filter (fun p => ¬p ∣ r), ¬p ∣ n) =
      (Ioc A B).filter (fun n => n % r = u % r ∧
        ∀ p ∈ n.primeFactors, z < (p : ℝ)) := by
    rw [filter_filter]
    apply filter_congr
    intro n hn
    have hn0 : n ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp hn).1)
    exact and_congr_right (fun hnr => unit_residue_small_prime_avoidance r u n hz0 hu hnr hn0)
  rw [hset] at h
  have heuler := small_prime_avoidance_unit_density hz0 r hr hpf
  have hmain : (((B : ℝ) - A) / r) *
      (∏ p ∈ (primeBand 0 z).filter (fun p => ¬p ∣ r), (1 - 1 / (p : ℝ))) =
      (((B : ℝ) - A) / r.totient) *
        (∏ p ∈ primeBand 0 z, (1 - 1 / (p : ℝ))) := by
    calc
      _ = ((B : ℝ) - A) *
          ((∏ p ∈ (primeBand 0 z).filter (fun p => ¬p ∣ r), (1 - 1 / (p : ℝ))) / r) := by ring
      _ = _ := by rw [heuler]; ring
  simpa only [hmain] using h
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wideAmbientPrimeCancellation_of_zero_free
    (hZ : PrimitiveZeroFreeHalfPlane) : WideAmbientPrimeCancellationAt (31 / 32) := by
  intro δ hδ _ σ hσ
  exact eventually_wide_ambient_prime_cancellation hZ hδ hσ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_wide_smooth_primes_and_zero_free
    (hS : WideSmoothShiftedPrimeSupply) (hZ : PrimitiveZeroFreeHalfPlane) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  exact target_of_wide_smooth_supply_and_cancellation (by norm_num : (31 : ℝ) / 32 < 1)
    hS (wideAmbientPrimeCancellation_of_zero_free hZ)
end Bounty
end
section
open Finset
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (aux : PhysicalAuxLabels P C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_raw_row_mul (g : Fin N) (c : ℂ)
    (F : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
    (s : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) :
    physicalFullEdgeRawRow (B := B) C k L R β ρ V aux g (fun t => c * F t) s =
      c * physicalFullEdgeRawRow (B := B) C k L R β ρ V aux g F s := by
  unfold physicalFullEdgeRawRow globalBirthEdgeRawRow unrestrictedEdgeAction
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro stores _
  apply sum_congr rfl
  intro promotions _
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro fresh _
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_tensor_zero
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val)) :
    jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) C k L R β ρ V aux) (fun _ => 0) s = 0 :=
  joint_raw_tensor_cutoff_zero B _
    (fun g c F s => physical_full_edge_raw_row_mul C k L R β ρ V aux g c F s) s
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_euler_correction_le_four (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n) :
    (∏ n ∈ S, (1 + 2/(n : ℝ)^2)) ≤ 4 := by
  have hlocal : ∀ n ∈ S, 1 + 2/(n : ℝ)^2 ≤ (1 + 1/((n : ℝ)^2 - 1))^2 := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have hden : 0 < (n : ℝ)^2 - 1 := by nlinarith
    have hrec := one_div_le_one_div_of_le hden (by linarith : (n : ℝ)^2 - 1 ≤ (n : ℝ)^2)
    simp only [div_eq_mul_inv, one_mul] at hrec ⊢
    nlinarith [sq_nonneg (((n : ℝ)^2 - 1)⁻¹)]
  have hupper := euler_correction_product_le_two S hS
  have hnonneg : 0 ≤ ∏ n ∈ S, (1 + 1/((n : ℝ)^2 - 1)) := by
    apply prod_nonneg
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have hden : 0 < (n : ℝ)^2 - 1 := by nlinarith
    positivity
  calc
    _ ≤ ∏ n ∈ S, (1 + 1/((n : ℝ)^2 - 1))^2 :=
      prod_le_prod₀ (fun n _ => by positivity) hlocal
    _ = (∏ n ∈ S, (1 + 1/((n : ℝ)^2 - 1)))^2 := by rw [prod_pow]
    _ ≤ 4 := by nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_inverse_avoidance_le_exp (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n) :
    (∏ n ∈ S, (1 - 1/(n : ℝ))⁻¹) ≤ Real.exp (2 * ∑ n ∈ S, 1/(n : ℝ)) := by
  have hlocal : ∀ n ∈ S, (1 - 1/(n : ℝ))⁻¹ ≤ Real.exp (2/(n : ℝ)) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : 0 < (n : ℝ)-1 := by linarith
    have hrec : 1/((n : ℝ)-1) ≤ 2/(n : ℝ) := by
      apply (div_le_div_iff₀ hn1 hn0).mpr
      linarith
    have hid : (1 - 1/(n : ℝ))⁻¹ = 1 + 1/((n : ℝ)-1) := by
      field_simp
      ring
    have he := Real.add_one_le_exp (2/(n : ℝ))
    rw [hid]
    linarith
  calc
    _ ≤ ∏ n ∈ S, Real.exp (2/(n : ℝ)) := by
      apply prod_le_prod₀ _ hlocal
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hS n hn
      have hn0 : (0 : ℝ) < n := by linarith
      apply inv_nonneg.mpr
      exact sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith))
    _ = Real.exp (∑ n ∈ S, 2/(n : ℝ)) := by rw [Real.exp_sum]
    _ = Real.exp (2 * ∑ n ∈ S, 1/(n : ℝ)) := by
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
end Bounty
end
section
open Finset
namespace Bounty
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)]
  [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_row_mul
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : ℕ) (c : ℂ) (F : GlobalBirthJointState R → ℂ)
    (s : GlobalBirthJointState R) :
    globalBirthJointRawRow step cap (fun t => c * F t) s =
      c * globalBirthJointRawRow step cap F s := by
  unfold globalBirthJointRawRow
  rw [global_birth_joint_raw_cutoff_mul]
  exact fin_tensor_row_mul_left N _
    (fun g d K t => global_birth_raw_step_row_mul (step g) d K t)
    c (globalBirthJointRawCutoff cap F) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_cut_raw_row_mul
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : ℕ) (c : ℂ) (F : GlobalBirthJointState R → ℂ)
    (s : GlobalBirthJointState R) :
    globalBirthJointCutRawRow step inputCap outputCap (fun t => c * F t) s =
      c * globalBirthJointCutRawRow step inputCap outputCap F s := by
  unfold globalBirthJointCutRawRow
  have he : globalBirthJointRawRow step outputCap (fun t => c * F t) =
      fun t => c * globalBirthJointRawRow step outputCap F t :=
    funext (global_birth_joint_raw_row_mul step outputCap c F)
  rw [he, global_birth_joint_raw_cutoff_mul]
variable (a : ℕ → (g : Fin N) → P g → Bool)
  (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : ℕ → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_history_weighted (c : ℕ → ℂ) (n : ℕ)
    (F : GlobalBirthJointState R → ℂ) :
    finiteRowComposition (S := fun _ => GlobalBirthJointState R)
      (fun i K s => c i * globalBirthJointCutRawRow (steps i) (cap i) (cap (i + 1)) K s) n F =
      fun s => (∏ i ∈ range n, c i) * globalBirthJointRawHistory a steps cap n F s :=
  finite_row_composition_weighted (S := fun _ => GlobalBirthJointState R)
    (fun i => globalBirthJointCutRawRow (steps i) (cap i) (cap (i + 1))) c n
    (fun i _ d K s => global_birth_joint_cut_raw_row_mul (steps i) (cap i) (cap (i + 1)) d K s) F
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_residue_pair_crt_card (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (S T : Finset (ℕ × ℕ))
    (hS : ∀ v ∈ S, v.1 < m ∧ v.2 < m) (hT : ∀ v ∈ T, v.1 < n ∧ v.2 < n) :
    (((Finset.product (range (m*n)) (range (m*n))).filter
      (fun v : ℕ × ℕ => (v.1 % m, v.2 % m) ∈ S ∧ (v.1 % n, v.2 % n) ∈ T)).card) =
      S.card * T.card := by
  classical
  have hinj (a b : ℕ) (ha : a < m*n) (hb : b < m*n)
      (habm : a % m = b % m) (habn : a % n = b % n) : a = b := by
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨habm, habn⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
  rw [← Finset.card_product S T]
  apply card_bij (fun v _ => ((v.1 % m, v.2 % m), (v.1 % n, v.2 % n)))
  · intro v hv
    exact mem_product.mpr (mem_filter.mp hv).2
  · intro v hv w hw h
    have hv' := (mem_filter.mp hv).1
    have hw' := (mem_filter.mp hw).1
    rw [Finset.product_eq_sprod, mem_product] at hv' hw'
    simp only [mem_range] at hv' hw'
    have h1 := congrArg (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.1) h
    have h2 := congrArg (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.1.2) h
    have h3 := congrArg (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.1) h
    have h4 := congrArg (fun a : (ℕ × ℕ) × (ℕ × ℕ) => a.2.2) h
    exact Prod.ext (hinj _ _ hv'.1 hw'.1 h1 h3) (hinj _ _ hv'.2 hw'.2 h2 h4)
  · intro v hv
    obtain ⟨hvS, hvT⟩ := mem_product.mp hv
    obtain ⟨hS1, hS2⟩ := hS v.1 hvS
    obtain ⟨hT1, hT2⟩ := hT v.2 hvT
    let x := Nat.chineseRemainder hcop v.1.1 v.2.1
    let y := Nat.chineseRemainder hcop v.1.2 v.2.2
    have hx : (x : ℕ) < m*n := Nat.chineseRemainder_lt_mul hcop _ _ hm.ne' hn.ne'
    have hy : (y : ℕ) < m*n := Nat.chineseRemainder_lt_mul hcop _ _ hm.ne' hn.ne'
    have hxm : (x : ℕ) % m = v.1.1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hS1] using x.property.1
    have hxn : (x : ℕ) % n = v.2.1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hT1] using x.property.2
    have hym : (y : ℕ) % m = v.1.2 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hS2] using y.property.1
    have hyn : (y : ℕ) % n = v.2.2 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hT2] using y.property.2
    refine ⟨(x, y), ?_, ?_⟩
    · apply mem_filter.mpr
      constructor
      · rw [Finset.product_eq_sprod, mem_product]
        exact ⟨mem_range.mpr hx, mem_range.mpr hy⟩
      · simpa only [hxm, hym, hxn, hyn, Prod.mk.eta] using And.intro hvS hvT
    · simp only [hxm, hym, hxn, hyn, Prod.mk.eta]
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {A : Type*}
  {N : ℕ}
  {P : Fin N → Type*}
  {R : (g : Fin N) → P g → Type*}
  (B : ℕ)
include A N P R B
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {G I : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ} {patterns : Finset I}
  (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (C : I → G → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
  (N : ℕ) (L : PhysicalMarkLists P J ell)
include hP hprime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_vertex_expectation_zero_of_incompatible
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (h : ¬ ∃ r : PhysicalResidues P, physicalFinitePathResidueCompatible C k N r L p) :
    physicalFiniteVertexExpectation C q k N L p = 0 := by
  exact physical_residue_vertex_expectation_zero_of_incompatible hP hprime
    (finitePathMarks L p) (range (N + 2))
    (physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (N + 1))
    (physicalEndpointSchedule q (N + 1)) h
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigAuxCut {G : Type*} [DecidableEq G] {J ell : ℕ}
    (A B : Finset (Σ _ : G, PhysicalSlots J ell)) (g : G) : Finset (Fin J) :=
  univ.filter (fun j => ⟨g, Sum.inl j⟩ ∈ A ∪ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_repeatedBigAuxCut {G : Type*} [DecidableEq G] {J ell : ℕ}
    (A B : Finset (Σ _ : G, PhysicalSlots J ell)) (g : G) (j : Fin J) :
    j ∈ repeatedBigAuxCut A B g ↔ ⟨g, Sum.inl j⟩ ∈ A ∪ B := by
  simp only [repeatedBigAuxCut, mem_filter, mem_univ, true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigAuxIndexEquiv {G : Type*} [DecidableEq G] {J ell : ℕ}
    (A B : Finset (Σ _ : G, PhysicalSlots J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : Σ _ : G, PhysicalSlots J ell) ∉ A ∪ B) :
    (Σ g, ↥(repeatedBigAuxCut A B g)) ≃ ↥(A ∪ B) where
  toFun i := ⟨⟨i.1, Sum.inl i.2.val⟩, (mem_repeatedBigAuxCut A B i.1 i.2.val).mp i.2.property⟩
  invFun i := by
    rcases i with ⟨⟨g, s⟩, hi⟩
    cases s with
    | inl j => exact ⟨g, ⟨j, (mem_repeatedBigAuxCut A B g j).mpr hi⟩⟩
    | inr j => exact False.elim (hU g j hi)
  left_inv i := by rcases i with ⟨g, j, hj⟩; rfl
  right_inv i := by
    rcases i with ⟨⟨g, s⟩, hi⟩
    cases s with
    | inl j => rfl
    | inr j => exact False.elim (hU g j hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigAuxUnionEquiv {G : Type*} [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (A B : Finset (Σ _ : G, PhysicalSlots J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : Σ _ : G, PhysicalSlots J ell) ∉ A ∪ B) :
    PhysicalAuxLabels P (repeatedBigAuxCut A B) ≃ (∀ i : ↥(A ∪ B), P i.val.1) where
  toFun aux i := by
    rcases i with ⟨⟨g, s⟩, hi⟩
    cases s with
    | inl j => exact aux g ⟨j, (mem_repeatedBigAuxCut A B g j).mpr hi⟩
    | inr j => exact False.elim (hU g j hi)
  invFun f g j := f ⟨⟨g, Sum.inl j.val⟩, (mem_repeatedBigAuxCut A B g j.val).mp j.property⟩
  left_inv aux := by funext g j; rfl
  right_inv f := by
    funext i
    rcases i with ⟨⟨g, s⟩, hi⟩
    cases s with
    | inl j => rfl
    | inr j => exact False.elim (hU g j hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigAuxSplitEquiv {G : Type*} [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (A B : Finset (Σ _ : G, PhysicalSlots J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : Σ _ : G, PhysicalSlots J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) :
    PhysicalAuxLabels P (repeatedBigAuxCut A B) ≃
      ((∀ i : A, P i.val.1) × (∀ i : B, P i.val.1)) :=
  (repeatedBigAuxUnionEquiv P A B hU).trans
    (Equiv.piFinsetUnion (fun i : Σ _ : G, PhysicalSlots J ell => P i.1) hAB).symm
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  [sharedInstance2 : Fintype G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (A B : Finset (Σ _ : G, PhysicalSlots J ell))
  (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : Σ _ : G, PhysicalSlots J ell) ∉ A ∪ B)
include G sharedInstance1 sharedInstance2 J ell P A B hU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigAuxUnionEquiv_prod
    {M : Type*} [CommMonoid M] (F : ∀ g, P g → M)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    (∏ g, ∏ j : repeatedBigAuxCut A B g, F g (aux g j)) =
      ∏ i : ↥(A ∪ B), F i.val.1 (repeatedBigAuxUnionEquiv P A B hU aux i) := by
  have h := Fintype.prod_equiv (repeatedBigAuxIndexEquiv A B hU)
    (fun i => F i.1 (aux i.1 i.2))
    (fun i => F i.val.1 (repeatedBigAuxUnionEquiv P A B hU aux i)) (fun _ => rfl)
  simpa only [Fintype.prod_sigma] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigAuxSplitEquiv_symm_prod
    (hAB : Disjoint A B) {M : Type*} [CommMonoid M] (F : ∀ g, P g → M)
    (a : ∀ i : A, P i.val.1) (b : ∀ i : B, P i.val.1) :
    (∏ g, ∏ j : repeatedBigAuxCut A B g,
      F g ((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b) g j)) =
      (∏ i : A, F i.val.1 (a i)) * (∏ i : B, F i.val.1 (b i)) := by
  rw [repeatedBigAuxUnionEquiv_prod P A B hU F]
  simp only [repeatedBigAuxSplitEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  let e := Equiv.Finset.union A B hAB
  let f := Equiv.piFinsetUnion (fun i : Σ _ : G, PhysicalSlots J ell => P i.1) hAB (a, b)
  calc
    (∏ i : ↥(A ∪ B), F i.val.1 (f i)) =
        ∏ i : A ⊕ B, F (e i).val.1 (f (e i)) := (e.prod_comp _).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      congr 1
      · apply prod_congr rfl
        intro i _
        change F i.val.1 (f ⟨i.val, mem_union_left B i.property⟩) = F i.val.1 (a i)
        dsimp only [f]
        rw [Equiv.piFinsetUnion_left]
      · apply prod_congr rfl
        intro i _
        change F i.val.1 (f ⟨i.val, mem_union_right A i.property⟩) = F i.val.1 (b i)
        dsimp only [f]
        rw [Equiv.piFinsetUnion_right]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigAuxSplitEquiv_symm_mass {G : Type*} [DecidableEq G] [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (a : ∀ i : A, P i.val.1) (b : ∀ i : B, P i.val.1) :
    physicalAuxMass V (repeatedBigAuxCut A B)
        ((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b)) =
      finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a *
        finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b :=
  repeatedBigAuxSplitEquiv_symm_prod P A B hU hAB (physicalLabelLaw V) a b
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  [sharedInstance2 : Fintype G]
  (P : G → Finset ℕ)
  {J ell : ℕ}
  (A B : Finset (RepeatedBigFlatIndex G J ell))
  (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
  (hAB : Disjoint A B)
include G sharedInstance1 sharedInstance2 P J ell A B hU hAB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigAuxSplitEquiv_symm_label_prod  (a : ∀ i : A, P i.val.1) (b : ∀ i : B, P i.val.1) :
    (∏ g, ∏ j : repeatedBigAuxCut A B g,
      (((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b)) g j).val) =
      (∏ i : A, (a i).val) * (∏ i : B, (b i).val) :=
  repeatedBigAuxSplitEquiv_symm_prod P A B hU hAB (fun _ p => p.val) a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_split_sum  {M : Type*} [AddCommMonoid M]
    (F : PhysicalAuxLabels P (repeatedBigAuxCut A B) → M) :
    (∑ aux, F aux) = ∑ a, ∑ b, F ((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b)) := by
  rw [← (repeatedBigAuxSplitEquiv P A B hU hAB).symm.sum_comp F]
  exact Fintype.sum_prod_type _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigAuxCut_shared {G : Type*} [DecidableEq G] [Fintype G] {J ell : ℕ}
    (A B : Finset (RepeatedBigFlatIndex G J ell)) :
    repeatedBigFlatShared (ell := ell) (repeatedBigAuxCut A B) =
      repeatedBigFlatActive J ell \ (A ∪ B) := by
  ext ⟨g, j | j⟩
  · simp only [repeatedBigFlatShared_mem_inl, mem_repeatedBigAuxCut, mem_sdiff,
      repeatedBigFlatActive_mem_inl, true_and]
  · simp only [repeatedBigFlatShared_not_mem_inr, mem_sdiff,
      repeatedBigFlatActive_not_mem_inr, false_and]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_clean_kernel_pairing_flat {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ)
    (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing
      (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
      (fun x y => K ((repeatedBigFlatEquiv P J ell).symm x)
        ((repeatedBigFlatEquiv P J ell).symm y))
      (fun x => f ((repeatedBigFlatEquiv P J ell).symm x))
      (fun x => g ((repeatedBigFlatEquiv P J ell).symm x)) =
      cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1)) K f g := by
  have hw : (fun x => repeatedBigActiveMass V (fun _ _ => 1)
      ((repeatedBigFlatEquiv P J ell).symm x)) =
      finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1) := by
    funext x
    simpa only [Equiv.apply_symm_apply] using
      repeated_big_active_mass_flat V ((repeatedBigFlatEquiv P J ell).symm x)
  have h := clean_kernel_pairing_equiv (repeatedBigFlatEquiv P J ell)
    (repeatedBigActiveMass V (fun _ _ => 1)) K f g
  rw [hw] at h
  exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_symmetric_iff_group_slot_symmetric
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (f : RepeatedBigLists P J ell → ℂ) :
    f ∈ repeatedBigSymmetricSubspace ↔ ∀ g, finiteGroupSlotSymmetric g f := by
  constructor
  · intro hf g σ L
    let τ : PhysicalPermutations G J ell := Function.update (fun _ => Equiv.refl _) g σ
    have hτ : repeatedBigPermutationEquiv τ L =
        Function.update L g (finiteSlotRelabel σ (L g)) := by
      funext h
      by_cases hh : h = g
      · subst h
        simp only [repeatedBigPermutationEquiv, Equiv.coe_fn_mk, τ,
          Function.update_self, finiteSlotRelabel]
      · simp only [repeatedBigPermutationEquiv, Equiv.coe_fn_mk, τ,
          Function.update_of_ne hh, Equiv.refl_apply]
    exact hτ ▸ hf τ L
  · intro hf
    change ∀ σ L, f (repeatedBigPermutationEquiv σ L) = f L
    intro σ L
    have hpartial (s : Finset G) :
        f (fun g => if g ∈ s then finiteSlotRelabel (σ g) (L g) else L g) = f L := by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        let y : RepeatedBigLists P J ell :=
          fun g => if g ∈ s then finiteSlotRelabel (σ g) (L g) else L g
        have hy :
            (fun g => if g ∈ insert a s then finiteSlotRelabel (σ g) (L g) else L g) =
              Function.update y a (finiteSlotRelabel (σ a) (y a)) := by
          funext g
          by_cases hg : g = a
          · subst g
            simp only [mem_insert_self, if_true, Function.update_self, y, if_neg ha]
          · simp only [mem_insert, hg, false_or, Function.update_of_ne hg, y]
        rw [hy, hf a (σ a)]
        exact ih
    simpa only [mem_univ, if_true, finiteSlotRelabel, repeatedBigPermutationEquiv,
      Equiv.coe_fn_mk] using hpartial univ
end Bounty
end
section
namespace Bounty
section Paths
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedPathBornData
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (a : FullMixedBirthAddress S B steps) : Option (FullMixedBornData n) :=
  let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) steps x p a.1
  fullMixedEventBornData n S B A Δ D (steps.get a.1) e.1 e.2 a.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedPathBirthLabel
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (a : FullMixedBirthAddress S B steps) : Option ((g : Fin N) × P g) :=
  (fullMixedPathBornData n S B A Δ D steps x p a).map (fullMixedBornPrime n)
variable [∀ g, DecidableEq (P g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPathBornData
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (a : FullMixedBirthAddress S B steps) : Option (FullMixedBornData n) :=
  let e := finiteEventPathOccurrence
    (fun tag (s : FullMixedLedgerState n (M := M) B) =>
      FullPermutationMixedEvent n S B A Δ D tag s.2)
    (fullMixedLedgerTarget n S B A Δ D) steps x p a.1
  fullMixedEventBornData n S B A Δ D (steps.get a.1) e.1.2 e.2 a.2
end Paths
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_tail_le (S : Finset ℕ) (J : ℕ) (hS : ∀ j ∈ S, J ≤ j) :
    (∑ j ∈ S, (1 : ℝ)/2^j) ≤ 2/(2 : ℝ)^J := by
  have hsub : S ⊆ Ico J (S.sup id + 1) := by
    intro j hj
    exact mem_Ico.mpr ⟨hS j hj, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  calc
    _ ≤ ∑ j ∈ Ico J (S.sup id + 1), (1 : ℝ)/2^j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Ico J (S.sup id + 1), (1/(2 : ℝ))^j := by simp only [one_div_pow]
    _ ≤ (1/(2 : ℝ))^J / (1-1/2) := geom_sum_Ico_le_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/(2 : ℝ)) < 1)
    _ = _ := by rw [one_div_pow]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_Q_slot_upper (c L : ℝ) (r jStar J : ℕ)
    (slot : (candidateMicroQIndices c L J) × Fin r) {n : ℕ}
    (hn : n ∈ candidateMicroQSlotChoices c L r jStar J slot) :
    (n : ℝ) ≤ Real.exp ((6/5 : ℝ)*(c*L)/(2 : ℝ)^slot.1.val) := by
  unfold candidateMicroQSlotChoices at hn
  split_ifs at hn with hrough
  · have hnup := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2).trans
      (Nat.floor_le (Real.exp_pos _).le)
    simpa only [candidateRoughBand, roughBand, hrough.1, mul_assoc] using hnup
  · exact ((mem_dyadicPrimeBand_iff (c*L) 1 (6/5) slot.1.val n).mp hn).2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_Q_product_upper {c L : ℝ} (hcL : 0 ≤ c*L) (r jStar J : ℕ)
    (x : ∀ i, candidateMicroQSlotChoices c L r jStar J i) :
    (orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x : ℝ) ≤
      Real.exp (((12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J)*L) := by
  have htail := finite_dyadic_tail_le (candidateMicroQIndices c L J) J
    (fun j hj => (mem_filter.mp hj).2)
  have hcoef : 0 ≤ (r : ℝ)*((6/5 : ℝ)*(c*L)) := by positivity
  have hsum : (∑ slot : (candidateMicroQIndices c L J) × Fin r,
      (6/5 : ℝ)*(c*L)/(2 : ℝ)^slot.1.val) ≤ ((12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J)*L := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (∑ j : candidateMicroQIndices c L J, (r : ℝ)*((6/5 : ℝ)*(c*L)/(2 : ℝ)^j.val)) =
        (r : ℝ)*((6/5 : ℝ)*(c*L)) * (∑ j ∈ candidateMicroQIndices c L J, (1 : ℝ)/2^j) := by
      rw [sum_coe_sort (candidateMicroQIndices c L J)
        (fun j : ℕ => (r : ℝ)*((6/5 : ℝ)*(c*L)/(2 : ℝ)^j)), mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left htail hcoef).trans_eq (by ring)
  calc
    _ = ∏ i, ((x i).val : ℝ) := by simp only [orderedSlotProduct, Nat.cast_prod]
    _ ≤ ∏ i : (candidateMicroQIndices c L J) × Fin r,
        Real.exp ((6/5 : ℝ)*(c*L)/(2 : ℝ)^i.1.val) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => candidate_micro_Q_slot_upper c L r jStar J i (x i).property)
    _ = Real.exp (∑ i : (candidateMicroQIndices c L J) × Fin r,
        (6/5 : ℝ)*(c*L)/(2 : ℝ)^i.1.val) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hsum
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_comparison_pairing_tail_projection
    {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1)
    (active A B : Finset I) (hA : A ⊆ active) (hB : B ⊆ active)
    (hμ : ∀ i ∈ active \ (A ∪ B), ∀ v, μ i v ≠ 0)
    (F : ∀ A B : Finset I, (∀ i : ↥(active \ (A ∪ B)), X i.val) →
      (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (f g : (∀ i, X i) → ℂ) :
    cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B) f g =
      cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B)
        (finiteCoordinateComponent μ ∅ activeᶜ.toList f)
        (finiteCoordinateComponent μ ∅ activeᶜ.toList g) := by
  let H := finiteAsymmetricDensity μ (active \ (A ∪ B)) A B (F A B)
  have hkernel : finiteAsymmetricComparisonKernel μ active F A B =
      fun x y => (finiteProductWeight μ y : ℂ) * H x y := by
    funext x y
    exact finite_asymmetric_kernel_eq_density μ (active \ (A ∪ B)) A B hμ (F A B) x y
  have hleft (i : I) (hi : i ∈ activeᶜ) (x y : ∀ i, X i) (v : X i) :
      H (Function.update x i v) y = H x y := by
    have hia : i ∉ active := mem_compl.mp hi
    exact finite_asymmetric_density_update_left μ (active \ (A ∪ B)) A B (F A B) i
      (fun hs => hia (mem_sdiff.mp hs).1) (fun hb => hia (hB hb)) x y v
  have hright (i : I) (hi : i ∈ activeᶜ) (x y : ∀ i, X i) (v : X i) :
      H x (Function.update y i v) = H x y := by
    have hia : i ∉ active := mem_compl.mp hi
    exact finite_asymmetric_density_update_right μ (active \ (A ∪ B)) A B (F A B) i
      (fun hs => hia (mem_sdiff.mp hs).1) (fun ha => hia (hA ha)) x y v
  rw [← clean_kernel_component_pairing_sum μ activeᶜ activeᶜ
    (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B) f g]
  rw [sum_eq_single ∅]
  · rw [sum_eq_single ∅]
    · intro T hT hTne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      rw [hkernel]
      exact clean_kernel_component_zero_right μ hmass activeᶜ T (mem_powerset.mp hT) i hi
        (finiteProductWeight μ) H (finiteCoordinateComponent μ ∅ activeᶜ.toList f) g
        (hright i ((mem_powerset.mp hT) hi))
    · simp
  · intro S hS hSne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    apply sum_eq_zero
    intro T _
    rw [hkernel]
    apply clean_kernel_component_zero_left μ hmass activeᶜ S (mem_powerset.mp hS) i hi
      (fun x y => (finiteProductWeight μ y : ℂ) * H x y) f
      (finiteCoordinateComponent μ T activeᶜ.toList g)
    intro x y v
    rw [hleft i ((mem_powerset.mp hS) hi)]
  · simp
end Bounty
end
section
open scoped Classical
namespace Bounty
section Images
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedEventGroupBirthImage (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s) (g : Fin N) :
    Finset ((g : Fin N) × P g) :=
  Finset.univ.biUnion (fun i : Fin (fullMixedBirthCapacity S B tag g) =>
    (fullMixedEventBirthLabel n S B A Δ D tag s e ⟨g, i⟩).toFinset)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_group_birth_image (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s) (g : Fin N) :
    fullMixedEventGroupBirthImage n S B A Δ D (some (.inl j)) s e g =
      Finset.univ.image (fun i : Fin (e.down g).1.val =>
        (⟨g, ((e.down g).2.2 i).1⟩ : (g : Fin N) × P g)) := by
  have hf : (fun i : Fin B =>
      fullMixedEventBirthLabel n S B A Δ D (some (.inl j)) s e ⟨g, i⟩) =
      (fun i : Fin B => if h : i.val < (e.down g).1.val then
        some (⟨g, ((e.down g).2.2 ⟨i.val, h⟩).1⟩ : (g : Fin N) × P g) else none) := by
    funext i
    simp only [fullMixedEventBirthLabel, fullMixedEventBornData]
    split_ifs <;> rfl
  unfold fullMixedEventGroupBirthImage
  change (Finset.univ.biUnion (fun i : Fin B =>
    (fullMixedEventBirthLabel n S B A Δ D (some (.inl j)) s e ⟨g, i⟩).toFinset)) = _
  simp_rw [congrFun hf]
  exact optional_prefix_birth_image B (e.down g).1.val
    (Nat.le_of_lt_succ (e.down g).1.isLt)
    (fun i : Fin (e.down g).1.val => (⟨g, ((e.down g).2.2 i).1⟩ : (g : Fin N) × P g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_group_birth_image (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s) (g : Fin N) :
    fullMixedEventGroupBirthImage n S B A Δ D (some (.inr k)) s e g =
      Finset.univ.image (fun i : {i : Fin (S k g)ᶜ.card // i ∉ (e.2 g).2.1} =>
        (⟨g, (e.2 g).2.2.2 i⟩ : (g : Fin N) × P g)) := by
  have hf : (fun i : Fin (S k g)ᶜ.card =>
      fullMixedEventBirthLabel n S B A Δ D (some (.inr k)) s e ⟨g, i⟩) =
      (fun i : Fin (S k g)ᶜ.card => if h : i ∈ (e.2 g).2.1 then none
        else some (⟨g, (e.2 g).2.2.2 ⟨i, h⟩⟩ : (g : Fin N) × P g)) := by
    funext i
    simp only [fullMixedEventBirthLabel, fullMixedEventBornData]
    split_ifs with h h' h' <;> try rfl
    · exact (h' h).elim
    · exact (h h').elim
  unfold fullMixedEventGroupBirthImage
  change (Finset.univ.biUnion (fun i : Fin (S k g)ᶜ.card =>
    (fullMixedEventBirthLabel n S B A Δ D (some (.inr k)) s e ⟨g, i⟩).toFinset)) = _
  simp_rw [congrFun hf]
  exact optional_fresh_birth_image (e.2 g).2.1
    (fun i : {i : Fin (S k g)ᶜ.card // i ∉ (e.2 g).2.1} =>
      (⟨g, (e.2 g).2.2.2 i⟩ : (g : Fin N) × P g))
end Images
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_memory_split_covers {P : Type*} (n : P → ℕ) {M B : ℕ}
    (S : Finset (Fin M)) (H : Finset P)
    (x : BoundedOrderedState P (UnrestrictedResidueParticle n) M B)
    (hx : BoundedResidueLedgerCovers n H x) :
    BoundedResidueLedgerCovers n H (activeMemorySplit S B x).2 :=
  ⟨fun i => hx.1 (Sᶜ.equivFin.symm i).val, hx.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_memory_reassemble_covers {P : Type*} (n : P → ℕ) {M B : ℕ}
    (S : Finset (Fin M)) (H : Finset P) (c : Fin S.card → P)
    (x : BoundedOrderedState P (UnrestrictedResidueParticle n) Sᶜ.card B)
    (hc : ∀ i, c i ∈ H) (hx : BoundedResidueLedgerCovers n H x) :
    BoundedResidueLedgerCovers n H ((activeMemorySplit S B).symm (c, x)) := by
  constructor
  · intro i
    change (if h : i ∈ S then c (S.equivFin ⟨i, h⟩)
      else x.1 (Sᶜ.equivFin ⟨i, mem_compl.mpr h⟩)) ∈ H
    split_ifs
    · exact hc _
    · exact hx.1 _
  · exact hx.2
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullMixedLedgerCovers (s : FullMixedLedgerState n (M := M) B) : Prop :=
  ∀ g, BoundedResidueLedgerCovers (n g) (s.1 g) (s.2 g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_target_covers (tag : Option (J ⊕ K))
    (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s.2)
    (hs : FullMixedLedgerCovers n B s) :
    FullMixedLedgerCovers n B (fullMixedLedgerTarget n S B A Δ D tag s e) := by
  cases tag with
  | none =>
    intro g
    exact ⟨fun i => (hs g).1 (e.down g i), (hs g).2⟩
  | some tag =>
    cases tag with
    | inl j =>
      intro g
      exact bounded_ghost_ledger_target_covers (n g) (M g) B (s.1 g) (s.2 g)
        (e.down g) (hs g)
    | inr k =>
      intro g
      let u := unrestrictedBoundedEventTarget (n g)
        (Δ k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (D k (productActiveMemorySplit (S k) B s.2).1 e.1 g)
        (S k g)ᶜ.card B ((productActiveMemorySplit (S k) B s.2).2 g) (e.2 g)
      have hledger : (fullMixedLedgerTarget n S B A Δ D (some (.inr k)) s e).1 g =
          s.1 g ∪ univ.image u.1 := by
        change fullEdgeLedgerUpdate n (S k) B (A k) (Δ k) (D k) s.1 s.2 e g = _
        unfold fullEdgeLedgerUpdate fullActiveEdgeEventTarget
        simp only [Equiv.apply_symm_apply]
        rfl
      rw [show BoundedResidueLedgerCovers (n g)
        ((fullMixedLedgerTarget n S B A Δ D (some (.inr k)) s e).1 g)
        ((fullMixedLedgerTarget n S B A Δ D (some (.inr k)) s e).2 g) =
          BoundedResidueLedgerCovers (n g) (s.1 g ∪ univ.image u.1)
          ((fullMixedLedgerTarget n S B A Δ D (some (.inr k)) s e).2 g) from
            congrArg (fun H => BoundedResidueLedgerCovers (n g) H
              ((fullMixedLedgerTarget n S B A Δ D (some (.inr k)) s e).2 g)) hledger]
      apply active_memory_reassemble_covers
      · intro i
        exact mem_union_left _ ((hs g).1 ((S k g).equivFin.symm i).val)
      · exact bounded_edge_ledger_target_covers (n g) _ _ _ B (s.1 g)
          ((productActiveMemorySplit (S k) B s.2).2 g) (e.2 g)
          (active_memory_split_covers (n g) (S k g) (s.1 g) (s.2 g) (hs g))
end Full
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_occurrence_invariant {K X : Type*}
    (E : K → X → Type*) (target : ∀ k x, E k x → X) (Q : X → Prop)
    (hstep : ∀ k x e, Q x → Q (target k x e)) :
    ∀ (steps : List K) (x : X) (p : FiniteEventPath E target steps x),
      Q x → ∀ i, Q (finiteEventPathOccurrence E target steps x p i).1 := by
  intro steps
  induction steps with
  | nil => intro x p hx i; exact Fin.elim0 i
  | cons k steps ih =>
    intro x p hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact ih (target k x p.1) p.2 (hstep k x p.1 hx) j
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_ledger_freshness_iff {T Q : Type*} [DecidableEq Q]
    (owner : T → ℕ) (label : T → Option Q) (initial : Finset Q) (ledger : T → Finset Q)
    (hledger : ∀ a z, z ∈ ledger a ↔ z ∈ initial ∨
      ∃ b, owner b < owner a ∧ label b = some z) :
    ((∀ a z, label a = some z → z ∉ ledger a) ∧
      (∀ a b z, owner a = owner b → label a = some z → label b = some z → a = b)) ↔
    ((∀ a z, label a = some z → z ∉ initial) ∧
      (∀ a b z, label a = some z → label b = some z → a = b)) := by
  constructor
  · rintro ⟨hfresh, hbatch⟩
    constructor
    · intro a z haz hz
      exact hfresh a z haz ((hledger a z).mpr (Or.inl hz))
    · intro a b z haz hbz
      rcases lt_trichotomy (owner a) (owner b) with hab | hab | hab
      · exact False.elim (hfresh b z hbz ((hledger b z).mpr (Or.inr ⟨a, hab, haz⟩)))
      · exact hbatch a b z hab haz hbz
      · exact False.elim (hfresh a z haz ((hledger a z).mpr (Or.inr ⟨b, hab, hbz⟩)))
  · rintro ⟨havoid, hinj⟩
    constructor
    · intro a z haz hz
      rcases (hledger a z).mp hz with hz | ⟨b, hba, hbz⟩
      · exact havoid a z haz hz
      · have hab := hinj a b z haz hbz
        subst b
        exact Nat.lt_irrefl _ hba
    · intro a b z _ haz hbz
      exact hinj a b z haz hbz
end Bounty
end
section
open Finset
namespace Bounty
section Mass
variable {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ}
  (V : G → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (edges : ℕ)
  (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  {P₀ : ℝ} (hP₀ : 0 < P₀) (hsize : 2 * (edges + 1 : ℝ) ≤ P₀)
  (hp : ∀ g (p : P g), P₀ ≤ (p.val : ℝ))
include hq0 hq1 hV hMass hP₀ hsize hp
end Mass
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_repeated_big_clean_parameters (ell : ℕ) (hell : 1 ≤ ell)
    (a E : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    ∃ (m : ℕ) (D : ℝ), ell ≤ m ∧ 0 ≤ D ∧
      beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2) ∧
      (m : ℝ) * a * Real.log 3 + E + 2 ≤ D := by
  have hE : 0 ≤ max E 0 + 1 := by have := le_max_right E 0; linarith
  obtain ⟨m, hm, _, _, hgap⟩ :=
    exists_repeated_big_probe_parameter ell hell hbeta hE
  refine ⟨m, max 0 ((m : ℝ) * a * Real.log 3 + E + 2), hm,
    le_max_left _ _, ?_, le_max_right _ _⟩
  have hE' : E ≤ max E 0 := le_max_left _ _
  linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemorySlice {G R : Type*} {P : G → Finset ℕ} {J ell B : ℕ}
    (f : CleanFullMemoryState P J ell B → R → ℂ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : R × FixedOrderedResidues p) : ℂ :=
  f (cleanFullMemoryState N p source r.2) r.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryLift {G R : Type*} {P : G → Finset ℕ} {J ell B : ℕ}
    (A : ∀ (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)),
      (RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ) →
        RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ)
    (f : CleanFullMemoryState P J ell B → R → ℂ)
    (x : CleanFullMemoryState P J ell B) (r : R) : ℂ :=
  let c := cleanFullMemoryEquiv P J ell B x
  A c.1 c.2.1 (cleanFullMemorySlice f c.1 c.2.1) c.2.2.1 (r, c.2.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_lift_slice {G R : Type*} {P : G → Finset ℕ} {J ell B : ℕ}
    (A : ∀ (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)),
      (RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ) →
        RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ)
    (f : CleanFullMemoryState P J ell B → R → ℂ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) :
    cleanFullMemorySlice (cleanFullMemoryLift A f) N p = A N p (cleanFullMemorySlice f N p) := by
  funext source r
  have hc : cleanFullMemoryEquiv P J ell B (cleanFullMemoryState N p source r.2) =
      ⟨N, p, source, r.2⟩ :=
    (cleanFullMemoryEquiv P J ell B).apply_symm_apply ⟨N, p, source, r.2⟩
  unfold cleanFullMemorySlice cleanFullMemoryLift
  rw [hc]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_slice_ext {G R : Type*} {P : G → Finset ℕ} {J ell B : ℕ}
    {f g : CleanFullMemoryState P J ell B → R → ℂ}
    (h : ∀ (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun j => (N j).val)),
      cleanFullMemorySlice f N p = cleanFullMemorySlice g N p) : f = g := by
  funext x r
  let c := cleanFullMemoryEquiv P J ell B x
  have he := congrFun (congrFun (h c.1 c.2.1) c.2.2.1) (r, c.2.2.2)
  change f ((cleanFullMemoryEquiv P J ell B).symm c) r =
    g ((cleanFullMemoryEquiv P J ell B).symm c) r at he
  simpa only [c, Equiv.symm_apply_apply] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryActiveMap {G R : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell B : ℕ} (f : CleanFullMemoryState P J ell B → R → ℂ)
    (x : CleanFullMemoryState P J ell B) (r : R) : ℂ :=
  fullActiveAverage (fun y => f y r) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_active_map_slice {G R : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell B : ℕ} (f : CleanFullMemoryState P J ell B → R → ℂ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) :
    cleanFullMemorySlice (cleanFullMemoryActiveMap f) N p =
      cleanActiveMap repeatedBigSymmetrizeLinear (cleanFullMemorySlice f N p) := by
  funext source r
  exact clean_full_memory_active_average N p (fun x => f x r.1) source r.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryPatternDampedAction {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell B : ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J) :
    (CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ) →
      CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ :=
  cleanFullMemoryLift (fun _ p => cleanHybridPatternDampedAction Vb b C ζ θ ρ k (fun _ => B) p K d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_pattern_damped_apply {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell B : ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels Pb (fun g => (N g).val))
    (source : RepeatedBigLists Pb J ell) (rs : PhysicalResidues Ps) (rm : FixedOrderedResidues p) :
    cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d f
        (cleanFullMemoryState N p source rm) rs =
      ∑ i, ∑ aux, ∑ target,
        (cleanHybridBetweenKernel Vb b (C i) ζ θ ρ k (fun _ => B) p rm (K i) d aux source target *
          physicalPhase ζ (physicalSharedProduct d)) *
        f (cleanFullMemoryState N p target
          (fixedOrderedResidueTranslate p rm (cleanHybridStep k (C i) source aux d)))
          (physicalTranslateResidues rs (cleanHybridStep k (C i) source aux d)) := by
  exact congrFun (congrFun (clean_full_memory_lift_slice
    (fun _ p => cleanHybridPatternDampedAction Vb b C ζ θ ρ k (fun _ => B) p K d) f N p)
      source) (rs, rm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_projected_damped_lift {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell B : ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ) :
    cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d
        (cleanFullMemoryActiveMap f)) =
      cleanFullMemoryLift (fun _ p v => cleanActiveMap repeatedBigSymmetrizeLinear
        (cleanHybridPatternDampedAction Vb b C ζ θ ρ k (fun _ => B) p K d
          (cleanActiveMap repeatedBigSymmetrizeLinear v))) f := by
  apply clean_full_memory_slice_ext
  intro N p
  rw [clean_full_memory_active_map_slice, cleanFullMemoryPatternDampedAction,
    clean_full_memory_lift_slice, clean_full_memory_active_map_slice, clean_full_memory_lift_slice]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_macro_Q_weight_le_one {c L : ℝ} (hcL : 0 ≤ c*L) (r J n : ℕ) :
    orderedSlotWeight (fun i : (candidateMacroQIndices c L J) × Fin r =>
      candidateQBand (c*L) i.1.val) ((r.factorial : ℝ)^(candidateMacroQIndices c L J).card) n ≤ 1 := by
  have hdisj : Pairwise (fun i j : candidateMacroQIndices c L J =>
      Disjoint (candidateQBand (c*L) i.val) (candidateQBand (c*L) j.val)) := by
    intro i j hij
    exact pairwise_disjoint_dyadicPrimeBand hcL (by norm_num) (by norm_num)
      (fun h => hij (Subtype.ext h))
  simpa only [Fintype.card_coe] using grouped_prime_slot_weight_le_one
    (fun j : candidateMacroQIndices c L J => candidateQBand (c*L) j.val) r
    (fun _ _ hp => (mem_filter.mp hp).2) hdisj n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_micro_Q_product_pos (c L : ℝ) (r jStar J : ℕ)
    (x : ∀ i, candidateMicroQSlotChoices c L r jStar J i) :
    0 < orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x := by
  apply Nat.pos_of_ne_zero
  apply prod_ne_zero_iff.mpr
  intro slot _
  exact candidate_Q_slot_nonzero c L r jStar
    (⟨slot.1.val, (mem_filter.mp slot.1.property).1⟩, slot.2) (x slot).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_macro_Q_no_small_prime {c L z : ℝ} {r J : ℕ}
    (hz : ∀ j ∈ candidateMacroQIndices c L J, ∀ p ∈ candidateQBand (c*L) j, z < (p : ℝ))
    (y : ∀ i : (candidateMacroQIndices c L J) × Fin r, candidateQBand (c*L) i.1.val)
    {p : ℕ} (hp : p.Prime) (hpz : (p : ℝ) ≤ z) :
    ¬ p ∣ orderedSlotProduct (fun i : (candidateMacroQIndices c L J) × Fin r =>
      candidateQBand (c*L) i.1.val) y := by
  intro hdiv
  obtain ⟨i, _, hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun i => (y i).val)).mp hdiv
  have hyprime : (y i).val.Prime := (mem_filter.mp (y i).property).2
  have heq : p = (y i).val := ((Nat.dvd_prime hyprime).mp hi).resolve_left hp.ne_one
  have hlarge := hz i.1.val i.1.property (y i).val (y i).property
  exact (not_lt_of_ge hpz) (heq.symm ▸ hlarge)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_set_prime {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (hprime : ∀ g p, p ∈ P g → p.Prime) (x : ∀ g, P g) :
    ∀ p ∈ chosenMarkSet P x, p.Prime := by
  intro p hp
  obtain ⟨g, _, rfl⟩ := mem_image.mp hp
  exact hprime g _ (x g).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_product {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g) :
    (∏ p ∈ chosenMarkSet P x, p) = orderedSlotProduct P x := by
  unfold chosenMarkSet orderedSlotProduct
  rw [prod_image]
  intro a _ b _ hab
  exact chosen_mark_injective P hdisj x hab
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  (hprime : ∀ g p, p ∈ P g → p.Prime)
include G sharedInstance1 P hprime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_product_primeFactors
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g) :
    (orderedSlotProduct P x).primeFactors = chosenMarkSet P x := by
  rw [← chosen_mark_product P hdisj x, Nat.primeFactors_prod (chosen_mark_set_prime P hprime x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_product_dvd
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g)
    (u : ℕ) (hx : ∀ g, (x g).val ∣ u) : orderedSlotProduct P x ∣ u := by
  rw [← chosen_mark_product P hdisj x]
  apply prod_primes_dvd u
  · intro p hp
    exact Nat.prime_iff.mp (chosen_mark_set_prime P hprime x p hp)
  · intro p hp
    obtain ⟨g, _, rfl⟩ := mem_image.mp hp
    exact hx g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_product_ne_zero  (x : ∀ g, P g) : orderedSlotProduct P x ≠ 0 := by
  exact prod_ne_zero_iff.mpr (fun g _ => (hprime g _ (x g).property).ne_zero)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chosen_mark_product_support
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g) :
    (orderedSlotProduct P x).primeFactors ⊆ univ.biUnion P := by
  rw [chosen_mark_product_primeFactors P hprime hdisj x]
  intro p hp
  obtain ⟨g, _, rfl⟩ := mem_image.mp hp
  exact mem_biUnion.mpr ⟨g, mem_univ _, (x g).property⟩
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ)
    (ρ V : ℝ) (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2))
    (i : {j : Fin t // j ∉ promotions}) (p : P)
    (F : ({j : {j : Fin t // j ∉ promotions} // j ≠ i} → P) → ℝ)
end Edge
section Ghost
variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ) [∀ p, NeZero (n p)]
    (μ : P → ℝ) (q ρ V : ℝ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (b : Fin (B + 1)) (retained : Finset (Fin s.2.1.val)) (i : Fin b.val) (p : P)
    (F : ({j : Fin b.val // j ≠ i} → UnrestrictedResidueParticle n) → ℝ)
end Ghost
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullMixedLocalBirthAvoids (H : (g : Fin N) → Finset (P g))
    (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s) : Prop :=
  ∀ a z, fullMixedEventBirthLabel n S B A Δ D tag s e a = some z → z.2 ∉ H z.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullMixedLocalBirthDistinct (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s) : Prop :=
  ∀ a b z, fullMixedEventBirthLabel n S B A Δ D tag s e a = some z →
    fullMixedEventBirthLabel n S B A Δ D tag s e b = some z → a = b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_local_label (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s)
    (g : Fin N) (i : Fin B) (hi : i.val < (e.down g).1.val) :
    fullMixedEventBirthLabel n S B A Δ D (some (.inl j)) s e ⟨g, i⟩ =
      some ⟨g, ((e.down g).2.2 ⟨i.val, hi⟩).1⟩ := by
  unfold fullMixedEventBirthLabel
  rw [full_mixed_ghost_born_data n S B A Δ D j s e g i hi]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_local_label_some (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s)
    (g : Fin N) (i : Fin B) (z : (g : Fin N) × P g)
    (hz : fullMixedEventBirthLabel n S B A Δ D (some (.inl j)) s e ⟨g, i⟩ = some z) :
    ∃ hi : i.val < (e.down g).1.val, z = ⟨g, ((e.down g).2.2 ⟨i.val, hi⟩).1⟩ := by
  by_cases hi : i.val < (e.down g).1.val
  · rw [full_mixed_ghost_local_label n S B A Δ D j s e g i hi] at hz
    exact ⟨hi, (Option.some.inj hz).symm⟩
  · simp only [fullMixedEventBirthLabel, fullMixedEventBornData, dif_neg hi,
      Option.map_none] at hz
    cases hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_local_label (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
    (g : Fin N) (i : Fin (S k g)ᶜ.card) (hi : i ∉ (e.2 g).2.1) :
    fullMixedEventBirthLabel n S B A Δ D (some (.inr k)) s e ⟨g, i⟩ =
      some ⟨g, (e.2 g).2.2.2 ⟨i, hi⟩⟩ := by
  unfold fullMixedEventBirthLabel
  rw [full_mixed_edge_born_data n S B A Δ D k s e g i hi]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_local_label_some (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
    (g : Fin N) (i : Fin (S k g)ᶜ.card) (z : (g : Fin N) × P g)
    (hz : fullMixedEventBirthLabel n S B A Δ D (some (.inr k)) s e ⟨g, i⟩ = some z) :
    ∃ hi : i ∉ (e.2 g).2.1, z = ⟨g, (e.2 g).2.2.2 ⟨i, hi⟩⟩ := by
  by_cases hi : i ∈ (e.2 g).2.1
  · simp only [fullMixedEventBirthLabel, fullMixedEventBornData] at hz
    split_ifs at hz with h
    · cases hz
    · exact (h hi).elim
  · rw [full_mixed_edge_local_label n S B A Δ D k s e g i hi] at hz
    exact ⟨hi, (Option.some.inj hz).symm⟩
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_coordinate_actions_eq {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (A C : ∀ g, (BoundedOrderedState (P g) (Z g) (t g) B → ℂ) →
      BoundedOrderedState (P g) (Z g) (t g) B → ℂ)
    (hAC : ∀ g f, BoundedOrderedSymmetric f → A g f = C g f)
    (groups : Finset G) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteCoordinateFinsetAction A groups f = finiteCoordinateFinsetAction C groups f := by
  rw [← product_memory_projected_finset_eq A groups f hf,
    ← product_memory_projected_finset_eq C groups f hf]
  have he : (fun g h => A g (boundedMemorySymmetrize h)) =
      (fun g h => C g (boundedMemorySymmetrize h)) := by
    funext g h
    exact hAC g _ (boundedMemorySymmetrize_symmetric h)
  rw [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedCleanFactor {P : Type*} (n : P → ℕ)
    (Δ : ℤ) (ρ : ℝ) {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) : ℝ :=
  ρ ^ orderedPredicateCount (boundedOrderedTupleToFinite s.2) unrestrictedResidueHit *
    ρ ^ orderedPredicateCount
      (boundedOrderedTupleToFinite (unrestrictedBoundedCleanTarget n Δ s s.1).2)
        unrestrictedResidueHit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_product_clean_event_sum {G : Type*} [Fintype G] [dG : DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (t : G → ℕ) (B : ℕ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ e : UnrestrictedJointEvent n Δ D t B s,
      (∏ g, (if (e g).1 = ∅ ∧ (e g).2.1 = ∅ then
        unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (s g) (e g)
        else 0 : ℝ) : ℂ) * f (unrestrictedJointEventTarget n Δ D t B s e)) =
      (∏ g, (unrestrictedBoundedCleanFactor (n g) (Δ g) ρ (s g) : ℂ)) *
        ∑ target : (∀ g, Fin (t g) → P g),
          (∏ g, (∏ j, μ g (target g j) : ℝ) : ℂ) *
            f (fun g => unrestrictedBoundedCleanTarget (n g) (Δ g) (s g) (target g)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let E := fun g => UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B
  let w := fun g x (e : E g x) => if e.1 = ∅ ∧ e.2.1 = ∅ then
    unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B x e else 0
  let z := fun g => unrestrictedBoundedEventTarget (n g) (Δ g) (D g) (t g) B
  let E' := fun g (_ : BoundedOrderedState (P g) (UnrestrictedResidueParticle (n g)) (t g) B) =>
    Fin (t g) → P g
  let w' := fun g x (target : E' g x) => unrestrictedBoundedCleanFactor (n g) (Δ g) ρ x *
    ∏ j, μ g (target j)
  let z' := fun g x (target : E' g x) => unrestrictedBoundedCleanTarget (n g) (Δ g) x target
  have hlocal : ∀ g h, BoundedOrderedSymmetric h →
      finiteLocalEventAction E w z g h = finiteLocalEventAction E' w' z' g h := by
    intro g h hh
    funext x
    have he := unrestricted_bounded_clean_event_sum (n g) (Δ g) (D g) (μ g) ρ (V g)
      (t g) B (fun _ => 1) h hh x
    change (∑ e : E g x, (w g x e : ℂ) * h (z g x e)) = _
    calc
      _ = ∑ e : UnrestrictedBoundedEvent (n g) (Δ g) (D g) (t g) B x,
          (unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B x e : ℂ) *
            (if e.1 = ∅ ∧ e.2.1 = ∅ then 1 else 0) * h (z g x e) := by
        apply sum_congr rfl
        intro e _
        dsimp only [w]
        split_ifs <;> simp
      _ = _ := by
        rw [he]
        simp only [finiteLocalEventAction, w', z', unrestrictedBoundedCleanFactor,
          Complex.ofReal_mul, mul_one, mul_sum, mul_assoc]
        apply sum_congr
        · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
        · intro a _
          rfl
  have he := congrFun ((finite_product_event_eq_coordinate_action E w z f).trans
    ((product_memory_coordinate_actions_eq (finiteLocalEventAction E w z)
      (finiteLocalEventAction E' w' z') hlocal univ f hf).trans
      (finite_product_event_eq_coordinate_action E' w' z' f).symm)) s
  simp only [finiteProductEventAction, mul_one, w, z, E, E', w', z',
    Complex.ofReal_prod, Complex.ofReal_mul, prod_mul_distrib, mul_sum, mul_assoc] at he ⊢
  refine Eq.trans ?_ (he.trans ?_)
  all_goals
    apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro a _
      rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullSharedD {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (c : SharedActiveLabels (fun g => P g) (cleanFullSharedSlots (ell := ell) C))
    (aux : PhysicalAuxLabels P C) : ℕ :=
  ∏ g, ((∏ j, (c g j).val) * ∏ j : C g, (aux g j).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullSharedStep {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell : ℕ}
    (k : ℤ) (C : G → Finset (Fin J))
    (c : SharedActiveLabels (fun g => P g) (cleanFullSharedSlots (ell := ell) C))
    (aux : PhysicalAuxLabels P C) (d : PhysicalSharedLists Ps J) : ℤ :=
  (k * (cleanFullSharedD C c aux : ℤ)) * (physicalSharedProduct d : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullShared_label_product {G : Type*} {P : G → Finset ℕ}
    {J ell : ℕ} (C : G → Finset (Fin J)) (source : RepeatedBigLists P J ell) (g : G) :
    (∏ j : Fin (cleanFullSharedSlots (ell := ell) C g).card,
      (source g (finSumFinEquiv.symm
        (((cleanFullSharedSlots C g).equivFin.symm j).val))).val) =
      ∏ j ∈ univ \ C g, (source g (Sum.inl j)).val := by
  calc
    _ = ∏ j : cleanFullSharedSlots (ell := ell) C g,
        (source g (finSumFinEquiv.symm j.val)).val :=
      Equiv.prod_comp (cleanFullSharedSlots C g).equivFin.symm
        (fun j => (source g (finSumFinEquiv.symm j.val)).val)
    _ = ∏ j ∈ cleanFullSharedSlots (ell := ell) C g,
        (source g (finSumFinEquiv.symm j)).val :=
      prod_coe_sort (cleanFullSharedSlots (ell := ell) C g)
        (fun j => (source g (finSumFinEquiv.symm j)).val)
    _ = _ := by
      simp only [cleanFullSharedSlots, physicalSharedSlots, prod_map,
        Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Function.Embedding.inl_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullSharedD_split {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ} (C : G → Finset (Fin J))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p)
    (aux : PhysicalAuxLabels P C) :
    cleanFullSharedD C
      (productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).1 aux = repeatedBigD C source aux := by
  unfold cleanFullSharedD repeatedBigD
  apply prod_congr rfl
  intro g _
  congr 1
  exact cleanFullShared_label_product C source g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullSharedStep_split {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    (k : ℤ) (C : G → Finset (Fin J))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p)
    (aux : PhysicalAuxLabels P C) (d : PhysicalSharedLists Ps J) :
    cleanFullSharedStep k C
      (productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).1 aux d =
      cleanHybridStep k C source aux d := by
  rw [cleanFullSharedStep, cleanFullSharedD_split, cleanHybridStep]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostSkeletonAbsMass {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s) : ℝ :=
  if productTotalMemory s ≤ B ∧
      (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2) ≤ B then
    ∏ g, boundedGhostSkeletonAbsMass (A g) (D g) (t g) B (s g) (sk g).1 (sk g).2
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_skeleton_abs_mass_nonneg {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s) :
    0 ≤ coupledGhostSkeletonAbsMass A D t B s sk := by
  unfold coupledGhostSkeletonAbsMass
  split_ifs
  · exact prod_nonneg fun g _ => bounded_ghost_skeleton_abs_mass_nonneg _ _ _ _ _ _ _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_skeleton_weight_factor {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D C ν : ∀ g, Z g → ℝ) (hν : ∀ g z, 0 ≤ ν g z)
    (t : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z t B)
    (sk : CoupledGhostSkeleton t B s) (births : CoupledGhostSamples t B s sk) :
    |coupledGhostJointEventWeight A D C ν t B s
      ((coupledGhostSkeletonEquiv t B s).symm ⟨sk, births⟩)| =
      coupledGhostSkeletonAbsMass A D t B s sk *
        ∏ i : CoupledGhostSampleIndex t B s sk, |C i.1 (births i)| * ν i.1 (births i) := by
  unfold coupledGhostJointEventWeight coupledGhostSkeletonAbsMass
  rw [coupled_ghost_skeleton_target_memory]
  split_ifs
  · rw [abs_prod, Fintype.prod_sigma]
    change (∏ g, |boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) B (s g)
      ⟨(sk g).1, (sk g).2, fun j => births ⟨g, j⟩⟩|) = _
    simp_rw [bounded_ghost_event_abs_factor _ _ _ _ (hν _)]
    exact prod_mul_distrib
  · simp only [abs_zero, zero_mul]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {G : Type*} [Fintype G] {P : G → Type*} (n : ∀ g, P g → ℕ)
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (ρ : ℝ) (V : G → ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveEdgeSkeletonAbsMass : ℝ :=
  let c := (productActiveMemorySplit S B s).1
  let r := (productActiveMemorySplit S B s).2
  |ω c sk.1| * (if productTotalMemory r ≤ B ∧
      (∑ g, unrestrictedSkeletonOutputCount (n g) (Δ c sk.1 g) (D c sk.1 g)
        (S g)ᶜ.card B (r g) (sk.2 g)) ≤ B then
    ∏ g, |unrestrictedBoundedSkeletonMass (n g) (Δ c sk.1 g) (D c sk.1 g)
      ρ (V g) (S g)ᶜ.card B (r g) (sk.2 g).1 (sk.2 g).2.1 (sk.2 g).2.2|
  else 0)
end Full
end Bounty
end
end
