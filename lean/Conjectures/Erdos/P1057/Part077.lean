import Conjectures.Erdos.P1057.Part076

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} [Fintype S] [Fintype G] [DecidableEq G] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapSupportEquiv_target (k : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b)
    (e : {e : PhysicalMixedWordEvent n shared b A Δ D k s //
      physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e ≠ 0}) :
    physicalSmallBigCapEmbed h (physicalMixedWordTarget n shared b A Δ D kbig k s e.val) =
      physicalMixedWordTarget n shared B A Δ D kbig k (physicalSmallBigCapEmbed h s)
        (physicalMixedWordCapSupportEquiv n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e).val := by
  exact (physicalMixedWordCapEmbed_target n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s e.val e.property).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physicalMixedWordCapSupportEquiv_weight (k : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b)
    (e : {e : PhysicalMixedWordEvent n shared b A Δ D k s //
      physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e ≠ 0}) :
    physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge k (physicalSmallBigCapEmbed h s)
        (physicalMixedWordCapSupportEquiv n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e).val =
      physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge k s e.val := by
  exact physicalMixedWordCapEmbed_weight_of_ne_zero n shared A Δ D h kbig ω μ qghost ρ V Vs qedge k s hs e.val e.property
end
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (h : b ≤ B) (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedCapWeight :=
  physicalMixedWordWeight (Ps := fun s : ↥groupsᶜ => P s.val) (ell := ell) (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_local_phase_cap
    (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (H : (g : Fin M) → Finset (P (e.symm g).val))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (a : PhysicalRootMixedEvent groups e patterns C k tag s)
    (hw : physicalRootMixedCapWeight groups e patterns C k V q β retention ρ tag s a ≠ 0) :
    physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis tag H (physicalSmallBigCapEmbed h s)
      (physicalMixedWordCapEmbed (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h tag s a) =
      physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis tag H s a := by
  have hp := physical_mixed_big_projection_weight_ne_zero (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) b
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) tag s a hw
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      exact physical_effective_combined_phase_cap hPs hPb hdis
        (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
        (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => physicalSharedPrefix key.2.2.1)
        (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => k (n - key.1.val) key.2.1.val) h
        (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β ρ (fun g => V (e.symm g).val) retention (fun _ => 0)
        (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
        _ H s.2 _ hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_birth_update_cap
    (tag : Option (Fin (n + 2) ⊕ Fin (n + 1)))
    (H : (g : Fin M) → Finset (P (e.symm g).val))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (a : PhysicalRootMixedEvent groups e patterns C k tag s)
    (hw : physicalRootMixedCapWeight groups e patterns C k V q β retention ρ tag s a ≠ 0) :
    physicalRootMixedBirthUpdate (n := n) groups e patterns C k tag H (physicalSmallBigCapEmbed h s)
      (physicalMixedWordCapEmbed (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h tag s a) =
      physicalRootMixedBirthUpdate (n := n) groups e patterns C k tag H s a := by
  have hp := physical_mixed_big_projection_weight_ne_zero (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) b
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) tag s a hw
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      exact full_mixed_ledger_update_cap (fun g (p : P (e.symm g).val) => p.val)
        (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => physicalFullSharedIndices (ell := ell) (C key.2.1.val (e.symm g).val))
        (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val))
        (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) => physicalMixedEdgeDelta (fun g => C key.2.1.val (e.symm g).val) (k (n - key.1.val) key.2.1.val) (physicalSharedPrefix key.2.2.1))
        (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) => physicalMixedEdgeD (fun g => C key.2.1.val (e.symm g).val) (physicalSharedPrefix key.2.2.1)) h
        (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) _ H s.2 _ hp
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_invariant_equiv
    {K L X Y : Type*} (E : K → X → Type*) (F : K → Y → Type*)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a, P (t k x a))
    (δ : ∀ k x, P x → E k x ≃ F k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a) = u k (e x) (δ k x hx a))
    (v : ∀ k, L → (x : X) → E k x → L)
    (w : ∀ k, L → (y : Y) → F k y → L)
    (hv : ∀ k l x (hx : P x) a, w k l (e x) (δ k x hx a) = v k l x a)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (phase' : ∀ k, L → (y : Y) → F k y → ℂ)
    (hp : ∀ k l x (hx : P x) a, phase' k l (e x) (δ k x hx a) = phase k l x a)
    (ks : List K) (l : L) (x : X) (hx : P x) (p : FiniteEventPath E t ks x) :
    deterministicLedgerPhase F u w phase' ks l (e x)
        (finiteInvariantPathEquiv E F t u e P closed δ ht ks x hx p) =
      deterministicLedgerPhase E t v phase ks l x p := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change phase' k l (e x) (δ k x hx a) *
      deterministicLedgerPhase F u w phase' ks (w k l (e x) (δ k x hx a)) _
        (cast (congrArg (FiniteEventPath F u ks) (ht k x hx a))
          (finiteInvariantPathEquiv E F t u e P closed δ ht ks (t k x a) (closed k x hx a) p)) = _
    rw [hp, hv, deterministic_ledger_phase_cast F u w phase' ks _ (ht k x hx a), ih]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_selected_forget
    {K L X : Type*} (E : K → X → Type*) (t : ∀ k x, E k x → X)
    (Q : ∀ k x, E k x → Prop)
    (v : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (ks : List K) (l : L) (x : X)
    (p : FiniteEventPath (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q) ks x) :
    deterministicLedgerPhase E t v phase ks l x (finiteSelectedPathForget E t Q ks x p) =
      deterministicLedgerPhase (FiniteSelectedEvent E Q) (finiteSelectedTarget E t Q)
        (fun k l x a => v k l x a.val) (fun k l x a => phase k l x a.val) ks l x p := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact congrArg (phase k l x a.val * ·) (ih _ _ p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_nonzero_lift
    {K L X : Type*} (E : K → X → Type*) (t : ∀ k x, E k x → X)
    (w : ∀ k x, E k x → ℝ)
    (v : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E t ks x)
    (hp : finiteEventPathWeight E t w ks x p ≠ 0) :
    deterministicLedgerPhase (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w)
        (fun k l x a => v k l x a.val) (fun k l x a => phase k l x a.val)
        ks l x (finiteNonzeroPathLift E t w ks x p hp) =
      deterministicLedgerPhase E t v phase ks l x p := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    exact congrArg (phase k l x a * ·) (ih _ _ p (mul_ne_zero_iff.mp hp).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_supported_path_phase_ledger
    {K L X Y : Type*} (E : K → X → Type*) (F : K → Y → Type*)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (weight : ∀ k x, E k x → ℝ) (Q : ∀ k y, F k y → Prop)
    (e : X → Y) (P : X → Prop)
    (closed : ∀ k x, P x → ∀ a : FiniteNonzeroEvent E weight k x, P (t k x a.val))
    (δ : ∀ k x, P x → FiniteNonzeroEvent E weight k x ≃ FiniteSelectedEvent F Q k (e x))
    (ht : ∀ k x (hx : P x) a, e (t k x a.val) = u k (e x) (δ k x hx a).val)
    (v : ∀ k, L → (x : X) → E k x → L)
    (w : ∀ k, L → (y : Y) → F k y → L)
    (hv : ∀ k l x (hx : P x) a, w k l (e x) (δ k x hx a).val = v k l x a.val)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (phase' : ∀ k, L → (y : Y) → F k y → ℂ)
    (hphase : ∀ k l x (hx : P x) a, phase' k l (e x) (δ k x hx a).val = phase k l x a.val)
    (ks : List K) (l : L) (x : X) (hx : P x) (p : FiniteEventPath E t ks x)
    (hp : finiteEventPathWeight E t weight ks x p ≠ 0) :
    finiteSupportedPathPhase E F t u weight Q e P closed δ ht ks
      (fun y p => deterministicLedgerPhase F u w phase' ks l y p) x p =
      deterministicLedgerPhase E t v phase ks l x p := by
  unfold finiteSupportedPathPhase
  rw [dif_pos hx, dif_pos hp]
  dsimp only
  erw [deterministic_ledger_phase_selected_forget]
  erw [deterministic_ledger_phase_invariant_equiv
    (FiniteNonzeroEvent E weight) (FiniteSelectedEvent F Q)
    (finiteNonzeroTarget E t weight) (finiteSelectedTarget F u Q)
    e P closed δ ht (fun k l x a => v k l x a.val) (fun k l y a => w k l y a.val)
    hv (fun k l x a => phase k l x a.val) (fun k l y a => phase' k l y a.val) hphase]
  exact deterministic_ledger_phase_nonzero_lift E t weight v phase ks l x p hp
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordCapPhase
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ) :
    ∀ s, PhysicalMixedWordPath (ell := ell) n shared b A Δ D kbig steps s → ℂ :=
  finiteSupportedPathPhase
    (PhysicalMixedWordEvent (V := H) (ell := ell) n shared b A Δ D) (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared b A Δ D kbig)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge)
    (finiteSafeEventPredicate (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge)
      (fun s => productTotalMemory s.2) b)
    (physicalSmallBigCapEmbed h) (fun s => productTotalMemory s.2 ≤ b)
    (fun k s hs e => physicalMixedWord_supported_target n shared A Δ D
      kbig ω μ qghost ρ V Vs qedge k s hs e.val e.property)
    (physicalMixedWordCapSupportEquiv n shared A Δ D h kbig ω μ qghost ρ V Vs qedge)
    (physicalMixedWordCapSupportEquiv_target n shared A Δ D h kbig ω μ qghost ρ V Vs qedge)
    steps phase
variable [Fintype I] [∀ g p, NeZero (n g p)] [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_cap_path_action
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) :
    physicalMixedWordPathAction n shared b A Δ D kbig ω μ qghost ρ V Vs qedge steps
        (physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase)
        (fun s => f (physicalSmallBigCapEmbed h s)) s =
      physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps
        (fun s p => if physicalMixedWordPeak n shared B A Δ D kbig steps s p ≤ b then phase s p else 0)
        f (physicalSmallBigCapEmbed h s) := by
  let _ : ∀ (k : Option (H ⊕ K)) s, Fintype (PhysicalMixedWordEvent (V := H) (ell := ell) n shared b A Δ D k s) :=
    physicalMixedWordEventFintype (V := H) (ell := ell) n shared b A Δ D
  let _ : ∀ (k : Option (H ⊕ K)) s, Fintype (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D k s) :=
    physicalMixedWordEventFintype (V := H) (ell := ell) n shared B A Δ D
  exact finite_safe_path_action_transport
    (PhysicalMixedWordEvent (V := H) (ell := ell) n shared b A Δ D) (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared b A Δ D kbig)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared b A Δ D kbig ω μ qghost ρ V Vs qedge)
    (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge)
    (fun s => productTotalMemory s.2) b (physicalSmallBigCapEmbed h) (fun s => productTotalMemory s.2 ≤ b)
    (fun k s hs e => physicalMixedWord_supported_target n shared A Δ D
      kbig ω μ qghost ρ V Vs qedge k s hs e.val e.property)
    (physicalMixedWordCapSupportEquiv n shared A Δ D h kbig ω μ qghost ρ V Vs qedge)
    (physicalMixedWordCapSupportEquiv_target n shared A Δ D h kbig ω μ qghost ρ V Vs qedge)
    (physicalMixedWordCapSupportEquiv_weight n shared A Δ D h kbig ω μ qghost ρ V Vs qedge)
    steps phase f s hs hs
end
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (h : b ≤ B) (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootTransportedMixedPhase :=
  physicalMixedWordCapPhase (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_phase_cap
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (hs : productTotalMemory s.2 ≤ b)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s)
    (hw : finiteEventPathWeight (PhysicalRootMixedEvent (B := b) groups e patterns C k) (physicalRootMixedTarget (B := b) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s path ≠ 0) :
    physicalRootTransportedMixedPhase groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis s path =
      physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path := by
  have hh := finite_supported_path_phase_ledger
    (PhysicalRootMixedEvent (B := b) groups e patterns C k) (PhysicalRootMixedEvent (B := B) groups e patterns C k)
    (physicalRootMixedTarget (B := b) groups e patterns C k) (physicalRootMixedTarget (B := B) groups e patterns C k)
    (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ)
    (finiteSafeEventPredicate (PhysicalRootMixedEvent (B := B) groups e patterns C k) (physicalRootMixedTarget (B := B) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ (B := B)) (fun t => productTotalMemory t.2) b)
    (physicalSmallBigCapEmbed h) (fun t => productTotalMemory t.2 ≤ b)
    (fun tag t ht a => physicalMixedWord_supported_target (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q) tag t ht a.val a.property)
    (physicalMixedWordCapSupportEquiv (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q))
    (physicalMixedWordCapSupportEquiv_target (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q))
    (physicalRootMixedBirthUpdate (n := n) groups e patterns C k (B := b)) (physicalRootMixedBirthUpdate (n := n) groups e patterns C k (B := B))
    (fun tag H t _ a => physical_root_mixed_birth_update_cap groups e patterns C k h V q β retention ρ tag H t a.val a.property)
    (physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis (B := b)) (physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis (B := B))
    (fun tag H t _ a => physical_root_mixed_local_phase_cap groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis tag H t a.val a.property)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (fullActiveInitialLedger s.2) s hs path hw
  unfold physicalRootTransportedMixedPhase physicalMixedWordCapPhase finiteSupportedPathPhase
  erw [dif_pos hs, dif_pos hw]
  dsimp only
  erw [physical_root_mixed_phase_history, physical_root_mixed_phase_history]
  unfold physicalRootMixedHistory
  unfold finiteSupportedPathPhase at hh
  erw [dif_pos hs, dif_pos hw] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_phase_cap_weighted
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (hs : productTotalMemory s.2 ≤ b)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) :
    (finiteEventPathWeight (PhysicalRootMixedEvent (B := b) groups e patterns C k) (physicalRootMixedTarget (B := b) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s path : ℂ) *
      physicalRootTransportedMixedPhase groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis s path =
    (finiteEventPathWeight (PhysicalRootMixedEvent (B := b) groups e patterns C k) (physicalRootMixedTarget (B := b) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s path : ℂ) *
      physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path := by
  by_cases hw : finiteEventPathWeight (PhysicalRootMixedEvent (B := b) groups e patterns C k) (physicalRootMixedTarget (B := b) groups e patterns C k)
    (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s path = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · rw [physical_root_mixed_phase_cap groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis s hs path hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_phase_cap_action
    [∀ tag s, Fintype (PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := b) groups e patterns C k tag s)]
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (hs : productTotalMemory s.2 ≤ b)
    (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e → ℂ) :
    finiteEventPathAction (PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := b) groups e patterns C k)
      (physicalRootMixedTarget (B := b) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalRootTransportedMixedPhase groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis) F s =
    finiteEventPathAction (PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := b) groups e patterns C k)
      (physicalRootMixedTarget (B := b) groups e patterns C k)
      (physicalRootMixedCapWeight groups e patterns C k V q β retention ρ)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis) F s := by
  unfold finiteEventPathAction
  apply Finset.sum_congr rfl
  intro path _
  exact congrArg (fun z : ℂ => z * F (finiteEventPathTerminal
    (PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := b) groups e patterns C k)
    (physicalRootMixedTarget (B := b) groups e patterns C k)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) s path))
    (physical_root_mixed_phase_cap_weighted groups e patterns C hC k h V q ζ K θ β retention ρ hPs hPb hdis s hs path)
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qedge : K → ℝ)
variable [Fintype I] [∀ g p, NeZero (n g p)] [∀ i, Fintype (A i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordCapDifferenceValue
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)) : ℂ :=
  physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps phase f
      (physicalSmallBigCapEmbed h s) -
    physicalMixedWordPathAction n shared b A Δ D kbig ω μ qghost ρ V Vs qedge steps
      (physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase)
      (fun x => f (physicalSmallBigCapEmbed h x)) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_cap_difference_normalize
    (steps : List (Option (H ⊕ K)))
    (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
    (c : ℝ) (hphase : ∀ s p, ‖phase s p‖ ≤ c)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)) :
    physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase f s =
      (c : ℂ) * physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
        steps (fun s p => phase s p / (c : ℂ)) f s := by
  let : ∀ (tag : Option (H ⊕ K)) s,
      Fintype (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype (V := H) (J := J) (ell := ell) n shared B A Δ D
  let : ∀ (tag : Option (H ⊕ K)) s,
      Fintype (PhysicalMixedWordEvent (V := H) (J := J) (ell := ell) n shared b A Δ D tag s) :=
    physicalMixedWordEventFintype (V := H) (J := J) (ell := ell) n shared b A Δ D
  have hp : physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase =
      fun s p => (c : ℂ) * physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps
        (fun s p => phase s p / (c : ℂ)) s p := by
    funext s p
    exact (by
      unfold physicalMixedWordCapPhase finiteSupportedPathPhase
      split_ifs
      · exact (real_bound_mul_div_eq (hphase _ _)).symm
      · simp only [mul_zero]
      · simp only [mul_zero]
    )
  unfold physicalMixedWordCapDifferenceValue
  rw [hp]
  unfold physicalMixedWordPathAction
  rw [finite_event_path_phase_normalize _ _ _ _ phase c hphase,
    finite_event_path_phase_mul]
  ring
variable [∀ p : PhysicalPrime Ps, NeZero p.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_cap_energy_envelope
    (steps : List (Option (H ⊕ K)))
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (L : ℕ) (Denergy : ℝ)
    (henergy : ∀ phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ,
      (∀ s p, ‖phase s p‖ ≤ 1) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (fun s => if productTotalMemory s.2 ≤ L then
          physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
            steps phase f s else 0) ≤ Denergy)
    (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
    (c : ℝ) (hc : 0 ≤ c) (hphase : ∀ s p, ‖phase s p‖ ≤ c) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (fun s => if productTotalMemory s.2 ≤ L then
        physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
          steps phase f s else 0) ≤ c ^ 2 * Denergy := by
  have he := henergy (fun s p => phase s p / (c : ℂ))
    (fun s p => norm_div_real_bound_le_one hc (hphase s p))
  have hfun : (fun s => if productTotalMemory s.2 ≤ L then
        physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
          steps phase f s else 0) =
      fun s => (c : ℂ) * (if productTotalMemory s.2 ≤ L then
        physicalMixedWordCapDifferenceValue n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
          steps (fun s p => phase s p / (c : ℂ)) f s else 0) := by
    funext s
    split_ifs
    · exact physical_mixed_word_cap_difference_normalize n shared A Δ D h kbig ω μ qghost ρ V Vs qedge
        steps phase c hphase f s
    · simp only [mul_zero]
  rw [hfun, ← physical_small_big_energy_eq, finiteWeightedEnergy_const_mul,
    physical_small_big_energy_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg c)
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_scalar_cap_difference_eq
    (h : b ≤ B)
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e)
    (hs : productTotalMemory s.2 ≤ b) :
    letI : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    physicalRootScalarVectorAction (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis (physicalSmallBigCapEmbed h s) -
      physicalRootScalarVectorAction (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis s =
    physicalMixedWordCapDifferenceValue (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalRootMixedPhase (B := B) groups e patterns C hC k V ζ K θ
      (fun g p => β ⟨(e.symm g).val, p⟩) ρ
      (fun s => hP s.val) (fun g => hP (e.symm g).val)
      (physical_root_group_pools_disjoint groups e hdis))
    (fun s => fullMemoryVacuum s.2) s := by
  let : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let : ∀ tag s, Fintype (PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := b)
      groups e patterns C k tag s) :=
    physicalMixedWordEventFintype (ell := ell)
      (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) b
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
  rw [physical_root_scalar_vector_action_unfold,
    physical_root_scalar_vector_action_unfold]
  unfold physicalMixedWordCapDifferenceValue
  congr 1
  exact (physical_root_mixed_phase_cap_action groups e patterns C hC k h V q ζ K θ
    (fun g p => β ⟨(e.symm g).val, p⟩)
    (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ
    (fun s => hP s.val) (fun g => hP (e.symm g).val)
    (physical_root_group_pools_disjoint groups e hdis) s hs
    (fun t => fullMemoryVacuum t.2)).symm
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_norm_bound
    {K L X : Type*} (E : K → X → Type*)
    (target : ∀ k x, E k x → X) (update : ∀ k, L → (x : X) → E k x → L)
    (phase : ∀ k, L → (x : X) → E k x → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hphase : ∀ k l x e, ‖phase k l x e‖ ≤ H)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E target ks x) :
    ‖deterministicLedgerPhase E target update phase ks l x p‖ ≤ H ^ ks.length := by
  induction ks generalizing l x with
  | nil => simp only [deterministicLedgerPhase, norm_one, List.length_nil, pow_zero, le_refl]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    simp only [deterministicLedgerPhase, norm_mul, List.length_cons, pow_succ]
    calc
      _ ≤ H * H ^ ks.length := mul_le_mul (hphase k l x e)
        (ih _ _ p) (norm_nonneg _) hH
      _ = _ := mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_coefficient_norm_bound
    {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (before after C : Fin N → Finset (Fin J)) (ζ : ℝ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (H : ℝ) (hH : 0 ≤ H) (hK : ∀ L R a, ‖K L R a‖ ≤ H)
    (s t : (g : Fin N) → Fin (J + ell) → ↥(P g)) (a : PhysicalAuxLabels P C) :
    ‖physicalActiveCoefficient before after C ζ K s t a‖ ≤ H := by
  unfold physicalActiveCoefficient
  split_ifs
  · rw [norm_mul, physical_phase_norm, mul_one]
    exact hK _ _ _
  all_goals simpa only [norm_zero] using hH
section Combined
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (H : ℝ) (hH : 1 ≤ H) (hcoeff : ∀ j L R a, ‖coeff j L R a‖ ≤ H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hH hcoeff in
theorem physical_full_key_coefficient_norm_bound
    (tag : Option (I ⊕ K)) (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) :
    ‖physicalFullKeyCoefficientPhase C k ζ coeff tag x e‖ ≤ H := by
  cases tag with
  | none => simpa only [physicalFullKeyCoefficientPhase, norm_one] using hH
  | some tag => cases tag with
    | inl j => simpa only [physicalFullKeyCoefficientPhase, norm_one] using hH
    | inr j =>
      exact physical_active_coefficient_norm_bound _ _ _ _ _ H (le_trans zero_le_one hH)
        (hcoeff j) _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hH hcoeff in
theorem physical_full_combined_phase_norm_bound
    (tag : Option (I ⊕ K)) (ledger : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (ledger, x)) :
    ‖physicalFullCombinedPhase C k ω β ρ V ζ coeff tag ledger x e‖ ≤ H := by
  rw [physicalFullCombinedPhase, norm_mul]
  exact (mul_le_mul (physical_full_ledger_event_phase_norm_le C k ω β ρ V tag (ledger, x) e)
    (physical_full_key_coefficient_norm_bound C k ζ coeff H hH hcoeff tag x e)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul H)
end Combined
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_key_coefficient_norm_bound
    (H : ℝ)
    (hK : ∀ t < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H)
    (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)))
    (L R : PhysicalMarkLists (fun g => P (e.symm g).val) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g).val)
      (fun g => C key.2.1.val (e.symm g).val)) :
    ‖physicalRootKeyCoefficient groups e patterns C hC ζ k K θ key L R a‖ ≤ H := by
  unfold physicalRootKeyCoefficient physicalGroupReindexedCoefficient
    physicalCoupledBigCoefficient physicalLocalFourierCoefficient
  simp only [norm_mul, physical_phase_norm, mul_one]
  have hp : ∀ θ h, ‖physicalReturnPhase θ h‖ = 1 := by
    intro θ h
    unfold physicalReturnPhase
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hp, mul_one]
  exact hK _ (by omega) _ key.2.1.property _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_local_phase_norm_bound
    (H : ℝ) (hH : 1 ≤ H)
    (hK : ∀ t < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H) :
    ∀ tag ledger x event,
      ‖physicalRootMixedLocalPhase (n := n) (B := B) groups e patterns C hC k V ζ K θ β ρ
        hPs hPb hdis tag ledger x event‖ ≤ H := by
  intro tag ledger x event
  unfold physicalRootMixedLocalPhase physicalMixedBigEventPullback
    physicalRootPlannedLocalPhase physicalRootEffectiveLocalPhase
  dsimp only
  apply physical_full_combined_phase_norm_bound
  · exact hH
  · intro key L R a
    exact physical_root_key_coefficient_norm_bound groups e patterns C hC k ζ K θ H hK key L R a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_phase_norm_bound
    (H : ℝ) (hH : 1 ≤ H)
    (hK : ∀ t < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H)
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (path : PhysicalRootMixedPath (n := n) groups e patterns C k s) :
    ‖physicalRootMixedPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis s path‖ ≤
      H ^ (4 * (n + 1) + 1) := by
  rw [physical_root_mixed_phase_history]
  unfold physicalRootMixedHistory
  have h := deterministic_ledger_phase_norm_bound
    (PhysicalRootMixedEvent groups e patterns C k)
    (physicalRootMixedTarget groups e patterns C k)
    (physicalRootMixedBirthUpdate (n := n) groups e patterns C k)
    (physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis)
    H (le_trans zero_le_one hH)
    (physical_root_mixed_local_phase_norm_bound groups e patterns C hC k V ζ K θ β ρ
      hPs hPb hdis H hH hK) _ (fullActiveInitialLedger s.2) s path
  simpa only [List.length_map, List.length_range] using h
end Root
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qedge : K → ℝ)
variable [Fintype I] [∀ g p, NeZero (n g p)] [∀ i, Fintype (A i)]
  (steps : List (Option (H ⊕ K)))
  (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
  (f : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_cap_difference
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b))
    (hs : productTotalMemory s.2 ≤ b) :
    physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps phase f (physicalSmallBigCapEmbed h s) -
      physicalMixedWordPathAction n shared b A Δ D kbig ω μ qghost ρ V Vs qedge steps
        (physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase)
        (fun s => f (physicalSmallBigCapEmbed h s)) s =
      physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps
        (fun s p => if b < physicalMixedWordPeak n shared B A Δ D kbig steps s p then phase s p else 0)
        f (physicalSmallBigCapEmbed h s) := by
  rw [physical_mixed_word_cap_path_action n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase f s hs]
  let _ : ∀ (k : Option (H ⊕ K)) s, Fintype (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D k s) :=
    physicalMixedWordEventFintype (V := H) (ell := ell) n shared B A Δ D
  exact finite_event_path_action_sub_safe (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ V Vs qedge)
    (fun s => productTotalMemory s.2) b steps phase f (physicalSmallBigCapEmbed h s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_cap_difference_mask
    (inputCap : ℕ) (hIb : inputCap ≤ b)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b)) :
    (if productTotalMemory s.2 ≤ inputCap then
      physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps phase f (physicalSmallBigCapEmbed h s) -
        physicalMixedWordPathAction n shared b A Δ D kbig ω μ qghost ρ V Vs qedge steps
          (physicalMixedWordCapPhase n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase)
          (fun s => f (physicalSmallBigCapEmbed h s)) s
      else 0) =
      physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ V Vs qedge steps
        (fun s p => if productTotalMemory s.2 ≤ inputCap ∧
          b < physicalMixedWordPeak n shared B A Δ D kbig steps s p then phase s p else 0)
        f (physicalSmallBigCapEmbed h s) := by
  by_cases hs : productTotalMemory s.2 ≤ inputCap
  · rw [if_pos hs, physical_mixed_word_cap_difference n shared A Δ D h kbig ω μ qghost ρ V Vs qedge steps phase f s (hs.trans hIb)]
    unfold physicalMixedWordPathAction finiteEventPathAction
    apply sum_congr rfl
    intro p _
    simp only [physicalSmallBigCapEmbed, productStateCapEmbed_totalMemory, hs, true_and]
    rfl
  · rw [if_neg hs]
    unfold physicalMixedWordPathAction finiteEventPathAction
    simp only [physicalSmallBigCapEmbed, productStateCapEmbed_totalMemory, hs, false_and, if_false, mul_zero, zero_mul, sum_const_zero]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedWordEventBirthCount :
    ∀ (tag : Option (H ⊕ K)) (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)),
      PhysicalMixedWordEvent n shared B A Δ D tag s → ℕ
  | none, _, _ => 0
  | some (.inl _), _, e => ∑ g, (e g).1.val
  | some (.inr _), _, _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordPathBirthCount (steps : List (Option (H ⊕ K)))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (p : PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s) : ℕ :=
  finiteEventPathCount (PhysicalMixedWordEvent n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordEventBirthCount n shared B A Δ D) steps s p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_mixed_word_event_memory_le (T : ℕ) (ht : ∀ k g, (shared k g)ᶜ.card ≤ T)
    (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) :
    productTotalMemory (physicalMixedWordTarget n shared B A Δ D kbig tag s e).2 ≤
      productTotalMemory s.2 + physicalMixedWordEventBirthCount n shared B A Δ D tag s e +
        fullMemoryEdgeIndicator tag * (T * Fintype.card G) := by
  cases tag with
  | none =>
    simpa only [physicalMixedWordTarget, physicalMixedWordEventBirthCount,
      fullMemoryEdgeIndicator, Nat.add_zero, Nat.zero_mul] using
      (fullActivePermutation_total_memory e.2 s.2).le
  | some tag =>
    cases tag with
    | inl j =>
      exact (coupledGhostJointEventTarget_memory_le M B s.2 e).trans (by simp only
        [physicalMixedWordEventBirthCount, fullMemoryEdgeIndicator, Nat.zero_mul, Nat.add_zero, le_refl])
    | inr k =>
      have he := fullActiveEdgeEventTarget_memory_le n (fun _ : Unit => shared e.1) B
        (fun _ _ => Unit)
        (fun _ c _ => Δ k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
        (fun _ c _ => D k e.1 (physicalSharedPrefix s.1.2) c e.2.1)
        () s.2 e.2.2.2
      have hc : (∑ g, (shared e.1 g)ᶜ.card) ≤ T * Fintype.card G := by
        calc
          _ ≤ ∑ _g : G, T := sum_le_sum fun g _ => ht e.1 g
          _ = _ := by simp only [sum_const, card_univ, smul_eq_mul, mul_comm]
      exact he.trans (by simpa only [physicalMixedWordEventBirthCount, fullMemoryEdgeIndicator,
        Nat.add_zero, Nat.one_mul] using Nat.add_le_add_left hc (productTotalMemory s.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_mixed_word_path_peak_le (T : ℕ) (ht : ∀ k g, (shared k g)ᶜ.card ≤ T)
    (steps : List (Option (H ⊕ K)))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (p : PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s) :
    physicalMixedWordPeak n shared B A Δ D kbig steps s p ≤
      productTotalMemory s.2 + physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p +
        fullMemoryEdgeCount steps * (T * Fintype.card G) := by
  induction steps generalizing s with
  | nil =>
    simp only [physicalMixedWordPeak, finiteEventPathMaximum, physicalMixedWordPathBirthCount,
      finiteEventPathCount, fullMemoryEdgeCount, List.map_nil, List.sum_nil,
      Nat.add_zero, Nat.zero_mul, le_refl]
  | cons tag steps ih =>
    rcases p with ⟨e, p⟩
    have he := physical_mixed_word_event_memory_le n shared B A Δ D kbig T ht tag s e
    have hp := ih (physicalMixedWordTarget n shared B A Δ D kbig tag s e) p
    change max (productTotalMemory s.2)
      (physicalMixedWordPeak n shared B A Δ D kbig steps _ p) ≤
        productTotalMemory s.2 +
          (physicalMixedWordEventBirthCount n shared B A Δ D tag s e +
            physicalMixedWordPathBirthCount n shared B A Δ D kbig steps _ p) +
          (fullMemoryEdgeIndicator tag + fullMemoryEdgeCount steps) * (T * Fintype.card G)
    rw [add_mul]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_mixed_word_exceeds_implies_births
    (T : ℕ) (ht : ∀ k g, (shared k g)ᶜ.card ≤ T)
    (steps : List (Option (H ⊕ K)))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (p : PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s) (threshold : ℕ)
    (hlarge : threshold < physicalMixedWordPeak n shared B A Δ D kbig steps s p) :
    threshold + 1 - productTotalMemory s.2 - fullMemoryEdgeCount steps * (T * Fintype.card G) ≤
      physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p := by
  have he := physical_mixed_word_path_peak_le n shared B A Δ D kbig T ht steps s p
  omega
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall a : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physical_mixed_word_ghost_scale_event (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) :
    physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
        V (fun g => a * V g) Vs qsmall tag s e =
      a ^ physicalMixedWordEventBirthCount n shared B A Δ D tag s e *
        physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) tag s e := by
  cases tag with
  | none => simp only [physicalMixedWordVaryingGhostWeight, physicalMixedWordEventBirthCount,
      pow_zero, one_mul]
  | some tag =>
    cases tag with
    | inl j =>
      change coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) (qghost j) ρ)
          (fun g => physicalGhostTermination (n g) (qghost j) ρ)
          (fun g z => physicalGhostBirth (n g) (qghost j) ρ (a * V g) z)
          (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e =
        a ^ (∑ g, (e g).1.val) *
          coupledGhostJointEventWeight
            (fun g => physicalGhostRetention (n g) (qghost j) ρ)
            (fun g => physicalGhostTermination (n g) (qghost j) ρ)
            (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
            (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e
      simp_rw [physicalGhostBirth_scale]
      exact coupledGhostJointEventWeight_birth_scale
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) a M B s.2 e
    | inr k => simp only [physicalMixedWordVaryingGhostWeight, physicalMixedWordEventBirthCount,
        pow_zero, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] in
theorem physical_mixed_word_ghost_scale_path (steps : List (Option (H ⊕ K)))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (p : PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s) :
    finiteEventPathWeight (PhysicalMixedWordEvent n shared B A Δ D)
        (physicalMixedWordTarget n shared B A Δ D kbig)
        (physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
          V (fun g => a * V g) Vs qsmall) steps s p =
      a ^ physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p *
        finiteEventPathWeight (PhysicalMixedWordEvent n shared B A Δ D)
          (physicalMixedWordTarget n shared B A Δ D kbig)
          (physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall))
          steps s p :=
  finite_event_path_weight_eq_pow_mul (PhysicalMixedWordEvent n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall))
    (physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
      V (fun g => a * V g) Vs qsmall)
    (physicalMixedWordEventBirthCount n shared B A Δ D) a
    (physical_mixed_word_ghost_scale_event n shared B A Δ D kbig ω μ qghost ρ V Vs qsmall a)
    steps s p
end
end Bounty
open Finset Classical
namespace Bounty
section
variable {H K S G I : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [DecidableEq G] [Fintype I] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
  (steps : List (Option (H ⊕ K)))
  (allowed : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → Prop)
  (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_birth_tail_action (a : ℝ) (ha : 0 < a) (r : ℕ)
    (hallowed : ∀ s p, allowed s p → r ≤ physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p)
    (f : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
        (fun s p => if allowed s p then phase s p else 0) f s =
      (((a ^ r)⁻¹ : ℝ) : ℂ) *
        physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
          V (fun g => a * V g) Vs qsmall steps
          (fun s p => countTailPhase a r (physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p)
            (if allowed s p then phase s p else 0)) f s := by
  let _ : ∀ (tag : Option (H ⊕ K)) s,
      Fintype (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype n shared B A Δ D
  have he := finite_event_path_counted_tail_eq
    (PhysicalMixedWordEvent (V := H) (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall))
    (physicalMixedWordVaryingGhostWeight n shared B A Δ D kbig ω μ qghost ρ
      V (fun g => a * V g) Vs qsmall)
    steps (physicalMixedWordPathBirthCount n shared B A Δ D kbig steps) ha
    (physical_mixed_word_ghost_scale_path n shared B A Δ D kbig ω μ qghost ρ V Vs qsmall a steps)
    r (fun s p => if allowed s p then phase s p else 0) f s
  have hphase : (fun s p => if r ≤ physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p
      then (if allowed s p then phase s p else 0) else 0) =
      (fun s p => if allowed s p then phase s p else 0) := by
    funext s p
    by_cases h : allowed s p
    · simp only [h, if_true, hallowed s p h]
    · simp only [h, if_false, ite_self]
  rw [hphase] at he
  exact he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype I] [∀ g p, NeZero (n g p)] [∀ i, Fintype (A i)]
  [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_mixed_word_birth_tail_phase_norm (a : ℝ) (ha : 1 ≤ a) (r : ℕ)
    (hphase : ∀ s p, ‖phase s p‖ ≤ 1)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (p : PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s) :
    ‖countTailPhase a r (physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p)
      (if allowed s p then phase s p else 0)‖ ≤ 1 := by
  apply countTailPhase_norm_le_one ha
  split_ifs
  · exact hphase s p
  · simp only [norm_zero, zero_le_one]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_word_cap_difference_energy_bound
    {qsmall vs : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ Ccond : ℝ, 1 ≤ Ccond ∧ ∀ (H K S G Pat : Type) [Fintype Pat] [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : Pat → ∀ g, Finset (Fin (M g))) (b B : ℕ) (h : b ≤ B)
      (A : Pat → Type) [∀ i, Fintype (A i)]
      (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
      (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
      (ω : ∀ i, A i → ℝ) (μ : ∀ g, P g → ℝ) (qghost : H → ℝ) (ρ : ℝ)
      (V : G → ℝ) (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      (∀ k a, 0 ≤ ω k a) → (∀ k, ∑ a, ω k a ≤ 1) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 < μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      (∀ j, 0 ≤ qghost j) → (∀ j, qghost j ≤ 1) →
      (∀ j, qghost j / ρ ^ 2 + ((1 - qghost j) / ρ) / v ≤ 1) →
      (∀ j g, qghost j / ρ ^ 2 + ((1 - qghost j) * (2 * V g) / ρ) / v ≤ 1) →
      ∀ (T : ℕ), (∀ k g, (shared k g)ᶜ.card ≤ T) →
      ∀ (steps : List (Option (H ⊕ K))) (I : ℕ), I ≤ b →
      ∀ (phase : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → ℂ),
      (∀ s p, ‖phase s p‖ ≤ 1) →
      ∀ (f : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => f (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (fun s : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b) =>
          if productTotalMemory s.2 ≤ I then
            physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall)
              steps phase f (physicalSmallBigCapEmbed h s) -
            physicalMixedWordPathAction n shared b A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
              (physicalMixedWordCapPhase n shared A Δ D h kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps phase)
              (fun x => f (physicalSmallBigCapEmbed h x)) s
          else 0) ≤
        ((2 : ℝ) ^ (b + 1 - I - fullMemoryEdgeCount steps * (T * Fintype.card G)))⁻¹ ^ 2 *
        (steps.map (physicalMixedWordStepEnergy Ccond ρ v vmin vmax (2 * vmax)
          T (Fintype.card S) (Fintype.card G) (Fintype.card Pat))).prod *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  obtain ⟨Ccond, hCcond, henergy⟩ := exists_physical_mixed_word_path_energy_bound hq0 hq1 hvs ell
  refine ⟨Ccond, hCcond, ?_⟩
  intro H K S G Pat _ _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared b B h A _ Δ D kbig ω μ qghost ρ V Vs hVs
    hω hωmass v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass
    hqg0 hqg1 hD hC T ht steps I hIb phase hphase f hf
  have hVs0 : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  let r := b + 1 - I - fullMemoryEdgeCount steps * (T * Fintype.card G)
  let allowed : ∀ s, PhysicalMixedWordPath (ell := ell) n shared B A Δ D kbig steps s → Prop := fun s p => productTotalMemory s.2 ≤ I ∧
    b < physicalMixedWordPeak n shared B A Δ D kbig steps s p
  have hallowed : ∀ s p, allowed s p →
      r ≤ physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p := by
    intro s p hp
    have hg := physical_mixed_word_exceeds_implies_births n shared B A Δ D kbig T ht steps s p b hp.2
    dsimp only [allowed] at hp
    dsimp only [r]
    omega
  let χ := fun s p => countTailPhase 2 r
    (physicalMixedWordPathBirthCount n shared B A Δ D kbig steps s p)
    (if allowed s p then phase s p else 0)
  have hχ : ∀ s p, ‖χ s p‖ ≤ 1 := by
    intro s p
    apply countTailPhase_norm_le_one (by norm_num)
    split_ifs
    · exact hphase s p
    · simp only [norm_zero, zero_le_one]
  have he := henergy H K S G Pat Ps P n J M shared B A Δ D kbig ω μ qghost ρ
    V (fun g => 2 * V g) Vs hVs hω hωmass v vmin vmax (2 * vmax)
    hρ0 hρ1 hv hvmin hVlo hVhi
    (fun g => mul_nonneg (by norm_num) (hvmin.trans_le (hVlo g)).le)
    (fun g => mul_le_mul_of_nonneg_left (hVhi g) (by norm_num))
    hμ hmass hqg0 hqg1 hD hC T ht steps χ hχ f hf
  have heq : physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
      (fun s p => if allowed s p then phase s p else 0) f =
      fun s => ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) *
        physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
          V (fun g => 2 * V g) Vs qsmall steps χ f s := by
    funext s
    have hh := physical_mixed_word_birth_tail_action n shared B A Δ D kbig ω μ qghost ρ V Vs qsmall
      steps allowed phase 2 (by norm_num) r hallowed f s
    convert hh using 1
    · apply congrArg (fun ψ => physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps ψ f s)
      funext y p
      split_ifs <;> rfl
    · apply congrArg (fun ψ => ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) *
        physicalMixedWordVaryingGhostAction n shared B A Δ D kbig ω μ qghost ρ
          V (fun g => 2 * V g) Vs qsmall steps ψ f s)
      funext y p
      dsimp only [χ]
      split_ifs <;> rfl
  have htail : physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
        (fun s p => if allowed s p then phase s p else 0) f) ≤
      ((2 : ℝ) ^ r)⁻¹ ^ 2 *
        (steps.map (physicalMixedWordStepEnergy Ccond ρ v vmin vmax (2 * vmax)
          T (Fintype.card S) (Fintype.card G) (Fintype.card Pat))).prod *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
    rw [heq, ← physical_small_big_energy_eq, finiteWeightedEnergy_const_mul,
      physical_small_big_energy_eq]
    have hc : ‖((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ)‖ = ((2 : ℝ) ^ r)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have hdiff :
      (fun s : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M b) =>
        if productTotalMemory s.2 ≤ I then
          physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps phase f
              (physicalSmallBigCapEmbed h s) -
          physicalMixedWordPathAction n shared b A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
            (physicalMixedWordCapPhase n shared A Δ D h kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps phase)
            (fun x => f (physicalSmallBigCapEmbed h x)) s
        else 0) =
      (fun s => physicalMixedWordPathAction n shared B A Δ D kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall) steps
        (fun y p => if allowed y p then phase y p else 0) f (physicalSmallBigCapEmbed h s)) := by
    funext s
    exact physical_mixed_word_cap_difference_mask n shared A Δ D h kbig (fun i _ => ω i) μ qghost ρ V Vs (fun _ => qsmall)
      steps phase f I hIb s
  erw [hdiff]
  exact (physical_small_big_cap_pullback_energy_le h Vs hVs0 μ
    (fun g => unrestrictedResidueWeight (μ g)) (fun g p => (hμ g p).le)
    (fun g z => (hμ g z.1).le) _).trans htail
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCapConditioningConstant
    (q vs : ℝ) (ell : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) : ℝ :=
  Classical.choose (exists_physical_mixed_word_cap_difference_energy_bound hq0 hq1 hvs ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_cap_conditioning_constant_ge_one
    (q vs : ℝ) (ell : ℕ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) :
    1 ≤ physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs :=
  (Classical.choose_spec (exists_physical_mixed_word_cap_difference_energy_bound hq0 hq1 hvs ell)).1
section Scalar
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_scalar_cap_energy_bound
    (h : b ≤ B) (vs : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs)
    (hVs : ∀ s : ↥groupsᶜ, vs ≤ V s.val)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (v vmin vmax : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hVlo : ∀ g : Fin M, vmin ≤ V (e.symm g).val)
    (hVhi : ∀ g : Fin M, V (e.symm g).val ≤ vmax)
    (hμ : ∀ (g : Fin M) (p : P (e.symm g).val), 0 < β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (hmass : ∀ g : Fin M, ∑ p : P (e.symm g).val, β ⟨(e.symm g).val, p⟩ / V (e.symm g).val ≤ 2)
    (hqg0 : ∀ j : Fin (n + 2), 0 ≤ physicalEndpointSchedule q (n + 1) j.val)
    (hqg1 : ∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val ≤ 1)
    (hD : ∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
      ((1 - physicalEndpointSchedule q (n + 1) j.val) / ρ) / v ≤ 1)
    (hCghost : ∀ (j : Fin (n + 2)) (g : Fin M), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
      ((1 - physicalEndpointSchedule q (n + 1) j.val) * (2 * V (e.symm g).val) / ρ) / v ≤ 1)
    (T : ℕ) (hT : ∀ (i : patterns) (g : Fin M),
      (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T)
    (H : ℝ) (hH : 1 ≤ H)
    (hK : ∀ t < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H) :
    letI : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
      fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
    letI : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
    physicalSmallBigEnergy (fun s : ↥groupsᶜ => V s.val) (productMemoryWeight (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
      (fun g => unrestrictedResidueWeight (fun p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)))
      (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e =>
        if productTotalMemory s.2 ≤ 0 then physicalRootScalarVectorAction (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis (physicalSmallBigCapEmbed h s) -
        physicalRootScalarVectorAction (n := n) (B := b)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis s else 0) ≤
      (H ^ (4 * (n + 1) + 1)) ^ 2 * ((((2 : ℝ) ^ (b + 1 - fullMemoryEdgeCount ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) * (T * M)))⁻¹) ^ 2 * (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map (physicalMixedWordStepEnergy (physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs)
          ρ v vmin vmax (2 * vmax) T (Fintype.card ↥groupsᶜ) M (Fintype.card ↥patterns))).prod) *
      (physicalSmallBigEnergy (fun s : ↥groupsᶜ => V s.val) (productMemoryWeight (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
      (fun g => unrestrictedResidueWeight (fun p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)))
        (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e => fullMemoryVacuum s.2)) := by
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  let : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  have hcore := (Classical.choose_spec
    (exists_physical_mixed_word_cap_difference_energy_bound hq0 hq1 hvs ell)).2
  have henergy := fun phase hphase => hcore (Fin (n + 2)) (Fin (n + 1)) (↥groupsᶜ) (Fin M) (↥patterns)
    (fun s : ↥groupsᶜ => P s.val) (fun g => ↥(P (e.symm g).val)) (fun g (p : P (e.symm g).val) => p.val) J (fun _ => J + ell)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) b B h
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux) (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val) (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) hVs
    (fun i a => physical_aux_mass_nonneg _ _ (fun g => (hV (e.symm g).val).le) a)
    (fun i => (physical_aux_mass_sum _ _ (fun g => hV (e.symm g).val)
      (fun g => hMass (e.symm g).val)).le)
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass hqg0 hqg1 hD hCghost T hT
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) 0 (Nat.zero_le b) phase hphase (fun t => fullMemoryVacuum t.2)
    (fun _ => fullMemoryVacuum_symmetric)
  have he := physical_mixed_word_cap_energy_envelope (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val) (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (fun t => fullMemoryVacuum t.2) 0
    ((((2 : ℝ) ^ (b + 1 - fullMemoryEdgeCount ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) * (T * M)))⁻¹) ^ 2 * (((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map (physicalMixedWordStepEnergy (physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs)
          ρ v vmin vmax (2 * vmax) T (Fintype.card ↥groupsᶜ) M (Fintype.card ↥patterns))).prod *
      (physicalSmallBigEnergy (fun s : ↥groupsᶜ => V s.val) (productMemoryWeight (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
      (fun g => unrestrictedResidueWeight (fun p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)))
        (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e => fullMemoryVacuum s.2)))
    (by intro phase hphase; simpa only [Nat.sub_zero, Fintype.card_fin,
      physicalMixedCapConditioningConstant, physicalMixedWordCapDifferenceValue] using henergy phase hphase)
    (physicalRootMixedPhase (B := B) groups e patterns C hC k V ζ K θ (fun g p => β ⟨(e.symm g).val, p⟩) ρ
        (fun s => hP s.val) (fun g => hP (e.symm g).val)
        (physical_root_group_pools_disjoint groups e hdis)) (H ^ (4 * (n + 1) + 1)) (pow_nonneg (zero_le_one.trans hH) _)
    (physical_root_mixed_phase_norm_bound groups e patterns C hC k V ζ K θ (fun g p => β ⟨(e.symm g).val, p⟩) ρ
      (fun s => hP s.val) (fun g => hP (e.symm g).val)
      (physical_root_group_pools_disjoint groups e hdis) H hH hK)
  have hfun : (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e =>
      if productTotalMemory s.2 ≤ 0 then physicalRootScalarVectorAction (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis (physicalSmallBigCapEmbed h s) -
        physicalRootScalarVectorAction (n := n) (B := b)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis s else 0) =
    (fun s => if productTotalMemory s.2 ≤ 0 then physicalMixedWordCapDifferenceValue (fun g (p : P (e.symm g).val) => p.val)
      (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))
      (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (_ : Fin (n + 1)) (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val)) h
      (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedBigStep (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
      (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
      (fun g p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val) (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ (fun g => V (e.symm g).val) (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalRootMixedPhase (B := B) groups e patterns C hC k V ζ K θ (fun g p => β ⟨(e.symm g).val, p⟩) ρ
        (fun s => hP s.val) (fun g => hP (e.symm g).val)
        (physical_root_group_pools_disjoint groups e hdis)) (fun t => fullMemoryVacuum t.2) s else 0) := by
    funext s
    split_ifs with hs
    · exact physical_root_scalar_cap_difference_eq groups e patterns C hC V q ζ k K θ β ρ hP hdis h s
        (hs.trans (Nat.zero_le b))
    · rfl
  rw [hfun]
  simpa only [mul_assoc] using he
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_cross_energy_le
    {S X Y : Type*} [Fintype S] [DecidableEq S] [Fintype X] [Fintype Y]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (WX : X → ℝ) (WY : Y → ℝ)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (output : PhysicalSmallBigState P J ell Y → ℂ) (K : ℝ)
    (h : physicalSmallBigEnergy V WY output ≤ K * physicalSmallBigEnergy V WX F) :
    finiteWeightedEnergy (physicalSmallBigNormalizedMeasure V WY) output ≤
      K * finiteWeightedEnergy (physicalSmallBigNormalizedMeasure V WX) F := by
  rw [physical_small_big_normalized_energy_eq, physical_small_big_normalized_energy_eq]
  calc
    _ ≤ (∏ p : PhysicalPrime P, (1 : ℝ) / p.2.val) *
        (K * physicalSmallBigEnergy V WX F) :=
      mul_le_mul_of_nonneg_left h (physical_small_residue_factor_pos (P := P)).le
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_normalized_cross_norm_le
    {S X Y : Type*} [Fintype S] [DecidableEq S] [Fintype X] [Fintype Y]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (WX : X → ℝ) (WY : Y → ℝ)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (output : PhysicalSmallBigState P J ell Y → ℂ)
    (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (h : physicalSmallBigEnergy V WY output ≤
      H ^ 2 * K * physicalSmallBigEnergy V WX F) :
    cleanActiveNorm (physicalSmallBigNormalizedMeasure V WY) output ≤
      H * Real.sqrt K * cleanActiveNorm (physicalSmallBigNormalizedMeasure V WX) F := by
  have he := physical_small_big_normalized_cross_energy_le V WX WY F output (H ^ 2 * K) h
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg H) hK),
    Real.sqrt_mul (sq_nonneg H), Real.sqrt_sq hH] at hs
  exact hs
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Readout
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell b B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J))
  (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
  (empty : ∀ g, BoundedOrderedTuple (Z g) b)
  (boundary : PhysicalBareResidueState Ps J ell →
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) b → ℂ)
  (output : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) b) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cap_initial_readout_le_of_energy
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (hempty : ∀ g, (empty g).1.val = 0) (hb : ∀ s x, ‖boundary s x‖ ≤ 1)
    (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (he : physicalSmallBigEnergy Vs (productMemoryWeight μ ν) output ≤
      H ^ 2 * K * physicalSmallBigEnergy Vs (productMemoryWeight μ ν)
        (fun s : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) =>
          fullMemoryVacuum s.2)) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary output‖ ≤
      H * Real.sqrt K * ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  let mass := ∏ g, (∑ p, μ g p) ^ (J + ell)
  have hm : 0 ≤ mass := prod_nonneg fun g _ => pow_nonneg (sum_nonneg fun p _ => hμ g p) _
  have hn := physical_small_big_normalized_cross_norm_le Vs
    (productMemoryWeight μ ν) (productMemoryWeight μ ν)
    (fun s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) =>
      fullMemoryVacuum s.2) output H K hH hK he
  have hv := physical_small_big_normalized_vacuum_norm_le (J := J) (ell := ell) Vs hVs hMass μ ν hμ
    (fun _ => J + ell) B
  have hr := physical_small_big_initial_readout_norm_le Vs C μ ν empty boundary output
    hVs hMass hμ hν hempty hb
  refine hr.trans ((mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans ?_)
  calc
    _ ≤ Real.sqrt mass * (H * Real.sqrt K * Real.sqrt mass) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hv (mul_nonneg hH (Real.sqrt_nonneg K)))
        (Real.sqrt_nonneg mass)
    _ = H * Real.sqrt K * (Real.sqrt mass) ^ 2 := by ring
    _ = H * Real.sqrt K * mass := by rw [Real.sq_sqrt hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (Z g)] in
theorem physical_cap_initial_readout_mask
    (hempty : ∀ g, (empty g).1.val = 0) (I : ℕ) :
    physicalSmallBigInitialReadout Vs C μ empty boundary
      (fun s => if productTotalMemory s.2 ≤ I then output s else 0) =
      physicalSmallBigInitialReadout Vs C μ empty boundary output := by
  unfold physicalSmallBigInitialReadout
  apply sum_congr rfl
  intro s _
  congr 1
  apply sum_congr rfl
  intro L _
  have ht : productTotalMemory (physicalFullMemoryState C L empty) ≤ I := by
    simp only [physical_full_memory_state_total, hempty, sum_const_zero, Nat.zero_le]
  dsimp only
  rw [if_pos ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cap_initial_readout_le_of_masked_energy
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (hempty : ∀ g, (empty g).1.val = 0) (hb : ∀ s x, ‖boundary s x‖ ≤ 1)
    (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K) (I : ℕ)
    (he : physicalSmallBigEnergy Vs (productMemoryWeight μ ν)
        (fun s => if productTotalMemory s.2 ≤ I then output s else 0) ≤
      H ^ 2 * K * physicalSmallBigEnergy Vs (productMemoryWeight μ ν)
        (fun s : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) =>
          fullMemoryVacuum s.2)) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary output‖ ≤
      H * Real.sqrt K * ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  rw [← physical_cap_initial_readout_mask Vs C μ empty boundary output hempty I]
  exact physical_cap_initial_readout_le_of_energy Vs C μ ν empty boundary
    (fun s => if productTotalMemory s.2 ≤ I then output s else 0)
    hVs hMass hμ hν hempty hb H K hH hK he
end Readout
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Paths
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  [Fintype I] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype I] [∀ g, Fintype (P g)] [∀ i, Fintype (A i)] [∀ g p, NeZero (n g p)] in
theorem physical_mixed_word_path_weight_invalid
    (tags : List (Option (V ⊕ K))) (hedge : ∃ k, some (.inr k) ∈ tags)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (p : FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) tags s)
    (h : ¬ physicalResidueMarksValid s.1.1 s.1.2) :
    finiteEventPathWeight (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge) tags s p = 0 := by
  induction tags generalizing s with
  | nil =>
    rcases hedge with ⟨k, hk⟩
    exact False.elim (List.not_mem_nil hk)
  | cons tag tags ih =>
    rcases p with ⟨ev, p⟩
    cases tag with
    | none =>
      rcases hedge with ⟨k, hk⟩
      have hmem := (List.mem_cons.mp hk).resolve_left (by intro hbad; cases hbad)
      have ht : ¬ physicalResidueMarksValid
          (physicalMixedWordTarget n shared B A Δ D kbig none s ev).1.1
          (physicalMixedWordTarget n shared B A Δ D kbig none s ev).1.2 := by
        change ¬ physicalResidueMarksValid s.1.1 (physicalPermuteLabels ev.1 s.1.2)
        rwa [physical_residue_marks_valid_permute]
      exact mul_eq_zero_of_right _ (ih ⟨k, hmem⟩ _ p ht)
    | some tag =>
      cases tag with
      | inl j =>
        rcases hedge with ⟨k, hk⟩
        have hmem := (List.mem_cons.mp hk).resolve_left (by intro hbad; cases hbad)
        exact mul_eq_zero_of_right _ (ih ⟨k, hmem⟩ _ p h)
      | inr k =>
        simp only [finiteEventPathWeight, physicalMixedWordWeight,
          physicalSmallBigPositiveWeight, physicalResidueVertexWeight, if_neg h,
          zero_mul, mul_zero, ite_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_path_action_invalid
    (tags : List (Option (V ⊕ K))) (hedge : ∃ k, some (.inr k) ∈ tags)
    (pathPhase : ∀ s, FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) tags s → ℂ)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (h : ¬ physicalResidueMarksValid s.1.1 s.1.2) :
    physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tags pathPhase F s = 0 := by
  unfold physicalMixedWordPathAction finiteEventPathAction
  apply sum_eq_zero
  intro p _
  rw [physical_mixed_word_path_weight_invalid n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge tags hedge s p h]
  simp only [Complex.ofReal_zero, zero_mul]
end Paths
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Action
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_action_invalid
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hinvalid : ¬ physicalResidueMarksValid (physicalGroupResidueVector r) L) :
    physicalRootMixedAction groups e patterns C hC k V q ζ K r θ β retention ρ
      hPs hPb hdis f L x = 0 := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  unfold physicalRootMixedAction
  dsimp only
  apply physical_mixed_word_path_action_invalid
  · refine ⟨(0 : Fin (n + 1)), List.mem_map.mpr ⟨2, ?_, ?_⟩⟩
    · simp only [List.mem_range]; omega
    · simpa using physical_selected_fine_tag_edge (0 : Fin (n + 1))
  · exact hinvalid
end Action
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_scalar_vector_action_invalid
    (r : PhysicalResidues (fun s : ↥groupsᶜ => P s.val))
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hinvalid : ¬ physicalResidueMarksValid r L) :
    physicalRootScalarVectorAction (n := n) (B := B)
      groups e patterns C hC V q ζ k K θ β ρ hP hdis ((r, L), x) = 0 := by
  unfold physicalRootScalarVectorAction
  apply physical_root_mixed_action_invalid
  change ¬ physicalResidueMarksValid
    ((physicalGroupResidueVectorEquiv P groupsᶜ)
      ((physicalGroupResidueVectorEquiv P groupsᶜ).symm r)) L
  simpa only [Equiv.apply_symm_apply] using hinvalid
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} {J ell b B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J)) (μ : ∀ g, P g → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_sub
    (empty : ∀ g, BoundedOrderedTuple (Z g) b)
    (boundary : PhysicalBareResidueState Ps J ell →
      ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) b → ℂ)
    (F G : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) b) → ℂ) :
    physicalSmallBigInitialReadout Vs C μ empty boundary (fun s => F s - G s) =
      physicalSmallBigInitialReadout Vs C μ empty boundary F -
        physicalSmallBigInitialReadout Vs C μ empty boundary G := by
  simp only [physicalSmallBigInitialReadout, mul_sub, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_cap_pullback
    (h : b ≤ B)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ) :
    physicalSmallBigInitialReadout Vs C μ (fun g => fullEmptyBoundedMemory (Z g) b)
      (fun _ _ => 1) (fun s => F (physicalSmallBigCapEmbed h s)) =
    physicalSmallBigInitialReadout Vs C μ (fun g => fullEmptyBoundedMemory (Z g) B)
      (fun _ _ => 1) F := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_initial_readout_cap_sub
    (h : b ≤ B)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ)
    (G : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) b) → ℂ) :
    physicalSmallBigInitialReadout Vs C μ (fun g => fullEmptyBoundedMemory (Z g) b)
      (fun _ _ => 1) (fun s => F (physicalSmallBigCapEmbed h s) - G s) =
    physicalSmallBigInitialReadout Vs C μ (fun g => fullEmptyBoundedMemory (Z g) B)
      (fun _ _ => 1) F -
    physicalSmallBigInitialReadout Vs C μ (fun g => fullEmptyBoundedMemory (Z g) b)
      (fun _ _ => 1) G := by
  rw [physical_small_big_initial_readout_sub,
    physical_small_big_initial_readout_cap_pullback]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootNormalizedMixedScalar : ℂ :=
  ∑ r : PhysicalGroupResidues P groupsᶜ,
    ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
      physicalRootMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K r θ β ρ hP hdis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalized_mixed_scalar_eq_readout :
    letI : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
      fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
    physicalRootNormalizedMixedScalar (n := n) (B := B)
      groups e patterns C hC V q ζ k K θ β ρ hP hdis =
    physicalSmallBigInitialReadout
      (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
      (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩ / V (e.symm g).val)
      (fun g => fullEmptyBoundedMemory
        (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)
      (fun _ _ => 1)
      (physicalRootScalarVectorAction (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis) := by
  exact physical_root_mixed_scalar_average_eq_readout groups e patterns C hC V q ζ k K θ β ρ hP hdis
    (physical_root_scalar_vector_action_invalid groups e patterns C hC V q ζ k K θ β ρ hP hdis)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalized_mixed_scalar_cap_sub (h : b ≤ B) :
    letI : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
      fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
    physicalRootNormalizedMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis -
      physicalRootNormalizedMixedScalar (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis =
    physicalSmallBigInitialReadout
      (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
      (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩ / V (e.symm g).val)
      (fun g => fullEmptyBoundedMemory
        (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) b)
      (fun _ _ => 1)
      (fun s => physicalRootScalarVectorAction (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis (physicalSmallBigCapEmbed h s) -
        physicalRootScalarVectorAction (n := n) (B := b)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis s) := by
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  have hlarge := physical_root_normalized_mixed_scalar_eq_readout
    (P := P) (J := J) (ell := ell) (n := n) (B := B)
    groups e patterns C hC V q ζ k K θ β ρ hP hdis
  have hsmall := physical_root_normalized_mixed_scalar_eq_readout
    (P := P) (J := J) (ell := ell) (n := n) (B := b)
    groups e patterns C hC V q ζ k K θ β ρ hP hdis
  exact (congrArg₂ (fun x y : ℂ => x - y) hlarge hsmall).trans
    (physical_small_big_initial_readout_cap_sub
      (S := ↥groupsᶜ) (Ps := fun s : ↥groupsᶜ => P s.val)
      (P := fun g : Fin M => P (e.symm g).val)
      (Z := fun g : Fin M => UnrestrictedResidueParticle
        (fun z : P (e.symm g).val => z.val))
      (J := J) (ell := ell) (b := b) (B := B)
      (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
      (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩ / V (e.symm g).val)
      h (physicalRootScalarVectorAction (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis)
      (physicalRootScalarVectorAction (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis)).symm
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n b B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalized_mixed_scalar_cap_bound
    (h : b ≤ B) (vs : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs)
    (hVs : ∀ s : ↥groupsᶜ, vs ≤ V s.val)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (v vmin vmax : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hVlo : ∀ g : Fin M, vmin ≤ V (e.symm g).val)
    (hVhi : ∀ g : Fin M, V (e.symm g).val ≤ vmax)
    (hμ : ∀ (g : Fin M) (p : P (e.symm g).val), 0 < β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (hmass : ∀ g : Fin M, ∑ p : P (e.symm g).val, β ⟨(e.symm g).val, p⟩ / V (e.symm g).val ≤ 2)
    (hqg0 : ∀ j : Fin (n + 2), 0 ≤ physicalEndpointSchedule q (n + 1) j.val)
    (hqg1 : ∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val ≤ 1)
    (hD : ∀ j : Fin (n + 2), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
      ((1 - physicalEndpointSchedule q (n + 1) j.val) / ρ) / v ≤ 1)
    (hCghost : ∀ (j : Fin (n + 2)) (g : Fin M), physicalEndpointSchedule q (n + 1) j.val / ρ ^ 2 +
      ((1 - physicalEndpointSchedule q (n + 1) j.val) * (2 * V (e.symm g).val) / ρ) / v ≤ 1)
    (T : ℕ) (hT : ∀ (i : patterns) (g : Fin M),
      (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T)
    (H : ℝ) (hH : 1 ≤ H)
    (hK : ∀ t < n + 1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H) :
    ‖physicalRootNormalizedMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis -
      physicalRootNormalizedMixedScalar (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis‖ ≤
      H ^ (4 * (n + 1) + 1) *
        ((2 : ℝ) ^ (b + 1 - fullMemoryEdgeCount
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) * (T * M)))⁻¹ *
        Real.sqrt ((((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))).map
          (physicalMixedWordStepEnergy (physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs)
            ρ v vmin vmax (2 * vmax) T (Fintype.card ↥groupsᶜ) M (Fintype.card ↥patterns))).prod) *
        ∏ g : Fin M, (∑ p : P (e.symm g).val,
          β ⟨(e.symm g).val, p⟩ / V (e.symm g).val) ^ (J + ell) := by
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inferInstanceAs (NeZero (⟨z.1.val, z.2⟩ : PhysicalPrime P).2.val)
  let : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let steps := (List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))
  let E := (steps.map (physicalMixedWordStepEnergy
    (physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs)
    ρ v vmin vmax (2 * vmax) T (Fintype.card ↥groupsᶜ) M (Fintype.card ↥patterns))).prod
  let loss := ((2 : ℝ) ^ (b + 1 - fullMemoryEdgeCount steps * (T * M)))⁻¹
  have hE : 0 ≤ E := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨tag, _, rfl⟩ := List.mem_map.mp hx
    exact physical_mixed_word_step_energy_nonneg _ _ _ _ _ _ _ _ _ _
      (zero_le_one.trans (physical_mixed_cap_conditioning_constant_ge_one q vs ell hq0 hq1 hvs)) tag
  have hloss : 0 ≤ loss := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have he := physical_root_scalar_cap_energy_bound groups e patterns C hC V q ζ k K θ β ρ hP hdis
    h vs hq0 hq1 hvs hVs hV hMass v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass
    hqg0 hqg1 hD hCghost T hT H hH hK
  have hr := physical_cap_initial_readout_le_of_masked_energy (J := J) (ell := ell) (b := b) (B := B)
    (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
    (fun (g : Fin M) (p : P (e.symm g).val) => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (fun g => unrestrictedResidueWeight
      (fun p => β ⟨(e.symm g).val, p⟩ / V (e.symm g).val))
    (fun g => fullEmptyBoundedMemory
      (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) b)
    (fun _ _ => 1)
    (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := b) groups e =>
      physicalRootScalarVectorAction (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis (physicalSmallBigCapEmbed h s) -
      physicalRootScalarVectorAction (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis s)
    (fun s => hV s.val) (fun s => hMass s.val)
    (fun g p => (hμ g p).le) (fun g z => (hμ g z.1).le)
    (fun _ => rfl) (by intro s x; simp only [norm_one, le_refl])
    (H ^ (4 * (n + 1) + 1)) (loss ^ 2 * E)
    (pow_nonneg (zero_le_one.trans hH) _) (mul_nonneg (sq_nonneg loss) hE) 0 he
  apply (congrArg norm (physical_root_normalized_mixed_scalar_cap_sub
    groups e patterns C hC V q ζ k K θ β ρ hP hdis h)).le.trans
  simpa only [Real.sqrt_mul (sq_nonneg loss), Real.sqrt_sq hloss, mul_assoc] using hr
end Scalar
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_root_scalar_cap_error
    {q vs ρ v vmin vmax CG PG HG F : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs)
    (hCG : 0 ≤ CG) (hPG : 0 ≤ PG) (hHG : 0 ≤ HG) (hF : 0 ≤ F)
    (J ell T : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      let n := 2*Nat.ceil (L^(13/25 : ℝ))-1
      ∀ (I : Type) (N M b B : ℕ) (P : Fin N → Finset ℕ)
        [∀ z : PhysicalPrime P, NeZero z.2.val]
        (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
        (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
        (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
        (V : Fin N → ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
        (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (C i) → ℂ)
        (θ : ℝ) (β : PhysicalPrime P → ℝ)
        (hP : ∀ g a, a ∈ P g → Nat.Prime a)
        (hdis : Pairwise (fun g h => Disjoint (P g) (P h))),
      L ≤ (b : ℝ) → b ≤ B →
      (Fintype.card ↥groupsᶜ : ℝ) ≤ CG*Real.log L →
      (M : ℝ) ≤ CG*Real.log L → (Fintype.card ↥patterns : ℝ) ≤ L^PG →
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) →
      (∀ g, 0 < V g) → (∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g) →
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g : Fin M, vmin ≤ V (e.symm g).val) →
      (∀ g : Fin M, V (e.symm g).val ≤ vmax) →
      (∀ (g : Fin M) (p : P (e.symm g).val), 0 < β ⟨(e.symm g).val, p⟩ / V (e.symm g).val) →
      (∀ g : Fin M, ∑ p : P (e.symm g).val, β ⟨(e.symm g).val, p⟩ / V (e.symm g).val ≤ 2) →
      (∀ j : Fin (n+2), 0 ≤ physicalEndpointSchedule q (n+1) j.val) →
      (∀ j : Fin (n+2), physicalEndpointSchedule q (n+1) j.val ≤ 1) →
      (∀ j : Fin (n+2), physicalEndpointSchedule q (n+1) j.val / ρ^2 +
        ((1-physicalEndpointSchedule q (n+1) j.val)/ρ)/v ≤ 1) →
      (∀ (j : Fin (n+2)) (g : Fin M), physicalEndpointSchedule q (n+1) j.val / ρ^2 +
        ((1-physicalEndpointSchedule q (n+1) j.val)*(2*V (e.symm g).val)/ρ)/v ≤ 1) →
      (∀ (i : patterns) (g : Fin M),
        (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      ∀ H : ℝ, 1 ≤ H → H ≤ L^HG →
      (∀ t < n+1, ∀ i ∈ patterns, ∀ L R a, ‖K t i L R a‖ ≤ H) →
      ‖physicalRootNormalizedMixedScalar (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis -
        physicalRootNormalizedMixedScalar (n := n) (B := b)
          groups e patterns C hC V q ζ k K θ β ρ hP hdis‖ ≤
        (L^(-F))^(2*Nat.ceil (L^(13/25 : ℝ))) := by
  let A := physicalMixedCapConditioningConstant q vs ell hq0 hq1 hvs
  let D := max 1 (max A (max (physicalGhostUniformEnergyBound ρ (2*vmax) v)
    (unrestrictedEdgeEnergyBound ρ v vmin vmax T)))
  have hD : 1 ≤ D := le_max_left _ _
  have hA : 0 ≤ A := zero_le_one.trans
    (physical_mixed_cap_conditioning_constant_ge_one q vs ell hq0 hq1 hvs)
  have hAD : A ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hgD : physicalGhostUniformEnergyBound ρ (2*vmax) v ≤ D :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have heD : unrestrictedEdgeEnergyBound ρ v vmin vmax T ≤ D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  filter_upwards [eventually_root_mixed_cap_cost_bound hD hCG hPG hHG hF hA hAD hgD T (J+ell) heD,
    eventually_ge_atTop (1 : ℝ)] with L hcost hL
  intro n I N M b B P _ groups e patterns C hC V ζ k K θ β hP hdis hb hbb
    hs hm hp hVs hV hMass hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass hqg0 hqg1 hDghost hCghost hT H hH hHpow hK
  have hpower : 1 ≤ L^(13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hr : 1 ≤ Nat.ceil (L^(13/25 : ℝ)) := by
    have h := hpower.trans (Nat.le_ceil (L^(13/25 : ℝ)))
    exact_mod_cast h
  have hn : n+1 = 2*Nat.ceil (L^(13/25 : ℝ)) := by dsimp only [n]; omega
  let steps := (List.range (4*(n+1)+1)).map (physicalSelectedFineTag (n+1))
  have hlen : (steps.length : ℝ) ≤ 17*L^(13/25 : ℝ) := by
    simpa only [steps, List.length_map, List.length_range, hn] using
      (root_moment_length_and_loss hL M T hm).1
  have hbound := hcost b (Fintype.card ↥groupsᶜ) M (Fintype.card ↥patterns) hb hs hm hp
    _ _ steps hlen H (zero_le_one.trans hH) hHpow
    (fun g : Fin M => ∑ p : P (e.symm g).val, β ⟨(e.symm g).val, p⟩ / V (e.symm g).val)
    (fun g => ⟨sum_nonneg (fun p _ => (hμ g p).le), hmass g⟩)
  apply (physical_root_normalized_mixed_scalar_cap_bound groups e patterns C hC V q ζ k K θ β ρ hP hdis
    hbb vs hq0 hq1 hvs hVs hV hMass v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass
    hqg0 hqg1 hDghost hCghost T hT H hH hK).trans
  simpa only [steps, List.length_map, List.length_range, A] using hbound
end Bounty
end
end
section
open scoped Topology BigOperators Classical
section
open Finset Classical
namespace Bounty
section Action
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedForestAction
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  ∑ sp : PhysicalMixedSmallPlan (Ps := (fun s : ↥groupsᶜ => P s.val)) (J := J) (ell := ell)
      (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
    physicalRootCommonForestAction groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ code f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hPb hdis in
theorem physical_root_mixed_action_forests
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x)
    (hcover : FullMixedLedgerCovers (fun g (p : P (e.symm g).val) => p.val) B
      (fullActiveInitialLedger x, x)) :
    physicalRootMixedAction groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis f L x =
      ∑ code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B),
        (-1 : ℂ) ^ birthForestRank code *
          physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x := by
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  rw [physical_root_mixed_action_eq_plan_sum]
  simp_rw [physical_root_effective_common_forests groups e patterns C hC k _ V q ζ K r θ β retention ρ
    encode hinj f x hx hcover]
  rw [sum_comm]
  apply sum_congr rfl
  intro code _
  unfold physicalRootMixedForestAction
  rw [mul_sum]
end Action
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
end Scalar
end Bounty
end
end
