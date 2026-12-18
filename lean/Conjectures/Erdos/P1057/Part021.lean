import Conjectures.Erdos.P1057.Part020

universe u uA uE uF uG uJ uK uP uX uY v w z

section
namespace Bounty
open scoped Topology BigOperators
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_major_arc_comparison (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ keptP keptR : Finset ℤ,
    (∀ d ∈ keptP, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))) d) →
    (∀ d ∈ keptR, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := R) W))
      (fun y => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))) d) →
    ∀ (x : ∀ k, P k) (y : ∀ k, R k),
    upperLogCell h (Real.log (∏ k, (x k).val : ℕ)) ∈ keptP →
    upperLogCell h (Real.log (∏ k, (y k).val : ℕ)) ∈ keptR →
    ∀ r : ℕ, 0 < r → r ≤ Q → ∀ u : ℤ, ∀ ζ β B : ℝ, 0 ≤ B →
    ((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ) ≤ B →
    (∀ d e, primeProductIdealKernel P V Q h keptP d x *
      primeProductIdealKernel R W Q h keptR e y ≠ 0 →
      ((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ) ≤ B) →
    ‖finiteTwoKernelAverage (finiteProductWeight (physicalLabelLaw V))
        (finiteProductWeight (physicalLabelLaw W))
        (primeProductIdealKernel P V Q h keptP) (primeProductIdealKernel R W Q h keptR) x y
        (fun d e => Complex.exp (Complex.I *
          (ζ * Real.log (((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ)) +
            2 * Real.pi * (((u : ℝ) / r + β) *
              (((∏ k, (d k).val : ℕ) : ℝ) * (∏ k, (e k).val : ℕ))) : ℝ))) -
      Complex.exp (Complex.I *
        (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
          2 * Real.pi * (((u : ℝ) / r + β) *
            (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))‖ ≤
      (2 * h * (|ζ| + 2 * Real.pi * |β| * B)) * (Q * Q : ℕ) * (Q * Q : ℕ) +
        Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ +
          primeKernelError C Q (W j) a' ξ +
          primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ) := by
  obtain ⟨C, hC, hrep⟩ := prime_product_ideal_dirichlet_reproduction hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hξ keptP keptR hkeptP hkeptR
    x y hx hy r hr hrQ u ζ β B hB hxy hsupport
  let π : (∀ k, P k) → ℕ := fun d => ∏ k, (d k).val
  let τ : (∀ k, R k) → ℕ := fun e => ∏ k, (e k).val
  have hπpos (d : ∀ k, P k) : (0 : ℝ) < π d := by
    exact_mod_cast Finset.prod_pos (fun k _ => (hP k (d k).val (d k).property).1.pos)
  have hτpos (e : ∀ k, R k) : (0 : ℝ) < τ e := by
    exact_mod_cast Finset.prod_pos (fun k _ => (hR k (e k).val (e k).property).1.pos)
  have hπ (d : ∀ k, P k) : (π d).Coprime r :=
    Nat.coprime_prod_left_iff.mpr (fun k _ => prime_above_modulus_coprime
      (hP k (d k).val (d k).property).1 hr hrQ (hP k (d k).val (d k).property).2)
  have hτ (e : ∀ k, R k) : (τ e).Coprime r :=
    Nat.coprime_prod_left_iff.mpr (fun k _ => prime_above_modulus_coprime
      (hR k (e k).val (e k).property).1 hr hrQ (hR k (e k).val (e k).property).2)
  have hμ (d : ∀ k, P k) : 0 ≤ finiteProductWeight (physicalLabelLaw V) d :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (d k))
  have hν (e : ∀ k, R k) : 0 ≤ finiteProductWeight (physicalLabelLaw W) e :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (e k))
  let M := fun d e => majorArcMultiplier ζ β (Real.log ((π d : ℝ) * τ e))
  have hm (d : ∀ k, P k) (e : ∀ k, R k)
      (hne : primeProductIdealKernel P V Q h keptP d x * primeProductIdealKernel R W Q h keptR e y ≠ 0) :
      ‖M d e - M x y‖ ≤ 2 * h * (|ζ| + 2 * Real.pi * |β| * B) := by
    exact major_arc_multiplier_log_products ζ β _ _ _ _ B h (hπpos d) (hτpos e)
      (hπpos x) (hτpos y)
      (prime_ideal_kernel_log_localized P V Q hh keptP d x (mul_ne_zero_iff.mp hne).1).le
      (prime_ideal_kernel_log_localized R W Q hh keptR e y (mul_ne_zero_iff.mp hne).2).le
      (hsupport d e hne) hxy
  have hmain := rational_kernel_multiplier_comparison π τ
    (finiteProductWeight (physicalLabelLaw V)) (finiteProductWeight (physicalLabelLaw W))
    (primeProductIdealKernel P V Q h keptP) (primeProductIdealKernel R W Q h keptR) x y
    hr hrQ u hπ hτ
    (prime_kernel_error_nonneg hC.le (hV i).le ha hξ.le hQ)
    (prime_kernel_error_nonneg hC.le (hW j).le ha' hξ.le hQ)
    (fun χ => hrep Q hQ P V i hV hP hVP a b hPi ha hb h ξ hh hξ keptP hkeptP r hr hrQ χ x hx)
    (fun χ => hrep Q hQ R W j hW hR hWR a' b' hRj ha' hb' h ξ hh hξ keptR hkeptR r hr hrQ χ y hy)
    hμ hν (by positivity)
    (prime_ideal_kernel_abs_column_le P V (fun k => (hV k).le) Q h keptP
      (fun d hd => hξ.trans_le (hkeptP d hd)) x)
    (prime_ideal_kernel_abs_column_le R W (fun k => (hW k).le) Q h keptR
      (fun d hd => hξ.trans_le (hkeptR d hd)) y)
    M (by exact (major_arc_multiplier_norm ζ β _).le) hm
  have hphase (d : ∀ k, P k) (e : ∀ k, R k) :
      M d e * Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (π d * τ e)) : ℝ)) =
        Complex.exp (Complex.I * (ζ * Real.log ((π d : ℝ) * τ e) +
          2 * Real.pi * (((u : ℝ) / r + β) * ((π d : ℝ) * τ e)) : ℝ)) := by
    simpa only [Nat.cast_mul] using
      major_arc_rational_phase_factor ζ β u (mul_pos (hπpos d) (hτpos e))
  simpa only [hphase, π, τ] using hmain
end
section
open Finset
open scoped Classical
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEdgeRawRow (aux : PhysicalAuxLabels P C) (g : Fin N)
    (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
    (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) : ℂ :=
  globalBirthEdgeRawRow (physicalGroupUnsharedEmbedding C L g)
    (physicalGroupUnsharedEmbedding C R g)
    (fun p : ↥(P g) => ((-k * (physicalD C L aux : ℤ) : ℤ) : ZMod p.val)) u.1 u.2.2
    (globalBirthRawHitIndices
      (fun p : ↥(P g) => ((-k * (physicalD C L aux : ℤ) : ℤ) : ZMod p.val)) u.2)
    (β g) ρ (V g) B (fun H q => K (H, q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_local_row
    (aux : PhysicalAuxLabels P C) (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (H : (g : Fin N) → Finset ↥(P g))
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (g : Fin N) (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ) :
    let S := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let x := physicalFullMemoryState C L q
    let y := physicalFullMemoryState C R q
    let c := (productActiveMemorySplit S B x).1
    let s := (productActiveMemorySplit S B x).2 g
    let target := ((productActiveMemorySplit S B y).2 g).1
    let Δ := physicalFullEdgeDelta C k c aux g
    let D := physicalFullEdgeD C c aux g
    physicalFullEdgeRawRow (B := B) C k L R β ρ V aux g K
      (H g, boundedOrderedTupleToFinite (q g)) =
      ∑ e : UnrestrictedBoundedEvent (fun p : ↥(P g) => p.val) Δ D (S g)ᶜ.card B s,
        (unrestrictedBoundedEventWeight (fun p : ↥(P g) => p.val) Δ D
          (fun p => β g p / V g) ρ (V g) (S g)ᶜ.card B s e : ℂ) *
        globalBirthBoundedEdgePhase (fun p : ↥(P g) => p.val) Δ D
          (S g)ᶜ.card B target (H g) s e.1 e.2.1 e.2.2.1 e.2.2.2 *
        K (H g ∪ univ.image (unrestrictedBoundedEventTarget
            (fun p : ↥(P g) => p.val) Δ D (S g)ᶜ.card B s e).1,
          boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget
            (fun p : ↥(P g) => p.val) Δ D (S g)ᶜ.card B s e).2) := by
  dsimp only
  rw [physical_full_edge_delta_at_state C k L q aux g,
    physical_full_edge_D_at_state C L q aux g]
  have h := physical_full_split_edge_bounded_events C L R aux hlist hP hdis
    0 (k * (physicalD C L aux : ℤ)) k (by simp only [zero_add])
    q g (H g) (β g) ρ (V g) (fun H q => K (H, q))
  have hδ := physical_group_phase_delta_as_integer_step (P := P)
    0 (k * (physicalD C L aux : ℤ)) k (physicalD C L aux : ℤ)
    (by simp only [zero_add]) g
  simp only [hδ] at h
  convert h using 1
  rfl
end Physical
section Full
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEdgePhase
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) : ℂ :=
  if physicalListAdmissible C e.1 L R then
    fullEdgeLedgerPhase (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
      (fun g => ((productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C R q)).2 g).1) H (physicalFullMemoryState C L q) e
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_phase_norm_le
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) :
    ‖physicalFullEdgePhase C k L R H q e‖ ≤ 1 := by
  unfold physicalFullEdgePhase
  split_ifs
  · exact full_edge_ledger_phase_norm_le _ _ _ _ _ _ _ _ _ _
  · simp only [norm_zero, zero_le_one]
end Full
end
section
open Finset Classical
section
variable {I J K G : Type*} [Fintype G] [DecidableEq G]
  (P : G → Finset ℕ) (V : G → ℝ) (baseline : ∀ g, P g → ℝ)
  (hpositive : ∀ g (p : P g), 0 < p.val)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (hbaseline : ∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1)
  {M : G → ℕ} (S : I → K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ i k, SharedActiveLabels (fun g => P g) (S i k) → Type*)
  [∀ i k c, Fintype (A i k c)]
  (Δ D : ∀ i k c, A i k c → G → ℤ) (ω : ∀ i k c, A i k c → ℝ)
  (q : I → J → ℝ)
include hMass hbaseline
end
end
section
open Finset
open scoped Classical
section Full
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_target_of_nonzero
    (hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0)
    (hp : physicalFullEdgePhase C k L R H q e ≠ 0) :
    let y := fullActiveEdgeEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) (physicalFullMemoryState C L q) e
    y = physicalFullMemoryState C R (fun g => (y g).2) := by
  have hlist : physicalListAdmissible C e.1 L R := by
    by_contra h
    apply hp
    simp only [physicalFullEdgePhase, h, if_false]
  have hphase : fullEdgeLedgerPhase (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
      (fun g => ((productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C R q)).2 g).1) H (physicalFullMemoryState C L q) e ≠ 0 := by
    simpa only [physicalFullEdgePhase, if_pos hlist] using hp
  dsimp only
  apply (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B).injective
  apply Prod.ext
  · rw [fullActiveEdgeEventTarget_shared]
    exact physical_full_memory_state_shared C L R hlist.1 q _
  · funext g
    apply Prod.ext
    · exact full_edge_ledger_target_of_nonzero _ _ _ _ _ _ _ _ ω μ ρ V _ e hw hphase g
    · rfl
end Full
end
section
open Finset
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
end ResiduePath
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullDoubledGhostV {J K G : Type*} (V : G → ℝ) : Option (J ⊕ K) → G → ℝ
  | some (Sum.inl _), g => 2 * V g
  | _, g => V g
section
variable {J K G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ)
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def countTailPhase (a : ℝ) (r c : ℕ) (z : ℂ) : ℂ :=
  if r ≤ c then ((a ^ r / a ^ c : ℝ) : ℂ) * z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem countTailPhase_norm_le_one {a : ℝ} (ha : 1 ≤ a)
    (r c : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖countTailPhase a r c z‖ ≤ 1 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  by_cases hrc : r ≤ c
  · simp only [countTailPhase, if_pos hrc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (pow_nonneg ha0.le _) (pow_nonneg ha0.le _))]
    calc
      _ ≤ (a ^ r / a ^ c) * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
      _ ≤ 1 := by
        rw [mul_one]
        exact (div_le_one (pow_pos ha0 _)).mpr (pow_le_pow_right₀ ha hrc)
  · simp [countTailPhase, hrc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_tail_weight_identity {a : ℝ} (ha : 0 < a)
    (r c : ℕ) (w : ℝ) (z : ℂ) :
    (w : ℂ) * (if r ≤ c then z else 0) =
      (((a ^ r)⁻¹ : ℝ) : ℂ) * ((a ^ c * w : ℝ) : ℂ) * countTailPhase a r c z := by
  by_cases hrc : r ≤ c
  · have har : ((a ^ r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero r (ne_of_gt ha))
    have hac : ((a ^ c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero c (ne_of_gt ha))
    simp only [countTailPhase, if_pos hrc, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp
  · simp [countTailPhase, hrc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_counted_tail_eq {K X : Type*}
    (E : K → X → Type*) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (w w' : ∀ k x, E k x → ℝ)
    (steps : List K) (count : ∀ x, FiniteEventPath E target steps x → ℕ)
    {a : ℝ} (ha : 0 < a)
    (hw : ∀ x p, finiteEventPathWeight E target w' steps x p =
      a ^ count x p * finiteEventPathWeight E target w steps x p)
    (r : ℕ) (phase : ∀ x, FiniteEventPath E target steps x → ℂ)
    (f : X → ℂ) (x : X) :
    finiteEventPathAction E target w steps
        (fun x p => if r ≤ count x p then phase x p else 0) f x =
      (((a ^ r)⁻¹ : ℝ) : ℂ) * finiteEventPathAction E target w' steps
        (fun x p => countTailPhase a r (count x p) (phase x p)) f x := by
  simp only [finiteEventPathAction, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [hw]
  have h := count_tail_weight_identity ha r (count x p)
    (finiteEventPathWeight E target w steps x p) (phase x p)
  simpa only [mul_assoc] using congrArg (fun z => z * f (finiteEventPathTerminal E target steps x p)) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteWeightedEnergy_const_mul {X : Type*} [Fintype X]
    (μ : X → ℝ) (c : ℂ) (f : X → ℂ) :
    finiteWeightedEnergy μ (fun x => c * f x) = ‖c‖ ^ 2 * finiteWeightedEnergy μ f := by
  simp only [finiteWeightedEnergy, norm_mul, mul_pow, mul_sum]
  apply sum_congr rfl
  intro x _
  ring
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_factor_two {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ)
    (hp : ∀ i p, p ∈ P i → 0 < p) {h : ℝ} (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (kept : Finset ℤ) (d x : ∀ i, P i)
    (hne : primeProductIdealKernel P V Q h kept d x ≠ 0) :
    ((∏ i, (x i).val : ℕ) : ℝ) / 2 ≤ ((∏ i, (d i).val : ℕ) : ℝ) ∧
      ((∏ i, (d i).val : ℕ) : ℝ) ≤ 2 * ((∏ i, (x i).val : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (∏ i, (d i).val : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i (d i).val (d i).property)
  have hx : (0 : ℝ) < (∏ i, (x i).val : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i (x i).val (x i).property)
  exact positive_log_distance_le_factor_two hd hx
    ((prime_ideal_kernel_log_localized P V Q hh kept d x hne).le.trans hh2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_pair_dyadic_cap {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (P : I → Finset ℕ) (V : I → ℝ) (R : J → Finset ℕ) (W : J → ℝ) (Q : ℕ)
    (hP : ∀ i p, p ∈ P i → 0 < p) (hR : ∀ j p, p ∈ R j → 0 < p)
    {h : ℝ} (hh : 0 < h) (hh2 : h ≤ Real.log 2) (keptP keptR : Finset ℤ)
    {U T : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (x : ∀ i, P i) (y : ∀ j, R j)
    (hx : ((∏ i, (x i).val : ℕ) : ℝ) ≤ 2 * U)
    (hy : ((∏ j, (y j).val : ℕ) : ℝ) ≤ 2 * T) :
    ((∏ i, (x i).val : ℕ) : ℝ) * ((∏ j, (y j).val : ℕ) : ℝ) ≤ 16 * U * T ∧
    ∀ (d : ∀ i, P i) (e : ∀ j, R j),
      primeProductIdealKernel P V Q h keptP d x * primeProductIdealKernel R W Q h keptR e y ≠ 0 →
      ((∏ i, (d i).val : ℕ) : ℝ) * ((∏ j, (e j).val : ℕ) : ℝ) ≤ 16 * U * T := by
  have hcap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hpU : p ≤ 4 * U) (hqT : q ≤ 4 * T) : p * q ≤ 16 * U * T := by
    have hm := mul_le_mul hpU hqT hq (by positivity : 0 ≤ 4 * U)
    nlinarith
  constructor
  · exact hcap (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (by linarith)
  · intro d e hde
    have hd := (prime_ideal_kernel_factor_two P V Q hP hh hh2 keptP d x
      (mul_ne_zero_iff.mp hde).1).2
    have he := (prime_ideal_kernel_factor_two R W Q hR hh hh2 keptR e y
      (mul_ne_zero_iff.mp hde).2).2
    exact hcap (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (by linarith)
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteGroupFlattenEquiv {G : Type*} {I X : G → Type*} :
    (∀ g, I g → X g) ≃ (∀ a : Sigma I, X a.1) :=
  (Equiv.piCurry (fun (g : G) (_ : I g) => X g)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_unflatten_apply {G : Type*} {I X : G → Type*}
    (x : ∀ a : Sigma I, X a.1) (g : G) (i : I g) :
    finiteGroupFlattenEquiv.symm x g i = x ⟨g, i⟩ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteGroupFlattenFunction {G E : Type*} {I X : G → Type*}
    (f : (∀ g, I g → X g) → E) : (∀ a : Sigma I, X a.1) → E :=
  fun x => f (finiteGroupFlattenEquiv.symm x)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {I X : G → Type*}
  [sharedInstance3 : ∀ g, Fintype (I g)]
include G sharedInstance1 I X sharedInstance3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_flatten  (μ : ∀ g, X g → ℝ)
    (x : ∀ g, I g → X g) :
    finiteProductWeight (fun a : Sigma I => μ a.1) (finiteGroupFlattenEquiv x) =
      finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)) x := by
  unfold finiteProductWeight
  exact Fintype.prod_sigma (fun a : Sigma I => μ a.1 (x a.1 a.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_unflatten  (μ : ∀ g, X g → ℝ)
    (x : ∀ a : Sigma I, X a.1) :
    finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))
        (finiteGroupFlattenEquiv.symm x) =
      finiteProductWeight (fun a : Sigma I => μ a.1) x := by
  simpa only [Equiv.apply_symm_apply] using
    (finite_product_weight_flatten μ (finiteGroupFlattenEquiv.symm x)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_energy  [∀ g, Fintype (X g)]
    (μ : ∀ g, X g → ℝ) (f : (∀ g, I g → X g) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
        (finiteGroupFlattenFunction f) =
      finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  have h := (finiteGroupFlattenEquiv (I := I) (X := X)).symm.sum_comp
    (fun x => finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)) x * ‖f x‖ ^ 2)
  simpa only [finiteWeightedEnergy, finiteGroupFlattenFunction, finite_product_weight_unflatten] using h
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sigma_toList_perm {G : Type*} [DecidableEq G]
    {I : G → Type*} [∀ g, DecidableEq (I g)] (s : Finset G) (B : ∀ g, Finset (I g)) :
    (s.toList.sigma (fun g => (B g).toList)).Perm (s.sigma B).toList := by
  apply List.perm_of_nodup_nodup_toFinset_eq
    (s.nodup_toList.sigma (fun g => (B g).nodup_toList)) (s.sigma B).nodup_toList
  ext a
  rcases a with ⟨g, i⟩
  simp
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {I : G → Type*}
  [sharedInstance4 : ∀ g, DecidableEq (I g)]
  (s : Finset G)
  (A B : ∀ g, Finset (I g))
include G sharedInstance1 sharedInstance2 I sharedInstance4 s A B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sigma_outside_inside_disjoint  :
    Disjoint ((sᶜ).sigma B) (s.sigma (fun g => A g ∪ B g)) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact (mem_compl.mp (mem_sigma.mp ha).1) (mem_sigma.mp hb).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sigma_outside_inside_union  :
    (sᶜ).sigma B ∪ s.sigma (fun g => A g ∪ B g) = s.sigma A ∪ univ.sigma B := by
  ext a
  by_cases h : a.1 ∈ s <;> simp [h]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sigma_disjoint_of_fiber_disjoint {G : Type*} [DecidableEq G]
    {I : G → Type*} [∀ g, DecidableEq (I g)]
    (s t : Finset G) (A B : ∀ g, Finset (I g)) (hAB : ∀ g, Disjoint (A g) (B g)) :
    Disjoint (s.sigma A) (t.sigma B) := by
  apply disjoint_left.mpr
  intro a ha hb
  exact disjoint_left.mp (hAB a.1) (mem_sigma.mp ha).2 (mem_sigma.mp hb).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sigma_probe_tail_disjoint {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, DecidableEq (I g)]
    (s : Finset G) (A B : ∀ g, Finset (I g)) (hAB : ∀ g, Disjoint (A g) (B g)) :
    Disjoint (s.sigma A) (univ.sigma B) :=
  finite_sigma_disjoint_of_fiber_disjoint s univ A B hAB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_disjoint_toList_append_perm {I : Type*} [DecidableEq I]
    (A B : Finset I) (hAB : Disjoint A B) :
    (A.toList ++ B.toList).Perm (A ∪ B).toList := by
  have hdis : List.Disjoint A.toList B.toList := by
    intro i hiA hiB
    exact disjoint_left.mp hAB (mem_toList.mp hiA) (mem_toList.mp hiB)
  apply List.perm_of_nodup_nodup_toFinset_eq
    (A.nodup_toList.append B.nodup_toList hdis) (A ∪ B).nodup_toList
  simp
end
section
open Finset
section Phase
variable {K : Type u} {X : Type v} (E : K → X → Type w)
  (target : ∀ k x, E k x → X) (phase : ∀ k x, E k x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventLocalPhase : ∀ ks x, FiniteEventPath E target ks x → ℂ
  | [], _, _ => 1
  | k :: ks, x, ⟨e, p⟩ => phase k x e * finiteEventLocalPhase ks (target k x e) p
variable [∀ k x, Fintype (E k x)] (weight : ∀ k x, E k x → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteLocalPhasedRow (k : K) (F : X → ℂ) (x : X) : ℂ :=
  ∑ e : E k x, (weight k x e : ℂ) * phase k x e * F (target k x e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_cons (k : K) (ks : List K) (F : X → ℂ) (x : X) :
    finiteEventPathAction E target weight (k :: ks)
      (finiteEventLocalPhase E target phase (k :: ks)) F x =
    finiteLocalPhasedRow E target phase weight k
      (finiteEventPathAction E target weight ks (finiteEventLocalPhase E target phase ks) F) x := by
  classical
  let _ : ∀ e : E k x, Fintype (FiniteEventPath E target ks (target k x e)) :=
    fun e => finiteEventPathFintype E target ks (target k x e)
  change (∑ p : (Σ e : E k x, FiniteEventPath E target ks (target k x e)),
    ((weight k x p.1 * finiteEventPathWeight E target weight ks _ p.2 : ℝ) : ℂ) *
      (phase k x p.1 * finiteEventLocalPhase E target phase ks _ p.2) *
      F (finiteEventPathTerminal E target ks _ p.2)) = _
  rw [Fintype.sum_sigma]
  unfold finiteLocalPhasedRow finiteEventPathAction
  simp only [mul_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro p _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_phased_rows_eq_event_paths (ks : List K) (F : X → ℂ) :
    finiteOperatorListAction (finiteLocalPhasedRow E target phase weight) ks F =
    finiteEventPathAction E target weight ks (finiteEventLocalPhase E target phase ks) F := by
  induction ks with
  | nil =>
    funext x
    change F x = ∑ _p : PUnit.{w + 1}, (1 : ℂ) * 1 * F x
    simp
  | cons k ks ih =>
    funext x
    rw [finite_event_local_phase_cons]
    change finiteLocalPhasedRow E target phase weight k
      (finiteOperatorListAction (finiteLocalPhasedRow E target phase weight) ks F) x = _
    rw [ih]
end Phase
end
section
open Finset
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedLedgerState :=
  ((g : Fin N) → Finset (P g)) ×
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedLedgerDecode (s : FullMixedLedgerState n (M := M) B) :
    GlobalBirthJointState (fun g p => ZMod (n g p)) :=
  fun g => (s.1 g, boundedOrderedTupleToFinite (s.2 g).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerUpdate : (i : Option (J ⊕ K)) →
    ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullPermutationMixedEvent n S B A Δ D i x → (g : Fin N) → Finset (P g)
  | none, H, _, _ => H
  | some (.inl j), H, x, e =>
      fun g => (fullMixedGhostLedgerTarget n S B A Δ D j (fun g => (H g, x g)) e g).1
  | some (.inr k), H, x, e => fullEdgeLedgerUpdate n (S k) B (A k) (Δ k) (D k) H x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerTarget (i : Option (J ⊕ K))
    (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D i s.2) : FullMixedLedgerState n (M := M) B :=
  finiteLedgerEventTarget (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D) i s e
end Full
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullActiveInjective {G : Type*} {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z M B) : Prop :=
  ∀ g, Function.Injective (x g).1
section Physical
variable {G : Type*} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
  (C : G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullStateLabels
    (x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B)
    (hx : FullActiveInjective x) : PhysicalMarkLists P J ell :=
  fun g => ⟨(x g).1 ∘ (physicalFullSlotIndex (C g)).symm,
    (hx g).comp (physicalFullSlotIndex (C g)).symm.injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_injective (L : PhysicalMarkLists P J ell)
    (q : ∀ g, BoundedOrderedTuple (Z g) B) :
    FullActiveInjective (physicalFullMemoryState C L q) :=
  fun g => (L g).injective.comp (physicalFullSlotIndex (C g)).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_labels_encode (L : PhysicalMarkLists P J ell)
    (q : ∀ g, BoundedOrderedTuple (Z g) B) :
    physicalFullStateLabels C (physicalFullMemoryState C L q)
      (physical_full_state_injective C L q) = L := by
  funext g
  apply Function.Embedding.ext
  intro i
  change L g (physicalFullSlotIndex (C g) ((physicalFullSlotIndex (C g)).symm i)) = L g i
  rw [Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_encode_labels
    (x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B)
    (hx : FullActiveInjective x) :
    physicalFullMemoryState C (physicalFullStateLabels C x hx) (fun g => (x g).2) = x := by
  funext g
  apply Prod.ext
  · funext i
    change (x g).1 ((physicalFullSlotIndex (C g)).symm (physicalFullSlotIndex (C g) i)) = (x g).1 i
    rw [Equiv.symm_apply_apply]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullStateEquiv :
    (PhysicalMarkLists P J ell × ((g : G) → BoundedOrderedTuple (Z g) B)) ≃
    {x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B // FullActiveInjective x} where
  toFun s := ⟨physicalFullMemoryState C s.1 s.2, physical_full_state_injective C s.1 s.2⟩
  invFun x := (physicalFullStateLabels C x.val x.property, fun g => (x.val g).2)
  left_inv s := by
    apply Prod.ext
    · exact physical_full_state_labels_encode C s.1 s.2
    · rfl
  right_inv x := by
    apply Subtype.ext
    exact physical_full_state_encode_labels C x.val x.property
end Physical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteDyadicTest {X : Type*} (π : X → ℕ) (j : ℕ)
    (f : X → ℂ) (x : X) : ℂ := if Nat.log 2 (π x) = j then f x else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteDyadicIndices {X : Type*} [Fintype X] (π : X → ℕ) : Finset ℕ :=
  Finset.univ.image (fun x => Nat.log 2 (π x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_test_sum {X : Type*} [Fintype X] (π : X → ℕ)
    (f : X → ℂ) (x : X) :
    (∑ j ∈ finiteDyadicIndices π, finiteDyadicTest π j f x) = f x := by
  have hm : Nat.log 2 (π x) ∈ finiteDyadicIndices π :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  simp [finiteDyadicTest, hm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_test_range {X : Type*} (π : X → ℕ) (f : X → ℂ)
    (hπ : ∀ x, f x ≠ 0 → 0 < π x) (j : ℕ) (x : X)
    (hx : finiteDyadicTest π j f x ≠ 0) : 2 ^ j ≤ π x ∧ π x < 2 * 2 ^ j := by
  have hj : Nat.log 2 (π x) = j := by
    by_contra h
    exact hx (if_neg h)
  have hfx : f x ≠ 0 := by simpa [finiteDyadicTest, hj] using hx
  rw [← hj]
  exact ⟨Nat.pow_log_le_self 2 (hπ x hfx).ne', by
    simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) (π x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_test_energy_le {X : Type*} [Fintype X]
    (π : X → ℕ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : X → ℂ) (j : ℕ) :
    (∑ x, μ x * ‖finiteDyadicTest π j f x‖ ^ 2) ≤ ∑ x, μ x * ‖f x‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro x _
  unfold finiteDyadicTest
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (hμ x) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_log_two_le_real_log {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ h2).mpr
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 n) hpow
  simpa only [Real.log_pow] using hl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_indices_card_le {X : Type*} [Fintype X]
    (π : X → ℕ) (hπ : ∀ x, 0 < π x) {H : ℝ} (hH : 0 ≤ H)
    (hlog : ∀ x, Real.log (π x) ≤ H) :
    ((finiteDyadicIndices π).card : ℝ) ≤ H / Real.log 2 + 1 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : finiteDyadicIndices π ⊆ Finset.range (⌊H / Real.log 2⌋₊ + 1) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    have hb : (Nat.log 2 (π x) : ℝ) ≤ H / Real.log 2 :=
      (nat_log_two_le_real_log (hπ x)).trans (div_le_div_of_nonneg_right (hlog x) h2.le)
    have := (Nat.le_floor_iff (div_nonneg hH h2.le)).mpr hb
    exact Finset.mem_range.mpr (by omega)
  have hc : (finiteDyadicIndices π).card ≤ ⌊H / Real.log 2⌋₊ + 1 :=
    (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hf : (⌊H / Real.log 2⌋₊ : ℝ) ≤ H / Real.log 2 := Nat.floor_le (div_nonneg hH h2.le)
  exact (by exact_mod_cast hc : ((finiteDyadicIndices π).card : ℝ) ≤ (⌊H / Real.log 2⌋₊ : ℝ) + 1).trans (by linarith)
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minor_arc_dyad_coefficient_small {L C D U V r κ t q B : ℝ}
    (hL : 48 ≤ L) (_hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hparam : 2 * κ + t + 2 * B + 1 ≤ q)
    (hCU : C ≤ L ^ κ) (hDU : D ≤ L ^ κ)
    (hU : L ^ q ≤ U) (hV : L ^ q ≤ V) (hr : L ^ q ≤ r)
    (hrUV : r / (U * V) ≤ L ^ (-q)) (hlog : Real.log r ≤ L ^ t) :
    6 * C * D * (1 + Real.log r) * (1 / r + 1 / U + 1 / V + r / (U * V)) ≤
      L ^ (-2 * B) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hpowq : 0 < L ^ q := Real.rpow_pos_of_pos hL0 q
  have hU0 : 0 < U := hpowq.trans_le hU
  have hV0 : 0 < V := hpowq.trans_le hV
  have hr0 : 0 < r := hpowq.trans_le hr
  have hpq : (1 : ℝ) ≤ L ^ q := Real.one_le_rpow hL1 hq
  have hpt : (1 : ℝ) ≤ L ^ t := Real.one_le_rpow hL1 ht
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg (hpq.trans hr)
  have hinv {z : ℝ} (hz : L ^ q ≤ z) : 1 / z ≤ L ^ (-q) := by
    rw [Real.rpow_neg hL0.le, ← one_div]
    exact one_div_le_one_div_of_le hpowq hz
  have hs : 1 / r + 1 / U + 1 / V + r / (U * V) ≤ 4 * L ^ (-q) := by
    linarith [hinv hr, hinv hU, hinv hV]
  have hproduct :
      6 * C * D * (1 + Real.log r) * (1 / r + 1 / U + 1 / V + r / (U * V)) ≤
      48 * L ^ (2 * κ + t - q) := by
    calc
      _ ≤ 6 * L ^ κ * L ^ κ * (2 * L ^ t) * (4 * L ^ (-q)) := by
        apply mul_le_mul
        · apply mul_le_mul
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hCU (by norm_num)) hDU hD (by positivity)
          · linarith
          · linarith
          · positivity
        · exact hs
        · positivity
        · positivity
      _ = 48 * L ^ (2 * κ + t - q) := by
        rw [show 2 * κ + t - q = κ + κ + t + -q by ring]
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0]
        ring
  calc
    _ ≤ 48 * L ^ (2 * κ + t - q) := hproduct
    _ ≤ L * L ^ (-2 * B - 1) := by
      apply mul_le_mul hL
      · exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      · positivity
      · positivity
    _ = L ^ (-2 * B) := by
      calc
        _ = L ^ (1 + (-2 * B - 1)) := by rw [Real.rpow_add hL0, Real.rpow_one]
        _ = _ := by congr 1; ring
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_coefficient_small
    {L Q N ξ h Z W εA εB q n x w z s d B : ℝ}
    (hL : 512 ≤ L) (hQ : 0 ≤ Q) (_hN : 0 ≤ N) (hξ : 0 ≤ ξ)
    (_hh : 0 ≤ h) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hεA : 0 ≤ εA) (hεB : 0 ≤ εB) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hQb : Q ≤ L ^ q) (hNb : N ≤ L ^ n) (hξb : ξ ≤ L ^ (-x))
    (hhb : h ≤ L ^ (-w)) (hZb : Z ≤ L ^ z) (hWb : W ≤ L ^ s)
    (hεAb : εA ≤ L ^ (-d)) (hεBb : εB ≤ L ^ (-d))
    (hxp : n + 2 * B + 2 ≤ x)
    (hwp : 4 * q + max z s + B + 2 ≤ w)
    (hdp : q + B + 2 ≤ d) :
    Real.sqrt (N * ξ) + 2 * h * (Z + 32 * Real.pi * W) * Q ^ 4 +
      Real.sqrt Q * (εA + εB + εA * εB) ≤ L ^ (-B) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hpow (a b : ℝ) (hab : a ≤ b) : L ^ a ≤ L ^ b :=
    Real.rpow_le_rpow_of_exponent_le hL1 hab
  have hshift (a : ℝ) : L * L ^ (a - 1) = L ^ a := by
    calc
      _ = L ^ (1 + (a - 1)) := by rw [Real.rpow_add hL0, Real.rpow_one]
      _ = _ := by congr 1; ring
  have hdiscard : Real.sqrt (N * ξ) ≤ L ^ (-B - 1) := by
    have hp : N * ξ ≤ (L ^ (-B - 1)) ^ 2 := by
      calc
        _ ≤ L ^ n * L ^ (-x) := mul_le_mul hNb hξb hξ (by positivity)
        _ = L ^ (n - x) := by rw [sub_eq_add_neg, Real.rpow_add hL0]
        _ ≤ L ^ ((-B - 1) + (-B - 1)) := hpow _ _ (by linarith)
        _ = _ := by rw [Real.rpow_add hL0]; ring
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ L ^ (-B - 1))] using Real.sqrt_le_sqrt hp
  have hphase : 2 * h * (Z + 32 * Real.pi * W) * Q ^ 4 ≤ L ^ (-B - 1) := by
    have hz : Z ≤ L ^ max z s := hZb.trans (hpow _ _ (le_max_left _ _))
    have hw : W ≤ L ^ max z s := hWb.trans (hpow _ _ (le_max_right _ _))
    have hp : Z + 32 * Real.pi * W ≤ 129 * L ^ max z s := by
      have hpw : 32 * Real.pi * W ≤ 128 * L ^ max z s := by
        exact mul_le_mul (by nlinarith [Real.pi_lt_four]) hw hW (by positivity)
      linarith
    calc
      _ ≤ 2 * L ^ (-w) * (129 * L ^ max z s) * (L ^ q) ^ 4 := by
        gcongr
      _ = 258 * L ^ (-w + max z s + 4 * q) := by
        rw [show -w + max z s + 4 * q = -w + max z s + q + q + q + q by ring]
        simp only [Real.rpow_add hL0]
        ring
      _ ≤ 258 * L ^ (-B - 2) := mul_le_mul_of_nonneg_left (hpow _ _ (by linarith)) (by norm_num)
      _ ≤ L * L ^ (-B - 2) := by gcongr; linarith
      _ = L ^ (-B - 1) := by rw [show -B - 2 = (-B - 1) - 1 by ring, hshift]
  have heps : Real.sqrt Q * (εA + εB + εA * εB) ≤ L ^ (-B - 1) := by
    have hs : Real.sqrt Q ≤ L ^ q :=
      (Real.sqrt_le_sqrt hQb).trans (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_rpow hL1 hq)))
    have hsmall : L ^ (-d) ≤ 1 := by
      simpa only [Real.rpow_zero] using hpow (-d) 0 (by linarith)
    have hprod : εA * εB ≤ L ^ (-d) := by
      calc
        _ ≤ L ^ (-d) * L ^ (-d) := mul_le_mul hεAb hεBb hεB (by positivity)
        _ ≤ L ^ (-d) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := mul_one _
    calc
      _ ≤ L ^ q * (3 * L ^ (-d)) := by
        apply mul_le_mul hs (by linarith)
        · positivity
        · positivity
      _ = 3 * L ^ (q - d) := by rw [sub_eq_add_neg, Real.rpow_add hL0]; ring
      _ ≤ 3 * L ^ (-B - 2) := mul_le_mul_of_nonneg_left (hpow _ _ (by linarith)) (by norm_num)
      _ ≤ L * L ^ (-B - 2) := by gcongr; linarith
      _ = L ^ (-B - 1) := by rw [show -B - 2 = (-B - 1) - 1 by ring, hshift]
  calc
    _ ≤ 3 * L ^ (-B - 1) := by linarith
    _ ≤ L * L ^ (-B - 1) := by gcongr; linarith
    _ = L ^ (-B) := hshift (-B)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem squarefree_conductor_quotient_totient (d f : ℕ)
    (hd : Squarefree d) (hf : f ∣ d) :
    Nat.totient d = Nat.totient f * Nat.totient (d / f) := by
  have hc : Nat.Coprime f (d / f) := by
    apply Nat.coprime_of_squarefree_mul
    rwa [Nat.mul_div_cancel' hf]
  rw [← Nat.totient_mul hc, Nat.mul_div_cancel' hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conductor_weighted_totient_mass_le (N f : ℕ) (hf : 0 < f) (F : ℕ → ℝ)
    (hF : ∀ h ∈ (Icc 1 N).filter Squarefree, 0 ≤ F h) :
    (∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ f ∣ d),
      F (d / f) / (Nat.totient d : ℝ)) ≤
      (1 / (Nat.totient f : ℝ)) *
        ∑ h ∈ (Icc 1 N).filter Squarefree, F h / (Nat.totient h : ℝ) := by
  let M := (Icc 1 N).filter (fun d => Squarefree d ∧ f ∣ d)
  have hinj : Set.InjOn (fun d => d / f) M := by
    intro d hd e he hde
    change d / f = e / f at hde
    have hfd := (mem_filter.mp hd).2.2
    have hfe := (mem_filter.mp he).2.2
    calc
      d = f * (d / f) := (Nat.mul_div_cancel' hfd).symm
      _ = f * (e / f) := by rw [hde]
      _ = e := Nat.mul_div_cancel' hfe
  have hsub : M.image (fun d => d / f) ⊆ (Icc 1 N).filter Squarefree := by
    intro h hh
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hh
    obtain ⟨hdrange, hdsq, hfd⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdN⟩ := mem_Icc.mp hdrange
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd0 hfd) hf,
      (Nat.div_le_self d f).trans hdN⟩, hdsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hfd)⟩
  calc
    _ = (1 / (Nat.totient f : ℝ)) * ∑ d ∈ M, F (d / f) / (Nat.totient (d / f) : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [squarefree_conductor_quotient_totient d f (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2,
        Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = (1 / (Nat.totient f : ℝ)) *
        ∑ h ∈ M.image (fun d => d / f), F h / (Nat.totient h : ℝ) := by
      rw [sum_image hinj]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun h hh _ => div_nonneg (hF h hh) (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conductor_totient_mass_le_log (N f : ℕ) (hf : 0 < f) {D : ℝ}
    (hD : 1 ≤ D) (hND : (N : ℝ) ≤ D) :
    (∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ f ∣ d),
      1 / (Nat.totient d : ℝ)) ≤
      (1 / (Nat.totient f : ℝ)) *
        ((2 * primeEulerProductUpperConstant) * Real.log (2 * D)) := by
  have h := conductor_weighted_totient_mass_le N f hf (fun _ => 1) (by intros; norm_num)
  exact h.trans (mul_le_mul_of_nonneg_left (totient_sieve_squarefree_mass_le_log N hD hND)
    (by positivity))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sum_Ioc_smul_le_of_monotone
    (f : ℕ → ℝ) (g : ℕ → ℂ) {m n : ℕ} (hmn : m < n) {B : ℝ}
    (hf : ∀ i ∈ Icc (m + 1) n, 0 ≤ f i)
    (hmono : MonotoneOn f (Set.Icc (m + 1) n))
    (hprefix : ∀ i ∈ Icc m n, ‖∑ j ∈ range (i + 1), g j‖ ≤ B) :
    ‖∑ i ∈ Ioc m n, f i • g i‖ ≤ 2 * f n * B := by
  have hm1 : m + 1 ≤ n := by omega
  have hm1mem : m + 1 ∈ Icc (m + 1) n := mem_Icc.mpr ⟨le_rfl, hm1⟩
  have hnmem : n ∈ Icc (m + 1) n := mem_Icc.mpr ⟨hm1, le_rfl⟩
  have hsum : ∀ i ∈ Ioc m (n - 1),
      ‖(f (i + 1) - f i) • (∑ j ∈ range (i + 1), g j)‖ ≤
        (f (i + 1) - f i) * B := by
    intro i hi
    obtain ⟨hmi, hin⟩ := mem_Ioc.mp hi
    have hdiff : f i ≤ f (i + 1) :=
      hmono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdiff)]
    exact mul_le_mul_of_nonneg_left (hprefix i (mem_Icc.mpr ⟨by omega, by omega⟩))
      (sub_nonneg.mpr hdiff)
  have htel : (∑ i ∈ Ioc m (n - 1), (f (i + 1) - f i)) = f n - f (m + 1) := by
    rw [← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact sum_Ico_sub f hm1
  rw [sum_Ioc_by_parts f g hmn]
  calc
    _ ≤ ‖f n • (∑ j ∈ range (n + 1), g j)‖ +
        ‖f (m + 1) • (∑ j ∈ range (m + 1), g j)‖ +
        ‖∑ i ∈ Ioc m (n - 1),
          (f (i + 1) - f i) • (∑ j ∈ range (i + 1), g j)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ f n * B + f (m + 1) * B +
        ∑ i ∈ Ioc m (n - 1), (f (i + 1) - f i) * B := by
      gcongr
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf n hnmem)]
        exact mul_le_mul_of_nonneg_left (hprefix n (mem_Icc.mpr ⟨hmn.le, le_rfl⟩))
          (hf n hnmem)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf (m + 1) hm1mem)]
        exact mul_le_mul_of_nonneg_left (hprefix m (mem_Icc.mpr ⟨le_rfl, hmn.le⟩))
          (hf (m + 1) hm1mem)
      · exact (norm_sum_le _ _).trans (sum_le_sum hsum)
    _ = 2 * f n * B := by rw [← sum_mul, htel]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_sum_le_of_reciprocal_prefix (S : Finset ℕ) (F : ℕ → ℂ)
    {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hpos : ∀ p ∈ S, 0 < p) (hupper : ∀ p ∈ S, (p : ℝ) ≤ b)
    (hprefix : ∀ k : ℕ,
      ‖∑ p ∈ S.filter (fun p => p ≤ k), (1 / (p : ℝ)) • F p‖ ≤ B) :
    ‖∑ p ∈ S, F p‖ ≤ 2 * b * B := by
  classical
  let N := ⌊b⌋₊
  have hsub : S ⊆ Ioc 0 N := by
    intro p hp
    exact mem_Ioc.mpr ⟨hpos p hp, Nat.le_floor (hupper p hp)⟩
  by_cases hN : 0 < N
  · let g : ℕ → ℂ := fun p => if p ∈ S then (1 / (p : ℝ)) • F p else 0
    have hpref (k : ℕ) : (∑ j ∈ range (k + 1), g j) =
        ∑ p ∈ S.filter (fun p => p ≤ k), (1 / (p : ℝ)) • F p := by
      dsimp only [g]
      rw [← sum_filter]
      apply sum_congr
      · ext p
        simp only [mem_filter, mem_range, Nat.lt_succ_iff, and_comm]
      · intro p _
        rfl
    have hsum : (∑ p ∈ Ioc 0 N, (p : ℝ) • g p) = ∑ p ∈ S, F p := by
      calc
        _ = ∑ p ∈ Ioc 0 N, if p ∈ S then F p else 0 := by
          apply sum_congr rfl
          intro p _
          dsimp only [g]
          by_cases hp : p ∈ S
          · rw [if_pos hp, if_pos hp, smul_smul]
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
            simp [hp0]
          · simp [hp]
        _ = ∑ p ∈ (Ioc 0 N).filter (fun p => p ∈ S), F p := (sum_filter _ _).symm
        _ = ∑ p ∈ S, F p := by
          congr 1
          ext p
          simp only [mem_filter]
          exact ⟨fun h => h.2, fun hp => ⟨hsub hp, hp⟩⟩
    have h := norm_sum_Ioc_smul_le_of_monotone (fun n => (n : ℝ)) g hN
      (fun n _ => Nat.cast_nonneg n)
      (fun _ _ _ _ h => Nat.cast_le.mpr h)
      (fun k _ => by rw [hpref]; exact hprefix k)
    rw [hsum] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le hb) (by norm_num)) hB)
  · have hN0 : N = 0 := by omega
    have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := mem_Ioc.mp (hsub hp)
      omega
    rw [hS, sum_empty, norm_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_product_filter_prefix {a b c U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ((primeBand a b).filter
      (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V)).filter (fun p => p ≤ k) =
    (primeBand a (min b (k : ℝ))).filter
      (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V) := by
  ext p
  simp only [mem_filter, mem_primeBand_iff ha hb,
    mem_primeBand_iff ha (le_min hb (Nat.cast_nonneg k)), le_min_iff, Nat.cast_le]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_interval_bound
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V),
          χ (p : ZMod q)‖ ≤
            2 * b * C * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  have haq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have haa : 0 < Real.log a := Real.log_pos (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hB : 0 ≤ C * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by
    positivity
  have h := ordinary_sum_le_of_reciprocal_prefix
    ((primeBand a b).filter (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V))
    (fun p => χ (p : ZMod q)) hb hB
    (fun p hp => ((mem_primeBand_iff ha0 hb p).mp (mem_filter.mp hp).1).1.pos)
    (fun p hp => ((mem_primeBand_iff ha0 hb p).mp (mem_filter.mp hp).1).2.2)
    (fun k => by
      rw [primeBand_product_filter_prefix ha0 hb]
      exact hbound q hq χ hχ a (min b (k : ℝ)) c U V ha
        (le_min hb (Nat.cast_nonneg k)) hc hU hV)
  convert h using 1
  ring
end
section
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_le_average_add_integral {f B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hB : ∀ x ∈ Icc a b, 0 ≤ B x)
    (hfB : ∀ x ∈ Ioo a b, ‖deriv f x‖ ≤ B x)
    (hBi : IntervalIntegrable B volume a b) :
    f a ≤ (b - a)⁻¹ * (∫ x in a..b, f x) + ∫ x in a..b, B x := by
  have hfI : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab.le
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) :
      f a ≤ f y + ∫ x in a..b, B x := by
    have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
    have hspeed := norm_sub_le_integral_of_norm_deriv_le_of_le hy.1
      (hfc.mono hsub) (hfd.mono (Ioo_subset_Ioo le_rfl hy.2))
      (Filter.Eventually.of_forall (fun x hx => hfB x ⟨hx.1, hx.2.trans_le hy.2⟩))
      (hBi.mono_set (by simpa only [uIcc_of_le hy.1, uIcc_of_le hab.le] using hsub))
    have hmono : (∫ x in a..y, B x) ≤ ∫ x in a..b, B x :=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall (fun x hx => hB x ⟨hx.1.le, hx.2⟩))) hBi
    have hdiff : f a - f y ≤ ‖f y - f a‖ := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact le_abs_self _
    linarith
  have hint := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => f a) volume a b)
    (hfI.add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add hfI intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const] at hint
  simp only [smul_eq_mul] at hint
  have hlen : 0 < b - a := sub_pos.mpr hab
  apply (mul_le_mul_iff_right₀ hlen).mp
  calc
    (b - a) * f a ≤ (∫ x in a..b, f x) + (b - a) * ∫ x in a..b, B x := hint
    _ = (b - a) * ((b - a)⁻¹ * (∫ x in a..b, f x) + ∫ x in a..b, B x) := by
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_disjoint_interval_integrals_le {ι : Type*} (s : Finset ι)
    (l r : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hlr : ∀ i ∈ s, l i ≤ r i) (hal : ∀ i ∈ s, a ≤ l i)
    (hrb : ∀ i ∈ s, r i ≤ b)
    (hdisj : Set.Pairwise (↑s) (Function.onFun Disjoint (fun i => Ioc (l i) (r i))))
    {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (∑ i ∈ s, ∫ x in l i..r i, f x) ≤ ∫ x in a..b, f x := by
  have hfI : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hlocal (i : ι) (hi : i ∈ s) : IntegrableOn f (Ioc (l i) (r i)) :=
    hfI.1.mono_set (Ioc_subset_Ioc (hal i hi) (hrb i hi))
  have hsum : (∑ i ∈ s, ∫ x in l i..r i, f x) =
      ∑ i ∈ s, ∫ x in Ioc (l i) (r i), f x :=
    Finset.sum_congr rfl (fun i hi => intervalIntegral.integral_of_le (hlr i hi))
  rw [hsum]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hdisj hlocal,
    intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set hfI.1
  · exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall (fun x hx => hf0 x ⟨hx.1.le, hx.2⟩))
  · apply Filter.Eventually.of_forall
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨(hal i hi).trans_lt hxi.1, hxi.2.trans (hrb i hi)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_right_intervals_disjoint {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {δ : ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|) :
    Set.Pairwise (↑s) (Function.onFun Disjoint (fun i => Ioc (x i) (x i + δ))) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro y hyi hyj
  have hd := hsep i hi j hj hij
  rcases le_total (x i) (x j) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    linarith [hyi.2, hyj.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    linarith [hyj.2, hyi.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_samples_le_integrals {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hleft : ∀ i ∈ s, a ≤ x i) (hright : ∀ i ∈ s, x i + δ ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {f B : ℝ → ℝ} (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hf0 : ∀ y ∈ Icc a b, 0 ≤ f y) (hBc : ContinuousOn B (Icc a b))
    (hB0 : ∀ y ∈ Icc a b, 0 ≤ B y)
    (hfB : ∀ y ∈ Ioo a b, ‖deriv f y‖ ≤ B y) :
    (∑ i ∈ s, f (x i)) ≤ δ⁻¹ * (∫ y in a..b, f y) + ∫ y in a..b, B y := by
  have horder (i : ι) (hi : i ∈ s) : x i ≤ x i + δ := le_add_of_nonneg_right hδ.le
  have hdisj := separated_right_intervals_disjoint s x hsep
  have hpoint (i : ι) (hi : i ∈ s) : f (x i) ≤
      δ⁻¹ * (∫ y in x i..x i + δ, f y) + ∫ y in x i..x i + δ, B y := by
    have hcsub : Icc (x i) (x i + δ) ⊆ Icc a b :=
      Icc_subset_Icc (hleft i hi) (hright i hi)
    have hosub : Ioo (x i) (x i + δ) ⊆ Ioo a b :=
      Ioo_subset_Ioo (hleft i hi) (hright i hi)
    simpa only [add_sub_cancel_left] using endpoint_le_average_add_integral
      (lt_add_of_pos_right (x i) hδ) (hfc.mono hcsub) (hfd.mono hosub)
      (fun y hy => hB0 y (hcsub hy)) (fun y hy => hfB y (hosub hy))
      ((hBc.mono hcsub).intervalIntegrable_of_Icc (horder i hi))
  calc
    (∑ i ∈ s, f (x i)) ≤ ∑ i ∈ s,
        (δ⁻¹ * (∫ y in x i..x i + δ, f y) + ∫ y in x i..x i + δ, B y) :=
      Finset.sum_le_sum hpoint
    _ = δ⁻¹ * (∑ i ∈ s, ∫ y in x i..x i + δ, f y) +
        ∑ i ∈ s, ∫ y in x i..x i + δ, B y := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ δ⁻¹ * (∫ y in a..b, f y) + ∫ y in a..b, B y :=
      (add_le_add)
        (mul_le_mul_of_nonneg_left
          (sum_disjoint_interval_integrals_le s x (fun i => x i + δ)
            hab horder hleft hright hdisj hfc hf0) (inv_nonneg.mpr hδ.le))
        (sum_disjoint_interval_integrals_le s x (fun i => x i + δ)
          hab horder hleft hright hdisj hBc hB0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_samples_norm_sq_le {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (x : ι → ℝ) {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hleft : ∀ i ∈ s, a ≤ x i) (hright : ∀ i ∈ s, x i + δ ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    (F F' : ℝ → E) (hF : ∀ y, HasDerivAt F (F' y) y) (hF' : Continuous F') :
    (∑ i ∈ s, ‖F (x i)‖ ^ 2) ≤
      δ⁻¹ * (∫ y in a..b, ‖F y‖ ^ 2) +
        2 * ∫ y in a..b, ‖F y‖ * ‖F' y‖ := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun y => (hF y).continuousAt)
  have hbound (y : ℝ) :
      ‖deriv (fun y => ‖F y‖ ^ 2) y‖ ≤ 2 * (‖F y‖ * ‖F' y‖) := by
    rw [(hF y).norm_sq.deriv, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F y) (F' y)) (by norm_num)
  have h := separated_samples_le_integrals s x hδ hab hleft hright hsep
    (hFc.norm.pow 2).continuousOn
    (fun y _ => (hF y).norm_sq.differentiableAt.differentiableWithinAt)
    (fun y _ => sq_nonneg ‖F y‖)
    ((hFc.norm.mul hF'.norm).const_mul 2).continuousOn
    (fun y _ => by dsimp; positivity) (fun y _ => hbound y)
  simpa only [Pi.pow_apply, Pi.mul_apply, intervalIntegral.integral_const_mul] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_samples_norm_sq_le_energy {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (x : ι → ℝ) {δ a b K Q : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hleft : ∀ i ∈ s, a ≤ x i) (hright : ∀ i ∈ s, x i + δ ≤ b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    (F F' : ℝ → E) (hF : ∀ y, HasDerivAt F (F' y) y) (hF' : Continuous F')
    (hK : 0 < K) (henergy : (∫ y in a..b, ‖F y‖ ^ 2) ≤ Q)
    (hderiv : (∫ y in a..b, ‖F' y‖ ^ 2) ≤ K ^ 2 * Q) :
    (∑ i ∈ s, ‖F (x i)‖ ^ 2) ≤ (δ⁻¹ + 2 * K) * Q := by
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun y => (hF y).continuousAt)
  have hFI : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume a b :=
    (hFc.norm.pow 2).intervalIntegrable _ _
  have hF'I : IntervalIntegrable (fun y => ‖F' y‖ ^ 2) volume a b :=
    (hF'.norm.pow 2).intervalIntegrable _ _
  have hprodI : IntervalIntegrable (fun y => ‖F y‖ * ‖F' y‖) volume a b :=
    (hFc.norm.mul hF'.norm).intervalIntegrable _ _
  have hyoung := intervalIntegral.integral_mono_on hab
    (hprodI.const_mul (2 * K)) ((hFI.const_mul (K ^ 2)).add hF'I)
    (fun y _ => show 2 * K * (‖F y‖ * ‖F' y‖) ≤ K ^ 2 * ‖F y‖ ^ 2 + ‖F' y‖ ^ 2 by
      nlinarith [sq_nonneg (K * ‖F y‖ - ‖F' y‖)])
  rw [intervalIntegral.integral_add (hFI.const_mul (K ^ 2)) hF'I,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hyoung
  have hscaled := mul_le_mul_of_nonneg_left henergy (sq_nonneg K)
  have hcross : 2 * (∫ y in a..b, ‖F y‖ * ‖F' y‖) ≤ 2 * K * Q := by
    apply (mul_le_mul_iff_right₀ hK).mp
    nlinarith only [hyoung, hderiv, hscaled]
  calc
    (∑ i ∈ s, ‖F (x i)‖ ^ 2) ≤
        δ⁻¹ * (∫ y in a..b, ‖F y‖ ^ 2) +
          2 * ∫ y in a..b, ‖F y‖ * ‖F' y‖ :=
      separated_samples_norm_sq_le s x hδ hab hleft hright hsep F F' hF hF'
    _ ≤ δ⁻¹ * Q + 2 * K * Q :=
      (add_le_add) (mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hδ.le)) hcross
    _ = (δ⁻¹ + 2 * K) * Q := by ring
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduced_nat_cross_mul_injective {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hab : a.Coprime b) (hcd : c.Coprime d)
    (hcross : a * d = c * b) : a = c ∧ b = d := by
  have hbd : b ∣ d := hab.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left b c)
  have hdb : d ∣ b := hcd.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact dvd_mul_left d a)
  have heq : b = d := Nat.dvd_antisymm hbd hdb
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_right hb hcross, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_fraction_separation {a b c d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hcross : a * d ≠ c * b) :
    1 / ((b : ℝ) * d) ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : (1 : ℝ) ≤ |(a : ℝ) * d - (c : ℝ) * b| := by
    rcases lt_or_gt_of_ne hcross with h | h
    · have hh : (a : ℝ) * d + 1 ≤ (c : ℝ) * b := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : (c : ℝ) * b + 1 ≤ (a : ℝ) * d := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [div_sub_div _ _ hbR.ne' hdR.ne', abs_div, abs_of_pos (mul_pos hbR hdR)]
  simpa only [mul_comm (b : ℝ) (c : ℝ)] using
    div_le_div_of_nonneg_right hgap (mul_pos hbR hdR).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_reduced_fraction_separation {a b c d : ℕ} {R : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hab : a.Coprime b) (hcd : c.Coprime d)
    (hneq : (a, b) ≠ (c, d)) (hbR : (b : ℝ) ≤ R) (hdR : (d : ℝ) ≤ R) :
    1 / R ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : 0 < R := hb0.trans_le hbR
  have hcross : a * d ≠ c * b := by
    intro heq
    obtain ⟨h1, h2⟩ := reduced_nat_cross_mul_injective hb hd hab hcd heq
    exact hneq (Prod.ext h1 h2)
  have hbdR : (b : ℝ) * d ≤ R ^ 2 := by
    simpa only [pow_two] using mul_le_mul hbR hdR hd0.le hR.le
  exact (one_div_le_one_div_of_le (mul_pos hb0 hd0) hbdR).trans
    (nat_fraction_separation hb hd hcross)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduced_fraction_samples_data (s : Finset (ℕ × ℕ)) {R : ℝ}
    (hs : ∀ v ∈ s, 0 < v.2 ∧ v.1 < v.2 ∧ v.1.Coprime v.2 ∧ (v.2 : ℝ) ≤ R) :
    (∀ v ∈ s, (0 : ℝ) ≤ (v.1 : ℝ) / v.2 ∧ (v.1 : ℝ) / v.2 < 1) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w →
        1 / R ^ 2 ≤ |(v.1 : ℝ) / v.2 - (w.1 : ℝ) / w.2|) := by
  constructor
  · intro v hv
    obtain ⟨hd, ha, _, _⟩ := hs v hv
    refine ⟨by positivity, (div_lt_one (by exact_mod_cast hd)).mpr ?_⟩
    exact_mod_cast ha
  · intro v hv w hw hneq
    obtain ⟨hb, _, hab, hbR⟩ := hs v hv
    obtain ⟨hd, _, hcd, hdR⟩ := hs w hw
    exact bounded_reduced_fraction_separation hb hd hab hcd (by simpa using hneq) hbR hdR
end
section
open Finset MeasureTheory
open scoped ComplexConjugate Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFourierSum (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ s, a n * fourier n (x : AddCircle (1 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFourierDerivative (s : Finset ℤ) (a : ℤ → ℂ) : ℝ → ℂ :=
  finiteFourierSum s (fun n => a n * (2 * Real.pi * Complex.I * n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_fourier_real (n : ℤ) :
    Continuous (fun x : ℝ => fourier n (x : AddCircle (1 : ℝ))) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_fourier 1 n x).continuousAt)
section
variable
  (s : Finset ℤ)
  (a : ℤ → ℂ)
include s a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_finiteFourierSum  :
    Continuous (finiteFourierSum s a) := by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul (continuous_fourier_real n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_finiteFourierDerivative  :
    Continuous (finiteFourierDerivative s a) :=
  continuous_finiteFourierSum s _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_finiteFourierSum  (x : ℝ) :
    HasDerivAt (finiteFourierSum s a) (finiteFourierDerivative s a x) x := by
  have h := HasDerivAt.sum (u := s)
    (fun n _ => (hasDerivAt_fourier 1 n x).const_mul (a n))
  have hf : (∑ n ∈ s, fun y : ℝ => a n * fourier n (y : AddCircle (1 : ℝ))) =
      finiteFourierSum s a := by
    funext y
    simp only [Finset.sum_apply, finiteFourierSum]
  rw [hf] at h
  have hd : (∑ n ∈ s, a n * (2 * Real.pi * Complex.I * n / (1 : ℂ) *
      fourier n (x : AddCircle (1 : ℝ)))) = finiteFourierDerivative s a x := by
    simp only [finiteFourierDerivative, finiteFourierSum, div_one, mul_assoc]
  exact hd ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierSum_periodic  :
    Function.Periodic (finiteFourierSum s a) 1 := by
  intro x
  simp only [finiteFourierSum, AddCircle.coe_add_period]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_fourier_cross (m n : ℤ) :
    (∫ x in (0 : ℝ)..1, conj (fourier m (x : AddCircle (1 : ℝ))) *
      fourier n (x : AddCircle (1 : ℝ))) = if m = n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) n) m
  rw [fourierCoeff_eq_intervalIntegral (fourier n) m 0] at h
  simpa only [one_div_one, one_smul, zero_add, fourier_neg, smul_eq_mul,
    Pi.single_apply, eq_comm] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierSum_energy_one (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..1, ‖finiteFourierSum s a x‖^2) = ∑ n ∈ s, ‖a n‖^2 := by
  have hcont (m n : ℤ) : Continuous (fun x : ℝ =>
      (conj (a m) * a n) * (conj (fourier m (x : AddCircle (1 : ℝ))) *
        fourier n (x : AddCircle (1 : ℝ)))) := by
    exact continuous_const.mul ((continuous_fourier_real m).star.mul (continuous_fourier_real n))
  have hpoint (x : ℝ) : conj (finiteFourierSum s a x) * finiteFourierSum s a x =
      ∑ m ∈ s, ∑ n ∈ s, (conj (a m) * a n) *
        (conj (fourier m (x : AddCircle (1 : ℝ))) * fourier n (x : AddCircle (1 : ℝ))) := by
    simp only [finiteFourierSum, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    ring
  have hc : (∫ x in (0 : ℝ)..1, conj (finiteFourierSum s a x) * finiteFourierSum s a x) =
      ∑ n ∈ s, conj (a n) * a n := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum
      (fun m _ => (continuous_finsetSum s (fun n _ => hcont m n)).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro m hm
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont m n).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, integral_fourier_cross]
    simp [hm]
  have hnorm (z : ℂ) : conj z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm] at hc
  rw [intervalIntegral.integral_ofReal] at hc
  exact_mod_cast hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierSum_energy_two (s : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x in (0 : ℝ)..2, ‖finiteFourierSum s a x‖^2) = 2 * ∑ n ∈ s, ‖a n‖^2 := by
  have hp : Function.Periodic (fun x => ‖finiteFourierSum s a x‖^2) 1 :=
    (finiteFourierSum_periodic s a).comp (fun z : ℂ => ‖z‖^2)
  have h := hp.intervalIntegral_add_zsmul_eq (2 : ℤ) 0
    (fun u v => ((continuous_finiteFourierSum s a).norm.pow 2).intervalIntegrable u v)
  norm_num only [zero_add, zsmul_eq_mul, Int.cast_ofNat, mul_one] at h
  rw [h, finiteFourierSum_energy_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierDerivative_coefficient_bound
    (s : Finset ℤ) (a : ℤ → ℂ) {N : ℝ} (_hN : 0 ≤ N)
    (hfreq : ∀ n ∈ s, |(n : ℝ)| ≤ N) :
    (∑ n ∈ s, ‖a n * (2 * Real.pi * Complex.I * n)‖^2) ≤
      (2 * Real.pi * N)^2 * ∑ n ∈ s, ‖a n‖^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hcoeff : ‖(2 * Real.pi * Complex.I * n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    norm_num
  rw [norm_mul, hcoeff, mul_pow]
  have hmono : (2 * Real.pi * |(n : ℝ)|)^2 ≤ (2 * Real.pi * N)^2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hfreq n hn) (by positivity)) 2
  nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg ‖a n‖)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierDerivative_energy_two_le
    (s : Finset ℤ) (a : ℤ → ℂ) {N : ℝ} (hN : 0 ≤ N)
    (hfreq : ∀ n ∈ s, |(n : ℝ)| ≤ N) :
    (∫ x in (0 : ℝ)..2, ‖finiteFourierDerivative s a x‖^2) ≤
      (2 * Real.pi * N)^2 * (2 * ∑ n ∈ s, ‖a n‖^2) := by
  rw [finiteFourierDerivative, finiteFourierSum_energy_two]
  have h := mul_le_mul_of_nonneg_left (finiteFourierDerivative_coefficient_bound s a hN hfreq)
    (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith
end
section
open Finset ZMod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_gaussSum_mul_star {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * star (gaussSum χ ZMod.stdAddChar) = (q : ℂ) := by
  have hs : (∑ a : ZMod q, ZMod.stdAddChar a * χ⁻¹ (-a)) =
      gaussSum χ⁻¹ (ZMod.stdAddChar)⁻¹ := by
    rw [gaussSum]
    apply Fintype.sum_equiv (Equiv.neg (ZMod q))
    intro a
    simp only [Equiv.neg_apply, AddChar.inv_apply, neg_neg, mul_comm]
  have hh := congrFun (ZMod.dft_dft (χ : ZMod q → ℂ)) (-1)
  rw [ZMod.dft_apply] at hh
  simp only [hχ.fourierTransform_eq_inv_mul_gaussSum, mul_neg_one, neg_neg,
    smul_eq_mul, map_one] at hh
  simp_rw [← mul_assoc] at hh
  rw [← sum_mul, hs, ← star_gaussSum_eq] at hh
  simpa only [mul_comm, mul_one] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_gaussSum_norm_sq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  have h := congrArg Complex.re (primitive_gaussSum_mul_star hχ)
  simpa only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re,
    Complex.sq_norm] using h
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def minorProductPhase (ζ α : ℝ) (p q : ℕ) : ℂ :=
  Complex.exp (Complex.I * (ζ * Real.log ((p : ℝ) * q) +
    2 * Real.pi * (α * ((p : ℝ) * q)) : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minor_product_phase_factor (ζ α : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    minorProductPhase ζ α p q =
      Complex.exp ((ζ * Real.log (p : ℝ) : ℝ) * Complex.I) *
      Complex.exp ((ζ * Real.log (q : ℝ) : ℝ) * Complex.I) *
      (Complex.exp (Complex.I * (2 * Real.pi * (α * q) : ℝ))) ^ p := by
  unfold minorProductPhase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
    Real.log_mul (by exact_mod_cast Nat.ne_of_gt hp) (by exact_mod_cast Nat.ne_of_gt hq)]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minor_product_phase_dyadic_bound
    {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (hπ : ∀ x, 0 < π x) (hτ : ∀ y, 0 < τ y)
    (U V : ℕ) (hU : 0 < U) (hV : 0 < V)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (f : X → ℂ) (g : Y → ℂ)
    (hf : ∀ x, f x ≠ 0 → U ≤ π x ∧ π x < 2 * U)
    (hg : ∀ y, g y ≠ 0 → V ≤ τ y ∧ τ y < 2 * V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (ζ : ℝ) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      minorProductPhase ζ ((u : ℝ) / r + β) (π x) (τ y)‖ ^ 2 ≤
      6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (V : ℝ) + (r : ℝ) / ((U : ℝ) * V)) *
        (∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2 := by
  let χ := fun x => Complex.exp ((ζ * Real.log (π x : ℝ) : ℝ) * Complex.I)
  let ψ := fun y => Complex.exp ((ζ * Real.log (τ y : ℝ) : ℝ) * Complex.I)
  have hχ : ∀ x, ‖χ x‖ = 1 := fun x => real_mellin_factor_norm ζ (π x)
  have hψ : ∀ y, ‖ψ y‖ = 1 := fun y => real_mellin_factor_norm ζ (τ y)
  have hb := supported_weighted_product_dyadic_clean_bound π τ U V hU hV μ ν hμ hν
    (fun x => χ x * f x) (fun y => ψ y * g y)
    (fun x hx => hf x ((unit_test_modulation_ne_zero_iff χ f hχ x).mp hx))
    (fun y hy => hg y ((unit_test_modulation_ne_zero_iff ψ g hψ y).mp hy))
    hC hD hμatom hνatom hr hcop hβ
  rw [unit_test_modulation_energy μ χ f hχ, unit_test_modulation_energy ν ψ g hψ] at hb
  convert hb using 2
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [minor_product_phase_factor ζ _ (hπ x) (hτ y)]
  dsimp only [χ, ψ]
  ring
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_enlarged_dyad_coefficient_le {U V r L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hr : 0 < r) (hL : 1 ≤ L) :
    ((1 + 12 * V / r) * (8 * U + 2 * r * L)) / (U * V) ≤
      96 * L * (1 / r + 1 / U + 1 / V + r / (U * V)) := by
  apply (div_le_iff₀ (mul_pos hU hV)).mpr
  have he : 96 * L * (1 / r + 1 / U + 1 / V + r / (U * V)) * (U * V) =
      (12 * (1 + V / r)) * (8 * L * (U + r)) := by
    field_simp
    ring
  rw [he]
  apply mul_le_mul
  · have heq : 1 + 12 * V / r = 12 * (1 + V / r) - 11 := by ring
    rw [heq]
    linarith
  · nlinarith [mul_nonneg hU.le (sub_nonneg.mpr hL), mul_pos hr (lt_of_lt_of_le zero_lt_one hL)]
  · positivity
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_enlarged_dyad_energy_le {U V r L C D E F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hr : 0 < r) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    ((1 + 12 * V / r) * (8 * U + 2 * r * L)) *
      ((C / (U / 2)) * 4 * E) * ((D / (V / 2)) * 4 * F) ≤
      1024 * (6 * C * D * L * (1 / r + 1 / U + 1 / V + r / (U * V)) * E * F) := by
  have hm := mul_le_mul_of_nonneg_right (rational_enlarged_dyad_coefficient_le hU hV hr hL)
    (show 0 ≤ 64 * C * D * E * F by positivity)
  convert hm using 1 <;> first | rfl | (field_simp; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_sub_le_thirty_three_sqrt {a b : ℂ} {H : ℝ}
    (hH : 0 ≤ H) (ha : ‖a‖ ^ 2 ≤ H) (hb : ‖b‖ ^ 2 ≤ 1024 * H) :
    ‖a - b‖ ≤ 33 * Real.sqrt H := by
  have hs := Real.sq_sqrt hH
  have hp := Real.sqrt_nonneg H
  have ha' : ‖a‖ ≤ Real.sqrt H := by nlinarith [norm_nonneg a]
  have hb' : ‖b‖ ≤ 32 * Real.sqrt H := by nlinarith [norm_nonneg b]
  exact (norm_sub_le a b).trans (by linarith)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_dirichlet_dichotomy (α L q U V : ℝ)
    (hL : 1 ≤ L) (hq : 0 ≤ q) (hU : L ^ q ≤ U) (hV : L ^ q ≤ V) :
    ∃ (u : ℤ) (r : ℕ) (β : ℝ), 0 < r ∧ (r : ℤ).gcd u = 1 ∧
      α = (u : ℝ) / r + β ∧ |β| ≤ 1 / (r : ℝ) ^ 2 ∧
      |β| * (U * V) ≤ L ^ q ∧ (r : ℝ) / (U * V) ≤ L ^ (-q) ∧
      (r ≤ ⌊L ^ q⌋₊ ∨ L ^ q < (r : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp : 0 < L ^ q := Real.rpow_pos_of_pos hL0 q
  have hp1 : 1 ≤ L ^ q := Real.one_le_rpow hL hq
  have hU0 : 0 < U := hp.trans_le hU
  have hV1 : 1 ≤ V := hp1.trans hV
  have hV0 : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  have hprod : L ^ q ≤ U * V := hU.trans (le_mul_of_one_le_right hU0.le hV1)
  obtain ⟨u, r, β, hr, hrb, hcop, heq, hβ, hscale⟩ :=
    dirichlet_scaled_decomposition α (U * V) (L ^ q) (mul_pos hU0 hV0) hp
      ((one_le_div hp).mpr hprod)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨u, r, β, hr, hcop, heq, hβ, hscale.trans ?_, ?_, ?_⟩
  · exact div_le_self hp.le hr1
  · rw [Real.rpow_neg hL0.le, ← one_div]
    apply (div_le_iff₀ (mul_pos hU0 hV0)).mpr
    calc
      (r : ℝ) ≤ U * V / L ^ q := hrb
      _ = 1 / L ^ q * (U * V) := by ring
  · by_cases h : r ≤ ⌊L ^ q⌋₊
    · exact Or.inl h
    · exact Or.inr ((Nat.floor_lt hp.le).mp (Nat.lt_of_not_ge h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minor_arc_factor_absorption {L H B : ℝ}
    (hL : 33 ≤ L) (hH : H ≤ L ^ (-2 * B - 2)) :
    33 * Real.sqrt H ≤ L ^ (-B) := by
  have hL0 : 0 < L := by linarith
  have hs : Real.sqrt H ≤ L ^ (-B - 1) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      H ≤ L ^ (-2 * B - 2) := hH
      _ = (L ^ (-B - 1)) ^ 2 := by
        rw [show -2 * B - 2 = (-B - 1) + (-B - 1) by ring, Real.rpow_add hL0]
        ring
  calc
    _ ≤ L * L ^ (-B - 1) := mul_le_mul hL hs (Real.sqrt_nonneg _) (by positivity)
    _ = L ^ (-B) := by
      calc
        _ = L ^ (1 + (-B - 1)) := by rw [Real.rpow_add hL0, Real.rpow_one]
        _ = _ := by congr 1; ring
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_gram_error_le {C V a ξ : ℝ} {Q : ℕ}
    (hC : 0 ≤ C) (hV : 0 ≤ V) (ha : 2 ≤ a) (hξ : 0 ≤ ξ) (hQ : 0 < Q) :
    (Q * Q - 1 : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ primeKernelError C Q V a ξ := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hq : (1 : ℝ) ≤ (Q * Q : ℕ) := by exact_mod_cast Nat.mul_pos hQ hQ
  have hlogq := Real.log_nonneg hq
  unfold primeKernelError
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.sub_le (Q * Q) 1
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_kernel_error_and_energy_small (c C q v x D : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℕ) (V ξ a : ℝ), 0 < Q →
      (Q : ℝ) ≤ L ^ q → L ^ (-v) ≤ V → L ^ (-x) ≤ ξ → Real.exp (L ^ c) ≤ a →
      primeKernelError C Q V a ξ ≤ L ^ (-D) ∧
      (Q * Q - 1 : ℕ) * (((C / V) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 := by
  filter_upwards [eventually_prime_kernel_reproduction_error_small c C q v x D hc hC,
    eventually_ge_atTop (1 : ℝ)] with L herror hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  intro Q V ξ a hQ hQb hV hξ ha
  have herr : primeKernelError C Q V a ξ ≤ L ^ (-D) := herror Q V ξ a hQ hQb hV hξ ha
  have ha2 : 2 ≤ a := by
    calc
      2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (L ^ c) := Real.exp_le_exp.mpr (Real.one_le_rpow hL hc.le)
      _ ≤ a := ha
  refine ⟨herr, (prime_kernel_gram_error_le hC.le ?_ ha2 ?_ hQ).trans (herr.trans ?_)⟩
  · exact (Real.rpow_pos_of_pos hL0 (-v)).le.trans hV
  · exact (Real.rpow_pos_of_pos hL0 (-x)).le.trans hξ
  · simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (show -D ≤ 0 by linarith)
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullDoubledGhostStepEnergy {J K : Type*}
    (ρ v vmin vmax : ℝ) (T groups : ℕ) : Option (J ⊕ K) → ℝ
  | none => 1
  | some (Sum.inl _) => physicalGhostUniformEnergyBound ρ (2 * vmax) v ^ groups
  | some (Sum.inr _) => unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ groups
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathCount {K : Type u} {X : Type v} (E : K → X → Type w)
    (target : ∀ k x, E k x → X) (count : ∀ k x, E k x → ℕ) :
    ∀ steps x, FiniteEventPath E target steps x → ℕ
  | [], _, _ => 0
  | k :: steps, x, ⟨e, p⟩ =>
      count k x e + finiteEventPathCount E target count steps (target k x e) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_weight_eq_pow_mul {K : Type u} {X : Type v}
    (E : K → X → Type w) (target : ∀ k x, E k x → X)
    (weight marked : ∀ k x, E k x → ℝ) (count : ∀ k x, E k x → ℕ) (a : ℝ)
    (h : ∀ k x e, marked k x e = a ^ count k x e * weight k x e)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x) :
    finiteEventPathWeight E target marked steps x p =
      a ^ finiteEventPathCount E target count steps x p *
        finiteEventPathWeight E target weight steps x p := by
  induction steps generalizing x with
  | nil => simp only [finiteEventPathWeight, finiteEventPathCount, pow_zero, one_mul]
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    simp only [finiteEventPathWeight, finiteEventPathCount, h, ih, pow_add]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventWeight_birth_scale {P Z : Type*} (A D C ν : Z → ℝ)
    (a : ℝ) (t B : ℕ) (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) :
    boundedGhostEventWeight A D (fun z => a * C z) ν t B s e =
      a ^ e.1.val * boundedGhostEventWeight A D C ν t B s e := by
  unfold boundedGhostEventWeight
  split_ifs
  · simp only [mul_assoc, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  · exact (mul_zero _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostJointEventWeight_birth_scale {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D C ν : ∀ g, Z g → ℝ) (a : ℝ)
    (t : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z t B)
    (e : CoupledGhostEvent t B s) :
    coupledGhostJointEventWeight A D (fun g z => a * C g z) ν t B s e =
      a ^ (∑ g, (e g).1.val) * coupledGhostJointEventWeight A D C ν t B s e := by
  unfold coupledGhostJointEventWeight
  split_ifs
  · simp_rw [boundedGhostEventWeight_birth_scale]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  · exact (mul_zero _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalGhostBirth_scale {P : Type*} (n : P → ℕ) (q ρ V a : ℝ)
    (z : UnrestrictedResidueParticle n) :
    physicalGhostBirth n q ρ (a * V) z = a * physicalGhostBirth n q ρ V z := by
  unfold physicalGhostBirth
  split_ifs <;> ring
section Full
variable {J K G : Type*} [Fintype G] {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ)
end Full
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_major_arc_dyadic_pairing (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ →
    ∀ U T : ℝ, 0 ≤ U → 0 ≤ T →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ x, f x ≠ 0 → U ≤ ((∏ k, (x k).val : ℕ) : ℝ) ∧
      ((∏ k, (x k).val : ℕ) : ℝ) ≤ 2 * U) →
    (∀ y, g y ≠ 0 → T ≤ ((∏ k, (y k).val : ℕ) : ℝ) ∧
      ((∏ k, (y k).val : ℕ) : ℝ) ≤ 2 * T) →
    ∀ r : ℕ, 0 < r → r ≤ Q → ∀ u : ℤ, ∀ ζ β : ℝ,
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let cellP := fun x : (∀ k, P k) => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))
    let cellR := fun y : (∀ k, R k) => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
        2 * Real.pi * (((u : ℝ) / r + β) *
          (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)‖ ≤
      (Real.sqrt (((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ) +
        (2 * h * (|ζ| + 2 * Real.pi * |β| * (16 * U * T))) * (Q * Q : ℕ) * (Q * Q : ℕ) +
        Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ + primeKernelError C Q (W j) a' ξ +
          primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ)) *
      Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  obtain ⟨C, hC, hpoint⟩ := prime_major_arc_comparison.{u} hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ U T hU hT f g hf hg r hr hrQ u ζ β
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let cellP := fun x : (∀ k, P k) => upperLogCell h (Real.log (∏ k, (x k).val : ℕ))
  let cellR := fun y : (∀ k, R k) => upperLogCell h (Real.log (∏ k, (y k).val : ℕ))
  let keptP := primeProductRetainedCells P V h ξ
  let keptR := primeProductRetainedCells R W h ξ
  let KA := primeProductIdealKernel P V Q h keptP
  let KB := primeProductIdealKernel R W Q h keptR
  let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
    (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
      2 * Real.pi * (((u : ℝ) / r + β) *
        (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
  let comparison := fun x y => finiteTwoKernelAverage μ ν KA KB x y phase
  let E := fun x y => cellP x ∉ keptP ∨ cellR y ∉ keptR
  let ε := (2 * h * (|ζ| + 2 * Real.pi * |β| * (16 * U * T))) * (Q * Q : ℕ) * (Q * Q : ℕ) +
    Real.sqrt (Q : ℝ) * (primeKernelError C Q (V i) a ξ + primeKernelError C Q (W j) a' ξ +
      primeKernelError C Q (V i) a ξ * primeKernelError C Q (W j) a' ξ)
  have hμ (x : ∀ k, P k) : 0 ≤ μ x :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (x k))
  have hν (y : ∀ k, R k) : 0 ≤ ν y :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (y k))
  have hμmass : ∑ x, μ x = 1 :=
    finite_product_weight_sum_one _ (fun k => physical_label_law_sum V k (hV k) (hVP k))
  have hνmass : ∑ y, ν y = 1 :=
    finite_product_weight_sum_one _ (fun k => physical_label_law_sum W k (hW k) (hWR k))
  have hraw (x : ∀ k, P k) (y : ∀ k, R k) : ‖phase x y‖ ≤ 1 := by
    have hn (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    exact (hn _).le
  have hzero (x : ∀ k, P k) (y : ∀ k, R k) (he : E x y) : comparison x y = 0 := by
    rcases he with hx | hy
    · apply finite_two_kernel_average_zero_left
      intro d
      exact prime_ideal_kernel_zero_of_right_discarded P V Q h keptP d x hx
    · apply finite_two_kernel_average_zero_right
      intro e
      exact prime_ideal_kernel_zero_of_right_discarded R W Q h keptR e y hy
  have hε : 0 ≤ ε := by
    have hεA := prime_kernel_error_nonneg hC.le (hV i).le ha hξ.le hQ
    have hεB := prime_kernel_error_nonneg hC.le (hW j).le ha' hξ.le hQ
    dsimp only [ε]
    positivity
  have hclose (x : ∀ k, P k) (y : ∀ k, R k)
      (hfx : f x ≠ 0) (hgy : g y ≠ 0) (he : ¬ E x y) :
      ‖phase x y - comparison x y‖ ≤ ε := by
    have hx : cellP x ∈ keptP := not_not.mp (not_or.mp he).1
    have hy : cellR y ∈ keptR := not_not.mp (not_or.mp he).2
    have hc := prime_kernel_pair_dyadic_cap P V R W Q
      (fun k p hp => (hP k p hp).1.pos) (fun k p hp => (hR k p hp).1.pos)
      hh hh2 keptP keptR hU hT x y (hf x hfx).2 (hg y hgy).2
    have hp := hpoint Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hξ keptP keptR
      (fun d hd => prime_product_retained_cell_mass P V h ξ hd)
      (fun e he => prime_product_retained_cell_mass R W h ξ he)
      x y hx hy r hr hrQ u ζ β (16 * U * T) (by positivity) hc.1 hc.2
    rw [norm_sub_rev]
    exact hp
  have hpair := finite_retained_comparison_pairing_supported μ ν hμ hν hμmass hνmass
    E phase comparison hraw hzero f g hε hclose
  have hmass : finitePairEventMass μ ν E ≤
      ((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ :=
    finite_pair_discarded_mass_le μ ν hμ hν hμmass hνmass cellP cellR hξ.le
  have heps : Real.sqrt (finitePairEventMass μ ν E) + ε ≤
      Real.sqrt (((finiteOccupiedCells cellP).card + (finiteOccupiedCells cellR).card : ℝ) * ξ) + ε :=
    (add_le_add) (Real.sqrt_le_sqrt hmass) le_rfl
  have hbound := hpair.trans (mul_le_mul_of_nonneg_right heps (Real.sqrt_nonneg _))
  simpa only [ε, add_assoc] using hbound
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_identity {G : Type*} [DecidableEq G] {Y : G → Type*}
    (g : G) (f : (∀ h, Y h) → ℂ) : finiteCoordinateLift g (fun v => v) f = f := by
  funext x
  simp only [finite_coordinate_lift_eq_update, Function.update_eq_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_composition {G : Type*} [DecidableEq G] {Y : G → Type*}
    (g : G) (P Q : (Y g → ℂ) → Y g → ℂ) (f : (∀ h, Y h) → ℂ) :
    finiteCoordinateLift g P (finiteCoordinateLift g Q f) =
      finiteCoordinateLift g (fun v => P (Q v)) f := by
  funext x
  simp only [finite_coordinate_lift_eq_update, Function.update_self, Function.update_idem]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_unflatten_update {G : Type*} [DecidableEq G]
    {I X : G → Type*} [∀ g, DecidableEq (I g)]
    (x : ∀ a : Sigma I, X a.1) (g : G) (i : I g) (v : X g) :
    finiteGroupFlattenEquiv.symm (Function.update x ⟨g, i⟩ v) =
      Function.update (finiteGroupFlattenEquiv.symm x) g
        (Function.update (finiteGroupFlattenEquiv.symm x g) i v) := by
  funext h j
  by_cases hh : h = g
  · subst h
    by_cases hj : j = i
    · subst j
      simp only [finite_group_unflatten_apply, Function.update_self]
    · have hs : (⟨g, j⟩ : Sigma I) ≠ ⟨g, i⟩ := by simpa using hj
      simp only [finite_group_unflatten_apply, Function.update_of_ne hs, Function.update_self,
        Function.update_of_ne hj]
  · have hs : (⟨h, j⟩ : Sigma I) ≠ ⟨g, i⟩ := fun he => hh (congrArg Sigma.fst he)
    simp only [finite_group_unflatten_apply, Function.update_of_ne hs, Function.update_of_ne hh]
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  {I X : G → Type*}
  [sharedInstance3 : ∀ g, DecidableEq (I g)]
  [sharedInstance4 : ∀ g, Fintype (X g)]
  (μ : ∀ g, X g → ℝ)
  (g : G)
include G sharedInstance1 I X sharedInstance3 sharedInstance4 μ g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_average  (i : I g) (f : (∀ g, I g → X g) → ℂ) :
    finiteCoordinateAverage (fun a : Sigma I => μ a.1) ⟨g, i⟩ (finiteGroupFlattenFunction f) =
      finiteGroupFlattenFunction (finiteCoordinateLift g
        (finiteCoordinateAverage (fun _ : I g => μ g) i) f) := by
  funext x
  rw [finite_coordinate_average_update]
  change (∑ y, (μ g y : ℂ) * f (finiteGroupFlattenEquiv.symm (Function.update x ⟨g, i⟩ y))) = _
  simp only [finite_group_unflatten_update]
  change _ = finiteCoordinateLift g (finiteCoordinateAverage (fun _ : I g => μ g) i) f
    (finiteGroupFlattenEquiv.symm x)
  rw [finite_coordinate_lift_eq_update, finite_coordinate_average_update]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_choice  (i : I g) (S : Finset (Sigma I)) (A : Finset (I g))
    (hi : (⟨g, i⟩ : Sigma I) ∈ S ↔ i ∈ A) (f : (∀ g, I g → X g) → ℂ) :
    finiteCoordinateChoice (fun a : Sigma I => μ a.1) ⟨g, i⟩ S (finiteGroupFlattenFunction f) =
      finiteGroupFlattenFunction (finiteCoordinateLift g
        (finiteCoordinateChoice (fun _ : I g => μ g) i A) f) := by
  have hav := finite_group_flatten_average μ g i f
  by_cases hA : i ∈ A
  · have hS := hi.mpr hA
    unfold finiteCoordinateChoice
    simp only [if_pos hS, if_pos hA]
    rw [hav]
    funext x
    simp only [Pi.sub_apply, finiteGroupFlattenFunction, finite_coordinate_lift_eq_update,
      Function.update_eq_self]
  · have hS : (⟨g, i⟩ : Sigma I) ∉ S := fun h => hA (hi.mp h)
    unfold finiteCoordinateChoice
    simp only [if_neg hS, if_neg hA]
    exact hav
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_component  (S : Finset (Sigma I)) (A : Finset (I g))
    (is : List (I g)) (hS : ∀ i ∈ is, (⟨g, i⟩ : Sigma I) ∈ S ↔ i ∈ A)
    (f : (∀ g, I g → X g) → ℂ) :
    finiteCoordinateComponent (fun a : Sigma I => μ a.1) S (is.map (Sigma.mk g))
        (finiteGroupFlattenFunction f) =
      finiteGroupFlattenFunction (finiteCoordinateLift g
        (finiteCoordinateComponent (fun _ : I g => μ g) A is) f) := by
  induction is with
  | nil =>
    simp only [List.map_nil, finiteCoordinateComponent, finite_coordinate_lift_identity]
  | cons i is ih =>
    simp only [List.map_cons, finiteCoordinateComponent]
    rw [ih (fun j hj => hS j (List.mem_cons_of_mem _ hj)),
      finite_group_flatten_choice μ g i S A (hS i (List.mem_cons_self)),
      finite_coordinate_lift_composition]
end
end
section
open scoped BigOperators Classical
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {I X : G → Type*}
  [sharedInstance4 : ∀ g, Fintype (I g)]
  [sharedInstance5 : ∀ g, DecidableEq (I g)]
  [sharedInstance6 : ∀ g, Fintype (X g)]
  (μ : ∀ g, X g → ℝ)
  (hμ : ∀ g x, 0 ≤ μ g x)
  (hmass : ∀ g, ∑ x, μ g x = 1)
  (B : ∀ g, Finset (I g))
  (f : (∀ g, I g → X g) → ℂ)
include G sharedInstance1 sharedInstance2 I X sharedInstance4 sharedInstance5 sharedInstance6 μ hμ hmass B f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_flatten_tail_energy_le  :
    finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
        (finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅
          (Finset.univ.sigma B).toList (finiteGroupFlattenFunction f)) ≤
      finiteWeightedEnergy
        (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  have h := finite_coordinate_averaging_energy_le
    (fun a : Sigma I => μ a.1) (fun a x => hμ a.1 x) (fun a => hmass a.1)
    (Finset.univ.sigma B) (finiteGroupFlattenFunction f)
  have heq : finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
      (finiteGroupFlattenFunction f) =
      finiteWeightedEnergy
        (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
    convert finite_group_flatten_energy μ f using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  exact h.trans_eq heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_flatten_tail_norm_le  :
    Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
        (finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅
          (Finset.univ.sigma B).toList (finiteGroupFlattenFunction f))) ≤
      Real.sqrt (finiteWeightedEnergy
        (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f) :=
  Real.sqrt_le_sqrt (finite_flatten_tail_energy_le μ hμ hmass B f)
end
end
section
section Ledger
variable {K L X : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (update : ∀ k, L → (x : X) → E k x → L)
  (ks : List K) (initial : X → L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteInitialLedgerPhase
    (phase : ∀ s : L × X, FiniteEventPath (fun k s => E k s.2)
      (finiteLedgerEventTarget E target update) ks s → ℂ)
    (x : X) (p : FiniteEventPath E target ks x) : ℂ :=
  phase (initial x, x) ((finiteLedgerEventPathEquiv E target update ks (initial x) x).symm p)
variable [∀ k x, Fintype (E k x)] (weight : ∀ k x, E k x → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_initial_ledger_path_action
    (phase : ∀ s : L × X, FiniteEventPath (fun k s => E k s.2)
      (finiteLedgerEventTarget E target update) ks s → ℂ) (F : X → ℂ) :
    (fun x => finiteEventPathAction (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) (fun k s => weight k s.2) ks phase
      (fun s => F s.2) (initial x, x)) =
    finiteEventPathAction E target weight ks
      (finiteInitialLedgerPhase E target update ks initial phase) F := by
  funext x
  exact finite_ledger_event_path_action_memory E target update weight ks phase F (initial x) x
end Ledger
end
section
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPhase : (i : Option (J ⊕ K)) →
    (s : FullMixedLedgerState n (M := M) B) →
    FullPermutationMixedEvent n S B A Δ D i s.2 → ℂ
  | none, _, _ => 1
  | some (.inl j), s, e =>
      fullMixedGhostFreshnessPhase n S B A Δ D j (fun g => (s.1 g, s.2 g)) e
  | some (.inr k), s, e => edgePhase k s.1 s.2 e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, DecidableEq (P g)] in
theorem full_mixed_ledger_phase_norm_le
    (hphase : ∀ k H x e, ‖edgePhase k H x e‖ ≤ 1)
    (i : Option (J ⊕ K)) (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D i s.2) :
    ‖fullMixedLedgerPhase n S B A Δ D edgePhase i s e‖ ≤ 1 := by
  cases i with
  | none => simp only [fullMixedLedgerPhase, norm_one, le_refl]
  | some i =>
    cases i with
    | inl j => exact full_mixed_ghost_freshness_phase_norm n S B A Δ D j (fun g => (s.1 g, s.2 g)) e
    | inr k => exact hphase k s.1 s.2 e
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerRow : Option (J ⊕ K) →
    (FullMixedLedgerState n (M := M) B → ℂ) → FullMixedLedgerState n (M := M) B → ℂ :=
  let _ : ∀ (i : Option (J ⊕ K)) x, Fintype (FullPermutationMixedEvent n S B A Δ D i x) :=
    fullPermutationMixedEventFintype n S B A Δ D
  finiteLocalPhasedRow (fun i (s : FullMixedLedgerState n (M := M) B) =>
      FullPermutationMixedEvent n S B A Δ D i s.2)
    (fullMixedLedgerTarget n S B A Δ D) (fullMixedLedgerPhase n S B A Δ D edgePhase)
    (fun i s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V i s.2)
end Full
end
section
open Finset
open scoped Classical
section Physical
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
  (C : G → Finset (Fin J))
end Physical
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveInitialLedger {G : Type*} {P Z : G → Type*}
    [∀ g, DecidableEq (P g)] {M : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z M B) : (g : G) → Finset (P g) :=
  fun g => univ.image (x g).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullEmptyBoundedMemory (Z : Type*) (B : ℕ) : BoundedOrderedTuple Z B :=
  ⟨⟨0, Nat.zero_lt_succ B⟩, Fin.elim0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_initial_ledger {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : (g : G) → BoundedOrderedTuple (Z g) B) :
    fullActiveInitialLedger (physicalFullMemoryState C L q) =
      fun g => ghostPhaseActivitySupport (physicalGroupPhaseActivity L g) := by
  funext g
  rw [physical_group_phase_activity_support_eq_image]
  ext p
  change p ∈ univ.image (fun i => L g (physicalFullSlotIndex (C g) i)) ↔ p ∈ univ.image (L g)
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨physicalFullSlotIndex (C g) i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(physicalFullSlotIndex (C g)).symm i,
      by simpa only [Equiv.apply_symm_apply] using hi⟩
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_labels_of_eq {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell)
    (q r : (g : G) → BoundedOrderedTuple (Z g) B)
    (h : physicalFullMemoryState C L q = physicalFullMemoryState C R r) : L = R := by
  have he : physicalFullStateEquiv C (L, q) = physicalFullStateEquiv C (R, r) :=
    Subtype.ext h
  exact congrArg Prod.fst ((physicalFullStateEquiv C).injective he)
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_endpoint_unique
    (hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0)
    (R T : PhysicalMarkLists P J ell)
    (hR : physicalFullEdgePhase C k L R H q e ≠ 0)
    (hT : physicalFullEdgePhase C k L T H q e ≠ 0) : R = T := by
  have hr := physical_full_edge_target_of_nonzero C k L R H q ω μ ρ V e hw hR
  have ht := physical_full_edge_target_of_nonzero C k L T H q ω μ ρ V e hw hT
  exact physical_full_state_labels_of_eq C R T _ _ (hr.symm.trans ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_endpoint_sum_norm_le
    (hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0) :
    ‖∑ R : PhysicalMarkLists P J ell, physicalFullEdgePhase C k L R H q e‖ ≤ 1 := by
  by_cases hz : ∀ R : PhysicalMarkLists P J ell, physicalFullEdgePhase C k L R H q e = 0
  · simp only [hz, sum_const_zero, norm_zero, zero_le_one]
  · obtain ⟨R, hR⟩ := not_forall.mp hz
    rw [sum_eq_single R]
    · exact physical_full_edge_phase_norm_le C k L R H q e
    · intro T _ hT
      by_contra hn
      exact hT (physical_full_edge_endpoint_unique C k L H q ω μ ρ V e hw T R hn hR)
    · simp only [mem_univ, not_true_eq_false, false_implies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullEndpointPhase : ℂ :=
  if fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e = 0 then 0
  else ∑ R : PhysicalMarkLists P J ell, physicalFullEdgePhase C k L R H q e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_endpoint_phase_norm_le :
    ‖physicalFullEndpointPhase C k L H q ω μ ρ V e‖ ≤ 1 := by
  unfold physicalFullEndpointPhase
  split_ifs with hw
  · simp only [norm_zero, zero_le_one]
  · exact physical_full_edge_endpoint_sum_norm_le C k L H q ω μ ρ V e hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_endpoint_phase_weighted :
    let w := fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e
    (w : ℂ) * physicalFullEndpointPhase C k L H q ω μ ρ V e =
      ∑ R : PhysicalMarkLists P J ell, (w : ℂ) * physicalFullEdgePhase C k L R H q e := by
  dsimp only
  unfold physicalFullEndpointPhase
  split_ifs with hw
  · simp only [hw, Complex.ofReal_zero, zero_mul, sum_const_zero]
  · exact mul_sum _ _ _
end Physical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_set_sum_four_swap {A B X Y M : Type*} [AddCommMonoid M]
    (s : Finset A) (t : Finset B) (u : Finset X) (v : Finset Y)
    (F : A → B → X → Y → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ x ∈ u, ∑ y ∈ v, F a b x y) =
      ∑ x ∈ u, ∑ y ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b x y := by
  have h : (∑ ab ∈ s ×ˢ t, ∑ xy ∈ u ×ˢ v, F ab.1 ab.2 xy.1 xy.2) =
      ∑ xy ∈ u ×ˢ v, ∑ ab ∈ s ×ˢ t, F ab.1 ab.2 xy.1 xy.2 := Finset.sum_comm
  simpa only [Finset.sum_product] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_pairing_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (μ : X → ℝ) (ν : Y → ℝ)
    (f : X → ℂ) (g : Y → ℂ) (K : X → Y → ℂ) :
    (∑ i ∈ finiteDyadicIndices π, ∑ j ∈ finiteDyadicIndices τ,
      ∑ x, ∑ y, ((μ x : ℂ) * finiteDyadicTest π i f x) *
        ((ν y : ℂ) * finiteDyadicTest τ j g y) * K x y) =
      ∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y := by
  rw [finite_set_sum_four_swap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [← Finset.mul_sum, ← Finset.sum_mul, finite_dyadic_test_sum]
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (π : X → ℕ)
  (τ : Y → ℕ)
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
  (hν : ∀ y, 0 ≤ ν y)
  (f : X → ℂ)
  (g : Y → ℂ)
  (K : X → Y → ℂ)
include X Y sharedInstance1 sharedInstance2 π τ μ ν hμ hν f g K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_pairing_bound  {ε : ℝ} (hε : 0 ≤ ε)
    (hdyad : ∀ i ∈ finiteDyadicIndices π, ∀ j ∈ finiteDyadicIndices τ,
      ‖∑ x, ∑ y, ((μ x : ℂ) * finiteDyadicTest π i f x) *
        ((ν y : ℂ) * finiteDyadicTest τ j g y) * K x y‖ ≤
        ε * Real.sqrt ((∑ x, μ x * ‖finiteDyadicTest π i f x‖ ^ 2) *
          ∑ y, ν y * ‖finiteDyadicTest τ j g y‖ ^ 2)) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y‖ ≤
      ((finiteDyadicIndices π).card : ℝ) * (finiteDyadicIndices τ).card * ε *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  have he (i j : ℕ) :
      Real.sqrt ((∑ x, μ x * ‖finiteDyadicTest π i f x‖ ^ 2) *
        ∑ y, ν y * ‖finiteDyadicTest τ j g y‖ ^ 2) ≤
      Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul (finite_dyadic_test_energy_le π μ hμ f i)
      (finite_dyadic_test_energy_le τ ν hν g j)
    · exact Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
    · exact Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  rw [← finite_dyadic_pairing_sum π τ μ ν f g K]
  calc
    _ ≤ ∑ i ∈ finiteDyadicIndices π, ∑ j ∈ finiteDyadicIndices τ,
        ‖∑ x, ∑ y, ((μ x : ℂ) * finiteDyadicTest π i f x) *
          ((ν y : ℂ) * finiteDyadicTest τ j g y) * K x y‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ _i ∈ finiteDyadicIndices π, ∑ _j ∈ finiteDyadicIndices τ,
        ε * Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact (hdyad i hi j hj).trans (mul_le_mul_of_nonneg_left (he i j) hε)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_pairing_polynomial_bound
    {L a b B : ℝ} (hL : 0 < L)
    (hπ : ((finiteDyadicIndices π).card : ℝ) ≤ L ^ a)
    (hτ : ((finiteDyadicIndices τ).card : ℝ) ≤ L ^ b)
    (hdyad : ∀ i ∈ finiteDyadicIndices π, ∀ j ∈ finiteDyadicIndices τ,
      ‖∑ x, ∑ y, ((μ x : ℂ) * finiteDyadicTest π i f x) *
        ((ν y : ℂ) * finiteDyadicTest τ j g y) * K x y‖ ≤
        L ^ (-B - a - b) * Real.sqrt ((∑ x, μ x * ‖finiteDyadicTest π i f x‖ ^ 2) *
          ∑ y, ν y * ‖finiteDyadicTest τ j g y‖ ^ 2)) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y‖ ≤
      L ^ (-B) * Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  refine (finite_dyadic_pairing_bound π τ μ ν hμ hν f g K (by positivity) hdyad).trans ?_
  calc
    _ ≤ L ^ a * L ^ b * L ^ (-B - a - b) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 2
      ring
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conductor_divisors_filter_eq (d R : ℕ) (hd : d ≠ 0) :
    d.divisors.filter (fun f => 1 < f ∧ f ≤ R) =
      (Icc 2 R).filter (fun f => f ∣ d) := by
  ext f
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem conductor_sum_reindex (N R : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ d ∈ (Icc 1 N).filter Squarefree,
      ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R), F d f) =
      ∑ f ∈ Icc 2 R,
        ∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ f ∣ d), F d f := by
  classical
  calc
    _ = ∑ d ∈ (Icc 1 N).filter Squarefree,
        ∑ f ∈ Icc 2 R, if f ∣ d then F d f else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [conductor_divisors_filter_eq d R (by
        have := (mem_Icc.mp (mem_filter.mp hd).1).1
        omega), sum_filter]
    _ = ∑ f ∈ Icc 2 R,
        ∑ d ∈ (Icc 1 N).filter Squarefree, if f ∣ d then F d f else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro f _
      rw [← sum_filter, filter_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_conductor_totient_mass_le (N R : ℕ) (B : ℕ → ℝ)
    (hB : ∀ f ∈ Icc 2 R, 0 ≤ B f) {D : ℝ} (hD : 1 ≤ D)
    (hND : (N : ℝ) ≤ D) :
    (∑ d ∈ (Icc 1 N).filter Squarefree,
      ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R),
        (Nat.totient f : ℝ) * B f / (Nat.totient d : ℝ)) ≤
      ((2 * primeEulerProductUpperConstant) * Real.log (2 * D)) *
        ∑ f ∈ Icc 2 R, B f := by
  rw [conductor_sum_reindex, mul_sum]
  apply sum_le_sum
  intro f hf
  have hfpos : 0 < f := by have := (mem_Icc.mp hf).1; omega
  have hphi : (0 : ℝ) < Nat.totient f := by exact_mod_cast Nat.totient_pos.mpr hfpos
  calc
    _ = ((Nat.totient f : ℝ) * B f) *
        ∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ f ∣ d),
          1 / (Nat.totient d : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ ((Nat.totient f : ℝ) * B f) *
        ((1 / (Nat.totient f : ℝ)) *
          ((2 * primeEulerProductUpperConstant) * Real.log (2 * D))) :=
      mul_le_mul_of_nonneg_left (conductor_totient_mass_le_log N f hfpos hD hND)
        (mul_nonneg hphi.le (hB f hf))
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_character_sum_le_card (f : ℕ) (hf : 0 < f)
    [DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive ∧ ψ ≠ 1)]
    (F : DirichletCharacter ℂ f → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → ψ ≠ 1 → F ψ ≤ B) :
    (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), F ψ) ≤ (Nat.totient f : ℝ) * B := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ f) = Nat.totient f := by
    rw [← Nat.card_eq_fintype_card]
    exact @DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _ f
      ⟨hf.ne'⟩ _
  calc
    _ ≤ ∑ _ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
        (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1), B := by
      apply sum_le_sum
      intro ψ hψ
      exact hF ψ (mem_filter.mp hψ).2.1 (mem_filter.mp hψ).2.2
    _ ≤ ∑ _ψ : DirichletCharacter ℂ f, B :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact hB)
    _ = _ := by simp [hcard]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_primitive_conductor_mass_le {Ω : Type*} (N R : ℕ)
    [∀ f : ℕ, DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive ∧ ψ ≠ 1)]
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) (B : ℕ → ℝ)
    (hB : ∀ f ∈ Icc 2 R, 0 ≤ B f) {D : ℝ} (hD : 1 ≤ D)
    (hND : (N : ℝ) ≤ D)
    (hbound : ∀ d ∈ (Icc 1 N).filter Squarefree,
      ∀ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R),
      ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → ψ ≠ 1 →
        ‖∑ t ∈ T.filter (fun t => (value t).Coprime (d / f)),
          μ t * ψ (value t : ZMod f)‖ ≤ B f) :
    (∑ d ∈ (Icc 1 N).filter Squarefree,
      (∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R),
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
          (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
          ‖∑ t ∈ T.filter (fun t => (value t).Coprime (d / f)),
            μ t * ψ (value t : ZMod f)‖) / (Nat.totient d : ℝ)) ≤
      ((2 * primeEulerProductUpperConstant) * Real.log (2 * D)) *
        ∑ f ∈ Icc 2 R, B f := by
  classical
  apply le_trans _ (small_conductor_totient_mass_le N R B hB hD hND)
  apply sum_le_sum
  intro d hd
  rw [sum_div]
  apply sum_le_sum
  intro f hf
  have hfR : f ∈ Icc 2 R := by
    obtain ⟨_, h1, hR⟩ := mem_filter.mp hf
    exact mem_Icc.mpr ⟨by omega, hR⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact primitive_character_sum_le_card f (by have := (mem_Icc.mp hfR).1; omega)
    _ (hB f hfR) (hbound d hd f hf)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBand_product_clip_upper {a b c U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (primeBand a b).filter (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V) =
      (primeBand a (min b (V / c))).filter
        (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V) := by
  rw [primeBand_product_interval ha hb hc hU hV,
    primeBand_product_interval ha (le_min hb (div_nonneg hV hc.le)) hc hU hV,
    min_assoc, min_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_relative_bound
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
        ‖∑ p ∈ (primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V), χ (p : ZMod q)‖ ≤
          2 * (V / c) * C * a ^ (-(1 : ℝ) / 32) *
            (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have halog : 0 < Real.log a := Real.log_pos (by linarith)
  rw [primeBand_product_clip_upper (by linarith) hb hc hU hV]
  apply (hbound q hq χ hχ a (min b (V / c)) c U V ha
    (le_min hb (div_nonneg hV hc.le)) hc hU hV).trans
  gcongr
  exact min_le_right _ _
end
end Bounty
end
