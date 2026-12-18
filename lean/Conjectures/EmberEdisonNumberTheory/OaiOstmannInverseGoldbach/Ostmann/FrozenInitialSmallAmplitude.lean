import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantAmbientAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledAmplitudeAlphabet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledInitialWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.VariableTransferIteration
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FavorableTailPrimeMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialTailEndpoint
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailBroadPriorBalance
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSelectedInitialEarlyDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialPrimeWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledTransfer.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def scheduledChildBound (V : ℕ → ℕ) (j : ℕ) : ℕ := V (j - 1)
noncomputable def scheduledPivotCaps (G : ℝ) (cs : List ℕ) (j : ℕ) : ℕ :=
  scheduledPivotBound G cs (j - 1)

theorem selected_scheduled_amplitude_step
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    {N hi top : ℕ} {a C L Y G cb cd Dlog Bs BD Bz : ℝ}
    {D P Qb : Finset ℕ} {cs : List ℕ} (k n : ℕ) (hn : n < k) (hk : 1 ≤ k)
    (hP : ∀ p ∈ P, p.Prime) (hambient : initialRegularPrimeRange L ⊆ P)
    (hL : 1 ≤ L) (hY : 0 < Y) (hYupper : Y ≤ Real.exp L)
    (hcell : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * cs.length : ℕ) ≤ L)
    (hm : 256 ≤ (spectatorBulkCount k L : ℝ))
    (hG : 1 ≤ G) (hcb : 0 ≤ cb) (hD : |Dlog - 2 * cd| ≤ 2)
    (hBs : 0 ≤ Bs) (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz)
    (herror : 256 * tailDefectBudget a C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hbudget : 40 * (2 * ((initialSmallCellList top cs).length + 3) + 14 + 4 * cs.length) +
      20 * Real.log 2 < (spectatorBulkCount k L : ℝ))
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L)))
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (hbulk : Qb ⊆ initialRegularPrimeRange L)
    (hbulklower : ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ))
    (hdis : ∀ p ∈ P, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (b d : ℕ)
    (sl sr : Fin d → P) (fallback : P)
    {J : Type} (q : J → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J)
    (ψ : 𝓢(ℝ, ℂ)) (X lo upper : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (hpos : 0 < smoothGiantMass (smoothGiantPrimeRange G) φ G)
    (outside : List ℕ) (favorable : ℕ → Bool) :
    let width : ℝ := 2 * ((initialSmallCellList top cs).length + 3)
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    let V := movingProductNaturalCutoff T W (Y - Dlog) ((spectatorBulkCount k L : ℝ) / 4)
    let μ := completedCompensationPrior A B N Y hi D P top cs
    let cell := fun c => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D c)
    let F := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd sl sr fallback)
      g Dq S ψ X lo upper
    let ν := scheduledRegularPrior cell (primeSubsetPrior P Qb) top (cs.drop (n + 1)) n (b + b)
    let I := Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊
    let ρ := smoothGiantPrior (smoothGiantPrimeRange G) φ G
    let greg := normalizedResidueFamily (tailDensityMask A N)
    X * upper ≤ Real.exp W →
    (V (n + 1) : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) →
    (V (n + 1) : ℝ) < Real.exp (G - 1) →
    Real.exp (-smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) *
      ‖scheduledCellAmplitude Subtype.val outside μ (scheduledChildBound V)
        (scheduledPivotCaps G cs) V F φ (fun _ => G) (smoothGiantPrimeRange G) ρ
        cell (primeSubsetPrior P Qb) top cs n (b + b) greg greg favorable‖ ^ 2 ≤
      movingAmplitudeDiagonal Subtype.val outside μ (scheduledChildBound V)
        (scheduledPivotCaps G cs) V F φ (fun _ => G) n
        (scheduledSmallLength (cs.drop (n + 1))) (b + b) (smoothGiantPrimeRange G) I
        ρ ν greg greg favorable +
      ‖scheduledCellAmplitude Subtype.val outside μ (scheduledChildBound V)
        (scheduledPivotCaps G cs) V F φ (fun _ => G) (smoothGiantPrimeRange G) ρ
        cell (primeSubsetPrior P Qb) top cs (n + 1) (b + b) greg greg favorable‖ := by
  intro width T W V μ cell F ν I ρ greg hwindow hfreq hgiantfreq
  have hlen : cs.length = k := by
    simpa only [movingCompensationTargets_length, movingCompensationGaps_length] using hcs.length_eq
  have hncs : n < cs.length := by omega
  have hμcell : μ n = cell ((cs.drop n).headD 0) :=
    completedCompensationPrior_cell A B N Y hi D P top cs n hncs
  rw [scheduledCellAmplitude_restore (cs := cs) (n := n) (hn := hncs) (hμ := hμcell),
    ← scheduledCellAmplitude_next]
  have hproduct := selectedProductExponent_budget_of_cells (G := G) (Y := Y) (cd := cd)
    (Dlog := Dlog) (width := width) (BD := BD) (Bz := Bz) k hk
    hL hY hYupper hcell hcount hcb (by linarith only [(abs_le.mp hD).2])
    (show 0 ≤ width by dsimp only [width]; positivity) (by linarith) (by linarith) htop hcs
  change ∀ j, 2 * T j ≤ movingProductExponent T W j at hproduct
  have hpositive : 0 ≤ movingProductExponent T W n - T n := by
    have ht := selected_cell_pivot_nonneg G hG cs n
    change 0 ≤ T n at ht
    linarith [hproduct n]
  have hcenter : 0 ≤ selectedInitialLogCenter G Y cb cd top cs := by
    apply le_trans _ (selected_initial_center_bounds k htop hcs).1
    unfold spectatorBaseGap
    have hz : 0 ≤ Real.log ((k : ℝ) ^ 4) :=
      Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hk))
    positivity
  have hYreg : Y - Dlog ≤ W := by
    have hw : 0 ≤ width := by dsimp only [width]; positivity
    dsimp only [W]
    linarith
  have hμdata := completedCompensationPrior_data htop hcs P hambient n
  have hIlower (p : ℕ) (hp : p ∈ I) : Real.exp (G - 1) ≤ (p : ℝ) :=
    ((Nat.floor_lt (Real.exp_nonneg _)).mp (Finset.mem_Ioc.mp hp).1).le
  have hIpos (p : ℕ) (hp : p ∈ I) : 0 < p := by
    have hh := (Real.exp_pos (G - 1)).trans_le (hIlower p hp)
    exact_mod_cast hh
  have hPglive (p : smoothGiantLivePrimes (smoothGiantPrimeRange G) φ G) :
      (p : ℕ).Prime := smoothGiantPrimeRange_prime G p
        (smoothGiantLivePrimes_subset _ _ _ p.property)
  have hPglarge (p : smoothGiantLivePrimes (smoothGiantPrimeRange G) φ G) :
      V (n + 1) < (p : ℕ) := by
    have hh := smoothGiantLivePrimes_bounds _ (smoothGiantPrimeRange_prime G) φ G hout p
    exact_mod_cast hgiantfreq.trans hh.1
  have hνlarge (i : MovingRegularSlot n (scheduledSmallLength (cs.drop (n + 1))) (b + b))
      (p : P) (hp : ν i p ≠ 0) : V (n + 1) < (p : ℕ) :=
    selected_scheduled_regular_large htop hcs (by linarith) hlower hbulk hbulklower
      n (b + b) (n + 1) (V (n + 1)) hfreq i p hp
  have hμlarge (p : P) (hp : μ n p ≠ 0) : V (n + 1) < (p : ℕ) :=
    selected_scheduled_compensation_large htop hcs (by linarith) hlower n (V (n + 1)) hfreq p hp
  apply movingTemplatePrimeAmplitude_step_full_coefficients Subtype.val
    (fun p => hP p p.property) outside μ (scheduledChildBound V) (scheduledPivotCaps G cs) V
    q (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd sl sr fallback)
    (initialMovingDataCutoff_zero _ _ _ _ _ _ _ _ _) g Dq S ψ X lo upper W hX hwindow
    φ (fun _ => G) (selectedCompensationCenter cs) hout
    (completedCompensationPrior_lower A B N Y hi D P hP top cs)
    n (scheduledSmallLength (cs.drop (n + 1))) (b + b) (Y - Dlog)
    ((spectatorBulkCount k L : ℝ) / 4) (by linarith) hYreg rfl hproduct hpositive
    (smoothGiantPrimeRange G) I (smoothGiantPrimeRange_prime G)
    (fun p hp => smoothGiant_nonzero_in_log_cell φ G hout p
      (smoothGiantPrimeRange_prime G p (smoothGiantLivePrimes_subset _ _ _ hp)).pos
      (Finset.mem_filter.mp hp).2)
    hIpos hφ hpos (fun p => (hμdata.2.2.2 p).1) hμdata.2.2.1 ν (tailDensityMask A N)
    (fun p => tailDensityMask_nonempty hA N p (hP p p.property).pos)
    (fun p => by
      let : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
      exact tailDensityMask_card_lt hB N p (hP p p.property).pos (hdis p p.property))
    greg favorable
    (fun p x => by
      let : Fact (p : ℕ).Prime := ⟨hPglive p⟩
      dsimp only [greg]
      rw [normalizedResidueFamily_eq]
      exact normalizedResidueTransform_neg (tailDensityMask A N p) x)
    ⌈Real.exp (movingProductExponent T W n - T n)⌉₊ rfl hIlower
    (fun p y hy ℓ hℓ hd => live_giant_product_divisor_large Subtype.val
      (fun p => hP p p.property) ν (V (n + 1)) p (hPglive p) (hPglarge p)
      hνlarge y hy ℓ hℓ hd) hPglarge
    (smoothGiant_nonzero_in_log_cell φ G hout) (by rfl)
  · intro XR right hright u _ p w hcoeff
    exact selected_scheduled_coefficient_gap k n hn hk (by linarith) hP hG hD
      herror hBD hBz hbudget hcs b d sl sr fallback q g Dq S ψ X lo upper φ outside μ
      (scheduledChildBound V) (scheduledPivotCaps G cs) u right
      (fun i => scheduledRegularPrior_support A B N hi Y D P Qb top (cs.drop (n + 1))
        n (b + b) i (right i) (Finset.prod_ne_zero_iff.mp hright i (Finset.mem_univ _)))
      p XR w (smoothGiantLivePrimes_bounds _ (smoothGiantPrimeRange_prime G) φ G hout XR).1.le
      rfl rfl hcoeff
  · intro u hu
    refine ⟨fun p hp => ?_, fun ℓ hℓ hd => ?_⟩
    · exact selected_scheduled_pivot_bound hcs n hncs u hu p hp
    · have hh := live_prime_product_divisor_large Subtype.val (fun p => hP p p.property)
        (fun _ x => μ n x) (V (n + 1)) (fun _ => hμlarge) u hu ℓ hℓ hd
      exact lt_of_le_of_lt (movingProductNaturalCutoff_monotone T W (Y - Dlog)
        ((spectatorBulkCount k L : ℝ) / 4) hproduct (Nat.le_succ n)) hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledCellIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def scheduledCellDiagonal {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg I : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ) (n m : ℕ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool) : ℝ :=
  movingAmplitudeDiagonal value outside μ childBound pivotBound V F φ G n
    (scheduledSmallLength (cs.drop (n + 1))) m Pg I ρ
    (scheduledRegularPrior cell bulk top (cs.drop (n + 1)) n m) greg ggiant favorable

theorem scheduledCellAmplitude_iteration {A : Type} [Fintype A]
    (value : A → ℕ) (outside : List ℕ) (μ : ℕ → A → ℝ)
    (childBound pivotBound V : ℕ → ℕ) (F : MovingSlotState A → ℤ → ℂ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Pg I : Finset ℕ) (ρ : Pg → ℝ)
    (cell : ℕ → A → ℝ) (bulk : A → ℝ) (top : ℕ) (cs : List ℕ)
    (greg ggiant : ∀ p : ℕ, ZMod p → ℂ) (favorable : ℕ → Bool)
    (k : ℕ) (hk : 2 ≤ k) (L B₀ cg : ℝ) (hL : 1 ≤ L)
    (hscale : 4 ≤ (k : ℝ) ^ 4 * L) (hcg : cg ≤ L) :
    let m := spectatorBulkCount k L
    let η := fun n => scheduledCellAmplitude value outside μ childBound pivotBound V F φ G
      Pg ρ cell bulk top cs n m greg ggiant favorable
    let diag := fun n => scheduledCellDiagonal value outside μ childBound pivotBound V F φ G
      Pg I ρ cell bulk top cs n m greg ggiant favorable
    Real.exp (-B₀ * m) ≤ ‖η 0‖ →
    (∀ n < k, diag n ≤ Real.exp (-(2 * (B₀ + 1) + 3) * (2 : ℝ) ^ n * m)) →
    (∀ n < k, Real.exp (-cg) * ‖η n‖ ^ 2 ≤ diag n + ‖η (n + 1)‖) →
    ∀ n ≤ k, Real.exp (-(B₀ + 1) * (2 : ℝ) ^ n * m) ≤ ‖η n‖ := by
  intro m η diag hinit hdiag hstep
  refine variable_transfer_iteration k η diag (fun _ => max 0 cg) B₀ m (Nat.cast_nonneg _)
    (fun _ _ => le_max_left _ _) ?_ hinit hdiag ?_
  · exact spectatorBulkCount_iteration_budget k hk L hL hscale (fun _ => max 0 cg)
      (fun _ _ => max_le (by linarith) hcg)
  · intro n hn
    apply le_trans _ (hstep n hn)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact Real.exp_le_exp.mpr (neg_le_neg (le_max_right 0 cg))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledIteration.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap

theorem selected_scheduled_iteration
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite)
    {N hi top : ℕ} {a C L Y G cb cd Dlog Bs BD Bz : ℝ}
    {D P Qb : Finset ℕ} {cs : List ℕ} (k : ℕ) (hk : 2 ≤ k)
    (hP : ∀ p ∈ P, p.Prime) (hambient : initialRegularPrimeRange L ⊆ P)
    (hL : 1 ≤ L) (hY : 0 < Y) (hYupper : Y ≤ Real.exp L)
    (hcell : 1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4)
    (hcount : (8 + 4 * cs.length : ℕ) ≤ L)
    (hm : 256 ≤ (spectatorBulkCount k L : ℝ))
    (hG : 1 ≤ G) (hcb : 0 ≤ cb) (hD : |Dlog - 2 * cd| ≤ 2)
    (hBs : 0 ≤ Bs) (hBD : Bs + 1 ≤ BD) (hBz : 8 ≤ Bz)
    (herror : 256 * tailDefectBudget a C Y + 9 ≤ (spectatorBulkCount k L : ℝ) / 40)
    (hbudget : 40 * (2 * ((initialSmallCellList top cs).length + 3) + 14 + 4 * cs.length) +
      20 * Real.log 2 < (spectatorBulkCount k L : ℝ))
    (htop : SelectedSmallTailCell A B N a C L Y hi D
      ((movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L) - 2 * cb) / 6) top)
    (hcs : List.Forall₂
      (fun j t => SelectedSmallTailCell A B N a C L Y hi D (t / 4) j)
      cs (movingCompensationTargets
        (movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L))
        (movingCompensationGaps k BD Bz L)))
    (hlower : ∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ))
    (hbulk : Qb ⊆ initialRegularPrimeRange L)
    (hbulklower : ∀ p ∈ Qb, Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) ≤ (p : ℝ))
    (hdis : ∀ p ∈ P, Disjoint (tailResidues A N p) (negTailResidues B N p))
    (b d : ℕ)
    (sl sr : Fin d → P) (fallback : P)
    {J : Type} (q : J → ℕ) [∀ i, Fact (q i).Prime]
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset J)
    (ψ : 𝓢(ℝ, ℂ)) (X lo upper : ℝ) (hX : 0 < X)
    (φ : ℝ → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (hpos : 0 < smoothGiantMass (smoothGiantPrimeRange G) φ G)
    (outside : List ℕ) (favorable : ℕ → Bool) (B₀ : ℝ) :
    let width : ℝ := 2 * ((initialSmallCellList top cs).length + 3)
    let T := movingCellPivotExponent (fun _ => G) (selectedCompensationCenter cs)
    let W := Y + selectedInitialLogCenter G Y cb cd top cs + width - Dlog
    let V := movingProductNaturalCutoff T W (Y - Dlog) ((spectatorBulkCount k L : ℝ) / 4)
    let μ := completedCompensationPrior A B N Y hi D P top cs
    let cell := fun c => primeSubsetPrior P (selectedTailCellPrimes A B N Y hi D c)
    let F := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d (initialSmallCellList top cs).length cb cd sl sr fallback)
      g Dq S ψ X lo upper
    let I := Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊
    let ρ := smoothGiantPrior (smoothGiantPrimeRange G) φ G
    let greg := normalizedResidueFamily (tailDensityMask A N)
    let η := fun n => scheduledCellAmplitude Subtype.val outside μ (scheduledChildBound V)
      (scheduledPivotCaps G cs) V F φ (fun _ => G) (smoothGiantPrimeRange G) ρ
      cell (primeSubsetPrior P Qb) top cs n (b + b) greg greg favorable
    let diag := fun n => scheduledCellDiagonal Subtype.val outside μ (scheduledChildBound V)
      (scheduledPivotCaps G cs) V F φ (fun _ => G) (smoothGiantPrimeRange G) I ρ
      cell (primeSubsetPrior P Qb) top cs n (b + b) greg greg favorable
    X * upper ≤ Real.exp W →
    (∀ n ≤ k, (V n : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L))) →
    (∀ n ≤ k, (V n : ℝ) < Real.exp (G - 1)) →
    smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G ≤ L →
    Real.exp (-B₀ * (spectatorBulkCount k L : ℝ)) ≤ ‖η 0‖ →
    (∀ n < k, diag n ≤ Real.exp (-(2 * (B₀ + 1) + 3) * (2 : ℝ) ^ n * spectatorBulkCount k L)) →
    ∀ n ≤ k, Real.exp (-(B₀ + 1) * (2 : ℝ) ^ n * spectatorBulkCount k L) ≤ ‖η n‖ := by
  intro width T W V μ cell F I ρ greg η diag hwindow hfreq hgiantfreq hcg hinit hdiag
  have hscale : 4 ≤ (k : ℝ) ^ 4 * L :=
    (show (4 : ℝ) ≤ spectatorBulkCount k L by linarith).trans
      (spectatorBulkCount_upper k L (by linarith))
  refine variable_transfer_iteration k η diag
    (fun _ => max 0 (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G))
    B₀ (spectatorBulkCount k L) (Nat.cast_nonneg _)
    (fun _ _ => le_max_left _ _) ?_ hinit hdiag ?_
  · exact spectatorBulkCount_iteration_budget k hk L hL hscale
      (fun _ => max 0 (smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G))
      (fun _ _ => max_le (by linarith) hcg)
  · intro j hj
    apply le_trans _ (show Real.exp (-smoothGiantLogNormalizer (smoothGiantPrimeRange G) φ G) *
      ‖η j‖ ^ 2 ≤ diag j + ‖η (j + 1)‖ from ?_)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
    · simpa only [η, diag, scheduledCellDiagonal] using selected_scheduled_amplitude_step hA hB
        k j hj (by omega) hP hambient hL hY hYupper hcell hcount hm hG hcb hD hBs hBD hBz
        herror hbudget htop hcs hlower hbulk hbulklower hdis b d sl sr fallback
        q g Dq S ψ X lo upper hX φ hφ hout hpos outside favorable hwindow
        (hfreq (j + 1) (by omega)) (hgiantfreq (j + 1) (by omega))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ActualFavorableGiant.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.actual_favorable_giant
    (P0 : PublishedProgressionInput) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (P : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT) :
    ∃ N : ℕ, (∀ q, q.Prime → Disjoint (tailResidues A N q) (negTailResidues B N q)) ∧
      ∀ᶠ L : ℝ in atTop, ∀ X : ℕ, (X : ℝ) = Real.exp (Real.exp L) →
        ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
        ∃ F : Finset ℕ, F ⊆ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A N)
          (tailFourierMass A N) ((1 / 1000000 : ℝ) ^ 2) ∧
        ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ (lo - 2) + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
          Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
          smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100 : ℝ) * L ∧
          ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) <
            ∑ p : smoothGiantPrimeRange G,
              smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
                tailGiantEndpointMean A N F (summandTail A (summandTailCutoff (Real.exp L)) X) p := by
  obtain ⟨N, hN, hfav⟩ := h.favorable_tail_prime_mass ls hsize hA hB CM CH hM hMH Z hD hR P hPNT
  obtain ⟨_a, _, hgiant⟩ := h.eventual_giant_from_favorable_blocks P0 hsize hA hB N hN
    CM ((1 / 1000000 : ℝ) ^ 2) (1 / 20) hM (by norm_num) (by norm_num)
  refine ⟨N, hN, ?_⟩
  filter_upwards [hfav, hgiant, eventual_favorable_giant_cutoff,
    eventually_ge_atTop (1000 : ℝ)] with L hfav hgiant hcut hL X hX
  let F0 := favorableTransformPrimes (logLogPrimeBand L) (tailSupport A N)
    (tailFourierMass A N) ((1 / 1000000 : ℝ) ^ 2)
  have hF0 : F0 ⊆ logLogPrimeBand L := Finset.filter_subset _ _
  obtain ⟨lo, hlo, hhi, hmass⟩ := favorable_logarithmic_block L hL F0 hF0 (hfav X hX)
  let F := F0.filter (fun p : ℕ => lo ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L))
  have hFF (p : ℕ) (hp : p ∈ F) : p ∈ F0 := (Finset.mem_filter.mp hp).1
  have hFp (p : ℕ) (hp : p ∈ F) : p.Prime := (logLogPrimeBand_mem (hF0 (hFF p hp))).1
  have hFb (p : ℕ) (hp : p ∈ F) :
      p.Prime ∧ lo ≤ Real.log p ∧ Real.log p ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L) :=
    ⟨hFp p hp, (Finset.mem_filter.mp hp).2⟩
  have hbal (p : ℕ) (hp : p ∈ F) : ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3 :=
    (Finset.mem_filter.mp (hFF p hp)).2.2.1
  have hγ (p : ℕ) (hp : p ∈ F) : let _ : Fact p.Prime := ⟨hFp p hp⟩;
      (1 / 1000000 : ℝ) ^ 2 ≤
        (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖ := by
    dsimp only
    let : NeZero p := ⟨(hFp p hp).ne_zero⟩
    rw [← tailFourierMass_eq A N p]
    exact (Finset.mem_filter.mp (hFF p hp)).2.2.2
  have hXL : Real.exp ((4 / 100 : ℝ) * L) ≤ Real.exp L :=
    Real.exp_le_exp.mpr (by linarith)
  obtain ⟨G, hGlo, hGhi, hmassG, hnormG, hmean⟩ := hgiant (Real.exp L) hXL le_rfl X hX
    lo (by convert hlo using 1; norm_num) hhi (hcut lo hhi) F hFb hbal hγ hmass.le
  exact ⟨lo, hlo, hhi, F, fun p hp => hFF p hp, G, hGlo, hGhi, hmassG, hnormG, hmean⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedEndpointGiant.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem EventuallyPrimeSumset.selected_endpoint_giant
    (P0 : PublishedProgressionInput) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) {A B : Set ℕ}
    (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    (CM CH : ℝ) (hM : MertensEstimate CM) (hMH : MertensHarmonicEstimate CH)
    (Z : ∀ χ, ComplexZeroEnumeration χ) (hD : PublishedComplexZeroDensity Z)
    (hR : PublishedComplexZeroRegion Z) (P : PublishedSmoothExplicitFormula Z)
    (hPNT : PublishedSmoothPrincipalPNT) :
    ∃ N : ℕ, (∀ q, q.Prime → Disjoint (tailResidues A N q) (negTailResidues B N q)) ∧
      ∀ k : ℕ, ∀ᶠ reference : ℕ in atTop,
        let L := Real.log (Real.log (reference : ℝ))
        ∃ lo : ℝ, Real.exp ((1 / 20 : ℝ) * L) ≤ lo ∧ lo ≤ Real.exp ((9 / 10 : ℝ) * L) ∧
        ∃ F : Finset ℕ, F ⊆ favorableTransformPrimes (logLogPrimeBand L) (tailSupport A N)
          (tailFourierMass A N) ((1 / 1000000 : ℝ) ^ 2) ∧
        ∃ Y : ℝ, ∃ hi : ℕ, (hi : ℝ) = Real.exp Y ∧
          2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y ∧
          Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 ∧
          Real.exp ((4 / 100 : ℝ) * L) ≤ Y ∧ Y ≤ Real.exp L ∧
        ∃ G : ℤ, lo - 2 ≤ G ∧ (G : ℝ) ≤ (lo - 2) + 12 * Real.exp ((1 / 100 : ℝ) * L) ∧
          Real.exp (-(91 / 100 : ℝ) * L) ≤ smoothGiantMass (smoothGiantPrimeRange G) logCellProfile G ∧
          smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100 : ℝ) * L ∧
          ((1 / 1000000 : ℝ) ^ 2 * (1 / 20) / 32) <
            ∑ p : smoothGiantPrimeRange G,
              smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G p *
                tailGiantEndpointMean A N F (summandTail A (summandTailCutoff Y) hi) p := by
  obtain ⟨N, hN, hfav⟩ := h.favorable_tail_prime_mass ls hsize hA hB CM CH hM hMH Z hD hR P hPNT
  obtain ⟨_a, _, hgiant⟩ := h.eventual_giant_from_favorable_blocks P0 hsize hA hB N hN
    CM ((1 / 1000000 : ℝ) ^ 2) (1 / 20) hM (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨N, hN, fun k => ?_⟩
  filter_upwards [ht.eventually hfav, ht.eventually hgiant,
    ht.eventually (eventual_favorable_block_endpoint k),
    ht.eventually (eventually_ge_atTop (1000 : ℝ)), eventually_ge_atTop (3 : ℕ)]
    with reference hfav hgiant hgeo hL href
  let L := Real.log (Real.log (reference : ℝ))
  have href3 : (3 : ℝ) ≤ reference := by exact_mod_cast href
  have href0 : (0 : ℝ) < reference := by linarith
  have hlog : 0 < Real.log (reference : ℝ) := Real.log_pos (by linarith)
  have hX : (reference : ℝ) = Real.exp (Real.exp L) := by
    dsimp [L]
    rw [Real.exp_log hlog, Real.exp_log href0]
  dsimp only
  let F0 := favorableTransformPrimes (logLogPrimeBand L) (tailSupport A N)
    (tailFourierMass A N) ((1 / 1000000 : ℝ) ^ 2)
  have hF0 : F0 ⊆ logLogPrimeBand L := Finset.filter_subset _ _
  obtain ⟨lo, hlo, hhiLo, hmass⟩ := favorable_logarithmic_block L hL F0 hF0 (hfav reference hX)
  let F := F0.filter (fun p : ℕ => lo ≤ Real.log (p : ℝ) ∧
    Real.log (p : ℝ) ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L))
  have hFF (p : ℕ) (hp : p ∈ F) : p ∈ F0 := (Finset.mem_filter.mp hp).1
  have hFp (p : ℕ) (hp : p ∈ F) : p.Prime := (logLogPrimeBand_mem (hF0 (hFF p hp))).1
  have hFb (p : ℕ) (hp : p ∈ F) :
      p.Prime ∧ lo ≤ Real.log p ∧ Real.log p ≤ lo + 10 * Real.exp ((1 / 100 : ℝ) * L) :=
    ⟨hFp p hp, (Finset.mem_filter.mp hp).2⟩
  have hbal (p : ℕ) (hp : p ∈ F) : ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3 :=
    (Finset.mem_filter.mp (hFF p hp)).2.2.1
  have hγ (p : ℕ) (hp : p ∈ F) : let _ : Fact p.Prime := ⟨hFp p hp⟩;
      (1 / 1000000 : ℝ) ^ 2 ≤
        (p : ℝ)⁻¹ * ∑ b, ‖normalizedResidueTransform (tailDensityMask A N p) b‖ := by
    dsimp only
    let : NeZero p := ⟨(hFp p hp).ne_zero⟩
    rw [← tailFourierMass_eq A N p]
    exact (Finset.mem_filter.mp (hFF p hp)).2.2.2
  obtain ⟨Y, hi, hhi, hYlo, hYhi, hYmin, hYmax, hcut⟩ :=
    hgeo lo (by simpa only [L, show (1 / 20 : ℝ) = 5 / 100 by norm_num] using hlo) hhiLo
  obtain ⟨G, hGlo, hGhi, hmassG, hnormG, hmean⟩ := hgiant Y hYmin hYmax hi hhi
    lo (by simpa only [L, show (1 / 20 : ℝ) = 5 / 100 by norm_num] using hlo) hhiLo hcut F hFb hbal hγ hmass.le
  exact ⟨lo, hlo, hhiLo, F, fun p hp => hFF p hp, Y, hi, hhi, hYlo, hYhi, hYmin, hYmax,
    G, hGlo, hGhi, hmassG, hnormG, hmean⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledDiagonalLengths.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

noncomputable def scheduledTailLength (k n : ℕ) : ℕ := 6 + 4 * (k - (n + 1))

theorem scheduledTailLength_eq (cs : List ℕ) (k n : ℕ) (hlen : cs.length = k) :
    scheduledSmallLength (cs.drop (n + 1)) = scheduledTailLength k n := by
  rw [scheduledSmallLength_eq, List.length_drop, hlen]
  rfl

theorem scheduledTailLength_budget (k n : ℕ) (hn : n < k) (K : ℝ) (hK : 0 ≤ K)
    (hdepth : 40 * (K + 1) ≤ (k : ℝ) ^ 3) :
    4 * (K + 1) * scheduledTailLength k n ≤ (k : ℝ) ^ 4 := by
  have hk : 1 ≤ k := by omega
  have hr : scheduledTailLength k n ≤ 10 * k := by
    unfold scheduledTailLength
    omega
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hrr : (scheduledTailLength k n : ℝ) ≤ 10 * k := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_right hdepth (show 0 ≤ (k : ℝ) by positivity)
  have hb := mul_le_mul_of_nonneg_left hrr (show 0 ≤ 4 * (K + 1) by linarith)
  nlinarith only [hh, hb]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledDiagonal.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.selected_scheduled_diagonal
    (P0 : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (k : ℕ) (hk : 2 ≤ k)
    (Bs BD Bz B Wwin Dφ : ℝ) (hBs : 1 ≤ Bs) (hBD : 1 ≤ BD) (hBz : 9 ≤ Bz)
    (hWwin : 0 ≤ Wwin) (hDφ : 0 ≤ Dφ)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dφ * |x - y|)
    (hdepth : 120 ≤ (k : ℝ) ^ 3)
    (hgap : (Bs + 1) + 2 * B +
      (Real.log 2 - Real.log (1 / 16000 : ℝ) + 5 / 4 + 1 + Real.log 12 + 1 + 1) + 6 ≤ BD - 1) :
    let Afreq := movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) k
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
    ∀ᶠ L : ℝ in atTop, ∀ (Aset Bset : Set ℕ), Aset.Infinite → Bset.Infinite →
    ∀ (N : ℕ), (∀ p, p.Prime → Disjoint (tailResidues Aset N p) (negTailResidues Bset N p)) →
    ∀ (b endpoint top : ℕ) (a Y G J cb cd Δ upper X : ℝ) (cs : List ℕ),
      spectatorBulkCount k L = b + b → cs.length = k →
      0 < Y → Y ≤ Real.exp L → 0 ≤ cb →
      1024 * tailCellLinearRate a C + 52 ≤ (k : ℝ) ^ 4 →
      (8 + 4 * cs.length : ℕ) ≤ L →
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      48 * (64 * tailDefectBudget a C Y + 2) ≤ J →
      (2 : ℝ) ^ k * (movingCompensationGapRate k BD Bz * L) ≤ J / 4 →
      let Q := initialRegularPrimeRange L
      let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
      let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      SelectedSmallTailCell Aset Bset N a C L Y endpoint D ((J - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell Aset Bset N a C L Y endpoint D (w / 4) j)
        cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) →
      (∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ)) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ G - 1 →
      smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ (91 / 100) * L →
      ∀ (q : Fin (b + b) → ℕ) [∀ i, Fact (q i).Prime],
      FrozenInitialSpectatorData Aset N q L ε p₀ D →
      ∀ (sl sr : Fin b → Q) (fallback : Q)
        (Dq : ∀ i, (ZMod (q i))ˣ) (childBound pivotBound V : ℕ → ℕ),
      Monotone V →
      (∀ n ≤ k, (V n : ℝ) ≤ Real.exp (Afreq * (b + b : ℕ))) →
      (∀ n ≤ k, ((transferFrequencyRange (V n)).card : ℝ) ≤ Real.exp (Afreq * (b + b : ℕ))) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * (b + b : ℕ))) →
      0 ≤ Δ → Δ ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) (b + b : ℕ) →
      Real.exp Δ ≤ upper → upper - Real.exp Δ ≤ Real.exp (Wwin * (b + b : ℕ)) →
      ∀ favorable : ℕ → Bool,
      let F := movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b b (initialSmallCellList top cs).length cb cd sl sr fallback)
        (fun i => normalizedResidueTransform (tailDensityMask Aset N (q i))) Dq Finset.univ
        ψ X (Real.exp Δ) upper
      ∀ n < k,
        scheduledCellDiagonal Subtype.val (List.ofFn q)
          (completedCompensationPrior Aset Bset N Y endpoint D Q top cs)
          childBound pivotBound V F logCellProfile (fun _ => G)
          (smoothGiantPrimeRange G) (Finset.Ioc ⌊Real.exp (G - 1)⌋₊ ⌊Real.exp (G + 1)⌋₊)
          (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
          (fun c => primeSubsetPrior Q (selectedTailCellPrimes Aset Bset N Y endpoint D c))
          (primeSubsetPrior Q Qb) top cs n (b + b)
          (normalizedResidueFamily (tailDensityMask Aset N))
          (normalizedResidueFamily (tailDensityMask Aset N)) favorable ≤
        Real.exp (-(2 * B + 3) * (2 ^ n : ℕ) * (b + b : ℕ)) := by
  intro Afreq
  have hk0 : 0 < k := by omega
  have hz : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hAfreq : 0 ≤ Afreq := movingFrequencyRate_nonneg _ _ _ _ (by linarith)
    (by linarith) (by linarith) hz k
  obtain ⟨ε, hε, hε1, p₀, hp₀, he⟩ := P0.moving_selected_initial_diagonal_uniform C hM ψ k
    (fun i => scheduledTailLength k i) hk0 Afreq Wwin 1 Dφ 1 2 1
    (Bs + 1) (BD - 1) Bz B hAfreq hWwin (by norm_num) hDφ (by norm_num)
    (by norm_num) (by norm_num) (by linarith) Dφ hDφ hloglip (by linarith)
    (by linarith) hBz
    (fun i => scheduledTailLength_budget k i i.isLt 2 (by norm_num) (by norm_num at hdepth ⊢; exact hdepth)) hgap
  refine ⟨ε, hε, hε1, p₀, hp₀, ?_⟩
  filter_upwards [he, eventual_scheduled_comparison_cutoffs k k p₀ (fun _ => Afreq),
    eventual_scheduled_comparison_count k, eventual_selected_bulk_mass hM,
    (spectatorBulkCount_tendsto k hk0).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with L he hcut hcount hmass hm hL
  intro Aset Bset hA hB N hN b endpoint top a Y G J cb cd Δ upper X cs hsize hlen hY hYupper hcb
    hcell hcsCount hJ hJerr hJgap Q D Qb htop hcs hlower hG hcg q inst hq sl sr fallback Dq
    childBound pivotBound V hV hVbound hVcard hV0 hΔ hΔbound hupper hwindow favorable F n hn
  have hm' : 1 ≤ b + b := by exact_mod_cast (show (1 : ℝ) ≤ (b + b : ℕ) by simpa only [hsize] using hm)
  have hQprime := initialRegularPrimeRange_prime L
  let : Nonempty Q := ⟨⟨(selected_regular_alphabet_nonempty htop).choose,
    (selected_regular_alphabet_nonempty htop).choose_spec⟩⟩
  obtain ⟨hbulk, hbulklower⟩ := selected_bulk_prime_range L (by linarith) D
  have hDcard : D.card ≤ 2 := scheduledPageDeletions_card P0 L _
  have hmass' := hmass D hDcard
  obtain ⟨hμdata, hμlower, hνdata, hνlower⟩ :=
    selected_schedule_prime_data htop hcs (by linarith) hlower hbulk hbulklower hmass'
  obtain ⟨tier, hμtier, hνtier⟩ := selected_cells_prime_tiers k hk0 (by linarith)
    (by linarith) (by linarith) hcb hJ hJerr hJgap htop hcs
  obtain ⟨tierB, hTierBound, hBtier⟩ := hνtier n (b + b) (n + 1) (by omega)
  have hd := he ⟨n, hn⟩ b hsize
  dsimp only at hd
  rw [← scheduledTailLength_eq cs k n hlen] at hd
  let Qν := scheduledRegularPrimeSets (selectedTailCellPrimes Aset Bset N Y endpoint D)
    Qb top (cs.drop (n + 1)) n (b + b)
  let setsReg := primeMaskExtension Q (tailDensityMask Aset N)
  have hsmallsets : ∀ p, p.Prime → (setsReg p).Nonempty ∧ (setsReg p).card < p :=
    tailPrimeMaskExtension_data hA hB N Q hQprime (fun p hp => hN p (hQprime p hp))
  have hlen' := scheduled_drop_length_balance top cs n (by omega)
  have hlength : 4 + scheduledSmallLength (cs.drop (n + 1)) ≤ 10 + 4 * k := by
    rw [scheduledSmallLength_eq, List.length_drop, hlen]
    omega
  have hcomplex :
      ((D.card + (Fintype.card (MovingRegularSlot n (4 + scheduledSmallLength (cs.drop (n + 1))) (b + b)) +
        4 * n * 2 ^ n)) + (List.ofFn q).length : ℕ) ≤
      scheduledComparisonCount k (spectatorBulkCount k L) := by
    rw [hsize]
    exact scheduled_comparison_count k n _ _ (by omega) hlength D (List.ofFn q) hDcard (by simp)
  have hcuts := hcut.2.2.2.2 n (by omega) (V n) (by simpa only [hsize] using hVbound n (by omega))
  have hprimeBand (i) := hcut.2.2.2.1 (q i) (hq.lower i) (hq.upper i)
  have hfrequency : (V n : ℝ) < Real.exp (Real.exp ((39 / 10000 : ℝ) * L)) := by
    have hnat : (V n : ℝ) ≤ scheduledComparisonPrimeLo L := by exact_mod_cast hcuts.2
    exact hnat.trans_lt hcut.2.2.1
  have hbulkD : Disjoint Qb D := Finset.disjoint_left.mpr (fun _ hp hd => (Finset.mem_sdiff.mp hp).2 hd)
  have hpage := selected_schedule_avoids_giant_page P0 Aset Bset N endpoint Y L
    (scheduledComparisonCutoff L) top cs Qb hbulkD
  have hbtop : ∀ p ∈ completedCompensationSets Aset Bset N Y endpoint D top cs n,
      (p : ℝ) ≤ Real.exp (((cs.drop n).headD 0 : ℝ) + 1) :=
    completedCompensationSets_upper_used Aset Bset N endpoint Y D top cs n (by omega)
  have hfreqCard : (((transferFrequencyRange (V n)).erase 0).card : ℝ) ≤
      Real.exp (Afreq * (b + b : ℕ)) := by
    have he : (((transferFrequencyRange (V n)).erase 0).card : ℝ) ≤
        (transferFrequencyRange (V n)).card := by exact_mod_cast Finset.card_erase_le
    exact he.trans (hVcard n (by omega))
  have hcomplexReal :
      ((D.card + (Fintype.card (MovingRegularSlot n (4 + scheduledSmallLength (cs.drop (n + 1))) (b + b)) +
        4 * n * 2 ^ n)) + (List.ofFn q).length : ℕ) ≤ Real.exp ((2 + 1) * L) := by
    have hh : (((D.card + (Fintype.card (MovingRegularSlot n (4 + scheduledSmallLength (cs.drop (n + 1))) (b + b)) +
        4 * n * 2 ^ n)) + (List.ofFn q).length : ℕ) : ℝ) ≤
        scheduledComparisonCount k (spectatorBulkCount k L) := by exact_mod_cast hcomplex
    exact hh.trans (by norm_num; exact hcount)
  have hShell : primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) ⊆ Q := by
    simpa only [Finset.sdiff_empty] using initial_broad_cell_subset L (4 / 1000)
      (6 / 1000) (by linarith) (by norm_num) ∅
  have hdiag := hd tierB Q hQprime b (initialSmallCellList top cs).length sl sr fallback
    childBound pivotBound V (List.ofFn q) q Dq (fun i => tailDensityMask Aset N (q i))
    (fun _ => ε / 2) (scheduledComparisonPrimeLo L) (scheduledComparisonCutoff L)
    (fun p => tier p) X Δ upper logCellProfile (fun _ => G) D
    (completedCompensationSets Aset Bset N Y endpoint D top cs) Qν setsReg cb cd
    (((cs.drop n).headD 0 : ℝ) + 1) (scheduledSmallLower top (cs.drop (n + 1)) n)
    (normalizedResidueFamily (tailDensityMask Aset N)) favorable
    hlen' hV
    hfreqCard
    (hVbound n (by omega)) hV0 hΔ hΔbound hupper hwindow
    (by have he := Real.one_le_exp (show 0 ≤ (49 / 1000 : ℝ) * L by positivity); linarith)
    (fun i => (Nat.le_succ n).trans (hTierBound i)) hm' hq.ge_cutoff hq.nonempty hq.proper
    (hq.comparison_upper (by linarith)) hq.balanced_lower hq.balanced_upper (fun _ => by linarith)
    hq.character_bound logCellProfile_nonneg
    (fun x => (abs_of_nonneg (logCellProfile_nonneg x)).trans_le (logCellProfile_le_one x))
    hloglip logCellProfile_zero_outside hShell
    hcomplexReal
    (by intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact (inferInstance : Fact (q i).Prime).out)
    (fun _ => rfl) (fun j => (hμdata j).1) (fun i => (hνdata n (b + b) (n + 1) i).1)
    (fun j => (hμdata j).2) (fun i => (hνdata n (b + b) (n + 1) i).2)
    hμlower (hνlower n (b + b) (n + 1))
    (by intro p hp; exact List.mem_ofFn.mp hp) hq.injective hG
    (by intro j hj p hp; exact hμtier j (by omega) p hp) (fun i p hp => hBtier i p hp)
    hcuts.2 hcuts.1 hcut.2.1 hcut.2.2.1 (fun p => initialRegularPrimeRange_upper L p p.property)
    hprimeBand (fun z hz p hp j => (hpage z hz p hp).1 j) (hq.avoids_giant_page)
    (fun z hz p hp i => (hpage z hz p hp).2 n (b + b) (n + 1) i) (hq.avoids_bulk_page)
    hsmallsets hbtop logCellProfile_le_one
    (fun i p hp => scheduledSmallLower_prime_bound Aset Bset N endpoint top Y D Qb
      (cs.drop (n + 1)) n (b + b) i p hp)
    (by intro i p hp; exact_mod_cast hfrequency.trans_le (hνlower n (b + b) (n + 1) i p hp))
    (by intro p hp i z hz; exact scheduled_giant_regular_separation L G (by linarith) hG p hp z
          ((hνdata n (b + b) (n + 1) i).1 hz))
    (by simpa only [hsize, Nat.cast_mul, Nat.cast_ofNat] using
      selected_scheduled_drop_diagonal_gap k n hn (by linarith) hY hYupper hcell hcsCount hcg htop hcs)
  unfold scheduledCellDiagonal
  rw [scheduledRegularPrior_prime]
  rw [movingAmplitudeDiagonal_regular_congr Subtype.val (List.ofFn q)
    (completedCompensationPrior Aset Bset N Y endpoint D Q top cs) childBound pivotBound V
    F logCellProfile (fun _ => G) n _ (b + b) _ _ _ _
    (normalizedResidueFamily (tailDensityMask Aset N)) (normalizedResidueFamily setsReg)
    (normalizedResidueFamily (tailDensityMask Aset N)) favorable
    (fun p => (normalizedResidueFamily_primeMaskExtension Q (tailDensityMask Aset N) p p.property).symm)]
  exact hdiag

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedScheduledFinalContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators SchwartzMap

theorem PublishedProgressionInput.selected_scheduled_final_contradiction
    (P0 : PublishedProgressionInput) (C : ℝ) (hM : MertensEstimate C)
    (ψ : 𝓢(ℝ, ℂ)) (Bs BD Bz B Dφ : ℝ)
    (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) (hDφ : 0 ≤ Dφ)
    (hloglip : ∀ x y, |logCellProfile x - logCellProfile y| ≤ Dφ * |x - y|) :
    ∀ᶠ k : ℕ in atTop, ∀ Wwin : ℝ, 0 ≤ Wwin → 120 ≤ (k : ℝ) ^ 3 →
    let Afreq := movingFrequencyRate (Bs + 1) (BD + 2) Bz ((k : ℝ) ^ 4) k
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
    ∀ᶠ L : ℝ in atTop, ∀ (Aset Bset : Set ℕ), Aset.Infinite → Bset.Infinite →
    ∀ N : ℕ, (∀ p, p.Prime → Disjoint (tailResidues Aset N p) (negTailResidues Bset N p)) →
    ∀ (b endpoint top : ℕ) (a Y G J cb cd Δ upper X : ℝ) (cs : List ℕ),
      spectatorBulkCount k L = b + b → cs.length = k →
      0 ≤ cb →
      16 * Real.exp ((1 / 100 : ℝ) * L) ≤ J →
      48 * (64 * tailDefectBudget a C Y + 2) ≤ J →
      (2 : ℝ) ^ k * (movingCompensationGapRate k BD Bz * L) ≤ J / 4 →
      let Q := initialRegularPrimeRange L
      let D := scheduledPageDeletions P0 L (scheduledComparisonCutoff L)
      let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
        (Real.exp ((6 / 1000 : ℝ) * L)) \ D
      SelectedSmallTailCell Aset Bset N a C L Y endpoint D ((J - 2 * cb) / 6) top →
      List.Forall₂ (fun j w => SelectedSmallTailCell Aset Bset N a C L Y endpoint D (w / 4) j)
        cs (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) →
      (∀ j ∈ initialSmallCellList top cs, Real.exp ((1 / 100 : ℝ) * L) ≤ (j : ℝ)) →
      Real.exp ((49 / 1000 : ℝ) * L) ≤ G - 1 →
      smoothGiantLogNormalizer (smoothGiantPrimeRange G) logCellProfile G ≤ L →
      ∀ (q : Fin (b + b) → ℕ) [∀ i, Fact (q i).Prime],
      FrozenInitialSpectatorData Aset N q L ε p₀ D →
      ∀ (sl sr : Fin b → Q) (fallback : Q)
        (Dq : ∀ i, (ZMod (q i))ˣ) (childBound pivotBound V : ℕ → ℕ),
      Monotone V →
      (V k : ℝ) ≤ Real.exp (Afreq * (b + b : ℕ)) →
      ((transferFrequencyRange (V k)).card : ℝ) ≤ Real.exp (Afreq * (b + b : ℕ)) →
      (V 0 : ℝ) ≤ Real.exp (Δ + Real.sqrt (4 * (b + b : ℕ))) →
      0 ≤ Δ → Δ ≤ spectatorBaseGap (Bs + 1) ((k : ℝ) ^ 4) (b + b : ℕ) →
      Real.exp Δ ≤ upper → upper - Real.exp Δ ≤ Real.exp (Wwin * (b + b : ℕ)) →
      ∀ favorable : ℕ → Bool,
      let F := movingOriginalLeaf Subtype.val q
        (initialMovingDataCutoff Subtype.val b b (initialSmallCellList top cs).length cb cd sl sr fallback)
        (fun i => normalizedResidueTransform (tailDensityMask Aset N (q i))) Dq Finset.univ
        ψ X (Real.exp Δ) upper
      Real.exp (-B * (2 : ℝ) ^ k * (b + b : ℕ)) ≤
        ‖scheduledCellAmplitude Subtype.val (List.ofFn q)
          (completedCompensationPrior Aset Bset N Y endpoint D Q top cs)
          childBound pivotBound V F logCellProfile (fun _ => G)
          (smoothGiantPrimeRange G) (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
          (fun c => primeSubsetPrior Q (selectedTailCellPrimes Aset Bset N Y endpoint D c))
          (primeSubsetPrior Q Qb) top cs k (b + b)
          (normalizedResidueFamily (tailDensityMask Aset N))
          (normalizedResidueFamily (tailDensityMask Aset N)) favorable‖ → False := by
  have hf := P0.moving_selected_initial_final_contradiction_varying_window C hM ψ
    (Bs + 1) (BD + 2) Bz B 1 Dφ 1 2 (by linarith) (by linarith) hBz
    (by norm_num) hDφ (by norm_num) (by norm_num) Dφ hDφ hloglip
  filter_upwards [hf, eventually_ge_atTop (2 : ℕ)] with k hf hk
  intro Wwin hWwin hdepth Afreq
  obtain ⟨ε, hε, hε1, p₀, hp₀, he⟩ := hf Wwin hWwin (by linarith)
  refine ⟨ε, hε, hε1, p₀, hp₀, ?_⟩
  filter_upwards [he, eventual_scheduled_comparison_cutoffs k k p₀ (fun _ => Afreq),
    eventual_scheduled_comparison_count k, eventual_selected_bulk_mass hM,
    (spectatorBulkCount_tendsto k (by omega)).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with L he hcut hcount hmass hm hL
  intro Aset Bset hA hB N hN b endpoint top a Y G J cb cd Δ upper X cs hsize hlen hcb
    hJ hJerr hJgap Q D Qb htop hcs hlower hG hcg q inst hq sl sr fallback Dq
    childBound pivotBound V hV hVbound hVcard hV0 hΔ hΔbound hupper hwindow favorable F hamp
  have hm' : 1 ≤ b + b := by
    exact_mod_cast (show (1 : ℝ) ≤ (b + b : ℕ) by simpa only [hsize] using hm)
  have hQprime := initialRegularPrimeRange_prime L
  let : Nonempty Q := ⟨⟨(selected_regular_alphabet_nonempty htop).choose,
    (selected_regular_alphabet_nonempty htop).choose_spec⟩⟩
  obtain ⟨hbulk, hbulklower⟩ := selected_bulk_prime_range L (by linarith) D
  have hDcard : D.card ≤ 2 := scheduledPageDeletions_card P0 L _
  obtain ⟨hμdata, hμlower, hνdata, hνlower⟩ := selected_schedule_prime_data htop hcs
    (by linarith) hlower hbulk hbulklower (hmass D hDcard)
  obtain ⟨tier, hμtier, hνtier⟩ := selected_cells_prime_tiers k (by omega) (by linarith)
    hBD hBz hcb hJ hJerr hJgap htop hcs
  have hdrop : cs.drop k = [] := by rw [← hlen, List.drop_length]
  have ht := hνtier k (b + b) k (by omega)
  rw [hdrop] at ht
  obtain ⟨tierB, hTierBound, hBtier⟩ := ht
  have hνd := hνdata k (b + b) k
  have hνl := hνlower k (b + b) k
  rw [hdrop] at hνd hνl
  let Qν := scheduledRegularPrimeSets (selectedTailCellPrimes Aset Bset N Y endpoint D)
    Qb top [] k (b + b)
  let setsReg := primeMaskExtension Q (tailDensityMask Aset N)
  have hsmallsets : ∀ p, p.Prime → (setsReg p).Nonempty ∧ (setsReg p).card < p :=
    tailPrimeMaskExtension_data hA hB N Q hQprime (fun p hp => hN p (hQprime p hp))
  have hcomplex : ((D.card + (Fintype.card (MovingRegularSlot k 6 (b + b)) +
      4 * k * 2 ^ k)) + (List.ofFn q).length : ℕ) ≤
      scheduledComparisonCount k (spectatorBulkCount k L) := by
    rw [hsize]
    exact scheduled_comparison_count k k 6 _ le_rfl (by omega) D (List.ofFn q) hDcard (by simp)
  have hcomplexReal : ((D.card + (Fintype.card (MovingRegularSlot k 6 (b + b)) +
      4 * k * 2 ^ k)) + (List.ofFn q).length : ℕ) ≤ Real.exp ((2 + 1) * L) := by
    have hh : (((D.card + (Fintype.card (MovingRegularSlot k 6 (b + b)) +
        4 * k * 2 ^ k)) + (List.ofFn q).length : ℕ) : ℝ) ≤
        scheduledComparisonCount k (spectatorBulkCount k L) := by exact_mod_cast hcomplex
    exact hh.trans (by norm_num; exact hcount)
  have hcuts := hcut.2.2.2.2 k le_rfl (V k) (by simpa only [hsize] using hVbound)
  have hprimeBand (i) := hcut.2.2.2.1 (q i) (hq.lower i) (hq.upper i)
  have hbulkD : Disjoint Qb D :=
    Finset.disjoint_left.mpr (fun _ hp hd => (Finset.mem_sdiff.mp hp).2 hd)
  have hpage := selected_schedule_avoids_giant_page P0 Aset Bset N endpoint Y L
    (scheduledComparisonCutoff L) top cs Qb hbulkD
  have hpageν (z : PrimitiveRealZero)
      (hz : selectedPageZero P0 (giantProgressionCutoff L) = some z)
      (p : ℕ) (hp : deletedConductorPrime z.modulus (scheduledComparisonCutoff L) = some p)
      (i : MovingRegularSlot k 6 (b + b)) : p ∉ Qν i := by
    have hh := (hpage z hz p hp).2 k (b + b) k
    rw [hdrop] at hh
    exact hh i
  have hShell : primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) ⊆ Q := by
    simpa only [Finset.sdiff_empty] using initial_broad_cell_subset L (4 / 1000)
      (6 / 1000) (by linarith) (by norm_num) ∅
  have hfreqCard : (((transferFrequencyRange (V k)).erase 0).card : ℝ) ≤
      Real.exp (Afreq * (b + b : ℕ)) := by
    have he : (((transferFrequencyRange (V k)).erase 0).card : ℝ) ≤
        (transferFrequencyRange (V k)).card := by exact_mod_cast Finset.card_erase_le
    exact he.trans hVcard
  have hd := he b hsize
  dsimp only at hd
  apply hd tierB Q hQprime b (initialSmallCellList top cs).length sl sr fallback
    childBound pivotBound V (List.ofFn q) q Dq (fun i => tailDensityMask Aset N (q i))
    (fun _ => ε / 2) (scheduledComparisonPrimeLo L) (scheduledComparisonCutoff L)
    (fun p => tier p) X Δ upper logCellProfile (fun _ => G) D
    (completedCompensationSets Aset Bset N Y endpoint D top cs) Qν setsReg G cb cd
    (normalizedResidueFamily (tailDensityMask Aset N)) favorable
    (scheduled_final_length top cs k hlen) hV hfreqCard hVbound hV0 hΔ hΔbound hupper hwindow
    (by have he := Real.one_le_exp (show 0 ≤ (49 / 1000 : ℝ) * L by positivity); linarith)
    hTierBound hm' hq.ge_cutoff hq.nonempty hq.proper
    (hq.comparison_upper (by linarith)) hq.balanced_lower hq.balanced_upper (fun _ => by linarith)
    hq.character_bound logCellProfile_nonneg
    (fun x => (abs_of_nonneg (logCellProfile_nonneg x)).trans_le (logCellProfile_le_one x))
    hloglip logCellProfile_zero_outside hShell hcomplexReal
    (by intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact (inferInstance : Fact (q i).Prime).out)
    (fun _ => rfl) (fun j => (hμdata j).1) (fun i => (hνd i).1)
    (fun j => (hμdata j).2) (fun i => (hνd i).2) hμlower hνl
    (by intro p hp; exact List.mem_ofFn.mp hp) hq.injective hG
    (by intro j hj p hp; exact hμtier j (by omega) p hp) (fun i p hp => hBtier i p hp)
    hcuts.2 hcuts.1 hcut.2.1 hcut.2.2.1 (fun p => initialRegularPrimeRange_upper L p p.property)
    hprimeBand (fun z hz p hp j => (hpage z hz p hp).1 j) (hq.avoids_giant_page)
    hpageν (hq.avoids_bulk_page) hsmallsets hcg
  unfold scheduledCellAmplitude at hamp
  rw [hdrop, scheduledRegularPrior_prime] at hamp
  rw [movingTemplatePrimeAmplitude_regular_congr Subtype.val (List.ofFn q)
    (completedCompensationPrior Aset Bset N Y endpoint D Q top cs) childBound pivotBound V
    F logCellProfile (fun _ => G) k (scheduledSmallLength []) (b + b)
    (smoothGiantPrimeRange G) (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
    (fun i => primeSubsetPrior Q (Qν i))
    (normalizedResidueFamily (tailDensityMask Aset N)) (normalizedResidueFamily setsReg)
    (normalizedResidueFamily (tailDensityMask Aset N)) favorable
    (fun p => (normalizedResidueFamily_primeMaskExtension Q (tailDensityMask Aset N) p p.property).symm)] at hamp
  exact hamp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialMovingAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem selected_initial_frozen_moving_amplitude
    {A B : Set ℕ} {N endpoint top : ℕ} {a C L Y G cb cd target : ℝ}
    {D Qd : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y endpoint D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y endpoint D (w / 4) j) centers targets)
    (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)] (hP : ∀ p ∈ P, p.Prime)
    (b d : ℕ) (μb : Fin b → P → ℝ) (sl sr : Fin d → P)
    (hdistinct : Function.Injective (Fin.append sl sr))
    (hsl : ∀ i, (sl i : ℕ) ∈ Qd) (hsr : ∀ i, (sr i : ℕ) ∈ Qd) (fallback : P)
    (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool) (ψ : 𝓢(ℝ, ℂ))
    (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (Gseq : ℕ → ℝ)
    (hlarge : ∀ p : P, smoothGiantPrior P logCellProfile G p ≠ 0 → V 0 < (p : ℕ)) :
    let cells := initialSmallCellList top centers
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y endpoint D (cells.get i))
    let Δ := selectedInitialLogCenter G Y cb cd top centers
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append sl sr i).property)
        (hP _ (Fin.append sl sr j).property)).mpr (fun h => hij (hdistinct (Subtype.ext h)))
    let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
    let F := movingOriginalLeaf (fun p : P => (p : ℕ)) q
      (initialMovingDataCutoff (fun p : P => (p : ℕ)) b d cells.length cb cd sl sr fallback)
      (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) Finset.univ
      (𝓕 ψ) (Real.exp Y / (∏ i, q i : ℕ))
      (Real.exp (Δ - 2 * (cells.length + 3))) (Real.exp (Δ + 2 * (cells.length + 3)))
    initialFrozenAmplitude P b d cells.length (smoothGiantPrior P logCellProfile G) μb μc
      (Fin.append (primeHalfTests (n := b + (d + cells.length)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + cells.length)) P (fun p => S p) (fun p => fav p)))
      ψ (Real.exp Y) (V 0)
      (doubledHalfWeight (fun x : Fin (b + (d + cells.length) + 1) → P =>
        (initialHalfCutoffWeight (fun p : P => (p : ℕ)) b d cells.length cb cd (Fin.tail x) : ℂ))) sl sr =
    movingTemplatePrimeAmplitude (fun p : P => (p : ℕ)) (List.ofFn q) μ childBound pivotBound V
      F φ Gseq 0 (cells.length + cells.length) (b + b) P (smoothGiantPrior P logCellProfile G)
      (initialMovingRegularPrior b cells.length μb μc)
      (normalizedResidueFamily S) (normalizedResidueFamily S) fav := by
  exact initial_frozen_moving_amplitude P hP b d (initialSmallCellList top centers).length
    cb cd sl sr hdistinct fallback (smoothGiantPrior P logCellProfile G) μb _ S fav ψ
    (Real.exp Y) _ _ μ childBound pivotBound V φ Gseq hlarge
    (selected_initial_moving_window htop hcenters P hP b d μb sl sr hsl hsr)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedInitialScheduledAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem selected_initial_frozen_scheduled_amplitude
    {A B : Set ℕ} {N endpoint top : ℕ} {a C L Y G cb cd target : ℝ}
    {D Qd : Finset ℕ} {centers : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y endpoint D target top)
    (hcenters : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y endpoint D (w / 4) j) centers targets)
    (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)] (hP : ∀ p ∈ P, p.Prime)
    (b d : ℕ) (μb : P → ℝ) (sl sr : Fin d → P)
    (hdistinct : Function.Injective (Fin.append sl sr))
    (hsl : ∀ i, (sl i : ℕ) ∈ Qd) (hsr : ∀ i, (sr i : ℕ) ∈ Qd) (fallback : P)
    (S : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool) (ψ : 𝓢(ℝ, ℂ))
    (μ : ℕ → P → ℝ) (childBound pivotBound V : ℕ → ℕ) (φ : ℝ → ℝ) (Gseq : ℕ → ℝ)
    (hV0 : (V 0 : ℝ) < Real.exp (G - 1)) :
    let cells := initialSmallCellList top centers
    let μc := fun i : Fin cells.length => primeSubsetPrior P
      (selectedTailCellPrimes A B N Y endpoint D (cells.get i))
    let Δ := selectedInitialLogCenter G Y cb cd top centers
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append sl sr i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append sl sr i).property)
        (hP _ (Fin.append sl sr j).property)).mpr (fun h => hij (hdistinct (Subtype.ext h)))
    let _ : ∀ i, Fact (q i).Prime := fun i => ⟨hP _ (Fin.append sl sr i).property⟩
    let F := movingOriginalLeaf (fun p : P => (p : ℕ)) q
      (initialMovingDataCutoff (fun p : P => (p : ℕ)) b d cells.length cb cd sl sr fallback)
      (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) Finset.univ
      (𝓕 ψ) (Real.exp Y / (∏ i, q i : ℕ))
      (Real.exp (Δ - 2 * (cells.length + 3))) (Real.exp (Δ + 2 * (cells.length + 3)))
    initialFrozenAmplitude P b d cells.length (smoothGiantPrior P logCellProfile G) (fun _ => μb) μc
      (Fin.append (primeHalfTests (n := b + (d + cells.length)) P (fun p => S p) (fun p => fav p))
        (primeHalfTests (n := b + (d + cells.length)) P (fun p => S p) (fun p => fav p)))
      ψ (Real.exp Y) (V 0)
      (doubledHalfWeight (fun x : Fin (b + (d + cells.length) + 1) → P =>
        (initialHalfCutoffWeight (fun p : P => (p : ℕ)) b d cells.length cb cd (Fin.tail x) : ℂ))) sl sr =
    scheduledCellAmplitude (fun p : P => (p : ℕ)) (List.ofFn q) μ childBound pivotBound V
      F φ Gseq P (smoothGiantPrior P logCellProfile G)
      (fun c => primeSubsetPrior P (selectedTailCellPrimes A B N Y endpoint D c)) μb
      top centers 0 (b + b) (normalizedResidueFamily S) (normalizedResidueFamily S) fav := by
  intro cells μc Δ q hc inst F
  have hlarge (p : P) (hp : smoothGiantPrior P logCellProfile G p ≠ 0) : V 0 < (p : ℕ) := by
    have hp' := (smoothGiantPrior_active_bounds P hP logCellProfile G
      logCellProfile_zero_outside p hp).1
    exact_mod_cast hV0.trans hp'
  have he := selected_initial_frozen_moving_amplitude (cb := cb) (cd := cd) htop hcenters P hP b d (fun _ => μb)
    sl sr hdistinct hsl hsr fallback S fav ψ μ childBound pivotBound V φ Gseq hlarge
  refine he.trans ?_
  exact movingTemplatePrimeAmplitude_initial_schedule Subtype.val
    (fun p => (hP p p.property).ne_zero) b d top centers cb cd sl sr fallback
    q (fun i => normalizedResidueFamily S (q i)) (initialSpectatorCofactor q hc) Finset.univ
    (𝓕 ψ) (Real.exp Y / (∏ i, q i : ℕ)) (Real.exp (Δ - 2 * (cells.length + 3)))
    (Real.exp (Δ + 2 * (cells.length + 3))) (List.ofFn q) μ childBound pivotBound V φ Gseq
    P (fun p hp => (hP p hp).ne_zero) (smoothGiantPrior P logCellProfile G)
    (fun c => primeSubsetPrior P (selectedTailCellPrimes A B N Y endpoint D c)) μb
    (normalizedResidueFamily S) (normalizedResidueFamily S) fav

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FrozenInitialSmallAmplitude.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

def restrictPrimeSamples {P Q : Finset ℕ} {d : ℕ} (s : Fin d → P)
    (hs : ∀ i, (s i : ℕ) ∈ Q) : Fin d → Q := fun i => ⟨s i, hs i⟩

theorem restrictPrimeSamples_embedding {P Q : Finset ℕ} {d : ℕ} (hQP : Q ⊆ P)
    (s : Fin d → P) (hs : ∀ i, (s i : ℕ) ∈ Q) :
    primeAlphabetEmbedding hQP ∘ restrictPrimeSamples s hs = s := by
  funext i
  exact Subtype.ext rfl

theorem restrictPrimeSamples_append_injective {P Q : Finset ℕ} {d : ℕ}
    (sl sr : Fin d → P) (hl : ∀ i, (sl i : ℕ) ∈ Q) (hr : ∀ i, (sr i : ℕ) ∈ Q)
    (hinj : Function.Injective (Fin.append sl sr)) :
    Function.Injective (Fin.append (restrictPrimeSamples sl hl) (restrictPrimeSamples sr hr)) := by
  have hvalue (i : Fin (d + d)) :
      ((Fin.append (restrictPrimeSamples sl hl) (restrictPrimeSamples sr hr) i : Q) : ℕ) =
        ((Fin.append sl sr i : P) : ℕ) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, restrictPrimeSamples]
  intro i j hij
  apply hinj
  apply Subtype.ext
  rw [← hvalue i, ← hvalue j, hij]

theorem frozen_initial_small_amplitude
    {A B : Set ℕ} {N endpoint top : ℕ} {a C L Y G cb cd target : ℝ}
    {D Qd : Finset ℕ} {cs : List ℕ} {targets : List ℝ}
    (htop : SelectedSmallTailCell A B N a C L Y endpoint D target top)
    (hcs : List.Forall₂
      (fun j w => SelectedSmallTailCell A B N a C L Y endpoint D (w / 4) j) cs targets)
    (P : Finset ℕ) [∀ p : P, NeZero (p : ℕ)] (hP : ∀ p ∈ P, p.Prime)
    (hQP : initialRegularPrimeRange L ⊆ P)
    (hgiant : smoothGiantPrimeRange G ⊆ P)
    (bulk : Finset ℕ) (hbulk : bulk ⊆ initialRegularPrimeRange L)
    (b d : ℕ) (sl sr : Fin d → initialRegularPrimeRange L)
    (hinj : Function.Injective (Fin.append
      (primeAlphabetEmbedding hQP ∘ sl) (primeAlphabetEmbedding hQP ∘ sr)))
    (hsl : ∀ i, (sl i : ℕ) ∈ Qd) (hsr : ∀ i, (sr i : ℕ) ∈ Qd)
    (fallback : initialRegularPrimeRange L)
    (sets : ∀ q : ℕ, Finset (ZMod q)) (fav : ℕ → Bool) (ψ : 𝓢(ℝ, ℂ))
    (Qμ : ℕ → Finset ℕ) (childBound pivotBound V : ℕ → ℕ)
    (hV0 : (V 0 : ℝ) < Real.exp (G - 1)) :
    let Q := initialRegularPrimeRange L
    let e := primeAlphabetEmbedding hQP
    let cells := initialSmallCellList top cs
    let q : Fin (d + d) → ℕ := fun i => ((Fin.append (e ∘ sl) (e ∘ sr) i : P) : ℕ)
    let hc : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j hij =>
      (Nat.coprime_primes (hP _ (Fin.append (e ∘ sl) (e ∘ sr) i).property)
        (hP _ (Fin.append (e ∘ sl) (e ∘ sr) j).property)).mpr
          (fun h => hij (hinj (Subtype.ext h)))
    let _ : ∀ i, Fact (q i).Prime := fun i =>
      ⟨hP _ (Fin.append (e ∘ sl) (e ∘ sr) i).property⟩
    let Δ := selectedInitialLogCenter G Y cb cd top cs
    let F := movingOriginalLeaf Subtype.val q
      (initialMovingDataCutoff Subtype.val b d cells.length cb cd sl sr fallback)
      (fun i => normalizedResidueFamily sets (q i)) (initialSpectatorCofactor q hc) Finset.univ
      (𝓕 ψ) (Real.exp Y / (∏ i, q i : ℕ))
      (Real.exp (Δ - 2 * (cells.length + 3))) (Real.exp (Δ + 2 * (cells.length + 3)))
    initialFrozenAmplitude P b d cells.length (smoothGiantPrior P logCellProfile G)
      (fun _ => primeSubsetPrior P bulk)
      (fun i => primeSubsetPrior P (selectedTailCellPrimes A B N Y endpoint D (cells.get i)))
      (Fin.append (primeHalfTests (n := b + (d + cells.length)) P (fun p => sets p) (fun p => fav p))
        (primeHalfTests (n := b + (d + cells.length)) P (fun p => sets p) (fun p => fav p)))
      ψ (Real.exp Y) (V 0)
      (doubledHalfWeight (fun x : Fin (b + (d + cells.length) + 1) → P =>
        (initialHalfCutoffWeight Subtype.val b d cells.length cb cd (Fin.tail x) : ℂ)))
      (e ∘ sl) (e ∘ sr) =
    scheduledCellAmplitude Subtype.val (List.ofFn q) (fun j => primeSubsetPrior Q (Qμ j))
      childBound pivotBound V F logCellProfile (fun _ => G)
      (smoothGiantPrimeRange G) (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
      (fun c => primeSubsetPrior Q (selectedTailCellPrimes A B N Y endpoint D c))
      (primeSubsetPrior Q bulk) top cs 0 (b + b)
      (normalizedResidueFamily sets) (normalizedResidueFamily sets) fav := by
  intro Q e cells q hc inst Δ F
  have hstart := selected_initial_frozen_scheduled_amplitude (cb := cb) (cd := cd) htop hcs P hP b d
    (primeSubsetPrior P bulk) (e ∘ sl) (e ∘ sr) hinj hsl hsr (e fallback) sets fav ψ
    (fun j => primeSubsetPrior P (Qμ j)) childBound pivotBound V logCellProfile (fun _ => G) hV0
  dsimp only at hstart
  unfold scheduledCellAmplitude at hstart
  rw [movingTemplatePrimeAmplitude_giant_ambient Subtype.val (List.ofFn q)
    (fun j => primeSubsetPrior P (Qμ j)) childBound pivotBound V _ logCellProfile
    (fun _ => G) 0 _ (b + b) P hP logCellProfile G logCellProfile_zero_outside hgiant] at hstart
  have halphabet := scheduledCellAmplitude_initial_prime_alphabet P Q hQP q (List.ofFn q)
    Qμ (selectedTailCellPrimes A B N Y endpoint D) bulk childBound pivotBound V b d top cs
    cb cd sl sr fallback (fun i => normalizedResidueFamily sets (q i))
    (initialSpectatorCofactor q hc) Finset.univ (𝓕 ψ) (Real.exp Y / (∏ i, q i : ℕ))
    (Real.exp (Δ - 2 * (cells.length + 3))) (Real.exp (Δ + 2 * (cells.length + 3)))
    logCellProfile (fun _ => G) 0 (smoothGiantPrimeRange G)
    (smoothGiantPrior (smoothGiantPrimeRange G) logCellProfile G)
    (fun j hj => by omega)
    (fun c hc => (Classical.choose_spec (initial_selected_cells_valid htop hcs c hc)).subset_initialRegularPrimeRange)
    hbulk (normalizedResidueFamily sets) (normalizedResidueFamily sets) fav
  exact hstart.trans halphabet

end Ostmann

end OAI

end
