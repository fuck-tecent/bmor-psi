import Conjectures.Erdos.P1057.Part068

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
open Finset Filter
open Finset Filter MeasureTheory
open Finset Filter MeasureTheory
open Finset
open Finset
open Finset
open Finset
open Finset Filter MeasureTheory
open Finset Filter MeasureTheory
open Finset MeasureTheory
open Finset Filter MeasureTheory
open Finset Filter MeasureTheory
open Finset Filter
open scoped ComplexConjugate
open Finset Filter
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_peeled_source_energy {c : ℝ} (hc : 0 < c)
    (J ell : ℕ) (Cb : ℝ) :
    ∃ E : ℝ, ∀ S : ℝ, 0 ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin J))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (k : ℕ),
      ell+(cut g).card = k+1 → g ∉ big →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (κ ν : ℝ) (qM : ℕ) (χM : DirichletCharacter ℂ qM),
      0 ≤ κ → κ ≤ 1/50 →
      ∀ (σ : ℝ) (qQ : ℕ) (χQ : DirichletCharacter ℂ qQ),
      let α := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κ L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν n)
      let θQ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
      ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ 6*L → ∀ Z a b v : ℝ,
      let P := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let β := fun n => if n ∈ candidateRoughBand c L jStar then θQ n else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      let F := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g k big b₀
        pool α β γ n.natAbs
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E ∧
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*L^E := by
  classical
  obtain ⟨E,hE⟩ := exists_actual_selected_source_energy hc J ell Cb
  refine ⟨E,?_⟩
  intro S hS
  filter_upwards [hE,eventually_actual_prime_source_factor_properties hc S hS]
    with L henergy hfactor
  intro r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀
    lo hi κ ν qM χM hκ hκmax σ qQ χQ
  have hp := hfactor κ hκ hκmax (Ioc lo hi) qM χM ν
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  exact henergy r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀
    (fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κ L S) n : ℂ)*
      (χM (n : ZMod qM)*typeIIPhase ν n))
    (fun n => typeIIPhase σ n*χQ (n : ZMod qQ)) hp.2 hp.1 hθ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_peeled_source_energy {c γrough : ℝ} (hc : 0 < c) (hγ : 0 < γrough)
    (J ell : ℕ) (Cb : ℝ) :
    ∃ E : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin J))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (k : ℕ),
      ell+(cut g).card = k+1 → g ∉ big →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (S aM vM ν : ℝ) (qM : ℕ) (χM : DirichletCharacter ℂ qM),
      ∀ (σ : ℝ) (qQ : ℕ) (χQ : DirichletCharacter ℂ qQ),
      let α := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν n)
      let θQ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
      ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ 6*L → ∀ Z a b v : ℝ,
      let P := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let β := fun n => if n ∈ candidateRoughBand c L jStar then θQ n else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      let F := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g k big b₀
        pool α β γ n.natAbs
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E ∧
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*L^E := by
  classical
  obtain ⟨E,hE⟩ := exists_actual_selected_source_energy hc J ell Cb
  refine ⟨E,?_⟩
  filter_upwards [hE,eventually_actual_rough_source_factor_properties hc hγ]
    with L henergy hfactor
  intro r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀
    lo hi S aM vM ν qM χM σ qQ χQ
  have hp := hfactor S aM vM (Ioc lo hi) qM χM ν
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  exact henergy r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀
    (fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
      (χM (n : ZMod qM)*typeIIPhase ν n))
    (fun n => typeIIPhase σ n*χQ (n : ZMod qQ)) hp.2 hp.1 hθ
end Bounty
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_peeled_endpoint_eq_four_convolution
    (c L q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (marks : candidatePIndices c L → ℕ) (g : candidatePIndices c L) (k : ℕ)
    (big : Finset (candidatePIndices c L))
    (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
      (fun g : big => marks g.val) → ℂ) (α β : ℕ → ℂ) (n : ℕ) :
    selectedPeeledEndpoint
      (fun g : candidatePIndices c L => candidatePBand (c*L) g.val) q
      (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) marks g k big b
      ((candidatePIndices c L).biUnion (candidatePBand (c*L))) α β
      (fun m => conj (candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep
        (candidateAllocationFourierTwist c L r jStar take ξ) m)) n =
    endpointFourConvolution
      (fun p => if p ∈ candidatePBand (c*L) g.val
        then 1/(((∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) : ℝ) : ℂ) else 0) α β
      (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        (Function.update marks g k) marks big b (fun _ => 1) (fun _ => 1)) n := by
  classical
  unfold selectedPeeledEndpoint
  apply congrArg (fun f : ℕ → ℂ => endpointFourConvolution
      (fun p => if p ∈ candidatePBand (c*L) g.val
        then 1/(((∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) : ℝ) : ℂ) else 0) α β f n)
  funext m
  simp only [candidateSelectedResidualCoefficient,mul_one]
end Bounty
open Finset Filter MeasureTheory
open scoped ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_peeled_prime_source_fourier_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (Jprobe ell : ℕ) (Cb Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin Jprobe))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (k : ℕ),
      ell+(cut g).card = k+1 → g ∉ big → g.val ∈ candidateSmallPIndices c L →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ (Y H Z a v : ℝ),
      Real.exp (d*L) ≤ Y → Real.log Y ≤ 6*L →
      4096*Real.exp (L^(1/5 : ℝ))*L ≤ H → H ≤ Real.exp ((d/2)*L) →
      0 < Z → |a| ≤ L^W → |v| ≤ L^W →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      let P := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      let F := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g k big b₀
        pool α β γ n.natAbs
      (∫ x in Set.Icc ((aRat : ℝ)/qRat-1/H) ((aRat : ℝ)/qRat+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F) x‖^2)
        ≤ Y*L^(-A) := by
  classical
  obtain ⟨J,hmain⟩ := exists_actual_prime_source_fourier_precision
    (q := (1/2 : ℝ)) hZ hc (by norm_num) (by norm_num) hd
  refine ⟨J,?_⟩
  intro jStar hjStar A Jprobe ell Cb Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨E,henergy⟩ := exists_actual_prime_peeled_source_energy hc Jprobe ell Cb
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar A E (ell+Jprobe)
    Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision Cb
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,henergy S (hS₀.trans hS),eventually_ge_atTop (1 : ℝ)]
    with L hdecay henergyL hL
  intro r hr hj take hkeep ξ cut big g k hk hg hgSmall b₀ hb₀
    lo hi κM ν qM hqMInst χM hκM hκmax hqM hν
    σ qQ hqQInst χQ hqQ hσ Y H Z a v hYlo hYhi hwidth hHupper hZpos ha hv
    qRat hqRat0 hqRat aRat P mass marks pool α β γ F
  have hcard (j : candidatePIndices c L) : (cut j).card ≤ Jprobe := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (cut j)
  have hkbound : k ≤ ell+Jprobe := by
    have := hcard g
    omega
  have ht : ∀ j, Function.update marks g k j ≤ ell+Jprobe := by
    intro j
    by_cases hjg : j = g
    · subst j
      simpa only [Function.update_self] using hkbound
    · simpa only [Function.update_of_ne hjg] using Nat.add_le_add_left (hcard j) ell
  have hchar (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1]
    exact map_one _
  have hY1 : 1 ≤ Y :=
    (Real.one_le_exp (mul_nonneg hd.le (zero_le_one.trans hL))).trans hYlo
  have hresult := @hdecay r hr hj take hkeep ξ (Function.update marks g k) marks big b₀
    (fun _ => 1) ht hb₀ (by intro n; simp only [norm_one,le_refl]) g.val hgSmall
    Y H Z a v F hYlo hYhi hwidth hHupper hZpos ha hv
    1 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 0 0 lo hi
    κM ν qM hqMInst χM hκM hκmax hqM hν
    σ qQ hqQInst χQ hqQ hσ qRat hqRat0 hqRat aRat
  apply hresult
  · intro n hn
    have h := candidate_selected_peeled_endpoint_eq_four_convolution c L (1/2) r jStar
      hr hj take hkeep ξ marks g k big b₀ α β n
    simpa only [F,P,mass,marks,pool,γ,Int.natAbs_natCast,hchar,typeIIPhase_zero,mul_one] using h
  · have he := henergyL r jStar hr hj take hkeep ξ cut big g k hk hg b₀ hb₀
      lo hi κM ν qM χM hκM hκmax σ qQ χQ Y hY1 hYhi Z a 0 v
    exact he.1
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
open scoped ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_peeled_rough_source_fourier_precision
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c d γrough vMax ρ : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (A : ℝ) (Jprobe ell : ℕ) (Cb Tmod Sshift Cmod Sfreq Rmod W : ℝ),
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin Jprobe))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (k : ℕ),
      ell+(cut g).card = k+1 → g ∉ big → g.val ∈ candidateSmallPIndices c L →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
        (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (aM vM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      vM ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      ∀ (Y H Z a v : ℝ),
      Real.exp (d*L) ≤ Y → Real.log Y ≤ 6*L →
      4096*Real.exp (L^(1/5 : ℝ))*L ≤ H → H ≤ Real.exp ((d/2)*L) →
      0 < Z → |a| ≤ L^W → |v| ≤ L^W →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      let P := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α := fun n =>
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
          (χM (n : ZMod qM)*typeIIPhase ν n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      let F := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g k big b₀
        pool α β γ n.natAbs
      (∫ x in Set.Icc ((aRat : ℝ)/qRat-1/H) ((aRat : ℝ)/qRat+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F) x‖^2)
        ≤ Y*L^(-A) := by
  classical
  obtain ⟨J,hmain⟩ := exists_actual_rough_source_fourier_precision
    (q := 1/2) hZ hc (by norm_num) (by norm_num) hd hγ hv hρ
  refine ⟨J,?_⟩
  intro jStar hjStar A Jprobe ell Cb Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨E,henergy⟩ := exists_actual_rough_peeled_source_energy hc hγ Jprobe ell Cb
  obtain ⟨C,hC,hprecision⟩ := hmain jStar hjStar A E (ell+Jprobe)
    Tmod Sshift Cmod Sfreq Rmod W
  obtain ⟨S₀,hS₀,hbound⟩ := hprecision Cb
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,henergy,eventually_ge_atTop (1 : ℝ)] with L hsource henergy hL
  intro r hr hj take hkeep ξ cut big g k hk hgb hg b₀ hb₀
    lo hi aM vM ν qM hqMInst χM hvM hqM hν σ qQ hqQInst χQ hqQ hσ
    Y H Z a v hY hlog hwidth hHu hZpos ha hvPhase
    qRat hqRat0 hqRat aRat P mass marks pool α β γ F
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hY1 : 1 ≤ Y := (Real.one_le_exp (mul_nonneg hd.le hLp.le)).trans hY
  have hcard (j : candidatePIndices c L) : (cut j).card ≤ Jprobe := by
    simpa using (Finset.card_le_univ (cut j))
  have ht : ∀ j, Function.update marks g k j ≤ ell+Jprobe := by
    intro j
    by_cases h : j = g
    · subst j
      rw [Function.update_self]
      have hcg := hcard g
      omega
    · rw [Function.update_of_ne h]
      exact Nat.add_le_add_left (hcard j) ell
  have hc1 (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1]
    exact map_one _
  have hEs : (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^E :=
    (henergy r jStar hr hj take hkeep ξ cut big g k hk hgb b₀ hb₀
      lo hi S aM vM ν qM χM σ qQ χQ Y hY1 hlog Z a 0 v).1
  apply @hsource r hr hj take hkeep ξ (Function.update marks g k) marks big b₀
    (fun _ => 1) ht hb₀ (by intro n; simp) g.val hg Y H Z a v F
    hY hlog hwidth hHu hZpos ha hvPhase
    1 1 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 0 0 lo hi
    aM vM ν qM hqMInst χM hvM hqM hν σ qQ hqQInst χQ hqQ hσ
    qRat hqRat0 hqRat aRat
  · intro n hn
    have h := candidate_selected_peeled_endpoint_eq_four_convolution c L (1/2)
      r jStar hr hj take hkeep ξ marks g k big b₀ α β n
    simpa only [F,P,mass,marks,pool,γ,Int.natAbs_natCast,hc1,typeIIPhase_zero,mul_one] using h
  · exact hEs
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_occupied_source_cell_scale {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (J : ℕ) (K q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
        (∃ i : A, i.val.1.val ∈ candidateBigPIndices c L) →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (ζ : ℝ)
        (x : ∀ i : A, P i.val.1) (y : ∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
          physicalPhase ζ (∏ i, (x i).val) ≠ 0 →
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase ζ (∏ i, (y i).val) ≠ 0 →
      ∀ (k : ℤ), k ≠ 0 → |(k : ℝ)| ≤ L^K →
      ∀ Z : ℝ, 0 < Z →
        Real.exp (2*b*L) ≤ Z*((((∏ i, (x i).val)*(∏ i, (y i).val)) : ℕ) : ℝ)/2 →
        let HA := Real.exp (((d : ℝ)-1)*h)
        let HB := Real.exp (((e : ℝ)-1)*h)
        let Y := Z*(HA*HB)
        let Hlocal := |(k : ℝ)| *(HA*HB)/L^q
        Real.exp (b*L) ≤ Y ∧ 1 ≤ Y ∧ 1 ≤ Hlocal ∧
          4096*Real.exp (L^(1/5 : ℝ))*L ≤ Hlocal ∧
          Hlocal ≤ Real.exp ((b/2)*L) := by
  filter_upwards [eventually_candidate_big_cell_local_scale hc hb J K q hq,
    eventually_common_cell_exponential_lower (b := 2*b) (by positivity),
    eventually_ge_atTop (1 : ℝ)] with L hlocal hsize hL
  intro S hS P ell probes r t A B hA hAne hB hBne hAbig Q h hh hh1
    d e χ ψ ζ x y hx hy k hk hkK Z hZ hproduct
  have hwidth := hlocal S hS ell probes r t A B hA hAne hB hBne hAbig
    Q h hh hh1 d e χ ψ ζ ⟨x,hx⟩ ⟨y,hy⟩ k hk hkK
    (Real.exp (L^(1/5 : ℝ))) (le_refl _)
  have hposA : 0 < ∏ i : A, (x i).val := by
    apply Finset.prod_pos
    intro i _
    exact ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) i.val.1.val (x i).val).mp
      (x i).property).1.pos
  have hposB : 0 < ∏ i : B, (y i).val := by
    apply Finset.prod_pos
    intro i _
    exact ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) i.val.1.val (y i).val).mp
      (y i).property).1.pos
  have hcharA : primeProductCellCharacter (fun i : A => P i.val.1) h d χ x ≠ 0 := by
    intro hz
    exact hx (by rw [hz,map_zero,zero_mul])
  have hcharB : primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y ≠ 0 := by
    intro hz
    exact hy (by rw [hz,map_zero,zero_mul])
  have hcell := harmonic_cell_product_bounds hh hh1 hposA hposB
    (prime_cell_character_mem (fun i : A => P i.val.1) h d χ x hcharA)
    (prime_cell_character_mem (fun i : B => P i.val.1) h e ψ y hcharB)
  have hY := hsize Z (harmonicCellProductScale h d e)
    (((∏ i : A, (x i).val)*(∏ i : B, (y i).val) : ℕ) : ℝ)
    hZ hcell.2 hproduct
  have hbhalf : (2*b)/2 = b := by ring
  rw [hbhalf] at hY
  have hYone : 1 ≤ Z*harmonicCellProductScale h d e :=
    (Real.one_le_exp (mul_nonneg hb.le (zero_le_one.trans hL))).trans hY
  have hExp : 1 ≤ Real.exp (L^(1/5 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans hL) _)
  have hbase : 1 ≤ Real.exp (L^(1/5 : ℝ))*L := by
    simpa only [one_mul] using mul_le_mul hExp hL zero_le_one (Real.exp_nonneg _)
  have hHone : 1 ≤ |(k : ℝ)| *
      (Real.exp (((d : ℝ)-1)*h)*Real.exp (((e : ℝ)-1)*h))/L^q := by
    have hw := hwidth.1
    simp only [mul_assoc] at hw
    nlinarith only [hbase,hw]
  exact ⟨hY,hYone,hHone,by simpa only [mul_assoc] using hwidth.1,
    by simpa only [mul_assoc] using hwidth.2⟩
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_character_zero_of_no_phased_support
    {I : Type*} [Fintype I] (P : I → Finset ℕ) (Q : ℕ) (h : ℝ) (d : ℤ)
    (χ : BoundedPrimitiveCharacter Q) (ζ : ℝ)
    (hnone : ¬∃ x : (∀ i, P i),
      (starRingEnd ℂ) (primeProductCellCharacter P h d χ x) *
        physicalPhase ζ (∏ i, (x i).val) ≠ 0)
    (x : ∀ i, P i) :
    (starRingEnd ℂ) (primeProductCellCharacter P h d χ x) = 0 := by
  have hz : (starRingEnd ℂ) (primeProductCellCharacter P h d χ x) *
      physicalPhase ζ (∏ i, (x i).val) = 0 := by
    by_contra hne
    exact hnone ⟨x,hne⟩
  apply norm_eq_zero.mp
  have hn := congrArg (fun z : ℂ => ‖z‖) hz
  simpa only [norm_mul,physical_phase_norm,mul_one,norm_zero] using hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_cell_aux_sum_eq_zero_of_no_left
    {S : Finset ℕ} {J ell : ℕ} (P : S → Finset ℕ) (V : S → ℝ)
    (A B : Finset (RepeatedBigFlatIndex S J ell))
    (hU : ∀ (g : S) (j : Fin ell),
      (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex S J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ) (Q : ℕ) (h : ℝ) (d e : ℤ)
    (χ ψ : BoundedPrimitiveCharacter Q) (Y Z a b v : ℝ) (F₀ G₀ : ℤ → ℂ)
    (hnone : ¬∃ x : (∀ i : A, P i.val.1),
      (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
        physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
            (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
            (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
        physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
        harmonicCellPairing Y Z a b (2*Real.pi*v)
          (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀) = 0 := by
  apply sum_eq_zero
  intro aux _
  have hz := cell_character_zero_of_no_phased_support
    (fun i : A => P i.val.1) Q h d χ (-(a+b+2*Real.pi*v)) hnone
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
  simp only [hz,zero_mul,mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_cell_aux_sum_eq_zero_of_no_right
    {S : Finset ℕ} {J ell : ℕ} (P : S → Finset ℕ) (V : S → ℝ)
    (A B : Finset (RepeatedBigFlatIndex S J ell))
    (hU : ∀ (g : S) (j : Fin ell),
      (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex S J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ) (Q : ℕ) (h : ℝ) (d e : ℤ)
    (χ ψ : BoundedPrimitiveCharacter Q) (Y Z a b v : ℝ) (F₀ G₀ : ℤ → ℂ)
    (hnone : ¬∃ x : (∀ i : B, P i.val.1),
      (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ x) *
        physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
            (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
            (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
        physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
        harmonicCellPairing Y Z a b (2*Real.pi*v)
          (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀) = 0 := by
  apply sum_eq_zero
  intro aux _
  have hz := cell_character_zero_of_no_phased_support
    (fun i : B => P i.val.1) Q h e ψ (-(a+b+2*Real.pi*v)) hnone
    (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
  simp only [hz,zero_mul,mul_zero]
end Bounty
open Finset Filter MeasureTheory
open scoped ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_cell_local_energy_decay
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c dSource : ℝ}
    (hc : 0 < c) (hdSource : 0 < dSource) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (D : ℝ) (Jprobe ell : ℕ) (Cb K Tmod Sshift Cmod Sfreq W : ℝ), 0 ≤ K →
    ∃ q : ℝ, 0 ≤ q ∧ ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin Jprobe))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (kPeel : ℕ),
      ell+(cut g).card = kPeel+1 → g ∉ big → g.val ∈ candidateSmallPIndices c L →
      ∀ (b₀ b₁ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
        (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) → (∀ l, ‖b₁ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (κM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM]
        (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod →
      |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P₀ := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P₀ j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      let F₀ := fun n : ℤ => selectedPeeledEndpoint P₀ (1/2) mass marks g kPeel big b₀
        pool α₀ β γ n.natAbs
      let G₀ := fun n : ℤ => selectedPeeledEndpoint P₀ (1/2) mass marks g kPeel big b₁
        pool α₁ β γ n.natAbs
      ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      let P := fun j : groups => candidatePBand (c*L) j.val
      let V := fun j : groups => ∑ p ∈ P j, 1/(p : ℝ)
      ∀ (probes : groups → Finset (Fin Jprobe)) (r t : Finset groups)
        (A B : Finset (RepeatedBigFlatIndex groups Jprobe ell)),
      A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
      B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      (∃ i : A, i.val.1.val ∈ candidateBigPIndices c L) →
      ∀ (hU : ∀ j (i : Fin ell),
          (⟨j, Sum.inr i⟩ : RepeatedBigFlatIndex groups Jprobe ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^K →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (a b v Z : ℝ),
      0 < Z → |a| ≤ L^W → |2*Real.pi*v| ≤ L^W →
      let HA := Real.exp (((d : ℝ)-1)*h)
      let HB := Real.exp (((e : ℝ)-1)*h)
      let Y := Z*(HA*HB)
      Real.log Y ≤ 6*L →
      (∀ (x : ∀ i : A, P i.val.1) (y : ∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0 →
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0 →
        Real.exp (2*dSource*L) ≤
          Z*((((∏ i, (x i).val)*(∏ i, (y i).val)) : ℕ) : ℝ)/2) →
      ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
            (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
          physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀‖
        ≤ Y*L^(-D) := by
  classical
  obtain ⟨J,hsource⟩ := exists_actual_peeled_prime_source_fourier_precision hZ hc hdSource
  refine ⟨J,?_⟩
  intro jStar hjStar D Jprobe ell Cb K Tmod Sshift Cmod Sfreq W hK
  obtain ⟨E,henergy⟩ := exists_actual_prime_peeled_source_energy hc Jprobe ell Cb
  obtain ⟨q,hq,hcell⟩ := exists_candidate_cell_local_energy_decay hc Jprobe D E K hK
  obtain ⟨S₀,hS₀,hfourier⟩ := hsource jStar hjStar
    ((2*D+E+2)+2*q+K+1) Jprobe ell Cb Tmod Sshift Cmod Sfreq (K+q) W
  refine ⟨q,hq,S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [henergy S (hS₀.trans hS),hfourier S hS,hcell,
    eventually_actual_occupied_source_cell_scale hc hdSource Jprobe K q hq,
    eventually_ge_atTop (1 : ℝ)] with L he hf hcell hscale hL
  intro rQ hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb hgSmall b₀ b₁ hb₀ hb₁
    lo hi κM ν₀ ν₁ qM hqMInst χM hκM hκmax hqM hν₀ hν₁
    σ qQ hqQInst χQ hqQ hσ P₀ mass marks pool α₀ α₁ β γ F₀ G₀
    groups hgroups P V probes r t A B hA hAne hB hBne hAbig hU hAB k hk hkB
    Q h hh hh1 d e χ ψ a b v Z hZpos ha hv HA HB Y hlog hproduct
  have hYpos : 0 < Y := mul_pos hZpos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hnonneg : 0 ≤ Y*L^(-D) := mul_nonneg hYpos.le
    (Real.rpow_nonneg (zero_le_one.trans hL) _)
  by_cases hx : ∃ x : (∀ i : A, P i.val.1),
      (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
        physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0
  · by_cases hy : ∃ y : (∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0
    · obtain ⟨x,hx0⟩ := hx
      obtain ⟨y,hy0⟩ := hy
      have hkAbs : |(k : ℝ)| ≤ L^K := by
        simpa only [Nat.cast_natAbs,Int.cast_abs] using hkB
      have hs := hscale groups hgroups ell probes r t A B hA hAne hB hBne hAbig
        Q h hh hh1 d e χ ψ (-(a+b+2*Real.pi*v)) x y hx0 hy0 k hk hkAbs
        Z hZpos (hproduct x y hx0 hy0)
      have he₀ := he rQ jStar hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb b₀ hb₀
        lo hi κM ν₀ qM χM hκM hκmax σ qQ χQ Y hs.2.1 hlog Z a b (2*Real.pi*v)
      have he₁ := he rQ jStar hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb b₁ hb₁
        lo hi κM ν₁ qM χM hκM hκmax σ qQ χQ Y hs.2.1 hlog Z a b (2*Real.pi*v)
      apply hcell groups hgroups ell probes r t A B hA hAne hB hBne hU hAB
        k hk hkB Q h hh hh1 d e χ ψ a b v Y Z F₀ G₀ hYpos he₀.1 he₁.2
      intro _ _ qRat hqRat0 hqRat aRat
      exact @hf rQ hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb hgSmall b₀ hb₀
        lo hi κM ν₀ qM hqMInst χM hκM hκmax hqM hν₀
        σ qQ hqQInst χQ hqQ hσ Y (|(k : ℝ)| *(HA*HB)/L^q) Z a (2*Real.pi*v)
        hs.1 hlog hs.2.2.2.1 hs.2.2.2.2 hZpos ha hv qRat hqRat0 hqRat aRat
    · rw [candidate_cell_aux_sum_eq_zero_of_no_right P V A B hU hAB k Q h d e χ ψ Y Z a b v F₀ G₀ hy, norm_zero]
      exact hnonneg
  · rw [candidate_cell_aux_sum_eq_zero_of_no_left P V A B hU hAB k Q h d e χ ψ Y Z a b v F₀ G₀ hx, norm_zero]
    exact hnonneg
end Bounty.WeakZeroFree
open Finset Filter MeasureTheory
open scoped ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_cell_local_energy_decay
    (hZ : PrimitiveZeroFreeRightOf (23 / 24)) {c dSource γrough vMax ρ : ℝ}
    (hc : 0 < c) (hdSource : 0 < dSource)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ (D : ℝ) (Jprobe ell : ℕ) (Cb K Tmod Sshift Cmod Sfreq W : ℝ), 0 ≤ K →
    ∃ q : ℝ, 0 ≤ q ∧ ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (cut : candidatePIndices c L → Finset (Fin Jprobe))
        (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (kPeel : ℕ),
      ell+(cut g).card = kPeel+1 → g ∉ big → g.val ∈ candidateSmallPIndices c L →
      ∀ (b₀ b₁ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
        (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) → (∀ l, ‖b₁ l‖ ≤ L^Cb) →
      ∀ (lo hi : ℕ) (aM vM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM]
        (χM : DirichletCharacter ℂ qM),
      vM ≤ vMax → (qM : ℝ) ≤ L^Cmod →
      |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P₀ := fun j : candidatePIndices c L => candidatePBand (c*L) j.val
      let mass := fun j : candidatePIndices c L => ∑ p ∈ P₀ j, 1/(p : ℝ)
      let marks := fun j : candidatePIndices c L => ell+(cut j).card
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then
        typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      let F₀ := fun n : ℤ => selectedPeeledEndpoint P₀ (1/2) mass marks g kPeel big b₀
        pool α₀ β γ n.natAbs
      let G₀ := fun n : ℤ => selectedPeeledEndpoint P₀ (1/2) mass marks g kPeel big b₁
        pool α₁ β γ n.natAbs
      ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      let P := fun j : groups => candidatePBand (c*L) j.val
      let V := fun j : groups => ∑ p ∈ P j, 1/(p : ℝ)
      ∀ (probes : groups → Finset (Fin Jprobe)) (r t : Finset groups)
        (A B : Finset (RepeatedBigFlatIndex groups Jprobe ell)),
      A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
      B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      (∃ i : A, i.val.1.val ∈ candidateBigPIndices c L) →
      ∀ (hU : ∀ j (i : Fin ell),
          (⟨j, Sum.inr i⟩ : RepeatedBigFlatIndex groups Jprobe ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L^K →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (a b v Z : ℝ),
      0 < Z → |a| ≤ L^W → |2*Real.pi*v| ≤ L^W →
      let HA := Real.exp (((d : ℝ)-1)*h)
      let HB := Real.exp (((e : ℝ)-1)*h)
      let Y := Z*(HA*HB)
      Real.log Y ≤ 6*L →
      (∀ (x : ∀ i : A, P i.val.1) (y : ∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0 →
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0 →
        Real.exp (2*dSource*L) ≤
          Z*((((∏ i, (x i).val)*(∏ i, (y i).val)) : ℕ) : ℝ)/2) →
      ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
          ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
            (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
              (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
          physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F₀ G₀‖
        ≤ Y*L^(-D) := by
  classical
  obtain ⟨J,hsource⟩ := exists_actual_peeled_rough_source_fourier_precision hZ hc hdSource hγ hv hρ
  refine ⟨J,?_⟩
  intro jStar hjStar D Jprobe ell Cb K Tmod Sshift Cmod Sfreq W hK
  obtain ⟨E,henergy⟩ := exists_actual_rough_peeled_source_energy hc hγ Jprobe ell Cb
  obtain ⟨q,hq,hcell⟩ := exists_candidate_cell_local_energy_decay hc Jprobe D E K hK
  obtain ⟨S₀,hS₀,hfourier⟩ := hsource jStar hjStar
    ((2*D+E+2)+2*q+K+1) Jprobe ell Cb Tmod Sshift Cmod Sfreq (K+q) W
  refine ⟨q,hq,S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [henergy,hfourier S hS,hcell,
    eventually_actual_occupied_source_cell_scale hc hdSource Jprobe K q hq,
    eventually_ge_atTop (1 : ℝ)] with L he hf hcell hscale hL
  intro rQ hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb hgSmall b₀ b₁ hb₀ hb₁
    lo hi aM vM ν₀ ν₁ qM hqMInst χM hvM hqM hν₀ hν₁
    σ qQ hqQInst χQ hqQ hσ P₀ mass marks pool α₀ α₁ β γ F₀ G₀
    groups hgroups P V probes r t A B hA hAne hB hBne hAbig hU hAB k hk hkB
    Q h hh hh1 d e χ ψ a b v Z hZpos ha hv HA HB Y hlog hproduct
  have hYpos : 0 < Y := mul_pos hZpos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hnonneg : 0 ≤ Y*L^(-D) := mul_nonneg hYpos.le
    (Real.rpow_nonneg (zero_le_one.trans hL) _)
  by_cases hx : ∃ x : (∀ i : A, P i.val.1),
      (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
        physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0
  · by_cases hy : ∃ y : (∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0
    · obtain ⟨x,hx0⟩ := hx
      obtain ⟨y,hy0⟩ := hy
      have hkAbs : |(k : ℝ)| ≤ L^K := by
        simpa only [Nat.cast_natAbs,Int.cast_abs] using hkB
      have hs := hscale groups hgroups ell probes r t A B hA hAne hB hBne hAbig
        Q h hh hh1 d e χ ψ (-(a+b+2*Real.pi*v)) x y hx0 hy0 k hk hkAbs
        Z hZpos (hproduct x y hx0 hy0)
      have he₀ := he rQ jStar hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb b₀ hb₀
        lo hi S aM vM ν₀ qM χM σ qQ χQ Y hs.2.1 hlog Z a b (2*Real.pi*v)
      have he₁ := he rQ jStar hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb b₁ hb₁
        lo hi S aM vM ν₁ qM χM σ qQ χQ Y hs.2.1 hlog Z a b (2*Real.pi*v)
      apply hcell groups hgroups ell probes r t A B hA hAne hB hBne hU hAB
        k hk hkB Q h hh hh1 d e χ ψ a b v Y Z F₀ G₀ hYpos he₀.1 he₁.2
      intro _ _ qRat hqRat0 hqRat aRat
      exact @hf rQ hrQ hj take hkeep ξ cut big g kPeel hkPeel hgb hgSmall b₀ hb₀
        lo hi aM vM ν₀ qM hqMInst χM hvM hqM hν₀
        σ qQ hqQInst χQ hqQ hσ Y (|(k : ℝ)| *(HA*HB)/L^q) Z a (2*Real.pi*v)
        hs.1 hlog hs.2.2.2.1 hs.2.2.2.2 hZpos ha hv qRat hqRat0 hqRat aRat
    · rw [candidate_cell_aux_sum_eq_zero_of_no_right P V A B hU hAB k Q h d e χ ψ Y Z a b v F₀ G₀ hy, norm_zero]
      exact hnonneg
  · rw [candidate_cell_aux_sum_eq_zero_of_no_left P V A B hU hAB k Q h d e χ ψ Y Z a b v F₀ G₀ hx, norm_zero]
    exact hnonneg
end Bounty.WeakZeroFree
end
section
open scoped Topology BigOperators Classical
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeCellAuxCoeff
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (e : ℤ) (ψ : BoundedPrimitiveCharacter Q)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) : ℂ :=
  (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
    star (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
    star (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cell_aux_mass
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (e : ℤ) (ψ : BoundedPrimitiveCharacter Q)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g) :
    (∑ aux, ‖physicalPrimeCellAuxCoeff P V A B hU hAB h d χ e ψ aux‖) ≤ 1 := by
  calc
    _ ≤ ∑ aux, physicalAuxMass V (repeatedBigAuxCut A B) aux := by
      apply sum_le_sum
      intro aux _
      have hm := physical_aux_mass_nonneg V (repeatedBigAuxCut A B) (fun g => (hV g).le) aux
      have ha := prime_product_cell_character_norm (fun i : A => P i.val.1) h d χ
        (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
      have hb := prime_product_cell_character_norm (fun i : B => P i.val.1) h e ψ
        (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
      simp only [physicalPrimeCellAuxCoeff, norm_mul, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hm]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ha hm) hb (norm_nonneg _)
        (mul_nonneg hm zero_le_one)).trans_eq (by ring)
    _ = 1 := physical_aux_mass_sum V (repeatedBigAuxCut A B) hV hMass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cell_aux_scale
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q) (e : ℤ) (ψ : BoundedPrimitiveCharacter Q)
    (hP : ∀ g, ∀ p ∈ P g, 0 < p)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B))
    (hc : physicalPrimeCellAuxCoeff P V A B hU hAB h d χ e ψ aux ≠ 0) :
    harmonicCellProductScale h d e ≤ (physicalFreeFactor (repeatedBigAuxCut A B) aux : ℝ) ∧
    (physicalFreeFactor (repeatedBigAuxCut A B) aux : ℝ) ≤
      Real.exp 2*harmonicCellProductScale h d e := by
  have hca : primeProductCellCharacter (fun i : A => P i.val.1) h d χ
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 ≠ 0 := by
    intro hz
    exact hc (by simp only [physicalPrimeCellAuxCoeff, hz, star_zero, mul_zero, zero_mul])
  have hcb : primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 ≠ 0 := by
    intro hz
    exact hc (by simp only [physicalPrimeCellAuxCoeff, hz, star_zero, mul_zero])
  have hpA : 0 < ∏ i : A, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).1 i).val :=
    prod_pos (fun i _ => hP i.val.1 _ ((repeatedBigAuxSplitEquiv P A B hU hAB aux).1 i).property)
  have hpB : 0 < ∏ i : B, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).2 i).val :=
    prod_pos (fun i _ => hP i.val.1 _ ((repeatedBigAuxSplitEquiv P A B hU hAB aux).2 i).property)
  have heq : physicalFreeFactor (repeatedBigAuxCut A B) aux =
      (∏ i : A, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).1 i).val) *
      (∏ i : B, ((repeatedBigAuxSplitEquiv P A B hU hAB aux).2 i).val) := by
    have he := repeatedBigAuxSplitEquiv_symm_label_prod P A B hU hAB
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
    simpa only [physicalFreeFactor, Prod.eta, Equiv.symm_apply_apply] using he
  rw [heq]
  have hs := harmonic_cell_product_bounds hh hh1 hpA hpB
    (prime_cell_character_mem _ h d χ _ hca) (prime_cell_character_mem _ h e ψ _ hcb)
  exact ⟨hs.1.le, hs.2⟩
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeCellHarmonicFamily
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (e : ℤ) (ψ : BoundedPrimitiveCharacter Q) (a b Z : ℝ) (k : ℤ) (F G : ℤ → ℂ) : ℂ :=
  ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
    physicalPrimeCellAuxCoeff P V A B hU hAB h d χ e ψ aux *
      (physicalPhase (-(a+b)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
        ∑ n ∈ harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigAuxCut A B) aux),
          ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℝ))) : ℂ)/(n : ℂ))*
            physicalPhase a n.natAbs*
            physicalPhase b (n+k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)).natAbs*
            star (F n)*G (n+k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)))
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cell_family_perturbation
    {Gt : Type*} [Fintype Gt] [DecidableEq Gt] {J ell : ℕ}
    (P : Gt → Finset ℕ) (V : Gt → ℝ)
    (A B : Finset (RepeatedBigFlatIndex Gt J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex Gt J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
    (e : ℤ) (ψ : BoundedPrimitiveCharacter Q) (a b Z : ℝ) (k : ℤ) (F G F' G' : ℤ → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      let m := physicalFreeFactor (P := P) (repeatedBigAuxCut A B) aux
      ‖(∑ n ∈ harmonicPositiveSupport Z k m,
          (physicalPhasedHarmonicCutoff a b Z k m n/(n : ℂ))*star (F n)*G (n+k*(m : ℤ))) -
        (∑ n ∈ harmonicPositiveSupport Z k m,
          (physicalPhasedHarmonicCutoff a b Z k m n/(n : ℂ))*star (F' n)*G' (n+k*(m : ℤ)))‖ ≤ ε) :
    ‖physicalPrimeCellHarmonicFamily P V A B hU hAB h d χ e ψ a b Z k F G -
      physicalPrimeCellHarmonicFamily P V A B hU hAB h d χ e ψ a b Z k F' G'‖ ≤ ε := by
  let c := physicalPrimeCellAuxCoeff P V A B hU hAB h d χ e ψ
  let m := physicalFreeFactor (P := P) (repeatedBigAuxCut A B)
  have hsum (F G : ℤ → ℂ) : physicalPrimeCellHarmonicFamily P V A B hU hAB h d χ e ψ a b Z k F G =
      ∑ aux, c aux*physicalPhase (-(a+b)) (m aux) *
        ∑ n ∈ harmonicPositiveSupport Z k (m aux),
          (physicalPhasedHarmonicCutoff a b Z k (m aux) n/(n : ℂ))*star (F n)*G (n+k*(m aux : ℤ)) := by
    unfold physicalPrimeCellHarmonicFamily
    apply sum_congr rfl
    intro aux _
    dsimp only [c, m]
    simp only [mul_assoc]
    congr 1
    congr 1
    apply sum_congr rfl
    intro n _
    dsimp only [physicalPhasedHarmonicCutoff, m]
    ring
  rw [hsum F G, hsum F' G', ← sum_sub_distrib]
  calc
    _ ≤ ∑ aux, ‖c aux*physicalPhase (-(a+b)) (m aux) *
        (∑ n ∈ harmonicPositiveSupport Z k (m aux),
          (physicalPhasedHarmonicCutoff a b Z k (m aux) n/(n : ℂ))*star (F n)*G (n+k*(m aux : ℤ))) -
      c aux*physicalPhase (-(a+b)) (m aux) *
        (∑ n ∈ harmonicPositiveSupport Z k (m aux),
          (physicalPhasedHarmonicCutoff a b Z k (m aux) n/(n : ℂ))*star (F' n)*G' (n+k*(m aux : ℤ)))‖ := norm_sum_le _ _
    _ ≤ ∑ aux, ‖c aux‖*ε := by
      apply sum_le_sum
      intro aux _
      rw [← mul_sub, norm_mul, norm_mul, physical_phase_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (herr aux) (norm_nonneg _)
    _ = (∑ aux, ‖c aux‖)*ε := (sum_mul ..).symm
    _ ≤ 1*ε := mul_le_mul_of_nonneg_right
      (physical_prime_cell_aux_mass P V A B hU hAB h d χ e ψ hV hMass) hε
    _ = ε := one_mul _
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_aux_cell_peel {c bWindow Kdet : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) (hK : 0 ≤ Kdet) (J ell : ℕ) (Ce D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (A B : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell))
        (hU : ∀ g (j : Fin ell),
          (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex (candidatePIndices c L) J ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (d : ℤ) (χ : BoundedPrimitiveCharacter Q)
        (e : ℤ) (ψ : BoundedPrimitiveCharacter Q),
      let cut := repeatedBigAuxCut A B
      let marks := fun g => ell+(cut g).card
      ∀ (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (κ : ℕ),
      marks g = κ+1 → g ∉ big → (∀ j, 0 < mass j) →
      ∀ (b₀ b₁ : GroupMarkedLists (fun j : big => P j.val) (fun j : big => marks j.val) → ℂ),
      (∀ u, ‖b₀ u‖ ≤ 1) → (∀ u, ‖b₁ u‖ ≤ 1) →
      ∀ (pool : Finset ℕ), (∀ j, P j ⊆ pool) →
      ∀ (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → α₁ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₁ n = 0) →
      (∀ n, ‖α₀ n‖ ≤ L^Ce) → (∀ n, ‖β₀ n‖ ≤ L^Ce) → (∀ n, ‖γ₀ n‖ ≤ L^Ce) →
      (∀ n, ‖α₁ n‖ ≤ L^Ce) → (∀ n, ‖β₁ n‖ ≤ L^Ce) → (∀ n, ‖γ₁ n‖ ≤ L^Ce) →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ,
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let F := fun n : ℤ => selectedMarkedEndpoint P (1/2) mass marks big b₀ pool α₀ β₀ γ₀ n.natAbs
      let G := fun n : ℤ => selectedMarkedEndpoint P (1/2) mass marks big b₁ pool α₁ β₁ γ₁ n.natAbs
      let F' := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g κ big b₀ pool α₀ β₀ γ₀ n.natAbs
      let G' := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g κ big b₁ pool α₁ β₁ γ₁ n.natAbs
      ‖physicalPrimeCellHarmonicFamily P mass A B hU hAB h d χ e ψ a b Z k F G -
        physicalPrimeCellHarmonicFamily P mass A B hU hAB h d χ e ψ a b Z k F' G'‖ ≤ L^(-D) := by
  filter_upwards [eventually_candidate_selected_harmonic_peel_decay hc hb hK J ell 0 Ce D,
    eventually_gt_atTop (0 : ℝ)] with L hpeel hL
  intro P mass A B hU hAB Q h d χ e ψ cut marks big g κ hκ hg hmass b₀ b₁ hb₀ hb₁
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b Z F G F' G'
  apply physical_prime_cell_family_perturbation P mass A B hU hAB h d χ e ψ a b Z k F G F' G'
    hmass (fun _ => rfl) (Real.rpow_pos_of_pos hL _).le
  intro aux
  exact hpeel (candidatePIndices c L) (subset_refl _) cut aux big g κ hκ hg b₀ b₁
    (by simpa only [Real.rpow_zero] using hb₀) (by simpa only [Real.rpow_zero] using hb₁)
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj
    (physicalPhasedHarmonicCutoff a b Z k (physicalFreeFactor cut aux))
    (fun n _ => physical_phased_harmonic_cutoff_bound a b Z k (physicalFreeFactor cut aux) n)
end Bounty
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_family_truncation {ι : Type*} {Z H : ℝ}
    (hZ : 0 < Z) (hH : 0 < H) (I : Finset ι) (c : ι → ℂ) (d : ι → ℕ)
    (hscale : ∀ i ∈ I, c i ≠ 0 → H ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ Real.exp 2*H)
    {k : ℤ} (hk : |(k : ℝ)| ≤ Z/4) (a b : ℝ) (F G : ℤ → ℂ) (R : ℝ) :
    ‖(∑ i ∈ I, c i * (physicalPhase (-(a+b)) (d i) *
      ∑ n ∈ harmonicPositiveSupport Z k (d i),
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d i : ℝ))) : ℂ)/(n : ℂ))*
          physicalPhase a n.natAbs*physicalPhase b (n+k*(d i : ℤ)).natAbs*
          star (F n)*G (n+k*(d i : ℤ)))) -
      ((Z*H : ℝ) : ℂ)⁻¹ * ∫ v in {v : ℝ | ‖v‖ ≤ R}, harmonicLogFourier v *
        ∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
          harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G‖ ≤
      (∫ v in {v : ℝ | R < ‖v‖}, ‖harmonicLogFourier v‖) *
        ∑ i ∈ I, ‖c i‖ * ∑ n ∈ harmonicCommonSupport (Z*H),
          ‖harmonicCellCoefficient (Z*H) a b (d i) (k*(d i : ℤ)) F G n‖ := by
  let mass := fun i => ∑ n ∈ harmonicCommonSupport (Z*H),
    ‖harmonicCellCoefficient (Z*H) a b (d i) (k*(d i : ℤ)) F G n‖
  have hY : 0 < Z*H := mul_pos hZ hH
  have hn (v : ℝ) :
      ‖((Z*H : ℝ) : ℂ)⁻¹ * (harmonicLogFourier v *
        ∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
          harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G)‖ ≤
        ‖harmonicLogFourier v‖ * ∑ i ∈ I, ‖c i‖*mass i := by
    rw [mul_sum, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc, zero_mul, mul_zero, norm_zero, le_refl]
    · have hd : d i ≠ 0 := by
        have hpos : (0 : ℝ) < d i := hH.trans_le (hscale i hi hc).1
        exact_mod_cast hpos.ne'
      calc
        _ = ‖c i‖ * ‖((Z*H : ℝ) : ℂ)⁻¹ *
            (harmonicLogFourier v*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
              harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G)‖ := by
          rw [← norm_mul]
          congr 1
          ring
        _ ≤ ‖c i‖ * (‖harmonicLogFourier v‖ * mass i) :=
          mul_le_mul_of_nonneg_left
            (harmonic_cell_normalized_integrand_norm hY hZ.ne' hd a b
              (k*(d i : ℤ)) F G v) (norm_nonneg _)
        _ = _ := by ring
  have hs : MeasurableSet {v : ℝ | ‖v‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : {v : ℝ | ‖v‖ ≤ R}ᶜ = {v : ℝ | R < ‖v‖} := by ext v; simp
  rw [harmonic_cell_family_sum_eq_mellin hZ hH I c d hscale hk a b F G,
    ← integral_const_mul, ← integral_const_mul,
    ← setIntegral_compl hs
      ((harmonic_cell_family_integrable hZ hH I c d hscale a b k F G).const_mul _), heq]
  calc
    _ ≤ ∫ v in {v : ℝ | R < ‖v‖},
        ‖harmonicLogFourier v‖ * ∑ i ∈ I, ‖c i‖*mass i :=
      norm_integral_le_of_norm_le
        ((harmonic_log_fourier_integrable.norm.mul_const _).integrableOn)
        (Filter.Eventually.of_forall hn)
    _ = _ := integral_mul_const _ _
end Bounty
open Finset MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_cell_family_decay {r : ℝ} (hr : 0 < r) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {ι : Type*} (Z H : ℝ) (I : Finset ι)
      (c : ι → ℂ) (d : ι → ℕ) (k : ℤ) (a b : ℝ) (F G : ℤ → ℂ),
      0 < Z → 0 < H →
      (∀ i ∈ I, c i ≠ 0 → H ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ Real.exp 2*H) →
      |(k : ℝ)| ≤ Z/4 →
      (∑ i ∈ I, ‖c i‖ * ∑ n ∈ harmonicCommonSupport (Z*H),
        ‖harmonicCellCoefficient (Z*H) a b (d i) (k*(d i : ℤ)) F G n‖) ≤ L^C →
      (∀ v : ℝ, ‖v‖ ≤ L^r →
        ‖∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
          harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G‖ ≤
            (Z*H)*L^(-(D+2))) →
      ‖∑ i ∈ I, c i * (physicalPhase (-(a+b)) (d i) *
        ∑ n ∈ harmonicPositiveSupport Z k (d i),
          ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d i : ℝ))) : ℂ)/(n : ℂ))*
            physicalPhase a n.natAbs*physicalPhase b (n+k*(d i : ℤ)).natAbs*
            star (F n)*G (n+k*(d i : ℤ)))‖ ≤ L^(-D) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_harmonic_mellin_tail_power hr C (D+1),
    eventually_harmonic_central_integral_decay (D+1)] with L hL ht hc
  intro ι Z H I c d k a b F G hZ hH hscale hk hmass hcentral
  let S := ∑ i ∈ I, c i * (physicalPhase (-(a+b)) (d i) *
    ∑ n ∈ harmonicPositiveSupport Z k (d i),
      ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d i : ℝ))) : ℂ)/(n : ℂ))*
        physicalPhase a n.natAbs*physicalPhase b (n+k*(d i : ℤ)).natAbs*
        star (F n)*G (n+k*(d i : ℤ)))
  let A := fun v : ℝ => ∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
    harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G
  let T := ((Z*H : ℝ) : ℂ)⁻¹ *
    ∫ v in {v : ℝ | ‖v‖ ≤ L^r}, harmonicLogFourier v*A v
  have htail : ‖S-T‖ ≤ L^(-(D+1)) :=
    (harmonic_cell_family_truncation hZ hH I c d hscale hk a b F G (L^r)).trans
      (ht _ (by positivity) hmass)
  have hcent : ‖T‖ ≤ L^(-(D+1)) := by
    apply hc (Z*H) (L^r) A (mul_pos hZ hH)
    intro v hv
    simpa only [show D+1+1 = D+2 by ring] using hcentral v hv
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  change ‖S‖ ≤ _
  calc
    ‖S‖ = ‖(S-T)+T‖ := by congr 1; ring
    _ ≤ ‖S-T‖+‖T‖ := norm_add_le _ _
    _ ≤ L^(-(D+1))+L^(-(D+1)) := add_le_add htail hcent
    _ ≤ L*L^(-(D+1)) := by nlinarith [Real.rpow_pos_of_pos hL0 (-(D+1))]
    _ = L^(-D) := by
      calc
        _ = L^(1 : ℝ)*L^(-(D+1)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
end Bounty
open Finset Real
namespace Bounty
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_retained_harmonic_families_close
    {Gt : Type*} [Fintype Gt] [DecidableEq Gt] {J ell : ℕ}
    (P : Gt → Finset ℕ) (V : Gt → ℝ)
    (A B' : Finset (RepeatedBigFlatIndex Gt J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex Gt J ell) ∉ A ∪ B')
    (hAB : Disjoint A B') {Q : ℕ} {L B C R D : ℝ}
    (hL : 3 ≤ L) (hB : 0 ≤ B) (hQ : (Q : ℝ) ≤ L^R)
    (hPA : ∀ x : (∀ i : A, P i.val.1),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L)
    (hPB : ∀ x : (∀ i : B', P i.val.1),
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L)
    (a b Z : ℝ) (k : ℤ)
    (F G F' G' : ℤ → BoundedPrimitiveCharacter Q → ℤ → ℂ) :
    let h := L^(-B)
    let kept := fun U : Finset (RepeatedBigFlatIndex Gt J ell) =>
      primeProductRetainedCells (fun i : U => P i.val.1) (fun i => V i.val.1) h (L^(-C))
    let mA := fun d => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1)
      (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ)
    let mB := fun e => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : B' => P i.val.1)
      (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)
    (∀ d ∈ kept A, ∀ χ, ∀ e ∈ kept B', ∀ ψ,
      ‖physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F e ψ) (G d χ) -
        physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F' e ψ) (G' d χ)‖ ≤
          L^(-(D+2*(B+C+2*R+2)))) →
    ‖(∑ d ∈ kept A, ∑ χ : BoundedPrimitiveCharacter Q, ∑ e ∈ kept B', ∑ ψ : BoundedPrimitiveCharacter Q,
        mA d*mB e*physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F e ψ) (G d χ)) -
      (∑ d ∈ kept A, ∑ χ : BoundedPrimitiveCharacter Q, ∑ e ∈ kept B', ∑ ψ : BoundedPrimitiveCharacter Q,
        mA d*mB e*physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F' e ψ) (G' d χ))‖ ≤ L^(-D) := by
  intro h kept mA mB herr
  have he := prime_retained_pair_cell_decay
    (fun i : A => P i.val.1) (fun i => V i.val.1)
    (fun i : B' => P i.val.1) (fun i => V i.val.1) hL hB hQ zero_le_one hPA hPB
    (fun d χ e ψ => physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F e ψ) (G d χ) -
      physicalPrimeCellHarmonicFamily P V A B' hU hAB h d χ e ψ a b Z k (F' e ψ) (G' d χ))
    (fun d hd χ e he ψ => by simpa only [one_mul] using herr d hd χ e he ψ)
  simpa only [mul_sub, sum_sub_distrib, one_mul] using he
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_harmonic_lift {G ι : Type*} [Fintype G]
    (P : G → Finset ℕ) (marks : G → ℕ) (cells : Finset ι)
    (f g : ι → GroupMarkedLists P marks → ℂ) (coeff : ι → ℂ)
    (W : ℕ → ℝ) (K : ℕ → ℕ → ℂ)
    (hK : ∀ w z, K w z = ∑ i ∈ cells,
      coeff i * (((W w : ℂ)*groupMarkedAverage P marks (w : ℤ) (f i)) *
        ((W z : ℂ)*groupMarkedAverage P marks (z : ℤ) (g i))))
    (T : Finset ℤ) (w z : ℤ → ℕ) (θ : ℤ → ℂ) (F H : ℕ → ℂ)
    (a b : ℝ) (C : ℂ) :
    (∑ n ∈ T, θ n*star (F (w n))*H (z n)*
      (C*physicalPhase a (w n)*physicalPhase b (z n)*K (w n) (z n))) =
      C*∑ i ∈ cells, coeff i*∑ n ∈ T, θ n*
        star (physicalPhase (-a) (w n)*
          ((W (w n) : ℂ)*groupMarkedAverage P marks (w n : ℤ)
            (fun u => star (f i u))*F (w n)))*
        (physicalPhase b (z n)*
          ((W (z n) : ℂ)*groupMarkedAverage P marks (z n : ℤ) (g i)*H (z n))) := by
  simp_rw [hK]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro n hn
  have hp := selected_marked_phased_pair P marks (f i) (g i) (w n) (z n)
    (W (w n)) (W (z n)) a b (C*coeff i) (θ n) (F (w n)) (H (z n))
    ((C*coeff i)*physicalPhase a (w n)*physicalPhase b (z n)*
      ((W (w n) : ℂ)*groupMarkedAverage P marks (w n : ℤ) (f i))*
      ((W (z n) : ℂ)*groupMarkedAverage P marks (z n : ℤ) (g i))) rfl
  convert hp using 1 <;> ring
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_cells_harmonic
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (S : Finset G) (hA : ∀ i ∈ A, i.1 ∈ S) (hB : ∀ i ∈ B, i.1 ∈ S)
    (q : ℝ) (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B))
    (T : Finset ℤ) (w z : ℤ → ℕ) (θ : ℤ → ℂ) (F H : ℕ → ℂ)
    (a b : ℝ) (C : ℂ) :
    let marks := fun g => ell + (repeatedBigAuxCut A B g).card
    let W := fun n : ℕ => markedDivisorWeight univ P q V marks n
    let cells := (keptA ×ˢ (univ : Finset (BoundedPrimitiveCharacter Q))) ×ˢ
      (keptB ×ˢ (univ : Finset (BoundedPrimitiveCharacter Q)))
    let f := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) u => primeProductCellCharacter (fun i : B => P i.val.1) h j.2.1 j.2.2
      (physicalSelectedPrimeRestriction A B B subset_union_right S hB u)
    let g := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) u => primeProductCellCharacter (fun i : A => P i.val.1) h j.1.1 j.1.2
      (physicalSelectedPrimeRestriction A B A subset_union_left S hA u)
    let coeff := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) =>
      ((((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) j.1.1 : ℝ) : ℂ) *
       ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) j.2.1 : ℝ) : ℂ)) *
       ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h j.1.1 j.1.2
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h j.2.1 j.2.2
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)))
    (∑ n ∈ T, θ n*star (F (w n))*H (z n)*
      (C*physicalPhase a (w n)*physicalPhase b (z n)*
        (((W (w n)*W (z n) : ℝ) : ℂ)*groupMarkedAverage P marks (w n : ℤ) (fun u =>
          groupMarkedAverage P marks (z n : ℤ) (fun v =>
            physicalUnsharedPrimeCoefficient P V A B hU hAB Q h keptA keptB u v aux))))) =
      C*∑ j ∈ cells, coeff j*∑ n ∈ T, θ n*
        star (physicalPhase (-a) (w n)*
          ((W (w n) : ℂ)*groupMarkedAverage (fun i : S => P i.val) (fun i : S => marks i.val)
            (w n : ℤ) (fun u => star (f j u))*F (w n)))*
        (physicalPhase b (z n)*
          ((W (z n) : ℂ)*groupMarkedAverage (fun i : S => P i.val) (fun i : S => marks i.val)
            (z n : ℤ) (g j)*H (z n))) := by
  intro marks W cells f g coeff
  let K := fun x y : ℕ => ((W x*W y : ℝ) : ℂ)*groupMarkedAverage P marks (x : ℤ) (fun u =>
    groupMarkedAverage P marks (y : ℤ) (fun v =>
      physicalUnsharedPrimeCoefficient P V A B hU hAB Q h keptA keptB u v aux))
  apply finite_cell_harmonic_lift (fun i : S => P i.val) (fun i : S => marks i.val)
    cells f g coeff W K _ T w z θ F H a b C
  intro x y
  have he := physical_prime_cell_average P V A B hU hAB Q h keptA keptB S hA hB q
    (x : ℤ) (y : ℤ) aux
  dsimp only at he
  simpa only [cells, sum_product] using he
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_inr_weighted_average
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)))
    (a b q : ℝ) (w z : ℕ) :
    let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
    let cut := repeatedBigPrimePatternCut probes r t (.inr ab)
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    let marks := fun g => ell+(cut g).card
    let W := fun n : ℕ => markedDivisorWeight univ P q V marks n
    ((W w*W z : ℝ) : ℂ)*groupMarkedAverage P marks (w : ℤ) (fun u =>
      groupMarkedAverage P marks (z : ℤ)
        (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ (.inr ab) aux a b w z u)) =
      (repeatedBigPrimePatternWeight probes r t (.inr ab)*
        physicalPhase (-(a+b)) (physicalFreeFactor cut aux))*physicalPhase a w*physicalPhase b z*
        (((W w*W z : ℝ) : ℂ)*groupMarkedAverage P marks (w : ℤ) (fun u =>
          groupMarkedAverage P marks (z : ℤ) (fun v =>
            physicalUnsharedPrimeCoefficient P V ab.1.val ab.2.val
              (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h
              (kept ab.1.val) (kept ab.2.val) u v aux))) := by
  intro hv cut kept marks W
  unfold physicalFreePrimePairCoefficient
  dsimp only [physicalUnsharedPrimePatternKernel, marks, cut, repeatedBigPrimePatternCut]
  simp only [groupMarkedAverage, mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  dsimp only [kept, hv]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_harmonic_inr_average
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) :
    let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
    let cut := repeatedBigPrimePatternCut probes r t (.inr ab)
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    let marks := fun g => ell+(cut g).card
    let W := fun n : ℕ => markedDivisorWeight univ P (1/2) V marks n
    let d := physicalFreeFactor cut aux
    let δ : ℤ := k*(d : ℤ)
    physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inr ab) aux a b Z k pool α β γ α' β' γ' =
      ∑ n ∈ harmonicPositiveSupport Z k d,
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))*
          star (invariantTripleEndpoint pool α β γ n.natAbs)*
          invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs*
          ((repeatedBigPrimePatternWeight probes r t (.inr ab)*physicalPhase (-(a+b)) d)*
            physicalPhase a n.natAbs*physicalPhase b (n+δ).natAbs*
            (((W n.natAbs*W (n+δ).natAbs : ℝ) : ℂ)*
              groupMarkedAverage P marks (n.natAbs : ℤ) (fun u =>
                groupMarkedAverage P marks ((n+δ).natAbs : ℤ) (fun v =>
                  physicalUnsharedPrimeCoefficient P V ab.1.val ab.2.val
                    (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h
                    (kept ab.1.val) (kept ab.2.val) u v aux)))) := by
  intro hv cut kept marks W d δ
  unfold physicalFreePositiveHarmonicMain
  dsimp only
  apply sum_congr rfl
  intro n _
  have he := physical_free_prime_inr_weighted_average P V probes r t hrt Q h ξ ab aux
    a b (1/2) n.natAbs (n+δ).natAbs
  dsimp only at he
  simpa only [mul_assoc] using congrArg (fun x : ℂ =>
    ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))*
      star (invariantTripleEndpoint pool α β γ n.natAbs)*
      invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs*x) he
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeHarmonicCellSum
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (S : Finset G) (hA : ∀ i ∈ A, i.1 ∈ S) (hB : ∀ i ∈ B, i.1 ∈ S)
    (q : ℝ) (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B))
    (T : Finset ℤ) (w z : ℤ → ℕ) (θ : ℤ → ℂ) (F H : ℕ → ℂ)
    (a b : ℝ) (C : ℂ) : ℂ :=
    let marks := fun g => ell + (repeatedBigAuxCut A B g).card
    let W := fun n : ℕ => markedDivisorWeight univ P q V marks n
    let cells := (keptA ×ˢ (univ : Finset (BoundedPrimitiveCharacter Q))) ×ˢ
      (keptB ×ˢ (univ : Finset (BoundedPrimitiveCharacter Q)))
    let f := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) u => primeProductCellCharacter (fun i : B => P i.val.1) h j.2.1 j.2.2
      (physicalSelectedPrimeRestriction A B B subset_union_right S hB u)
    let g := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) u => primeProductCellCharacter (fun i : A => P i.val.1) h j.1.1 j.1.2
      (physicalSelectedPrimeRestriction A B A subset_union_left S hA u)
    let coeff := fun (j : (ℤ × BoundedPrimitiveCharacter Q) × (ℤ × BoundedPrimitiveCharacter Q)) =>
      ((((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) j.1.1 : ℝ) : ℂ) *
       ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) j.2.1 : ℝ) : ℂ)) *
       ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h j.1.1 j.1.2
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h j.2.1 j.2.2
          (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)))
    C*∑ j ∈ cells, coeff j*∑ n ∈ T, θ n*
        star (physicalPhase (-a) (w n)*
          ((W (w n) : ℂ)*groupMarkedAverage (fun i : S => P i.val) (fun i : S => marks i.val)
            (w n : ℤ) (fun u => star (f j u))*F (w n)))*
        (physicalPhase b (z n)*
          ((W (z n) : ℂ)*groupMarkedAverage (fun i : S => P i.val) (fun i : S => marks i.val)
            (z n : ℤ) (g j)*H (z n)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_harmonic_inr_cells
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) :
    let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    let hA : ∀ j ∈ ab.1.val, j.1 ∈ r ∪ t := fun _j hj =>
      mem_union_left t (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.1.property).2 hj)).1
    let hB : ∀ j ∈ ab.2.val, j.1 ∈ r ∪ t := fun _j hj =>
      mem_union_right r (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.2.property).2 hj)).1
    let d := physicalFreeFactor (repeatedBigPrimePatternCut probes r t (.inr ab)) aux
    physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inr ab) aux a b Z k pool α β γ α' β' γ' =
      physicalPrimeHarmonicCellSum P V ab.1.val ab.2.val
        (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h
        (kept ab.1.val) (kept ab.2.val) (r ∪ t) hA hB (1/2) aux
        (harmonicPositiveSupport Z k d) Int.natAbs (fun n => (n+k*(d : ℤ)).natAbs)
        (fun n => (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))
        (invariantTripleEndpoint pool α β γ) (invariantTripleEndpoint pool α' β' γ') a b
        (repeatedBigPrimePatternWeight probes r t (.inr ab)*physicalPhase (-(a+b)) d) := by
  intro hv kept hA hB d
  rw [physical_free_harmonic_inr_average]
  exact physical_prime_cells_harmonic P V ab.1.val ab.2.val
    (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h
    (kept ab.1.val) (kept ab.2.val) (r ∪ t) hA hB (1/2) aux
    (harmonicPositiveSupport Z k d) Int.natAbs (fun n => (n+k*(d : ℤ)).natAbs)
    (fun n => (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))
    (invariantTripleEndpoint pool α β γ) (invariantTripleEndpoint pool α' β' γ') a b
    (repeatedBigPrimePatternWeight probes r t (.inr ab)*physicalPhase (-(a+b)) d)
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeCellEndpoint
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B U : Finset (RepeatedBigFlatIndex G J ell)) (hUAB : U ⊆ A ∪ B)
    (S : Finset G) (hUS : ∀ i ∈ U, i.1 ∈ S) (q : ℝ)
    (f : (∀ i : U, P i.val.1) → ℂ) (E : ℕ → ℂ) (n : ℕ) : ℂ :=
  (markedDivisorWeight univ P q V (fun g => ell + (repeatedBigAuxCut A B g).card) n : ℂ) *
    groupMarkedAverage (fun i : S => P i.val) (fun i : S => ell + (repeatedBigAuxCut A B i.val).card)
      (n : ℤ) (fun u => f (physicalSelectedPrimeRestriction A B U hUAB S hUS u)) * E n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_harmonic_cells_aux_sum
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (S : Finset G) (hA : ∀ i ∈ A, i.1 ∈ S) (hB : ∀ i ∈ B, i.1 ∈ S)
    (q : ℝ) (E E' : ℕ → ℂ) (a b Z : ℝ) (k : ℤ) (σ : ℂ) :
    let F := fun e (ψ : BoundedPrimitiveCharacter Q) (n : ℤ) => physicalPrimeCellEndpoint P V A B B subset_union_right S hB q
      (fun x => star (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ x)) E n.natAbs
    let G := fun d (χ : BoundedPrimitiveCharacter Q) (n : ℤ) => physicalPrimeCellEndpoint P V A B A subset_union_left S hA q
      (primeProductCellCharacter (fun i : A => P i.val.1) h d χ) E' n.natAbs
    let mA := fun d => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ)
    let mB := fun e => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.val.1)
        (fun i => V i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)
    (∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
        physicalPrimeHarmonicCellSum P V A B hU hAB Q h keptA keptB S hA hB q aux
          (harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigAuxCut A B) aux))
          Int.natAbs (fun n => (n+k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)).natAbs)
          (fun n => (typeIIHarmonicDyadic ((n : ℝ)/(Z*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℝ))) : ℂ)/(n : ℂ))
          E E' a b (σ*physicalPhase (-(a+b)) (physicalFreeFactor (repeatedBigAuxCut A B) aux))) =
      σ * ∑ d ∈ keptA, ∑ χ : BoundedPrimitiveCharacter Q, ∑ e ∈ keptB, ∑ ψ : BoundedPrimitiveCharacter Q,
        mA d*mB e*physicalPrimeCellHarmonicFamily P V A B hU hAB h d χ e ψ a b Z k (F e ψ) (G d χ) := by
  intro F G mA mB
  simp only [physicalPrimeHarmonicCellSum, sum_product]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro ψ _
  simp only [physicalPrimeCellHarmonicFamily, mul_sum]
  apply sum_congr rfl
  intro aux _
  simp only [physicalPrimeCellAuxCoeff]
  apply sum_congr rfl
  intro n _
  dsimp only [F, G, mA, mB, physicalPrimeCellEndpoint]
  rw [star_mul, physical_phase_star, neg_neg]
  simp only [starRingEnd_apply]
  ring
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_free_harmonic_inr_peel {c bWindow Kdet : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) (hK : 0 ≤ Kdet)
    (J ell : ℕ) (Ce D B C R : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t) (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t),
      let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
      let hA : ∀ j ∈ ab.1.val, j.1 ∈ r ∪ t := fun _j hj =>
        mem_union_left t (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.1.property).2 hj)).1
      let hB' : ∀ j ∈ ab.2.val, j.1 ∈ r ∪ t := fun _j hj =>
        mem_union_right r (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.2.property).2 hj)).1
      let cut := repeatedBigAuxCut ab.1.val ab.2.val
      let marks := fun j => ell+(cut j).card
      ∀ (g : candidatePIndices c L) (κ : ℕ), marks g = κ+1 → g ∉ r ∪ t →
      (∀ j, 0 < mass j) →
      ∀ Q : ℕ, (Q : ℝ) ≤ L^R →
      (∀ x : (∀ i : ab.1.val, P i.val.1),
        0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) →
      (∀ x : (∀ i : ab.2.val, P i.val.1),
        0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) →
      ∀ (pool : Finset ℕ), (∀ j, P j ⊆ pool) →
      ∀ (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → α₁ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₁ n = 0) →
      (∀ n, ‖α₀ n‖ ≤ L^Ce) → (∀ n, ‖β₀ n‖ ≤ L^Ce) → (∀ n, ‖γ₀ n‖ ≤ L^Ce) →
      (∀ n, ‖α₁ n‖ ≤ L^Ce) → (∀ n, ‖β₁ n‖ ≤ L^Ce) → (∀ n, ‖γ₁ n‖ ≤ L^Ce) →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ,
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let h := L^(-B)
      let kept := fun U : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell) =>
        primeProductRetainedCells (fun i : U => P i.val.1) (fun i => mass i.val.1) h (L^(-C))
      let b₀ := fun e (ψ : BoundedPrimitiveCharacter Q) u =>
        star (primeProductCellCharacter (fun i : ab.2.val => P i.val.1) h e ψ
          (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.2.val subset_union_right (r ∪ t) hB' u))
      let b₁ := fun d (χ : BoundedPrimitiveCharacter Q) u =>
        primeProductCellCharacter (fun i : ab.1.val => P i.val.1) h d χ
          (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.1.val subset_union_left (r ∪ t) hA u)
      let F' := fun e ψ (n : ℤ) => selectedPeeledEndpoint P (1/2) mass marks g κ (r ∪ t) (b₀ e ψ)
        pool α₀ β₀ γ₀ n.natAbs
      let G' := fun d χ (n : ℤ) => selectedPeeledEndpoint P (1/2) mass marks g κ (r ∪ t) (b₁ d χ)
        pool α₁ β₁ γ₁ n.natAbs
      let mA := fun d => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : ab.1.val => P i.val.1)
        (fun i => mass i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) d : ℝ) : ℂ)
      let mB := fun e => ((1 / finiteCellMass (finiteProductWeight (physicalLabelLaw (P := fun i : ab.2.val => P i.val.1)
        (fun i => mass i.val.1))) (fun x => upperLogCell h (Real.log (∏ i, (x i).val : ℕ))) e : ℝ) : ℂ)
      ‖(∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q h (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β₀ γ₀ α₁ β₁ γ₁) -
        repeatedBigPrimePatternWeight probes r t (.inr ab)*
          ∑ d ∈ kept ab.1.val, ∑ χ : BoundedPrimitiveCharacter Q,
            ∑ e ∈ kept ab.2.val, ∑ ψ : BoundedPrimitiveCharacter Q,
              mA d*mB e*physicalPrimeCellHarmonicFamily P mass ab.1.val ab.2.val
                (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ a b Z k (F' e ψ) (G' d χ)‖ ≤ L^(-D) := by
  filter_upwards [eventually_candidate_aux_cell_peel hc hb hK J ell Ce (D+2*(B+C+2*R+2)),
    eventually_ge_atTop (3 : ℝ)] with L hpeel hL
  intro P mass probes r t hrt ab hv hA hB' cut marks g κ hκ hg hmass Q hQ hPA hPB
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b Z h kept b₀ b₁ F' G' mA mB
  let F := fun e (ψ : BoundedPrimitiveCharacter Q) (n : ℤ) =>
    selectedMarkedEndpoint P (1/2) mass marks (r ∪ t) (b₀ e ψ) pool α₀ β₀ γ₀ n.natAbs
  let G := fun d (χ : BoundedPrimitiveCharacter Q) (n : ℤ) =>
    selectedMarkedEndpoint P (1/2) mass marks (r ∪ t) (b₁ d χ) pool α₁ β₁ γ₁ n.natAbs
  have hdiff := prime_retained_harmonic_families_close (C := C) (D := D) P mass ab.1.val ab.2.val
    (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 hL hB hQ hPA hPB
    a b Z k F G F' G'
  have heach : ∀ d ∈ kept ab.1.val, ∀ χ : BoundedPrimitiveCharacter Q,
      ∀ e ∈ kept ab.2.val, ∀ ψ : BoundedPrimitiveCharacter Q,
      ‖physicalPrimeCellHarmonicFamily P mass ab.1.val ab.2.val
          (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ a b Z k (F e ψ) (G d χ) -
        physicalPrimeCellHarmonicFamily P mass ab.1.val ab.2.val
          (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ a b Z k (F' e ψ) (G' d χ)‖ ≤
          L^(-(D+2*(B+C+2*R+2))) := by
    intro d _ χ e _ ψ
    have hb₀ : ∀ u, ‖b₀ e ψ u‖ ≤ 1 := by
      intro u
      dsimp only [b₀]
      rw [norm_star]
      exact prime_product_cell_character_norm _ h e ψ _
    have hb₁ : ∀ u, ‖b₁ d χ u‖ ≤ 1 := fun _ => prime_product_cell_character_norm _ h d χ _
    exact hpeel ab.1.val ab.2.val
      (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h d χ e ψ (r ∪ t) g κ hκ hg hmass
      (b₀ e ψ) (b₁ d χ) hb₀ hb₁ pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁
      hα₀free hβ₀free hα₁free hβ₁free hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁
      U V hUlo hUhi hVlo hVhi k hk j hj a b
  have hexp := physical_prime_harmonic_cells_aux_sum P mass ab.1.val ab.2.val
    (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h
    (kept ab.1.val) (kept ab.2.val) (r ∪ t) hA hB' (1/2)
    (invariantTripleEndpoint pool α₀ β₀ γ₀) (invariantTripleEndpoint pool α₁ β₁ γ₁)
    a b Z k (repeatedBigPrimePatternWeight probes r t (.inr ab))
  have hsum := Finset.sum_congr (s₁ := (univ : Finset (PhysicalAuxLabels P
      (repeatedBigPrimePatternCut probes r t (.inr ab))))) rfl
    (fun aux _ => congrArg (fun z : ℂ =>
      (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*z)
        (physical_free_harmonic_inr_cells P mass probes r t hrt Q h (L^(-C)) ab aux
          a b Z k pool α₀ β₀ γ₀ α₁ β₁ γ₁))
  rw [hsum.trans hexp, ← mul_sub, norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
  exact hdiff heach
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_prime_cell_family_decay_of_pair {r : ℝ} (hr : 0 < r) (T D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
      (P : G → Finset ℕ) (V : G → ℝ) (A B : Finset (RepeatedBigFlatIndex G J ell))
      (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
      (hAB : Disjoint A B) (h : ℝ) (d : ℤ) {Q : ℕ} (χ : BoundedPrimitiveCharacter Q)
      (e : ℤ) (ψ : BoundedPrimitiveCharacter Q) (a b Z : ℝ) (k : ℤ) (F G : ℤ → ℂ),
      (∀ g, 0 < V g) → (∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g) →
      (∀ g, ∀ p ∈ P g, 0 < p) → 0 < h → h ≤ 1 → 0 < Z → |(k : ℝ)| ≤ Z/4 →
      let Y := Z*harmonicCellProductScale h d e
      let c := physicalPrimeCellAuxCoeff P V A B hU hAB h d χ e ψ
      let m := physicalFreeFactor (repeatedBigAuxCut A B)
      (∀ aux, c aux ≠ 0 →
        (8/Y)*Real.sqrt (∑ n ∈ harmonicCommonSupport Y,
          ‖(harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n‖^2)*
          Real.sqrt (∑ n ∈ harmonicCommonSupport Y,
            ‖(harmonicCommonCutoff (((n+k*(m aux : ℤ) : ℤ) : ℝ)/Y) : ℂ)*G (n+k*(m aux : ℤ))‖^2) ≤ L^T) →
      (∀ v : ℝ, ‖v‖ ≤ L^r →
        ‖∑ aux, c aux*physicalPhase (-(a+b+2*Real.pi*v)) (m aux)*
          harmonicCellPairing Y Z a b (2*Real.pi*v) (k*(m aux : ℤ)) F G‖ ≤ Y*L^(-(D+2))) →
      ‖physicalPrimeCellHarmonicFamily P V A B hU hAB h d χ e ψ a b Z k F G‖ ≤ L^(-D) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    eventually_harmonic_cell_family_decay hr T D] with L hL hdecay
  intro Gt _ _ J ell P V A B hU hAB h d Q χ e ψ a b Z k F G hV hMass hP hh hh1 hZ hk Y c m hpair hcentral
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := mul_pos hZ (harmonic_cell_product_scale_pos h d e)
  have hcoeff := physical_prime_cell_aux_mass P V A B hU hAB h d χ e ψ hV hMass
  have hmass : (∑ aux, ‖c aux‖ * ∑ n ∈ harmonicCommonSupport Y,
      ‖harmonicCellCoefficient Y a b (m aux) (k*(m aux : ℤ)) F G n‖) ≤ L^T := by
    calc
      _ ≤ ∑ aux, ‖c aux‖*L^T := by
        apply sum_le_sum
        intro aux _
        by_cases hz : c aux = 0
        · simp only [hz, norm_zero, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left
            ((harmonic_cell_coefficient_mass_le_energy hY a b (m aux) (k*(m aux : ℤ)) F G).trans
              (hpair aux hz)) (norm_nonneg _)
      _ = (∑ aux, ‖c aux‖)*L^T := (sum_mul ..).symm
      _ ≤ 1*L^T := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_pos_of_pos hL0 T).le
      _ = L^T := one_mul _
  exact hdecay Z (harmonicCellProductScale h d e) univ c m k a b F G hZ
    (harmonic_cell_product_scale_pos h d e)
    (fun aux _ hc => physical_prime_cell_aux_scale P V A B hU hAB hh hh1 d χ e ψ hP aux hc)
    hk hmass hcentral
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_retained_cell_source_parameters {c bWindow K : ℝ}
    (hc : 0 < c) (hbWindow : 0 < bWindow) (hK : 0 ≤ K) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      let P := fun g : groups => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (A B : Finset (RepeatedBigFlatIndex groups J ell))
        (_hU : ∀ g (i : Fin ell),
          (⟨g, Sum.inr i⟩ : RepeatedBigFlatIndex groups J ell) ∉ A ∪ B)
        (_hAB : Disjoint A B),
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (ζ : ℝ)
        (x : ∀ i : A, P i.val.1) (y : ∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
          physicalPhase ζ (∏ i, (x i).val) ≠ 0 →
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y) *
          physicalPhase ζ (∏ i, (y i).val) ≠ 0 →
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      let HA := Real.exp (((d : ℝ)-1)*h)
      let HB := Real.exp (((e : ℝ)-1)*h)
      let Y := Z*(HA*HB)
      0 < Z ∧
        Real.exp (2*(bWindow/2)*L) ≤
          Z*((((∏ i, (x i).val)*(∏ i, (y i).val)) : ℕ) : ℝ)/2 ∧
        1 ≤ Y ∧ Real.log Y ≤ 6*L ∧ |(k : ℝ)| ≤ Z/4 := by
  filter_upwards [eventually_candidate_harmonic_common_scale hc hbWindow hK J,
    eventually_typeII_harmonic_scale_lower hbWindow hK] with L hcommon hlower
  intro groups hgroups P ell A B hU hAB U V hUlo hUhi hVlo hVhi k hk j hj
    Q h hh hh1 d e χ ψ ζ x y hx hy
  let aux := (repeatedBigAuxSplitEquiv P A B hU hAB).symm (x,y)
  have hprod : physicalFreeFactor (repeatedBigAuxCut A B) aux =
      (∏ i : A, (x i).val)*(∏ i : B, (y i).val) :=
    repeatedBigAuxSplitEquiv_symm_label_prod P A B hU hAB x y
  have hposA : 0 < ∏ i : A, (x i).val := by
    apply Finset.prod_pos
    intro i _
    exact ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) i.val.1.val (x i).val).mp
      (x i).property).1.pos
  have hposB : 0 < ∏ i : B, (y i).val := by
    apply Finset.prod_pos
    intro i _
    exact ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) i.val.1.val (y i).val).mp
      (y i).property).1.pos
  have hcharA : primeProductCellCharacter (fun i : A => P i.val.1) h d χ x ≠ 0 := by
    intro hz
    exact hx (by rw [hz,map_zero,zero_mul])
  have hcharB : primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y ≠ 0 := by
    intro hz
    exact hy (by rw [hz,map_zero,zero_mul])
  have hs := hcommon groups hgroups (repeatedBigAuxCut A B) aux
    U V hUlo hUhi hVlo hVhi k hk j hj h _ _ d e hh hh1 hposA hposB hprod
    (prime_cell_character_mem (fun i : A => P i.val.1) h d χ x hcharA)
    (prime_cell_character_mem (fun i : B => P i.val.1) h e ψ y hcharB)
  have hzLower := hlower U V hUlo hVlo j
  have hZ : 0 < typeIISmoothDyadicScale U V (U*L^(-K)) j :=
    (mul_pos (by norm_num) (Real.exp_pos _)).trans_le hzLower
  have hprodOne : (1 : ℝ) ≤
      (((∏ i : A, (x i).val)*(∏ i : B, (y i).val) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hposA hposB)
  refine ⟨hZ,?_,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩
  rw [show 2*(bWindow/2)*L = bWindow*L by ring]
  nlinarith only [hzLower,mul_le_mul_of_nonneg_left hprodOne hZ.le]
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_aux_cell_decay {c bWindow Kdet r : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) (hK : 0 ≤ Kdet) (hr : 0 < r) (J ell : ℕ) (Ce D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (A B : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell))
        (hU : ∀ g (j : Fin ell),
          (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex (candidatePIndices c L) J ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 → ∀ (d : ℤ) (χ : BoundedPrimitiveCharacter Q)
        (e : ℤ) (ψ : BoundedPrimitiveCharacter Q),
      let cut := repeatedBigAuxCut A B
      let marks := fun g => ell+(cut g).card
      ∀ (big : Finset (candidatePIndices c L)) (g : candidatePIndices c L) (κ : ℕ),
      marks g = κ+1 → g ∉ big → (∀ j, 0 < mass j) →
      ∀ (b₀ b₁ : GroupMarkedLists (fun j : big => P j.val) (fun j : big => marks j.val) → ℂ),
      (∀ u, ‖b₀ u‖ ≤ 1) → (∀ u, ‖b₁ u‖ ≤ 1) →
      ∀ (pool : Finset ℕ), (∀ j, P j ⊆ pool) →
      ∀ (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → α₁ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₁ n = 0) →
      (∀ n, ‖α₀ n‖ ≤ L^Ce) → (∀ n, ‖β₀ n‖ ≤ L^Ce) → (∀ n, ‖γ₀ n‖ ≤ L^Ce) →
      (∀ n, ‖α₁ n‖ ≤ L^Ce) → (∀ n, ‖β₁ n‖ ≤ L^Ce) → (∀ n, ‖γ₁ n‖ ≤ L^Ce) →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ,
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let F' := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g κ big b₀ pool α₀ β₀ γ₀ n.natAbs
      let G' := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g κ big b₁ pool α₁ β₁ γ₁ n.natAbs
      let Y := Z*harmonicCellProductScale h d e
      let caux := physicalPrimeCellAuxCoeff P mass A B hU hAB h d χ e ψ
      let m := physicalFreeFactor (repeatedBigAuxCut A B)
      (∀ v : ℝ, ‖v‖ ≤ L^r →
        ‖∑ aux, caux aux*physicalPhase (-(a+b+2*Real.pi*v)) (m aux)*
          harmonicCellPairing Y Z a b (2*Real.pi*v) (k*(m aux : ℤ)) F' G'‖ ≤ Y*L^(-(D+2))) →
      ‖physicalPrimeCellHarmonicFamily P mass A B hU hAB h d χ e ψ a b Z k F' G'‖ ≤ L^(-D) := by
  obtain ⟨T,henergy⟩ := exists_candidate_harmonic_cutoff_energy hc J ell 0 Ce
  filter_upwards [henergy, eventually_physical_prime_cell_family_decay_of_pair hr T D,
    eventually_actual_retained_cell_source_parameters hc hb hK J,
    eventually_gt_atTop (0 : ℝ)] with L he hdecay hscale hL
  intro P mass A B hU hAB Q h hh hh1 d χ e ψ cut marks big g κ hκ hg hmass b₀ b₁ hb₀ hb₁
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b Z F' G' Y caux m hcentral
  by_cases hocc : ∃ aux, caux aux ≠ 0
  · obtain ⟨aux,haux⟩ := hocc
    have hca : primeProductCellCharacter (fun i : A => P i.val.1) h d χ
        (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 ≠ 0 := by
      intro hz
      exact haux (by simp only [caux, physicalPrimeCellAuxCoeff, hz, star_zero, mul_zero, zero_mul])
    have hcb : primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
        (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 ≠ 0 := by
      intro hz
      exact haux (by simp only [caux, physicalPrimeCellAuxCoeff, hz, star_zero, mul_zero])
    have hp (n : ℕ) : physicalPhase 0 n ≠ 0 := by
      intro hz
      have hn := physical_phase_norm 0 n
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    have hs := hscale (candidatePIndices c L) (subset_refl _) ell A B hU hAB
      U V hUlo hUhi hVlo hVhi k hk j hj Q h hh hh1 d e χ ψ 0
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
      (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
      (mul_ne_zero (star_ne_zero.mpr hca) (hp _)) (mul_ne_zero (star_ne_zero.mpr hcb) (hp _))
    apply hdecay P mass A B hU hAB h d χ e ψ a b Z k F' G'
      hmass (fun _ => rfl) (fun g p hp =>
        ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) g.val p).mp hp).1.pos)
      hh hh1 hs.1 hs.2.2.2.2
    · intro aux _
      have he' := (he (candidatePIndices c L) (subset_refl _) cut big g κ hκ hg b₀ b₁
        (by simpa only [Real.rpow_zero] using hb₀) (by simpa only [Real.rpow_zero] using hb₁)
        pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
        hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ Y hs.2.2.1 hs.2.2.2.1 (k*(m aux : ℤ))).2
      simpa only [add_zero] using he'
    · exact hcentral
  · have hz : ∀ aux, caux aux = 0 := by simpa only [not_exists, not_not] using hocc
    have hf : physicalPrimeCellHarmonicFamily P mass A B hU hAB h d χ e ψ a b Z k F' G' = 0 := by
      unfold physicalPrimeCellHarmonicFamily
      apply sum_eq_zero
      intro aux _
      rw [show physicalPrimeCellAuxCoeff P mass A B hU hAB h d χ e ψ aux = 0 from hz aux, zero_mul]
    rw [hf,norm_zero]
    exact (Real.rpow_pos_of_pos hL _).le
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_free_harmonic_inr_of_peeled_central {c bWindow Kdet r0 : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) (hK : 0 ≤ Kdet) (hr0 : 0 < r0)
    (J ell : ℕ) (Ce D B C R : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t) (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t),
      let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
      let hA : ∀ j ∈ ab.1.val, j.1 ∈ r ∪ t := fun _j hj =>
        mem_union_left t (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.1.property).2 hj)).1
      let hB' : ∀ j ∈ ab.2.val, j.1 ∈ r ∪ t := fun _j hj =>
        mem_union_right r (mem_sigma.mp (((clean_mem_nonempty_subsets _ _).mp ab.2.property).2 hj)).1
      let cut := repeatedBigAuxCut ab.1.val ab.2.val
      let marks := fun j => ell+(cut j).card
      ∀ (g : candidatePIndices c L) (κ : ℕ), marks g = κ+1 → g ∉ r ∪ t →
      (∀ j, 0 < mass j) →
      ∀ Q : ℕ, (Q : ℝ) ≤ L^R →
      (∀ x : (∀ i : ab.1.val, P i.val.1),
        0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) →
      (∀ x : (∀ i : ab.2.val, P i.val.1),
        0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L) →
      ∀ (pool : Finset ℕ), (∀ j, P j ⊆ pool) →
      ∀ (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → α₁ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₁ n = 0) →
      (∀ n, ‖α₀ n‖ ≤ L^Ce) → (∀ n, ‖β₀ n‖ ≤ L^Ce) → (∀ n, ‖γ₀ n‖ ≤ L^Ce) →
      (∀ n, ‖α₁ n‖ ≤ L^Ce) → (∀ n, ‖β₁ n‖ ≤ L^Ce) → (∀ n, ‖γ₁ n‖ ≤ L^Ce) →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ,
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let h := L^(-B)
      let kept := fun U : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell) =>
        primeProductRetainedCells (fun i : U => P i.val.1) (fun i => mass i.val.1) h (L^(-C))
      let b₀ := fun e (ψ : BoundedPrimitiveCharacter Q) u =>
        star (primeProductCellCharacter (fun i : ab.2.val => P i.val.1) h e ψ
          (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.2.val subset_union_right (r ∪ t) hB' u))
      let b₁ := fun d (χ : BoundedPrimitiveCharacter Q) u =>
        primeProductCellCharacter (fun i : ab.1.val => P i.val.1) h d χ
          (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.1.val subset_union_left (r ∪ t) hA u)
      let F' := fun e ψ (n : ℤ) => selectedPeeledEndpoint P (1/2) mass marks g κ (r ∪ t) (b₀ e ψ)
        pool α₀ β₀ γ₀ n.natAbs
      let G' := fun d χ (n : ℤ) => selectedPeeledEndpoint P (1/2) mass marks g κ (r ∪ t) (b₁ d χ)
        pool α₁ β₁ γ₁ n.natAbs
      (∀ d ∈ kept ab.1.val, ∀ χ : BoundedPrimitiveCharacter Q,
        ∀ e ∈ kept ab.2.val, ∀ ψ : BoundedPrimitiveCharacter Q, ∀ v : ℝ, ‖v‖ ≤ L^r0 →
        let Y := Z*harmonicCellProductScale h d e
        ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut ab.1.val ab.2.val),
          physicalPrimeCellAuxCoeff P mass ab.1.val ab.2.val
            (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ aux *
          physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut ab.1.val ab.2.val) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut ab.1.val ab.2.val) aux : ℤ)) (F' e ψ) (G' d χ)‖ ≤
              Y*L^(-((D+1)+2*(B+C+2*R+2)+2))) →
      ‖(∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q h (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β₀ γ₀ α₁ β₁ γ₁)‖ ≤ L^(-D) := by
  filter_upwards [eventually_physical_free_harmonic_inr_peel hc hb hK J ell Ce (D+1) B C R hB,
    eventually_candidate_aux_cell_decay hc hb hK hr0 J ell Ce ((D+1)+2*(B+C+2*R+2)),
    eventually_ge_atTop (3 : ℝ)] with L hpeel hdecay hL
  intro P mass probes r t hrt ab hv hA hB' cut marks g κ hκ hg hmass Q hQ hPA hPB
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b Z h kept b₀ b₁ F' G' hcentral
  have hL0 : 0 < L := by linarith
  have hh : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hb₀ (e : ℤ) (ψ : BoundedPrimitiveCharacter Q) : ∀ u, ‖b₀ e ψ u‖ ≤ 1 := by
    intro u
    dsimp only [b₀]
    rw [norm_star]
    exact prime_product_cell_character_norm _ h e ψ _
  have hb₁ (d : ℤ) (χ : BoundedPrimitiveCharacter Q) : ∀ u, ‖b₁ d χ u‖ ≤ 1 :=
    fun _ => prime_product_cell_character_norm _ h d χ _
  have hcell : ∀ d ∈ kept ab.1.val, ∀ χ : BoundedPrimitiveCharacter Q,
      ∀ e ∈ kept ab.2.val, ∀ ψ : BoundedPrimitiveCharacter Q,
      ‖physicalPrimeCellHarmonicFamily P mass ab.1.val ab.2.val
        (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ a b Z k (F' e ψ) (G' d χ)‖ ≤
          1*L^(-((D+1)+2*(B+C+2*R+2))) := by
    intro d hd χ e he ψ
    simpa only [one_mul] using hdecay ab.1.val ab.2.val
      (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 Q h hh hh1 d χ e ψ
      (r ∪ t) g κ hκ hg hmass (b₀ e ψ) (b₁ d χ) (hb₀ e ψ) (hb₁ d χ)
      pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
      hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b
      (hcentral d hd χ e he ψ)
  have hret := prime_retained_pair_cell_decay
    (fun i : ab.1.val => P i.val.1) (fun i => mass i.val.1)
    (fun i : ab.2.val => P i.val.1) (fun i => mass i.val.1)
    hL hB hQ zero_le_one hPA hPB
    (fun d χ e ψ => physicalPrimeCellHarmonicFamily P mass ab.1.val ab.2.val
      (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2 h d χ e ψ a b Z k (F' e ψ) (G' d χ)) hcell
  have hclose := hpeel probes r t hrt ab g κ hκ hg hmass Q hQ hPA hPB
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj a b
  have htri (x y : ℂ) : ‖x‖ ≤ ‖x-y‖+‖y‖ := by
    simpa only [add_comm] using norm_le_norm_add_norm_sub' x y
  have hnorm := (htri _ _).trans (Erdos1057Adapter.rootAddLeAdd hclose (show _ ≤ L^(-(D+1)) from by
    rw [norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
    simpa only [one_mul] using hret))
  apply hnorm.trans
  calc
    L^(-(D+1))+L^(-(D+1)) = 2*L^(-(D+1)) := by ring
    _ ≤ L*L^(-(D+1)) := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hL0 _).le
    _ = L^(-D) := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_cell_central_transfer {c bWindow Kdet : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) (hK : 0 ≤ Kdet) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      let P := fun g : groups => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (ell : ℕ) (A B : Finset (RepeatedBigFlatIndex groups J ell))
        (hU : ∀ g (i : Fin ell), (⟨g, Sum.inr i⟩ : RepeatedBigFlatIndex groups J ell) ∉ A ∪ B)
        (hAB : Disjoint A B),
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (a b v E : ℝ) (F G : ℤ → ℂ),
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      let Y := Z*harmonicCellProductScale h d e
      let value := ∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
        physicalPrimeCellAuxCoeff P mass A B hU hAB h d χ e ψ aux *
          physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
          harmonicCellPairing Y Z a b (2*Real.pi*v)
            (k*(physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)) F G
      (0 < Z → Real.log Y ≤ 6*L →
        (∀ (x : ∀ i : A, P i.val.1) (y : ∀ i : B, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x)*
            physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0 →
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y)*
            physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0 →
          Real.exp (2*(bWindow/2)*L) ≤ Z*((((∏ i, (x i).val)*(∏ i, (y i).val)) : ℕ) : ℝ)/2) →
        ‖value‖ ≤ Y*L^(-E)) → ‖value‖ ≤ Y*L^(-E) := by
  filter_upwards [eventually_actual_retained_cell_source_parameters hc hb hK J,
    eventually_gt_atTop (0 : ℝ)] with L hs hL
  intro groups hgroups P mass ell A B hU hAB U V hUlo hUhi hVlo hVhi k hk j hj
    Q h hh hh1 d e χ ψ a b v E F G Z Y value hbound
  have hZ : 0 < Z := typeII_smooth_dyadic_scale_pos
    ((Real.exp_pos _).trans_le hUlo) ((Real.exp_pos _).trans_le hVlo)
    (mul_pos ((Real.exp_pos _).trans_le hUlo) (Real.rpow_pos_of_pos hL _)) j
  have hnonneg : 0 ≤ Y*L^(-E) := mul_nonneg
    (mul_pos hZ (harmonic_cell_product_scale_pos h d e)).le (Real.rpow_pos_of_pos hL _).le
  by_cases hx : ∃ x : (∀ i : A, P i.val.1),
      (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x)*
        physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (x i).val) ≠ 0
  · by_cases hy : ∃ y : (∀ i : B, P i.val.1),
        (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y)*
          physicalPhase (-(a+b+2*Real.pi*v)) (∏ i, (y i).val) ≠ 0
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      have hscale := hs groups hgroups ell A B hU hAB U V hUlo hUhi hVlo hVhi
        k hk j hj Q h hh hh1 d e χ ψ (-(a+b+2*Real.pi*v)) x y hx hy
      apply hbound hZ hscale.2.2.2.1
      intro x y hx hy
      exact (hs groups hgroups ell A B hU hAB U V hUlo hUhi hVlo hVhi
        k hk j hj Q h hh hh1 d e χ ψ (-(a+b+2*Real.pi*v)) x y hx hy).2.1
    · have hz : value = 0 := by
        simpa only [value,physicalPrimeCellAuxCoeff,starRingEnd_apply,mul_assoc] using
          candidate_cell_aux_sum_eq_zero_of_no_right P mass A B hU hAB k Q h d e χ ψ Y Z a b v F G hy
      rw [hz,norm_zero]
      exact hnonneg
  · have hz : value = 0 := by
      simpa only [value,physicalPrimeCellAuxCoeff,starRingEnd_apply,mul_assoc] using
        candidate_cell_aux_sum_eq_zero_of_no_left P mass A B hU hAB k Q h d e χ ψ Y Z a b v F G hx
    rw [hz,norm_zero]
    exact hnonneg
end Bounty
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_remaining_factor_properties {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (θQ : ℕ → ℂ), (∀ n, ‖θQ n‖ ≤ 1) →
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let β := fun n => if n ∈ candidateRoughBand c L jStar then θQ n else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L r jStar hr hj
        take hkeep (candidateAllocationFourierTwist c L r jStar take ξ) n)
      (∀ n, ‖β n‖ ≤ 1) ∧
      (∀ n, ¬ Disjoint n.primeFactors pool → β n = 0) ∧
      (∀ n, ‖γ n‖ ≤ 1) := by
  classical
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L hpool hL
  intro r jStar hr hj take hkeep ξ θQ hθQ pool β γ
  refine ⟨?_, ?_, ?_⟩
  · intro n
    dsimp only [β]
    split_ifs
    · exact hθQ n
    · simp only [norm_zero, zero_le_one]
  · intro n hn
    have hout : n ∉ candidateRoughBand c L jStar := by
      intro hmem
      exact hn (prime_factors_disjoint_of_rough hpool (mem_filter.mp hmem).2)
    exact if_neg hout
  · intro n
    dsimp only [γ]
    rw [Complex.norm_conj]
    exact norm_candidate_residual_prime_coefficient_le_one (mul_nonneg hc.le hL)
      hr hj take hkeep (candidateAllocationFourierTwist c L r jStar take ξ)
      (fun slot p hp => (candidate_allocation_fourier_twist_norm c L r jStar take ξ slot
        (Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar slot hp))).le) n
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_small_group_outside_big {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      ∀ big : Finset (candidatePIndices c L),
      (∀ g ∈ big, g.val ∈ candidateBigPIndices c L) →
      ∃ g : candidatePIndices c L,
        g.val ∈ candidateSmallPIndices c L ∧ g ∉ big := by
  obtain ⟨v, V, hv, hV, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_candidate_small_big_indices_disjoint hc,
    eventually_gt_atTop (1 : ℝ)] with L hpoolL hdis hL
  intro big hbig
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : 0 < ((candidateSmallPIndices c L).card : ℝ) :=
    (mul_pos (div_pos zero_lt_one (mul_pos (by norm_num) hlog2))
      (Real.log_pos hL)).trans_le hpoolL.2.1
  have hcardNat : 0 < (candidateSmallPIndices c L).card := by exact_mod_cast hcard
  obtain ⟨j, hj⟩ := card_pos.mp hcardNat
  have hjAll : j ∈ candidatePIndices c L := mem_union_left _ hj
  refine ⟨⟨j, hjAll⟩, hj, ?_⟩
  intro hjBig
  exact disjoint_left.mp hdis hj (hbig ⟨j, hjAll⟩ hjBig)
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pattern_aux_cut_eq_empty
    {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes))
    (hB : B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes))
    (g : G) (hg : g ∉ r ∪ t) :
    repeatedBigAuxCut A B g = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  rcases mem_union.mp ((mem_repeatedBigAuxCut A B g j).mp hj) with ha | hb
  · exact hg (mem_union_left _ (mem_sigma.mp (hA ha)).1)
  · exact hg (mem_union_right _ (mem_sigma.mp (hB hb)).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pattern_peel_mark
    {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes))
    (hB : B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes))
    (g : G) (hg : g ∉ r ∪ t) (hell : 0 < ell) :
    ell + (repeatedBigAuxCut A B g).card = (ell - 1) + 1 := by
  rw [actual_pattern_aux_cut_eq_empty probes r t A B hA hB g hg, card_empty,
    Nat.add_zero, Nat.sub_add_cancel hell]
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pattern_group_witness
    {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r : Finset G)
    (A : Finset (RepeatedBigFlatIndex G J ell))
    (hA : A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes)) (hAne : A.Nonempty)
    (property : G → Prop) (hproperty : ∀ g ∈ r, property g) :
    ∃ i : A, property i.val.1 := by
  obtain ⟨i, hi⟩ := hAne
  exact ⟨⟨i, hi⟩, hproperty i.1 (mem_sigma.mp (hA hi)).1⟩
end Bounty
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
