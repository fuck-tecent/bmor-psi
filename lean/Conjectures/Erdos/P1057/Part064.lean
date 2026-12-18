import Conjectures.Erdos.P1057.Part063

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_numbered_small_weight_cumulative
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (V : Fin N → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (r : PhysicalGroupResidues P groupsᶜ)
    (d : PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)) :
    physicalRootPlanSmallWeight groups patterns C hC V q k r p
      ((physicalSelectedGroupReindex e (fun g => P g.val)
        (fun j (g : {g // g ∉ groupsᶜ}) =>
          C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d) =
      physicalSelectedSmallWeight
        (fun j (g : ↥groupsᶜ) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
        (fun g => V g.val) q (physicalGroupResidueVector r)
        (physicalSelectedCumulativeOffset
          (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
          (physicalRootPlanMultiplier groups patterns C hC k p) d)
        (physicalRootSmallPlanSmallData groups patterns C hC p) := by
  rw [physical_root_small_weight_selected groups patterns C hC V hq k r p]
  change physicalSelectedSmallWeight _ _ _ _
    (physicalRootNumberedPlanOffset groups e patterns C hC k p d) _ = _
  rw [physical_root_numbered_plan_offset_cumulative]
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Local
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedSmallLocalUpdate
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) : PhysicalResidues Ps :=
  physicalTranslateResidues r (physicalLocalDisplacement C k cut tag s e)
variable (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedSmallLocalPhase
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) : ℂ :=
  match tag with
  | none => (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹
  | some (.inl _) => 1
  | some (.inr j) =>
      physicalBarePatternScalar Vs (Cs j) 0 (fun _ _ _ => 1) (ds.1 j)
        (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
        (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) *
      ((physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
          (Real.sqrt q) r *
        physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ))
          (Real.sqrt q) (physicalSelectedSmallLocalUpdate C k cut (some (.inr j)) r s e) : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_small_local_phase_visit
    (j : Fin (n + 1)) (tag : Option (Fin (n + 1) ⊕ Fin n)) (htag : tag = some (.inl j))
    (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalSelectedSmallLocalPhase C k cut Cs Vs q ds tag r s e = 1 := by
  subst tag
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_small_local_phase_permutation
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (htag : tag = none)
    (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalSelectedSmallLocalPhase C k cut Cs Vs q ds tag r s e =
      (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹ := by
  subst tag
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_small_local_phase_edge
    (j : Fin n) (tag : Option (Fin (n + 1) ⊕ Fin n)) (htag : tag = some (.inr j))
    (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalSelectedSmallLocalPhase C k cut Cs Vs q ds tag r s e =
      physicalBarePatternScalar Vs (Cs j) 0 (fun _ _ _ => 1) (ds.1 j)
        (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
        (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) *
      ((physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
          (Real.sqrt q) r *
        physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ))
          (Real.sqrt q) (physicalSelectedSmallLocalUpdate C k cut tag r s e) : ℝ) : ℂ) := by
  subst tag
  rfl
end Local
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_prime_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∀ p ∈ s, ∀ z ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ m ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0),
        ∀ n ∈ F, Y/128 ≤ ((p*z*m*n : ℕ) : ℝ) ∧
          ((p*z*m*n : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨Bcoeff,hBcoeff,hsmall⟩ := exists_candidate_small_prime_factor_data hc
  obtain ⟨_,_,hmain⟩ := exists_rational_shifted_filtered_prime_integral_precision_log_radius
    (A := A+3*Rmod+1) hZ hc hq0 hq1 hcLog hd haLong T Tmod Sshift Cmod Sfreq Rmod
      (max W 1+1)
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS,hres,hsmall,
    eventually_rational_candidate_P_properties hc Rmod,
    eventually_rational_rough_Q_properties Rmod,
    eventually_rational_prime_M_properties S Rmod (hS₀.trans hS),
    eventually_rational_normalized_full_box_precision (E := C+B+1)
      (by norm_num : (0 : ℝ) < 1) hcLog (A+3*Rmod),
    eventually_harmonic_mellin_frequency_bound W 1,
    eventually_ge_atTop (max 1 Bcoeff)] with L hdecay hresL hsmallL hP hQ hM hcut hfreq hLbound
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hLbound
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hBL : Bcoeff ≤ L := (le_max_right _ _).trans hLbound
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    κM ν qM hqMInst χM hκM hκmax hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog hgeom qRat hqRat0 hqRat aRat w hw
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
    χM (n : ZMod qM)*typeIIPhase ν n
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have hp := hP g (Finset.mem_union_left _ hg) qRat hqRat0 hqRat
  have hq := hQ Alo Blo qRat hqRat0 hqRat
  have hm := hM κM hκM hκmax lo hi qRat hqRat0 hqRat
  have hFpos : ∀ n ∈ F, 0 < n := by
    intro n hn
    have hnR : (0 : ℝ) < n := zero_lt_one.trans_le (hUT.trans (hFband n hn).1)
    exact_mod_cast hnR
  have hδ : ∀ p ∈ s, ‖δ p‖ ≤ Bcoeff := by
    obtain ⟨_,_,_,hcoeff⟩ := hsmallL g hg s P hs hne hsp
    intro p hp'
    exact hcoeff (fun n => χP (n : ZMod qP)*typeIIPhase τP n)
      (fun n _ => character_typeIIPhase_norm_le χP τP n) ⟨p,hp'⟩
  have hα : ∀ n, ‖α n‖ ≤ 1 := by
    intro n
    simpa only [α,mul_comm] using character_typeIIPhase_norm_le χQ σ n
  have hβ : ∀ n, ‖β n‖ ≤ 1 := by
    intro n
    dsimp only [β]
    rw [mul_assoc,norm_mul]
    exact (mul_le_mul (hm.1 n) (character_typeIIPhase_norm_le χM ν n)
      (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hγ : ∀ n, ‖γ n‖ ≤ L^(C+B) := hresL B r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
    ht hb hκ (character_typeIIPhase_norm_le χT τT)
  have hprod : Bcoeff*1*1*L^(C+B) ≤ L^(C+B+1) := by
    calc
      _ ≤ L*L^(C+B) := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg hL.le (C+B))
      _ = _ := by rw [Real.rpow_add hL (C+B) 1, Real.rpow_one]; ring
  have hRL : R ≤ L*Y := hRY.trans (le_mul_of_one_le_left (zero_le_one.trans hY) hL1)
  have hbox := hcut qRat hqRat0 aRat Y hY hYhi s
    (roughBand Alo Blo (Real.exp (Real.sqrt L)))
    ((Ioc lo hi).filter (fun n =>
      (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ) ≠ 0)) F
    δ α β γ Bcoeff 1 1 (L^(C+B)) (zero_le_one.trans hBcoeff) zero_le_one zero_le_one
    (Real.rpow_nonneg hL.le _) hprod
    (fun p hp' => (hp p (hs hp')).1.pos) (fun n hn => (hq n hn).1)
    (fun n hn => (hm.2 n hn).1) hFpos
    (fun p hp' => (hp p (hs hp')).2) (fun n hn => (hq n hn).2)
    (fun n hn => (hm.2 n hn).2) hδ (fun n _ => hα n) (fun n _ => hβ n)
    (fun n _ => hγ n) hgeom R w hR hRL (by
      intro dRat hdRat ψ u hu
      have hw' : |w+2*Real.pi*u| ≤ L^(max W 1+1) := by
        have hh := hfreq w 0 u hw (by simpa only [abs_zero] using Real.rpow_nonneg hL.le W)
          (by simpa only [Real.norm_eq_abs] using hu)
        simpa only [add_zero,abs_neg] using hh
      have hb' := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
        g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT
        lo hi F UM UT hUM hUT hMband hFband κM ν qM hqMInst χM hκM hκmax hqM hν
        UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
        hmeanScale hresScale hlog qRat dRat hqRat0 (Nat.pos_of_mem_divisors hdRat)
        (Nat.dvd_of_mem_divisors hdRat) hqRat ψ (w+2*Real.pi*u) hw'
      simpa only [δ,α,β,γ,rational_normalized_phase_twist,rational_phase_left_twist,
        rational_weighted_phase_twist,candidate_selected_rational_multiplier,add_assoc] using hb')
  exact hbox.trans (rational_box_cubic_cost hL hqRat)
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rational_rough_cutoff_integral_precision
    (hZ : PrimitiveZeroFreeHalfPlane) {c q cLog d A aLong γrough vMax ρ : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hcLog : 0 ≤ cLog) (hd : 0 < d)
    (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1) (hρ : 0 < ρ)
    (T : ℕ) (Tmod Sshift Cmod Sfreq Rmod W : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S →
      ∀ᶠ L : ℝ in atTop,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (hkeep : take ((candidateAllocationOrder c L r).symm
          (candidateRoughSlot c L r jStar hr hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
        (tmarks umarks : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
        (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
          (fun g : big => umarks g.val) → ℂ) (κ : ℕ → ℂ),
      (∀ g, tmarks g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) → (∀ n, ‖κ n‖ ≤ 1) →
      ∀ (g : ℕ), g ∈ candidateSmallPIndices c L →
      ∀ (s : Finset ℕ) (Y P R : ℝ), s ⊆ candidatePBand (c*L) g → s.Nonempty →
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ cLog*L →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      ∀ (qP qT : ℕ) (χP : DirichletCharacter ℂ qP) (χT : DirichletCharacter ℂ qT)
        (τP τT : ℝ) (lo hi : ℕ) (F : Finset ℕ) (UM UT : ℝ),
      0 < UM → 1 ≤ UT →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ cLog*L →
      (∀ p ∈ s, ∀ nQ ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)),
        ∀ nM ∈ (Ioc lo hi).filter (fun n =>
          (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0),
        ∀ nT ∈ F, Y/128 ≤ ((p*nQ*nM*nT : ℕ) : ℝ) ∧
          ((p*nQ*nM*nT : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ qRat : ℕ, 0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ aRat : ℤ,
      ∀ w : ℝ, |w| ≤ L^W →
      (∫ u in Set.Icc (-R) R,
        ‖rationalFourBoxKernelSum qRat aRat s
          (roughBand Alo Blo (Real.exp (Real.sqrt L)))
          ((Ioc lo hi).filter (fun n =>
            (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0)) F
          (fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
            (χP (p : ZMod qP)*typeIIPhase τP p))
          (fun n => typeIIPhase σ n*χQ (n : ZMod qQ))
          (fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
            χM (n : ZMod qM)*typeIIPhase ν n)
          (candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
            tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n))
          (fun n => ((harmonicCommonCutoff ((n : ℝ)/Y)/(n : ℝ) : ℝ) : ℂ)*
            physicalMellinPhase (u+w) (n : ℝ))‖^2) ≤ L^(-A) := by
  obtain ⟨C,hC,hmain⟩ := exists_rational_shifted_filtered_rough_integral_precision_log_radius
    (A := A+3*Rmod+1) hZ hc hq0 hq1 hcLog hd haLong hγ hv
    T Tmod Sshift Cmod Sfreq Rmod (max W ρ+1)
  obtain ⟨Cres,_,hres⟩ := exists_candidate_selected_residual_power_bound hc hq0 hq1 T
  obtain ⟨vpool,_,hvpool,_,hpool⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨C,hC,?_⟩
  intro B
  obtain ⟨S₀,hS₀,hbound⟩ := hmain B
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hbound S hS, eventually_rational_candidate_P_properties hc Rmod,
    eventually_rational_rough_Q_properties Rmod,
    eventually_rational_rough_M_properties hγ Rmod,
    hres, hpool, eventually_ge_atTop (1/vpool), eventually_ge_atTop (1 : ℝ),
    eventually_harmonic_mellin_frequency_bound W ρ,
    eventually_rational_normalized_full_box_precision (E := Cres+B+1) hρ hcLog (A+3*Rmod)]
    with L hdecay hP hQ hM hres hpool hpoolInv hL1 hfreq hcutoff
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ g hg s Y P R hs hne
    hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT lo hi F UM UT hUM hUT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
    hmeanScale hresScale hlog hgeom qRat hqRat0 hqRat aRat w hw
  let δ : ℕ → ℂ := fun p => (1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))*
    (χP (p : ZMod qP)*typeIIPhase τP p)
  let α : ℕ → ℂ := fun n => typeIIPhase σ n*χQ (n : ZMod qQ)
  let β : ℕ → ℂ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ)*
    χM (n : ZMod qM)*typeIIPhase ν n
  let γ := candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
    tmarks umarks big b κ (fun n => χT (n : ZMod qT)*typeIIPhase τT n)
  have hp := hP g (Finset.mem_union_left _ hg) qRat hqRat0 hqRat
  have hq := hQ Alo Blo qRat hqRat0 hqRat
  have hm := hM S aM v lo hi qRat hqRat0 hqRat
  have hFpos : ∀ n ∈ F, 0 < n := by
    intro n hn
    have hnR : (0 : ℝ) < n := zero_lt_one.trans_le (hUT.trans (hFband n hn).1)
    exact_mod_cast hnR
  have hδ : ∀ n, ‖δ n‖ ≤ L := by
    intro n
    have hvM := (hpool.2.2.2.2.2 g (Finset.mem_union_left _ hg)).1
    have hmass : 0 < ∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ) := hvpool.trans_le hvM
    calc
      ‖δ n‖ ≤ ‖(1/(((∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) : ℝ) : ℂ))‖*1 := by
        dsimp only [δ]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (character_typeIIPhase_norm_le χP τP n) (norm_nonneg _)
      _ = 1/(∑ p ∈ candidatePBand (c*L) g, 1/(p : ℝ)) := by
        simp only [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmass,mul_one]
      _ ≤ 1/vpool := one_div_le_one_div_of_le hvpool hvM
      _ ≤ L := hpoolInv
  have hα : ∀ n, ‖α n‖ ≤ 1 := by
    intro n
    simpa only [α,norm_mul,typeIIPhase_norm,one_mul] using χQ.norm_le_one (n : ZMod qQ)
  have hβ : ∀ n, ‖β n‖ ≤ 1 := by
    intro n
    simpa only [β,norm_mul,typeIIPhase_norm,mul_one,one_mul] using
      mul_le_mul (hm.1 n) (χM.norm_le_one (n : ZMod qM)) (norm_nonneg _) zero_le_one
  have hγcap : ∀ n, ‖γ n‖ ≤ L^(Cres+B) :=
    hres B r jStar hr hj take hkeep ξ tmarks umarks big b κ _ ht hb hκ
      (fun n => character_typeIIPhase_norm_le χT τT n)
  have hcap : L*1*1*L^(Cres+B) ≤ L^(Cres+B+1) := by
    rw [mul_one,mul_one,Real.rpow_add hL (Cres+B) 1,Real.rpow_one]
    exact le_of_eq (mul_comm _ _)
  have hbox := hcutoff qRat hqRat0 aRat Y hY hYhi s
    (roughBand Alo Blo (Real.exp (Real.sqrt L)))
    ((Ioc lo hi).filter (fun n =>
      (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM v) n : ℂ) ≠ 0))
    F δ α β γ L 1 1 (L^(Cres+B)) hL.le zero_le_one zero_le_one
    (Real.rpow_nonneg hL.le _) hcap
    (fun p hp' => (hp p (hs hp')).1.pos) (fun n hn => (hq n hn).1)
    (fun n hn => (hm.2 n hn).1) hFpos
    (fun p hp' => (hp p (hs hp')).2) (fun n hn => (hq n hn).2)
    (fun n hn => (hm.2 n hn).2)
    (fun n _ => hδ n) (fun n _ => hα n) (fun n _ => hβ n) (fun n _ => hγcap n)
    hgeom R w hR (hRY.trans (le_mul_of_one_le_left (zero_le_one.trans hY) hL1)) (by
      intro dRat hdRat ψ u hu
      have hshift : |w+2*Real.pi*u| ≤ L^(max W ρ+1) := by
        have hf := hfreq w 0 u hw (by simpa using Real.rpow_nonneg hL.le W)
          (by simpa only [Real.norm_eq_abs] using hu)
        simpa only [add_zero,abs_neg] using hf
      have henergy := @hdecay r jStar hr hj take hkeep ξ tmarks umarks big b κ ht hb hκ
        g hg s Y P R hs hne hY hYlo hYhi hR hRY hsp qP qT χP χT τP τT
        lo hi F UM UT hUM hUT hMband hFband aM v ν qM hqMInst χM hvM hqM hν
        UQ Alo Blo σ qQ hqQInst χQ hUQ hQA hAB hBQ hqQ hσ
        hmeanScale hresScale hlog qRat dRat hqRat0 (Nat.pos_of_mem_divisors hdRat)
        (Nat.dvd_of_mem_divisors hdRat) hqRat ψ (w+2*Real.pi*u) hshift
      simpa only [δ,α,β,γ,rational_normalized_phase_twist,rational_phase_left_twist,
        rational_weighted_phase_twist,candidate_selected_rational_multiplier,add_assoc] using henergy)
  exact hbox.trans (rational_box_cubic_cost hL hqRat)
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (b : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ v vmin : ℝ)
  (V η : Fin N → ℝ) (β : ℝ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
variable [Fintype (PhysicalSelectedData P ell C)]
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Ledger
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_record_small_ledger
    (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (p : FiniteEventPath (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) s) :
    let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
    let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
    let record := finiteEventPathObservations E target
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut) (List.range (4 * n + 1)) s p
    deterministicLedgerPhase E target
        (fun i => physicalSelectedSmallLocalUpdate C k cut (physicalSelectedFineTag n i))
        (fun i => physicalSelectedSmallLocalPhase C k cut Cs Vs q ds (physicalSelectedFineTag n i))
        (List.range (4 * n + 1)) r s p =
      physicalSelectedSmallWeight Cs Vs q r (Fin.partialSum (physicalRecordDisplacement C k cut record)) ds := by
  dsimp only
  let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let occ := finiteScheduleOccurrence E target (4 * n + 1) s p
  let record := finiteEventPathObservations E target
    (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut) (List.range (4 * n + 1)) s p
  let d := physicalRecordDisplacement C k cut record
  let a := Fin.partialSum d
  let l : Fin (4 * n + 2) → PhysicalResidues Ps :=
    fun i => physicalTranslateResidues r (a (fourStepVertex n i))
  have hs (i : Fin (4 * n + 1)) :
      physicalSelectedSmallLocalUpdate C k cut (physicalSelectedFineTag n i.val)
        (l i.castSucc) (occ i).1 (occ i).2 = l i.succ := by
    dsimp only [physicalSelectedSmallLocalUpdate, l]
    rw [physical_translate_residues_add]
    by_cases hi : i.val % 4 = 2
    · let j : Fin n := ⟨i.val / 4, by have := i.isLt; omega⟩
      have he : i = (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n + 1)) := by
        apply Fin.ext
        dsimp only [j]
        omega
      rw [he]
      have hd := physical_record_displacement_local C k cut s p j
      change d j = physicalLocalDisplacement C k cut
        (physicalSelectedFineTag n (4 * j.val + 2))
        (occ ⟨4 * j.val + 2, by have := j.isLt; omega⟩).1
        (occ ⟨4 * j.val + 2, by have := j.isLt; omega⟩).2 at hd
      rw [← hd]
      change physicalTranslateResidues r
        (a (fourStepVertex n ⟨4 * j.val + 2, _⟩) + d j) =
          physicalTranslateResidues r (a (fourStepVertex n ⟨4 * j.val + 3, _⟩))
      rw [four_step_vertex_edge_before, four_step_vertex_edge_after]
      exact congrArg (physicalTranslateResidues r) (Fin.partialSum_succ d j).symm
    · rw [physical_local_displacement_nonedge C k cut i.val hi, add_zero,
        four_step_vertex_nonedge n i hi]
  have hzero : l 0 = r := by
    dsimp only [l]
    rw [four_step_vertex_zero]
    exact (congrArg (physicalTranslateResidues r) (Fin.partialSum_zero d)).trans
      (physical_translate_residues_zero r)
  have hp := deterministic_ledger_schedule_product E target
    (fun i => physicalSelectedSmallLocalUpdate C k cut (physicalSelectedFineTag n i))
    (fun i => physicalSelectedSmallLocalPhase C k cut Cs Vs q ds (physicalSelectedFineTag n i))
    (4 * n + 1) s p l hs
  rw [hzero] at hp
  rw [hp]
  let f : Fin (4 * n + 1) → ℂ := fun i =>
    physicalSelectedSmallLocalPhase C k cut Cs Vs q ds (physicalSelectedFineTag n i.val)
      (l i.castSucc) (occ i).1 (occ i).2
  have hv (j : Fin (n + 1)) :
      f ⟨4 * j.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ j.isLt))⟩ = 1 := by
    dsimp only [f]
    exact physical_selected_small_local_phase_visit C k cut Cs Vs q ds j _ (physical_fine_tag_visit j) _ _ _
  have hl (j : Fin n) : f ⟨4 * j.val + 1, by have := j.isLt; omega⟩ =
      (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹ := by
    dsimp only [f]
    exact physical_selected_small_local_phase_permutation C k cut Cs Vs q ds _
      (physical_fine_tag_source_permutation j) _ _ _
  have hr (j : Fin n) : f ⟨4 * j.val + 3, by have := j.isLt; omega⟩ =
      (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹ := by
    dsimp only [f]
    exact physical_selected_small_local_phase_permutation C k cut Cs Vs q ds _
      (physical_fine_tag_target_permutation j) _ _ _
  change (∏ i, f i) = _
  rw [four_step_normalized_product n _ f hv hl hr]
  unfold physicalSelectedSmallWeight
  apply prod_congr rfl
  intro j _
  dsimp only [f]
  rw [physical_selected_small_local_phase_edge C k cut Cs Vs q ds j _ (physical_fine_tag_edge j)]
  rw [hs ⟨4 * j.val + 2, by have := j.isLt; omega⟩]
  have hb : l (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n + 1)).castSucc =
      physicalTranslateResidues r (a j.castSucc) := by
    dsimp only [l]
    change physicalTranslateResidues r (a (fourStepVertex n ⟨4 * j.val + 2, _⟩)) = _
    rw [four_step_vertex_edge_before]
  have ha : l (⟨4 * j.val + 2, by have := j.isLt; omega⟩ : Fin (4 * n + 1)).succ =
      physicalTranslateResidues r (a j.succ) := by
    dsimp only [l]
    change physicalTranslateResidues r (a (fourStepVertex n ⟨4 * j.val + 3, _⟩)) = _
    rw [four_step_vertex_edge_after]
  rw [hb, ha]
  ring
end Ledger
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootNumberedCompleteWeight
    (d : PhysicalSelectedData (fun g => P (e.symm g).val) ell
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)) : ℂ :=
  physicalRootPlanSmallWeight groups patterns C hC V q k r p
    ((physicalSelectedGroupReindex e (fun g => P g.val)
      (fun j (g : {g // g ∉ groupsᶜ}) => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)).symm d) *
  physicalSelectedCoefficient
    (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val (e.symm g).val)
    (fun _ => 0)
    (fun j => physicalGroupReindexedCoefficient e
      (fun g => C (physicalRootSmallPlanPattern groups patterns C hC p j).val g.val)
      (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ p j)) d
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Original
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSmallUpdate
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) : PhysicalResidues Ps :=
  physicalSelectedSmallLocalUpdate C k cut tag r (fullActiveInitialLedger x, x) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSmallPhase
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) : ℂ :=
  physicalSelectedSmallLocalPhase C k cut Cs Vs q ds tag r (fullActiveInitialLedger x, x) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] in
theorem physical_small_update_forgets_ledger
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalSelectedSmallLocalUpdate C k cut tag r s e =
      physicalFullSmallUpdate C k cut tag r s.2 e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_phase_forgets_ledger
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalSelectedSmallLocalPhase C k cut Cs Vs q ds tag r s e =
      physicalFullSmallPhase C k cut Cs Vs q ds tag r s.2 e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_small_ledger
    (r : PhysicalResidues Ps) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    deterministicLedgerPhase
        (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
          (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
          (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (physicalFullSmallUpdate C k cut) (physicalFullSmallPhase C k cut Cs Vs q ds)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) r x p =
      physicalSelectedSmallWeight Cs Vs q r
        (Fin.partialSum (physicalRecordDisplacement C k cut (physicalOriginalFineRecord C k cut x p))) ds := by
  let E := FullPermutationMixedEvent (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let target := fullPermutationMixedEventTarget (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let history := fullMixedLedgerUpdate (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let steps := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
  let lift := (finiteLedgerEventPathEquiv E target history steps (fullActiveInitialLedger x) x).symm p
  let pos := (finiteEventPathMapEquiv (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
    (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x)).symm lift
  have hpos := physical_record_small_ledger C k cut Cs Vs q ds r (fullActiveInitialLedger x, x) pos
  dsimp only at hpos
  have hu (tag) : physicalSelectedSmallLocalUpdate (P := P) (ell := ell) (Ps := Ps) (B := B) C k cut tag =
      (fun r s e => physicalFullSmallUpdate C k cut tag r s.2 e) := by
    funext r s e
    exact physical_small_update_forgets_ledger C k cut tag r s e
  have hφ (tag) : physicalSelectedSmallLocalPhase (P := P) (B := B) C k cut Cs Vs q ds tag =
      (fun r s e => physicalFullSmallPhase C k cut Cs Vs q ds tag r s.2 e) := by
    funext r s e
    exact physical_small_phase_forgets_ledger C k cut Cs Vs q ds tag r s e
  simp_rw [hu, hφ] at hpos
  have hmap := deterministic_ledger_phase_map (PhysicalFullLedgerEvent C k)
    (physicalFullLedgerEventTarget C k)
    (fun tag r s e => physicalFullSmallUpdate C k cut tag r s.2 e)
    (fun tag r s e => physicalFullSmallPhase C k cut Cs Vs q ds tag r s.2 e)
    (physicalSelectedFineTag n) (List.range (4 * n + 1)) r (fullActiveInitialLedger x, x) pos
  have hforget := deterministic_ledger_phase_forget E target history
    (physicalFullSmallUpdate C k cut) (physicalFullSmallPhase C k cut Cs Vs q ds)
    steps (fullActiveInitialLedger x) r x lift
  simp only [pos] at hmap
  erw [Equiv.apply_symm_apply] at hmap
  simp only [lift, Equiv.apply_symm_apply] at hforget
  exact hforget.symm.trans (hmap.symm.trans hpos)
end Original
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Weighted
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
  (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
end Weighted
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Raw
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSmallRawUpdate
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) : PhysicalResidues Ps :=
  match tag with
  | none => r
  | some (.inl _) => r
  | some (.inr j) => physicalTranslateResidues r
      (k j * (physicalFullSharedD (C j)
        (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B x).1 e.1 : ℤ))
variable (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSmallRawPhase
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) : ℂ :=
  match tag with
  | none => (Nat.card (PhysicalPermutations S J ell) : ℂ)⁻¹
  | some (.inl _) => 1
  | some (.inr j) =>
      physicalBarePatternScalar Vs (Cs j) 0 (fun _ _ _ => 1) (ds.1 j)
        (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
        (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) *
      ((physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
          (Real.sqrt q) r *
        physicalResidueVertexWeight (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ))
          (Real.sqrt q) (physicalFullSmallRawUpdate C k (some (.inr j)) r x e) : ℝ) : ℂ)
variable (cut : ℕ → Fin N → Finset (Fin J))
  (hcut : ∀ j : Fin n, cut (4 * j.val + 2) = C j)
include hcut
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] in
theorem physical_full_small_update_raw
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) :
    physicalFullSmallUpdate C k cut tag r x e = physicalFullSmallRawUpdate C k tag r x e := by
  cases tag with
  | none => exact physical_translate_residues_zero r
  | some tag =>
    cases tag with
    | inl j => exact physical_translate_residues_zero r
    | inr j =>
      dsimp only [physicalFullSmallUpdate, physicalSelectedSmallLocalUpdate,
        physicalLocalDisplacement, physicalFullSmallRawUpdate]
      rw [physical_active_displacement_full_divisor C k cut j (hcut j) x hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_small_phase_raw
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) :
    physicalFullSmallPhase C k cut Cs Vs q ds tag r x e =
      physicalFullSmallRawPhase C k Cs Vs q ds tag r x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      have h := physical_full_small_update_raw C k cut hcut (some (.inr j)) r x hx e
      dsimp only [physicalFullSmallUpdate] at h
      dsimp only [physicalFullSmallPhase, physicalSelectedSmallLocalPhase, physicalFullSmallRawPhase]
      rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_ledger_raw_on_support
    (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
    (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (ks : List (Option (Fin (n + 1) ⊕ Fin n))) (r : PhysicalResidues Ps)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (p : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k) ks s)
    (hs : FullActiveInjective s.2)
    (hp : finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalFullLedgerEventPhase C k ω β ρ V) ks s p ≠ 0) :
    deterministicLedgerPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        (fun tag r s e => physicalFullSmallUpdate C k cut tag r s.2 e)
        (fun tag r s e => physicalFullSmallPhase C k cut Cs Vs q ds tag r s.2 e) ks r s p =
      deterministicLedgerPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        (fun tag r s e => physicalFullSmallRawUpdate C k tag r s.2 e)
        (fun tag r s e => physicalFullSmallRawPhase C k Cs Vs q ds tag r s.2 e) ks r s p := by
  exact deterministic_ledger_phase_eq_on_support _ _
    (physicalFullLedgerEventPhase C k ω β ρ V) (fun s => FullActiveInjective s.2)
    (fun tag s e hs hp => physical_local_phase_target_injective C k ω β ρ V tag s e hs hp)
    _ _ (fun tag r s e hs _ => physical_full_small_update_raw C k cut hcut tag r s.2 hs e)
    _ _ (fun tag r s e hs _ => physical_full_small_phase_raw C k Cs Vs q ds cut hcut tag r s.2 hs e)
    ks r s p hs hp
end Raw
end Bounty
end
section
open scoped Classical
namespace Bounty
section Weighted
variable {S : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (Cs : Fin n → S → Finset (Fin J)) (Vs : S → ℝ) (q : ℝ)
  (ds : PhysicalGroupSelectedData Ps ell Cs)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hcut : ∀ j : Fin n, cut (4 * j.val + 2) = C j)
end Weighted
end Bounty
end
section
open scoped Classical
namespace Bounty
section Keys
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSelectedPlannedKey (j : Fin n) :
    PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) :=
  (j, i j, physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc),
    physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedPlannedMultiplier (j : Fin n) : ℤ :=
  k j (i j) * (physicalSharedProduct (physicalSharedPrefix
    (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))) : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedPlannedEventEquiv (tag : Option (Fin (n + 1) ⊕ Fin n))
    (x : PhysicalFullBoundedState P J ell B) :=
  fullPermutationKeyEventEquiv (fun g (p : P g) => p.val)
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
      fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) B
    (fun key _ => PhysicalAuxLabels P (C key.2.1))
    (fun key => physicalFullEdgeDelta (C key.2.1)
      (k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)))
    (fun key => physicalFullEdgeD (C key.2.1))
    (physicalSelectedPlannedKey i ds) tag x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_planned_update
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
      tag (fullActiveInitialLedger x, x)) :
    physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i))
      (tag.map (Sum.map id (physicalSelectedPlannedKey i ds))) r x
      (physicalSelectedPlannedEventEquiv C k i ds tag x e) =
    physicalFullSmallRawUpdate (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds) tag r x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      change physicalTranslateResidues r
        (k j (i j) * (physicalFullSharedD (C (i j))
          (productActiveMemorySplit (fun g => physicalFullSharedIndices (C (i j) g)) B x).1 e.1 : ℤ) *
          (physicalSharedProduct (physicalSharedPrefix
            (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))) : ℕ)) =
        physicalTranslateResidues r
          (k j (i j) * (physicalSharedProduct (physicalSharedPrefix
            (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))) : ℕ) *
            (physicalFullSharedD (C (i j))
              (productActiveMemorySplit (fun g => physicalFullSharedIndices (C (i j) g)) B x).1 e.1 : ℤ))
      congr 1
      ring
end Keys
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Paths
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedPlannedPathEquiv (steps : List (Option (Fin (n + 1) ⊕ Fin n)))
    (x : PhysicalFullBoundedState P J ell B) :=
  fullPermutationKeyPathEquiv (fun g (p : P g) => p.val)
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
      fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) B
    (fun key _ => PhysicalAuxLabels P (C key.2.1))
    (fun key => physicalFullEdgeDelta (C key.2.1)
      (k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)))
    (fun key => physicalFullEdgeD (C key.2.1))
    (physicalSelectedPlannedKey i ds) steps x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_planned_ledger_phase
    (hCs : ∀ j s, Cs j s = ∅) (Vs : S → ℝ) (q : ℝ)
    (steps : List (Option (Fin (n + 1) ⊕ Fin n))) (r : PhysicalResidues Ps)
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j))) steps x) :
    deterministicLedgerPhase
      (PhysicalPlannedResidueEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i)))
      (physicalPlannedResidueTarget (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i)))
      (physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
        (fun t i => physicalMixedBigStep (C i) (k t i)))
      (physicalPlannedSmallPhase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
        (fun t i => physicalMixedBigStep (C i) (k t i)) Vs (fun _ => q))
      (steps.map (Option.map (Sum.map id (physicalSelectedPlannedKey i ds)))) r x
      (physicalSelectedPlannedPathEquiv C k i ds steps x p) =
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (physicalFullSmallRawUpdate (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds))
      (physicalFullSmallRawPhase (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
        Cs Vs q ds) steps r x p := by
  have h := full_permutation_key_ledger_phase (fun g (p : P g) => p.val)
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
      fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) B
    (fun key _ => PhysicalAuxLabels P (C key.2.1))
    (fun key => physicalFullEdgeDelta (C key.2.1)
      (k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)))
    (fun key => physicalFullEdgeD (C key.2.1))
    (physicalSelectedPlannedKey i ds)
    (physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)))
    (physicalPlannedSmallPhase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs (fun _ => q)) steps r x p
  change _ = deterministicLedgerPhase _ _
    (fun tag r x e => physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i))
      (tag.map (Sum.map id (physicalSelectedPlannedKey i ds))) r x
      (physicalSelectedPlannedEventEquiv C k i ds tag x e))
    (fun tag r x e => physicalPlannedSmallPhase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs (fun _ => q)
      (tag.map (Sum.map id (physicalSelectedPlannedKey i ds))) r x
      (physicalSelectedPlannedEventEquiv C k i ds tag x e)) steps r x p at h
  have hu : (fun (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
      (x : PhysicalFullBoundedState P J ell B)
      (e : PhysicalFullLedgerEvent (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
        tag (fullActiveInitialLedger x, x)) => physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i))
      (tag.map (Sum.map id (physicalSelectedPlannedKey i ds))) r x
      (physicalSelectedPlannedEventEquiv C k i ds tag x e)) =
      physicalFullSmallRawUpdate (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds) := by
    funext tag r x e
    exact physical_selected_planned_update C k i ds tag r x e
  have hφ : (fun (tag : Option (Fin (n + 1) ⊕ Fin n)) (r : PhysicalResidues Ps)
      (x : PhysicalFullBoundedState P J ell B)
      (e : PhysicalFullLedgerEvent (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
        tag (fullActiveInitialLedger x, x)) => physicalPlannedSmallPhase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs (fun _ => q)
      (tag.map (Sum.map id (physicalSelectedPlannedKey i ds))) r x
      (physicalSelectedPlannedEventEquiv C k i ds tag x e)) =
      physicalFullSmallRawPhase (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds) Cs Vs q ds := by
    funext tag r x e
    exact (by
      cases tag with
      | none =>
        simp only [Option.map, physicalPlannedSmallPhase, physicalFullSmallRawPhase,
          Complex.ofReal_natCast, Nat.card_eq_fintype_card]
      | some tag =>
        cases tag with
        | inl j => rfl
        | inr j =>
          have hu := physical_selected_planned_update C k i ds (some (.inr j)) r x e
          dsimp only [physicalPlannedSmallPhase, Option.map, Sum.map, Sum.elim, Function.comp_apply,
            physicalSelectedPlannedKey, physicalFullSmallRawPhase]
          rw [physical_bare_neutral_empty_cut Vs (Cs j) (hCs j)]
          dsimp only [physicalSelectedPlannedKey, Option.map, Sum.map, Sum.elim, Function.comp_apply] at hu
          rw [hu]
          simp only [physicalCompletionMass, Finset.card_empty, Nat.add_zero]
          split_ifs <;> simp only [Complex.ofReal_mul, zero_mul]
    )
  erw [hu, hφ] at h
  exact h
end Paths
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_selected_small_plan :
    physicalSmallSelectedFinePlanEquiv
      (physicalRootSmallPlanPattern groups patterns C hC pl,
        (physicalRootSmallPlanSmallData groups patterns C hC pl).2.1,
        (physicalRootSmallPlanSmallData groups patterns C hC pl).2.2.1,
        (physicalRootSmallPlanSmallData groups patterns C hC pl).2.2.2) = pl := by
  exact (physicalSmallSelectedPlanEquiv
    (fun (i : patterns) (g : ↥groupsᶜ) => C i.val g.val) hC).apply_symm_apply pl
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Key
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootKeyCoefficient
    (key : PhysicalMixedBigKey (Ps := fun g : ↥groupsᶜ => P g.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) :=
  physicalGroupReindexedCoefficient e
    (fun g => C key.2.1.val g.val)
    (physicalCoupledBigCoefficient (fun g => g ∈ groupsᶜ) (C key.2.1.val)
      (ζ (n - key.1.val) key.2.1.val)
      (physicalLocalFourierCoefficient C k K θ (n - key.1.val) key.2.1.val)
      key.2.2.1 key.2.2.2
      (physicalEmptyAuxLabels (fun g : ↥groupsᶜ => C key.2.1.val g.val) (hC key.2.1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_key_coefficient
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (j : Fin (n + 1)) :
    physicalRootKeyCoefficient groups e patterns C hC ζ k K θ
      (physicalSelectedPlannedKey (physicalRootSmallPlanPattern groups patterns C hC pl)
        (physicalRootSmallPlanSmallData groups patterns C hC pl) j) =
    physicalGroupReindexedCoefficient e
      (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
      (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ pl j) := by
  have ha : physicalEmptyAuxLabels
      (fun g : ↥groupsᶜ => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
      (hC (physicalRootSmallPlanPattern groups patterns C hC pl j)) =
      (physicalRootSmallPlanSmallData groups patterns C hC pl).1 j := by
    funext g a
    exact False.elim (by
      simpa only [hC (physicalRootSmallPlanPattern groups patterns C hC pl j) g,
        Finset.notMem_empty] using a.property)
  dsimp only [physicalRootKeyCoefficient, physicalRootPlanBigCoefficient, physicalSelectedPlannedKey]
  rw [ha]
  rfl
end Key
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSelectedSmallArrays : PhysicalSmallSelectedArrays Ps J ell n I :=
  (i, ds.2.1, ds.2.2.1, ds.2.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedEffectivePathEquiv
    (x : PhysicalFullBoundedState P J ell B) :
    FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j))) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x ≃
      PhysicalEffectivePlannedBigPath C k B
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
        (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).1
        (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).2 x :=
  (physicalSelectedPlannedPathEquiv C k i ds
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x).trans
    (Equiv.cast (congrArg (fun steps =>
      FullPermutationMixedPath (fun g (p : P g) => p.val)
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
          fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) B
        (fun key _ => PhysicalAuxLabels P (C key.2.1))
        (fun key => physicalFullEdgeDelta (C key.2.1)
          (k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)))
        (fun key => physicalFullEdgeD (C key.2.1)) steps x)
      (physical_small_selected_fine_big_steps (physicalSelectedSmallArrays i ds)).symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_effective_small_factor
    (hCs : ∀ j s, Cs j s = ∅) (Vs : S → ℝ) (q : ℝ)
    (r : PhysicalResidues Ps) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j))) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalEffectivePlanSmallFactor C k B Vs (fun _ => q)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) r
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).1
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).2 x
      (physicalSelectedEffectivePathEquiv C k i ds x p) =
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (physicalFullSmallRawUpdate (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds))
      (physicalFullSmallRawPhase (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
        Cs Vs q ds) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) r x p := by
  have h := deterministic_ledger_phase_schedule_cast
      (PhysicalPlannedResidueEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i)))
      (physicalPlannedResidueTarget (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i)))
      (physicalPlannedSmallUpdate (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
        (fun t i => physicalMixedBigStep (C i) (k t i)))
      (physicalPlannedSmallPhase (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
      (fun _ i _ => physicalFullEdgeD (C i))
        (fun t i => physicalMixedBigStep (C i) (k t i)) Vs (fun _ => q))
    (physical_small_selected_fine_big_steps (physicalSelectedSmallArrays i ds)).symm r x
    (physicalSelectedPlannedPathEquiv C k i ds
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
  exact h.trans (physical_selected_planned_ledger_phase C k i ds hCs Vs q
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) r x p)
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootSelectedEffectivePathEquiv
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x ≃ PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x :=
  (physicalSelectedEffectivePathEquiv
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
    (physicalRootSmallPlanPattern groups patterns C hC pl)
    (physicalRootSmallPlanSmallData groups patterns C hC pl) x).trans
    (physicalEffectivePlanPathCastEquiv (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physical_root_selected_small_plan groups patterns C hC pl) x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_small_factor
    (V : Fin N → ℝ) (q : ℝ) (r : PhysicalGroupResidues P groupsᶜ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
    let kn := physicalRootPlanMultiplier groups patterns C hC k pl
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun g : ↥groupsᶜ => V g.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) (physicalGroupResidueVector r)
      pl.1 pl.2 x (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) =
    deterministicLedgerPhase
        (FullPermutationMixedEvent (fun g (p : P (e.symm g).val) => p.val)
          (fun j g => physicalFullSharedIndices (Cn j g)) B
          (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
          (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j)))
        (fullPermutationMixedEventTarget (fun g (p : P (e.symm g).val) => p.val)
          (fun j g => physicalFullSharedIndices (Cn j g)) B
          (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
          (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j)))
        (physicalFullSmallRawUpdate Cn kn)
        (physicalFullSmallRawPhase Cn kn
          (fun j (g : ↥groupsᶜ) => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
          (fun g => V g.val) q (physicalRootSmallPlanSmallData groups patterns C hC pl))
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
        (physicalGroupResidueVector r) x path := by
  have h := physical_effective_small_factor_plan_cast
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (fun g : ↥groupsᶜ => V g.val) (fun _ => q) (physicalGroupResidueVector r)
    (physical_root_selected_small_plan groups patterns C hC pl) x
    (physicalSelectedEffectivePathEquiv
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
      (physicalRootSmallPlanPattern groups patterns C hC pl)
      (physicalRootSmallPlanSmallData groups patterns C hC pl) x path)
  exact h.trans (physical_selected_effective_small_factor
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
    (physicalRootSmallPlanPattern groups patterns C hC pl)
    (physicalRootSmallPlanSmallData groups patterns C hC pl)
    (fun j g => hC (physicalRootSmallPlanPattern groups patterns C hC pl j) g)
    (fun g => V g.val) q (physicalGroupResidueVector r) x path)
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section Selected
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
  (ζ : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) → ℝ)
  (coeff : ∀ key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n),
    PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C key.2.1) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_effective_coefficient
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalEffectivePlanCoefficientPhase C k B ζ coeff
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).1
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).2 x
      (physicalSelectedEffectivePathEquiv C k i ds x p) =
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
        (fun j _ => PhysicalAuxLabels P (C (i j)))
        (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
        (fun j => physicalFullEdgeD (C (i j))))
      (physicalFullKeyCoefficientPhase (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
        (fun j => ζ (physicalSelectedPlannedKey i ds j))
        (fun j => coeff (physicalSelectedPlannedKey i ds j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p := by
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  have h := finite_event_phase_schedule_cast
    (FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels P (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key)))
    (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels P (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key)))
    (physicalFullKeyCoefficientPhase Cb kb ζ coeff)
    (physical_small_selected_fine_big_steps (physicalSelectedSmallArrays i ds)).symm x
    (physicalSelectedPlannedPathEquiv C k i ds
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
  exact h.trans (physical_full_key_coefficient_path Cb kb ζ coeff (physicalSelectedPlannedKey i ds)
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
end Selected
end Bounty
end
section
open scoped Classical
namespace Bounty
section Selected
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
  (ω : ∀ key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n),
    SharedActiveLabels (fun g => P g)
      (fun g => physicalFullSharedIndices (ell := ell) (C key.2.1 g)) →
    PhysicalAuxLabels P (C key.2.1) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (W : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_effective_signed_weight
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalEffectivePlanSignedWeight C k B ω β retention ρ W
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).1
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).2 x
      (physicalSelectedEffectivePathEquiv C k i ds x p) =
    physicalFullSignedWeight (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
      (fun j => ω (physicalSelectedPlannedKey i ds j)) β retention ρ W
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p := by
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  have h := physical_full_signed_weight_schedule_cast Cb kb ω β retention ρ W
    (physical_small_selected_fine_big_steps (physicalSelectedSmallArrays i ds)).symm x
    (physicalSelectedPlannedPathEquiv C k i ds
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
  exact h.trans (physical_full_key_signed_weight Cb kb (physicalSelectedPlannedKey i ds)
    ω β ρ W retention ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
end Selected
end Bounty
end
section
open scoped Classical
namespace Bounty
section Selected
variable {S I : Type} [Fintype S] {Ps : S → Finset ℕ}
  {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : Fin n → I → ℤ)
  (i : Fin n → I) {Cs : Fin n → S → Finset (Fin J)}
  (ds : PhysicalGroupSelectedData Ps ell Cs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_effective_terminal
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C (i j) g)) B
      (fun j _ => PhysicalAuxLabels P (C (i j)))
      (fun j => physicalFullEdgeDelta (C (i j)) (physicalSelectedPlannedMultiplier k i ds j))
      (fun j => physicalFullEdgeD (C (i j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalEffectivePlanTerminal C k B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).1
      (physicalSmallSelectedFinePlanEquiv (physicalSelectedSmallArrays i ds)).2 x
      (physicalSelectedEffectivePathEquiv C k i ds x p) =
    physicalFullPathTerminal (fun j => C (i j)) (physicalSelectedPlannedMultiplier k i ds)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p := by
  let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) => C key.2.1
  let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) =>
    k key.1 key.2.1 * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  have h := physical_full_terminal_schedule_cast Cb kb
    (physical_small_selected_fine_big_steps (physicalSelectedSmallArrays i ds)).symm x
    (physicalSelectedPlannedPathEquiv C k i ds
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
  exact h.trans (physical_full_key_path_terminal Cb kb (physicalSelectedPlannedKey i ds)
     ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p)
end Selected
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_coefficient
    (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (cut : ℕ → Fin M → Finset (Fin J))
    (hencode : ∀ i, PhysicalMarkRowEncoding
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
      (physicalSelectedFineTag (n + 1) i) (cut i) (cut (i + 1)))
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
    let kn := physicalRootPlanMultiplier groups patterns C hC k pl
    physicalEffectivePlanCoefficientPhase
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      pl.1 pl.2 x (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) =
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P (e.symm g).val) => p.val)
        (fun j g => physicalFullSharedIndices (Cn j g)) B
        (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
        (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j)))
      (fullPermutationMixedEventTarget (fun g (p : P (e.symm g).val) => p.val)
        (fun j g => physicalFullSharedIndices (Cn j g)) B
        (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
        (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j)))
      (physicalFullCoefficientPhase Cn kn cut (fun _ => 0)
        (fun j => physicalGroupReindexedCoefficient e
          (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
          (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ pl j)))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x path := by
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  have hc := physical_effective_coefficient_plan_cast
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physical_root_selected_small_plan groups patterns C hC pl) x
    (physicalSelectedEffectivePathEquiv
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
      (physicalRootSmallPlanPattern groups patterns C hC pl)
      (physicalRootSmallPlanSmallData groups patterns C hC pl) x path)
  have hs := physical_selected_effective_coefficient
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
    (physicalRootSmallPlanPattern groups patterns C hC pl)
    (physicalRootSmallPlanSmallData groups patterns C hC pl)
    (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) x path
  have hK : (fun j => physicalRootKeyCoefficient groups e patterns C hC ζ k K θ
      (physicalSelectedPlannedKey (physicalRootSmallPlanPattern groups patterns C hC pl)
        (physicalRootSmallPlanSmallData groups patterns C hC pl) j)) =
      (fun j => physicalGroupReindexedCoefficient e
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
        (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ pl j)) := by
    funext j
    exact physical_root_key_coefficient groups e patterns C hC ζ k K θ pl j
  erw [hK] at hs
  exact hc.trans (hs.trans (physical_full_coefficient_phase_edge_cut Cn kn cut hencode
    (fun _ => 0) (fun j => physicalGroupReindexedCoefficient e
      (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val g.val)
      (physicalRootPlanBigCoefficient groups patterns C hC ζ k K θ pl j))
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x path).symm)
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_signed_weight
    (V : Fin N → ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
    (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
    let kn := physicalRootPlanMultiplier groups patterns C hC k pl
    physicalEffectivePlanSignedWeight
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β retention ρ (fun g => V (e.symm g).val)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) =
    physicalOriginalFineWeight Cn kn
      (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cn j) aux)
      β retention ρ (fun g => V (e.symm g).val) x path := by
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  have hc := physical_effective_signed_weight_plan_cast
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β retention ρ (fun g => V (e.symm g).val)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physical_root_selected_small_plan groups patterns C hC pl) x
    (physicalSelectedEffectivePathEquiv
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
      (physicalRootSmallPlanPattern groups patterns C hC pl)
      (physicalRootSmallPlanSmallData groups patterns C hC pl) x path)
  have hs := physical_selected_effective_signed_weight
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
    (physicalRootSmallPlanPattern groups patterns C hC pl)
    (physicalRootSmallPlanSmallData groups patterns C hC pl)
    (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β retention ρ (fun g => V (e.symm g).val) x path
  exact hc.trans (hs.trans (physical_original_full_signed_weight Cn kn
    (fun j _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cn j) aux)
    β retention ρ (fun g => V (e.symm g).val) x path).symm)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_terminal
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell)
        (C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val)
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      (fun j => physicalFullEdgeDelta
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
        (physicalRootPlanMultiplier groups patterns C hC k pl j))
      (fun j => physicalFullEdgeD
        (fun g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x) :
    physicalEffectivePlanTerminal
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x
      (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x path) =
    physicalFullPathTerminal
      (fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val)
      (physicalRootPlanMultiplier groups patterns C hC k pl) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x path := by
  have hc := physical_effective_terminal_plan_cast
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physical_root_selected_small_plan groups patterns C hC pl) x
    (physicalSelectedEffectivePathEquiv
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
      (physicalRootSmallPlanPattern groups patterns C hC pl)
      (physicalRootSmallPlanSmallData groups patterns C hC pl) x path)
  exact hc.trans (physical_selected_effective_terminal
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val)
    (physicalRootSmallPlanPattern groups patterns C hC pl)
    (physicalRootSmallPlanSmallData groups patterns C hC pl) x path)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Integrand
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveIntegrand
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) : ℂ :=
  physicalEffectivePlanSignedWeight (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β retention ρ (fun g => V (e.symm g).val)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x path *
  physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalGroupResidueVector r) pl.1 pl.2 x path *
  physicalEffectivePlanCoefficientPhase (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x path *
  f (physicalEffectivePlanTerminal (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x path)
end Integrand
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Root
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Sum
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectivePathSum
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cn := fun j g => C (physicalRootSmallPlanPattern groups patterns C hC pl j).val (e.symm g).val
  let kn := physicalRootPlanMultiplier groups patterns C hC k pl
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2))
    (fun g (p : P (e.symm g).val) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
    (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
    (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))
  let _ := finiteEventPathFintype (FullPermutationMixedEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))) (fullPermutationMixedEventTarget (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x
  let _ : Fintype (PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) :=
    Fintype.ofEquiv (FullPermutationMixedPath (fun g (p : P (e.symm g).val) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (Cn j g)) B
      (fun j _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cn j))
      (fun j => physicalFullEdgeDelta (Cn j) (kn j)) (fun j => physicalFullEdgeD (Cn j))
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) x)
      (physicalRootSelectedEffectivePathEquiv groups e patterns C hC k pl x)
  ∑ path : PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x,
    physicalRootEffectiveIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ f x path
end Sum
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
theorem physical_root_group_pools_disjoint
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) :
    ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val) := by
  intro s g
  apply hdis
  intro he
  apply (e.symm g).property
  simpa only [← he] using s.property
end Numbered
end Bounty
end
section
open Finset Classical
namespace Bounty
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Action
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectivePhase
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
    k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  physicalFullHistoryPhase Cb kb (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β ρ (fun g => V (e.symm g).val) steps x path *
  physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalGroupResidueVector r) pl.1 pl.2 x path *
  physicalEffectivePlanCoefficientPhase (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_path_action
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
    k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  physicalRootEffectivePathSum groups e patterns C hC k pl V q ζ K r θ β retention ρ f x =
  fullPermutationMixedPathAction (fun g (p : P (e.symm g).val) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key))
    (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) steps
    (physicalRootEffectivePhase groups e patterns C hC k pl V q ζ K r θ β ρ) f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  unfold physicalRootEffectivePathSum fullPermutationMixedPathAction finiteEventPathAction
  dsimp only
  apply Finset.sum_congr
  · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
  · intro path _
    unfold physicalRootEffectiveIntegrand physicalRootEffectivePhase physicalEffectivePlanSignedWeight
      physicalFullSignedWeight physicalEffectivePlanTerminal physicalFullPathTerminal
    dsimp only
    ring
end Action
end Bounty
end
section
open scoped Classical
namespace Bounty
section Planned
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_eq_planned_action
    (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
    (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  physicalRootEffectivePathSum groups e patterns C hC k pl V q ζ K r θ β retention ρ f x =
  physicalMixedPlannedBigAction (fun g (p : P (e.symm g).val) => p.val)
    (fun (i : patterns) g => physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val)) B
    (fun (i : patterns) => PhysicalAuxLabels (fun g => P (e.symm g).val) (fun g => C i.val (e.symm g).val))
    (fun (j : Fin (n + 1)) (i : patterns) => physicalMixedEdgeDelta (fun g => C i.val (e.symm g).val) (k (n - j.val) i.val))
    (fun _ (i : patterns) => physicalMixedEdgeD (fun g => C i.val (e.symm g).val))
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
    (fun y path => physicalRootEffectivePhase groups e patterns C hC k pl V q ζ K r θ β ρ y
          ((physicalMixedEffectiveBigPathEquiv
            (Ps := fun s : ↥groupsᶜ => P s.val) (P := fun g : Fin M => P (e.symm g).val)
            (J := J) (ell := ell) hPs hPb hdis
            (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
            (fun key => physicalSharedPrefix key.2.2.1)
            (fun key => k (n - key.1.val) key.2.1.val) B
            (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2) y) path)) f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  have h := congrFun (physical_mixed_planned_effective_action
    hPs hPb hdis (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun (i : patterns) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C i.val (e.symm g).val) aux)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
    (fun y path => physicalRootEffectivePhase groups e patterns C hC k pl V q ζ K r θ β ρ y
          ((physicalMixedEffectiveBigPathEquiv
            (Ps := fun s : ↥groupsᶜ => P s.val) (P := fun g : Fin M => P (e.symm g).val)
            (J := J) (ell := ell) hPs hPb hdis
            (fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val)
            (fun key => physicalSharedPrefix key.2.2.1)
            (fun key => k (n - key.1.val) key.2.1.val) B
            (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2) y) path)) f) x
  simp only [Equiv.apply_symm_apply] at h
  exact (physical_root_effective_path_action groups e patterns C hC k pl V q ζ K r θ β retention ρ f x).trans h.symm
end Planned
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_cut_zero {N J n : ℕ}
    (C : Fin n → Fin N → Finset (Fin J)) :
    physicalSelectedFineCut C 0 = (fun _ => ∅) := by
  simp [physicalSelectedFineCut]
section Numbered
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (p : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
end Numbered
end Bounty
end
section
open scoped Classical
namespace Bounty
section Factor
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveRemainder
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) => fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
    k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  physicalFullHistoryPhase Cb kb (fun (key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1))) _ aux => physicalAuxMass (fun g => V (e.symm g).val) (fun g => C key.2.1.val (e.symm g).val) aux) β ρ (fun g => V (e.symm g).val) steps x path *
  physicalEffectivePlanCoefficientPhase (fun (i : patterns) g => C i.val (e.symm g).val) (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun _ => 0) (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x path
end Factor
end Bounty
end
end
