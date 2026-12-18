import Conjectures.Erdos.P1057.Part060

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_harmonic_cutoff_energy {c : ℝ} (hc : 0 < c)
    (J ell : ℕ) (Cb Ce : ℝ) :
    ∃ T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (cut : groups → Finset (Fin J)) (big : Finset groups) (g : groups) (κ : ℕ),
      ell+(cut g).card = κ+1 → g ∉ big →
      ∀ (b₀ b₁ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) → (∀ l, ‖b₁ l‖ ≤ L^Cb) →
      ∀ (pool : Finset ℕ), (∀ j : groups, candidatePBand (c*L) j.val ⊆ pool) →
      ∀ (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₀ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → α₁ n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β₁ n = 0) →
      (∀ n, ‖α₀ n‖ ≤ L^Ce) → (∀ n, ‖β₀ n‖ ≤ L^Ce) → (∀ n, ‖γ₀ n‖ ≤ L^Ce) →
      (∀ n, ‖α₁ n‖ ≤ L^Ce) → (∀ n, ‖β₁ n‖ ≤ L^Ce) → (∀ n, ‖γ₁ n‖ ≤ L^Ce) →
      ∀ Y : ℝ, 1 ≤ Y → log Y ≤ 6*L → ∀ δ : ℤ,
      let P := fun j : groups => candidatePBand (c*L) j.val
      let mass := fun j : groups => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : groups => ell+(cut j).card
      let energy := fun (F : ℕ → ℂ) (s : ℤ) =>
        ∑ n ∈ harmonicCommonSupport Y,
          ‖(harmonicCommonCutoff (((n+s : ℤ) : ℝ)/Y) : ℂ)*F (n+s).natAbs‖^2
      ((8/Y)*sqrt (energy (selectedMarkedEndpoint P (1/2) mass marks big b₀ pool α₀ β₀ γ₀) 0)*
        sqrt (energy (selectedMarkedEndpoint P (1/2) mass marks big b₁ pool α₁ β₁ γ₁) δ) ≤ L^T) ∧
      ((8/Y)*sqrt (energy (selectedPeeledEndpoint P (1/2) mass marks g κ big b₀ pool α₀ β₀ γ₀) 0)*
        sqrt (energy (selectedPeeledEndpoint P (1/2) mass marks g κ big b₁ pool α₁ β₁ γ₁) δ) ≤ L^T) := by
  classical
  obtain ⟨v,m,hv,_hm,hmarked⟩ := exists_candidate_marked_error_inputs hc (ell+J)
  obtain ⟨_,vmax,_,_,hpoolData⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨2*m+2*Cb+6*Ce+32,?_⟩
  filter_upwards [hmarked,hpoolData,eventually_harmonic_common_energy_polynomial,
    eventually_weighted_reciprocal_squares_le (by norm_num : (0 : ℝ) < 1/10) 5 0,
    eventually_ge_atTop (max (3 : ℝ) (max (log 5+2) (max (1+14/v) vmax)))]
    with L hmarkL hpoolL hscalar hsquare hL
  intro groups hgroups cut big g κ hκ hg b₀ b₁ hb₀ hb₁ pool hpool
    α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ Y hY hlogY δ
  dsimp only
  let P := fun j : groups => candidatePBand (c*L) j.val
  let mass := fun j : groups => ∑ p ∈ P j, 1/(p : ℝ)
  let marks := fun j : groups => ell+(cut j).card
  let N := ⌈4*exp 2*Y⌉₊
  let M := (markedDivisorBound (1/2) v (ell+J))^Fintype.card groups
  let E := (M*L^Cb)^2*((L^Ce*L^Ce*L^Ce)^2*(N : ℝ)*(1+log (N : ℝ))^15)
  let energy := 2*((N : ℝ)/(Y/8))*(1+log (N : ℝ))^15
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hlogc : log 5+2 ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hcoef : 1+14/v ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hvmax : vmax ≤ L :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hmass : ∀ j, v ≤ mass j := (hmarkL groups hgroups).2
  have hM : M ≤ L^m := (hmarkL groups hgroups).1
  have hM0 : 0 ≤ M := pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound (1/2) v (ell+J))) _
  have hlog0 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have he0 : 0 ≤ energy := by dsimp only [energy]; positivity
  have he : energy ≤ L^(31 : ℝ) := hscalar Y hY hlogY
  have hlogN : log (N : ℝ) ≤ 7*L := by
    have h := (harmonic_common_window_ceiling_bounds hY).2.2
    dsimp only [N]
    linarith
  have hfactor : (1+2*log (N : ℝ)/v)^2 ≤ L^(4 : ℝ) := by
    have hz : 1+2*log (N : ℝ)/v ≤ L*L := by
      calc
        _ ≤ 1+2*(7*L)/v := by gcongr
        _ = 1+(14/v)*L := by ring
        _ ≤ L+(14/v)*L := add_le_add hL1 le_rfl
        _ = (1+14/v)*L := by ring
        _ ≤ L*L := mul_le_mul_of_nonneg_right hcoef hL0.le
    calc
      _ ≤ (L*L)^2 := pow_le_pow_left₀ (by positivity) hz 2
      _ = _ := by norm_num [pow_two]; ring
  have hmassUpper : mass g ≤ L := ((hpoolL.2.2.2.2.2 g.val (hgroups g.property)).2.1).trans hvmax
  have hfactorMass : (1+2*log (N : ℝ)/v)^2*(∑ p ∈ P g, 1/(p : ℝ)) ≤ L^(5 : ℝ) := by
    calc
      _ ≤ L^(4 : ℝ)*L := mul_le_mul hfactor hmassUpper (by positivity) (rpow_nonneg hL0.le _)
      _ = _ := by norm_num [pow_succ]
  have hsq : (1+2*log (N : ℝ)/v)^2*(∑ p ∈ P g, 1/(p : ℝ)^2) ≤ 1 := by
    simpa only [neg_zero,rpow_zero] using hsquare (P g) _ (sq_nonneg _) hfactorMass
      (fun p hp => ((hpoolL.2.2.2.2.2 g.val (hgroups g.property)).2.2 p hp).2.1.le)
  have hprime : ∀ j p, p ∈ P j → p.Prime := by
    intro j p hp
    exact ((hpoolL.2.2.2.2.2 j.val (hgroups j.property)).2.2 p hp).1
  have hdis : Pairwise (fun j j' => Disjoint (P j) (P j')) := by
    intro j j' hne
    exact hpoolL.2.2.2.2.1 (by intro heq; exact hne (Subtype.ext heq))
  have hmarks : ∀ j, marks j ≤ ell+J := fun j => Nat.add_le_add_left
    (by simpa only [Fintype.card_fin] using card_le_univ (cut j)) ell
  have hendpoint (b : GroupMarkedLists (fun j : big => P j.val) (fun j : big => marks j.val) → ℂ)
      (hb : ∀ l, ‖b l‖ ≤ L^Cb) (α β γ : ℕ → ℂ)
      (hαfree : ∀ n, ¬ Disjoint n.primeFactors pool → α n = 0)
      (hβfree : ∀ n, ¬ Disjoint n.primeFactors pool → β n = 0)
      (hα : ∀ n, ‖α n‖ ≤ L^Ce) (hβ : ∀ n, ‖β n‖ ≤ L^Ce) (hγ : ∀ n, ‖γ n‖ ≤ L^Ce)
      (s : ℤ) :
      (∑ n ∈ harmonicCommonSupport Y, ‖(harmonicCommonCutoff (((n+s : ℤ) : ℝ)/Y) : ℂ)*
        selectedMarkedEndpoint P (1/2) mass marks big b pool α β γ (n+s).natAbs‖^2) ≤ 4*E ∧
      (∑ n ∈ harmonicCommonSupport Y, ‖(harmonicCommonCutoff (((n+s : ℤ) : ℝ)/Y) : ℂ)*
        selectedPeeledEndpoint P (1/2) mass marks g κ big b pool α β γ (n+s).natAbs‖^2) ≤ 4*E := by
    have hm := selected_marked_endpoint_energy P (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1) hv mass marks (ell+J) hmass hmarks big b
      (rpow_nonneg hL0.le Cb) hb pool α β γ
      (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce)
      hα hβ hγ (Icc 1 N) N (fun n hn => (mem_Icc.mp hn).2)
    have hd := selected_four_convolution_error_energy P (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1) hv mass marks (ell+J) hmass hmarks hprime hdis
      g κ hκ big hg b (rpow_nonneg hL0.le Cb) hb pool hpool α β γ hαfree hβfree
      (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce)
      hα hβ hγ (Icc 1 N) N (fun n hn => ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩)
    have hd' : (∑ n ∈ Icc 1 N, ‖selectedMarkedEndpoint P (1/2) mass marks big b pool α β γ n-
        selectedPeeledEndpoint P (1/2) mass marks g κ big b pool α β γ n‖^2) ≤ E := by
      apply hd.trans
      calc
        _ = E*((1+2*log (N : ℝ)/v)^2*∑ p ∈ P g, 1/(p : ℝ)^2) := by dsimp only [E,M]; ring
        _ ≤ E*1 := mul_le_mul_of_nonneg_left hsq hE0
        _ = E := mul_one _
    constructor
    · exact (harmonic_common_cutoff_energy_le hY0 _ s _).trans (hm.trans (by linarith))
    · apply (harmonic_common_cutoff_energy_le hY0 _ s _).trans
      have hp := finite_replacement_energy (Icc 1 N)
        (selectedMarkedEndpoint P (1/2) mass marks big b pool α β γ)
        (selectedPeeledEndpoint P (1/2) mass marks g κ big b pool α β γ)
      exact hp.trans (by linarith)
  have h₀ := hendpoint b₀ hb₀ α₀ β₀ γ₀ hα₀free hβ₀free hα₀ hβ₀ hγ₀ 0
  have h₁ := hendpoint b₁ hb₁ α₁ β₁ γ₁ hα₁free hβ₁free hα₁ hβ₁ hγ₁ δ
  have hbudget : (8/Y)*(4*E) ≤ L^(2*m+2*Cb+6*Ce+32) := by
    calc
      _ = 2*(M*L^Cb)^2*(L^Ce*L^Ce*L^Ce)^2*energy := by
        dsimp only [E,energy]
        simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
        ring
      _ ≤ 3*(M*L^Cb)^2*(L^Ce*L^Ce*L^Ce)^2*energy := by gcongr; norm_num
      _ ≤ _ := selected_peel_harmonic_power hL3 hM0 hM he0 he
  have hpair {A B : ℝ} (hA : A ≤ 4*E) (hB : B ≤ 4*E) :
      (8/Y)*sqrt A*sqrt B ≤ L^(2*m+2*Cb+6*Ce+32) := by
    apply le_trans _ hbudget
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ sqrt (4*E)*sqrt (4*E) := mul_le_mul (sqrt_le_sqrt hA) (sqrt_le_sqrt hB)
        (sqrt_nonneg _) (sqrt_nonneg _)
      _ = 4*E := mul_self_sqrt (by positivity)
  exact ⟨hpair h₀.1 h₁.1,hpair h₀.2 h₁.2⟩
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_cell_minor_bound {c : ℝ} (hc : 0 < c) (J : ℕ) (Rsave : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      ∀ (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex S J ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (k : ℤ)
        (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ),
        (∀ a, ‖bA a‖ ≤ 1) → (∀ b, ‖bB b‖ ≤ 1) →
      ∀ HA HB : ℝ, 0 ≤ HA → 0 ≤ HB →
        (∀ a, bA a ≠ 0 → HA ≤ (∏ i, (a i).val : ℕ)) →
        (∀ b, bB b ≠ 0 → HB ≤ (∏ i, (b i).val : ℕ)) →
      ∀ θ, θ ∉ productMajorArcSet k L q HA HB →
        ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-Rsave) := by
  obtain ⟨κ, _, hatom⟩ := exists_candidate_subset_atom_inputs hc J
  let q₀ := max 0 (2*κ+2+2*(Rsave+3)+3)
  have hq₀ : 0 ≤ q₀ := le_max_left _ _
  refine ⟨q₀+1, by positivity, ?_⟩
  filter_upwards [hatom,
    eventually_candidate_subset_product_range hc (ε := 1) (by norm_num) J,
    eventually_mul_rpow_le_exp_rpow q₀ 2 (c := (1/10 : ℝ)) (by norm_num),
    eventually_ge_atTop (512 : ℝ)] with L ha hrange hlarge hL
  intro S hS P V ell probes r t A B hA hAne hB hBne hU hAB k bA bB hbA hbB
    HA HB hHA hHB hcellA hcellB θ hminor
  have hrangeA := hrange S hS ell probes r A hA hAne
  have hrangeB := hrange S hS ell probes t B hB hBne
  have hposA (a : ∀ i : A, P i.val.1) : 0 < ∏ i, (a i).val := by
    have hh := (Real.exp_pos _).trans_le (hrangeA a).1
    exact_mod_cast hh
  have hposB (b : ∀ i : B, P i.val.1) : 0 < ∏ i, (b i).val := by
    have hh := (Real.exp_pos _).trans_le (hrangeB b).1
    exact_mod_cast hh
  have hlogA (a : ∀ i : A, P i.val.1) : Real.log (∏ i, (a i).val : ℕ) ≤ L := by
    have hp : (0 : ℝ) < (∏ i, (a i).val : ℕ) := by exact_mod_cast hposA a
    simpa only [Real.log_exp, one_mul] using Real.log_le_log hp (hrangeA a).2
  have hlogB (b : ∀ i : B, P i.val.1) : Real.log (∏ i, (b i).val : ℕ) ≤ L := by
    have hp : (0 : ℝ) < (∏ i, (b i).val : ℕ) := by exact_mod_cast hposB b
    simpa only [Real.log_exp, one_mul] using Real.log_le_log hp (hrangeB b).2
  exact physical_aux_fourier_cell_minor_bound P V A B hU hAB k bA bB (ha S hS).1
    (fun _ => rfl) hbA hbB L κ q₀ Rsave HA HB hL hq₀ (le_max_right _ _)
    hHA hHB hposA hposB (fun a => hlarge.trans (hrangeA a).1)
    (fun b => hlarge.trans (hrangeB b).1) hlogA hlogB hcellA hcellB
    ((ha S hS).2 ell probes r A hA) ((ha S hS).2 ell probes t B hB) θ hminor
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_source_energy_of_self_cutoff {Y B : ℝ} (hY : 0 < Y)
    (Z a v : ℝ) (F : ℤ → ℂ)
    (hself : (8/Y)*sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2)*
      sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2) ≤ B) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ 8*Y*B := by
  have hE : 0 ≤ ∑ n ∈ harmonicCommonSupport Y,
      ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_assoc, mul_self_sqrt hE] at hself
  have hs : 8*(∑ n ∈ harmonicCommonSupport Y,
      ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2) ≤ B*Y := by
    apply (div_le_iff₀ hY).1
    simpa only [div_mul_eq_mul_div] using hself
  have hb := harmonic_cell_source_square_energy hY Z a v F
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_target_energy_of_self_cutoff {Y B : ℝ} (hY : 0 < Y)
    (b : ℝ) (F : ℤ → ℂ)
    (hself : (8/Y)*sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2)*
      sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2) ≤ B) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*B/8 := by
  rw [harmonic_cell_target_square_energy]
  have hE : 0 ≤ ∑ n ∈ harmonicCommonSupport Y,
      ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_assoc, mul_self_sqrt hE] at hself
  have hs : 8*(∑ n ∈ harmonicCommonSupport Y,
      ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2) ≤ B*Y := by
    apply (div_le_iff₀ hY).1
    simpa only [div_mul_eq_mul_div] using hself
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_single_energies_of_self_cutoff {Y L T : ℝ} (hY : 0 < Y) (hL : 8 ≤ L)
    (Z a b v : ℝ) (F : ℤ → ℂ)
    (hself : (8/Y)*sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2)*
      sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n:ℝ)/Y):ℂ)*F n‖^2) ≤ L^T) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^(T+1) ∧
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*L^(T+1) := by
  have hLp : 0 < L := by linarith
  have hpower : 8*Y*L^T ≤ Y*L^(T+1) := by
    rw [Real.rpow_add hLp,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hL (mul_nonneg hY.le (Real.rpow_nonneg hLp.le T))]
  refine ⟨(harmonic_source_energy_of_self_cutoff hY Z a v F hself).trans hpower,?_⟩
  apply (harmonic_target_energy_of_self_cutoff hY b F hself).trans
  apply le_trans _ hpower
  nlinarith [mul_nonneg hY.le (Real.rpow_nonneg hLp.le T)]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_four_box_integrated_tail_shifted {Y : ℝ} (hY : 0 < Y)
    (a b R E w : ℝ) (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (henergy : ∀ u, (∫ s in Set.Icc a b,
      ‖(∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
        (∑ a ∈ A, α a * harmonicMellinWeight (s+w+2*Real.pi*u) a) *
        (∑ b ∈ B, β b * harmonicMellinWeight (s+w+2*Real.pi*u) b) *
        (∑ c ∈ C, γ c * harmonicMellinWeight (s+w+2*Real.pi*u) c)‖^2) ≤ E) :
    IntegrableOn (fun s => ‖harmonicNormalizedFourBoxError Y (s+w) R D A B C δ α β γ‖^2)
      (Set.Icc a b) ∧
    (∫ s in Set.Icc a b, ‖harmonicNormalizedFourBoxError Y (s+w) R D A B C δ α β γ‖^2) ≤
      (∫ u in {u : ℝ | R < ‖u‖}, ‖harmonicWindowLogFourier u‖)^2 * E := by
  let P : ℝ → ℂ := fun s =>
    (∑ d ∈ D, δ d * harmonicMellinWeight (s+w) d) *
      (∑ a ∈ A, α a * harmonicMellinWeight (s+w) a) *
      (∑ b ∈ B, β b * harmonicMellinWeight (s+w) b) *
      (∑ c ∈ C, γ c * harmonicMellinWeight (s+w) c)
  let M : ℝ := (∑ d ∈ D, ‖δ d‖) * (∑ a ∈ A, ‖α a‖) *
    (∑ b ∈ B, ‖β b‖) * (∑ c ∈ C, ‖γ c‖)
  have hP : Continuous P := by dsimp [P,harmonicMellinWeight]; fun_prop
  have hPM (s : ℝ) : ‖P s‖ ≤ M := by
    have hb (S : Finset ℕ) (f : ℕ → ℂ) (hS : ∀ n ∈ S, 0 < n) :
        ‖∑ n ∈ S, f n * harmonicMellinWeight (s+w) n‖ ≤ ∑ n ∈ S, ‖f n‖ := by
      simpa only [mul_comm,div_one] using finite_mellin_norm_le_mass S f (s+w) 1
        zero_lt_one (fun n hn => by exact_mod_cast (Nat.succ_le_iff.mpr (hS n hn)))
    dsimp only [P,M]
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hb D δ hD) (hb A α hA)
      (norm_nonneg _) (by positivity)) (hb B β hB) (norm_nonneg _) (by positivity))
      (hb C γ hC) (norm_nonneg _) (by positivity)
  have he : ∀ u, (∫ s in Set.Icc a b, ‖P (s+2*Real.pi*u)‖^2) ≤ E := by
    intro u
    simpa only [P,add_right_comm] using henergy u
  have ht := harmonic_window_tail_square a b Y R hP (show 0 ≤ M by dsimp [M]; positivity) hPM he
  have hid (s : ℝ) : (∫ u in {u : ℝ | R < ‖u‖},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        P (s+2*Real.pi*u)) = harmonicNormalizedFourBoxError Y (s+w) R D A B C δ α β γ := by
    simpa only [P,add_right_comm] using
      (harmonic_normalized_four_box_error_eq_tail hY (s+w) R D A B C δ α β γ hD hA hB hC).symm
  simpa only [hid] using ht
end Bounty
end
section
open scoped Classical
namespace Bounty
section General
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullSignedWeight (steps : List (Option (I ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) : ℂ :=
    (finiteEventPathWeight (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ω (fun g p => β g p / V g) retention ρ V)
      steps x p : ℂ) * physicalFullHistoryPhase C k ω β ρ V steps x p
end General
section Original
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_full_signed_weight
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalOriginalFineWeight C k ω β retention ρ V x p =
      physicalFullSignedWeight C k ω β retention ρ V
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p :=
  physical_original_weight_history C k ω β retention ρ V x p
end Original
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_aux_local_energy_decay
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (Z a b v : ℝ) (F₀ G₀ : ℤ → ℂ) {L q K HA HB Y E D : ℝ}
    (hk : k ≠ 0) (hL : 5 ≤ L) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hkB : (k.natAbs : ℝ) ≤ L^K) (hHA : 0 < HA) (hHB : 0 < HB)
    (hY : 0 < Y) (hscale : L^q ≤ HA*HB)
    (hf : (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F₀ n‖^2) ≤ Y*L^E)
    (hg : (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b G₀ n‖^2) ≤ Y*L^E)
    (hminor : ∀ θ, θ ∉ productMajorArcSet k L q HA HB →
      ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-(D+E+1)))
    (hlocal : ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^(K+q) → ∀ u : ℤ,
      (∫ x in Set.Icc
        ((u : ℝ)/r-1/(|(k : ℝ)| *(HA*HB)/L^q))
        ((u : ℝ)/r+1/(|(k : ℝ)| *(HA*HB)/L^q)),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F₀) x‖^2) ≤ Y*L^(-((2*D+E+2)+2*q+K+1))) :
    ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ)*
        bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
        harmonicCellPairing Y Z a b v
          (k*(∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)) F₀ G₀‖ ≤ Y*L^(-D) := by
  simp_rw [harmonic_cell_pairing_eq_masked_sum hY]
  exact physical_aux_shift_local_energy_decay P V A B hU hAB k bA bB hV hMass hA hB
    (harmonicCommonSupport Y) (harmonicCommonSupport Y)
    (harmonicCellSource Y Z a v F₀) (harmonicCellTarget Y b G₀)
    hk hL hq hK hkB hHA hHB hY.le hscale hf hg hminor hlocal
end Bounty
end
section
open Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_source_mellin_polynomial {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (a v t c : ℝ) (F : ℤ → ℂ) :
    (Y : ℂ)⁻¹ * localMellinPolynomial ((harmonicCommonSupport Y).image Int.natAbs)
      (fun n => harmonicCellSource Y Z a v F n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) t =
      physicalMellinPhase v Z * ∑ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
          physicalMellinPhase (t-a-v) n *
          Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ)) := by
  unfold localMellinPolynomial
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro n hn
  exact normalized_harmonic_source_factor hY hZ a v t c F
    (harmonic_common_natural_support_bound hY hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_source_mellin_norm_sq {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (a v t c : ℝ) (F : ℤ → ℂ) :
    ‖localMellinPolynomial ((harmonicCommonSupport Y).image Int.natAbs)
      (fun n => harmonicCellSource Y Z a v F n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) t‖^2 =
      Y^2 * ‖∑ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
          physicalMellinPhase (t-a-v) n *
          Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))‖^2 := by
  have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have he := congrArg (fun z : ℂ => ‖(Y : ℂ)*z‖^2)
    (common_source_mellin_polynomial hY hZ a v t c F)
  simpa only [← mul_assoc, mul_inv_cancel₀ hYC, one_mul, norm_mul,
    physical_mellin_phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hY, mul_pow] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_source_mellin_energy (μ : Measure ℝ)
    {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (a v c : ℝ) (F : ℤ → ℂ) :
    (∫ t, ‖localMellinPolynomial ((harmonicCommonSupport Y).image Int.natAbs)
      (fun n => harmonicCellSource Y Z a v F n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) t‖^2 ∂μ) =
      Y^2 * ∫ t, ‖∑ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
          physicalMellinPhase (t-a-v) n *
          Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))‖^2 ∂μ := by
  simp_rw [common_source_mellin_norm_sq hY hZ a v _ c F]
  exact integral_const_mul _ _
end Bounty
end
section
open Finset
namespace Bounty
section Sum
variable {I : Type*} {N J ell r B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (phase : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (pattern : Fin (r + 1) → patterns) (k : ℕ → I → ℤ) (q : ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ)
  (S : Finset (PhysicalSelectedData P ell (fun j => C (pattern j).val)))
  (mask : PhysicalSelectedData P ell (fun j => C (pattern j).val) → ℂ)
end Sum
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullCoefficientPhase (tag : Option (Fin (n + 1) ⊕ Fin n))
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) : ℂ :=
  physicalLocalCoefficientPhase C k cut ζ K tag (fullActiveInitialLedger x, x) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_coefficient_forgets_ledger
    (tag : Option (Fin (n + 1) ⊕ Fin n))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalLocalCoefficientPhase C k cut ζ K tag s e =
      physicalFullCoefficientPhase C k cut ζ K tag s.2 e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_coefficient_full_phase
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalOriginalCoefficientPhase C k cut ζ K x p =
      finiteEventLocalPhase (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
        (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
          (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (physicalFullCoefficientPhase C k cut ζ K)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p := by
  let E := FullPermutationMixedEvent (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let target := fullPermutationMixedEventTarget (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let update := fullMixedLedgerUpdate (J := Fin (n + 1)) (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)) (fun j => physicalFullEdgeD (ell := ell) (C j))
  let steps := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
  let lift := (finiteLedgerEventPathEquiv E target update steps (fullActiveInitialLedger x) x).symm p
  change finiteEventLocalPhase (fun tag (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val)
      (M := fun _ => J + ell) B) => E tag s.2)
    (finiteLedgerEventTarget E target update)
    (fun tag s e => physicalLocalCoefficientPhase C k cut ζ K tag s e)
    steps (fullActiveInitialLedger x, x) lift =
      finiteEventLocalPhase E target (physicalFullCoefficientPhase C k cut ζ K) steps x p
  simp_rw [physical_local_coefficient_forgets_ledger]
  exact (finite_ledger_event_local_phase E target update
    (fun tag y e => physicalFullCoefficientPhase C k cut ζ K tag y e)
    steps (fullActiveInitialLedger x) x lift).trans
      (congrArg (finiteEventLocalPhase E target (physicalFullCoefficientPhase C k cut ζ K) steps x)
        ((finiteLedgerEventPathEquiv E target update steps (fullActiveInitialLedger x) x).apply_symm_apply p))
end Full
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_eventual_component_thresholds {ι : Type*} [Finite ι]
    (P : ι → ℝ → ℕ → ℝ → Prop)
    (hP : ∀ i, ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∃ J : ℕ, ∀ j : ℕ, J < j → ∀ᶠ L : ℝ in atTop, P i S j L) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∃ J : ℕ, ∀ j : ℕ, J < j → ∀ᶠ L : ℝ in atTop, ∀ i, P i S j L := by
  choose s hs h using hP
  obtain ⟨S₁,hS₁⟩ := Finite.exists_le s
  refine ⟨max 0 S₁, le_max_left _ _, ?_⟩
  intro S hS
  have hall (i : ι) := h i S ((hS₁ i).trans ((le_max_right _ _).trans hS))
  choose j hj using hall
  obtain ⟨J,hJ⟩ := Finite.exists_le j
  refine ⟨J, ?_⟩
  intro n hn
  exact Filter.eventually_all.mpr (fun i => hj i n ((hJ i).trans_lt hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateAmbientLargeSComponentBounds : Prop :=
  ∀ (c q : ℝ) (r : ℕ), 0<c → 0<r → 0≤q → q<1 →
    (11/5 : ℝ)*(r : ℝ)*c=1 →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      (∀ i : Fin N, ∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S →
        ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ᶠ L : ℝ in atTop,
          |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) (reciprocalGrid b (1/2-κ) N i) L S
            (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
            (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
              candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) ∧
      (∃ S₀ : ℝ, 0≤S₀ ∧ ∀ S : ℝ, S₀≤S →
        ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ᶠ L : ℝ in atTop,
          |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) κ L S| ≤
              candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_ambient_components_of_large_s_bounds
    (hlarge : CandidateAmbientLargeSComponentBounds) : CandidateAmbientComponentBounds := by
  intro c q r hc hr hq0 hq1 hcenter κ b N hκ hκmax hb hbq hN
  obtain ⟨hrough,hprime⟩ := hlarge c q r hc hr hq0 hq1 hcenter κ b N hκ hκmax hb hbq hN
  let P : Option (Fin N) → ℝ → ℕ → ℝ → Prop := fun i S j L =>
    match i with
    | none => |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r j) κ L S| ≤ candidateCoefficientWindowMass c L q r j*L^(-2 : ℝ)
    | some i => |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r j) (reciprocalGrid b (1/2-κ) N i) L S
        (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
        (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
          candidateCoefficientWindowMass c L q r j*L^(-2 : ℝ)
  have hall : ∀ i, ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      ∃ J : ℕ, ∀ j : ℕ, J < j → ∀ᶠ L : ℝ in atTop, P i S j L := by
    intro i
    cases i with
    | none => exact hprime
    | some i => exact hrough i
  obtain ⟨S,hS,hallS⟩ := finite_eventual_component_thresholds P hall
  obtain ⟨J,hJ⟩ := hallS S le_rfl
  refine ⟨S,hS,J,?_⟩
  intro j hj
  have hev := hJ j hj
  exact ⟨fun i => hev.mono (fun L hL => hL (some i)), hev.mono (fun L hL => hL none)⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Sum
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G] [Fintype I]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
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
theorem physical_mixed_paths_eq_original_big_paths (ks : List (Option (V ⊕ K)))
    (phase : ∀ s, FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks s → ℂ)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) r L x :
    let _ := physicalMixedSmallPlanFintype (Ps := Ps) (J := J) (ell := ell) (I := I) ks
    physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge ks phase F ((r, L), x) =
    ∑ pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks,
      physicalMixedPlannedBigAction n shared B A Δ D ω μ qghost ρ Vb ks L pl
        (fun y p =>
          (physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl y p : ℂ) *
          phase ((r, L), y) (physicalMixedPathPack n shared B A Δ D kbig ks r L y ⟨pl, p⟩) *
          F (finiteEventPathTerminal (PhysicalMixedWordEvent n shared B A Δ D)
            (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), y)
            (physicalMixedPathPack n shared B A Δ D kbig ks r L y ⟨pl, p⟩))) (fun _ => 1) x := by
  let _ := physicalMixedSmallPlanFintype (Ps := Ps) (J := J) (ell := ell) (I := I) ks
  let _ : ∀ pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks,
      Fintype (PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :=
    fun pl => physicalMixedPlannedBigPathFintype n shared B A Δ D ks L pl x
  let _ : ∀ tag s, Fintype (PhysicalMixedWordEvent (V := V) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype n shared B A Δ D
  let _ := finiteEventPathFintype (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x)
  unfold physicalMixedWordPathAction finiteEventPathAction
  rw [← (physicalMixedPathPackingEquiv n shared B A Δ D kbig ks r L x).symm.sum_comp]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro pl _
  unfold physicalMixedPlannedBigAction fullPermutationMixedPathAction finiteEventPathAction
  apply sum_congr
  · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
  · intro p _
    change ((finiteEventPathWeight _ _ _ ks ((r, L), x)
      (physicalMixedPathPack n shared B A Δ D kbig ks r L x ⟨pl, p⟩) : ℝ) : ℂ) * _ * _ = _
    rw [physical_mixed_planned_weight_factor]
    change ((physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl x p *
      physicalMixedPlannedBigWeight n shared B A Δ D ω μ qghost ρ Vb ks L pl x p : ℝ) : ℂ) * _ * _ =
      (physicalMixedPlannedBigWeight n shared B A Δ D ω μ qghost ρ Vb ks L pl x p : ℂ) * _ * 1
    simp only [Complex.ofReal_mul]
    ring_nf
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_eq_original_big_paths (ks : List (Option (V ⊕ K)))
    (phase : ∀ tag s, PhysicalMixedWordEvent (ell := ell) n shared B A Δ D tag s → ℂ)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) r L x :
    let _ := physicalMixedSmallPlanFintype (Ps := Ps) (J := J) (ell := ell) (I := I) ks
    finiteOperatorListAction
      (physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase) ks F ((r, L), x) =
    ∑ pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks,
      physicalMixedPlannedBigAction n shared B A Δ D ω μ qghost ρ Vb ks L pl
        (fun y p =>
          (physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl y p : ℂ) *
          finiteEventLocalPhase (PhysicalMixedWordEvent n shared B A Δ D)
            (physicalMixedWordTarget n shared B A Δ D kbig) phase ks ((r, L), y)
            (physicalMixedPathPack n shared B A Δ D kbig ks r L y ⟨pl, p⟩) *
          F (finiteEventPathTerminal (PhysicalMixedWordEvent n shared B A Δ D)
            (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), y)
            (physicalMixedPathPack n shared B A Δ D kbig ks r L y ⟨pl, p⟩))) (fun _ => 1) x := by
  rw [physical_mixed_word_eq_paths]
  exact physical_mixed_paths_eq_original_big_paths n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge ks _ F r L x
end Sum
end Bounty
end
section
open scoped Classical
namespace Bounty
section Planned
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
  (ω : ∀ i, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C i g)) → PhysicalAuxLabels P (C i) → ℝ)
  (μ : ∀ g, ↥(P g) → ℝ) (q : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_planned_effective_action
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (phase : ∀ x, PhysicalMixedPlannedBigPath (fun g (p : ↥(P g)) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i)) ks L pl x → ℂ)
    (f : PhysicalFullBoundedState P J ell B → ℂ) :
    physicalMixedPlannedBigAction (fun g (p : ↥(P g)) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i)) ω μ q ρ Vb ks L pl phase f =
    let Cb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1
    let db := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => physicalSharedPrefix key.2.2.1
    let kb := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => k key.1 key.2.1
    let steps := physicalMixedBigSteps ks L pl
    fullPermutationMixedPathAction (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels P (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key * (physicalSharedProduct (db key) : ℕ)))
      (fun key => physicalFullEdgeD (Cb key)) (fun key => ω key.2.1) μ q ρ Vb steps
      (fun x p => phase x ((physicalMixedEffectiveBigPathEquiv hPs hP hdis Cb db kb B steps x).symm p)) f := by
  exact physical_mixed_effective_big_path_action hPs hP hdis
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1)
    (fun key => physicalSharedPrefix key.2.2.1) (fun key => k key.1 key.2.1) B
    (fun key => ω key.2.1) μ q ρ Vb (physicalMixedBigSteps ks L pl) phase f
end Planned
end Bounty
end
section
open scoped Classical
namespace Bounty
variable {S I : Type} {Ps : S → Finset ℕ} {J ell n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallSelectedCoupledEquiv (C : I → S → Finset (Fin J))
    (hC : ∀ i g, C i g = ∅) (B : (Fin n → I) → Type) :
    (Σ i : Fin n → I, PhysicalGroupSelectedData Ps ell (fun j => C (i j)) × B i) ≃
    (Σ p : PhysicalMarkLists Ps J ell ×
      PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)),
      B (((physicalSmallSelectedPlanEquiv C hC).symm p).1)) :=
  ({ toFun := fun d => ⟨⟨d.1, d.2.1⟩, d.2.2⟩
     invFun := fun d => ⟨d.1.1, d.1.2, d.2⟩
     left_inv := by rintro ⟨_, _, _⟩; rfl
     right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl } :
    (Σ i : Fin n → I, PhysicalGroupSelectedData Ps ell (fun j => C (i j)) × B i) ≃
      (Σ d : PhysicalSmallSelectedChoices Ps ell n C, B d.1)).trans
    (Equiv.sigmaCongrLeft' (physicalSmallSelectedPlanEquiv C hC))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPathSmallPlanEquiv
    {N : ℕ} {P : Fin N → Finset ℕ} (small : Fin N → Prop)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : {g // small g}, C i.val g.val = ∅) :
    (PhysicalMarkLists P J ell ×
      (Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)) ≃
    (Σ p : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell ×
      PhysicalMixedSmallPlan (Ps := fun g : {g // small g} => P g.val)
        (J := J) (ell := ell) (I := patterns)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)),
      PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell
        (fun j g => C ((((physicalSmallSelectedPlanEquiv
          (fun (i : patterns) (g : {g // small g}) => C i.val g.val) hC).symm p).1 j).val)
          g.val)) :=
  (physicalPathGroupSplitEquiv small patterns C).trans
    (physicalSmallSelectedCoupledEquiv
      (fun (i : patterns) (g : {g // small g}) => C i.val g.val) hC
      (fun i => PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell
        (fun j g => C (i j).val g.val)))
end Bounty
end
section
namespace Bounty
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_steps_cast {ks ks' : List (Option (V ⊕ K))}
    (h : ks = ks') (L : PhysicalMarkLists Ps J ell)
    (p : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) :
    physicalMixedBigSteps ks' L
      (cast (congrArg (PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)) h) p) =
      physicalMixedBigSteps ks L p := by
  subst ks'
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_block_fine_steps_map {V' K' : Type}
    (bs : List (V × K)) (last : V) (f : V → V') (g : K → K') :
    (physicalBlockFineSteps bs last).map (Option.map (Sum.map f g)) =
      physicalBlockFineSteps (bs.map (fun b => (f b.1, g b.2))) (f last) := by
  simp [physicalBlockFineSteps, List.map_flatMap, List.flatMap_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_selected_arrays_cast {m n : ℕ} (h : m = n)
    (d : PhysicalSmallSelectedArrays Ps J ell m I) :
    cast (congrArg (fun n => PhysicalSmallSelectedArrays Ps J ell n I) h) d =
      ((fun j => d.1 (Fin.cast h.symm j)),
        (fun j => d.2.1 (Fin.cast (congrArg (fun n => n + 1) h.symm) j)),
        (fun j => d.2.2.1 (Fin.cast h.symm j)),
        (fun j => d.2.2.2 (Fin.cast h.symm j))) := by
  subst n
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_selected_fine_initial {n : ℕ}
    (d : PhysicalSmallSelectedArrays Ps J ell n I) :
    (physicalSmallSelectedFinePlanEquiv d).1 = d.2.1 0 := by
  simp only [physicalSmallSelectedFinePlanEquiv, physicalSmallSelectedBlockPlanEquiv,
    physicalSmallSelectedBlockEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.cast_apply, Equiv.coe_fn_mk, Prod.map_fst, Equiv.refl_apply]
  have hlen : n = (List.ofFn (fun j : Fin n => (j.castSucc, j))).length := by simp
  rw [physical_small_selected_arrays_cast hlen d]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_selected_fine_big_steps {n : ℕ}
    (d : PhysicalSmallSelectedArrays Ps J ell n I) :
    physicalMixedBigSteps ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
      (physicalSmallSelectedFinePlanEquiv d).1 (physicalSmallSelectedFinePlanEquiv d).2 =
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)).map
        (Option.map (Sum.map id (fun j =>
          (j, d.1 j, physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc),
            physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ))))) := by
  rw [physical_small_selected_fine_initial]
  simp only [physicalSmallSelectedFinePlanEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.cast_apply, physicalSmallSelectedBlockPlanEquiv, physicalSmallSelectedBlockEquiv,
    physicalSmallBlockPlanEquiv, Equiv.coe_fn_mk, Prod.map_snd]
  have hlen : n = (List.ofFn (fun j : Fin n => (j.castSucc, j))).length := by simp
  rw [physical_small_selected_arrays_cast hlen d]
  rw [physical_mixed_big_steps_cast (physical_selected_fine_block_schedule n).symm]
  refine (physical_selected_big_block_schedule (Fin.last n)
    (List.ofFn (fun j : Fin n => (j.castSucc, j)))
    (fun j => d.1 (Fin.cast hlen.symm j))
    (fun j => d.2.1 (Fin.cast (congrArg (fun n => n + 1) hlen.symm) j))
    (fun j => d.2.2.1 (Fin.cast hlen.symm j))
    (fun j => d.2.2.2 (Fin.cast hlen.symm j))).trans ?_
  rw [physical_selected_fine_block_schedule, physical_block_fine_steps_map]
  simp only [List.map_ofFn, List.get_ofFn, id_eq]
  exact congrArg (fun bs => physicalBlockFineSteps bs (Fin.last n))
    (List.ofFn_congr hlen (fun j : Fin n => (j.castSucc,
      (j, d.1 j, physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc),
        physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ))))).symm
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_slice_sum_singletons (M H Zs : Finset ℕ) (k : ℤ)
    (W : TypeIIShiftIndex → ℂ) (hM : ∀ m ∈ M, 0 < m) (hk : k ≠ 0) :
    (∑ y ∈ typeIICrossSlice M H Zs k, W y) =
      ∑ z ∈ Zs, ∑ y ∈ typeIICrossSlice M H {z} k, W y := by
  rw [typeII_cross_slice_sum_reindex M H Zs k W hM hk]
  apply sum_congr rfl
  intro z hz
  rw [typeII_cross_slice_sum_reindex M H {z} k W hM hk, sum_singleton]
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_cross_pair_eq_saturated_endpoints {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (hr : 0 < r)
      (hj : jStar ∈ candidateQIndices c L) (X : ℝ),
    ∀ (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ),
    (∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) →
    ∀ (M : Finset ℕ) (α : ℕ → ℂ) (modulus : ℕ) (χ : DirichletCharacter ℂ modulus)
      (ρ ξ₁ ξ₂ ξ₃ : ℝ) (z w : ℕ),
    0 < z → 0 < w → (z : ℝ) < X → (w : ℝ) < X → (∀ m ∈ M, 0 < m) →
    (∀ m ∈ M, Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    (∀ m, m ∉ M → α m=0) →
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    let H := candidateRetainedAllocationSupport c L r jStar (candidateSmallPSet c L X) take
    let W : ℕ → ℝ := fun n => markedDivisorWeight (candidatePIndices c L)
      (candidatePBand (c*L)) q (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p:ℝ)) (fun _ => 1) (n:ℤ)
    let cr := candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist
    let F₀ := invariantTripleEndpoint P
      (fun m => α m * χ (m : ZMod modulus) * typeIIPhase (ρ-ξ₂) m)
      (fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0)
      (fun s => conj (cr s))
    let G₀ := invariantTripleEndpoint P
      (fun m => α m * χ (m : ZMod modulus) * typeIIPhase (ξ₁+ρ) m)
      (fun p => if p ∈ candidateRoughBand c L jStar then typeIIPhase (-σ) p else 0)
      (fun s => conj (cr s))
    typeIICrossPairCoefficient M H (fun m => α m * χ (m : ZMod modulus)) W
      (fun h => candidateRemainingComplexCoefficient c L r jStar take twist (primePoolFreePart P h))
      ρ ξ₁ ξ₂ ξ₃ z w =
      typeIIPhase (ρ+ξ₃) z * typeIIPhase (-ρ) w * conj (F₀ z) * G₀ w *
        (W z : ℂ) * (W w : ℂ) := by
  filter_upwards [eventually_candidate_cross_pair_eq_cutoff_endpoints hc] with L hL
  intro q r jStar hr hj X take hkeep twist σ hphase M α modulus χ ρ ξ₁ ξ₂ ξ₃ z w
    hz hw hzX hwX hM hfree hα
  have he := hL q r jStar hr hj (candidateSmallPSet c L X)
    (fun p hp => ((mem_candidateSmallPSet_iff c L X p).mp hp).2)
    take hkeep twist σ hphase M α modulus χ ρ ξ₁ ξ₂ ξ₃ z w hz hw hM hfree hα
  dsimp only at he ⊢
  rw [candidate_retained_cutoff_weight_eq_of_lt c L q X hz hzX,
    candidate_retained_cutoff_weight_eq_of_lt c L q X hw hwX] at he
  exact he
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
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_typeIIPhase_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (n : ℕ) : ‖χ (n : ZMod q)*typeIIPhase τ n‖ ≤ 1 := by
  rw [norm_mul,typeIIPhase_norm,mul_one]
  exact χ.norm_le_one _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIPhase_harmonic_mellin_shift (σ u : ℝ) (n : ℕ) :
    typeIIPhase σ n*harmonicMellinWeight u n = harmonicMellinWeight (u+σ) n := by
  unfold typeIIPhase harmonicMellinWeight
  rw [← mul_div_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_original_phase_coefficient (γ L S a v ν : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    (ambientRoughIntervalTypeIIAlpha γ L S a v n : ℂ)*χ (n : ZMod q)*typeIIPhase ν n =
      ambientRoughMellinCoefficient γ L S a v ν χ n := by
  rw [typeIIPhase_eq_cpow ν hn]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_prime_original_phase_coefficient (κ L S ν : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    (ambientPrimeTypeIIAlpha κ L S n : ℂ)*χ (n : ZMod q)*typeIIPhase ν n =
      ambientPrimeMellinCoefficient κ L S ν χ n := by
  rw [typeIIPhase_eq_cpow ν hn]
  rfl
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateHalfFixedSlotReplacement : Prop :=
  ∀ (c : ℝ) (r : ℕ), 0<c → 6≤r → (11/5:ℝ)*(r:ℝ)*c=1 →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∃ S : ℝ, 0≤S ∧ ∀ᶠ L : ℝ in atTop,
        |ambientBuchstabMeshError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L (1/2) r jStar) b (1/2-κ) κ L S N| ≤
            ((N:ℝ)+1)*candidateCoefficientWindowMass c L (1/2) r jStar*L^(-2:ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_mass_supply_of_half_fixed_slot_replacement
    (hZ : PrimitiveZeroFreeHalfPlane) (hR : CandidateHalfFixedSlotReplacement) :
    CandidateShiftedPrimeMassSupply := by
  apply candidate_shifted_prime_mass_supply_of_half_positive_fraction
  intro c r hc hr hcenter
  obtain ⟨J, hJ⟩ := candidate_shifted_prime_fraction_of_fixed_slot_error_bound
    hZ hc (by omega : 0 < r) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1) hcenter (hR c r hc hr hcenter)
  refine ⟨J, ?_⟩
  intro jStar hj
  refine ⟨shiftedSieveRatioConstant/4, ?_, hJ jStar hj⟩
  have hratio : 0 < shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_candidate_half_fixed_slot_replacement
    (hZ : PrimitiveZeroFreeHalfPlane) (hR : CandidateHalfFixedSlotReplacement) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) :=
  target_of_candidate_prime_mass_and_zero_free
    (candidate_shifted_prime_mass_supply_of_half_fixed_slot_replacement hZ hR) hZ
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_error_of_active_blocks (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : ℕ → ℝ) (γ S a v : ℝ),
      (∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i)
            (ambientRoughIntervalTypeIIAlpha γ L S a v))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L))))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-(D+4))) →
      |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L)) μ γ L S
        (Real.exp (a*L)) (Real.exp (v*L))| ≤ Real.exp L * L^(-D) := by
  filter_upwards [eventually_original_bilinear_block_assembly D,eventually_ge_atTop (0 : ℝ)]
    with L hall hL
  intro μ γ S a v hblocks
  rw [ambient_rough_proxy_error_eq_interval_typeII hL]
  exact hall μ _ _ hblocks
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_error_of_active_blocks (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : ℕ → ℝ) (κ S : ℝ),
      (∀ proxy : Bool, ∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i) (ambientPrimeTypeIIAlpha κ L S))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-(D+5))) →
      |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L)) μ κ L S| ≤
        Real.exp L * L^(-D) := by
  filter_upwards [eventually_original_bilinear_block_assembly (D+1),eventually_ge_atTop (2 : ℝ)]
    with L hall hL
  intro μ κ S hblocks
  have hL0 : 0 < L := by linarith
  have hf := hall μ (ambientPrimeTypeIIAlpha κ L S) (ambientPrimeTypeIIBeta κ L)
    (by simpa only [Bool.false_eq_true,if_false,show D+1+4=D+5 by ring] using hblocks false)
  have ht := hall μ (ambientPrimeTypeIIAlpha κ L S) (ambientProxyTypeIIBeta κ L S)
    (by simpa only [if_true,show D+1+4=D+5 by ring] using hblocks true)
  have hid : L * L^(-(D+1)) = L^(-D) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  rw [ambient_prime_proxy_error_eq_typeII hL0.le]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2*(Real.exp L * L^(-(D+1))) := by linarith [hf,ht]
    _ ≤ L*(Real.exp L * L^(-(D+1))) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = Real.exp L * (L*L^(-(D+1))) := by ring
    _ = _ := by rw [hid]
end Bounty
end
section
open scoped Classical
namespace Bounty
section Encoded
variable {S I V K : Type} [Fintype S] {N J ell B : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ)
  (t : K) (i : I) (Ls Rs : PhysicalMarkLists Ps J ell)
  (r : PhysicalResidues Ps) (Lb : PhysicalMarkLists P J ell)
  (memory : ∀ g, BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val)) B)
  (e : PhysicalPlannedResidueEvent (V := V) (fun g (p : P g) => p.val)
    (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
    (fun i => PhysicalAuxLabels P (C i))
    (fun t i => physicalMixedEdgeDelta (C i) (k t i))
    (fun _ i => physicalMixedEdgeD (C i))
    (some (.inr (t, i, Ls, Rs))) (physicalFullMemoryState (C i) Lb memory))
end Encoded
end Bounty
end
section
open scoped Classical
namespace Bounty
section Transport
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ Δ' D D' : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
  (hΔ : ∀ k i d, Δ k i d = Δ' k i d)
  (hD : ∀ k i d c a g p, (n g p : ℤ) ∣ D k i d c a g ↔
    (n g p : ℤ) ∣ D' k i d c a g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPlannedParameterEventEquiv
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    PhysicalPlannedResidueEvent n shared B A Δ D tag x ≃
      PhysicalPlannedResidueEvent n shared B A Δ' D' tag x :=
  fullPermutationParameterEventEquiv n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1)
    B (fun key _ => A key.2.1)
    (fun key => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => Δ' key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => D' key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => hΔ key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => hD key.1 key.2.1 (physicalSharedPrefix key.2.2.1)) tag x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPlannedParameterPathEquiv
    (steps : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FiniteEventPath (PhysicalPlannedResidueEvent n shared B A Δ D)
      (physicalPlannedResidueTarget n shared B A Δ D) steps x ≃
    FiniteEventPath (PhysicalPlannedResidueEvent n shared B A Δ' D')
      (physicalPlannedResidueTarget n shared B A Δ' D') steps x :=
  fullPermutationParameterPathEquiv n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1)
    B (fun key _ => A key.2.1)
    (fun key => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => Δ' key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => D' key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => hΔ key.1 key.2.1 (physicalSharedPrefix key.2.2.1))
    (fun key => hD key.1 key.2.1 (physicalSharedPrefix key.2.2.1)) steps x
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_planned_small_update_transport
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalPlannedResidueEvent n shared B A Δ D tag x) :
    physicalPlannedSmallUpdate n shared B A Δ' D' kbig tag r x
        (physicalPlannedParameterEventEquiv n shared B A Δ Δ' D D' hΔ hD tag x e) =
      physicalPlannedSmallUpdate n shared B A Δ D kbig tag r x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl v => rfl
    | inr key =>
      dsimp only [physicalPlannedSmallUpdate, physicalPlannedParameterEventEquiv,
        fullPermutationParameterEventEquiv]
      erw [full_active_parameter_auxiliary]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_planned_small_phase_transport
    (Vs : S → ℝ) (qedge : K → ℝ)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalPlannedResidueEvent n shared B A Δ D tag x) :
    physicalPlannedSmallPhase n shared B A Δ' D' kbig Vs qedge tag r x
        (physicalPlannedParameterEventEquiv n shared B A Δ Δ' D D' hΔ hD tag x e) =
      physicalPlannedSmallPhase n shared B A Δ D kbig Vs qedge tag r x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl v => rfl
    | inr key =>
      dsimp only [physicalPlannedSmallPhase]
      rw [physical_planned_small_update_transport]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_planned_small_ledger_transport
    (Vs : S → ℝ) (qedge : K → ℝ)
    (steps : List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))))
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FiniteEventPath (PhysicalPlannedResidueEvent n shared B A Δ D)
      (physicalPlannedResidueTarget n shared B A Δ D) steps x) :
    deterministicLedgerPhase (PhysicalPlannedResidueEvent n shared B A Δ' D')
        (physicalPlannedResidueTarget n shared B A Δ' D')
        (physicalPlannedSmallUpdate n shared B A Δ' D' kbig)
        (physicalPlannedSmallPhase n shared B A Δ' D' kbig Vs qedge) steps r x
        (physicalPlannedParameterPathEquiv n shared B A Δ Δ' D D' hΔ hD steps x p) =
      deterministicLedgerPhase (PhysicalPlannedResidueEvent n shared B A Δ D)
        (physicalPlannedResidueTarget n shared B A Δ D)
        (physicalPlannedSmallUpdate n shared B A Δ D kbig)
        (physicalPlannedSmallPhase n shared B A Δ D kbig Vs qedge) steps r x p := by
  exact deterministic_ledger_phase_equiv _ _ _ _ id _ _ _ _
    (physical_planned_small_update_transport n shared B A Δ Δ' D D' hΔ hD kbig)
    _ _ (physical_planned_small_phase_transport n shared B A Δ Δ' D D' hΔ hD kbig Vs qedge)
    steps r x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_plan_small_factor_transport
    (Vs : S → ℝ) (qedge : K → ℝ)
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    (physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl x p : ℂ) =
      deterministicLedgerPhase (PhysicalPlannedResidueEvent n shared B A Δ' D')
        (physicalPlannedResidueTarget n shared B A Δ' D')
        (physicalPlannedSmallUpdate n shared B A Δ' D' kbig)
        (physicalPlannedSmallPhase n shared B A Δ' D' kbig Vs qedge)
        (physicalMixedBigSteps ks L pl) r x
        (physicalPlannedParameterPathEquiv n shared B A Δ Δ' D D' hΔ hD
          (physicalMixedBigSteps ks L pl) x p) := by
  rw [physical_planned_small_ledger_transport, physical_mixed_plan_small_factor_eq_ledger]
end Transport
end Bounty
end
section
open Filter Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_pattern_harmonic_decay {c b K q x : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (J ell : ℕ) (Cenv D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (probes : groups → Finset (Fin J)) (r t : Finset groups) (hrt : Disjoint r t)
        (Q : ℕ) (h ξ : ℝ), (Q : ℝ) ≤ L^q → L^(-x) ≤ ξ →
      ∀ (a a' : ℝ) (pool : Finset ℕ), (∀ g : groups, candidatePBand (c*L) g.val ⊆ pool) →
      ∀ (α β γ α' β' γ' : ℕ → ℂ),
      (∀ n, ‖α n‖ ≤ L^Cenv) → (∀ n, ‖β n‖ ≤ L^Cenv) → (∀ n, ‖γ n‖ ≤ L^Cenv) →
      (∀ n, ‖α' n‖ ≤ L^Cenv) → (∀ n, ‖β' n‖ ≤ L^Cenv) → (∀ n, ‖γ' n‖ ≤ L^Cenv) →
      ∀ U V : ℝ, exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ‖∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels (fun g : groups => candidatePBand (c*L) g.val)
            (repeatedBigPrimePatternCut probes r t i),
          (physicalAuxMass (fun g : groups => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ))
            (repeatedBigPrimePatternCut probes r t i) aux : ℂ)*
          physicalPositiveHarmonicDifference (fun g : groups => candidatePBand (c*L) g.val)
            (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) probes r t hrt Q h ξ i aux
            a a' (typeIISmoothDyadicScale U V (U*L^(-K)) j) k pool α β γ α' β' γ'‖ ≤ L^(-D) := by
  obtain ⟨v, A, hv, hA, hinputs⟩ := exists_candidate_shared_error_inputs hc J
  let Acard := A*log 2+1
  filter_upwards [hinputs, eventually_ge_atTop (2 : ℝ),
    eventually_candidate_harmonic_replacement_decay hc hb hK J ell Cenv (4*q+2*x) (D+Acard)]
    with L hinput hL hbase
  intro groups hgroups probes r t hrt Q h ξ hQ hξ a a' pool hpool
    α β γ α' β' γ' hα hβ hγ hα' hβ' hγ' U V hUlo hUhi hVlo hVhi k hk j hj
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hξ0 : 0 < ξ := (rpow_pos_of_pos hL0 (-x)).trans_le hξ
  have hmass : ∀ g : groups, 0 < ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ) :=
    fun g => hv.trans_le ((hinput groups hgroups).2 g).1
  have hslots : ((J*Fintype.card groups : ℕ) : ℝ) ≤ A*log L := by
    simpa only [Fintype.card_coe] using (hinput groups hgroups).1
  have hcard : (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ) ≤ L^Acard :=
    harmonic_pattern_card_power probes r t hrt hL hA hslots
  apply physical_pattern_error_power
    (fun g : groups => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ))
    hmass (fun _ => rfl) probes r t hL0 hcard
  intro i aux
  exact hbase groups hgroups probes r t hrt Q h ξ hξ0 i aux
    (harmonic_pattern_bound_power probes r t hL1 hq hx Q hQ hξ i)
    a a' pool hpool α β γ α' β' γ' hα hβ hγ hα' hβ' hγ'
    U V hUlo hUhi hVlo hVhi k hk j hj
end Bounty
end
section
open Filter Finset MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
section
variable
  {ι : Type*}
  {Z H : ℝ}
  (hZ : 0 < Z)
  (hH : 0 < H)
  (I : Finset ι)
  (c : ι → ℂ)
  (d : ι → ℕ)
  (hscale : ∀ i ∈ I, c i ≠ 0 → H ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ Real.exp 2*H)
include ι Z H hZ hH I c d hscale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_family_integrable
    (a b : ℝ) (k : ℤ) (F G : ℤ → ℂ) :
    Integrable (fun v : ℝ => harmonicLogFourier v *
      ∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
        harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G) := by
  have hi : ∀ i ∈ I, Integrable (fun v : ℝ => c i *
      (harmonicLogFourier v*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
        harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G)) := by
    intro i hi
    by_cases hc : c i = 0
    · simp only [hc,zero_mul]
      exact integrable_zero _ _ _
    · have hd : d i ≠ 0 := by
        have hp : (0 : ℝ) < d i := hH.trans_le (hscale i hi hc).1
        exact_mod_cast hp.ne'
      exact (harmonic_cell_weighted_pairing_integrable (mul_pos hZ hH) hZ.ne' hd
        a b (k*(d i : ℤ)) F G).const_mul (c i)
  apply (integrable_finsetSum I hi).congr
  filter_upwards [] with v
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_family_sum_eq_mellin
    {k : ℤ} (hk : |(k : ℝ)| ≤ Z/4) (a b : ℝ) (F G : ℤ → ℂ) :
    (∑ i ∈ I, c i * (physicalPhase (-(a+b)) (d i) *
      ∑ n ∈ harmonicPositiveSupport Z k (d i),
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d i : ℝ))) : ℂ)/(n : ℂ))*
          physicalPhase a n.natAbs*physicalPhase b (n+k*(d i : ℤ)).natAbs*
          star (F n)*G (n+k*(d i : ℤ)))) =
      ((Z*H : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, harmonicLogFourier v *
        ∑ i ∈ I, c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
          harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G := by
  classical
  let f : ι → ℝ → ℂ := fun i v => harmonicLogFourier v *
    (c i*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
      harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G)
  have hi : ∀ i ∈ I, Integrable (f i) := by
    intro i hi
    have ht := harmonic_cell_family_integrable hZ hH {i} c d (by
      intro j hj hc
      have hj' : j = i := mem_singleton.mp hj
      subst j
      exact hscale i hi hc) a b k F G
    simpa only [sum_singleton] using ht
  calc
    _ = ((Z*H : ℝ) : ℂ)⁻¹ * ∑ i ∈ I, ∫ v : ℝ, f i v := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      by_cases hc : c i = 0
      · simp only [f,hc,zero_mul,mul_zero,integral_zero]
      · rw [harmonic_cell_sum_eq_mellin hZ hH (hscale i hi hc).1 (hscale i hi hc).2 hk a b F G]
        have hf : f i = fun v : ℝ => c i *
            (harmonicLogFourier v*physicalPhase (-(a+b+2*Real.pi*v)) (d i)*
              harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d i : ℤ)) F G) := by
          funext v
          dsimp only [f]
          ring
        rw [hf,integral_const_mul]
        ring
    _ = ((Z*H : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, ∑ i ∈ I, f i v := by
      rw [integral_finsetSum I hi]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with v
      exact (mul_sum ..).symm
end
end Bounty
end
section
open Filter Finset Real
namespace Bounty
end Bounty
end
section
open Filter Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_harmonic_single_energy {c : ℝ} (hc : 0 < c)
    (J ell : ℕ) (Cb Ce : ℝ) :
    ∃ T : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (cut : groups → Finset (Fin J)) (big : Finset groups) (g : groups) (κ : ℕ),
      ell+(cut g).card = κ+1 → g ∉ big →
      ∀ (b₀ : GroupMarkedLists (fun j : big => candidatePBand (c*L) j.val.val)
          (fun j : big => ell+(cut j.val).card) → ℂ),
      (∀ l, ‖b₀ l‖ ≤ L^Cb) →
      ∀ (pool : Finset ℕ), (∀ j : groups, candidatePBand (c*L) j.val ⊆ pool) →
      ∀ (α β γ : ℕ → ℂ),
      (∀ n, ¬ Disjoint n.primeFactors pool → α n = 0) →
      (∀ n, ¬ Disjoint n.primeFactors pool → β n = 0) →
      (∀ n, ‖α n‖ ≤ L^Ce) → (∀ n, ‖β n‖ ≤ L^Ce) → (∀ n, ‖γ n‖ ≤ L^Ce) →
      ∀ Y : ℝ, 1 ≤ Y → log Y ≤ 6*L → ∀ Z a b v : ℝ,
      let P := fun j : groups => candidatePBand (c*L) j.val
      let mass := fun j : groups => ∑ p ∈ P j, 1/(p : ℝ)
      let marks := fun j : groups => ell+(cut j).card
      let F := fun n : ℤ => selectedMarkedEndpoint P (1/2) mass marks big b₀ pool α β γ n.natAbs
      let G := fun n : ℤ => selectedPeeledEndpoint P (1/2) mass marks g κ big b₀ pool α β γ n.natAbs
      ((∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤ Y*L^T ∧
        (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b F n‖^2) ≤ Y*L^T) ∧
      ((∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v G n‖^2) ≤ Y*L^T ∧
        (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b G n‖^2) ≤ Y*L^T) := by
  obtain ⟨T,hT⟩ := exists_candidate_harmonic_cutoff_energy hc J ell Cb Ce
  refine ⟨T+1,?_⟩
  filter_upwards [hT,eventually_ge_atTop (8:ℝ)] with L hT hL
  intro groups hgroups cut big g κ hκ hg b₀ hb₀ pool hpool α β γ hαfree hβfree
    hα hβ hγ Y hY hlogY Z a b v
  have h := hT groups hgroups cut big g κ hκ hg b₀ b₀ hb₀ hb₀ pool hpool
    α β γ α β γ hαfree hβfree hαfree hβfree hα hβ hγ hα hβ hγ Y hY hlogY 0
  dsimp only at h ⊢
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  constructor
  · apply harmonic_single_energies_of_self_cutoff hYp hL Z a b v
    simpa only [add_zero] using h.1
  · apply harmonic_single_energies_of_self_cutoff hYp hL Z a b v
    simpa only [add_zero] using h.2
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_actual_cell_mellin_minor {c : ℝ}
    (hc : 0 < c) (J : ℕ) (Rsave : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (A B : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        B ⊆ t.sigma (repeatedBigPrimeProbeSlots probes) → B.Nonempty →
      ∀ (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex S J ell) ∉ A ∪ B)
        (hAB : Disjoint A B) (k : ℤ) (Q : ℕ) (h : ℝ), 0 < h →
      ∀ (d e : ℤ) (χ ψ : BoundedPrimitiveCharacter Q) (a b v θ : ℝ),
        θ ∉ productMajorArcSet k L q (Real.exp (((d : ℝ)-1)*h))
          (Real.exp (((e : ℝ)-1)*h)) →
        ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
          (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ) *
            ((starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ
                (repeatedBigAuxSplitEquiv P A B hU hAB aux).1) *
              (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ
                (repeatedBigAuxSplitEquiv P A B hU hAB aux).2)) *
            physicalPhase (-(a+b+2*Real.pi*v)) (physicalFreeFactor (repeatedBigAuxCut A B) aux) *
            fourier (-(k * (physicalFreeFactor (repeatedBigAuxCut A B) aux : ℤ)))
              (θ : AddCircle (1 : ℝ))‖ ≤ L^(-Rsave) := by
  obtain ⟨q, hq, hminor⟩ := exists_candidate_cell_minor_bound hc J Rsave
  refine ⟨q, hq, ?_⟩
  filter_upwards [hminor,
    eventually_candidate_subset_product_range hc (ε := 1) (by norm_num) J]
    with L hm hrange
  intro S hS P V ell probes r t A B hA hAne hB hBne hU hAB k Q h hh d e χ ψ a b v θ hθ
  let ζ := -(a+b+2*Real.pi*v)
  have hposA (x : ∀ i : A, P i.val.1) : 0 < ∏ i, (x i).val := by
    have hb := (hrange S hS ell probes r A hA hAne x).1
    have hp := (Real.exp_pos _).trans_le hb
    exact_mod_cast hp
  have hposB (y : ∀ i : B, P i.val.1) : 0 < ∏ i, (y i).val := by
    have hb := (hrange S hS ell probes t B hB hBne y).1
    have hp := (Real.exp_pos _).trans_le hb
    exact_mod_cast hp
  rw [← physical_aux_mellin_multiplier_split P V A B hU hAB k
    (fun x => (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x))
    (fun y => (starRingEnd ℂ) (primeProductCellCharacter (fun i : B => P i.val.1) h e ψ y))
    hposA hposB ζ θ]
  exact hm S hS ell probes r t A B hA hAne hB hBne hU hAB k _ _
    (prime_cell_phased_conjugate_norm _ h d χ ζ)
    (prime_cell_phased_conjugate_norm _ h e ψ ζ)
    (Real.exp (((d : ℝ)-1)*h)) (Real.exp (((e : ℝ)-1)*h))
    (Real.exp_pos _).le (Real.exp_pos _).le
    (fun x hx => (prime_cell_phased_conjugate_range _ hh d χ ζ x (hposA x) hx).1.le)
    (fun y hy => (prime_cell_phased_conjugate_range _ hh e ψ ζ y (hposB y) hy).1.le)
    θ hθ
end Bounty
end
section
open scoped Classical
namespace Bounty
section Schedule
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_signed_weight_schedule_cast
    {steps steps' : List (Option (I ⊕ K))} (h : steps = steps')
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    physicalFullSignedWeight C k ω β retention ρ V steps' x
      (cast (congrArg (fun ks => FullPermutationMixedPath (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ks x) h) p) =
    physicalFullSignedWeight C k ω β retention ρ V steps x p := by
  cases h
  rfl
end Schedule
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_truncated_square (a b Y R w : ℝ) {P : ℝ → ℂ} {M E : ℝ}
    (hP : Continuous P) (hM : 0 ≤ M) (hPM : ∀ s, ‖P s‖ ≤ M)
    (hE : ∀ u, ‖u‖ ≤ R → (∫ s in Set.Icc a b, ‖P (s+w+2*Real.pi*u)‖^2) ≤ E) :
    IntegrableOn (fun s => ‖∫ u in {u : ℝ | ‖u‖ ≤ R},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        P (s+w+2*Real.pi*u)‖^2) (Set.Icc a b) ∧
    (∫ s in Set.Icc a b, ‖∫ u in {u : ℝ | ‖u‖ ≤ R},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        P (s+w+2*Real.pi*u)‖^2) ≤
      (∫ u in {u : ℝ | ‖u‖ ≤ R}, ‖harmonicWindowLogFourier u‖)^2 * E := by
  have hκc : Continuous (fun u => harmonicWindowLogFourier u *
      physicalMellinPhase (-2*Real.pi*u) Y) := by
    apply harmonicWindowLogFourier.continuous.mul
    unfold physicalMellinPhase
    fun_prop
  have hκi := physical_mellin_phase_integrable harmonicWindowLogFourier
    (fun u => -2*Real.pi*u) harmonic_window_log_fourier_integrable (by fun_prop) Y
  have hs : MeasurableSet {u : ℝ | ‖u‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hEA : ∀ᵐ u ∂(volume.restrict {u : ℝ | ‖u‖ ≤ R}),
      (∫ s in Set.Icc a b, ‖P ((s+2*Real.pi*u)+w)‖^2) ≤ E := by
    filter_upwards [ae_restrict_mem hs] with u hu
    simpa only [add_right_comm] using hE u hu
  have hPc : Continuous (fun s => P (s+w)) := hP.comp (continuous_id.add continuous_const)
  have ht := integrated_translate_average_square_ae (volume.restrict (Set.Icc a b))
    (volume.restrict {u : ℝ | ‖u‖ ≤ R}) (2*Real.pi) hκc hκi.integrableOn
    hPc hM (fun s => hPM (s+w)) hEA
  simpa only [IntegrableOn,norm_mul,physical_mellin_phase_norm,mul_one,add_right_comm] using ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_four_box_truncated_energy
    (a b Y R E w : ℝ) (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (henergy : ∀ u, ‖u‖ ≤ R → (∫ s in Set.Icc a b,
      ‖(∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
        (∑ a ∈ A, α a * harmonicMellinWeight (s+w+2*Real.pi*u) a) *
        (∑ b ∈ B, β b * harmonicMellinWeight (s+w+2*Real.pi*u) b) *
        (∑ c ∈ C, γ c * harmonicMellinWeight (s+w+2*Real.pi*u) c)‖^2) ≤ E) :
    let Q := fun s => ∫ u in {u : ℝ | ‖u‖ ≤ R},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        ((∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
          (∑ a ∈ A, α a * harmonicMellinWeight (s+w+2*Real.pi*u) a) *
          (∑ b ∈ B, β b * harmonicMellinWeight (s+w+2*Real.pi*u) b) *
          (∑ c ∈ C, γ c * harmonicMellinWeight (s+w+2*Real.pi*u) c))
    IntegrableOn (fun s => ‖Q s‖^2) (Set.Icc a b) ∧
      (∫ s in Set.Icc a b, ‖Q s‖^2) ≤
        (∫ u in {u : ℝ | ‖u‖ ≤ R}, ‖harmonicWindowLogFourier u‖)^2 * E := by
  let P : ℝ → ℂ := fun s =>
    (∑ d ∈ D, δ d * harmonicMellinWeight s d) *
      (∑ a ∈ A, α a * harmonicMellinWeight s a) *
      (∑ b ∈ B, β b * harmonicMellinWeight s b) *
      (∑ c ∈ C, γ c * harmonicMellinWeight s c)
  let M : ℝ := (∑ d ∈ D, ‖δ d‖) * (∑ a ∈ A, ‖α a‖) *
    (∑ b ∈ B, ‖β b‖) * (∑ c ∈ C, ‖γ c‖)
  have hc (S : Finset ℕ) (f : ℕ → ℂ) :
      Continuous (fun s : ℝ => ∑ n ∈ S, f n * harmonicMellinWeight s n) := by
    unfold harmonicMellinWeight
    fun_prop
  have hP : Continuous P := ((hc D δ).mul (hc A α)).mul (hc B β) |>.mul (hc C γ)
  have hPM (s : ℝ) : ‖P s‖ ≤ M := by
    have hb (S : Finset ℕ) (f : ℕ → ℂ) (hS : ∀ n ∈ S, 0 < n) :
        ‖∑ n ∈ S, f n * harmonicMellinWeight s n‖ ≤ ∑ n ∈ S, ‖f n‖ := by
      simpa only [mul_comm,div_one] using finite_mellin_norm_le_mass S f s 1
        zero_lt_one (fun n hn => by exact_mod_cast (Nat.succ_le_iff.mpr (hS n hn)))
    dsimp only [P,M]
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hb D δ hD) (hb A α hA)
      (norm_nonneg _) (by positivity)) (hb B β hB) (norm_nonneg _) (by positivity))
      (hb C γ hC) (norm_nonneg _) (by positivity)
  have ht := harmonic_window_truncated_square a b Y R w hP
    (show 0 ≤ M by dsimp [M]; positivity) hPM henergy
  exact ht
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def commonSourceBoxKernel (Y a v c t : ℝ) (n : ℕ) : ℂ :=
  (harmonicCommonCutoff ((n : ℝ)/Y) : ℂ) / (n : ℂ) *
    (physicalMellinPhase (t-a-v) n * Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_common_source_mellin_of_boxes :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : Measure ℝ) (Y Z a v c : ℝ),
      1 ≤ Y → Real.log Y ≤ 6*L → 0 < Z →
      ∀ (F : ℤ → ℂ) (δ α β γ : ℕ → ℂ),
      (∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n = endpointFourConvolution δ α β γ n) →
      ∀ E : ℝ, 0 ≤ E →
      let S := (harmonicCommonSupport Y).image Int.natAbs
      let N := ⌈4*Real.exp 2*Y⌉₊
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        Integrable (fun t => ‖fourDyadicBoxSum N δ α β γ
          (commonSourceBoxKernel Y a v c t) i j k l‖ ^ 2) μ) →
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        (∫ t, ‖fourDyadicBoxSum N δ α β γ (commonSourceBoxKernel Y a v c t) i j k l‖ ^ 2 ∂μ) ≤ E) →
      (∫ t, ‖localMellinPolynomial S
        (fun n => harmonicCellSource Y Z a v F n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) t‖ ^ 2 ∂μ)
        ≤ Y ^ 2 * (L ^ 9 * E) := by
  filter_upwards [eventually_harmonic_four_dyadic_energy (Ω := ℝ)] with L hboxes
  intro μ Y Z a v c hY hlog hZ F δ α β γ hF E hE0 S N hf hE
  have hYp : 0 < Y := by linarith
  have hb := hboxes μ Y hY hlog δ α β γ
    (fun t n => physicalMellinPhase (t-a-v) n * Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ)))
    E hE0 hf hE
  have heq (t : ℝ) :
      (∑ n ∈ S, F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
        physicalMellinPhase (t-a-v) n * Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))) =
      ∑ n ∈ S, endpointFourConvolution δ α β γ n * commonSourceBoxKernel Y a v c t n := by
    apply sum_congr rfl
    intro n hn
    rw [hF n hn]
    unfold commonSourceBoxKernel
    ring
  rw [common_source_mellin_energy μ hYp hZ a v c F]
  change Y ^ 2 * (∫ t, ‖∑ n ∈ S, F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
    physicalMellinPhase (t-a-v) n * Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))‖ ^ 2 ∂μ) ≤ _
  simp_rw [heq]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg Y)
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ambient_prime_four_factor_integral_decay_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane)
    {a beta c d Bcoeff A As H Et aLong : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hAs : A+2*Et+21 ≤ 2*As) (hH : A+2*Et+23 ≤ 2*H)
    (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ, A+B0+2*Et+7 ≤ 2*Bsave →
      ∀ S : ℝ, 0 ≤ S → max (max B0 Sfreq) Cmod+Bsave+5 ≤ S →
      ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ c*L →
      Real.exp (L^a)/2 ≤ P → P ≤ Real.exp (L^beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (lo hi : ℕ) (F : Finset ℕ) (γT : ℕ → ℂ) (UM UT BT : ℝ),
      0 < UM → 1 ≤ UT → 0 ≤ BT → BT ≤ L^Et →
      (∀ n ∈ F, ‖γT n‖ ≤ BT) →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (κM ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (q : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ c*L →
      (∫ u in Set.Icc (-R) R,
        ‖primeReciprocalPolynomial s coeff u *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)), harmonicMellinWeight (u+σ) n*χ (n : ZMod q))*
          (∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κM L S ν χM n*harmonicMellinWeight u n)*
          (∑ n ∈ F, γT n*harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨B0,hB0,hmain⟩ := exists_literal_four_factor_integral_decay_log_radius
    (E := Et) ha ha1 hbeta hc hd hBcoeff hAs0 haLong hAs hH Tmod Sshift
  refine ⟨B0,hB0,?_⟩
  intro Bsave hsave S hS hprecision
  filter_upwards [hmain Bsave hsave,
    eventually_ambient_prime_mellin_low_factor hZ hS hB0.le hprecision]
    with L hdecay hlow
  intro s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    lo hi F γT UM UT BT hUM hUT hBT hBTpow hγT hMband hFband
    κM ν qM hqMInst χM hκ hκmax hqM hν UQ Alo Blo σ q hqInst χ hUQ hQA hAB hBQ hq hσ
    hmeanScale hresScale hlog
  have hM := hlow κM hκ hκmax qM χM hqM ν hν
  apply hdecay s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    (Ioc lo hi) F (ambientPrimeMellinCoefficient κM L S ν χM) γT
    UM UT 1 BT hUM hUT zero_le_one hBT (by simpa only [one_mul] using hBTpow) hBTpow
    (fun n hn => hM.1 n ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1))
    hγT hMband hFband UQ Alo Blo σ q χ hUQ hQA hAB hBQ hq hσ hmeanScale hresScale hlog
  intro u _ hu
  exact hM.2 u hu lo hi
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ambient_rough_four_factor_integral_decay_log_radius
    (hZ : PrimitiveZeroFreeHalfPlane)
    {a beta c d Bcoeff A As H Et aLong γrough vMax : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hd : 0 < d)
    (hBcoeff : 1 ≤ Bcoeff) (hAs0 : 0 ≤ As) (haLong : 0 < aLong)
    (hγ : 0 < γrough) (hv : vMax < 1)
    (hAs : A+2*Et+21 ≤ 2*As) (hH : A+2*Et+23 ≤ 2*H)
    (Tmod Sshift Cmod Sfreq : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ Bsave : ℝ, A+B0+2*Et+7 ≤ 2*Bsave →
      ∀ S : ℝ, 0 ≤ S → max (max B0 Sfreq) Cmod+Bsave+5 ≤ S →
      ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d*L ≤ Real.log Y → Real.log Y ≤ c*L →
      Real.exp (L^a)/2 ≤ P → P ≤ Real.exp (L^beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2*P) →
      (∀ p : s, ‖coeff p‖ ≤ Bcoeff) →
      ∀ (lo hi : ℕ) (F : Finset ℕ) (γT : ℕ → ℂ) (UM UT BT : ℝ),
      0 < UM → 1 ≤ UT → 0 ≤ BT → BT ≤ L^Et →
      (∀ n ∈ F, ‖γT n‖ ≤ BT) →
      (∀ n ∈ Ioc lo hi, UM ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UM) →
      (∀ n ∈ F, UT ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UT) →
      ∀ (aM v ν : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      v ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν| ≤ L^Sfreq →
      ∀ (UQ Alo Blo σ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Real.exp (aLong*L) ≤ UQ → UQ ≤ Alo → Alo ≤ Blo → Blo ≤ 2*UQ →
      (q : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      R ≤ UQ*UM*UT/2 → Y^(3/5 : ℝ) ≤ UM*UT/2 → Real.log (8*(UQ*UM*UT)) ≤ c*L →
      (∫ u in Set.Icc (-R) R,
        ‖primeReciprocalPolynomial s coeff u *
          (∑ n ∈ roughBand Alo Blo (Real.exp (Real.sqrt L)), harmonicMellinWeight (u+σ) n*χ (n : ZMod q))*
          (∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γrough L S aM v ν χM n*harmonicMellinWeight u n)*
          (∑ n ∈ F, γT n*harmonicMellinWeight u n)‖^2) ≤ L^(-A) := by
  obtain ⟨B0,hB0,hmain⟩ := exists_literal_four_factor_integral_decay_log_radius
    (E := Et) ha ha1 hbeta hc hd hBcoeff hAs0 haLong hAs hH Tmod Sshift
  refine ⟨B0,hB0,?_⟩
  intro Bsave hsave S hS hprecision
  filter_upwards [hmain Bsave hsave,
    eventually_ambient_rough_mellin_low_factor hZ hγ hv hS hB0.le hprecision]
    with L hdecay hlow
  intro s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    lo hi F γT UM UT BT hUM hUT hBT hBTpow hγT hMband hFband
    aM v ν qM hqMInst χM hvM hqM hν UQ Alo Blo σ q hqInst χ hUQ hQA hAB hBQ hq hσ
    hmeanScale hresScale hlog
  have hM := hlow aM v hvM qM χM hqM ν hν
  apply hdecay s hs coeff Y P R hY hYlo hYhi hPlo hPhi hR hRY hsp hcoeff
    (Ioc lo hi) F (ambientRoughMellinCoefficient γrough L S aM v ν χM) γT
    UM UT 1 BT hUM hUT zero_le_one hBT (by simpa only [one_mul] using hBTpow) hBTpow
    (fun n hn => hM.1 n ((Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1))
    hγT hMband hFband UQ Alo Blo σ q χ hUQ hQA hAB hBQ hq hσ hmeanScale hresScale hlog
  intro u _ hu
  exact hM.2 u hu lo hi
end Bounty
end
section
open Finset
namespace Bounty
section Sum
variable {I : Type*} {N J ell r B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (phase : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (pattern : Fin (r + 1) → patterns) (k : ℕ → I → ℤ) (q : ℝ)
  (S : Finset (PhysicalSelectedData P ell (fun j => C (pattern j).val)))
  (mask : PhysicalSelectedData P ell (fun j => C (pattern j).val) → ℂ)
end Sum
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Fine
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
variable {S I R : Type} [AddCommMonoid R] {Ps : S → Finset ℕ} {J ell n : ℕ}
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
end Bounty
end
section
open Finset
open scoped ComplexConjugate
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
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_complex_ne_zero_iff (M : Finset ℕ) (α : ℕ → ℝ) (n : ℕ) :
    (typeIIRestrict M α n : ℂ) ≠ 0 ↔ n ∈ M ∧ α n ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact typeIIRestrict_ne_zero_iff M α n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_nonzero_sum (M : Finset ℕ) (α : ℕ → ℝ) (Φ : ℕ → ℂ) :
    (∑ n ∈ M.filter (fun n => (typeIIRestrict M α n : ℂ) ≠ 0),
      (typeIIRestrict M α n : ℂ)*Φ n) = ∑ n ∈ M, (α n : ℂ)*Φ n := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [typeIIRestrict,if_pos hn]
  by_cases hzero : α n = 0 <;> simp [hzero]
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fixed_slot_component_thresholds {ι : Type*} [Finite ι]
    (P : ι → ℝ → ℕ → ℝ → Prop)
    (hP : ∀ i, ∃ J : ℕ, ∀ j : ℕ, J < j → ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop, P i S j L) :
    ∃ J : ℕ, ∀ j : ℕ, J < j → ∃ S₀ : ℝ, 0 ≤ S₀ ∧
      ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop, ∀ i, P i S j L := by
  choose js h using hP
  obtain ⟨J, hJ⟩ := Finite.exists_le js
  refine ⟨J, ?_⟩
  intro j hj
  have hall (i : ι) := h i j ((hJ i).trans_lt hj)
  choose s hs hbound using hall
  obtain ⟨S₁, hS₁⟩ := Finite.exists_le s
  refine ⟨max 0 S₁, le_max_left _ _, ?_⟩
  intro S hS
  exact Filter.eventually_all.mpr (fun i =>
    hbound i S ((hS₁ i).trans ((le_max_right _ _).trans hS)))
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_ambient_error_from_blocks {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ᶠ L : ℝ in atTop,
      (∀ γ S a v : ℝ,
      (∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) (candidateCoefficient c L q r jStar)
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i)
            (ambientRoughIntervalTypeIIAlpha γ L S a v))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (ambientRoughTypeIIBeta (Real.exp (a*L)) (Real.exp (v*L))))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-D)) →
        |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) γ L S (Real.exp (a*L)) (Real.exp (v*L))| ≤
            candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) ∧
      (∀ κ S : ℝ,
      (∀ proxy : Bool, ∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) (candidateCoefficient c L q r jStar)
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i) (ambientPrimeTypeIIAlpha κ L S))
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j)
            (if proxy then ambientProxyTypeIIBeta κ L S else ambientPrimeTypeIIBeta κ L))
        B ≠ 0 → |B| ≤ Real.exp L * L^(-D)) →
        |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) κ L S| ≤
            candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) := by
  obtain ⟨E, hE, J, hmass⟩ := exists_candidate_error_mass_exponent hc hr hq0 hq1 hcenter
  refine ⟨E+5, by linarith, J, ?_⟩
  intro jStar hj
  filter_upwards [hmass jStar hj,eventually_ambient_rough_error_of_active_blocks (E+1),
    eventually_ambient_prime_error_of_active_blocks E,eventually_ge_atTop (1 : ℝ)]
    with L hmass hrough hprime hL
  constructor
  · intro γ S a v hblocks
    apply hmass
    have hb := hrough (candidateCoefficient c L q r jStar) γ S a v
      (by simpa only [show E+1+4=E+5 by ring] using hblocks)
    apply hb.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith : -(E+1) ≤ -E)) (Real.exp_pos L).le
  · intro κ S hblocks
    exact hmass _ (hprime (candidateCoefficient c L q r jStar) κ S hblocks)
end Bounty
end
section
open scoped Classical
namespace Bounty
section Effective
variable {S I V K : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalEffectivePlannedBigPath
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B) :=
  PhysicalMixedPlannedBigPath (fun g (p : P g) => p.val)
    (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
    (fun i => PhysicalAuxLabels P (C i))
    (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
    (fun _ i _ => physicalFullEdgeD (C i)) ks L pl x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEffectivePlanSmallFactor
    (Vs : S → ℝ) (qedge : K → ℝ)
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks L pl x) : ℂ :=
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
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs qedge)
    (physicalMixedBigSteps ks L pl) r x p
variable (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_plan_small_factor_effective
    (Vs : S → ℝ) (qedge : K → ℝ)
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalMixedPlannedBigPath (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i)) ks L pl x) :
    (physicalMixedPlanSmallFactor (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs qedge ks r L pl x p : ℂ) =
    physicalEffectivePlanSmallFactor C k B Vs qedge ks r L pl x
      (physicalMixedEffectiveBigPathEquiv hPs hP hdis
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1)
        (fun key => physicalSharedPrefix key.2.2.1) (fun key => k key.1 key.2.1) B
        (physicalMixedBigSteps ks L pl) x p) := by
  exact physical_mixed_plan_small_factor_transport (fun g (p : P g) => p.val)
    (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
    (fun i => PhysicalAuxLabels P (C i))
    (fun t i => physicalMixedEdgeDelta (C i) (k t i))
    (fun t i d => physicalFullEdgeDelta (C i) (k t i * (physicalSharedProduct d : ℕ)))
    (fun _ i => physicalMixedEdgeD (C i)) (fun _ i _ => physicalFullEdgeD (C i))
    (fun t i d => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C i) d (k t i) c a g)
    (fun _ i d c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C i) d c a g p)
    (fun t i => physicalMixedBigStep (C i) (k t i)) Vs qedge ks r L pl x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_plan_small_factor_effective_pullback
    (Vs : S → ℝ) (qedge : K → ℝ)
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : PhysicalFullBoundedState P J ell B)
    (p : PhysicalEffectivePlannedBigPath C k B ks L pl x) :
    (physicalMixedPlanSmallFactor (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i))
      (fun t i => physicalMixedBigStep (C i) (k t i)) Vs qedge ks r L pl x
      ((physicalMixedEffectiveBigPathEquiv hPs hP hdis
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1)
        (fun key => physicalSharedPrefix key.2.2.1) (fun key => k key.1 key.2.1) B
        (physicalMixedBigSteps ks L pl) x).symm p) : ℂ) =
    physicalEffectivePlanSmallFactor C k B Vs qedge ks r L pl x p := by
  simpa only [Equiv.apply_symm_apply] using
    physical_mixed_plan_small_factor_effective C k B hPs hP hdis Vs qedge ks r L pl x
      ((physicalMixedEffectiveBigPathEquiv hPs hP hdis
        (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => C key.2.1)
        (fun key => physicalSharedPrefix key.2.2.1) (fun key => k key.1 key.2.1) B
        (physicalMixedBigSteps ks L pl) x).symm p)
end Effective
end Bounty
end
section
open Filter Finset MeasureTheory Real
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coefficient
variable {I V : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : I → Fin N → Finset (Fin J)) (k : I → ℤ) (ζ : I → ℝ)
  (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullKeyCoefficientPhase
    (tag : Option (V ⊕ I)) (x : PhysicalFullBoundedState P J ell B)
    (e : FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i _ => PhysicalAuxLabels P (C i))
      (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i)) tag x) : ℂ :=
  match tag with
  | none => 1
  | some (.inl _) => 1
  | some (.inr i) =>
    physicalActiveCoefficient (C i) (C i) (C i) (ζ i) (K i)
      (fun g => (x g).1)
      (fun g => (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
        (fun i _ => PhysicalAuxLabels P (C i))
        (fun i => physicalFullEdgeDelta (C i) (k i)) (fun i => physicalFullEdgeD (C i))
        (some (.inr i)) x e g).1) e.1
end Coefficient
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hbefore : ∀ j : Fin n, cut (4 * j.val + 2) = C j)
  (hafter : ∀ j : Fin n, cut (4 * j.val + 3) = C j)
  (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hbefore hafter in
theorem physical_full_coefficient_edge_cut
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (fullActiveInitialLedger x, x)) :
    physicalFullCoefficientPhase C k cut ζ K tag x e =
      physicalFullKeyCoefficientPhase C k ζ K tag x e := by
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j =>
      dsimp only [physicalFullCoefficientPhase, physicalLocalCoefficientPhase,
        physicalFullKeyCoefficientPhase]
      rw [hbefore, hafter]
      rfl
end Fine
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_full_box_energy {Y : ℝ} (hY : 0 < Y)
    (a b R Eall Ecentral w : ℝ) (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ z ∈ B, 0 < z) (hC : ∀ z ∈ C, 0 < z)
    (hall : ∀ u, (∫ s in Set.Icc a b,
      ‖(∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
        (∑ z ∈ A, α z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
        (∑ z ∈ B, β z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
        (∑ z ∈ C, γ z * harmonicMellinWeight (s+w+2*Real.pi*u) z)‖^2) ≤ Eall)
    (hcentral : ∀ u, ‖u‖ ≤ R → (∫ s in Set.Icc a b,
      ‖(∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
        (∑ z ∈ A, α z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
        (∑ z ∈ B, β z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
        (∑ z ∈ C, γ z * harmonicMellinWeight (s+w+2*Real.pi*u) z)‖^2) ≤ Ecentral) :
    (∫ s in Set.Icc a b,
      ‖∑ d ∈ D, ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
        (δ d * α x * β y * γ z) *
          ((harmonicCommonCutoff (((d*x*y*z : ℕ) : ℝ) / Y) /
            ((d*x*y*z : ℕ) : ℝ) : ℝ) : ℂ) *
          physicalMellinPhase (s+w) ((d*x*y*z : ℕ) : ℝ)‖^2) ≤
      2*(∫ u in {u : ℝ | R < ‖u‖}, ‖harmonicWindowLogFourier u‖)^2*Eall +
      2*(∫ u in {u : ℝ | ‖u‖ ≤ R}, ‖harmonicWindowLogFourier u‖)^2*Ecentral := by
  let P : ℝ → ℂ := fun s =>
    ∑ d ∈ D, ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
      (δ d * α x * β y * γ z) *
        ((harmonicCommonCutoff (((d*x*y*z : ℕ) : ℝ) / Y) /
          ((d*x*y*z : ℕ) : ℝ) : ℝ) : ℂ) *
        physicalMellinPhase (s+w) ((d*x*y*z : ℕ) : ℝ)
  let Q : ℝ → ℂ := fun s =>
    ∫ u in {u : ℝ | ‖u‖ ≤ R},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        ((∑ d ∈ D, δ d * harmonicMellinWeight (s+w+2*Real.pi*u) d) *
          (∑ z ∈ A, α z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
          (∑ z ∈ B, β z * harmonicMellinWeight (s+w+2*Real.pi*u) z) *
          (∑ z ∈ C, γ z * harmonicMellinWeight (s+w+2*Real.pi*u) z))
  have ht := harmonic_normalized_four_box_integrated_tail_shifted hY a b R Eall w
    D A B C δ α β γ hD hA hB hC hall
  have hc := harmonic_normalized_four_box_truncated_energy a b Y R Ecentral w
    D A B C δ α β γ hD hA hB hC hcentral
  have hPc : Continuous P := by dsimp [P,physicalMellinPhase]; fun_prop
  have herr (s : ℝ) : P s - Q s =
      harmonicNormalizedFourBoxError Y (s+w) R D A B C δ α β γ := rfl
  have he : Integrable (fun s => ‖P s - Q s‖^2) (volume.restrict (Set.Icc a b)) := by
    simpa only [IntegrableOn,herr] using ht.1
  have hq : Integrable (fun s => ‖Q s‖^2) (volume.restrict (Set.Icc a b)) := hc.1
  have htb : (∫ s in Set.Icc a b, ‖P s - Q s‖^2) ≤
      (∫ u in {u : ℝ | R < ‖u‖}, ‖harmonicWindowLogFourier u‖)^2*Eall := by
    simpa only [herr] using ht.2
  have hcb : (∫ s in Set.Icc a b, ‖Q s‖^2) ≤
      (∫ u in {u : ℝ | ‖u‖ ≤ R}, ‖harmonicWindowLogFourier u‖)^2*Ecentral := hc.2
  have hsplit := integral_square_le_twice_error_add_approximation
    (volume.restrict (Set.Icc a b)) P Q (hPc.norm.pow 2).integrableOn_Icc he hq
  change (∫ s in Set.Icc a b, ‖P s‖^2) ≤ _
  apply hsplit.trans
  simpa only [mul_assoc] using add_le_add
    (mul_le_mul_of_nonneg_left htb (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hcb (by norm_num : (0 : ℝ) ≤ 2))
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_harmonic_common_shift (a b : ℂ) (s t w : ℝ) (n : ℕ) :
    a*typeIIPhase (s+w) n*b*harmonicMellinWeight t n =
      a*typeIIPhase s n*b*harmonicMellinWeight (t+w) n := by
  rw [typeIIPhase_add, ← typeIIPhase_harmonic_mellin_shift w t n]
  ring
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_occupied_cell_scale {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (J : ℕ) (q : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      let P := fun g : S => candidatePBand (c*L) g.val
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r : Finset S)
        (A : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
      ∀ (Q : ℕ) (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (d : ℤ) (χ : BoundedPrimitiveCharacter Q) (ζ : ℝ),
        (∃ x : (∀ i : A, P i.val.1),
          (starRingEnd ℂ) (primeProductCellCharacter (fun i : A => P i.val.1) h d χ x) *
            physicalPhase ζ (∏ i, (x i).val) ≠ 0) →
        L^q ≤ Real.exp (((d : ℝ)-1)*h) ∧
          Real.exp (((d : ℝ)-1)*h) ≤ Real.exp (ε*L) := by
  filter_upwards [eventually_candidate_subset_product_range hc hε J,
    eventually_mul_rpow_le_exp_rpow q (Real.exp 1) (c := (1/10 : ℝ)) (by norm_num)]
    with L hrange hlarge
  intro S hS P ell probes r A hA hne Q h hh hh1 d χ ζ hx
  obtain ⟨x, hx⟩ := hx
  obtain ⟨hlo, hhi⟩ := hrange S hS ell probes r A hA hne x
  have hpos : 0 < ∏ i, (x i).val := by
    have hp := (Real.exp_pos _).trans_le hlo
    exact_mod_cast hp
  obtain ⟨hcellLo, hcellHi⟩ := prime_cell_phased_conjugate_range
    (fun i : A => P i.val.1) hh d χ ζ x hpos hx
  have hcellUpper : ((∏ i, (x i).val : ℕ) : ℝ) ≤
      Real.exp 1 * Real.exp (((d : ℝ)-1)*h) := by
    calc
      _ ≤ Real.exp ((d : ℝ)*h) := hcellHi
      _ = Real.exp h * Real.exp (((d : ℝ)-1)*h) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh1) (Real.exp_pos _).le
  refine ⟨?_, hcellLo.le.trans hhi⟩
  exact le_of_mul_le_mul_left (hlarge.trans (hlo.trans hcellUpper)) (Real.exp_pos 1)
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_common_source_fourier_of_boxes {b : ℝ} (hb : 0 < b) (A B : ℝ) :
    ∃ D : ℝ, A < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y H Z a v c : ℝ) (F : ℤ → ℂ) (δ α β γ : ℕ → ℂ),
      Real.exp (b*L) ≤ Y → Real.log Y ≤ 6*L →
      1 ≤ H → H ≤ Real.exp ((b/2)*L) → 0 < Z →
      (∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
        F n = endpointFourConvolution δ α β γ n) →
      (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖ ^ 2) ≤ Y*L^B →
      let S := (harmonicCommonSupport Y).image Int.natAbs
      let N := ⌈4*Real.exp 2*Y⌉₊
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        Integrable (fun t => ‖fourDyadicBoxSum N δ α β γ
          (commonSourceBoxKernel Y a v c t) i j k l‖ ^ 2)
          (volume.restrict {t : ℝ | |t| ≤ L*Y/H})) →
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        (∫ t in {t : ℝ | |t| ≤ L*Y/H},
          ‖fourDyadicBoxSum N δ α β γ (commonSourceBoxKernel Y a v c t) i j k l‖ ^ 2) ≤ L^(-D)) →
      (∫ x in Set.Icc (c-1/H) (c+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) (harmonicCellSource Y Z a v F) x‖ ^ 2)
        ≤ Y*L^(-A) := by
  obtain ⟨D,hD,hred⟩ := eventually_common_centered_fourier_of_mellin hb A B
  refine ⟨D+9, by linarith, ?_⟩
  filter_upwards [hred,eventually_common_source_mellin_of_boxes,
    eventually_ge_atTop (1 : ℝ)] with L hred hboxes hL
  intro Y H Z a v c F δ α β γ hY hlog hH hHu hZ hF hEs S N hf hM
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by positivity : 0 ≤ b*L)).trans hY
  apply hred Y H c (harmonicCellSource Y Z a v F) hY hlog hH hHu hEs
  have h := hboxes (volume.restrict {t : ℝ | |t| ≤ L*Y/H}) Y Z a v c hY1 hlog hZ
    F δ α β γ hF (L^(-(D+9))) (Real.rpow_nonneg hLp.le _) hf hM
  have hpow : L ^ 9 * L ^ (-(D+9)) = L ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hLp]
    congr 1
    ring
  exact h.trans_eq (by rw [hpow])
end Bounty
end
section
namespace Bounty
section
variable
  (r d : ℕ)
  {q : ℕ}
  (χ : DirichletCharacter ℂ q)
  (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ)
include r d q χ ψ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_normalized_phase_twist
    (a : ℂ) (τ : ℝ) (n : ℕ) :
    (a*(χ (n : ZMod q)*typeIIPhase τ n))*
        unitAddCharDirichlet ψ (n : ZMod (r/d)) =
      a*(rationalProductCharacter r d χ ψ (n : ZMod (q*(r/d)))*typeIIPhase τ n) := by
  rw [rational_product_character_apply]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_left_twist
    (τ : ℝ) (n : ℕ) :
    (typeIIPhase τ n*χ (n : ZMod q))*unitAddCharDirichlet ψ (n : ZMod (r/d)) =
      typeIIPhase τ n*rationalProductCharacter r d χ ψ (n : ZMod (q*(r/d))) := by
  rw [rational_product_character_apply]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_weighted_phase_twist
    (a : ℂ) (τ : ℝ) (n : ℕ) :
    (a*χ (n : ZMod q)*typeIIPhase τ n)*unitAddCharDirichlet ψ (n : ZMod (r/d)) =
      a*rationalProductCharacter r d χ ψ (n : ZMod (q*(r/d)))*typeIIPhase τ n := by
  rw [rational_product_character_apply]
  ring
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_rational_multiplier
    (c L q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (t u : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
    (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
      (fun g : big => u g.val) → ℂ) (κ θ : ℕ → ℂ)
    (qRat dRat : ℕ) (ψ : AddChar (Additive (ZMod (qRat/dRat))ˣ) ℂ) (n : ℕ) :
    candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ t u big b κ θ n *
        rationalResidualGcdMultiplier qRat dRat ψ n =
      candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ t u big b κ
        (fun n => θ n*rationalResidualGcdMultiplier qRat dRat ψ n) n :=
  (candidate_selected_residual_full_multiplier c L q r jStar hr hj take hkeep ξ t u big b
    κ θ (rationalResidualGcdMultiplier qRat dRat ψ) n).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Enriched
end Enriched
end Bounty
end
end
