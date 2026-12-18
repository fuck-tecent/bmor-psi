import Conjectures.Erdos.P1057.Part048

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_cardinality_square_root_absorption {C Y U : ℝ} {N : ℕ}
    (hY : 0 < Y) (_hC : 0 ≤ C) (hcard : C ≤ Y ^ (1 / 20 : ℝ))
    (hN : (N : ℝ) ≤ 4 * Y) (hconstant : 432 ≤ Y ^ (1 / 20 : ℝ))
    (hU : Y ^ (3 / 5 : ℝ) ≤ U) : C * (216 * Real.sqrt N) ≤ U := by
  have hsqrt : Real.sqrt N ≤ 2 * Real.sqrt Y := by
    calc
      _ ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt hN
      _ = 2 * Real.sqrt Y := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  calc
    C * (216 * Real.sqrt N) ≤ Y ^ (1 / 20 : ℝ) * (216 * (2 * Real.sqrt Y)) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
        (by positivity) (Real.rpow_nonneg hY.le _)
    _ = 432 * (Y ^ (1 / 20 : ℝ) * Y ^ (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]; ring
    _ ≤ Y ^ (1 / 20 : ℝ) * (Y ^ (1 / 20 : ℝ) * Y ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = Y ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hY, ← Real.rpow_add hY]; norm_num
    _ ≤ U := hU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_constant_le_rpow_of_log_lower {d ε K : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 0 < Y → d * L ≤ Real.log Y → K ≤ Y ^ ε := by
  filter_upwards [eventually_ge_atTop (Real.log K / (ε * d))] with L hL
  intro Y hY hlog
  have hscale : Real.log K ≤ (ε * d) * L := by
    have hh := (div_le_iff₀ (mul_pos hε hd)).mp hL
    nlinarith only [hh]
  calc
    K = Real.exp (Real.log K) := (Real.exp_log hK).symm
    _ ≤ Real.exp (Real.log Y * ε) := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left hlog hε.le
      nlinarith only [hscale, hh])
    _ = Y ^ ε := (Real.rpow_def_of_pos hY _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_exceptional_sparse_absorption
    {a beta c A B d : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R U : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ B) → Y ^ (3 / 5 : ℝ) ≤ U →
      ((primeExceptionalIntervals s coeff (L ^ (-A)) R).card : ℝ) *
        (216 * Real.sqrt (2 * ⌈R⌉₊ + 2 : ℕ)) ≤ U := by
  filter_upwards [eventually_prime_exceptional_bounded_coefficients_subpower
    ha ha1 hbeta hc hA hB hd (by norm_num : (0 : ℝ) < 1 / 20),
    eventually_constant_le_rpow_of_log_lower hd (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : (0 : ℝ) < 432),
    eventually_constant_le_rpow_of_log_lower hd zero_lt_one (by norm_num : (0 : ℝ) < 2)]
      with L hcount hconstant htwo
  intro s hs coeff Y P R U hY hlo hhi hPlo hPhi hR hRY hband hcoeff hU
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hY2 : 2 ≤ Y := by simpa only [Real.rpow_one] using htwo Y hY0 hlo
  exact sparse_cardinality_square_root_absorption hY0 (Nat.cast_nonneg _)
    (hcount s hs coeff Y P R hY hlo hhi hPlo hPhi hR hRY hband hcoeff)
    (prime_exceptional_time_span_le hR hRY hY2) (hconstant Y hY0 hlo) hU
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_pair_convolution_reciprocal_power_energy {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (β γ : ℕ → ℂ) (B C U : ℝ),
      0 ≤ B → 0 ≤ C → 1 ≤ U → Real.log U ≤ c*L → B*C ≤ L^E →
      (∀ n, ‖β n‖ ≤ B) → (∀ n, ‖γ n‖ ≤ C) →
      ∀ S : Finset ℕ, (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*U) →
        (∑ n ∈ S, ‖(∑ d ∈ n.divisors, β d*γ (n/d))/(n : ℂ)‖^2) ≤ L^(2*E+16)/U := by
  filter_upwards [eventually_four_convolution_reciprocal_power_energy (E := E) hc] with L hL
  intro β γ B C U hB hC hU hlog hprod hβ hγ S hS
  let e : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  have he : ∀ n, ‖e n‖ ≤ 1 := by intro n; dsimp [e]; split_ifs <;> norm_num
  have hh := hL e e β γ 1 1 B C U zero_le_one zero_le_one hB hC hU hlog
    (by simpa only [one_mul] using hprod) he he hβ hγ S hS
  have heq : (∑ n ∈ S, ‖endpointFourConvolution e e β γ n/(n : ℂ)‖^2) =
      ∑ n ∈ S, ‖(∑ d ∈ n.divisors, β d*γ (n/d))/(n : ℂ)‖^2 := by
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := (Nat.cast_pos.mp ((zero_lt_one.trans_le hU).trans_le (hS n hn).1)).ne'
    rw [endpoint_four_unit_left e β γ hn0,endpoint_triple_unit_left β γ hn0]
  rw [heq] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_triple_convolution_reciprocal_power_energy {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (α β γ : ℕ → ℂ) (A B C U : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ C → 1 ≤ U → Real.log U ≤ c*L → A*B*C ≤ L^E →
      (∀ n, ‖α n‖ ≤ A) → (∀ n, ‖β n‖ ≤ B) → (∀ n, ‖γ n‖ ≤ C) →
      ∀ S : Finset ℕ, (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*U) →
        (∑ n ∈ S, ‖endpointTripleConvolution α β γ n/(n : ℂ)‖^2) ≤ L^(2*E+16)/U := by
  filter_upwards [eventually_four_convolution_reciprocal_power_energy (E := E) hc] with L hL
  intro α β γ A B C U hA hB hC hU hlog hprod hα hβ hγ S hS
  let e : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  have he : ∀ n, ‖e n‖ ≤ 1 := by intro n; dsimp [e]; split_ifs <;> norm_num
  have hh := hL e α β γ 1 A B C U zero_le_one hA hB hC hU hlog
    (by simpa only [one_mul] using hprod) he hα hβ hγ S hS
  have heq : (∑ n ∈ S, ‖endpointFourConvolution e α β γ n/(n : ℂ)‖^2) =
      ∑ n ∈ S, ‖endpointTripleConvolution α β γ n/(n : ℂ)‖^2 := by
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := (Nat.cast_pos.mp ((zero_lt_one.trans_le hU).trans_le (hS n hn).1)).ne'
    rw [endpoint_four_unit_left α β γ hn0]
  rw [heq] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_masked_energy_le (S T : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ S, ‖if n ∈ T then f n else 0‖^2) ≤ ∑ n ∈ S, ‖f n‖^2 := by
  apply sum_le_sum
  intro n _
  split_ifs <;> simp only [norm_zero,zero_pow (by omega : 2 ≠ 0),le_refl]
  exact sq_nonneg _
end Bounty
end
section
open Finset Classical
namespace Bounty
section Ghost
variable {I K S : Type*} {N J ell B : ℕ} {Ps : S → Finset ℕ}
  {P : Fin N → Type*} (n : (g : Fin N) → P g → ℕ) (M : Fin N → ℕ)
  (steps : List (Option (I ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
  (i : Fin steps.length) (tag : I) (hi : steps.get i = some (.inl tag))
end Ghost
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_compatible_pair_sum_eq_cut_sum {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (F : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then F L R else 0) =
      ∑ d : PhysicalJointCutData P C ell,
        F (physicalCutGlue C d.1 d.2.1) (physicalCutGlue C d.1 d.2.2) := by
  let f : PhysicalMarkLists P J ell × PhysicalMarkLists P J ell → ℂ := fun x => F x.1 x.2
  have hs : (∑ x : PhysicalCompatibleMarkPair P C ell, f x.val) =
      ∑ x : PhysicalMarkLists P J ell × PhysicalMarkLists P J ell,
        if physicalSharedCompatible C x.1 x.2 then f x else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) f).symm
  have he := (physicalCutPairEquiv P C ell).symm.sum_comp
    (fun x : PhysicalCompatibleMarkPair P C ell => f x.val)
  rw [Fintype.sum_prod_type] at hs
  calc
    _ = ∑ x : PhysicalCompatibleMarkPair P C ell, f x.val := hs.symm
    _ = ∑ d : PhysicalJointCutData P C ell,
        f ((physicalCutPairEquiv P C ell).symm d).val := he.symm
    _ = _ := by
      apply sum_congr rfl
      intro d _
      simp only [f, physical_cut_pair_inverse_left, physical_cut_pair_inverse_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_joint_normalized_sum_eq_shared_draw_sum {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J)) (V : G → ℝ)
    (F : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) * F L R else 0) =
      ∑ d : PhysicalJointCutData P C ell,
        ((physicalAuxMass V (fun g => univ \ C g) (fun g j => d.1 g j) *
          physicalCompletionMass V C ell ^ 2 : ℝ) : ℂ) *
          F (physicalCutGlue C d.1 d.2.1) (physicalCutGlue C d.1 d.2.2) := by
  rw [physical_compatible_pair_sum_eq_cut_sum]
  apply sum_congr rfl
  intro d _
  rw [physical_shared_joint_normalization]
  have haux : physicalSharedAux C (physicalCutGlue C d.1 d.2.1) = fun g j => d.1 g j := by
    simpa only [physical_cut_pair_inverse_left] using physical_cut_pair_inverse_shared_aux C d
  rw [haux]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalRawCutGood {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (u v : GroupMarkedLists P (fun g => ell + (C g).card))
    (s : PhysicalAuxLabels P (fun g => univ \ C g)) : Prop :=
  (∀ g, Function.Injective (s g)) ∧
    ∀ g, Disjoint (Set.range (s g)) (Set.range (u g)) ∧
      Disjoint (Set.range (s g)) (Set.range (v g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRawCutData {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :=
  {x : (GroupMarkedLists P (fun g => ell + (C g).card) ×
      GroupMarkedLists P (fun g => ell + (C g).card)) ×
      PhysicalAuxLabels P (fun g => univ \ C g) // physicalRawCutGood C x.1.1 x.1.2 x.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutRawEquiv {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :
    PhysicalJointCutData P C ell ≃ PhysicalRawCutData P C ell where
  toFun d := ⟨((d.2.1.val,d.2.2.val),fun g j => d.1 g j),
    (fun g => (d.1 g).injective), fun g => ⟨d.2.1.property g,d.2.2.property g⟩⟩
  invFun x := ⟨(fun g => ⟨x.val.2 g,x.property.1 g⟩),
    ⟨x.val.1.1,fun g => (x.property.2 g).1⟩,
    ⟨x.val.1.2,fun g => (x.property.2 g).2⟩⟩
  left_inv d := by
    rcases d with ⟨s, ⟨u, hu⟩, ⟨v, hv⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨⟨u,v⟩,s⟩,h⟩
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_joint_cut_sum_eq_raw_sum {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (F : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) →
      PhysicalAuxLabels P (fun g => univ \ C g) → ℂ) :
    (∑ d : PhysicalJointCutData P C ell, F d.2.1.val d.2.2.val (fun g j => d.1 g j)) =
      ∑ u : GroupMarkedLists P (fun g => ell + (C g).card),
      ∑ v : GroupMarkedLists P (fun g => ell + (C g).card),
      ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        if physicalRawCutGood C u v s then F u v s else 0 := by
  let f : (GroupMarkedLists P (fun g => ell + (C g).card) ×
      GroupMarkedLists P (fun g => ell + (C g).card)) ×
      PhysicalAuxLabels P (fun g => univ \ C g) → ℂ := fun x => F x.1.1 x.1.2 x.2
  have hs : (∑ x : PhysicalRawCutData P C ell, f x.val) =
      ∑ x, if physicalRawCutGood C x.1.1 x.1.2 x.2 then f x else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) f).symm
  have he := (physicalCutRawEquiv P C ell).sum_comp
    (fun x : PhysicalRawCutData P C ell => f x.val)
  rw [Fintype.sum_prod_type] at hs
  rw [Fintype.sum_prod_type] at hs
  calc
    _ = ∑ x : PhysicalRawCutData P C ell, f x.val := he
    _ = _ := hs
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalQuotientPositions {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J : ℕ} (C : G → Finset (Fin J)) (ell : ℕ)
    (positions : Finset ℤ) : Finset ℤ :=
  univ.biUnion (fun L : PhysicalMarkLists P J ell =>
    positions.image (fun n => n / physicalSharedFactor C L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mem_quotient_positions {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (positions : Finset ℤ) (L : PhysicalMarkLists P J ell) {n : ℤ}
    (hn : n ∈ positions) :
    n / physicalSharedFactor C L ∈ physicalQuotientPositions P C ell positions := by
  exact mem_biUnion.mpr ⟨L, mem_univ _, mem_image.mpr ⟨n, hn, rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_reindex_guarded
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions W : Finset ℤ)
    (hW : ∀ L : PhysicalMarkLists P J ell, ∀ n ∈ positions,
      n / physicalSharedFactor C L ∈ W)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) :
    physicalFixedRootCorrelation V C q ζ k K aux positions f g Ψ Z =
      (physicalStateMass V J ell : ℂ) *
      ∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
        ∑ w ∈ W,
          if (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
              (physicalSharedFactor C L : ℤ) *
                (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions then
            physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L R
              ((physicalSharedFactor C L : ℤ) * w)
          else 0 := by
  rw [physical_fixed_root_all_lists]
  congr 1
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro R _
  have hs : (physicalSharedFactor C L : ℤ) ≠ 0 := by
    exact_mod_cast (physical_shared_factor_pos C L hprime).ne'
  rw [integer_guarded_position_sum hs positions W
    (fun n => if n + k * (physicalD C L aux : ℕ) ∈ positions then
      physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L R n else 0)]
  · apply sum_congr rfl
    intro w _
    have he : (physicalSharedFactor C L : ℤ) * w + k * (physicalD C L aux : ℕ) =
        (physicalSharedFactor C L : ℤ) * (w + k * (physicalFreeFactor C aux : ℕ)) := by
      rw [physical_D_shared_free, Nat.cast_mul]
      ring
    rw [he]
    split_ifs <;> simp_all
  · intro n _ hn
    have hL : ¬ ∀ g s, ((L g s).val : ℤ) ∣ n :=
      fun hm => hn (physical_shared_factor_dvd C L n hdis hprime hm)
    simp only [physicalRootPositionTerm, physicalVertexWeight, if_neg hL, zero_mul,
      Complex.ofReal_zero, mul_zero, ite_self]
  · intro n hn _ _
    exact hW L n hn
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def selectedMarkedEndpoint {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (big : Finset G)
    (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    (Q : Finset ℕ) (α β γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (markedDivisorWeight univ P q V t (n : ℤ) : ℂ) *
    groupMarkedAverage (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b *
    invariantTripleEndpoint Q α β γ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def selectedPeeledEndpoint {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (g : G) (k : ℕ)
    (big : Finset G)
    (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    (Q : Finset ℕ) (α β γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  endpointFourConvolution (fun p => if p ∈ P g then 1 / (V g : ℂ) else 0) α β
    (fun r => selectedMarkedWeight P Q q V (Function.update t g k) t big b (fun _ => 1) r *
      γ (primePoolFreePart Q r)) n
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  {q v : ℝ}
  (hq0 : 0 ≤ q)
  (hq1 : q < 1)
  (hv : 0 < v)
  (V : G → ℝ)
  (t : G → ℕ)
  (T : ℕ)
  (hV : ∀ g, v ≤ V g)
  (ht : ∀ g, t g ≤ T)
  (big : Finset G)
  (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
  {H : ℝ}
  (hH : 0 ≤ H)
  (hb : ∀ l, ‖b l‖ ≤ H)
  (Q : Finset ℕ)
  (α β γ : ℕ → ℂ)
  {A B C : ℝ}
  (hA : 0 ≤ A)
  (hB : 0 ≤ B)
  (hC : 0 ≤ C)
  (hα : ∀ m, ‖α m‖ ≤ A)
  (hβ : ∀ p, ‖β p‖ ≤ B)
  (hγ : ∀ r, ‖γ r‖ ≤ C)
include G sharedInstance1 P q v hq0 hq1 hv V t T hV ht big b H hH hb Q α β γ A B C hA hB hC hα hβ hγ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_marked_endpoint_energy
    (positions : Finset ℕ) (N : ℕ) (hN : ∀ n ∈ positions, n ≤ N) :
    (∑ n ∈ positions, ‖selectedMarkedEndpoint P q V t big b Q α β γ n‖ ^ 2) ≤
      ((markedDivisorBound q v T) ^ Fintype.card G * H) ^ 2 *
        ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) := by
  let M := (markedDivisorBound q v T) ^ Fintype.card G
  have hM : 0 ≤ M := pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound q v T)) _
  have hn (n : ℕ) : ‖selectedMarkedEndpoint P q V t big b Q α β γ n‖ ≤
      (M*H) * ‖invariantTripleEndpoint Q α β γ n‖ := by
    have hW := marked_divisor_weight_nonneg univ P hq0 V t
      (fun g _ => hv.le.trans (hV g)) (n : ℤ)
    have hWb : markedDivisorWeight univ P q V t (n : ℤ) ≤ M := by
      simpa only [card_univ] using marked_divisor_weight_le_pow univ P hq0 hq1 hv
        V t T (fun g _ => hV g) (fun g _ => ht g) (n : ℤ)
    have havg := group_marked_average_norm_le
      (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b hH (fun l => hb l.val)
    unfold selectedMarkedEndpoint
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hWb havg (norm_nonneg _) hM) (norm_nonneg _)
  have he := invariant_triple_endpoint_divisible_energy Q α β γ hA hB hC hα hβ hγ
    positions 1 N (by simp [Nat.mem_factoredNumbers]) (by intro n _; exact one_dvd n) hN
  simp only [Nat.cast_one, div_one] at he
  calc
    _ ≤ ∑ n ∈ positions, (M*H)^2 * ‖invariantTripleEndpoint Q α β γ n‖^2 := by
      apply sum_le_sum
      intro n _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hn n) 2
    _ = (M*H)^2 * ∑ n ∈ positions, ‖invariantTripleEndpoint Q α β γ n‖^2 :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_shifted_endpoint_energy
    (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hpos : ∀ n ∈ S, 0 < n+δ ∧ n+δ ≤ (N : ℤ)) :
    (∑ n ∈ S, ‖selectedMarkedEndpoint P q V t big b Q α β γ (n+δ).natAbs‖ ^ 2) ≤
      ((markedDivisorBound q v T) ^ Fintype.card G * H) ^ 2 *
        ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) := by
  rw [sum_shift_natAbs S δ
    (fun m => ‖selectedMarkedEndpoint P q V t big b Q α β γ m‖ ^ 2)
    (fun n hn => (hpos n hn).1.le)]
  exact selected_marked_endpoint_energy P hq0 hq1 hv V t T hV ht big b hH hb
    Q α β γ hA hB hC hα hβ hγ _ N
    (fun m hm => (shifted_natAbs_image_bounds S δ N hpos m hm).2)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_shifted_peel_error_energy
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g, v ≤ V g) (ht : ∀ g, t g ≤ T)
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (k : ℕ) (htg : t g = k + 1) (big : Finset G) (hsmall : g ∉ big)
    (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ l, ‖b l‖ ≤ H)
    (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q) (α β γ : ℕ → ℂ)
    (hαfree : ∀ d, ¬ Disjoint d.primeFactors Q → α d = 0)
    (hβfree : ∀ d, ¬ Disjoint d.primeFactors Q → β d = 0)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hpos : ∀ n ∈ S, 0 < n+δ ∧ n+δ ≤ (N : ℤ)) :
    (∑ n ∈ S, ‖selectedMarkedEndpoint P q V t big b Q α β γ (n+δ).natAbs -
      selectedPeeledEndpoint P q V t g k big b Q α β γ (n+δ).natAbs‖ ^ 2) ≤
      H ^ 2 * (((markedDivisorBound q v T) ^ Fintype.card G * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2)) := by
  rw [sum_shift_natAbs S δ
    (fun m => ‖selectedMarkedEndpoint P q V t big b Q α β γ m -
      selectedPeeledEndpoint P q V t g k big b Q α β γ m‖ ^ 2)
    (fun n hn => (hpos n hn).1.le)]
  exact selected_four_convolution_error_energy P hq0 hq1 hv V t T hV ht hprime hdis
    g k htg big hsmall b hH hb Q hQ α β γ hαfree hβfree hA hB hC hα hβ hγ
    _ N (shifted_natAbs_image_bounds S δ N hpos)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_box_supported_sum (S D A B C : Finset ℕ)
    (δ α β γ F : ℕ → ℂ) (hF : ∀ n, n ∉ S → F n = 0) :
    (∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
      if d*a*b*c ∈ S then δ d*α a*β b*γ c*F (d*a*b*c) else 0) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        δ d*α a*β b*γ c*F (d*a*b*c) := by
  classical
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases h : d*a*b*c ∈ S
  · rw [if_pos h]
  · rw [if_neg h, hF _ h, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_box_outside_support_zero (S D A B C : Finset ℕ)
    (δ α β γ F : ℕ → ℂ) (hF : ∀ n, n ∉ S → F n = 0)
    (hbox : ¬∃ d ∈ D, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, d*a*b*c ∈ S) :
    (∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
      δ d*α a*β b*γ c*F (d*a*b*c)) = 0 := by
  apply sum_eq_zero
  intro d hd
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply sum_eq_zero
  intro c hc
  rw [hF _ (fun h => hbox ⟨d,hd,a,ha,b,hb,c,hc,h⟩), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_supported_dyadic_boxes (S : Finset ℕ) (N : ℕ)
    (hS : ∀ n ∈ S, n ≤ N) (δ α β γ F : ℕ → ℂ)
    (hF : ∀ n, n ∉ S → F n = 0) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n*F n) =
      ∑ i ∈ dyadicNatIndices (Icc 1 N), ∑ j ∈ dyadicNatIndices (Icc 1 N),
      ∑ k ∈ dyadicNatIndices (Icc 1 N), ∑ l ∈ dyadicNatIndices (Icc 1 N),
        if ∃ d ∈ dyadicNatBucket (Icc 1 N) i, ∃ a ∈ dyadicNatBucket (Icc 1 N) j,
          ∃ b ∈ dyadicNatBucket (Icc 1 N) k, ∃ c ∈ dyadicNatBucket (Icc 1 N) l,
          d*a*b*c ∈ S then
        ∑ d ∈ dyadicNatBucket (Icc 1 N) i, ∑ a ∈ dyadicNatBucket (Icc 1 N) j,
        ∑ b ∈ dyadicNatBucket (Icc 1 N) k, ∑ c ∈ dyadicNatBucket (Icc 1 N) l,
          δ d*α a*β b*γ c*F (d*a*b*c) else 0 := by
  classical
  rw [endpoint_four_bounded_dyadic_transform S N hS]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [four_box_supported_sum S _ _ _ _ δ α β γ F hF]
  split_ifs with h
  · rfl
  · exact four_box_outside_support_zero S _ _ _ _ δ α β γ F hF h
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_additive_mellin_interval_constants {j : ℕ} (hj : 2 ≤ j) :
    ∃ Cj Cerr : ℝ, 0 < Cj ∧ 0 < Cerr ∧
      ∀ (S : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ S, 0 < n) →
      ∀ Y H : ℝ, 0 < Y → 1 ≤ H → H ≤ Y/8 →
      (4/H^2) * (∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v‖^2) ≤
        (Cj/Y) * (∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) +
          Cerr * (H/Y)^2 * (∑ n ∈ S, ‖a n‖^2) := by
  obtain ⟨Cj,hCj,hmellin⟩ := exists_local_log_mellin_energy_constant hj
  obtain ⟨C,hC,herr⟩ := exists_actual_local_kernel_error_constant
  refine ⟨24*Cj,8*C,by positivity,by positivity,?_⟩
  intro S a hSpos Y H hY hH hsmall
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hlog := hmellin S a hSpos (H/Y) Y (div_pos hHp hY) hY
  rw [div_mul_cancel₀ H hY.ne'] at hlog
  have hla := local_additive_convolution_contDiff S a H
  have hll := local_log_convolution_continuousOn S a hSpos hY H
  have hlaInt : IntegrableOn (fun v => ‖localAdditiveConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    (hla.continuous.norm.pow 2).integrableOn_Icc
  have hllInt : IntegrableOn (fun v => ‖localLogConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    (hll.norm.pow 2).integrableOn_Icc
  have hdInt : IntegrableOn (fun v => ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    ((hla.continuous.continuousOn.sub hll).norm.pow 2).integrableOn_Icc
  have htri (v : ℝ) : ‖localAdditiveConvolution S a H v‖^2 ≤
      2*‖localLogConvolution S a H v‖^2 +
        2*‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2 := by
    have hn := norm_add_le (localLogConvolution S a H v)
      (localAdditiveConvolution S a H v-localLogConvolution S a H v)
    have he : localLogConvolution S a H v + (localAdditiveConvolution S a H v-localLogConvolution S a H v) = localAdditiveConvolution S a H v := by abel
    rw [he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖localLogConvolution S a H v‖-
      ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖)]
  have hti := integral_mono hlaInt ((hllInt.const_mul 2).add (hdInt.const_mul 2)) htri
  simp only [Pi.add_apply] at hti
  rw [integral_add (hllInt.const_mul 2) (hdInt.const_mul 2), integral_const_mul,
    integral_const_mul] at hti
  have he := herr S a hSpos Y H hY hH hsmall
  simp_rw [← local_convolution_difference S a H] at he
  calc
    _ ≤ (8/H^2)*(∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
        8*((∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2)/H^2) := by
      have ht := mul_le_mul_of_nonneg_left hti (show 0 ≤ 4/H^2 by positivity)
      calc
        _ ≤ (4/H^2) * (2*(∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
            2*(∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2)) := ht
        _ = _ := by ring
    _ ≤ (8/H^2)*(3*Y*(H/Y)^2*Cj *
        ∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) +
        8*(C*(H/Y)^2*(∑ n ∈ S, ‖a n‖^2)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlog (by positivity))
        (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by
      have hc : (8/H^2)*(3*Y*(H/Y)^2*Cj) = 24*Cj/Y := by
        field_simp
        ring
      rw [← mul_assoc, hc]
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullRecordedTracePhase
    (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
    (initial : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B →
      List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
    (F : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :=
  finiteRecordedSchedulePhase (PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k)
    (physicalFullLedgerEventTarget C k) (physicalFullLedgerEventPhase C k ω β ρ V)
    tags (physicalFullTraceObservation C k tags cut) steps initial F
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_le_wide_bound {c L : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hL : 0 ≤ L)
    {p : ℕ} (hp : p ∈ candidateQBand (c * L) 0) :
    (p : ℝ) ≤ 16 * Real.exp L := by
  have hscale := (candidate_center_scale_bounds hc hr hcenter).1
  have hupper : (p : ℝ) ≤ Real.exp ((6/5 : ℝ) * (c * L)) := by
    simpa only [pow_zero, div_one] using
      ((mem_dyadicPrimeBand_iff (c * L) 1 (6/5) 0 p).mp hp).2.2
  have hexp : Real.exp ((6/5 : ℝ) * (c * L)) ≤ Real.exp L := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hscale hL
    nlinarith [mul_nonneg hc.le hL]
  exact (hupper.trans hexp).trans (by nlinarith [Real.exp_pos L])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_large_primitive_power_saving {c q theta : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (htheta : theta < 1/2) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar → ∀ N : ℕ,
      (N : ℝ) ≤ Real.exp (theta * L) →
      candidateLargePrimitiveTypeIMass c L q r jStar N ⌊Real.exp ((c/512)*L)⌋₊ ≤
        Real.exp L * L ^ (-B) := by
  have htheta' : (theta + 1/2) / 2 < (1/2 : ℝ) := by linarith
  filter_upwards [eventually_candidate_dyadic_block_decay hc hr hq0 hq1 hcenter htheta' (B + 5),
    eventually_dyadicConductorRange_scale_bounds c htheta,
    eventually_dyadicConductorRange_card_le_linear c htheta,
    eventually_dyadicNatIndices_card_le_linear,
    eventually_three_dyadic_counts_totient_factor_le_pow_five] with L hblock hscale hqcount hcount hcost
  intro jStar hj N hN
  have hL : 0 < L := hcost.1
  have hNexp : (N : ℝ) ≤ Real.exp L := by
    apply hN.trans
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcut : (c/512)*L = c*L/512 := by ring
  rw [hcut]
  let H : ℝ := (2 / Real.log 2 + 1) * L
  let CS : ℝ := (dyadicNatIndices (candidateQBand (c * L) 0)).card
  let CT : ℝ := (dyadicNatIndices (Icc 1 ⌊16 * Real.exp L⌋₊)).card
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hCS : CS ≤ H := by
    apply hcount ⌊16 * Real.exp L⌋₊ (candidateQBand (c * L) 0)
      (Nat.floor_le (by positivity))
    intro p hp
    exact Nat.le_floor (candidate_Q_zero_le_wide_bound hc hr hcenter hL.le hp)
  have hCT : CT ≤ H := by
    apply hcount ⌊16 * Real.exp L⌋₊ (Icc 1 ⌊16 * Real.exp L⌋₊)
      (Nat.floor_le (by positivity))
    intro n hn
    exact (mem_Icc.mp hn).2
  have hB : 0 ≤ Real.exp L * L ^ (-(B + 5)) := by positivity
  have hmain := candidate_large_mass_le_dyadic_blocks (mul_nonneg hc.le hL.le)
    q r jStar hr hj N ⌊Real.exp (c*L/512)⌋₊
    (Real.one_le_exp_iff.mpr hL.le) hNexp hH hB
    (fun h _ => hqcount N h hN) (by
      intro h hh k hk i hi j hj'
      obtain ⟨hRlo, hRhi, hRone⟩ := hscale N h k hN hk
      have hbase : ∀ f ∈ Icc (max 2 (⌊Real.exp (c*L/512)⌋₊ + 1)) (N / h), 0 < f := by
        intro f hf
        have hf2 : 2 ≤ f := (le_max_left _ _).trans (mem_Icc.mp hf).1
        omega
      have hQD : ∀ f ∈ dyadicNatBucket
          (Icc (max 2 (⌊Real.exp (c*L/512)⌋₊ + 1)) (N / h)) k,
          (2 : ℝ) ^ (k + 1) / 2 ≤ (f : ℝ) := by
        intro f hf
        have hlo := (dyadicNatBucket_bounds _ hbase hf).1
        have hloR : (2 : ℝ) ^ k ≤ f := by exact_mod_cast hlo
        have heq : (2 : ℝ) ^ (k + 1) / 2 = (2 : ℝ) ^ k := by rw [pow_succ]; ring
        rwa [heq]
      have hQR : ∀ f ∈ dyadicNatBucket
          (Icc (max 2 (⌊Real.exp (c*L/512)⌋₊ + 1)) (N / h)) k,
          (f : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        intro f hf
        exact_mod_cast (dyadicNatBucket_bounds _ hbase hf).2.le
      have hb := hblock jStar hj h ((2 : ℝ) ^ (k + 1))
        (by simpa only [hcut] using hRlo) hRhi _ hQD hQR i j
      unfold candidateRemainderCharacterVector
      exact hb)
  have hfactor :
      (2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L)) * H * CS * CT ≤ L ^ 5 :=
    hcost.2 H CS CT hH (by dsimp [CS]; positivity) (by dsimp [CT]; positivity) le_rfl hCS hCT
  calc
    _ ≤ (2 * primeEulerProductUpperConstant * Real.log (2 * Real.exp L)) * H * CS * CT *
        (Real.exp L * L ^ (-(B + 5))) := hmain
    _ ≤ L ^ 5 * (Real.exp L * L ^ (-(B + 5))) := mul_le_mul_of_nonneg_right hfactor hB
    _ = Real.exp L * L ^ (-B) := by
      have hpow : L ^ (5 : ℝ) = L ^ (5 : ℕ) := Real.rpow_natCast L 5
      rw [← hpow]
      calc
        _ = Real.exp L * (L ^ (5 : ℝ) * L ^ (-(B + 5))) := by ring
        _ = _ := by rw [← Real.rpow_add hL, show (5 : ℝ) + (-(B + 5)) = -B by ring]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedStateEdgeBlock (j : K) (aux : PhysicalAuxLabels P (C j))
    (σ τ : PhysicalPermutations (Fin N) J ell) (R : PhysicalMarkLists P J ell)
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) : ℂ :=
  physicalObservedMarkRow C k ω β retention ρ V hV none
    (fun o t => if o = .inl σ then
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j))
        (fun o u => if o = .inr (some ⟨j, aux⟩) ∧ u.1 = physicalPermuteLabels τ R then
          physicalObservedMarkRow C k ω β retention ρ V hV none
            (fun o v => if o = .inl (physicalInversePermutations τ) then F v else 0) u
          else 0) t
      else 0) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_state_edge_block_readout (j : K) (aux : PhysicalAuxLabels P (C j))
    (σ τ : PhysicalPermutations (Fin N) J ell) (R : PhysicalMarkLists P J ell)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s =
      physicalSelectedEdgeBlock C k ω β retention ρ V hV j aux σ τ R
        (physicalMarkRawExtension F R) s := by
  unfold physicalSelectedStateEdgeBlock physicalSelectedEdgeBlock
  apply congrArg (fun f => physicalObservedMarkRow C k ω β retention ρ V hV none f s)
  funext o t
  split_ifs with ho
  · apply congrArg (fun f => physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j)) f t)
    funext ob u
    split_ifs with hu
    · rw [physical_observed_selected_permutation_state, physical_observed_selected_permutation]
      congr 1
      have hm : physicalPermuteLabels (physicalInversePermutations τ) u.1 = R := by
        rw [hu.2, physical_permute_inverse]
      calc
        F (physicalPermuteLabels (physicalInversePermutations τ) u.1, u.2) =
            physicalMarkRawExtension F
              (physicalPermuteLabels (physicalInversePermutations τ) u.1)
              (physicalMarkRawReadout (physicalPermuteLabels (physicalInversePermutations τ) u.1, u.2)) :=
          (physical_mark_extension_roundtrip F
            (physicalPermuteLabels (physicalInversePermutations τ) u.1, u.2)).symm
        _ = physicalMarkRawExtension F R (physicalMarkRawReadout u) := by rw [hm]; rfl
    · rfl
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_state_edge_block_eq (j : K) (aux : PhysicalAuxLabels P (C j))
    (σ τ : PhysicalPermutations (Fin N) J ell) (R : PhysicalMarkLists P J ell)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s =
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
          (physicalFullMemoryState (C j) (physicalPermuteLabels σ s.1) s.2.2)).1 aux : ℂ) *
        if physicalListAdmissible (C j) aux (physicalPermuteLabels σ s.1) (physicalPermuteLabels τ R) then
          jointRawTensorCutoff B
            (physicalFullEdgeRawRow (B := B) (C j) (k j) (physicalPermuteLabels σ s.1)
              (physicalPermuteLabels τ R) β ρ V aux)
            (physicalMarkRawExtension F R) (physicalMarkRawReadout s)
        else 0 := by
  rw [physical_selected_state_edge_block_readout, physical_selected_edge_block_eq]
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_pair_sieve_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B C D m : ℕ) [NeZero m]
      (P : Finset ℕ) (rough banned : ℕ → Bool) {z : ℝ},
      A ≤ B → C ≤ D → 1 < z →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 3 ≤ p) →
      (∀ p ∈ P, ¬p ∣ m) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      ((pairSieveAvoidance A B C D m P rough banned).card : ℝ) ≤
        K * (((B : ℝ)-A)*((D : ℝ)-C)/(m : ℝ)) *
          (∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))) +
        ((m : ℝ)*(z^(10 : ℝ))^3 + (((B : ℝ)-A)+((D : ℝ)-C))*(z^(10 : ℝ))^2) := by
  obtain ⟨K, hK, hb⟩ := exists_finite_pair_sieve_estimate
  refine ⟨1+K*Real.exp (-2), by positivity, ?_⟩
  intro A B C D m hm P rough banned z hAB hCD hz hP hP3 hPm hPz
  have h := hb A B C D m P rough banned hAB hCD hz (h := 2)
    (by norm_num) (by decide) hP hP3 hPm hPz
  norm_num only [Nat.cast_ofNat] at h
  let V := ∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => by
    have hg := (pair_sieve_density_bounds (hP3 p hp) (rough p) (banned p)).2.1
    linarith)
  have hX : 0 ≤ (B : ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hY : 0 ≤ (D : ℝ)-C := sub_nonneg.mpr (Nat.cast_le.mpr hCD)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hphi : (m.totient : ℝ) ≤ m := Nat.cast_le.mpr (Nat.totient_le m)
  have hmain : ((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2 ≤
      ((B : ℝ)-A)*((D : ℝ)-C)/(m : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
    have hid : (((B : ℝ)-A)*((D : ℝ)-C)/(m : ℝ))*(m : ℝ)^2 =
        ((B : ℝ)-A)*((D : ℝ)-C)*(m : ℝ) := by field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_left hphi (mul_nonneg hX hY)
  have hsmall := (le_abs_self _).trans h
  have hmainV := mul_le_mul_of_nonneg_right hmain hV
  have hcoeff : 0 ≤ 1+K*Real.exp (-2) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmainV hcoeff
  dsimp [V] at hscaled
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_pair_sieve_product_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B C D m : ℕ) [NeZero m]
      (P : Finset ℕ) (rough banned : ℕ → Bool) {z : ℝ},
      A ≤ B → C ≤ D → 1 < z →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 3 ≤ p) →
      (∀ p ∈ P, ¬p ∣ m) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      ((pairSieveAvoidance A B C D m P rough banned).card : ℝ) ≤
        K * (((B : ℝ)-A)*((D : ℝ)-C)/(m : ℝ)) *
          (∏ p ∈ P.filter (fun p => rough p = true), (1 - 1/(p : ℝ)))^2 *
          (∏ p ∈ P.filter (fun p => banned p = true), (1 - 1/(p : ℝ))) +
        ((m : ℝ)*(z^(10 : ℝ))^3 + (((B : ℝ)-A)+((D : ℝ)-C))*(z^(10 : ℝ))^2) := by
  obtain ⟨K, hK, hb⟩ := exists_finite_pair_sieve_upper
  refine ⟨4*K, by positivity, ?_⟩
  intro A B C D m hm P rough banned z hAB hCD hz hP hP3 hPm hPz
  have h := hb A B C D m P rough banned hAB hCD hz hP hP3 hPm hPz
  have hX : 0 ≤ (B : ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hY : 0 ≤ (D : ℝ)-C := sub_nonneg.mpr (Nat.cast_le.mpr hCD)
  have hc : 0 ≤ K * (((B : ℝ)-A)*((D : ℝ)-C)/(m : ℝ)) := by positivity
  have he := mul_le_mul_of_nonneg_left (pair_sieve_euler_product_le P hP3 rough banned) hc
  apply h.trans
  exact add_le_add (he.trans_eq (by ring)) le_rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K A H : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
end Physical
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_disjoint_pool_comparison
    (hZ : PrimitiveZeroFreeHalfPlane) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : RepeatedBigLists P J ell → ℂ,
    f ∈ repeatedBigSymmetricSubspace → g ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
        (repeatedBigPrimeRawRow P V ζ Θ) f g -
      ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
            (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (repeatedBigActiveMass V (fun _ _ => 1)) f) *
        Real.sqrt (finiteWeightedEnergy (repeatedBigActiveMass V (fun _ _ => 1)) g) := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_prime_grouped_disjoint_pool_comparison.{0}
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm] with L hcomp
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ f g hf hg slots kept
  have hVpos (j : G) : 0 < V j := hv.trans_le (hV j)
  have hPpos (j : G) (p : ℕ) (hp : p ∈ P j) : 0 < p := (hP j p hp).1.pos
  have hμ (j : G) (p : P j) : physicalLabelLaw V j p ≠ 0 := by
    unfold physicalLabelLaw
    apply div_ne_zero one_ne_zero
    exact mul_ne_zero (hVpos j).ne' (by exact_mod_cast (hPpos j p.val p.property).ne')
  have hslots (j : G) : Disjoint (slots j) (repeatedBigPrimeTailSlots J ell) := by
    apply disjoint_left.mpr
    intro i hi ht
    rcases mem_map.mp hi with ⟨k, _, rfl⟩
    rcases mem_map.mp ht with ⟨l, _, he⟩
    cases he
  have hcount (j : G) : (slots j).card = m := by
    simpa only [slots, card_map] using hp j
  have htailcount (j : G) : (repeatedBigPrimeTailSlots J ell).card = ell := by
    simp only [repeatedBigPrimeTailSlots, card_map, card_univ, Fintype.card_fin]
  have hbound := hcomp P V hdisj hP hmass hV hlog hcard hband slots
    (fun _ => repeatedBigPrimeTailSlots J ell) hslots ell hcount htailcount
    r t hrt (repeatedBigFlatActive J ell) (repeatedBigPrimeTailSlots_compl J ell)
    ζ Θ hζ f g ((repeated_big_symmetric_iff_group_slot_symmetric f).mp hf)
      ((repeated_big_symmetric_iff_group_slot_symmetric g).mp hg)
  have hraw := repeated_big_prime_raw_pairing P V
    (fun j => physical_label_law_sum V j (hVpos j) (hmass j)) hμ ζ Θ f g
  change cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
    (repeatedBigPrimeRawRow P V ζ Θ) f g = _ at hraw
  have hsub (u : Finset G) : u.sigma slots ⊆ repeatedBigFlatActive J ell := by
    rintro ⟨j, i⟩ hi
    rcases mem_map.mp (mem_sigma.mp hi).2 with ⟨k, _, rfl⟩
    exact repeatedBigFlatActive_mem_inl J ell j k
  have hrt' : Disjoint (r.sigma slots) (t.sigma slots) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp hrt (mem_sigma.mp hi).1 (mem_sigma.mp hj).1
  have hpair (A : Finset (RepeatedBigFlatIndex G J ell))
      (hA : A ∈ cleanNonemptySubsets (r.sigma slots))
      (B : Finset (RepeatedBigFlatIndex G J ell))
      (hB : B ∈ cleanNonemptySubsets (t.sigma slots)) :
      cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
          (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g =
        cleanKernelPairing
          (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
          (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
            (fun i => V i.1) (repeatedBigFlatActive J ell) Q h kept kept ζ Θ A B)
          (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) f)
          (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) g) := by
    have ha := ((clean_mem_nonempty_subsets _ _).mp hA).2
    have hb := ((clean_mem_nonempty_subsets _ _).mp hB).2
    simpa only [finiteGroupedTailTest, repeatedBigPrimeTailSlots_compl] using
      repeated_big_prime_comparison_pairing_tail_eq P V hVpos hPpos hmass A B
        (ha.trans (hsub r)) (hb.trans (hsub t)) (hrt'.mono ha hb)
        Q h kept kept ζ Θ f g
  have hsum :
      (∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
            (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g) =
      ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing
            (finiteProductWeight (fun i : RepeatedBigFlatIndex G J ell => physicalLabelLaw V i.1))
            (primeAsymmetricComparisonKernel (fun i : RepeatedBigFlatIndex G J ell => P i.1)
              (fun i => V i.1) (repeatedBigFlatActive J ell) Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) f)
            (finiteGroupedTailTest (physicalLabelLaw V) (fun _ => repeatedBigPrimeTailSlots J ell) g) := by
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro B hB
    rw [hpair A hA B hB]
  rw [hraw, hsum, repeated_big_active_mass_product V]
  exact hbound
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (hedge : ∀ k H x e,
    edgePhase k H x e =
      (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
          FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
        edgePhase k (fun _ => ∅) x e)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hedge in
theorem full_mixed_ledger_path_phase_factor (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B) (p : FullMixedLedgerPath n S B A Δ D steps x)
    (hx : FullMixedLedgerCovers n B x)
    (hp : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps x p ≠ 0) :
    finiteEventLocalPhase
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D) (fullMixedLedgerPhase n S B A Δ D edgePhase)
      steps x p =
    (if ∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z → z.2 ∉ x.1 z.1
      then 1 else 0) *
    (if ∀ (a b : FullMixedBirthAddress S B steps) z,
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p b = some z → a = b
      then 1 else 0) *
    finiteEventLocalPhase
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullMixedBirthResidualPhase n S B A Δ D edgePhase tag s.2) steps x p := by
  have h := finite_event_local_phase_indicator_factor
    (fun tag (s : FullMixedLedgerState n (M := M) B) =>
      FullPermutationMixedEvent n S B A Δ D tag s.2)
    (fullMixedLedgerTarget n S B A Δ D)
    (fullMixedLedgerPhase n S B A Δ D edgePhase)
    (fun tag s => fullMixedBirthResidualPhase n S B A Δ D edgePhase tag s.2)
    (fun tag s e => FullMixedLocalBirthAvoids n S B A Δ D s.1 tag s.2 e ∧
      FullMixedLocalBirthDistinct n S B A Δ D tag s.2 e)
    (fun tag s e => by
      have hlocal := full_mixed_local_freshness_factor n S B A Δ D edgePhase hedge tag s e
      by_cases hc : FullMixedLocalBirthAvoids n S B A Δ D s.1 tag s.2 e ∧
          FullMixedLocalBirthDistinct n S B A Δ D tag s.2 e
      · simpa only [if_pos hc] using hlocal
      · simpa only [if_neg hc] using hlocal) steps x p
  refine h.trans ?_
  apply congrArg (fun z : ℂ => z * _)
  exact complex_indicator_and_of_iff _ _ _ _ _ _
    (full_mixed_path_local_freshness_global_iff n S B A Δ D steps x p ω μ q ρ V hx hp)
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Edge
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ)
  (H : (g : Fin N) → Finset ↥(P g))
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_phase_target_injective
    (L : PhysicalMarkLists P J ell)
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
    (hp : physicalFullEndpointPhase C k L H q ω μ ρ V e ≠ 0) :
    FullActiveInjective (fullActiveEdgeEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) (physicalFullMemoryState C L q) e) := by
  have hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0 := by
    intro h
    apply hp
    simp only [physicalFullEndpointPhase, if_pos h]
  have hsum : (∑ R : PhysicalMarkLists P J ell, physicalFullEdgePhase C k L R H q e) ≠ 0 := by
    simpa only [physicalFullEndpointPhase, if_neg hw] using hp
  obtain ⟨R, _, hR⟩ := exists_ne_zero_of_sum_ne_zero hsum
  rw [physical_full_edge_target_of_nonzero C k L R H q ω μ ρ V e hw hR]
  exact physical_full_state_injective C R _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_global_phase_target_injective
    (x : PhysicalFullBoundedState P J ell B) (e : PhysicalFullEdgeEvent C k x)
    (hp : physicalFullGlobalEdgePhase C k H ω μ ρ V x e ≠ 0) :
    FullActiveInjective (fullActiveEdgeEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x e) := by
  have hx : FullActiveInjective x := by
    by_contra hn
    apply hp
    simp only [physicalFullGlobalEdgePhase, dif_neg hn]
  have hencoded (L : PhysicalMarkLists P J ell)
      (q : (g : Fin N) → BoundedOrderedTuple
        (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
      (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
      (he : physicalFullGlobalEdgePhase C k H ω μ ρ V (physicalFullMemoryState C L q) e ≠ 0) :
      FullActiveInjective (fullActiveEdgeEventTarget (fun g (p : ↥(P g)) => p.val)
        (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
        (physicalFullEdgeDelta C k) (physicalFullEdgeD C) (physicalFullMemoryState C L q) e) := by
    rw [physical_full_global_edge_phase_encode] at he
    exact physical_endpoint_phase_target_injective C k H ω μ ρ V L q e he
  have h := hencoded (physicalFullStateLabels C x hx) (fun g => (x g).2)
  rw [physical_full_state_encode_labels C x hx] at h
  exact h e hp
end Edge
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_phase_target_injective (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s)
    (hs : FullActiveInjective s.2)
    (hp : physicalFullLedgerEventPhase C k ω β ρ V tag s e ≠ 0) :
    FullActiveInjective (physicalFullLedgerEventTarget C k tag s e).2 := by
  cases tag with
  | none =>
    intro g
    exact (hs g).comp (e.down g).injective
  | some tag =>
    cases tag with
    | inl i =>
      intro g
      change Function.Injective ((fullPermutationMixedEventTarget _ _ _ _ _ _
        (some (.inl i)) s.2 e g).1)
      rw [fullPermutationMixedEventTarget_ghost_active]
      exact hs g
    | inr j =>
      exact physical_global_phase_target_injective (C j) (k j) s.1 (ω j)
        (fun g p => β g p / V g) ρ V s.2 e hp
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_logarithmic_proxy_uniform_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ n : ℕ, Real.exp (a*L) ≤ (n : ℝ) →
        0 ≤ primeLogarithmicProxy L S n ∧ primeLogarithmicProxy L S n ≤ 1 ∧
        primeLogarithmicProxy L S n ≤
          C/(L*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))) ∧
        |(if n.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S n| ≤ 1 := by
  have ha2 : 0 < a/2 := by positivity
  obtain ⟨C, hC, hproxy⟩ := exists_prime_cell_proxy_uniform_bound ha2
  refine ⟨C, hC, ?_⟩
  intro S hS
  filter_upwards [eventually_logarithmic_cell_dyad_bounds ha hS, hproxy S]
    with L hcells hb
  intro n hn
  have hn0 : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
  have hF : ∀ i ∈ ({n} : Finset ℕ), (n : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*n := by
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨le_rfl, by linarith⟩
  have hbase := (hcells.2 (n : ℝ) hn {n} hF).2 (logarithmicCellIndex (L^(-S)) n)
    (mem_image.mpr ⟨n, mem_singleton_self n, rfl⟩)
  have hv := hb _ hbase n
  change 0 ≤ primeLogarithmicProxy L S n ∧ primeLogarithmicProxy L S n ≤ 1 ∧
    primeLogarithmicProxy L S n ≤ C/(L*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))) at hv
  refine ⟨hv.1, hv.2.1, hv.2.2, ?_⟩
  split <;> rw [abs_le] <;> constructor <;> linarith [hv.1, hv.2.1]
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_logarithmic_proxy_mellin_power_bound {a S T : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n, (primeLogarithmicProxy L S i : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_logarithmic_cell_dyad_bounds ha hS,
    eventually_prime_proxy_cell_mellin_power_bound ha2 hT S (Bsave+S+1)]
    with L hcells hlocal
  have hL := hcells.1
  have hδ : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  intro Y hY r hr χ hχ hrT v hv m n _hmn hYm hn
  let F := Ioc m n
  let f := fun i : ℕ => (primeLogarithmicProxy L S i : ℂ)*
    harmonicMellinWeight v i*χ (i : ZMod r)
  have hF : ∀ i ∈ F, Y ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*Y := by
    intro i hi
    exact ⟨hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1),
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hn⟩
  obtain ⟨hcount, hbases⟩ := hcells.2 Y hY F hF
  have hYsmall : Real.exp ((a/2)*L) ≤ Y := by
    apply le_trans _ hY
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hfiber : ∀ k ∈ logarithmicCellIndices (L^(-S)) F,
      ‖∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i‖ ≤
        L^(-(Bsave+S+1)) := by
    intro k hk
    let Z := logarithmicCellBase (L^(-S)) k
    let lo := max m ⌊Z⌋₊
    let hi := min n ⌊Real.exp (L^(-S))*Z⌋₊
    have heq : (∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i) =
        ∑ i ∈ Ioc lo hi, (primeCellProxy L S Z i : ℂ)*harmonicMellinWeight v i*χ (i : ZMod r) := by
      change (∑ i ∈ (Ioc m n).filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i) = _
      rw [logarithmic_interval_fiber hδ]
      apply sum_congr rfl
      intro i hiI
      have hiC : i ∈ logarithmicCellSet (L^(-S)) k := mem_Ioc.mpr
        ⟨(le_max_right _ _).trans_lt (mem_Ioc.mp hiI).1,
          (mem_Ioc.mp hiI).2.trans (min_le_right _ _)⟩
      dsimp [f]
      rw [prime_logarithmic_proxy_eq_on_cell hL hiC]
    rw [heq]
    by_cases hlohi : lo ≤ hi
    · apply hlocal Y Z hYsmall (hbases k hk) r χ hχ hrT v hv lo hi hlohi
      · exact hYm.trans (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left _ _) 1))
      · exact (Nat.cast_le.mpr (min_le_left _ _)).trans hn
      · exact le_max_right _ _
      · exact min_le_right _ _
    · rw [Ioc_eq_empty_of_le (by omega : hi ≤ lo), sum_empty, norm_zero]
      positivity
  change ‖∑ i ∈ F, f i‖ ≤ _
  rw [← sum_logarithmic_cell_fibers (L^(-S)) F f]
  calc
    _ ≤ ∑ k ∈ logarithmicCellIndices (L^(-S)) F,
        ‖∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ logarithmicCellIndices (L^(-S)) F, L^(-(Bsave+S+1)) := sum_le_sum hfiber
    _ = ((logarithmicCellIndices (L^(-S)) F).card : ℝ)*L^(-(Bsave+S+1)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ L^(S+1)*L^(-(Bsave+S+1)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = L^(-Bsave) := by rw [← Real.rpow_add hL]; congr 1; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_logarithmic_proxy_prefix_bound {a S : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ m n : ℕ, Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)‖ ≤
          8*L^(-S)*Y+2 := by
  classical
  have ha2 : 0 < a/2 := by positivity
  obtain ⟨C, _, hproxy⟩ := exists_prime_cell_proxy_uniform_bound ha2
  filter_upwards [eventually_logarithmic_cell_dyad_bounds ha hS,
    eventually_rough_logarithmic_cell_count_pos ha2 S, hproxy S,
    eventually_ge_atTop (1 : ℝ)] with L hcells hden hunit hL1
  have hL := hcells.1
  have hδ : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  have hδ1 : L^(-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  intro Y hY m n hYm hn
  let δ := L^(-S)
  let g := fun i : ℕ => (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hF : ∀ i ∈ Ioc m n, Y ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*Y := by
    intro i hi
    exact ⟨hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1),
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hn⟩
  have hbases := (hcells.2 Y hY (Ioc m n) hF).2
  have hzero : ∀ k ∈ logarithmicCellIndices δ (Ioc m n),
      ∑ i ∈ logarithmicCellSet δ k, g i = 0 := by
    intro k hk
    have hR := (hden (logarithmicCellBase δ k) (hbases k hk)).1
    have hz := prime_cell_proxy_full_cell_zero_sum hR
    have heq : (∑ i ∈ logarithmicCellSet δ k, g i) =
        ∑ i ∈ logarithmicCellSet δ k,
          (((if i.Prime then 1 else 0 : ℝ)-primeCellProxy L S (logarithmicCellBase δ k) i : ℝ) : ℂ) := by
      apply sum_congr rfl
      intro i hi
      dsimp [g]
      rw [prime_logarithmic_proxy_eq_on_cell hL hi]
    rw [heq]
    dsimp [logarithmicCellSet, δ]
    exact_mod_cast hz
  have hmass : ∀ k ∈ logarithmicCellIndices δ (Ioc m n),
      (∑ i ∈ logarithmicCellSet δ k, ‖g i‖) ≤ 4*δ*Y+1 := by
    intro k hk
    let Z := logarithmicCellBase δ k
    have hZ : 0 < Z := logarithmic_cell_base_pos δ k
    have hZsmall : Z ≤ 2*Y := by
      obtain ⟨i, hi, hiK⟩ := mem_image.mp hk
      have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      have hiC := (mem_logarithmic_cell_iff hδ hi0 k).mpr hiK
      exact (Nat.lt_of_floor_lt (mem_Ioc.mp hiC).1).le.trans (hF i hi).2
    have hu := hunit Z (hbases k hk)
    have hnorm : ∀ i ∈ logarithmicCellSet δ k, ‖g i‖ ≤ 1 := by
      intro i hi
      dsimp [g]
      rw [prime_logarithmic_proxy_eq_on_cell hL hi, Complex.norm_real, Real.norm_eq_abs]
      have hlo := (hu i).1
      have hup := (hu i).2.1
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hZB : Z ≤ Real.exp δ*Z := le_mul_of_one_le_left hZ.le (Real.one_le_exp hδ.le)
    have hcard : ((logarithmicCellSet δ k).card : ℝ) ≤ Real.exp δ*Z-Z+1 := by
      apply nat_finset_card_le_real_span _ hZB
      intro i hi
      exact ⟨(Nat.lt_of_floor_lt (mem_Ioc.mp hi).1).le,
        (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans (Nat.floor_le (by positivity))⟩
    have hexp : Real.exp δ-1 ≤ 2*δ := by
      have he := Real.abs_exp_sub_one_le (show |δ| ≤ 1 by rwa [abs_of_pos hδ])
      rw [abs_of_pos hδ] at he
      exact (le_abs_self _).trans he
    calc
      _ ≤ ∑ _i ∈ logarithmicCellSet δ k, (1 : ℝ) := sum_le_sum hnorm
      _ = ((logarithmicCellSet δ k).card : ℝ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ Real.exp δ*Z-Z+1 := hcard
      _ = (Real.exp δ-1)*Z+1 := by ring
      _ ≤ (2*δ)*Z+1 := by gcongr
      _ ≤ 4*δ*Y+1 := by nlinarith [mul_le_mul_of_nonneg_left hZsmall hδ.le]
  have hb := logarithmic_interval_cancellation_bound hδ m n g
    (M := 4*δ*Y+1) (by positivity) hzero hmass
  convert hb using 1
  dsimp [δ, g]
  ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Enriched
variable {Ghost Edge : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Edge → Fin N → Finset (Fin J)) (k : Edge → ℤ)
    (ω : ∀ a, SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C a g)) → PhysicalAuxLabels P (C a) → ℝ)
    (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (Θ : ∀ a, ((g : Fin N) → Fin (J + ell) → ↥(P g)) →
      ((g : Fin N) → Fin (J + ell) → ↥(P g)) → PhysicalAuxLabels P (C a) → ℂ)
end Enriched
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_cell_mellin_power_bound {a T γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hT : 0 ≤ T) (S Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y Z : ℝ, Real.exp (a*L) ≤ Y → Real.exp (a*L) ≤ Z →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ⌊Z⌋₊ ≤ m → n ≤ ⌊Real.exp (L^(-S))*Z⌋₊ →
        ‖∑ i ∈ Ioc m n, (roughTestCellProxy γ L S Z i : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_rough_interval_mellin_power_bound ha hT Bsave, eventually_rough_test_proxy_cutoff hγ]
    with L hrough hcut
  intro Y Z hY _hZ r hr χ hχ hrT v hv m n hmn hYm hn hZm hnZ
  have hc := rough_test_cell_coefficient_bounds (S := S) (Y := Z) hcut
  have hraw := hrough Y hY r χ hχ hrT v hv m n hmn hYm hn
  have hid : (∑ i ∈ Ioc m n, (roughTestCellProxy γ L S Z i : ℂ)*
      harmonicMellinWeight v i*χ (i : ZMod r)) =
      (roughTestCellProxyCoefficient γ L S Z : ℂ)*
        ∑ i ∈ (Ioc m n).filter (fun i : ℕ =>
          ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)),
          harmonicMellinWeight v i*χ (i : ZMod r) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro i hi
    have hiI : i ∈ Ioc ⌊Z⌋₊ ⌊Real.exp (L^(-S))*Z⌋₊ :=
      mem_Ioc.mpr ⟨hZm.trans_lt (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hnZ⟩
    by_cases hp : ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)
    · have hiR : i ∈ roughBand Z (Real.exp (L^(-S))*Z) (Real.exp (Real.sqrt L)) :=
        mem_filter.mpr ⟨hiI, hp⟩
      simp only [roughTestCellProxy, if_pos hiR, if_pos hp, mul_assoc]
    · have hiR : i ∉ roughBand Z (Real.exp (L^(-S))*Z) (Real.exp (Real.sqrt L)) :=
        fun hh => hp (mem_filter.mp hh).2
      simp only [roughTestCellProxy, if_neg hiR, if_neg hp, Complex.ofReal_zero, zero_mul]
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_mul hc.2 hraw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_logarithmic_proxy_principal_identity (γ L S : ℝ) {n r : ℕ}
    (hcut : Real.sqrt L ≤ γ*L) (hn : 0 < n)
    (hr : 0 < r) (hrW : (r : ℝ) ≤ Real.exp (Real.sqrt L)) :
    ((roughTestIndicator γ L n-roughTestLogarithmicProxy γ L S n : ℝ) : ℂ)*
      (1 : DirichletCharacter ℂ r) (n : ZMod r) =
    ((roughTestIndicator γ L n-roughTestLogarithmicProxy γ L S n : ℝ) : ℂ) := by
  classical
  by_cases ht : exponentialRoughTest γ L n
  · have hcop : n.Coprime r := coprime_of_small_prime_avoidance hr hrW (by
      intro p hp hpn
      have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2, hpn, hn.ne'⟩
      have hlarge := (Real.exp_le_exp.mpr hcut).trans_lt (ht p hpf)
      have hsmall := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
        (Nat.floor_le (Real.exp_pos (Real.sqrt L)).le)
      exact (not_lt_of_ge hsmall) hlarge)
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
  · by_cases hz : roughTestLogarithmicProxy γ L S n = 0
    · simp only [roughTestIndicator, if_neg ht, hz, sub_zero, Complex.ofReal_zero, zero_mul]
    · have hcop : n.Coprime r := coprime_of_small_prime_avoidance hr hrW
        (rough_band_avoids_small_primes (rough_test_cell_proxy_ne_zero_mem hz))
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_principal_identity {γ : ℝ}
    (hγ : 0 < γ) (S T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r → (r : ℝ) ≤ L^T →
      ((roughTestIndicator γ L n-roughTestLogarithmicProxy γ L S n : ℝ) : ℂ)*
        (1 : DirichletCharacter ℂ r) (n : ZMod r) =
      ((roughTestIndicator γ L n-roughTestLogarithmicProxy γ L S n : ℝ) : ℂ) := by
  classical
  filter_upwards [eventually_rpow_le_exp_sqrt T, eventually_rough_test_proxy_cutoff hγ]
    with L hmod hcut
  intro n hn r hr hrT
  exact rough_test_logarithmic_proxy_principal_identity γ L S hcut hn hr (hrT.trans hmod)
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_logarithmic_proxy_prefix_bound {a S γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ m n : ℕ, Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)‖ ≤
          8*L^(-S)*Y+2 := by
  classical
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_logarithmic_cell_dyad_bounds ha hS,
    eventually_rough_logarithmic_cell_count_pos ha2 S, eventually_rough_test_proxy_cutoff hγ,
    eventually_ge_atTop (1 : ℝ)] with L hcells hden hcut hL1
  have hL := hcells.1
  have hδ : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  have hδ1 : L^(-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  intro Y hY m n hYm hn
  let δ := L^(-S)
  let g := fun i : ℕ => ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hF : ∀ i ∈ Ioc m n, Y ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*Y := by
    intro i hi
    exact ⟨hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1),
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hn⟩
  have hbases := (hcells.2 Y hY (Ioc m n) hF).2
  have hzero : ∀ k ∈ logarithmicCellIndices δ (Ioc m n),
      ∑ i ∈ logarithmicCellSet δ k, g i = 0 := by
    intro k hk
    have hR := (hden (logarithmicCellBase δ k) (hbases k hk)).1
    have hz := rough_test_cell_proxy_full_cell_zero_sum (γ := γ) hR
    have heq : (∑ i ∈ logarithmicCellSet δ k, g i) =
        ∑ i ∈ logarithmicCellSet δ k,
          ((roughTestIndicator γ L i-roughTestCellProxy γ L S (logarithmicCellBase δ k) i : ℝ) : ℂ) := by
      apply sum_congr rfl
      intro i hi
      dsimp [g]
      rw [rough_test_logarithmic_proxy_eq_on_cell hL hi]
    rw [heq]
    dsimp [logarithmicCellSet, δ]
    exact_mod_cast hz
  have hmass : ∀ k ∈ logarithmicCellIndices δ (Ioc m n),
      (∑ i ∈ logarithmicCellSet δ k, ‖g i‖) ≤ 4*δ*Y+1 := by
    intro k hk
    let Z := logarithmicCellBase δ k
    have hZ : 0 < Z := logarithmic_cell_base_pos δ k
    have hZsmall : Z ≤ 2*Y := by
      obtain ⟨i, hi, hiK⟩ := mem_image.mp hk
      have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      have hiC := (mem_logarithmic_cell_iff hδ hi0 k).mpr hiK
      exact (Nat.lt_of_floor_lt (mem_Ioc.mp hiC).1).le.trans (hF i hi).2
    have hu := rough_test_cell_proxy_bounds (γ := γ) (L := L) (S := S) (Y := Z) hcut
    have hnorm : ∀ i ∈ logarithmicCellSet δ k, ‖g i‖ ≤ 1 := by
      intro i hi
      dsimp [g]
      rw [rough_test_logarithmic_proxy_eq_on_cell hL hi, Complex.norm_real, Real.norm_eq_abs]
      have hlo := (hu i).1
      have hup := (hu i).2
      unfold roughTestIndicator
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hZB : Z ≤ Real.exp δ*Z := le_mul_of_one_le_left hZ.le (Real.one_le_exp hδ.le)
    have hcard : ((logarithmicCellSet δ k).card : ℝ) ≤ Real.exp δ*Z-Z+1 := by
      apply nat_finset_card_le_real_span _ hZB
      intro i hi
      exact ⟨(Nat.lt_of_floor_lt (mem_Ioc.mp hi).1).le,
        (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans (Nat.floor_le (by positivity))⟩
    have hexp : Real.exp δ-1 ≤ 2*δ := by
      have he := Real.abs_exp_sub_one_le (show |δ| ≤ 1 by rwa [abs_of_pos hδ])
      rw [abs_of_pos hδ] at he
      exact (le_abs_self _).trans he
    calc
      _ ≤ ∑ _i ∈ logarithmicCellSet δ k, (1 : ℝ) := sum_le_sum hnorm
      _ = ((logarithmicCellSet δ k).card : ℝ) := by simp only [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ Real.exp δ*Z-Z+1 := hcard
      _ = (Real.exp δ-1)*Z+1 := by ring
      _ ≤ (2*δ)*Z+1 := by gcongr
      _ ≤ 4*δ*Y+1 := by nlinarith [mul_le_mul_of_nonneg_left hZsmall hδ.le]
  have hb := logarithmic_interval_cancellation_bound hδ m n g
    (M := 4*δ*Y+1) (by positivity) hzero hmass
  convert hb using 1
  dsimp [δ, g]
  ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem forest_rank_partition {n : ℕ} {O G : Type*}
    [Fintype O] [DecidableEq O] [Fintype G] [DecidableEq G]
    (code : BirthForestCode n) (owner : Fin n → O) (group : Fin n → G) :
    (∑ u, ∑ g, (univ.filter (fun i => owner i = u ∧ group i = g ∧ code i ≠ none)).card) =
      birthForestRank code := by
  have h := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun i => code i ≠ none)) (univ : Finset (O × G)) (fun i => (owner i, group i))
  simp only [mem_univ, filter_true] at h
  rw [Fintype.sum_prod_type] at h
  calc
    _ = ∑ u, ∑ g, ((univ.filter (fun i => code i ≠ none)).filter
        (fun i => (owner i, group i) = (u, g))).card := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro g _
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      tauto
    _ = (univ.filter (fun i => code i ≠ none)).card := h
    _ = birthForestRank code := by
      rw [birthForestRank_eq_card_isSome]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      cases code i <;> simp
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
section Ghost
variable (j : J) (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B (some (.inl j) :: steps))))
end Ghost
section Edge
variable (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B (some (.inr k) :: steps))))
end Edge
end Full
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_low_cutoff_rough_logarithmic_cell_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp (a*L) ≤ Y →
      ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp ((a/40)*L))).card : ℝ) ≤
        C*(Real.exp (L^(-S))*Y-Y)/L := by
  obtain ⟨K, hK, hcount⟩ := exists_real_rough_integer_interval_count
  refine ⟨40*(K+1)/a+1, by positivity, ?_⟩
  intro S
  have hb : 0 < 3*a/4 := by positivity
  filter_upwards [eventually_linear_exponential_profile_le_rpow hb hb K 0 (S+1),
    eventually_gt_atTop (0 : ℝ)] with L hprofile hL
  intro Y hY
  let len := Real.exp (L^(-S))*Y-Y
  let z := Real.exp ((a/40)*L)
  let V := ∏ p ∈ primeBand 0 z, (1-1/(p : ℝ))
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hlen : 0 ≤ len := by
    have h := logarithmic_cell_length_lower (L := L) hY0.le S
    have hp : 0 ≤ Y*L^(-S) := by positivity
    exact hp.trans h
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (by positivity)
  have hV0 : 0 ≤ V := (finite_prime_avoidance_product_pos _ (fun _ hp => (mem_filter.mp hp).2)).le
  have hVz : V ≤ 1/((a/40)*L) := full_prime_avoidance_exp_upper (by positivity)
  have hbase := hcount hY0.le (show Y ≤ Real.exp (L^(-S))*Y by linarith)
    hz (show 1 ≤ 2 by omega) (show Even 2 by decide)
  change |((roughBand Y (Real.exp (L^(-S))*Y) z).card : ℝ)-len*V| ≤
    K*(len*V*Real.exp (-2)+z^(4*(2 : ℝ)+2)) at hbase
  rw [show 4*(2 : ℝ)+2 = 10 by norm_num] at hbase
  have he2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hrough : ((roughBand Y (Real.exp (L^(-S))*Y) z).card : ℝ) ≤
      (K+1)*len*V+K*z^(10 : ℝ) := by
    have hh := (abs_le.mp hbase).2
    have he := mul_le_mul_of_nonneg_left he2 (mul_nonneg hlen hV0)
    nlinarith
  have hz10 : z^(10 : ℝ) = Real.exp ((a/4)*L) := by
    dsimp [z]
    rw [← Real.exp_mul]
    congr 1
    ring
  have herror : K*z^(10 : ℝ) ≤ len/L := by
    simp only [zero_mul, add_zero] at hprofile
    have hm := mul_le_mul_of_nonneg_left hprofile (Real.exp_pos (a*L)).le
    have heq : Real.exp (a*L)*(K*Real.exp (-(3*a/4)*L)) = K*Real.exp ((a/4)*L) := by
      calc
        _ = K*Real.exp (a*L+(-(3*a/4)*L)) := by rw [Real.exp_add]; ring
        _ = _ := by congr 2; ring
    rw [heq] at hm
    rw [hz10]
    apply hm.trans
    calc
      _ ≤ Y*L^(-(S+1)) := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = (Y*L^(-S))/L := by
        rw [show -(S+1) = -S+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
        ring
      _ ≤ len/L := div_le_div_of_nonneg_right (logarithmic_cell_length_lower hY0.le S) hL.le
  have hmain := mul_le_mul_of_nonneg_left hVz (show 0 ≤ (K+1)*len by positivity)
  calc
    _ ≤ (K+1)*len*V+K*z^(10 : ℝ) := hrough
    _ ≤ (K+1)*len*(1/((a/40)*L))+len/L := add_le_add hmain herror
    _ = _ := by dsimp [len]; field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_exponential_rough_logarithmic_cell_upper {a γ₀ : ℝ}
    (ha : 0 < a) (hγ₀ : 0 < γ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ γ : ℝ, γ₀ ≤ γ → ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (γ*L))).card : ℝ) ≤
        C*(Real.exp (L^(-S))*Y-Y)/L := by
  let a₀ := min a (40*γ₀)
  have ha₀ : 0 < a₀ := lt_min ha (by positivity)
  obtain ⟨C, hC, hbound⟩ := exists_low_cutoff_rough_logarithmic_cell_upper ha₀
  refine ⟨C, hC, ?_⟩
  intro S
  filter_upwards [hbound S, eventually_gt_atTop (0 : ℝ)] with L hb hL
  intro γ hγ Y hY
  have hY' : Real.exp (a₀*L) ≤ Y :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le)).trans hY
  have hcut : Real.exp ((a₀/40)*L) ≤ Real.exp (γ*L) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hL.le
    have hh : a₀ ≤ 40*γ₀ := min_le_right _ _
    linarith
  exact (Nat.cast_le.mpr (card_le_card (rough_band_subset_of_cutoff hcut))).trans (hb Y hY')
end Bounty
end
section
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end History
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
section Ghost
variable (j : J) (htag : steps.get u = some (.inl j))
    (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
end Edge
end Full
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_storage_sandwich_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
      (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
      (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
      (kbig : SharedActiveLabels P shared → ℤ)
      (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
        (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ (δ : ℝ), 0 ≤ δ →
      (∀ s : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
        productTotalMemory s.2 ≤ B →
        (∑ σ : PhysicalPermutations S J ell,
          if physicalSmallBigEligible n shared B (fun d c g => -Δ d c g) D
            (physicalSmallBigPermutation σ s)
          then 1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ) else 0) ≤ δ) →
      ∀ (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (physicalSmallBigStorageAction n shared B Δ D μ ρ V kbig Vs q aux
          (physicalSmallBigAverage F))) ≤
        δ * (A ^ (2 * Fintype.card S) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_reverse_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B Δ D μ ρ V kbig Vs hVs aux
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht δ hδ hrare F hF
  let X := ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B
  let W : X → ℝ := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
  let C : ℝ := A ^ (2 * Fintype.card S) * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G
  let Rev := physicalSmallBigReverseAction (ell := ell) n shared B Δ D μ ρ V kbig Vs q aux
  let Sto := physicalSmallBigStorageAction (ell := ell) n shared B Δ D μ ρ V kbig Vs q aux
  have hVs0 : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (zero_le_one.trans hA) _)
    (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _)
  have hbase (f : PhysicalSmallBigState Ps J ell X → ℂ)
      (hf : ∀ s, ProductMemorySymmetric (fun x => f (s,x))) :
      physicalSmallBigEnergy Vs W (Rev f) ≤ C * physicalSmallBigEnergy Vs W f := by
    exact hbound S G Ps P n J M shared B Δ D μ ρ V kbig Vs hVs aux
      v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht f hf
  have hleft (f : PhysicalSmallBigState Ps J ell X → ℂ)
      (hf : ∀ s, ProductMemorySymmetric (fun x => f (s,x))) :
      physicalSmallBigEnergy Vs W (physicalSmallBigAverage (Rev f)) ≤
        δ * C * physicalSmallBigEnergy Vs W f := by
    let π : PhysicalPermutations S J ell → ℝ := fun _ => 1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ)
    let bad : PhysicalPermutations S J ell → PhysicalSmallBigState Ps J ell X → Prop :=
      fun _ s => productTotalMemory s.2 ≤ B ∧
        physicalSmallBigEligible n shared B (fun d c g => -Δ d c g) D s
    have hc : (Fintype.card (PhysicalPermutations S J ell) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (PhysicalPermutations S J ell) ≠ 0)
    have hm : ∑ σ, π σ ≤ 1 := by
      simp only [π, sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hc, le_refl]
    have hh := physical_small_big_sparse_permutation_energy_le Vs hVs0 W hW π
      (by intro σ; exact one_div_nonneg.mpr (Nat.cast_nonneg _)) hm (fun σ => σ) (fun _ => True)
      bad (fun _ => Rev f) (by
        intro σ s hb
        by_cases hs : productTotalMemory s.2 ≤ B
        · apply physical_small_big_reverse_zero n shared B Δ D μ ρ V kbig Vs q aux f s
          exact fun he => hb ⟨hs, he⟩
        · exact physical_small_big_full_zero_above_cap n shared B (fun d c g => -Δ d c g) D
            μ ρ V (fun c => -kbig c) Vs q 0 aux (fun _ => 1)
            (physicalSmallBigReversePhase n shared B Δ D V) f s hs)
      hδ hC (by
        intro s hsTrue
        by_cases hs : productTotalMemory s.2 ≤ B
        · have he : (∑ σ, @ite ℝ (bad σ (physicalSmallBigPermutation σ s))
              (Classical.propDecidable _) (π σ) 0) =
              ∑ σ, if physicalSmallBigEligible n shared B (fun d c g => -Δ d c g) D
                (physicalSmallBigPermutation σ s) then π σ else 0 := by
            apply sum_congr rfl
            intro σ _
            have hi : bad σ (physicalSmallBigPermutation σ s) ↔
                physicalSmallBigEligible n shared B (fun d c g => -Δ d c g) D
                  (physicalSmallBigPermutation σ s) := by
              exact and_iff_right hs
            simp only [hi]
          exact he.le.trans (hrare s hs)
        · have hz : (∑ σ, @ite ℝ (bad σ (physicalSmallBigPermutation σ s))
              (Classical.propDecidable _) (π σ) 0) = 0 := by
            apply sum_eq_zero
            intro σ _
            exact if_neg (fun hb => hs hb.1)
          exact hz.le.trans hδ)
      f (fun _ => hbase f hf)
    refine le_trans (le_of_eq ?_) hh
    apply congrArg (physicalSmallBigEnergy Vs W)
    funext s
    simp only [physicalSmallBigAverage, π, if_true, one_div, Complex.ofReal_inv,
      Complex.ofReal_natCast, mul_sum]
  have hrev (f : PhysicalSmallBigState Ps J ell X → ℂ)
      (hf : ∀ s, ProductMemorySymmetric (fun x => f (s,x))) :
      physicalSmallBigEnergy Vs W (physicalSmallBigAverage (Rev (physicalSmallBigAverage f))) ≤
        δ * C * physicalSmallBigEnergy Vs W f :=
    (hleft (physicalSmallBigAverage f) (physical_small_big_average_memory_symmetric f hf)).trans
      (mul_le_mul_of_nonneg_left (physical_small_big_average_energy_le Vs hVs0 W hW f) (mul_nonneg hδ hC))
  have h := finite_symmetric_transpose_energy_le (physicalSmallBigMeasure Vs W)
    (physical_small_big_measure_nonneg Vs hVs0 W hW)
    (fun f : PhysicalSmallBigState Ps J ell X → ℂ => ∀ s, ProductMemorySymmetric (fun x => f (s,x)))
    (fun f => physicalSmallBigAverage (Sto (physicalSmallBigAverage f)))
    (fun f => physicalSmallBigAverage (Rev (physicalSmallBigAverage f)))
    (by intro f hf s x g σ; exact congrArg (starRingEnd ℂ) (hf s x g σ))
    (by
      intro f hf
      exact physical_small_big_average_memory_symmetric _
        (physical_small_big_storage_memory_symmetric n shared B Δ D μ ρ V kbig Vs q aux _
          (physical_small_big_average_memory_symmetric f hf)))
    (by
      intro f g hf hg
      apply physical_small_big_average_sandwich_pairing Vs W Sto Rev f g
      exact physical_small_big_storage_pairing n shared B Δ D μ ρ V kbig Vs hVs0 q aux
        (fun g => (hvmin.trans_le (hVlo g)).ne') _ _
        (physical_small_big_average_memory_symmetric f hf)
        (physical_small_big_average_memory_symmetric g hg))
    (mul_nonneg hδ hC) (by
      intro f hf
      simpa only [physical_small_big_energy_eq] using hrev f hf) F hF
  simp only [physical_small_big_energy_eq] at h
  convert h using 1 <;> congr 2
end Bounty
end
section
open Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cofactor_logarithmic_cell_distance {L S cLo cHi : ℝ}
    (hL : 1 ≤ L) (hS : 0 ≤ S) (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (hlo : cLo*exp L ≤ (p : ℝ)*(m : ℝ))
    (hhi : (p : ℝ)*(m : ℝ) ≤ cHi*exp L) :
    |(logarithmicCellIndex (L^(-S)) m : ℝ)*L^(-S)/L -
      (1-log (p : ℝ)/L)| ≤ (|log cLo|+|log cHi|+1)/L := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hloglo := log_le_log (mul_pos hcLo (exp_pos L)) hlo
  have hloghi := log_le_log (mul_pos hp0 hm0) hhi
  rw [log_mul hcLo.ne' (exp_ne_zero _), log_exp, log_mul hp0.ne' hm0.ne'] at hloglo
  rw [log_mul hp0.ne' hm0.ne', log_mul hcHi.ne' (exp_ne_zero _), log_exp] at hloghi
  have hδ : 0 < L^(-S) := rpow_pos_of_pos hL0 _
  have hδ1 : L^(-S) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hS)
  obtain ⟨hl,hu⟩ := logarithmic_cell_index_bounds hδ m
  have hn : |(logarithmicCellIndex (L^(-S)) m : ℝ)*L^(-S)+log (p : ℝ)-L| ≤
      |log cLo|+|log cHi|+1 := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (log cLo), abs_nonneg (log cHi)]
    · linarith [le_abs_self (log cHi), abs_nonneg (log cLo)]
  have hid : (logarithmicCellIndex (L^(-S)) m : ℝ)*L^(-S)/L -
      (1-log (p : ℝ)/L) =
      ((logarithmicCellIndex (L^(-S)) m : ℝ)*L^(-S)+log (p : ℝ)-L)/L := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hL0]
  exact div_le_div_of_nonneg_right hn hL0.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_logarithmic_exponent_bounds {a v L : ℝ} (hL : 0 < L)
    {p : ℕ} (hp : p ∈ primeBand (exp (a*L)) (exp (v*L))) :
    a ≤ log (p : ℝ)/L ∧ log (p : ℝ)/L ≤ v := by
  obtain ⟨hpp,hlo,hhi⟩ := (mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mp hp
  have hpl := log_le_log (exp_pos (a*L)) hlo.le
  have hpu := log_le_log (Nat.cast_pos.mpr hpp.pos) hhi
  rw [log_exp] at hpl hpu
  exact ⟨(le_div_iff₀ hL).mpr hpl, (div_le_iff₀ hL).mpr hpu⟩
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBuchstabUnbalancedPairs (T : Finset ℕ) (b q L : ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (shiftedBuchstabPairs T (exp (b*L))).filter (fun v => (v.1 : ℝ) ≤ exp (q*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBuchstabBalancedPairs (T : Finset ℕ) (b q L : ℝ) :
    Finset (ℕ × ℕ) := by
  classical
  exact (shiftedBuchstabPairs T (exp (b*L))).filter (fun v => ¬(v.1 : ℝ) ≤ exp (q*L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def shiftedBuchstabMeshBin (T : Finset ℕ) (b q L : ℝ) (N i : ℕ) :
    Finset (ℕ × ℕ) :=
  primeGridPairBin b q N L (shiftedBuchstabUnbalancedPairs T b q L) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_shifted_buchstab_unbalanced_pairs {T : Finset ℕ} {b q L : ℝ} {v : ℕ × ℕ} :
    v ∈ shiftedBuchstabUnbalancedPairs T b q L ↔
      v ∈ shiftedBuchstabPairs T (exp (b*L)) ∧ (v.1 : ℝ) ≤ exp (q*L) := by
  classical
  exact mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_shifted_buchstab_balanced_pairs {T : Finset ℕ} {b q L : ℝ} {v : ℕ × ℕ} :
    v ∈ shiftedBuchstabBalancedPairs T b q L ↔
      v ∈ shiftedBuchstabPairs T (exp (b*L)) ∧ exp (q*L) < (v.1 : ℝ) := by
  classical
  simp only [shiftedBuchstabBalancedPairs, mem_filter, not_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_shifted_buchstab_mesh_bin {T : Finset ℕ} {b q L : ℝ}
    {N i : ℕ} {v : ℕ × ℕ} :
    v ∈ shiftedBuchstabMeshBin T b q L N i ↔
      v ∈ shiftedBuchstabUnbalancedPairs T b q L ∧
      v.1 ∈ primeBand (exp (reciprocalGrid b q N i*L))
        (exp (reciprocalGrid b q N (i+1)*L)) :=
  mem_prime_grid_pair_bin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_unbalanced_prime_band (T : Finset ℕ) (b q L : ℝ)
    (hT : ∀ u ∈ T, 0 < u) {v : ℕ × ℕ}
    (hv : v ∈ shiftedBuchstabUnbalancedPairs T b q L) :
    v.1 ∈ primeBand (exp (b*L)) (exp (q*L)) := by
  obtain ⟨hv,hcut⟩ := mem_shifted_buchstab_unbalanced_pairs.mp hv
  have hp := shifted_buchstab_pair_properties T (exp (b*L)) hT hv
  exact (mem_primeBand_iff (exp_pos _).le (exp_pos _).le v.1).mpr
    ⟨hp.1,hp.2.2.2.2.1,hcut⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_shifted_buchstab_mesh_identity {M : Type*} [AddCommMonoid M]
    (T : Finset ℕ) (μ : ℕ → M) {b q L : ℝ} (hbq : b ≤ q) (hL : 0 ≤ L)
    {N : ℕ} (hN : 0 < N) (hT : ∀ u ∈ T, 0 < u) :
    (∑ u ∈ shiftedRoughSet T (exp (b*L)), μ u) =
      (∑ u ∈ (shiftedRoughSet T (exp (b*L))).filter (fun u => (2*u+1).Prime), μ u)+
      (∑ i : Fin N, ∑ v ∈ shiftedBuchstabMeshBin T b q L N i, μ (shiftedPairIndex v))+
      ∑ v ∈ shiftedBuchstabBalancedPairs T b q L, μ (shiftedPairIndex v) := by
  classical
  have hparts := sum_filter_add_sum_filter_not (shiftedBuchstabPairs T (exp (b*L)))
    (fun v => (v.1 : ℝ) ≤ exp (q*L)) (fun v => μ (shiftedPairIndex v))
  have hmesh := sum_pairs_eq_sum_prime_grid_bins hbq hL hN
    (shiftedBuchstabUnbalancedPairs T b q L) (fun v => μ (shiftedPairIndex v))
    (fun v hv => shifted_buchstab_unbalanced_prime_band T b q L hT hv)
  change (∑ v ∈ shiftedBuchstabUnbalancedPairs T b q L, μ (shiftedPairIndex v))+
    (∑ v ∈ shiftedBuchstabBalancedPairs T b q L, μ (shiftedPairIndex v)) =
    ∑ v ∈ shiftedBuchstabPairs T (exp (b*L)), μ (shiftedPairIndex v) at hparts
  change (∑ v ∈ shiftedBuchstabUnbalancedPairs T b q L, μ (shiftedPairIndex v)) =
    ∑ i : Fin N, ∑ v ∈ shiftedBuchstabMeshBin T b q L N i, μ (shiftedPairIndex v) at hmesh
  rw [weighted_shifted_buchstab_pair_identity, ← hparts, hmesh, add_assoc]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_grouped_restricted_continuation_le
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s) {m : ℕ}
    (ord : Fin m ≃ FullActiveEdgeSampleIndex n S B A Δ D s sk)
    {Q : ℕ} (f : FullActiveEdgeSampleIndex n S B A Δ D s sk → Fin Q)
    (code : BirthForestCode Q) (history : Fin Q → Option (Sigma P))
    (d : G → ℕ)
    (hvalid : ∀ i, restrictedBirthAnchors (f ∘ ord) code history i ≠ some none)
    (hd : ∀ g, (univ.filter (fun i : {i : Fin (S g)ᶜ.card // i ∉ (sk.2 g).2.1} => code (f ⟨g, i⟩) ≠ none)).card = d g)
    (η : G → ℝ) (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p)
    (hμatom : ∀ g p, μ g p ≤ η g)
    (v L : ℝ) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (F : FullActiveEdgeSamples n S B A Δ D s sk → ℝ)
    (hF : ∀ fresh, F fresh ≤ L * productLengthLyapunov v
      (fullActiveEdgeEventTarget n S B A Δ D s
        ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩))) :
    (∑ fresh : FullActiveEdgeSamples n S B A Δ D s sk,
      if birthForestEqualValues (restrictedBirthCode (f ∘ ord) code) (fun j => (⟨(ord j).1, fresh (ord j)⟩ : Sigma P)) ∧
          birthLabelsAnchored (fun i => (restrictedBirthAnchors (f ∘ ord) code history i).join) (fun j => (⟨(ord j).1, fresh (ord j)⟩ : Sigma P)) then
        |fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V s
          ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩)| * F fresh
      else 0) ≤
    fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk *
      (L * v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
        (Δ (productActiveMemorySplit S B s).1 sk.1 g)
        (D (productActiveMemorySplit S B s).1 sk.1 g)
        (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g))) *
      ∏ g, η g ^ d g * (∑ p, μ g p) ^ ((S g)ᶜ.card - (sk.2 g).2.1.card - d g) := by
  have hb := full_edge_forest_continuation_le n S B A Δ D ω μ ρ V s sk ord
    (restrictedBirthCode (f ∘ ord) code)
    (fun i => (restrictedBirthAnchors (f ∘ ord) code history i).join)
    η hη hμ hμatom v L hv hL F hF
  have hc := grouped_join_restricted_forest_cost_eq
    (fun g => {i : Fin (S g)ᶜ.card // i ∉ (sk.2 g).2.1})
    ord f code history (fun g => ∑ p, μ g p) η d hvalid hd
  refine le_trans (le_of_eq ?_) (le_trans hb (le_of_eq ?_))
  · apply sum_congr rfl
    intro fresh _
    split_ifs <;> rfl
  · congr 1
    convert hc using 1
    · apply prod_congr rfl
      intro i _
      cases restrictedBirthCode (f ∘ ord) code i <;>
        cases (restrictedBirthAnchors (f ∘ ord) code history i).join <;> rfl
    · simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
end Bounty
end
section
open scoped Classical
namespace Bounty
section Restrict
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell B : ℕ}
  (small : G → Prop) (C : G → Finset (Fin J))
  (hC : ∀ g, small g → C g = ∅)
  (aux : PhysicalAuxLabels P C) (L : PhysicalMarkLists P J ell)
  {Z : {g : G // ¬small g} → Type*}
  (q : ∀ g, BoundedOrderedTuple (Z g) B)
end Restrict
section Endpoint
variable {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
  (small : G → Prop) (C : G → Finset (Fin J))
  (hC : ∀ g, small g → C g = ∅)
  {L R : PhysicalMarkLists P J ell} (h : physicalSharedCompatible C L R)
end Endpoint
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def canonicalMixedEdgeD {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C))
    (aux : PhysicalAuxLabels P C) (_g : G) : ℤ :=
  (physicalSharedProduct d * cleanFullSharedD C c aux : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def canonicalMixedEdgeDelta {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (k : ℤ) (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C))
    (aux : PhysicalAuxLabels P C) (_g : G) : ℤ :=
  -cleanFullSharedStep k C c aux d
section
variable {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B)
    (aux : PhysicalAuxLabels P C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_D_reencode :
    physicalMixedEdgeD C d
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1 aux =
    canonicalMixedEdgeD C d
      (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux := by
  funext g
  unfold physicalMixedEdgeD physicalMixedSharedD canonicalMixedEdgeD
  rw [clean_physical_shared_D_reencode]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_delta_reencode (k : ℤ) :
    physicalMixedEdgeDelta C k d
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1 aux =
    canonicalMixedEdgeDelta C k d
      (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux := by
  funext g
  unfold physicalMixedEdgeDelta
  rw [physical_mixed_clean_D_reencode]
  unfold canonicalMixedEdgeD canonicalMixedEdgeDelta cleanFullSharedStep
  rw [Nat.cast_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_step_reencode (k : ℤ) :
    physicalMixedBigStep C k
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1 aux *
        (physicalSharedProduct d : ℕ) =
    cleanFullSharedStep k C
      (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux d := by
  unfold physicalMixedBigStep cleanFullSharedStep
  rw [clean_physical_shared_D_reencode]
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_restrict_support (E N M H : Finset ℕ)
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      typeIIOffDiagonalEnergy E N (M.filter (fun m => α m ≠ 0)) H η α aH := by
  classical
  unfold typeIIOffDiagonalEnergy
  simp only [sum_product, sum_filter, mul_sum]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  by_cases hzero : α m = 0
  · simp [hzero, typeIIEquationTerm]
  · simp only [ne_eq, hzero, not_false_eq_true, if_true, mul_sum]
    apply sum_congr rfl
    intro h hh
    apply sum_congr rfl
    intro m' hm'
    by_cases hzero' : α m' = 0
    · simp [hzero', typeIIEquationTerm]
    · simp only [hzero', not_false_eq_true, if_true, mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_eq_supported_determinant_sum
    (E N M H : Finset ℕ) (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    {Elo U W : ℝ} {B : ℕ}
    (hElo : 0 < Elo) (hE : ∀ e ∈ E, Elo ≤ (e : ℝ))
    (hM : ∀ m ∈ M, (m : ℝ) ≤ U) (hB : U / (2 * Elo) ≤ B) (hBW : (B : ℝ) ≤ W)
    (hrough : ∀ m ∈ M, α m ≠ 0 → ∀ p ∈ m.primeFactors, W < (p : ℝ)) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      ∑ y ∈ typeIIDeterminantDomain E N (M.filter (fun m => α m ≠ 0)) H
        (Icc (-(B : ℤ)) B) (Icc 0 ((M.filter (fun m => α m ≠ 0)).sup id * H.sup id)),
        typeIIShiftWeight η α aH y := by
  classical
  rw [typeII_off_diagonal_energy_restrict_support]
  apply typeII_off_diagonal_energy_eq_bounded_determinant_sum _ _ _ _ _ _ _ hElo hE
    (fun m hm => hM m (mem_filter.mp hm).1) hB hBW
  intro m hm
  exact hrough m (mem_filter.mp hm).1 (mem_filter.mp hm).2
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type) [∀ k, Fintype (A k)]
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_path_positive_edge_symmetric [DecidableEq S]
    (hVs : ∀ s, 0 < Vs s) (hω : ∀ k a, 0 ≤ ω k a)
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ Vedge g)
    (k : K)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => physicalSmallBigPathPositiveAction n shared B A Δ D
      kbig ω μ qghost ρ Vedge Vghost Vs qsmall (some (.inr k)) F (s, x)) := by
  rw [physical_small_big_path_positive_edge_eq n shared B A Δ D kbig ω μ qghost ρ
    Vedge Vghost Vs qsmall hVs hω hμ hρ hV k F]
  intro s x g σ
  dsimp only
  apply sum_congr rfl
  intro a _
  apply congrArg (fun z : ℂ => (ω k a : ℂ) * z)
  exact physical_small_big_full_positive_memory_symmetric n (shared k) B
    (fun d c => Δ k d c a) (fun d c => D k d c a) μ ρ Vedge
    (fun c => kbig k c a) Vs qsmall F hF s x g σ
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_path_edge_energy_bound
    {qsmall vs : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ Ccond : ℝ, 1 ≤ Ccond ∧ ∀ (H K S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type) [∀ k, Fintype (A k)]
      (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
      (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
      (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ) (qghost : H → ℝ) (ρ : ℝ)
      (Vedge Vghost : G → ℝ) (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      (∀ k a, 0 ≤ ω k a) → (∀ k, ∑ a, ω k a ≤ 1) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ Vedge g) → (∀ g, Vedge g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ k g, (shared k g)ᶜ.card ≤ T) →
      ∀ (k : K) (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigPathPositiveAction n shared B A Δ D kbig ω μ qghost ρ
          Vedge Vghost Vs qsmall (some (.inr k)) F) ≤
        Ccond ^ (2 * Fintype.card S) * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨Ccond, hCcond, hbound⟩ := exists_physical_small_big_phased_energy_bound hq0 hq1 hvs ell
  refine ⟨Ccond, hCcond, ?_⟩
  intro H K S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B A _ Δ D kbig ω μ qghost ρ Vedge Vghost Vs hVs
    hω hωmass v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht k F hF
  have hVs' : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  rw [physical_small_big_path_positive_edge_eq n shared B A Δ D kbig ω μ qghost ρ
    Vedge Vghost Vs qsmall hVs' hω hμ hρ0.le (fun g => (hvmin.trans_le (hVlo g)).le) k F]
  apply physical_small_big_auxiliary_energy_bound Vs hVs'
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) (ω k) (hω k) (hωmass k) _ F _
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans hCcond) _)
      (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _)
  · intro a
    let aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))) :=
      fun _ j => False.elim (notMem_empty j.val j.property)
    have hh := hbound S G Ps P n J M (shared k) B
      (fun d c => Δ k d c a) (fun d c => D k d c a) μ ρ Vedge (fun c => kbig k c a) Vs hVs
      aux v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T (ht k)
      (fun _ _ => 1) 1 zero_le_one (by intros; simp only [norm_one, le_refl]) F hF
    simp only [one_pow, one_mul] at hh
    convert hh using 1
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
  (steps : List (Option (H ⊕ K)))
  (phase : ∀ s, PhysicalSmallBigPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
  (f : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall a : ℝ)
end
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_e_majorant_normalized_support {L e E : ℝ} (hL : 0 < L)
    (hnz : typeIIEMajorant (L ^ 88) (e / E) ≠ 0) :
    e / E ∈ Set.Ioo ((L ^ 88)⁻¹ / 2) 2 := by
  have hlo : 1 < 2 * L ^ 88 * (e / E) :=
    lt_of_not_ge (fun h => hnz (typeII_e_majorant_eq_zero (Or.inl h)))
  have hhi : e / E < 2 :=
    lt_of_not_ge (fun h => hnz (typeII_e_majorant_eq_zero (Or.inr h)))
  refine ⟨?_, hhi⟩
  have hp : 0 < L ^ 88 := pow_pos hL _
  have hinv : (L ^ 88) * (L ^ 88)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_n_majorant_normalized_support {n V : ℝ}
    (hnz : typeIINMajorant (n / V) ≠ 0) : n / V ∈ Set.Ioo (1 / 2) 3 := by
  have hlo : 1 < 2 * (n / V) :=
    lt_of_not_ge (fun h => hnz (typeII_n_majorant_eq_zero (Or.inl h)))
  have hhi : n / V < 3 :=
    lt_of_not_ge (fun h => hnz (typeII_n_majorant_eq_zero (Or.inr h)))
  exact ⟨by linarith, hhi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_scaled_exp_log {m U : ℝ} (hm : 0 < m) (hU : 0 < U) :
    U * Real.exp (Real.log (m / U)) = m := by
  rw [Real.exp_log (div_pos hm hU)]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_scale_log_pulled_coordinates {m m' z U V E Z k : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hz : 0 < z)
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z) (hk : k ≠ 0) :
    typeIIPulledE (U / (2 * k * E))
      (typeIILogCoordinates ![m, m', z] ![U, U, Z]) = ((m' - m) / (2 * k)) / E ∧
    typeIIPulledN (Z / (k * U * V)) (1 / (U * V))
      (typeIILogCoordinates ![m, m', z] ![U, U, Z]) =
        ((m' - m) * z / (k * m * m') + 1 / m) / V := by
  have he := typeII_normalized_e_log_coordinates U E k (Real.log (m / U)) (Real.log (m' / U))
  have hn := typeII_normalized_n_log_coordinates U V Z k (Real.log (m / U))
    (Real.log (m' / U)) (Real.log (z / Z)) hU.ne' hV.ne' hk
  rw [typeII_scaled_exp_log hm hU, typeII_scaled_exp_log hm' hU] at he
  rw [typeII_scaled_exp_log hm hU, typeII_scaled_exp_log hm' hU,
    typeII_scaled_exp_log hz hZ] at hn
  exact ⟨he.symm, hn.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_scale_log_cutoff_eq_majorants {A L m m' z U V E Z k : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hz : 0 < z)
    (hU : 0 < U) (hV : 0 < V) (hZ : 0 < Z) (hk : k ≠ 0)
    (hbox : ∀ i, (typeIILogCoordinates ![m, m', z] ![U, U, Z]) i ∈ Set.Icc (-A) A) :
    typeIIPulledCutoff A (L ^ 88) (U / (2 * k * E)) (Z / (k * U * V)) (1 / (U * V))
      (typeIILogCoordinates ![m, m', z] ![U, U, Z]) =
        typeIIEMajorant (L ^ 88) (((m' - m) / (2 * k)) / E) *
          typeIINMajorant (((m' - m) * z / (k * m * m') + 1 / m) / V) := by
  obtain ⟨he, hn⟩ := typeII_scale_log_pulled_coordinates (E := E) hm hm' hz hU hV hZ hk
  rw [typeIIPulledCutoff, typeII_three_localizer_eq_one hbox, one_mul, he, hn]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateAllocationFourierTwist (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (slot : (candidateQIndices c L) × Fin r) (n : ℕ) : ℂ :=
  ((n : ℝ) : ℂ) ^ ((orderedSlotFrequency (fun i => if take i then 1 else 0)
    (activeAllocationFrequencyInput (candidateAllocationActive c L r jStar)
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val) ξ)
    ((candidateAllocationOrder c L r).symm slot) : ℂ) * Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateAllocationFourierScalar (c L : ℝ) (r jStar : ℕ) (R : ℝ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((R * ∑ i,
    activeAllocationFrequencyInput (candidateAllocationActive c L r jStar)
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val) ξ i : ℝ) : ℂ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSeparatedAllocationIntegrand (c L : ℝ) (r jStar : ℕ) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (F : ℕ → ℕ → ℂ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) : ℂ :=
  candidateAllocationFourierScalar c L r jStar R ξ *
    (∑ e ∈ orderedSlotProductSupport
      (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
    ∑ h ∈ orderedSlotProductSupport
      (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
      candidateTakenComplexCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) e *
      candidateRemainingComplexCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) h * F e h) *
    activeAllocationFourierWeight (candidateAllocationRadius r)
      (candidateAllocationActive c L r jStar) take ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_fourier_scalar_norm (c L : ℝ) (r jStar : ℕ) (R : ℝ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) :
    ‖candidateAllocationFourierScalar c L r jStar R ξ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_fourier_twist_norm (c L : ℝ) (r jStar : ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (slot : (candidateQIndices c L) × Fin r) {n : ℕ} (hn : 0 < n) :
    ‖candidateAllocationFourierTwist c L r jStar take ξ slot n‖ = 1 := by
  unfold candidateAllocationFourierTwist
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  simp
end Bounty
end
end
