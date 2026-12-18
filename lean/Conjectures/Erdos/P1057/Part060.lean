import Conjectures.Erdos.P1057.Part059

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
namespace Bounty
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSmallSelectedBlockEquiv :
    PhysicalSmallSelectedArrays Ps J ell n I ≃
      PhysicalMarkLists Ps J ell × (Fin n → PhysicalSmallBlockData Ps J ell I) where
  toFun d := (d.2.1 0, fun j => (d.1 j, d.2.1 j.succ, d.2.2.1 j, d.2.2.2 j))
  invFun p := ((fun j => (p.2 j).1), Fin.cons p.1 (fun j => (p.2 j).2.1),
    (fun j => (p.2 j).2.2.1), (fun j => (p.2 j).2.2.2))
  left_inv := by
    rintro ⟨i, L, σ, τ⟩
    have hL : Fin.cons (L 0) (fun j => L j.succ) = L := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    exact congrArg (fun L' => (i, L', σ, τ)) hL
  right_inv := by
    rintro ⟨L, d⟩
    apply Prod.ext rfl
    funext j
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallSelectedBlockPlanEquiv (last : V) (bs : List (V × K)) :
    PhysicalSmallSelectedArrays Ps J ell bs.length I ≃
      PhysicalMarkLists Ps J ell ×
        PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
          (physicalBlockFineSteps bs last) :=
  physicalSmallSelectedBlockEquiv.trans
    (Equiv.prodCongr (Equiv.refl _) (physicalSmallBlockPlanEquiv last bs))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallSelectedChoices (Ps : S → Finset ℕ) (ell n : ℕ)
    (C : I → S → Finset (Fin J)) :=
  Σ i : Fin n → I, PhysicalGroupSelectedData Ps ell (fun j => C (i j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalEmptyAuxLabels (C : S → Finset (Fin J)) (hC : ∀ g, C g = ∅) :
    PhysicalAuxLabels Ps C :=
  fun g s => False.elim (by simpa only [hC g, Finset.notMem_empty] using s.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSmallSelectedArraysEquiv (C : I → S → Finset (Fin J))
    (hC : ∀ i g, C i g = ∅) :
    PhysicalSmallSelectedChoices Ps ell n C ≃ PhysicalSmallSelectedArrays Ps J ell n I where
  toFun d := (d.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2)
  invFun d := ⟨d.1, (fun j => physicalEmptyAuxLabels (C (d.1 j)) (hC (d.1 j))),
    d.2.1, d.2.2.1, d.2.2.2⟩
  left_inv := by
    rintro ⟨i, a, L, σ, τ⟩
    have ha : (fun j => physicalEmptyAuxLabels (Ps := Ps) (C (i j)) (hC (i j))) = a := by
      funext j g s
      exact False.elim (by simpa only [hC (i j) g, Finset.notMem_empty] using s.property)
    exact congrArg (fun a' => (⟨i, a', L, σ, τ⟩ : PhysicalSmallSelectedChoices Ps ell n C)) ha
  right_inv := by rintro ⟨i, L, σ, τ⟩; rfl
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_block_schedule (n : ℕ) :
    (List.range (4 * n + 1)).map (physicalSelectedFineTag n) =
      physicalBlockFineSteps
        (List.ofFn (fun j : Fin n => (j.castSucc, j))) (Fin.last n) := by
  have hmap : (List.range (4 * n + 1)).map (physicalSelectedFineTag n) =
      List.ofFn (fun j : Fin (4 * n + 1) => physicalSelectedFineTag n j.val) := by
    simpa using (List.ofFn_getElem_eq_map (List.range (4 * n + 1))
      (physicalSelectedFineTag n)).symm
  rw [hmap, List.ofFn_succ', List.concat_eq_append]
  have hend : physicalSelectedFineTag n (4 * n) = some (.inl (Fin.last n)) :=
    physical_fine_tag_visit (Fin.last n)
  simp only [Fin.val_last, hend]
  rw [List.ofFn_mul']
  simp only [physicalBlockFineSteps, List.flatMap_def, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext j
  simp only [List.ofFn_succ, List.ofFn_zero]
  change [physicalSelectedFineTag n (4 * j.val + 0),
    physicalSelectedFineTag n (4 * j.val + 1),
    physicalSelectedFineTag n (4 * j.val + 2),
    physicalSelectedFineTag n (4 * j.val + 3)] =
      [some (.inl j.castSucc), none, some (.inr j), none]
  have hv : physicalSelectedFineTag n (4 * j.val) = some (.inl j.castSucc) :=
    physical_fine_tag_visit j.castSucc
  simp only [Nat.add_zero, hv,
    physical_fine_tag_source_permutation, physical_fine_tag_edge,
    physical_fine_tag_target_permutation]
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_add_le_rpow_max_add_one {L u σ a b : ℝ} (hL : 2 ≤ L)
    (hu : |u| ≤ L ^ a) (hσ : |σ| ≤ L ^ b) :
    |u + σ| ≤ L ^ (max a b + 1) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have ha := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left a b)
  have hb := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right a b)
  calc
    _ ≤ |u| + |σ| := abs_add_le u σ
    _ ≤ 2 * L ^ max a b := by linarith
    _ ≤ L * L ^ max a b := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (max a b + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_uniform_shift_discrepancy
    (hZ : PrimitiveZeroFreeHalfPlane) {γ vMax S B0 Cmod Sfreq B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod + B + 5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L ^ Cmod →
      ∀ u σ : ℝ, |u| ≤ L ^ B0 → |σ| ≤ L ^ Sfreq → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientRoughIntervalTypeIIAlpha γ L S a v i : ℂ) *
          harmonicMellinWeight (u + σ) i * χ (i : ZMod r)‖ ≤ L ^ (-B) := by
  have hx : 0 ≤ max (max B0 Sfreq) Cmod :=
    hB0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ max (max B0 Sfreq) Cmod + 1 := by linarith
  filter_upwards [eventually_ambient_rough_interval_typeII_discrepancy_uniform
    hZ hγ hv hS hT (by linarith : (max (max B0 Sfreq) Cmod + 1) + B + 4 ≤ S),
    eventually_ge_atTop (2 : ℝ)] with L hdis hL
  intro a v hv' r hr χ hrange u σ hu hσ m n
  have hL1 : 1 ≤ L := by linarith
  apply hdis a v hv' r χ _ (u + σ) _ m n
  · exact hrange.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_right (max B0 Sfreq) Cmod]))
  · exact (abs_add_le_rpow_max_add_one hL hu hσ).trans
      (Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_left (max B0 Sfreq) Cmod]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_uniform_shift_discrepancy
    (hZ : PrimitiveZeroFreeHalfPlane) {S B0 Cmod Sfreq B : ℝ}
    (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod + B + 5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 / 50 →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L ^ Cmod →
      ∀ u σ : ℝ, |u| ≤ L ^ B0 → |σ| ≤ L ^ Sfreq → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientPrimeTypeIIAlpha κ L S i : ℂ) *
          harmonicMellinWeight (u + σ) i * χ (i : ZMod r)‖ ≤ L ^ (-B) := by
  have hx : 0 ≤ max (max B0 Sfreq) Cmod :=
    hB0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT : 0 ≤ max (max B0 Sfreq) Cmod + 1 := by linarith
  filter_upwards [eventually_ambient_prime_typeII_discrepancy hZ hS hT
    (by linarith : (max (max B0 Sfreq) Cmod + 1) + B + 4 ≤ S),
    eventually_ge_atTop (2 : ℝ)] with L hdis hL
  intro κ hκ hκ' r hr χ hrange u σ hu hσ m n
  have hL1 : 1 ≤ L := by linarith
  apply hdis κ hκ hκ' r χ _ (u + σ) _ m n
  · exact hrange.trans (Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_right (max B0 Sfreq) Cmod]))
  · exact (abs_add_le_rpow_max_add_one hL hu hσ).trans
      (Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_left (max B0 Sfreq) Cmod]))
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exponential_dyadic_base_bounds {a b C : ℝ}
    (ha : 0 < a) (hb : b < 1) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ U x : ℝ,
      Real.exp (a*L) ≤ x → x ≤ C*Real.exp (b*L) → U ≤ x → x ≤ 2*U →
      Real.exp ((a/2)*L) ≤ U ∧ U ≤ Real.exp L := by
  have hgap : 0 < 1-b := sub_pos.mpr hb
  filter_upwards [eventually_exp_half_le_half_exp ha,
    eventually_ge_atTop (Real.log C/(1-b))] with L hhalf hL
  intro U x hlo hhi hUx hxU
  have hlog : Real.log C ≤ (1-b)*L := by
    have h := (div_le_iff₀ hgap).mp hL
    nlinarith only [h]
  have hupper : C*Real.exp (b*L) ≤ Real.exp L := by
    calc
      _ = Real.exp (Real.log C+b*L) := by rw [Real.exp_add,Real.exp_log hC]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hlog])
  exact ⟨hhalf.trans (by linarith), hUx.trans (hhi.trans hupper)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_dyadic_member_bounds (H i n : ℕ)
    (hn : n ∈ dyadicNatBucket (Icc 1 H) i) :
    originalDyadicBase i ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*originalDyadicBase i := by
  rw [dyadicNatBucket_eq_real_interval (Icc 1 H) (fun m hm => (mem_Icc.mp hm).1)] at hn
  exact ⟨(mem_filter.mp hn).2.1.le,(mem_filter.mp hn).2.2⟩
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_dyadic_count :
    ∀ᶠ L : ℝ in atTop,
      ((dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊)).card : ℝ) ≤ L^2 := by
  filter_upwards [eventually_ge_atTop (Real.log 33), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2/Real.log 2+2)] with L h33 hL hlarge
  have hL0 : 0 ≤ L := by linarith
  have h33exp : (33 : ℝ) ≤ Real.exp L := by
    calc
      _ = Real.exp (Real.log 33) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h33
  have hupper : 33*Real.exp L ≤ Real.exp (2*L) := by
    calc
      _ ≤ Real.exp L*Real.exp L := mul_le_mul_of_nonneg_right h33exp (Real.exp_pos L).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hc := dyadic_indices_card_window (Icc 1 ⌊33*Real.exp L⌋₊)
    (a := 0) (b := 2*L) (by linarith) (by
      intro n hn
      have hn' := mem_Icc.mp hn
      refine ⟨hn'.1, ?_, ?_⟩
      · simpa only [Real.exp_zero,Nat.cast_one] using (Nat.cast_le (α := ℝ).mpr hn'.1)
      · exact (Nat.cast_le.mpr hn'.2).trans ((Nat.floor_le (by positivity)).trans hupper))
  simp only [sub_zero] at hc
  have hmul := mul_le_mul_of_nonneg_right hlarge hL0
  calc
    _ ≤ 2*L/Real.log 2+2 := hc
    _ = (2/Real.log 2)*L+2 := by ring
    _ ≤ (2/Real.log 2+2)*L := by nlinarith
    _ ≤ L^2 := by nlinarith [hmul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_double_sum_le_card_sq {ι : Type*} (I : Finset ι) (f : ι → ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ I, ∀ j ∈ I, f i j ≠ 0 → |f i j| ≤ R) :
    |∑ i ∈ I, ∑ j ∈ I, f i j| ≤ (I.card : ℝ)^2 * R := by
  calc
    _ ≤ ∑ i ∈ I, |∑ j ∈ I, f i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, |f i j| := sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ I, R := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases hz : f i j = 0
      · simpa only [hz,abs_zero] using hR
      · exact hf i hi j hj hz
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
end Bounty
end
section
open Filter Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_candidate_harmonic_parameters {c b K A ε : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G]
      (ι : G → candidatePIndices c L) (J : ℕ) (C : G → Finset (Fin J))
      (aux : PhysicalAuxLabels (fun g => candidatePBand (c*L) (ι g).val) C),
      (J*Fintype.card G : ℕ) ≤ A*log L →
      ∀ U V : ℝ, exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      let d := physicalFreeFactor C aux
      let Y := Z*(d : ℝ)/2
      let N := ⌈3*Z*(d : ℝ)⌉₊
      0 < Z ∧ |(k : ℝ)| ≤ Z ∧ 1 ≤ Z*(d : ℝ) ∧ 3*Z < exp (4*L) ∧
      0 < Y ∧ exp (b*L) ≤ Y ∧ b*L ≤ log Y ∧ log Y ≤ (4+ε)*L ∧
      (d : ℝ) ≤ exp (ε*L) ∧ 2*((N : ℝ)/Y)*(1+log (N : ℝ))^15 ≤ L^(31 : ℝ) ∧
      log (N : ℝ) ≤ (4+ε)*L ∧
      ∀ w ∈ harmonicPositiveSupport Z k d,
        (0 ≤ w ∧ w ≤ (N : ℤ)) ∧ (0 < w+k*(d : ℤ) ∧ w+k*(d : ℤ) ≤ (N : ℤ)) ∧
        Y ≤ (w : ℝ) ∧ ‖(typeIIHarmonicDyadic ((w : ℝ)/(Z*(d : ℝ))) : ℂ)‖ ≤ 2 := by
  obtain ⟨v, vmax, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_actual_harmonic_scale_inputs hb hK,
    eventually_typeII_harmonic_scale_lower hb hK,
    eventually_candidate_harmonic_energy_polynomial hc hA,
    eventually_candidate_free_factor_subexponential hc hA hε,
    eventually_candidate_harmonic_log_linear hc hA hε, eventually_ge_atTop (0 : ℝ)]
    with L hp hgeo hlo henergy hfree hlog hL
  intro G _ ι J C aux hslots U V hUlo hUhi hVlo hVhi k hk j hj
  dsimp only
  let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
  let d := physicalFreeFactor C aux
  have hprime : ∀ g p, p ∈ candidatePBand (c*L) (ι g).val → p.Prime := by
    intro g p hpg
    exact ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).1
  have hd : 0 < d := prod_pos (fun g _ => prod_pos (fun u _ => (hprime g _ (aux g u).property).pos))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hZ, _, hkZ, hcut⟩ := hgeo U V hUlo hUhi hVlo hVhi k hk j hj
  have hYlo : exp (b*L) ≤ Z*(d : ℝ)/2 := by
    have hz := hlo U V hUlo hVlo j
    have hm := mul_le_mul_of_nonneg_left hd1 hZ.le
    dsimp only [Z] at *
    nlinarith
  have hY : 0 < Z*(d : ℝ)/2 := (exp_pos _).trans_le hYlo
  have hprod : 1 ≤ Z*(d : ℝ) := by
    have hh : 1 ≤ exp (b*L) := one_le_exp (mul_nonneg hb.le hL)
    linarith
  have he := henergy G ι J C aux hslots Z hZ hprod hcut
  have hdsmall := hfree G ι J C aux hslots
  have hNlog := hlog G ι J C aux hslots Z hZ hprod hcut
  have hYN : Z*(d : ℝ)/2 ≤ (⌈3*Z*(d : ℝ)⌉₊ : ℝ) := by
    have hh := Nat.le_ceil (3*Z*(d : ℝ))
    nlinarith
  have hYlog : log (Z*(d : ℝ)/2) ≤ (4+ε)*L :=
    (log_le_log hY hYN).trans hNlog
  have hloLog : b*L ≤ log (Z*(d : ℝ)/2) := (le_log_iff_exp_le hY).mpr hYlo
  exact ⟨hZ, hkZ, hprod, hcut, hY, hYlo, hloLog, hYlog, hdsmall, he, hNlog,
    (harmonic_positive_error_parameters hZ k hd hkZ).2⟩
end Bounty
end
section
open Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_peel_log_factor_power {L v z : ℝ}
    (hv : 0 < v) (hL : 1 ≤ L) (hcoef : 1+10/v ≤ L) (hz0 : 0 ≤ z) (hz : z ≤ 5*L) :
    (1+2*z/v)^2 ≤ L^(4 : ℝ) := by
  have hb : 1+2*z/v ≤ L*L := by
    calc
      _ ≤ 1+2*(5*L)/v := by gcongr
      _ = 1+(10/v)*L := by ring
      _ ≤ L+(10/v)*L := add_le_add hL le_rfl
      _ = (1+10/v)*L := by ring
      _ ≤ L*L := mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hL)
  calc
    _ ≤ (L*L)^2 := pow_le_pow_left₀ (by positivity) hb 2
    _ = _ := by norm_num [pow_two]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_peel_harmonic_power {L M energy m Cb Ce : ℝ}
    (hL : 3 ≤ L) (hM0 : 0 ≤ M) (hM : M ≤ L^m)
    (he0 : 0 ≤ energy) (he : energy ≤ L^(31 : ℝ)) :
    3*(M*L^Cb)^2*(L^Ce*L^Ce*L^Ce)^2*energy ≤ L^(2*m+2*Cb+6*Ce+32) := by
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ L*(L^m*L^Cb)^2*(L^Ce*L^Ce*L^Ce)^2*L^(31 : ℝ) := by gcongr
    _ = _ := by
      nth_rw 1 [← rpow_one L]
      simp only [← rpow_mul_natCast hL0.le, ← rpow_add hL0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_peel_decay_absorb {L cost T : ℝ} (hL : 1 ≤ L)
    (hc : cost ≤ L^T) (D : ℝ) :
    cost*L^(-max 0 (D+T)) ≤ L^(-D) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  calc
    _ ≤ L^T*L^(-max 0 (D+T)) := mul_le_mul_of_nonneg_right hc (rpow_nonneg hL0.le _)
    _ = L^(T-max 0 (D+T)) := by rw [← rpow_add hL0]; congr 1
    _ ≤ _ := rpow_le_rpow_of_exponent_le hL (by linarith only [le_max_right (0 : ℝ) (D+T)])
end Bounty
end
section
open scoped Classical
namespace Bounty
section Local
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalLocalDisplacement :
    (tag : Option (Fin (n + 1) ⊕ Fin n)) →
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) →
    PhysicalFullLedgerEvent C k tag s → ℤ
  | none, _, _ => 0
  | some (.inl _), _, _ => 0
  | some (.inr j), s, e => physicalActiveDisplacement C k cut j (fun g => (s.2 g).1) e.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_displacement_edge_observation
    (j : Fin n) (before after : Fin N → Finset (Fin J))
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (htag : tag = some (.inr j))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalLocalDisplacement C k cut tag s e =
      physicalObservedDisplacement C k cut j
        (physicalFullEventObservation C k before after tag s e) (fun g => (s.2 g).1) := by
  subst tag
  exact (physical_observed_displacement_aux C k cut j e.1 _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_displacement_nonedge (i : ℕ) (hi : i % 4 ≠ 2)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i) s) :
    physicalLocalDisplacement C k cut (physicalSelectedFineTag n i) s e = 0 := by
  have hgood (j : Fin n) : physicalSelectedFineTag n i ≠ some (.inr j) := by
    intro h
    unfold physicalSelectedFineTag at h
    split_ifs at h; simp_all
  generalize ht : physicalSelectedFineTag n i = tag at e ⊢
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j => exact (hgood j ht).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_record_displacement_local
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (p : FiniteEventPath (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) s) (j : Fin n) :
    let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
    let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
    let occ := finiteScheduleOccurrence E target (4 * n + 1) s p
    physicalRecordDisplacement C k cut
      (finiteEventPathObservations E target
        (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut) (List.range (4 * n + 1)) s p) j =
      physicalLocalDisplacement C k cut (physicalSelectedFineTag n (4 * j.val + 2))
        (occ ⟨4 * j.val + 2, by have := j.isLt; omega⟩).1
        (occ ⟨4 * j.val + 2, by have := j.isLt; omega⟩).2 := by
  dsimp only
  let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let observe := physicalFullTraceObservation (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n) cut
  let r := finiteEventPathObservations E target observe (List.range (4 * n + 1)) s p
  let occ := finiteScheduleOccurrence E target (4 * n + 1) s p
  have hlen : r.length = 4 * n + 1 := by
    simp only [r, finite_event_path_observations_length, List.length_range]
  have h1 : 4 * j.val + 1 < r.length := by omega
  have h2 : 4 * j.val + 2 < r.length := by omega
  change (match r[4 * j.val + 1]?, r[4 * j.val + 2]? with
    | some a, some b => physicalObservedDisplacement C k cut j b.2.1
        (fun g => (a.2.2.2 g).1)
    | _, _ => 0) = _
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  change physicalObservedDisplacement C k cut j (r.get ⟨_, h2⟩).2.1
    (fun g => ((r.get ⟨_, h1⟩).2.2.2 g).1) = _
  rw [finite_schedule_observations_get E target observe _ s p ⟨_, by omega⟩,
    finite_schedule_observations_get E target observe _ s p ⟨_, by omega⟩]
  change physicalObservedDisplacement C k cut j
    (physicalFullEventObservation C k (cut (4 * j.val + 2)) (cut (4 * j.val + 2 + 1))
      (physicalSelectedFineTag n (4 * j.val + 2)) (occ ⟨4 * j.val + 2, by omega⟩).1
      (occ ⟨4 * j.val + 2, by omega⟩).2)
    (fun g => ((target (4 * j.val + 1) (occ ⟨4 * j.val + 1, by omega⟩).1
      (occ ⟨4 * j.val + 1, by omega⟩).2).2 g).1) = _
  have hs := finite_schedule_source_after E target (4 * n + 1) s p
    (4 * j.val + 1) (by omega)
  change (occ ⟨4 * j.val + 2, by omega⟩).1 =
    target (4 * j.val + 1) (occ ⟨4 * j.val + 1, by omega⟩).1
      (occ ⟨4 * j.val + 1, by omega⟩).2 at hs
  rw [← hs]
  exact (physical_local_displacement_edge_observation C k cut j _ _ _
    (physical_fine_tag_edge j) _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_active_displacement_full_divisor (j : Fin n)
    (hcut : cut (4 * j.val + 2) = C j)
    (x : PhysicalFullBoundedState P J ell B) (hx : FullActiveInjective x)
    (a : PhysicalAuxLabels P (C j)) :
    physicalActiveDisplacement C k cut j (fun g => (x g).1) a =
      k j * (physicalFullSharedD (C j)
        (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B x).1 a : ℤ) := by
  have hx' : ∀ g, Function.Injective (x g).1 := hx
  simp only [physicalActiveDisplacement, dif_pos hx', hcut]
  change k j * (physicalD (C j) (physicalFullStateLabels (C j) x hx) a : ℤ) = _
  have h := physical_full_shared_D_eq (C j) (physicalFullStateLabels (C j) x hx)
    (fun g => (x g).2) a
  rw [physical_full_state_encode_labels] at h
  rw [h]
end Local
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_mellin_frequency_bound (A R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ a b v : ℝ,
      |a| ≤ L^A → |b| ≤ L^A → |v| ≤ L^R →
      |-(a+b+2*Real.pi*v)| ≤ L^(max A R+1) := by
  filter_upwards [eventually_ge_atTop (max 1 (2+2*Real.pi))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hLC : 2+2*Real.pi ≤ L := (le_max_right _ _).trans hL
  have hA : L^A ≤ L^(max A R) := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hR : L^R ≤ L^(max A R) := rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  intro a b v ha hb hv
  calc
    _ = |a+b+2*Real.pi*v| := abs_neg _
    _ ≤ |a|+|b|+|2*Real.pi*v| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a|+|b|+(2*Real.pi)*|v| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2*Real.pi)]
    _ ≤ L^(max A R)+L^(max A R)+(2*Real.pi)*L^(max A R) := by
      gcongr
      · exact ha.trans hA
      · exact hb.trans hA
      · exact hv.trans hR
    _ = (2+2*Real.pi)*L^(max A R) := by ring
    _ ≤ L*L^(max A R) := mul_le_mul_of_nonneg_right hLC (rpow_nonneg hL0.le _)
    _ = L^(max A R+1) := by
      nth_rw 1 [← rpow_one L]
      rw [← rpow_add hL0]
      congr 1
      ring
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCellCoefficient (Y a b : ℝ) (d : ℕ) (δ : ℤ)
    (F G : ℤ → ℂ) (n : ℤ) : ℂ :=
  physicalPhase (-(a+b)) d *
    ((n : ℂ)⁻¹ * physicalPhase a n.natAbs * physicalPhase b (n+δ).natAbs *
      star ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n) *
      ((harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*G (n+δ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_coefficient_mass_le_energy {Y : ℝ} (hY : 0 < Y)
    (a b : ℝ) (d : ℕ) (δ : ℤ) (F G : ℤ → ℂ) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellCoefficient Y a b d δ F G n‖) ≤
      (8/Y)*sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n‖^2)*
      sqrt (∑ n ∈ harmonicCommonSupport Y,
        ‖(harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*G (n+δ)‖^2) := by
  let θ : ℤ → ℂ := fun n =>
    physicalPhase (-(a+b)) d * physicalPhase a n.natAbs * physicalPhase b (n+δ).natAbs
  let f : ℤ → ℂ := fun n => (harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n
  let g : ℤ → ℂ := fun n => (harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*G (n+δ)
  have hm := harmonic_coefficient_mass_le (harmonicCommonSupport Y) θ f g
    (div_pos hY (by norm_num : (0 : ℝ) < 8))
    (fun n hn => (mem_harmonic_common_support.mp hn).1)
    (by intro n _; simp only [θ, norm_mul, physical_phase_norm, one_mul, le_refl])
  have hscale : (1 : ℝ)/(Y/8) = 8/Y := by field_simp
  calc
    _ = ∑ n ∈ harmonicCommonSupport Y, ‖(θ n/(n : ℂ))*star (f n)*g n‖ := by
      apply sum_congr rfl
      intro n _
      congr 1
      dsimp only [harmonicCellCoefficient, θ, f, g]
      rw [div_eq_mul_inv]
      ring
    _ ≤ (1/(Y/8))*sqrt (∑ n ∈ harmonicCommonSupport Y, ‖f n‖^2)*
        sqrt (∑ n ∈ harmonicCommonSupport Y, ‖g n‖^2) := hm
    _ = _ := by rw [hscale]
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_target_zero_of_not_mem {Y : ℝ} (hY : 0 < Y)
    (b : ℝ) (G : ℤ → ℂ) (n : ℤ) (hn : n ∉ harmonicCommonSupport Y) :
    harmonicCellTarget Y b G n = 0 := by
  apply harmonic_common_phased_target_zero_of_not_mem hY b G n
  intro hmem
  exact hn (mem_harmonic_common_support.mpr hmem)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_pairing_eq_masked_sum {Y : ℝ} (hY : 0 < Y)
    (Z a b v : ℝ) (δ : ℤ) (F G : ℤ → ℂ) :
    harmonicCellPairing Y Z a b v δ F G =
      ∑ n ∈ harmonicCommonSupport Y,
        if n + δ ∈ harmonicCommonSupport Y then
          star (harmonicCellSource Y Z a v F n) * harmonicCellTarget Y b G (n + δ)
        else 0 := by
  unfold harmonicCellPairing
  apply sum_congr rfl
  intro n hn
  by_cases hmem : n + δ ∈ harmonicCommonSupport Y
  · rw [if_pos hmem]
  · rw [if_neg hmem, harmonic_cell_target_zero_of_not_mem hY b G (n + δ) hmem, mul_zero]
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Trace
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => P g)
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (w : PhysicalSelectedData P ell C → ℂ)
  [Fintype (PhysicalSelectedData P ell C)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g (p : P g), NeZero p.val] in
theorem physical_original_weighted_trace_phase
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    fullMixedLedgerInducedPhase (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) fullActiveInitialLedger
      (physicalFullRecordedTracePhase C k ω β ρ V (physicalSelectedFineTag n) cut (4 * n + 1)
        (fun _ => []) (fun r _ => physicalSelectedDataRecordPhase C cut univ w r))
      x p =
    fullMixedLedgerInducedPhase (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) fullActiveInitialLedger
      (finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        (physicalFullLedgerEventPhase C k ω β ρ V)
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))) x p *
      physicalSelectedDataRecordPhase C cut univ w
        (physicalOriginalFineRecord C k cut x p) := by
  let lift : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) :=
    (finiteLedgerEventPathEquiv
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x) x).symm p
  change physicalFullRecordedTracePhase C k ω β ρ V (physicalSelectedFineTag n) cut (4 * n + 1)
      (fun _ => []) (fun r _ => physicalSelectedDataRecordPhase C cut univ w r)
      (fullActiveInitialLedger x, x) lift =
    finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalFullLedgerEventPhase C k ω β ρ V)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) lift * _
  unfold physicalFullRecordedTracePhase
  rw [finite_recorded_schedule_phase_factor]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_weighted_moment_eq_trace_action
    (f : PhysicalFullBoundedState P J ell B → ℂ) (x : PhysicalFullBoundedState P J ell B) :
    physicalOriginalWeightedMoment C k ω β q ρ V cut w f x =
      fullMixedLedgerPathAction (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
        ω (fun g p => β g p / V g) q ρ V
        ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
        (physicalFullRecordedTracePhase C k ω β ρ V (physicalSelectedFineTag n) cut (4 * n + 1)
          (fun _ => []) (fun r _ => physicalSelectedDataRecordPhase C cut univ w r))
        (fun s => f s.2) (fullActiveInitialLedger x, x) := by
  have he := congrFun (full_mixed_ledger_path_action_eq (fun g (p : P g) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    ω (fun g p => β g p / V g) q ρ V
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) fullActiveInitialLedger
    (physicalFullRecordedTracePhase C k ω β ρ V (physicalSelectedFineTag n) cut (4 * n + 1)
      (fun _ => []) (fun r _ => physicalSelectedDataRecordPhase C cut univ w r)) f) x
  rw [he]
  unfold physicalOriginalWeightedMoment fullPermutationMixedPathAction finiteEventPathAction
  apply sum_congr rfl
  intro p _
  dsimp only
  rw [physical_original_weighted_trace_phase]
  unfold physicalOriginalFineWeight
  ring
end Trace
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_source_square_energy {Y : ℝ} (hY : 0 < Y)
    (Z a v : ℝ) (F : ℤ → ℂ) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellSource Y Z a v F n‖^2) ≤
      64*∑ n ∈ harmonicCommonSupport Y, ‖(harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n‖^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hlo := (mem_harmonic_common_support.mp hn).1
  have hn0 : (0 : ℝ) < n := (div_pos hY (by norm_num)).trans_le hlo
  have hr : Y/(n : ℝ) ≤ 8 := (div_le_iff₀ hn0).mpr (by linarith)
  have hnorm : ‖harmonicCellSource Y Z a v F n‖ ≤
      8*‖(harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n‖ := by
    rw [harmonicCellSource,physical_mellin_phased_source_norm,
      abs_of_nonneg (div_nonneg hY.le hn0.le)]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith only [hsq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_target_square_energy (Y b : ℝ) (G : ℤ → ℂ) :
    (∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellTarget Y b G n‖^2) =
      ∑ n ∈ harmonicCommonSupport Y, ‖(harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*G n‖^2 := by
  simp only [harmonicCellTarget,norm_mul,physical_phase_norm,one_mul]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_fourier_cell_minor_bound
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (L κ q Rsave HA HB : ℝ) (hL : 512 ≤ L) (hq : 0 ≤ q)
    (hparam : 2*κ+2+2*(Rsave+3)+3 ≤ q) (hHA : 0 ≤ HA) (hHB : 0 ≤ HB)
    (hposA : ∀ a : (∀ i : A, P i.val.1), 0 < ∏ i, (a i).val)
    (hposB : ∀ b : (∀ i : B, P i.val.1), 0 < ∏ i, (b i).val)
    (hlargeA : ∀ a : (∀ i : A, P i.val.1), 2*L^q ≤ (∏ i, (a i).val : ℕ))
    (hlargeB : ∀ b : (∀ i : B, P i.val.1), 2*L^q ≤ (∏ i, (b i).val : ℕ))
    (hlogA : ∀ a : (∀ i : A, P i.val.1), Real.log (∏ i, (a i).val : ℕ) ≤ L)
    (hlogB : ∀ b : (∀ i : B, P i.val.1), Real.log (∏ i, (b i).val : ℕ) ≤ L)
    (hcellA : ∀ a, bA a ≠ 0 → HA ≤ (∏ i, (a i).val : ℕ))
    (hcellB : ∀ b, bB b ≠ 0 → HB ≤ (∏ i, (b i).val : ℕ))
    (hAtomA : ∀ n : ℕ,
      (∑ a ∈ univ.filter (fun a : (∀ i : A, P i.val.1) => (∏ i, (a i).val) = n),
        finiteProductWeight (fun i : A => physicalLabelLaw V i.val.1) a) ≤ L^κ/(n : ℝ))
    (hAtomB : ∀ n : ℕ,
      (∑ b ∈ univ.filter (fun b : (∀ i : B, P i.val.1) => (∏ i, (b i).val) = n),
        finiteProductWeight (fun i : B => physicalLabelLaw V i.val.1) b) ≤ L^κ/(n : ℝ)) :
    ∀ θ, θ ∉ productMajorArcSet k L (q+1) HA HB →
      ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-Rsave) := by
  intro θ hminor
  let π := fun a : (∀ i : A, P i.val.1) => ∏ i, (a i).val
  let τ := fun b : (∀ i : B, P i.val.1) => ∏ i, (b i).val
  have hL0 : 0 < L := by linarith
  have hdyad (i j : ℕ) :
      ‖physicalAuxFourierMultiplier P V A B hU hAB k
        (finiteDyadicTest π i bA) (finiteDyadicTest τ j bB) θ‖ ≤ L^(-(Rsave+3)) := by
    by_cases hai : ∃ a, finiteDyadicTest π i bA a ≠ 0
    · by_cases hbj : ∃ b, finiteDyadicTest τ j bB b ≠ 0
      · obtain ⟨haL, halog⟩ := finite_dyadic_endpoint_scales π bA hposA
          (fun a _ => hlargeA a) hlogA hai
        obtain ⟨hbL, hblog⟩ := finite_dyadic_endpoint_scales τ bB hposB
          (fun b _ => hlargeB b) hlogB hbj
        have haCell : HA ≤ 2*((2^i : ℕ) : ℝ) := by
          obtain ⟨a, ha⟩ := hai
          have hr := (finite_dyadic_test_range π bA (fun a _ => hposA a) i a ha).2
          have hr' : (π a : ℝ) < 2*((2^i : ℕ) : ℝ) := by exact_mod_cast hr
          exact (hcellA a (finite_dyadic_test_ne_zero π bA ha)).trans hr'.le
        have hbCell : HB ≤ 2*((2^j : ℕ) : ℝ) := by
          obtain ⟨b, hb⟩ := hbj
          have hr := (finite_dyadic_test_range τ bB (fun b _ => hposB b) j b hb).2
          have hr' : (τ b : ℝ) < 2*((2^j : ℕ) : ℝ) := by exact_mod_cast hr
          exact (hcellB b (finite_dyadic_test_ne_zero τ bB hb)).trans hr'.le
        have hscale : HA*HB ≤ 4*(((2^i : ℕ) : ℝ)*((2^j : ℕ) : ℝ)) := by
          have hm := mul_le_mul haCell hbCell hHB (hHA.trans haCell)
          nlinarith
        apply physical_aux_fourier_minor_bound P V A B hU hAB k
          (finiteDyadicTest π i bA) (finiteDyadicTest τ j bB) hV hMass
          (finite_dyadic_test_norm_le_one π bA hA i)
          (finite_dyadic_test_norm_le_one τ bB hB j)
          (2^i) (2^j) (by positivity) (by positivity)
          (fun a ha => finite_dyadic_test_range π bA (fun a _ => hposA a) i a ha)
          (fun b hb => finite_dyadic_test_range τ bB (fun b _ => hposB b) j b hb)
          (C := L^κ) (D := L^κ) (by positivity) (by positivity) hAtomA hAtomB
          L κ 2 q (Rsave+3) hL (by norm_num) hq hparam le_rfl le_rfl haL hbL
          (supported_dyad_log_product (by linarith) (by positivity) (by positivity) halog hblog)
          θ
        exact fun hm => hminor (product_major_arc_cell_subset (by linarith) hscale k hm)
      · push Not at hbj
        rw [physical_aux_fourier_zero_right P V A B hU hAB k _ _ hbj θ, norm_zero]
        positivity
    · push Not at hai
      rw [physical_aux_fourier_zero_left P V A B hU hAB k _ _ hai θ, norm_zero]
      positivity
  have hcA := finite_dyadic_card_le_three_mul π hposA (by linarith) hlogA
  have hcB := finite_dyadic_card_le_three_mul τ hposB (by linarith) hlogB
  have hcube : L^(3 : ℝ) = L*L*L := by
    rw [show (3 : ℝ) = 2+1 by norm_num, Real.rpow_add hL0, Real.rpow_one, Real.rpow_two]
    ring
  rw [← physical_aux_fourier_dyadic_sum P V A B hU hAB k bA bB θ]
  calc
    _ ≤ ∑ i ∈ finiteDyadicIndices π, ∑ j ∈ finiteDyadicIndices τ,
        ‖physicalAuxFourierMultiplier P V A B hU hAB k
          (finiteDyadicTest π i bA) (finiteDyadicTest τ j bB) θ‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ _i ∈ finiteDyadicIndices π, ∑ _j ∈ finiteDyadicIndices τ, L^(-(Rsave+3)) :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ => hdyad i j))
    _ = ((finiteDyadicIndices π).card : ℝ)*(finiteDyadicIndices τ).card*L^(-(Rsave+3)) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ (3*L)*(3*L)*L^(-(Rsave+3)) := by gcongr
    _ ≤ L^(3 : ℝ)*L^(-(Rsave+3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hcube]
      nlinarith
    _ = L^(-Rsave) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_window_tail_square (a b Y R : ℝ) {P : ℝ → ℂ} {M B : ℝ}
    (hP : Continuous P) (hM : 0 ≤ M) (hPM : ∀ s, ‖P s‖ ≤ M)
    (hB : ∀ u, (∫ s in Set.Icc a b, ‖P (s+2*Real.pi*u)‖^2) ≤ B) :
    IntegrableOn (fun s => ‖∫ u in {u : ℝ | R < ‖u‖},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        P (s+2*Real.pi*u)‖^2) (Set.Icc a b) ∧
    (∫ s in Set.Icc a b, ‖∫ u in {u : ℝ | R < ‖u‖},
      harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
        P (s+2*Real.pi*u)‖^2) ≤
      (∫ u in {u : ℝ | R < ‖u‖}, ‖harmonicWindowLogFourier u‖)^2 * B := by
  have hκc : Continuous (fun u => harmonicWindowLogFourier u *
      physicalMellinPhase (-2*Real.pi*u) Y) := by
    apply harmonicWindowLogFourier.continuous.mul
    unfold physicalMellinPhase
    fun_prop
  have hκi := physical_mellin_phase_integrable harmonicWindowLogFourier
    (fun u => -2*Real.pi*u) harmonic_window_log_fourier_integrable (by fun_prop) Y
  have ht := integrated_translate_average_square (volume.restrict (Set.Icc a b))
    (volume.restrict {u : ℝ | R < ‖u‖}) (2*Real.pi) hκc hκi.integrableOn hP hM hPM hB
  simpa only [IntegrableOn,norm_mul,physical_mellin_phase_norm,mul_one] using ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_four_box_error_eq_tail {Y : ℝ} (hY : 0 < Y) (s R : ℝ)
    (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c) :
    harmonicNormalizedFourBoxError Y s R D A B C δ α β γ =
      ∫ u in {u : ℝ | R < ‖u‖},
        harmonicWindowLogFourier u * physicalMellinPhase (-2*Real.pi*u) Y *
          ((∑ d ∈ D, δ d * harmonicMellinWeight (s+2*Real.pi*u) d) *
            (∑ a ∈ A, α a * harmonicMellinWeight (s+2*Real.pi*u) a) *
            (∑ b ∈ B, β b * harmonicMellinWeight (s+2*Real.pi*u) b) *
            (∑ c ∈ C, γ c * harmonicMellinWeight (s+2*Real.pi*u) c)) := by
  have hs : MeasurableSet {u : ℝ | ‖u‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : {u : ℝ | ‖u‖ ≤ R}ᶜ = {u : ℝ | R < ‖u‖} := by ext u; simp
  unfold harmonicNormalizedFourBoxError
  rw [harmonic_normalized_four_box_mellin hY s D A B C δ α β γ hD hA hB hC,
    ← setIntegral_compl hs
      (harmonic_normalized_four_box_integrable Y s D A B C δ α β γ hD hA hB hC), heq]
end Bounty
end
section
open scoped Classical
namespace Bounty
section Weight
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_weight_history
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalOriginalFineWeight C k ω β retention ρ V x p =
    (finiteEventPathWeight (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ω (fun g p => β g p / V g) retention ρ V)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p : ℂ) * physicalFullHistoryPhase C k ω β ρ V
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x p := by
  rw [physical_full_history_phase_eq_induced]
  rfl
end Weight
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rational_candidate_P_properties {c : ℝ} (hc : 0 < c) (Rmod : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ g ∈ candidatePIndices c L, ∀ qRat : ℕ,
      0 < qRat → (qRat : ℝ) ≤ L^Rmod → ∀ p ∈ candidatePBand (c*L) g,
        p.Prime ∧ p.Coprime qRat := by
  obtain ⟨v,V,hv,hV,hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1/10) zero_lt_one Rmod 0] with L hpool hdec
  have hmod : L^Rmod ≤ Real.exp (L^(1/10 : ℝ)) := by
    simp only [neg_one_mul,neg_zero,Real.rpow_zero] at hdec
    have hm := mul_le_mul_of_nonneg_left hdec (Real.exp_nonneg (L^(1/10 : ℝ)))
    have he : Real.exp (L^(1/10 : ℝ)) * Real.exp (-L^(1/10 : ℝ)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    simpa only [← mul_assoc,he,one_mul,mul_one] using hm
  intro g hg qRat hq hqR p hp
  have hd := (hpool.2.2.2.2.2 g hg).2.2 p hp
  refine ⟨hd.1,hd.1.coprime_iff_not_dvd.mpr ?_⟩
  intro hpq
  have hsmall : (p : ℝ) ≤ Real.exp (L^(1/10 : ℝ)) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)).trans (hqR.trans hmod)
  exact (not_lt_of_ge hsmall) hd.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rational_rough_Q_properties (Rmod : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : ℝ, ∀ qRat : ℕ,
      0 < qRat → (qRat : ℝ) ≤ L^Rmod →
      ∀ n ∈ roughBand A B (Real.exp (Real.sqrt L)), 0 < n ∧ n.Coprime qRat := by
  filter_upwards [eventually_rpow_le_exp_sqrt Rmod] with L hmod
  intro A B qRat hq hqR n hn
  exact ⟨roughBand_pos hn, coprime_of_small_prime_avoidance hq (hqR.trans hmod)
    (rough_band_avoids_small_primes hn)⟩
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_real_eq_phase (n : ℕ) (c : ℝ) :
    fourier (n : ℤ) (c : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_source_mellin_phase {Z : ℝ} (hZ : 0 < Z)
    (a v t : ℝ) {n : ℕ} (hn : 0 < n) :
    physicalMellinPhase (-v) ((n : ℝ)/Z)*physicalPhase (-a) n*
        physicalMellinPhase t n =
      physicalMellinPhase v Z*physicalMellinPhase (t-a-v) n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold physicalMellinPhase physicalPhase
  rw [Real.log_div hnR hZ.ne']
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_harmonic_source_factor {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z)
    (a v t c : ℝ) (F : ℤ → ℂ) {n : ℕ} (hn : 0 < n) :
    (Y : ℂ)⁻¹*(harmonicCellSource Y Z a v F n *
      fourier (n : ℤ) (c : AddCircle (1 : ℝ)) * physicalMellinPhase t n) =
      physicalMellinPhase v Z *
        (F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
          physicalMellinPhase (t-a-v) n *
          Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))) := by
  have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [fourier_real_eq_phase]
  unfold harmonicCellSource physicalMellinSource
  simp only [Int.cast_natCast, Int.natAbs_natCast, Complex.ofReal_div, Complex.ofReal_natCast]
  calc
    _ = (F n * ((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)/(n : ℂ)) *
        Complex.exp (Complex.I * (2*Real.pi*(c*n) : ℝ))) *
        (physicalMellinPhase (-v) ((n : ℝ)/Z)*physicalPhase (-a) n*
          physicalMellinPhase t n) := by field_simp
    _ = _ := by rw [normalized_source_mellin_phase hZ a v t hn]; ring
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
  (pattern : Fin (r + 1) → patterns) (k : Fin (r + 1) → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (retention : Fin (r + 2) → ℝ)
  (S : Finset (PhysicalSelectedData P ell (fun j => C (pattern j).val)))
  (mask : PhysicalSelectedData P ell (fun j => C (pattern j).val) → ℂ)
end Sum
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
end Normalization
end Bounty
end
section
open scoped Classical
namespace Bounty
section Locality
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOriginalCoefficientPhase
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) : ℂ :=
    fullMixedLedgerInducedPhase (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))
        fullActiveInitialLedger (finiteEventLocalPhase (PhysicalFullLedgerEvent C k)
          (physicalFullLedgerEventTarget C k) (physicalLocalCoefficientPhase C k cut ζ K)
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_record_coefficient_phase
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) x) :
    physicalRecordCoefficient C cut ζ K (physicalOriginalFineRecord C k cut x p) =
      physicalOriginalCoefficientPhase C k cut ζ K x p := by
  let lift : FiniteEventPath (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) :=
    (finiteLedgerEventPathEquiv (FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))) (fullMixedLedgerUpdate (fun g (p : ↥(P g)) => p.val)
      (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x) x).symm p
  let pos := (finiteEventPathMapEquiv (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
    (physicalSelectedFineTag n) (List.range (4 * n + 1)) (fullActiveInitialLedger x, x)).symm lift
  change physicalRecordCoefficient C cut ζ K
    (finiteEventPathObservations (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
      (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos) =
    finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalLocalCoefficientPhase C k cut ζ K)
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) (fullActiveInitialLedger x, x) lift
  rw [physical_record_coefficient_local_phase]
  simpa only [pos, Equiv.apply_symm_apply] using
    (finite_event_path_map_local_phase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (physicalLocalCoefficientPhase C k cut ζ K) (physicalSelectedFineTag n)
      (List.range (4 * n + 1)) (fullActiveInitialLedger x, x) pos)
end Locality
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
theorem ambient_buchstab_mesh_error_le_uniform (T : Finset ℕ) (μ : ℕ → ℝ)
    (b q κ L S : ℝ) (N : ℕ) (R : ℝ)
    (hrough : ∀ i : Fin N,
      |ambientRoughProxyError T μ (reciprocalGrid b q N i) L S
        (Real.exp (reciprocalGrid b q N i*L))
        (Real.exp (reciprocalGrid b q N ((i : ℕ)+1)*L))| ≤ R)
    (hprime : |ambientPrimeProxyError T μ κ L S| ≤ R) :
    |ambientBuchstabMeshError T μ b q κ L S N| ≤ ((N : ℝ)+1)*R := by
  unfold ambientBuchstabMeshError
  calc
    _ ≤ |∑ i : Fin N, ambientRoughProxyError T μ (reciprocalGrid b q N i) L S
          (Real.exp (reciprocalGrid b q N i*L))
          (Real.exp (reciprocalGrid b q N ((i : ℕ)+1)*L))|+
        |ambientPrimeProxyError T μ κ L S| := abs_add_le _ _
    _ ≤ (∑ i : Fin N, |ambientRoughProxyError T μ (reciprocalGrid b q N i) L S
          (Real.exp (reciprocalGrid b q N i*L))
          (Real.exp (reciprocalGrid b q N ((i : ℕ)+1)*L))|)+
        |ambientPrimeProxyError T μ κ L S| :=
      (add_le_add) (abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ (∑ _i : Fin N, R)+R := add_le_add (sum_le_sum (fun i _ => hrough i)) hprime
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_ambient_error_of_component_bounds
    {c q b κ S : ℝ} {r jStar N : ℕ}
    (hrough : ∀ i : Fin N, ∀ᶠ L : ℝ in atTop,
      |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r jStar) (reciprocalGrid b (1/2-κ) N i) L S
        (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
        (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
          candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ))
    (hprime : ∀ᶠ L : ℝ in atTop,
      |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r jStar) κ L S| ≤
          candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) :
    ∀ᶠ L : ℝ in atTop,
      |ambientBuchstabMeshError (arithmeticProductWindow 1 (Real.exp L))
        (candidateCoefficient c L q r jStar) b (1/2-κ) κ L S N| ≤
          ((N : ℝ)+1)*candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ) := by
  filter_upwards [Filter.eventually_all.mpr hrough, hprime] with L hr hp
  simpa only [mul_assoc] using ambient_buchstab_mesh_error_le_uniform
    (arithmeticProductWindow 1 (Real.exp L)) (candidateCoefficient c L q r jStar)
    b (1/2-κ) κ L S N (candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) hr hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateAmbientComponentBounds : Prop :=
  ∀ (c q : ℝ) (r : ℕ), 0<c → 0<r → 0≤q → q<1 →
    (11/5 : ℝ)*(r : ℝ)*c=1 →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      ∃ S : ℝ, 0≤S ∧ ∃ J : ℕ, ∀ jStar : ℕ, J<jStar →
        (∀ i : Fin N, ∀ᶠ L : ℝ in atTop,
          |ambientRoughProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) (reciprocalGrid b (1/2-κ) N i) L S
            (Real.exp (reciprocalGrid b (1/2-κ) N i*L))
            (Real.exp (reciprocalGrid b (1/2-κ) N ((i : ℕ)+1)*L))| ≤
              candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ)) ∧
        (∀ᶠ L : ℝ in atTop,
          |ambientPrimeProxyError (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) κ L S| ≤
              candidateCoefficientWindowMass c L q r jStar*L^(-2 : ℝ))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Actions
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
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
noncomputable abbrev physicalMixedPlannedBigPathFintype (ks : List (Option (V ⊕ K))) L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x :
    Fintype (PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :=
  let C := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1
  let Ab := fun (key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) (_ : SharedActiveLabels P (C key)) => A key.2.1
  let Δb := fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  let Db := fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  let _ : ∀ tag y, Fintype (FullPermutationMixedEvent (J := V) n C B Ab Δb Db tag y) :=
    fullPermutationMixedEventFintype n C B Ab Δb Db
  finiteEventPathFintype (FullPermutationMixedEvent n C B Ab Δb Db)
    (fullPermutationMixedEventTarget n C B Ab Δb Db) (physicalMixedBigSteps ks L pl) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPlannedBigAction (ks : List (Option (V ⊕ K))) L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (phase : ∀ x, PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x → ℂ)
    (F : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ) :=
  let C := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1
  let Ab := fun (key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) (_ : SharedActiveLabels P (C key)) => A key.2.1
  let Δb := fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  let Db := fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  fullPermutationMixedPathAction n C B Ab Δb Db (fun key => ω key.2.1) μ qghost ρ Vb
    (physicalMixedBigSteps ks L pl) phase F
end Actions
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Bounds
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (Vs : S → ℝ) (qedge : K → ℝ) (hV : ∀ g, 1 ≤ Vs g) (hq : ∀ k, qedge k ≤ 1)
end Bounds
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_mixed_fourier
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (hV : ∀ g, 0 < V g)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    physicalRootResidueModel V patterns C q ζ k K n =
      (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        (∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ)) *
        ∫ θ : ℝ in (0 : ℝ)..1,
        ∑ L : PhysicalMarkLists P J ell,
        ∑ p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        (((physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell *
          ∏ j ∈ range (n + 1), physicalCompletionMass (fun g : ↥groupsᶜ => V g.val)
            (fun g => C (finitePathLabels p j).2.2.1.val g.val) ell : ℝ) : ℂ) *
          physicalMemoryFourierWalkScalar V patterns C ζ k K (finitePathLabels p) (finitePathMarks L p) (n + 1) θ *
          physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
          physicalGroupFiniteCappedHistory groups C q k
            (fun a => ((a.2.val : ℝ) * b a)⁻¹) V B L p) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  rw [physical_root_residue_model_mixed_unrestricted groups V patterns C q ζ k K hV hP hdis hk b hb hb0 B hB]
  congr 1
  apply sum_congr rfl
  intro r _
  congr 1
  symm
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro L _
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro p _
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
      have he := physical_memory_fourier_return_integral V patterns C ζ k K
        (finitePathLabels p) (finitePathMarks L p) (n + 1) 1
      simp only [mul_one] at he
      rw [he]
      split_ifs <;> simp only [mul_zero, zero_mul]
    · intro p _
      exact (((continuous_const.mul (physical_memory_fourier_walk_scalar_continuous V patterns C ζ k K
        (finitePathLabels p) (finitePathMarks L p) (n + 1))).mul continuous_const).mul continuous_const).intervalIntegrable _ _
  · intro L _
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro p _
    exact ((continuous_const.mul (physical_memory_fourier_walk_scalar_continuous V patterns C ζ k K
      (finitePathLabels p) (finitePathMarks L p) (n + 1))).mul continuous_const).mul continuous_const
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
namespace Bounty
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_big_block_schedule (last : V) (bs : List (V × K))
    (i : Fin bs.length → I) (L : Fin (bs.length + 1) → PhysicalMarkLists Ps J ell)
    (σ τ : Fin bs.length → PhysicalPermutations S J ell) :
    physicalMixedBigSteps (physicalBlockFineSteps bs last) (L 0)
      (physicalSmallBlockPlanPack last bs (fun j => (i j, L j.succ, σ j, τ j))) =
    physicalBlockFineSteps
      (List.ofFn (fun j : Fin bs.length => ((bs.get j).1,
        ((bs.get j).2, i j, physicalPermuteLabels (σ j) (L j.castSucc),
          physicalPermuteLabels (τ j) (L j.succ))))) last := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change some (.inl b.1) :: none :: some (.inr
      (b.2, i 0, physicalPermuteLabels (σ 0) (L 0),
        physicalPermuteLabels (τ 0) (L (Fin.succ 0)))) :: none ::
      physicalMixedBigSteps (physicalBlockFineSteps bs last)
        (physicalPermuteLabels (physicalInversePermutations (τ 0))
          (physicalPermuteLabels (τ 0) (L (Fin.succ 0))))
        (physicalSmallBlockPlanPack last bs
          (fun j => (i j.succ, L j.succ.succ, σ j.succ, τ j.succ))) = _
    rw [physical_permute_inverse, List.ofFn_succ]
    exact congrArg (fun rest => some (.inl b.1) :: none :: some (.inr
      (b.2, i 0, physicalPermuteLabels (σ 0) (L 0),
        physicalPermuteLabels (τ 0) (L (Fin.succ 0)))) :: none :: rest)
      (ih (fun j => i j.succ) (fun j => L j.succ)
        (fun j => σ j.succ) (fun j => τ j.succ))
end Bounty
end
section
namespace Bounty
variable {S I : Type} {Ps : S → Finset ℕ} {J ell n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallSelectedFinePlanEquiv :
    PhysicalSmallSelectedArrays Ps J ell n I ≃
      PhysicalMarkLists Ps J ell ×
        PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) :=
  (Equiv.cast (by simp)).trans
    ((physicalSmallSelectedBlockPlanEquiv (Ps := Ps) (J := J) (ell := ell) (I := I)
      (Fin.last n) (List.ofFn (fun j : Fin n => (j.castSucc, j)))).trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.cast (congrArg
          (PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I))
          (physical_selected_fine_block_schedule n).symm))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallSelectedPlanEquiv (C : I → S → Finset (Fin J))
    (hC : ∀ i g, C i g = ∅) :
    PhysicalSmallSelectedChoices Ps ell n C ≃
      PhysicalMarkLists Ps J ell ×
        PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
          ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) :=
  (physicalSmallSelectedArraysEquiv C hC).trans physicalSmallSelectedFinePlanEquiv
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_cross_pair_eq_cutoff_endpoints {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (hr : 0 < r)
      (hj : jStar ∈ candidateQIndices c L) (S : Finset ℕ),
    (∀ p ∈ S, p ∈ Nat.factoredNumbers
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    ∀ (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (σ : ℝ),
    (∀ p ∈ candidateRoughBand c L jStar,
      twist (candidateRoughSlot c L r jStar hr hj) p = typeIIPhase σ p) →
    ∀ (M : Finset ℕ) (α : ℕ → ℂ) (modulus : ℕ) (χ : DirichletCharacter ℂ modulus)
      (ρ ξ₁ ξ₂ ξ₃ : ℝ) (z w : ℕ),
    0 < z → 0 < w → (∀ m ∈ M, 0 < m) →
    (∀ m ∈ M, Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
    (∀ m, m ∉ M → α m=0) →
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    let H := candidateRetainedAllocationSupport c L r jStar S take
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
        (candidateRetainedCutoffWeight c L q S z:ℂ) * (candidateRetainedCutoffWeight c L q S w:ℂ) := by
  classical
  filter_upwards [eventually_candidate_retained_cutoff_support hc] with L hcut
  intro q r jStar hr hj S hS take hkeep twist σ hphase M α modulus χ ρ ξ₁ ξ₂ ξ₃ z w hz hw hM hfree hα
  dsimp only
  let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let H := candidateRetainedAllocationSupport c L r jStar S take
  let W : ℕ → ℝ := fun n => markedDivisorWeight (candidatePIndices c L)
    (candidatePBand (c*L)) q (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p:ℝ)) (fun _ => 1) (n:ℤ)
  let B : ℕ → ℂ := fun h => candidateRemainingComplexCoefficient c L r jStar take twist (primePoolFreePart P h)
  let C := candidateResidualPrimeSupport c L r jStar hr hj take hkeep
  let cr := candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep twist
  have hH : ∀ h ∈ H, 0 < h := fun h hh =>
    candidate_retained_allocation_support_pos c L r jStar S take
      (fun p hp => Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers (hS p hp))) hh
  have heq (h : ℕ) (hh : h ∈ H) :
      typeIISeparatedH W B ρ h = typeIISeparatedH (candidateRetainedCutoffWeight c L q S) B ρ h := by
    have he := hcut q r jStar S hS take twist h
    rw [if_pos hh, candidate_retained_cutoff_coefficient_eq_weight] at he
    have he' : (candidateRetainedCutoffWeight c L q S h:ℂ)*B h = (W h:ℂ)*B h := he
    simpa only [typeIISeparatedH, mul_assoc] using congrArg (fun x : ℂ => typeIIPhase ρ h*x) he'.symm
  have hcross : typeIICrossPairCoefficient M H (fun m => α m * χ (m : ZMod modulus)) W B ρ ξ₁ ξ₂ ξ₃ z w =
      typeIICrossPairCoefficient M H (fun m => α m * χ (m : ZMod modulus))
        (candidateRetainedCutoffWeight c L q S) B ρ ξ₁ ξ₂ ξ₃ z w := by
    unfold typeIICrossPairCoefficient
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro h' hh'
    apply sum_congr rfl
    intro m' hm'
    apply sum_congr rfl
    intro h hh
    rw [heq h hh, heq h' hh']
  have hB : B = fun h => typeIIRoughConvolution (candidateRoughBand c L jStar) C σ cr (primePoolFreePart P h) := by
    funext h
    exact candidate_remaining_eq_typeIIRoughConvolution c L r jStar hr hj take hkeep twist σ hphase _
  change typeIICrossPairCoefficient M H (fun m => α m * χ (m : ZMod modulus)) W B ρ ξ₁ ξ₂ ξ₃ z w = _
  rw [hcross, hB]
  rw [typeII_cross_pair_eq_invariant_of_weighted_support P M H (candidateRoughBand c L jStar) C
    (fun m => α m * χ (m : ZMod modulus)) cr (candidateRetainedCutoffWeight c L q S)
    ρ σ ξ₁ ξ₂ ξ₃ hz hw hM hH hfree
    (fun m hm h hh => candidate_retained_cutoff_weight_mul_free_left c L q S (hM m hm).ne' hh.ne' (hfree m hm))
    (by
      intro h hh hn
      have hBh := congrFun hB h
      rw [← hBh]
      exact (candidate_retained_cutoff_coefficient_eq_weight c L q r jStar S take twist h).symm.trans
        (candidate_retained_cutoff_coefficient_eq_zero_of_not_mem c L q r jStar S take twist hn))]
  have hαχ : ∀ m, m ∉ M → α m * χ (m : ZMod modulus)=0 := by
    intro m hm
    rw [hα m hm, zero_mul]
  have hcr : ∀ s, s ∉ C → cr s=0 := fun s hs =>
    candidate_residual_prime_coefficient_eq_zero_of_not_mem c L r jStar hr hj take hkeep twist hs
  rw [typeII_invariant_endpoint_unmask_coefficients P M (candidateRoughBand c L jStar) C _ cr (ρ-ξ₂) σ hαχ hcr z,
    typeII_invariant_endpoint_unmask_coefficients P M (candidateRoughBand c L jStar) C _ cr (ξ₁+ρ) σ hαχ hcr w]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalLocalFourierCoefficient
    {G I : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (θ : ℝ)
    (t : ℕ) (i : I) (L R : PhysicalMarkLists P J ell) (a : PhysicalAuxLabels P (C i)) : ℂ :=
  K t i L R a * physicalReturnPhase θ (k t i * (physicalD (C i) L a : ℤ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_labeled_local_fourier
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (ζ : I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (θ : ℝ) (t : ℕ) (a : PhysicalEdgeLabels P J ell patterns C)
    (L R : PhysicalMarkLists P J ell) :
    physicalMemoryLabeledScalar V patterns C ζ (physicalLocalFourierCoefficient C k K θ t) a L R =
      physicalMemoryLabeledScalar V patterns C ζ (K t) a L R *
        physicalReturnPhase θ (physicalBareStep C (k t) a L) := by
  unfold physicalMemoryLabeledScalar physicalLocalFourierCoefficient physicalBareStep
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_fourier_as_local_coefficient
    {I : Type*} {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) (θ : ℝ) :
    physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges θ =
      physicalMemoryWalkScalar V patterns C ζ
        (physicalLocalFourierCoefficient C k K θ) a L edges := by
  simp only [physicalMemoryFourierWalkScalar, physicalMemoryWalkScalar,
    physical_memory_labeled_local_fourier]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_fourier_fixed_path_factor
    {I : Type*} {N J ell : ℕ} {P : Fin N → Finset ℕ}
    (small : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) (θ : ℝ) :
    (physicalGroupPathMass V small (fun j => C (a j).2.2.1.val) ell edges : ℂ) *
      physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges θ =
    (physicalStateMass (fun g : ↥small => V g.val) J ell : ℂ) *
      physicalBareWalkScalar (fun g : ↥small => V g.val) patterns
        (fun i g => C i g.val) (fun _ _ => 0) (fun _ _ _ _ _ => 1)
        (fun j => physicalRestrictedEdge (fun g => g ∈ small) patterns C (a j))
        (fun j g => L j g.val) edges *
      ∏ j ∈ range edges, physicalMemoryLabeledScalar (fun g : {g // g ∉ small} => V g.val)
        patterns (fun i g => C i g.val) (fun _ => 0)
        (physicalFixedEdgeBigCoefficient (fun g => g ∈ small) patterns C
          (ζ (edges - 1 - j)) (physicalLocalFourierCoefficient C k K θ (edges - 1 - j))
          (a j) (L j) (L (j + 1)))
        (physicalRestrictedEdge (fun g => g ∉ small) patterns C (a j))
        (fun g => L j g.val) (fun g => L (j + 1) g.val) := by
  rw [physical_memory_fourier_as_local_coefficient]
  exact physical_group_fixed_path_factor small V patterns C ζ
    (physicalLocalFourierCoefficient C k K θ) a L edges
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientRoughMellinCoefficient (γ L S a v ν : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ambientRoughIntervalTypeIIAlpha γ L S a v n : ℂ)*χ (n : ZMod q)*
    (n : ℂ)^((ν : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_rough_mellin_polynomial_eq (γ L S a v ν u : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : ℕ) :
    (∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γ L S a v ν χ n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, (ambientRoughIntervalTypeIIAlpha γ L S a v n : ℂ)*
        harmonicMellinWeight (u+ν) n*χ (n : ZMod q) := by
  apply sum_congr rfl
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1
  rw [← harmonic_mellin_weight_cpow_shift u ν hnpos]
  unfold ambientRoughMellinCoefficient
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_mellin_low_factor
    (hZ : PrimitiveZeroFreeHalfPlane) {γ vMax S B0 Cmod Sfreq B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod+B+5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^Cmod →
      ∀ ν : ℝ, |ν| ≤ L^Sfreq →
        (∀ n : ℕ, 0 < n → ‖ambientRoughMellinCoefficient γ L S a v ν χ n‖ ≤ 1) ∧
        ∀ u : ℝ, |u| ≤ L^B0 → ∀ lo hi : ℕ,
          ‖∑ n ∈ Ioc lo hi, ambientRoughMellinCoefficient γ L S a v ν χ n*
            harmonicMellinWeight u n‖ ≤ L^(-B) := by
  filter_upwards [eventually_ambient_rough_uniform_shift_discrepancy hZ hγ hv hS hB0 hprecision,
    eventually_rough_typeII_restriction_properties hγ] with L hlow hbound
  intro a v hv' q hqInst χ hq ν hν
  constructor
  · intro n hn
    have halpha : ‖(ambientRoughIntervalTypeIIAlpha γ L S a v n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs,ambientRoughIntervalTypeIIAlpha] using
        (hbound S (ambientRoughCofactorRange L a v) n).1
    have hphase : ‖(n : ℂ)^((ν : ℂ)*Complex.I)‖ = 1 := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
      simp
    unfold ambientRoughMellinCoefficient
    rw [norm_mul,norm_mul,hphase,mul_one]
    exact (mul_le_mul halpha (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro u hu lo hi
    rw [ambient_rough_mellin_polynomial_eq]
    exact hlow a v hv' q χ hq u ν hu hν lo hi
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ambientPrimeMellinCoefficient (κ L S ν : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (ambientPrimeTypeIIAlpha κ L S n : ℂ)*χ (n : ZMod q)*
    (n : ℂ)^((ν : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ambient_prime_mellin_polynomial_eq (κ L S ν u : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : ℕ) :
    (∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κ L S ν χ n*harmonicMellinWeight u n) =
      ∑ n ∈ Ioc lo hi, (ambientPrimeTypeIIAlpha κ L S n : ℂ)*
        harmonicMellinWeight (u+ν) n*χ (n : ZMod q) := by
  apply sum_congr rfl
  intro n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le lo).trans_lt (mem_Ioc.mp hn).1
  rw [← harmonic_mellin_weight_cpow_shift u ν hnpos]
  unfold ambientPrimeMellinCoefficient
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_mellin_low_factor
    (hZ : PrimitiveZeroFreeHalfPlane) {S B0 Cmod Sfreq B : ℝ}
    (hS : 0 ≤ S) (hB0 : 0 ≤ B0)
    (hprecision : max (max B0 Sfreq) Cmod+B+5 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^Cmod →
      ∀ ν : ℝ, |ν| ≤ L^Sfreq →
        (∀ n : ℕ, 0 < n → ‖ambientPrimeMellinCoefficient κ L S ν χ n‖ ≤ 1) ∧
        ∀ u : ℝ, |u| ≤ L^B0 → ∀ lo hi : ℕ,
          ‖∑ n ∈ Ioc lo hi, ambientPrimeMellinCoefficient κ L S ν χ n*
            harmonicMellinWeight u n‖ ≤ L^(-B) := by
  filter_upwards [eventually_ambient_prime_uniform_shift_discrepancy hZ hS hB0 hprecision,
    eventually_balanced_typeII_coefficient_properties S hS] with L hlow hbound
  intro κ hκ hκmax q hqInst χ hq ν hν
  constructor
  · intro n hn
    have halpha : ‖(ambientPrimeTypeIIAlpha κ L S n : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        (hbound κ hκ hκmax n).1
    have hphase : ‖(n : ℂ)^((ν : ℂ)*Complex.I)‖ = 1 := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
      simp
    unfold ambientPrimeMellinCoefficient
    rw [norm_mul,norm_mul,hphase,mul_one]
    exact (mul_le_mul halpha (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro u hu lo hi
    rw [ambient_prime_mellin_polynomial_eq]
    exact hlow κ hκ hκmax q χ hq u ν hu hν lo hi
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_fraction_of_fixed_slot_error_bound
    (hZ : PrimitiveZeroFreeHalfPlane)
    {c q : ℝ} {r : ℕ} (hc : 0<c) (hr : 0<r) (hq0 : 0≤q) (hq1 : q<1)
    (hcenter : (11/5:ℝ)*(r:ℝ)*c=1)
    (hR : ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∃ S : ℝ, 0≤S ∧ ∀ᶠ L : ℝ in atTop,
        |ambientBuchstabMeshError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) b (1/2-κ) κ L S N| ≤
            ((N:ℝ)+1)*candidateCoefficientWindowMass c L q r jStar*L^(-2:ℝ)) :
    ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ᶠ L : ℝ in atTop,
      (shiftedSieveRatioConstant/4)*candidateCoefficientWindowMass c L q r jStar/L ≤
        ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2*u+1).Prime),
          candidateCoefficient c L q r jStar u := by
  classical
  obtain ⟨κ,qCut,b,h,N,M,hκ,hκmax,hqCut,hqCut0,hqCuthalf,hb,hbq,hh,heven,hlevel,hN,hbins,hmesh,hgap⟩ :=
    exists_candidate_positive_proxy_gap_uniform_precision hZ hc hr hq0 hq1 hcenter
  subst qCut
  obtain ⟨Jerr,herr⟩ := hR κ b N hκ hκmax hb hbq hN
  obtain ⟨Jgap,hgapAll⟩ := hgap
  refine ⟨max Jerr Jgap,?_⟩
  intro jStar hj
  have hjerr := lt_of_le_of_lt (le_max_left Jerr Jgap) hj
  have hjgap := lt_of_le_of_lt (le_max_right Jerr Jgap) hj
  obtain ⟨S,hS,herrS⟩ := herr jStar hjerr
  have hratio : 0<shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  filter_upwards [herrS,hgapAll S hS jStar hjgap,
    eventually_shifted_ambient_mesh_prime_lower hκ hκmax hbq.le hN,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (12*((N:ℝ)+1)/shiftedSieveRatioConstant)]
    with L herror hpositive hlower hL hLbig
  let T := arithmeticProductWindow 1 (Real.exp L)
  let μ := candidateCoefficient c L q r jStar
  let X := candidateCoefficientWindowMass c L q r jStar
  let F : Fin N → Finset (ℕ×ℕ) := fun i => shiftedPrimeBandPairs T
    (Real.exp (reciprocalGrid b (1/2-κ) N (i:ℕ)*L))
    (Real.exp (reciprocalGrid b (1/2-κ) N ((i:ℕ)+1)*L))
  let B := shiftedBalancedPairs T κ L
  have hμ : ∀u∈T,0≤μ u := fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u
  have hX : 0≤X := sum_nonneg hμ
  have hpos := hpositive F (fun _ => shiftedPairIndex) B shiftedPairIndex
    (fun i v hv => shifted_prime_band_pair_data T _ _ hv)
    (fun v hv => by
      have hd := shifted_balanced_pair_data T κ L hv
      exact ⟨hd.2.1,hd.1,hd.2.2⟩)
  have hlo := hlower μ S hμ
  let E := ambientBuchstabMeshError T μ b (1/2-κ) κ L S N
  let U := ambientBuchstabUnbalancedProxy T μ b (1/2-κ) L S N
  let BP := ambientBuchstabBalancedProxy T μ κ L S
  let R := candidateShiftedRoughMass c L q r jStar (Real.exp (b*L))
  change (shiftedSieveRatioConstant/3)*X/L ≤ R-U-BP at hpos
  change R-U-BP-E ≤ ∑ u∈(shiftedRoughSet T (Real.exp (b*L))).filter
    (fun u=>(2*u+1).Prime),μ u at hlo
  have hscalar : ((N:ℝ)+1)*L^(-2:ℝ) ≤ (shiftedSieveRatioConstant/12)/L := by
    rw [Real.rpow_neg hL.le,Real.rpow_two,← div_eq_mul_inv]
    have hbig := (div_le_iff₀ hratio).mp hLbig
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    have heq : ((shiftedSieveRatioConstant/12)/L)*L^2=shiftedSieveRatioConstant*L/12 := by
      field_simp
    rw [heq]
    linarith
  have hE : E ≤ (shiftedSieveRatioConstant/12)*X/L := by
    have he := (le_abs_self E).trans herror
    have hh := mul_le_mul_of_nonneg_left hscalar hX
    calc
      E ≤ ((N:ℝ)+1)*X*L^(-2:ℝ) := he
      _ = X*(((N:ℝ)+1)*L^(-2:ℝ)) := by ring
      _ ≤ X*((shiftedSieveRatioConstant/12)/L) := hh
      _ = _ := by ring
  have hprime : (shiftedSieveRatioConstant/4)*X/L ≤
      ∑ u∈(shiftedRoughSet T (Real.exp (b*L))).filter (fun u=>(2*u+1).Prime),μ u := by
    have heq : (shiftedSieveRatioConstant/4)*X/L=
      (shiftedSieveRatioConstant/3)*X/L-(shiftedSieveRatioConstant/12)*X/L := by ring
    rw [heq]
    linarith
  apply hprime.trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact mem_filter.mpr ⟨(mem_shifted_rough_set_iff T _ u).mp (mem_filter.mp hu).1 |>.1,
      (mem_filter.mp hu).2⟩
  · intro u hu hnot
    exact hμ u (mem_filter.mp hu).1
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_bilinear_block_assembly (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ μ α β : ℕ → ℝ,
      (∀ i ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        ∀ j ∈ dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊),
        let B := shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i) α)
          (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j) β)
        B ≠ 0 → |B| ≤ Real.exp L * L^(-(D+4))) →
      |shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ α β| ≤
        Real.exp L * L^(-D) := by
  filter_upwards [eventually_original_dyadic_count,eventually_gt_atTop (0 : ℝ)]
    with L hcount hL
  intro μ α β hblocks
  rw [shifted_typeII_bilinear_eq_dyadic_restrictions _ _ _ _ _
    (fun _ hu => shifted_wide_window_nat_factor_bound hL.le hu)]
  have hsum := abs_double_sum_le_card_sq (dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊))
    (fun i j => shiftedTypeIIBilinear (arithmeticProductWindow 1 (Real.exp L)) μ
      (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) i) α)
      (typeIIRestrict (dyadicNatBucket (Icc 1 ⌊33*Real.exp L⌋₊) j) β))
    (by positivity : 0 ≤ Real.exp L * L^(-(D+4))) hblocks
  have hsq : (((dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊)).card : ℝ))^2 ≤ L^4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (dyadicNatIndices (Icc 1 ⌊33*Real.exp L⌋₊)).card]
  apply hsum.trans
  calc
    _ ≤ L^4 * (Real.exp L * L^(-(D+4))) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Real.exp L * (L^(4 : ℝ) * L^(-(D+4))) := by rw [Real.rpow_ofNat]; ring
    _ = Real.exp L * L^(-D) := by rw [← Real.rpow_add hL]; congr 2; ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section Ledger
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalPlannedResidueEvent :=
  FullPermutationMixedEvent (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalPlannedResidueTarget :=
  fullPermutationMixedEventTarget (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPlannedSmallUpdate
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    PhysicalPlannedResidueEvent n shared B A Δ D tag x → PhysicalResidues Ps :=
  match tag with
  | none => fun _ => r
  | some (.inl _) => fun _ => r
  | some (.inr key) => fun e => physicalTranslateResidues r
      (kbig key.1 key.2.1 (productActiveMemorySplit (shared key.2.1) B x).1 e.1 *
        (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ))
variable (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPlannedSmallPhase
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (r : PhysicalResidues Ps)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    PhysicalPlannedResidueEvent n shared B A Δ D tag x → ℂ :=
  match tag with
  | none => fun _ => ((Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ : ℂ)
  | some (.inl _) => fun _ => 1
  | some (.inr key) => fun e =>
      if physicalSharedPrefix key.2.2.1 = physicalSharedPrefix key.2.2.2 then
        ((physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
          (physicalResidueVertexWeight key.2.2.1 (Real.sqrt (qedge key.1)) r *
            physicalResidueVertexWeight key.2.2.2 (Real.sqrt (qedge key.1))
              (physicalPlannedSmallUpdate n shared B A Δ D kbig (some (.inr key)) r x e)) : ℝ) : ℂ)
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_plan_small_factor_eq_ledger
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    (physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl x p : ℂ) =
      deterministicLedgerPhase (PhysicalPlannedResidueEvent n shared B A Δ D)
        (physicalPlannedResidueTarget n shared B A Δ D)
        (physicalPlannedSmallUpdate n shared B A Δ D kbig)
        (physicalPlannedSmallPhase n shared B A Δ D kbig Vs qedge)
        (physicalMixedBigSteps ks L pl) r x p := by
  induction ks generalizing r L x with
  | nil => rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      rcases p with ⟨⟨τ⟩, p⟩
      simp only [physicalMixedPlanSmallFactor, physicalMixedPathPack, finiteEventPathWeight,
        physicalMixedSmallWeight, physicalMixedBigSteps, deterministicLedgerPhase,
        physicalPlannedSmallUpdate, physicalPlannedSmallPhase, Complex.ofReal_mul] at ih ⊢
      simpa only [Complex.ofReal_inv, physicalMixedWordTarget, physicalPlannedResidueTarget,
        fullPermutationMixedEventTarget] using
        congrArg (((Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ : ℂ) * ·)
          (ih r (physicalPermuteLabels σ L) pl (fullActivePermutation τ x) p)
    | some tag =>
      cases tag with
      | inl j =>
        rcases p with ⟨⟨e⟩, p⟩
        simp only [physicalMixedPlanSmallFactor, physicalMixedPathPack, finiteEventPathWeight,
          physicalMixedSmallWeight, physicalMixedBigSteps, deterministicLedgerPhase,
          physicalPlannedSmallUpdate, physicalPlannedSmallPhase, one_mul] at ih ⊢
        exact ih r L pl (coupledGhostJointEventTarget M B x e) p
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        rcases p with ⟨⟨a, e⟩, p⟩
        simp only [physicalMixedPlanSmallFactor, physicalMixedPathPack, finiteEventPathWeight,
          physicalMixedSmallWeight, physicalMixedBigSteps, deterministicLedgerPhase,
          physicalPlannedSmallUpdate, physicalPlannedSmallPhase, Complex.ofReal_mul] at ih ⊢
        erw [ih]
        split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_zero, zero_mul]
        rfl
end Ledger
end Bounty
end
section
open Filter Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_replacement_decay {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (J ell : ℕ) (Cenv E D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (probes : groups → Finset (Fin J)) (r t : Finset groups) (hrt : Disjoint r t)
        (Q : ℕ) (h ξ : ℝ), 0 < ξ →
      ∀ (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
        (aux : PhysicalAuxLabels (fun g : groups => candidatePBand (c*L) g.val)
          (repeatedBigPrimePatternCut probes r t i)),
      repeatedBigPrimePatternBound probes r t Q ξ i ≤ L^E →
      ∀ (a a' : ℝ) (pool : Finset ℕ), (∀ g : groups, candidatePBand (c*L) g.val ⊆ pool) →
      ∀ (α β γ α' β' γ' : ℕ → ℂ),
      (∀ n, ‖α n‖ ≤ L^Cenv) → (∀ n, ‖β n‖ ≤ L^Cenv) → (∀ n, ‖γ n‖ ≤ L^Cenv) →
      (∀ n, ‖α' n‖ ≤ L^Cenv) → (∀ n, ‖β' n‖ ≤ L^Cenv) → (∀ n, ‖γ' n‖ ≤ L^Cenv) →
      ∀ U V : ℝ, exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ‖physicalPositiveHarmonicDifference (fun g : groups => candidatePBand (c*L) g.val)
        (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) probes r t hrt Q h ξ i aux
        a a' (typeIISmoothDyadicScale U V (U*L^(-K)) j) k pool α β γ α' β' γ'‖ ≤ L^(-D) := by
  obtain ⟨v, m, hv, hm, hmarked⟩ := exists_candidate_marked_error_inputs hc (ell+J)
  obtain ⟨v', Aslot, _, hAslot, hslots⟩ := exists_candidate_shared_error_inputs hc J
  obtain ⟨v'', vmax, _, _, hpoolData⟩ := exists_candidate_P_pool_bounds hc
  let T : ℝ := 2*m+6*Cenv+31
  filter_upwards [hmarked, hslots, hpoolData,
    eventually_actual_candidate_harmonic_parameters hc hb hK hAslot (by norm_num : (0 : ℝ) < 1),
    eventually_candidate_shared_polynomial_error hc (by norm_num : (0 : ℝ) ≤ 2) J E (D+T+1),
    eventually_candidate_free_error_decay hc J (T+E+1) (D+1),
    eventually_ge_atTop (5 : ℝ)] with L hmL hslotL hpL hparam hsharedL hfreeL hL
  intro groups hgroups probes r t hrt Q h ξ hξ i aux hHbound a a' pool hpool
    α β γ α' β' γ' hα hβ hγ hα' hβ' hγ' U V hUlo hUhi hVlo hVhi k hk j hj
  let P := fun g : groups => candidatePBand (c*L) g.val
  let mass := fun g : groups => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)
  let cut := repeatedBigPrimePatternCut probes r t i
  let d := physicalFreeFactor cut aux
  let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
  let Y := Z*(d : ℝ)/2
  let N := ⌈3*Z*(d : ℝ)⌉₊
  let energy := 2*((N : ℝ)/Y)*(1+log N)^15
  let M := (markedDivisorBound (1/2) v (ell+J))^Fintype.card groups
  let H := repeatedBigPrimePatternBound probes r t Q ξ i
  let common := M*M*(L^Cenv*L^Cenv*L^Cenv)^2*energy
  have hL0 : 0 < L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hcnt : (J*Fintype.card groups : ℕ) ≤ Aslot*log L := by
    simpa only [Fintype.card_coe] using (hslotL groups hgroups).1
  have hh := hparam groups (fun g => ⟨g.val, hgroups g.property⟩) J cut aux hcnt
    U V hUlo hUhi hVlo hVhi k hk j hj
  obtain ⟨hZ, hkZ, hprod, hcut, hY, hYlo, _, _, _, he, hNlog, hs⟩ := hh
  have hprime : ∀ g p, p ∈ P g → p.Prime := by
    intro g p hpg
    exact ((hpL.2.2.2.2.2 g.val (hgroups g.property)).2.2 p hpg).1
  have hdis : Pairwise (fun g g' => Disjoint (P g) (P g')) := by
    intro g g' hne
    exact hpL.2.2.2.2.1 (by intro heq; exact hne (Subtype.ext heq))
  have hmass : ∀ g, v ≤ mass g := (hmL groups hgroups).2
  have hM : M ≤ L^m := (hmL groups hgroups).1
  have hM0 : 0 ≤ M := pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound (1/2) v (ell+J))) _
  have hH0 : 0 ≤ H := repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i
  have henergy0 : 0 ≤ energy := by
    have hlog0 : 0 ≤ log (N : ℝ) := Real.log_natCast_nonneg N
    dsimp only [energy]
    positivity
  have hc0 : 0 ≤ common := mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) (sq_nonneg _)) henergy0
  have hcBound : common ≤ L^T := harmonic_error_power_envelope hL0 hM0 hM henergy0 he
  have hfreeBound := hfreeL groups hgroups cut aux (2*common*H)
    (mul_nonneg (mul_nonneg (by norm_num) hc0) hH0)
    (harmonic_free_error_power_envelope hL2 hc0 hcBound hH0 hHbound)
  have hNpower : log (N : ℝ) ≤ L^(2 : ℝ) := by
    calc
      _ ≤ 5*L := by simpa only [show (4 : ℝ)+1=5 by norm_num] using hNlog
      _ ≤ L*L := mul_le_mul_of_nonneg_right hL hL0.le
      _ = _ := by norm_num [pow_two]
  have hsmall : ∀ n ∈ harmonicPositiveSupport Z k d,
      (∑ g : groups, (J-(cut g).card : ℕ) *
        (log n.natAbs/log 2 + log (n+k*(d : ℤ)).natAbs/log 2 + J) /
          (mass g*exp (L^(1/10 : ℝ)))) *
        (H+H/(1/2 : ℝ)^(2*∑ g : groups, (J-(cut g).card))) ≤ L^(-(D+T+1)) := by
    intro n hn
    have hn0 : 0 < n := (mem_harmonic_positive_support hn).1
    have hn' := hs n hn
    have hwInterval : 0 ≤ n ∧ n ≤ (N : ℤ) := hn'.1
    have hzInterval : 0 < n+k*(d : ℤ) ∧ n+k*(d : ℤ) ≤ (N : ℤ) := hn'.2.1
    have hw : 0 < n.natAbs := Int.natAbs_pos.mpr hn0.ne'
    have hz : 0 < (n+k*(d : ℤ)).natAbs := Int.natAbs_pos.mpr hn'.2.1.1.ne'
    have hwN : n.natAbs ≤ N := by omega
    have hzN : (n+k*(d : ℤ)).natAbs ≤ N := by omega
    have hlogw : log (n.natAbs : ℝ) ≤ L^(2 : ℝ) := by
      exact (log_le_log (show (0 : ℝ) < n.natAbs by exact_mod_cast hw)
        (show (n.natAbs : ℝ) ≤ (N : ℝ) by exact_mod_cast hwN)).trans hNpower
    have hlogz : log ((n+k*(d : ℤ)).natAbs : ℝ) ≤ L^(2 : ℝ) := by
      exact (log_le_log (show (0 : ℝ) < (n+k*(d : ℤ)).natAbs by exact_mod_cast hz)
        (show ((n+k*(d : ℤ)).natAbs : ℝ) ≤ (N : ℝ) by exact_mod_cast hzN)).trans hNpower
    exact hsharedL groups hgroups cut _ _ H hw hz hlogw hlogz hH0 hHbound
  have hbound := physical_positive_harmonic_replacement_error P mass probes hprime hdis hv hmass
    (fun _ => rfl) r t hrt Q h ξ hξ i aux a a' hZ k hkZ (exp_pos _)
    (rpow_nonneg hL0.le (-(D+T+1)))
    (fun g p => ((hpL.2.2.2.2.2 g.val (hgroups g.property)).2.2 p.val p.property).2.1.le)
    pool hpool α β γ α' β' γ' (rpow_nonneg hL0.le Cenv) (rpow_nonneg hL0.le Cenv)
    (rpow_nonneg hL0.le Cenv) hα hβ hγ hα' hβ' hγ' hsmall
  apply hbound.trans
  have hsharedBound := harmonic_error_decay_absorb (D := D) hL0 hcBound
  have hsum := add_le_add hsharedBound hfreeBound
  have heq : -(D+1) = -D-1 := by ring
  rw [heq] at hsum
  apply (le_trans ?_ (hsum.trans (harmonic_two_errors_absorb (D := D) hL2)))
  dsimp only [common, energy, M, H, N, Y, Z, d, cut]
  ring_nf
  exact le_refl _
end Bounty
end
section
open Filter Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_selected_harmonic_peel_decay {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (J ell : ℕ) (Cb Ce D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (cut : groups → Finset (Fin J))
        (aux : PhysicalAuxLabels (fun g : groups => candidatePBand (c*L) g.val) cut)
        (big : Finset groups) (g : groups) (κ : ℕ),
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
      ∀ U V : ℝ, exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ)) (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let P := fun g : groups => candidatePBand (c*L) g.val
      let mass := fun g : groups => ∑ p ∈ P g, 1/(p : ℝ)
      let marks := fun g : groups => ell+(cut g).card
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      let d := physicalFreeFactor cut aux
      let S := harmonicPositiveSupport Z k d
      let δ : ℤ := k*(d : ℤ)
      ∀ θ : ℤ → ℂ, (∀ n ∈ S, ‖θ n‖ ≤ 2) →
      ‖(∑ n ∈ S, (θ n/(n : ℂ)) *
          star (selectedMarkedEndpoint P (1/2) mass marks big b₀ pool α₀ β₀ γ₀ n.natAbs) *
          selectedMarkedEndpoint P (1/2) mass marks big b₁ pool α₁ β₁ γ₁ (n+δ).natAbs) -
        (∑ n ∈ S, (θ n/(n : ℂ)) *
          star (selectedPeeledEndpoint P (1/2) mass marks g κ big b₀ pool α₀ β₀ γ₀ n.natAbs) *
          selectedPeeledEndpoint P (1/2) mass marks g κ big b₁ pool α₁ β₁ γ₁ (n+δ).natAbs)‖ ≤ L^(-D) := by
  obtain ⟨v, m, hv, _, hmarked⟩ := exists_candidate_marked_error_inputs hc (ell+J)
  obtain ⟨_, Aslot, _, hAslot, hslots⟩ := exists_candidate_shared_error_inputs hc J
  obtain ⟨_, vmax, _, _, hpoolData⟩ := exists_candidate_P_pool_bounds hc
  let T := 2*m+2*Cb+6*Ce+32
  let B := max 0 (D+T)
  filter_upwards [hmarked, hslots, hpoolData,
    eventually_actual_candidate_harmonic_parameters hc hb hK hAslot (by norm_num : (0 : ℝ) < 1),
    eventually_weighted_reciprocal_squares_le (by norm_num : (0 : ℝ) < 1/10) 5 (2*B),
    eventually_ge_atTop (max 3 (max (1+10/v) vmax))]
    with L hmarkL hslotL hpoolL hparam hsquare hL
  intro groups hgroups cut aux big g κ hκ hg b₀ b₁ hb₀ hb₁ pool hpool
    α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ U V hUlo hUhi hVlo hVhi k hk j hj
  dsimp only
  intro θ hθ
  let P := fun g : groups => candidatePBand (c*L) g.val
  let mass := fun g : groups => ∑ p ∈ P g, 1/(p : ℝ)
  let marks := fun g : groups => ell+(cut g).card
  let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
  let d := physicalFreeFactor cut aux
  let S := harmonicPositiveSupport Z k d
  let δ : ℤ := k*(d : ℤ)
  let Y := Z*(d : ℝ)/2
  let N := ⌈3*Z*(d : ℝ)⌉₊
  let M := (markedDivisorBound (1/2) v (ell+J))^Fintype.card groups
  let H := L^Cb
  let coeff := L^Ce*L^Ce*L^Ce
  let E := (M*H)^2*(coeff^2*(N : ℝ)*(1+log (N : ℝ))^15)
  let err := H^2*((M*(1+2*log (N : ℝ)/v))^2*
    ((coeff^2*(N : ℝ)*(1+log (N : ℝ))^15)*∑ p ∈ P g, 1/(p : ℝ)^2))
  let energy := 2*((N : ℝ)/Y)*(1+log (N : ℝ))^15
  let cost := 3*(M*H)^2*coeff^2*energy
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hcoef : 1+10/v ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
  have hvmax : vmax ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL
  have hcnt : ((J*Fintype.card groups : ℕ) : ℝ) ≤ Aslot*log L := by
    simpa only [Fintype.card_coe] using (hslotL groups hgroups).1
  obtain ⟨hZ, _, _, _, hY, _, _, _, _, he, hNlog, hs⟩ :=
    hparam groups (fun g => ⟨g.val, hgroups g.property⟩) J cut aux hcnt
      U V hUlo hUhi hVlo hVhi k hk j hj
  have hprime : ∀ j p, p ∈ P j → p.Prime := by
    intro j p hp
    exact ((hpoolL.2.2.2.2.2 j.val (hgroups j.property)).2.2 p hp).1
  have hdis : Pairwise (fun j j' => Disjoint (P j) (P j')) := by
    intro j j' hne
    exact hpoolL.2.2.2.2.1 (by intro heq; exact hne (Subtype.ext heq))
  have hmass : ∀ j, v ≤ mass j := (hmarkL groups hgroups).2
  have hM : M ≤ L^m := (hmarkL groups hgroups).1
  have hM0 : 0 ≤ M := pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound (1/2) v (ell+J))) _
  have hlog0 : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have he0 : 0 ≤ energy := by dsimp only [energy]; positivity
  have hlog5 : log (N : ℝ) ≤ 5*L := by
    simpa only [show (4 : ℝ)+1=5 by norm_num] using hNlog
  have hlogpow := selected_peel_log_factor_power hv hL1 hcoef hlog0 hlog5
  have hmassUpper : mass g ≤ L := ((hpoolL.2.2.2.2.2 g.val (hgroups g.property)).2.1).trans hvmax
  have hsqMass : (1+2*log (N : ℝ)/v)^2 * (∑ p ∈ P g, 1/(p : ℝ)) ≤ L^(5 : ℝ) := by
    calc
      _ ≤ L^(4 : ℝ)*L := mul_le_mul hlogpow hmassUpper (by positivity) (rpow_nonneg hL0.le _)
      _ = _ := by norm_num [pow_succ]
  have hsq := hsquare (P g) ((1+2*log (N : ℝ)/v)^2) (sq_nonneg _) hsqMass
    (fun p hp => ((hpoolL.2.2.2.2.2 g.val (hgroups g.property)).2.2 p hp).2.1.le)
  have hrel : err ≤ E*(L^(-B))^2 := by
    calc
      _ = E*((1+2*log (N : ℝ)/v)^2*∑ p ∈ P g, 1/(p : ℝ)^2) := by
        dsimp only [err, E]; ring
      _ ≤ E*L^(-(2*B)) := mul_le_mul_of_nonneg_left hsq hE0
      _ = _ := by rw [← rpow_mul_natCast hL0.le]; congr 2; norm_num; ring
  have hε0 : 0 ≤ L^(-B) := rpow_nonneg hL0.le _
  have hε1 : L^(-B) ≤ 1 := by
    calc
      _ ≤ L^(0 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr (le_max_left _ _))
      _ = 1 := rpow_zero L
  have hcost : cost ≤ L^T := selected_peel_harmonic_power hL3 hM0 hM he0 he
  have hS : ∀ n ∈ S, 0 < n ∧ n ≤ (N : ℤ) := by
    intro n hn
    exact ⟨(mem_harmonic_positive_support hn).1, (hs n hn).1.2⟩
  have hshift : ∀ n ∈ S, 0 < n+δ ∧ n+δ ≤ (N : ℤ) := fun n hn => (hs n hn).2.1
  have hbound := selected_harmonic_peel_replacement P (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1) hv mass marks (ell+J) hmass
    (fun j => Nat.add_le_add_left (by simpa only [Fintype.card_fin] using card_le_univ (cut j)) ell)
    hprime hdis g κ hκ big hg b₀ b₁ (rpow_nonneg hL0.le Cb) hb₀ hb₁
    pool hpool α₀ β₀ γ₀ α₁ β₁ γ₁ hα₀free hβ₀free hα₁free hβ₁free
    (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce) (rpow_nonneg hL0.le Ce)
    hα₀ hβ₀ hγ₀ hα₁ hβ₁ hγ₁ S δ N θ hY (by norm_num : (0 : ℝ) ≤ 2)
    hS hshift (fun n hn => (hs n hn).2.2.1) hθ
  apply hbound.trans
  change (2/Y)*(sqrt err*sqrt E+sqrt (2*(E+err))*sqrt err) ≤ L^(-D)
  calc
    _ ≤ (2/Y)*(3*E*L^(-B)) := mul_le_mul_of_nonneg_left
      (harmonic_replacement_error_envelope hE0 hε0 hε1 hrel) (div_nonneg (by norm_num) hY.le)
    _ = cost*L^(-B) := by
      dsimp only [cost, energy, E]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ L^(-D) := selected_peel_decay_absorb hL1 hcost D
end Bounty
end
section
open Filter Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_product_scale_parameters {Z H d b L : ℝ}
    (hZ : 0 < Z) (hH : 0 < H) (hHd : H ≤ d) (hdH : d ≤ exp 2*H)
    (hlo : exp (b*L) ≤ Z*d/2) (hlog : log (Z*d/2) ≤ 5*L)
    (hL : log 2 ≤ L) (hbL : 2 ≤ b*L) :
    2*exp (b*L)/exp 2 ≤ Z*H ∧ 1 ≤ Z*H ∧ log (Z*H) ≤ 6*L := by
  have hY : 0 < Z*H := mul_pos hZ hH
  have hOld : 0 < Z*d/2 := (exp_pos _).trans_le hlo
  have hupper : Z*H ≤ Z*d := mul_le_mul_of_nonneg_left hHd hZ.le
  have hcompare : Z*d ≤ exp 2*(Z*H) := by
    have h := mul_le_mul_of_nonneg_left hdH hZ.le
    nlinarith
  have hlower : 2*exp (b*L)/exp 2 ≤ Z*H := by
    apply (div_le_iff₀ (exp_pos (2 : ℝ))).mpr
    nlinarith
  refine ⟨hlower,?_,?_⟩
  · have he : exp 2 ≤ exp (b*L) := exp_le_exp.mpr hbL
    have hm : 1*exp 2 ≤ (Z*H)*exp 2 := by nlinarith
    exact (mul_le_mul_iff_left₀ (exp_pos (2 : ℝ))).mp (by simpa only [mul_comm] using hm)
  · have heq : Z*d = 2*(Z*d/2) := by ring
    have hl : log (Z*d) = log 2+log (Z*d/2) := by
      calc
        log (Z*d) = log (2*(Z*d/2)) := congrArg log heq
        _ = log 2+log (Z*d/2) := log_mul (by norm_num) hOld.ne'
    have hm := log_le_log hY hupper
    rw [hl] at hm
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_common_scale {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (cut : groups → Finset (Fin J))
        (aux : PhysicalAuxLabels (fun g : groups => candidatePBand (c*L) g.val) cut),
      ∀ U V : ℝ, exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ (h : ℝ) (D_A D_B : ℕ) (i_A i_B : ℤ),
      0 < h → h ≤ 1 → 0 < D_A → 0 < D_B → physicalFreeFactor cut aux = D_A*D_B →
      upperLogCell h (log D_A) = i_A → upperLogCell h (log D_B) = i_B →
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      let H := harmonicCellProductScale h i_A i_B
      let Y := Z*H
      2*exp (b*L)/exp 2 ≤ Y ∧ 1 ≤ Y ∧ log Y ≤ 6*L ∧
        |(k : ℝ)| ≤ Z/4 ∧ (physicalFreeFactor cut aux : ℝ) ≤ exp L := by
  obtain ⟨v,A,_hv,hA,hslots⟩ := exists_candidate_shared_error_inputs hc J
  filter_upwards [hslots,
    eventually_actual_candidate_harmonic_parameters hc hb hK hA (by norm_num : (0 : ℝ) < 1),
    eventually_typeII_original_harmonic_shift_small hb hK,
    eventually_ge_atTop (max (log 2) (2/b))] with L hslotsL hparam hshift hL
  intro groups hgroups cut aux U V hUlo hUhi hVlo hVhi k hk j hj
    h D_A D_B i_A i_B hh hh1 hDA hDB hd hcA hcB
  dsimp only
  have hcnt : ((J*Fintype.card groups : ℕ) : ℝ) ≤ A*log L := by
    simpa only [Fintype.card_coe] using (hslotsL groups hgroups).1
  have hp := hparam groups (fun g => ⟨g.val,hgroups g.property⟩) J cut aux hcnt
    U V hUlo hUhi hVlo hVhi k hk j hj
  obtain ⟨hZ,_,_,_,_hOld,hOldLower,_,hOldLog,hdsmall,_,_,_⟩ := hp
  have hcell := harmonic_cell_product_bounds hh hh1 hDA hDB hcA hcB
  have hHd : harmonicCellProductScale h i_A i_B ≤ (physicalFreeFactor cut aux : ℝ) := by
    rw [hd]
    exact hcell.1.le
  have hdH : (physicalFreeFactor cut aux : ℝ) ≤ exp 2*harmonicCellProductScale h i_A i_B := by
    rw [hd]
    exact hcell.2
  have hlog : log (typeIISmoothDyadicScale U V (U*L^(-K)) j *
      (physicalFreeFactor cut aux : ℝ)/2) ≤ 5*L := by
    simpa only [show (4 : ℝ)+1=5 by norm_num] using hOldLog
  have hLlog : log 2 ≤ L := (le_max_left _ _).trans hL
  have hbL : 2 ≤ b*L := by
    have ht := (div_le_iff₀ hb).mp ((le_max_right _ _).trans hL)
    nlinarith
  obtain ⟨hlow,hunit,hlogY⟩ := harmonic_common_product_scale_parameters hZ
    (harmonic_cell_product_scale_pos h i_A i_B) hHd hdH hOldLower hlog hLlog hbL
  refine ⟨hlow,hunit,hlogY,hshift U V hUlo hUhi hVlo hVhi k hk j hj,?_⟩
  simpa only [one_mul] using hdsmall
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
section
variable
  {Y Z : ℝ}
  (hY : 0 < Y)
  (hZ : Z ≠ 0)
  {d : ℕ}
  (hd : d ≠ 0)
  (a b : ℝ)
  (δ : ℤ)
  (F G : ℤ → ℂ)
include Y Z hY hZ d hd a b δ F G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_normalized_integrand_eq  (v : ℝ) :
    (Y : ℂ)⁻¹ * (harmonicLogFourier v * physicalPhase (-(a+b+2*Real.pi*v)) d *
      harmonicCellPairing Y Z a b (2*Real.pi*v) δ F G) =
      harmonicLogFourier v * ∑ n ∈ harmonicCommonSupport Y,
        harmonicCellCoefficient Y a b d δ F G n *
          physicalMellinPhase (2*Real.pi*v) ((n : ℝ)/(Z*(d : ℝ))) := by
  simp only [harmonicCellPairing, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := (harmonic_common_support_positive hY hn).ne'
  have hp := physical_mellin_phased_edge_normalized Y Z a b (2*Real.pi*v) d n (n+δ)
    (fun m => (harmonicCommonCutoff ((m : ℝ)/Y) : ℂ)*F m)
    (fun m => (harmonicCommonCutoff ((m : ℝ)/Y) : ℂ)*G m)
    hY.ne' hZ hd hn0
  dsimp only [harmonicCellSource, harmonicCellTarget, harmonicCellCoefficient]
  calc
    _ = harmonicLogFourier v *
        ((Y : ℂ)⁻¹ * physicalPhase (-(a+b+2*Real.pi*v)) d *
          star (physicalMellinSource Y Z (2*Real.pi*v)
            (fun m => physicalPhase (-a) m.natAbs *
              ((harmonicCommonCutoff ((m : ℝ)/Y) : ℂ)*F m)) n) *
          (physicalPhase b (n+δ).natAbs *
            ((harmonicCommonCutoff (((n+δ : ℤ) : ℝ)/Y) : ℂ)*G (n+δ)))) := by ring
    _ = _ := by rw [hp]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_normalized_integrable  :
    Integrable (fun v : ℝ => (Y : ℂ)⁻¹ *
      (harmonicLogFourier v * physicalPhase (-(a+b+2*Real.pi*v)) d *
        harmonicCellPairing Y Z a b (2*Real.pi*v) δ F G)) := by
  have hi := finite_mellin_sum_integrable (harmonicCommonSupport Y) harmonicLogFourier
    (fun v => 2*Real.pi*v) harmonic_log_fourier_integrable (by fun_prop)
    (harmonicCellCoefficient Y a b d δ F G) (fun n => (n : ℝ)/(Z*(d : ℝ)))
  exact hi.congr (Filter.Eventually.of_forall (fun v =>
    (harmonic_cell_normalized_integrand_eq hY hZ hd a b δ F G v).symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_weighted_pairing_integrable  :
    Integrable (fun v : ℝ => harmonicLogFourier v * physicalPhase (-(a+b+2*Real.pi*v)) d *
      harmonicCellPairing Y Z a b (2*Real.pi*v) δ F G) := by
  have hYc : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hi := (harmonic_cell_normalized_integrable hY hZ hd a b δ F G).const_mul (Y : ℂ)
  simpa only [← mul_assoc, mul_inv_cancel₀ hYc, one_mul] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_normalized_integrand_norm  (v : ℝ) :
    ‖(Y : ℂ)⁻¹ * (harmonicLogFourier v * physicalPhase (-(a+b+2*Real.pi*v)) d *
      harmonicCellPairing Y Z a b (2*Real.pi*v) δ F G)‖ ≤
      ‖harmonicLogFourier v‖ *
        ∑ n ∈ harmonicCommonSupport Y, ‖harmonicCellCoefficient Y a b d δ F G n‖ := by
  rw [harmonic_cell_normalized_integrand_eq hY hZ hd a b δ F G v, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, physical_mellin_phase_norm, mul_one, le_refl]
end
end Bounty
end
section
open Filter Finset Real
namespace Bounty
end Bounty
end
end
