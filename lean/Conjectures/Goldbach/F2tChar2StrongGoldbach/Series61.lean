import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series26
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series51
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Mathlib.Tactic.ClearExcept

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalFibreAssembly. See entry for licenses and changes.
section Part63LowDiagonalFibreAssembly
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite61x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite61x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_axis_affine_mask_fixed (π L e Z W : K[X]) :
    π ∣ L*(Z+π*W^2)+e ↔ π ∣ L*Z+e := by
  have he : L*(Z+π*W^2)+e = (L*Z+e)+π*(L*W^2) := by ring
  rw [he]
  constructor
  · intro h
    have hd := dvd_sub h (dvd_mul_right π (L*W^2))
    rwa [show (L*Z+e)+π*(L*W^2)-π*(L*W^2) = L*Z+e by ring] at hd
  · intro h
    exact dvd_add h (dvd_mul_right ..)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_axis_product_mask_fixed {π : K[X]} (hπ : Irreducible π)
    (D M e f Z W : K[X]) :
    π ∣ (M*(Z+π*W^2)+e)*(D*(Z+π*W^2)+f) ↔ π ∣ (M*Z+e)*(D*Z+f) := by
  rw [hπ.prime.dvd_mul,hπ.prime.dvd_mul,compactLow_axis_affine_mask_fixed,
    compactLow_axis_affine_mask_fixed]

set_option maxHeartbeats 4000000 in
theorem compactLow_masked_axis_reindex {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} {a r m k ρ σ : ℕ}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) :
    ∃ base : MonicDegK K k → MonicDegK K a,
    (∀ U, axisD π (base U).val = U.val) ∧
    ∀ g : K[X] → ℝ,
    (𝔼 Z : MonicDegK K a, g Z.val * compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z) =
      𝔼 U : MonicDegK K k,
        (𝔼 w : degreeLT K m, g ((base U).val+π*w.val^2)) *
          (if π ∣ (M*(base U).val+e)*(D*(base U).val+f) then 0 else
            compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π U.val) := by
  obtain ⟨base,E,hE⟩ := compactLow_axis_fibre_equiv hp hπ hr hm hk
  refine ⟨base,?_,?_⟩
  · intro U
    have he := (hE U 0).1
    change (E (U,0)).val = (base U).val+π*(0:K[X])^2 at he
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
    rw [← he,(hE U 0).2]
  · intro g
    calc
      _ = 𝔼 p : MonicDegK K k × degreeLT K m,
          g ((base p.1).val+π*p.2.val^2) *
            (if π ∣ (M*(base p.1).val+e)*(D*(base p.1).val+f) then 0 else
              compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π p.1.val) := by
        symm
        apply Fintype.expect_equiv E
        rintro ⟨U,w⟩
        simp only [compactLowMaskedValue,compactLowRawValue]
        rw [(hE U w).2,(hE U w).1,compactLow_axis_product_mask_fixed hπ]
      _ = _ := by
        rw [← univ_product_univ,expect_product]
        apply expect_congr rfl
        intro U _
        rw [expect_mul]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLow_witness_count_card (S : Finset K[X]) (F : K[X]) :
    compactLowWitnessCount S F = ((S.filter (· ∣ F)).card:ℝ) := by
  unfold compactLowWitnessCount
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLow_cross_count_card (S : Finset K[X]) (C₀ C₁ : K[X]) :
    compactLowCrossCount S C₀ C₁ = (((S.filter (· ∣ C₀)).filter (· ∣ C₁)).card:ℝ) := by
  unfold compactLowCrossCount
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext P
  simp only [mem_filter]
  tauto

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_individual_witness_cap {D M F : K[X]} {ρ : ℕ}
    (hρ : 0 < ρ) (hF : F ≠ 0) :
    compactLowWitnessCount (compactLowWitnessPool ρ D M) F ≤ ((F.natDegree/ρ:ℕ):ℝ) := by
  rw [compactLow_witness_count_card]
  have hsub : (compactLowWitnessPool ρ D M).filter (· ∣ F) ⊆
      (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_simple_of_small_squarefull {F P : K[X]}
    (hF : F ≠ 0) (hPm : P.Monic) (hP : Irreducible P)
    (hd : (sqfullPartK F).natDegree < P.natDegree) : ¬ P^2 ∣ F := by
  intro h2
  have hm := (pow_dvd_iff_multK_le hPm hP.prime hF 2).mp h2
  have hi := (mem_irredSuppK_iff hF).mpr
    ⟨hPm,hP,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h2⟩
  have hdiv : P ∣ sqfullPartK F :=
    (dvd_pow_self _ (by omega : multK F P ≠ 0)).trans
      (dvd_prod_of_mem (fun Q => Q^multK F Q) (mem_filter.mpr ⟨hi,hm⟩))
  exact (not_le_of_gt hd) (natDegree_le_of_dvd hdiv (sqfullPartK_monic F).ne_zero)

set_option maxHeartbeats 4000000 in
private theorem compactLow_mark_pair_split {I J : Type*} (S : Finset I) (T : Finset J)
    (bad : Prop) [Decidable bad] (collision : I → Prop) [DecidablePred collision]
    {x A B : ℝ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hxB : x ≤ B)
    (hxA : ∀ p ∈ S, ∀ q ∈ T, ¬ bad → ¬ collision p → x ≤ A) :
    x * S.card * T.card ≤ S.card*T.card*A +
      B*(if bad then (S.card:ℝ)*T.card else 0) +
        B*((S.filter collision).card:ℝ)*T.card := by
  have hcardS : (0:ℝ) ≤ S.card := by positivity
  have hcardT : (0:ℝ) ≤ T.card := by positivity
  have hBT : (0:ℝ) ≤ B*((S.filter collision).card:ℝ)*T.card := by positivity
  by_cases h : bad
  · rw [ite_eq_left h]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hcardS) hcardT
    nlinarith only [h1,hBT,show 0 ≤ (S.card:ℝ)*T.card*A by positivity]
  · rw [ite_eq_right h,mul_zero,add_zero]
    let S₀ := S.filter (fun p => ¬ collision p)
    let S₁ := S.filter collision
    have hcard : (S.card:ℝ) = (S₀.card:ℝ)+S₁.card := by
      exact_mod_cast (card_filter_add_card_filter_not collision (s := S)).symm.trans
        (Nat.add_comm ..)
    have hGood : x * S₀.card * T.card ≤ A*S₀.card*T.card := by
      calc
        _ = ∑ p ∈ S₀, ∑ _q ∈ T,x := by simp [mul_comm,mul_left_comm,mul_assoc]
        _ ≤ ∑ _p ∈ S₀, ∑ _q ∈ T,A := by
          apply sum_le_sum
          intro p hp
          apply sum_le_sum
          intro q hq
          exact hxA p (mem_filter.mp hp).1 q hq h (mem_filter.mp hp).2
        _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]
    have hcoll := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxB (by positivity : (0:ℝ) ≤ S₁.card)) hcardT
    have hA₀ : (S₀.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le _ _
    have hA1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA₀ hcardT) hA
    change x * S.card * T.card ≤ S.card*T.card*A + B*S₁.card*T.card
    calc
      _ = x*S₀.card*T.card+x*S₁.card*T.card := by rw [hcard]; ring
      _ ≤ A*S₀.card*T.card+B*S₁.card*T.card := add_le_add hGood hcoll
      _ ≤ _ := by nlinarith only [hA1]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compactLow_short_gate_abs {h : K[X]} (H : ℕ) (F : K[X]) :
    |compactLowShortGate h H F| ≤ ((monicDivisorsK h).card:ℝ) := by
  unfold compactLowShortGate
  calc
    _ ≤ ∑ R ∈ compactLowShortTags h H, |if R ∣ F then (muK R:ℝ) else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _R ∈ compactLowShortTags h H,(1:ℝ) := by
      apply sum_le_sum
      intro R hR
      split_ifs
      · exact_mod_cast abs_muK_le_one R
      · norm_num
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (show compactLowShortTags h H ⊆ monicDivisorsK h from
        (filter_subset ..).trans (filter_subset ..))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_short_product_abs {h : K[X]} (H : ℕ) (A : Fin 2 → K[X]) :
    |compactLowShortGate h H (A 0) * ∏ i, (muK (A i):ℝ)| ≤ ((monicDivisorsK h).card:ℝ) := by
  rw [abs_mul,Finset.abs_prod,← mul_one ((monicDivisorsK h).card:ℝ)]
  exact mul_le_mul (compactLow_short_gate_abs H _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one (A i)))
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem compactLow_marked_short_main_le {a r k m H u : ℕ} {π h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hπ : IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h))
    (hh₀ : IsCoprime ((s 0)^2*Q 0) h) (hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (hρ : Function.Injective ρ)
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m)
    (hsu : ∀ i, (s i).natDegree ≤ u) (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k) :
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let Δ := compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
    let B i : ℝ := ((((s i).natDegree+(Q i).natDegree+k)/ρ i:ℕ):ℝ)
    |𝔼 Z : MonicDegK K a,
      (compactLowShortGate h H (M*Z.val+e 0) *
        (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ))) *
      compactLowMaskedValue (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤
      ((monicDivisorsK h).card:ℝ) *
        (B 0*B 1*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B 1 * ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))) := by
  intro D M Δ B
  let T : ℝ := (monicDivisorsK h).card
  let A (i : Fin 2) (F : K[X]) := compactLowActualRow (s i) (Q i) (e i) F
  let F (z : K[X]) := compactLowShortGate h H (A 0 z) * ∏ i, (muK (A i z):ℝ)
  let C (i : Fin 2) (U : MonicDegK K k) := longConductor π (s i) (Q i) (e i) U.val
  let S (i : Fin 2) := compactLowWitnessPool (ρ i) D M
  let V (i : Fin 2) (U : MonicDegK K k) := compactLowWitnessCount (S i) (C i U)
  let X (U : MonicDegK K k) := compactLowCrossCount (S 0) (C 0 U) (C 1 U)
  let bad (U : MonicDegK K k) := H < (sqfullPartK (C 0 U)).natDegree ∨ H < (sqfullPartK (C 1 U)).natDegree
  let I (U : MonicDegK K k) : ℝ := if bad U then 1 else 0
  let Cgood : ℝ := T*compactLowCubicRate K (ρ 0) H
  have hT : 0 ≤ T := by positivity
  have hG : 0 ≤ Cgood := by unfold Cgood compactLowCubicRate; positivity
  have hB (i : Fin 2) : 0 ≤ B i := by positivity
  have hρpos (i : Fin 2) : 0 < ρ i := by have h := hGap i; omega
  have hCU (i : Fin 2) (U : MonicDegK K k) :=
    compact_axis_conductor_degree (hs i) (hQm i) hp U hk (he i)
  have hVU (i : Fin 2) (U : MonicDegK K k) : V i U ≤ B i := by
    have hC' := hCU i U
    have hdC : (C i U).natDegree = (s i).natDegree+(Q i).natDegree+k := hC'.natDegree_eq
    unfold V B
    rw [←hdC]
    exact compactLow_individual_witness_cap (hρpos i) hC'.monic.ne_zero
  have hVU₀ (i : Fin 2) (U : MonicDegK K k) : 0 ≤ V i U := by
    unfold V
    rw [compactLow_witness_count_card]
    positivity
  have hX₀ (U : MonicDegK K k) : 0 ≤ X U := by
    unfold X
    rw [compactLow_cross_count_card]
    positivity
  have hπQ (i : Fin 2) : ¬ π ∣ Q i := by
    intro hdiv
    have hmul : Q i ∣ D*M*h := by
      fin_cases i
      · exact ⟨D*(s 0)^2*h,by change D*M*h = Q 0*(D*(s 0)^2*h); unfold M; ring⟩
      · exact ⟨(s 1)^2*M*h,by change D*M*h = Q 1*((s 1)^2*M*h); unfold D; ring⟩
    exact hir.not_isUnit (hπ.isUnit_of_dvd (hdiv.trans hmul))
  have heC (i : Fin 2) : IsCoprime ((s i)^2*Q i) (e i) := by
    obtain ⟨hM,hD⟩ := compactLow_lift_offsets_coprime hh₁ hh₀ hlift
    fin_cases i
    · exact hM
    · exact hD
  obtain ⟨base,hBase,hEq⟩ := compactLow_masked_axis_reindex
    (D := D) (M := M) (s₀ := s 0) (Q₀ := Q 0) (e := e 0)
    (s₁ := s 1) (Q₁ := Q 1) (f := e 1) (ρ := ρ 0) (σ := ρ 1) hp hir hr hm hk
  let g (U : MonicDegK K k) := wAvg (fun w : degreeLT K m => F ((base U).val+π*w.val^2))
  have hmean (U : MonicDegK K k) : (𝔼 w : degreeLT K m, F ((base U).val+π*w.val^2)) = g U := by
    rw [expect_eq_sum_div_card,card_univ]
    rfl
  have hbound (U : MonicDegK K k) : |g U| ≤ T := by
    rw [← hmean]
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const (s := (univ : Finset (degreeLT K m))) ⟨0,mem_univ _⟩ T]
    exact expect_le_expect fun w _ =>
      compactLow_short_product_abs H (fun i => A i ((base U).val+π*w.val^2))
  have hPoint (U : MonicDegK K k) :
      |g U * (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤
        B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*(X U)*B 1 := by
    by_cases hMask : π ∣ A 0 (base U).val * A 1 (base U).val
    · rw [ite_eq_left hMask,mul_zero,abs_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hB 0) (hB 1)) hG)
        (mul_nonneg hT (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (by unfold I; split_ifs <;> norm_num))))
        (mul_nonneg (mul_nonneg hT (hX₀ U)) (hB 1))
    · rw [ite_eq_right hMask,abs_mul,abs_of_nonneg (mul_nonneg (hVU₀ 0 U) (hVU₀ 1 U)),← mul_assoc]
      let S₀ := (S 0).filter (· ∣ C 0 U)
      let S₁ := (S 1).filter (· ∣ C 1 U)
      have hz0 : (S₀.card:ℝ) = V 0 U := (compactLow_witness_count_card _ _).symm
      have hz1 : (S₁.card:ℝ) = V 1 U := (compactLow_witness_count_card _ _).symm
      have hx' : ((S₀.filter (· ∣ C 1 U)).card:ℝ) = X U := (compactLow_cross_count_card _ _ _).symm
      have hGoodPoint (P₀ : K[X]) (hp₀ : P₀ ∈ S₀) (P₁ : K[X]) (hp₁ : P₁ ∈ S₁)
          (hTgood : ¬bad U) (hColl : ¬P₀ ∣ C 1 U) : |g U| ≤ Cgood := by
        obtain ⟨hp₀,hdiv0⟩ := mem_filter.mp hp₀
        obtain ⟨hp₁,hdiv1⟩ := mem_filter.mp hp₁
        let P (i : Fin 2) := if i = 0 then P₀ else P₁
        have hPw (i : Fin 2) : P i ∈ S i := by
          fin_cases i
          · exact hp₀
          · exact hp₁
        have hPath (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) (base U).val = C i U := by
          unfold compactLowOdd compactLowActualRow C
          rw [← longConductor_eq_axisD,hBase]
        have hThickness (i : Fin 2) : (sqfullPartK (C i U)).natDegree ≤ H := by
          fin_cases i
          · exact le_of_not_gt (fun h => hTgood (.inl h))
          · exact le_of_not_gt (fun h => hTgood (.inr h))
        have hsimple (i : Fin 2) : ¬ (P i)^2 ∣ C i U := by
          obtain ⟨hpm,hirr,hd,_⟩ := compactLowWitnessPool_spec.mp (hPw i)
          have hdeg : (sqfullPartK (C i U)).natDegree < (P i).natDegree := by
            rw [hd]
            have h0 := hThickness i
            have h1 := hGap i
            omega
          exact compactLow_simple_of_small_squarefull (hCU i U).monic.ne_zero hpm hirr hdeg
        have hdiv (i : Fin 2) : P i ∣ C i U := by
          fin_cases i
          · exact hdiv0
          · exact hdiv1
        have hNoPi (i : Fin 2) : ¬ π ∣ A i (base U).val := by
          fin_cases i
          · exact fun d => hMask (dvd_mul_of_dvd_left d _)
          · exact fun d => hMask (dvd_mul_of_dvd_right d _)
        have hZ : IsMonicOfDegree (base U).val a := ⟨(base U).property.2,(base U).property.1⟩
        have h := compactLow_good_shortgate_full hp hir hZ hm hk hk₀ hH hh s Q e P ρ
          hs hQm hQsq hπQ hNoPi heC he hPw hρ
          (by
            dsimp only
            simp only [hPath]
            exact ⟨fun i => ⟨hdiv i,hsimple i⟩,hColl,hThickness⟩)
          hGap hRoom hOther
        exact h
      have Hsplit := compactLow_mark_pair_split S₀ S₁ (bad U) (· ∣ C 1 U)
        (abs_nonneg (g U)) hG hT (hbound U) hGoodPoint
      rw [hz0,hz1,hx'] at Hsplit
      refine Hsplit.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)) hG)
        ?_) ?_)
      · apply mul_le_mul_of_nonneg_left _ hT
        by_cases h : bad U
        · simp only [h,ite_true,I,mul_one]
          exact mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)
        · simp [h,I]
      · exact mul_le_mul_of_nonneg_left (hVU 1 U) (mul_nonneg hT (hX₀ U))
  have hThickness := compactLow_true_thick_pair_mean hp hk (hs 0) (hQm 0) (hs 1) (hQm 1)
    (hQsq 0) (hQsq 1) (he 0) (he 1) hπ hh₀ hh₁ hlift (hsu 0) (hsu 1) hku hHu (hFit 0) (hFit 1)
  have hColl := compactLow_cross_witness_tail (k := k) (hρpos 0) hir hπ hlift
  change |𝔼 Z : MonicDegK K a, F Z.val * compactLowMaskedValue (ρ 0) (ρ 1) D M
    (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤ _
  rw [hEq F]
  simp_rw [hmean]
  change |𝔼 U : MonicDegK K k, g U *
    (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤ _
  calc
    _ ≤ 𝔼 U : MonicDegK K k, (B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*X U*B 1) :=
      (abs_expect_le _ _).trans (expect_le_expect fun U _ => hPoint U)
    _ ≤ _ := by
      have hU : (univ : Finset (MonicDegK K k)).Nonempty :=
        ⟨⟨Polynomial.X^k,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hU,← mul_expect,← expect_mul]
      have h1 : (𝔼 U : MonicDegK K k, I U) ≤
          ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := hThickness
      have h2 : (𝔼 U : MonicDegK K k, X U) ≤
          ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := hColl
      calc
        _ ≤ B 0*B 1*Cgood +
          T*(B 0*B 1*(((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          T*(((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))*B 1 := by
            exact add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hB 0) (hB 1))) hT))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hT) (hB 1))
        _ = _ := by
          unfold Cgood T
          ring

end
end SuperPolyChar2.Part63

end Part63LowDiagonalFibreAssembly

-- Adapted for this bundle from SuperPolyChar2.Part64LowMarkedMain. See entry for licenses and changes.
section Part64LowMarkedMain
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part39a SuperPolyChar2.Part36b1b SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite61x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite61x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_individual_witness_cap {D M F : K[X]} {ρ : ℕ}
    (hρ : 0 < ρ) (hF : F ≠ 0) :
    compactLowWitnessCount (compactLowWitnessPool ρ D M) F ≤ ((F.natDegree/ρ:ℕ):ℝ) := by
  rw [compactLow_witness_count_card]
  have hsub : (compactLowWitnessPool ρ D M).filter (· ∣ F) ⊆
      (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_simple_of_small_squarefull {F P : K[X]}
    (hF : F ≠ 0) (hPm : P.Monic) (hP : Irreducible P)
    (hd : (sqfullPartK F).natDegree < P.natDegree) : ¬ P^2 ∣ F := by
  intro h2
  have hm := (pow_dvd_iff_multK_le hPm hP.prime hF 2).mp h2
  have hi := (mem_irredSuppK_iff hF).mpr
    ⟨hPm,hP,(dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h2⟩
  have hdiv : P ∣ sqfullPartK F :=
    (dvd_pow_self _ (by omega : multK F P ≠ 0)).trans
      (dvd_prod_of_mem (fun Q => Q^multK F Q) (mem_filter.mpr ⟨hi,hm⟩))
  exact (not_le_of_gt hd) (natDegree_le_of_dvd hdiv (sqfullPartK_monic F).ne_zero)

set_option maxHeartbeats 4000000 in
private theorem compactLow_mark_pair_split {I J : Type*} (S : Finset I) (T : Finset J)
    (bad : Prop) [Decidable bad] (collision : I → Prop) [DecidablePred collision]
    {x A B : ℝ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B) (hxB : x ≤ B)
    (hxA : ∀ p ∈ S, ∀ q ∈ T, ¬ bad → ¬ collision p → x ≤ A) :
    x * S.card * T.card ≤ S.card*T.card*A +
      B*(if bad then (S.card:ℝ)*T.card else 0) +
        B*((S.filter collision).card:ℝ)*T.card := by
  have hcardS : (0:ℝ) ≤ S.card := by positivity
  have hcardT : (0:ℝ) ≤ T.card := by positivity
  have hBT : (0:ℝ) ≤ B*((S.filter collision).card:ℝ)*T.card := by positivity
  by_cases h : bad
  · rw [ite_eq_left h]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hcardS) hcardT
    nlinarith only [h1,hBT,show 0 ≤ (S.card:ℝ)*T.card*A by positivity]
  · rw [ite_eq_right h,mul_zero,add_zero]
    let S₀ := S.filter (fun p => ¬ collision p)
    let S₁ := S.filter collision
    have hcard : (S.card:ℝ) = (S₀.card:ℝ)+S₁.card := by
      exact_mod_cast (card_filter_add_card_filter_not collision (s := S)).symm.trans
        (Nat.add_comm ..)
    have hGood : x * S₀.card * T.card ≤ A*S₀.card*T.card := by
      calc
        _ = ∑ p ∈ S₀, ∑ _q ∈ T,x := by simp [mul_comm,mul_left_comm,mul_assoc]
        _ ≤ ∑ _p ∈ S₀, ∑ _q ∈ T,A := by
          apply sum_le_sum
          intro p hp
          apply sum_le_sum
          intro q hq
          exact hxA p (mem_filter.mp hp).1 q hq h (mem_filter.mp hp).2
        _ = _ := by simp [mul_comm,mul_left_comm,mul_assoc]
    have hcoll := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxB (by positivity : (0:ℝ) ≤ S₁.card)) hcardT
    have hA₀ : (S₀.card:ℝ) ≤ S.card := by exact_mod_cast card_filter_le _ _
    have hA1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hA₀ hcardT) hA
    change x * S.card * T.card ≤ S.card*T.card*A + B*S₁.card*T.card
    calc
      _ = x*S₀.card*T.card+x*S₁.card*T.card := by rw [hcard]; ring
      _ ≤ A*S₀.card*T.card+B*S₁.card*T.card := add_le_add hGood hcoll
      _ ≤ _ := by nlinarith only [hA1]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_short_product_abs {h : K[X]} (H : ℕ) (A : Fin 2 → K[X]) :
    |compactLowShortGate h H (A 0) * ∏ i, (muK (A i):ℝ)| ≤ ((monicDivisorsK h).card:ℝ) := by
  rw [abs_mul,Finset.abs_prod,← mul_one ((monicDivisorsK h).card:ℝ)]
  exact mul_le_mul (compactLow_short_gate_abs H _) (Finset.prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one (A i)))
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_marked_short_main_le {a r k m H u : ℕ} {π h : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π) (hr : 0 < r)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H) (hh : h ≠ 0)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hπ : IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h))
    (hh₀ : IsCoprime ((s 0)^2*Q 0) h) (hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (hρ : Function.Injective ρ)
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+3 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+3 ≤ m) (hOther : ρ 1+6*H+3 ≤ m)
    (hsu : ∀ i, (s i).natDegree ≤ u) (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k) :
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let Δ := compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
    let B i : ℝ := ((((s i).natDegree+(Q i).natDegree+k)/ρ i:ℕ):ℝ)
    |𝔼 Z : MonicDegK K a,
      (compactLowShortGate h H (M*Z.val+e 0) *
        (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ))) *
      compactLowMaskedValue (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤
      ((monicDivisorsK h).card:ℝ) *
        (B 0*B 1*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B 1 * ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))) := by
  intro D M Δ B
  let T : ℝ := (monicDivisorsK h).card
  let A (i : Fin 2) (F : K[X]) := compactLowActualRow (s i) (Q i) (e i) F
  let F (z : K[X]) := compactLowShortGate h H (A 0 z) * ∏ i, (muK (A i z):ℝ)
  let C (i : Fin 2) (U : MonicDegK K k) := longConductor π (s i) (Q i) (e i) U.val
  let S (i : Fin 2) := compactLowWitnessPool (ρ i) D M
  let V (i : Fin 2) (U : MonicDegK K k) := compactLowWitnessCount (S i) (C i U)
  let X (U : MonicDegK K k) := compactLowCrossCount (S 0) (C 0 U) (C 1 U)
  let bad (U : MonicDegK K k) := H < (sqfullPartK (C 0 U)).natDegree ∨ H < (sqfullPartK (C 1 U)).natDegree
  let I (U : MonicDegK K k) : ℝ := if bad U then 1 else 0
  let Cgood : ℝ := T*compactLowCubicRate K (ρ 0) H
  have hT : 0 ≤ T := by positivity
  have hG : 0 ≤ Cgood := by unfold Cgood compactLowCubicRate; positivity
  have hB (i : Fin 2) : 0 ≤ B i := by positivity
  have hρpos (i : Fin 2) : 0 < ρ i := by have h := hGap i; omega
  have hCU (i : Fin 2) (U : MonicDegK K k) :
      C i U ≠ 0 ∧ (C i U).natDegree=(s i).natDegree+(Q i).natDegree+k := by
    fin_cases i
    · have hc := compact_axis_conductor_degree (hs 0) (hQm 0) hp U hk he₀
      exact ⟨hc.monic.ne_zero,hc.natDegree_eq⟩
    · have hc := goldbachLow_even_conductor hp (hs 1) (hQm 1) he₁ hk ht U
      exact ⟨hc.1,hc.2.1⟩
  have hVU (i : Fin 2) (U : MonicDegK K k) : V i U ≤ B i := by
    have hC' := hCU i U
    have hdC : (C i U).natDegree = (s i).natDegree+(Q i).natDegree+k := hC'.2
    unfold V B
    rw [←hdC]
    exact compactLow_individual_witness_cap (hρpos i) hC'.1
  have hVU₀ (i : Fin 2) (U : MonicDegK K k) : 0 ≤ V i U := by
    unfold V
    rw [compactLow_witness_count_card]
    positivity
  have hX₀ (U : MonicDegK K k) : 0 ≤ X U := by
    unfold X
    rw [compactLow_cross_count_card]
    positivity
  have hπQ (i : Fin 2) : ¬ π ∣ Q i := by
    intro hdiv
    have hmul : Q i ∣ D*M*h := by
      fin_cases i
      · exact ⟨D*(s 0)^2*h,by change D*M*h = Q 0*(D*(s 0)^2*h); unfold M; ring⟩
      · exact ⟨(s 1)^2*M*h,by change D*M*h = Q 1*((s 1)^2*M*h); unfold D; ring⟩
    exact hir.not_isUnit (hπ.isUnit_of_dvd (hdiv.trans hmul))
  have heC (i : Fin 2) : IsCoprime ((s i)^2*Q i) (e i) := by
    obtain ⟨hM,hD⟩ := compactLow_lift_offsets_coprime hh₁ hh₀ hlift
    fin_cases i
    · exact hM
    · exact hD
  obtain ⟨base,hBase,hEq⟩ := compactLow_masked_axis_reindex
    (D := D) (M := M) (s₀ := s 0) (Q₀ := Q 0) (e := e 0)
    (s₁ := s 1) (Q₁ := Q 1) (f := e 1) (ρ := ρ 0) (σ := ρ 1) hp hir hr hm hk
  let g (U : MonicDegK K k) := wAvg (fun w : degreeLT K m => F ((base U).val+π*w.val^2))
  have hmean (U : MonicDegK K k) : (𝔼 w : degreeLT K m, F ((base U).val+π*w.val^2)) = g U := by
    rw [expect_eq_sum_div_card,card_univ]
    rfl
  have hbound (U : MonicDegK K k) : |g U| ≤ T := by
    rw [← hmean]
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const (s := (univ : Finset (degreeLT K m))) ⟨0,mem_univ _⟩ T]
    exact expect_le_expect fun w _ =>
      compactLow_short_product_abs H (fun i => A i ((base U).val+π*w.val^2))
  have hPoint (U : MonicDegK K k) :
      |g U * (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤
        B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*(X U)*B 1 := by
    by_cases hMask : π ∣ A 0 (base U).val * A 1 (base U).val
    · rw [ite_eq_left hMask,mul_zero,abs_zero]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hB 0) (hB 1)) hG)
        (mul_nonneg hT (mul_nonneg (mul_nonneg (hB 0) (hB 1)) (by unfold I; split_ifs <;> norm_num))))
        (mul_nonneg (mul_nonneg hT (hX₀ U)) (hB 1))
    · rw [ite_eq_right hMask,abs_mul,abs_of_nonneg (mul_nonneg (hVU₀ 0 U) (hVU₀ 1 U)),← mul_assoc]
      let S₀ := (S 0).filter (· ∣ C 0 U)
      let S₁ := (S 1).filter (· ∣ C 1 U)
      have hz0 : (S₀.card:ℝ) = V 0 U := (compactLow_witness_count_card _ _).symm
      have hz1 : (S₁.card:ℝ) = V 1 U := (compactLow_witness_count_card _ _).symm
      have hx' : ((S₀.filter (· ∣ C 1 U)).card:ℝ) = X U := (compactLow_cross_count_card _ _ _).symm
      have hGoodPoint (P₀ : K[X]) (hp₀ : P₀ ∈ S₀) (P₁ : K[X]) (hp₁ : P₁ ∈ S₁)
          (hTgood : ¬bad U) (hColl : ¬P₀ ∣ C 1 U) : |g U| ≤ Cgood := by
        obtain ⟨hp₀,hdiv0⟩ := mem_filter.mp hp₀
        obtain ⟨hp₁,hdiv1⟩ := mem_filter.mp hp₁
        let P (i : Fin 2) := if i = 0 then P₀ else P₁
        have hPw (i : Fin 2) : P i ∈ S i := by
          fin_cases i
          · exact hp₀
          · exact hp₁
        have hPath (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) (base U).val = C i U := by
          unfold compactLowOdd compactLowActualRow C
          rw [← longConductor_eq_axisD,hBase]
        have hThickness (i : Fin 2) : (sqfullPartK (C i U)).natDegree ≤ H := by
          fin_cases i
          · exact le_of_not_gt (fun h => hTgood (.inl h))
          · exact le_of_not_gt (fun h => hTgood (.inr h))
        have hsimple (i : Fin 2) : ¬ (P i)^2 ∣ C i U := by
          obtain ⟨hpm,hirr,hd,_⟩ := compactLowWitnessPool_spec.mp (hPw i)
          have hdeg : (sqfullPartK (C i U)).natDegree < (P i).natDegree := by
            rw [hd]
            have h0 := hThickness i
            have h1 := hGap i
            omega
          exact compactLow_simple_of_small_squarefull (hCU i U).1 hpm hirr hdeg
        have hdiv (i : Fin 2) : P i ∣ C i U := by
          fin_cases i
          · exact hdiv0
          · exact hdiv1
        have hNoPi (i : Fin 2) : ¬ π ∣ A i (base U).val := by
          fin_cases i
          · exact fun d => hMask (dvd_mul_of_dvd_left d _)
          · exact fun d => hMask (dvd_mul_of_dvd_right d _)
        have hZ : IsMonicOfDegree (base U).val a := ⟨(base U).property.2,(base U).property.1⟩
        have h := goldbachLow_good_shortgate_full hp hir hZ hm hk hk₀ hH hh s Q e P ρ
          hs hQm hQsq hπQ hNoPi heC he₀ he₁ ht hPw hρ
          (by
            dsimp only
            simp only [hPath]
            exact ⟨fun i => ⟨hdiv i,hsimple i⟩,hColl,hThickness⟩)
          hGap hRoom hOther
        exact h
      have Hsplit := compactLow_mark_pair_split S₀ S₁ (bad U) (· ∣ C 1 U)
        (abs_nonneg (g U)) hG hT (hbound U) hGoodPoint
      rw [hz0,hz1,hx'] at Hsplit
      refine Hsplit.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)) hG)
        ?_) ?_)
      · apply mul_le_mul_of_nonneg_left _ hT
        by_cases h : bad U
        · simp only [h,ite_true,I,mul_one]
          exact mul_le_mul (hVU 0 U) (hVU 1 U) (hVU₀ 1 U) (hB 0)
        · simp [h,I]
      · exact mul_le_mul_of_nonneg_left (hVU 1 U) (mul_nonneg hT (hX₀ U))
  obtain ⟨hC₀,hC₁⟩ := compactLow_thick_offset_units (hQsq 0) (hQsq 1) hπ hh₀ hh₁ hlift
  have hThickness : (𝔼 U : MonicDegK K k, I U) ≤
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := by
    calc
      _ ≤ 𝔼 U : MonicDegK K k,
          ((if H < (sqfullPartK (C 0 U)).natDegree then (1:ℝ) else 0) +
           (if H < (sqfullPartK (C 1 U)).natDegree then (1:ℝ) else 0)) := by
        apply expect_le_expect
        intro U _
        unfold I bad
        by_cases h0 : H < (sqfullPartK (C 0 U)).natDegree <;>
          by_cases h1 : H < (sqfullPartK (C 1 U)).natDegree <;> simp [h0,h1]
      _ ≤ _ := by
        rw [expect_add_distrib]
        exact add_le_add (compactLow_thick_row_mean hp (hs 0) (hQm 0) hk he₀ hC₀ (hsu 0) hku hHu (hFit 0))
          (goldbachLow_even_thick_mean hp (hs 1) (hQm 1) hk he₁ ht hC₁ (hsu 1) hku hHu (hFit 1))
  have hColl := compactLow_cross_witness_tail (k := k) (hρpos 0) hir hπ hlift
  change |𝔼 Z : MonicDegK K a, F Z.val * compactLowMaskedValue (ρ 0) (ρ 1) D M
    (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1) π Z| ≤ _
  rw [hEq F]
  simp_rw [hmean]
  change |𝔼 U : MonicDegK K k, g U *
    (if π ∣ A 0 (base U).val * A 1 (base U).val then 0 else V 0 U * V 1 U)| ≤ _
  calc
    _ ≤ 𝔼 U : MonicDegK K k, (B 0*B 1*Cgood + T*(B 0*B 1*I U) + T*X U*B 1) :=
      (abs_expect_le _ _).trans (expect_le_expect fun U _ => hPoint U)
    _ ≤ _ := by
      have hU : (univ : Finset (MonicDegK K k)).Nonempty :=
        ⟨⟨Polynomial.X^k,(monic_X (R:=K)).pow _,by simp⟩,mem_univ _⟩
      simp only [expect_add_distrib,expect_const hU,← mul_expect,← expect_mul]
      have h1 : (𝔼 U : MonicDegK K k, I U) ≤
          ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree) := hThickness
      have h2 : (𝔼 U : MonicDegK K k, X U) ≤
          ((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := hColl
      calc
        _ ≤ B 0*B 1*Cgood +
          T*(B 0*B 1*(((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
            ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          T*(((Δ.natDegree/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))*B 1 := by
            exact add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1 (mul_nonneg (hB 0) (hB 1))) hT))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hT) (hB 1))
        _ = _ := by
          unfold Cgood T
          ring

end
end SuperPolyChar2.Part64

end Part64LowMarkedMain

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalActualAverage. See entry for licenses and changes.
section Part63LowDiagonalActualAverage
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite61x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite61x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem compactLow_expect_axisWitness {I X : Type*}
    (A : Finset I) (S : Finset X) (p : ℝ) (W : I → X → ℝ) (f : X → ℝ) :
    (𝔼 Z ∈ S, f Z * axisWitness A p W Z) =
      (𝔼 π ∈ A, 𝔼 Z ∈ S, f Z*W π Z)/p := by
  simp only [axisWitness, ← mul_div_assoc, mul_expect]
  rw [← expect_div, Finset.expect_comm]

set_option maxHeartbeats 4000000 in
private theorem compactLow_axisWitness_abs_le {I X : Type*}
    (A : Finset I) (hA : A.Nonempty) (p B : ℝ) (hp : 0 ≤ p)
    (W : I → X → ℝ) (Z : X) (hW : ∀ π ∈ A, |W π Z| ≤ B) :
    |axisWitness A p W Z| ≤ B/p := by
  rw [axisWitness,abs_div,abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right
    ((abs_expect_le _ _).trans (by
      rw [← expect_const hA B]
      apply expect_le_expect
      exact hW)) hp

set_option maxHeartbeats 4000000 in
private theorem compactLow_insert_abs_le {I X : Type*}
    (A : Finset I) (S : Finset X) (p : ℝ) (W : I → X → ℝ) (f : X → ℝ) (v : ℝ)
    (hf : ∀ X ∈ S, |f X| ≤ 1)
    (hv : (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) ≤ v) :
    |(𝔼 Z ∈ S, f Z) - (𝔼 Z ∈ S, f Z*axisWitness A p W Z)| ≤ √v := by
  have hv0 : (0:ℝ) ≤ (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) :=
    expect_nonneg fun Z _ => sq_nonneg _
  have hf1 : (𝔼 Z ∈ S, (f Z)^2) ≤ 1 := by
    by_cases hS : S.Nonempty
    · rw [← expect_const hS (1:ℝ)]
      apply expect_le_expect
      intro Z hz
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf Z hz) _
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have h0 := (axisWitness_insert_sq_le A S p W f).trans
    ((mul_le_mul_of_nonneg_right hf1 hv0).trans ((one_mul _).le.trans hv))
  have h := Real.sqrt_le_sqrt h0
  rw [Real.sqrt_sq_eq_abs] at h
  rwa [abs_sub_comm]

set_option maxHeartbeats 4000000 in
theorem compactLow_cross_det_degree {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (he : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e+h) :
    2*(compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f).natDegree ≤
      π.natDegree+Q₀.natDegree+Q₁.natDegree+h.natDegree := by
  have hl : s₁^2*Q₁*e + s₀^2*Q₀*f = h := by
    rw [he,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hsq : (compactLowCrossDet π s₀ Q₀ e s₁ Q₁ f)^2 =
      derivative (π*(Q₀*Q₁*h)) := lowConductor_det_sq π hl
  rw [←natDegree_pow,hsq]
  have h0 := natDegree_derivative_le (p := π*(Q₀*Q₁*h))
  have h1 : (π*(Q₀*Q₁*h)).natDegree ≤ π.natDegree+(Q₀*Q₁*h).natDegree := natDegree_mul_le
  have h2 : (Q₀*Q₁*h).natDegree ≤ (Q₀*Q₁).natDegree+h.natDegree := natDegree_mul_le
  have h3 : (Q₀*Q₁).natDegree ≤ Q₀.natDegree+Q₁.natDegree := natDegree_mul_le
  omega

set_option maxHeartbeats 4000000 in
theorem compactLow_actual_average :
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n a r k m u : ℕ} {h : K[X]} (_hn : 2000 ≤ n) (_hh : h ≠ 0)
    (_hdeg : h.natDegree ≤ n) (_ha : n/1000 ≤ a) (_hk₀ : 1 ≤ k)
    (_hr : 0 < r) (_hra : r ≤ a) (_hm : r+2*m=a+1) (_hk : r+a=2*k+1)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (_hs : ∀ i, (s i).Monic) (_hQm : ∀ i, (Q i).Monic) (_hQsq : ∀ i, Squarefree (Q i))
    (_he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (_hh₀ : IsCoprime ((s 0)^2*Q 0) h) (_hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (_hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (_hρ : Function.Injective ρ)
    (_hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*(n/1000)+2 ≤ ρ i)
    (_hRoom : 2*ρ 0+5*(n/1000)+2 ≤ m) (_hOther : ρ 1+6*(n/1000)+2 ≤ m)
    (_hρFit : ρ 0+ρ 1 ≤ m)
    (_hsu : ∀ i, (s i).natDegree ≤ u) (_hku : 3*u ≤ k) (_hHu : 3*u ≤ n/1000)
    (_hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k)
    (Axes : Finset K[X]) (_hAxes : Axes.Nonempty)
    (_hAxis : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧
      IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h))
    (_hC : compactLowWitnessDensity (ρ 0) ((s 1)^2*Q 1) ((s 0)^2*Q 0) *
      compactLowWitnessDensity (ρ 1) ((s 1)^2*Q 1) ((s 0)^2*Q 0) ≠ 0),
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let C := compactLowWitnessDensity (ρ 0) D M * compactLowWitnessDensity (ρ 1) D M
    let B := compactLowWitnessCap k (ρ 0) (ρ 1) (s 0) (Q 0) (s 1) (Q 1)
    let B₁ := ((((s 1).natDegree+(Q 1).natDegree+k)/ρ 1:ℕ):ℝ)
    let H := n/1000
    let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
    |𝔼 Z : MonicDegK K a, if IsCoprime h (D*(M*Z.val+e 0)) then
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)) else 0| ≤
      √(2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)) +
      Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) +
      ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))/C := by
  obtain ⟨Cq,hCq,hgate⟩ := compactLow_weighted_gate_floor (K := K)
  refine ⟨Cq,hCq,?_⟩
  intro n a r k m u h hn hh hdeg ha hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he hh₀ hh₁
    hlift hρ hGap hRoom hOther hρFit hsu hku hHu hFit Axes hAxes hAxis hC D M C B B₁ H L
  let A (Z : K[X]) := M*Z+e 0
  let IsU (Z : MonicDegK K a) := IsCoprime h (D*A Z.val)
  let μ (Z : MonicDegK K a) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)
  let F (Z : MonicDegK K a) := if IsU Z then μ Z else 0
  let G (Z : MonicDegK K a) := compactLowShortGate h H (A Z.val)*μ Z
  let W := compactLowMaskedValue (a := a) (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
  let Y := axisWitness Axes C W
  let Rv := 2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)
  let Rg := Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ))
  let Rt := ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))
  change |𝔼 Z, F Z| ≤ √Rv+Rg+Rt/C
  have hHr : 1 ≤ H := by unfold H; omega
  have hρr (i : Fin 2) : r ≤ ρ i := by have h := hGap i; omega
  have hρpos (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hC0 : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hB0 : 0 ≤ B := by unfold B compactLowWitnessCap; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hμ (Z : MonicDegK K a) : |μ Z| ≤ 1 := by
    unfold μ
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast abs_muK_le_one (compactLowActualRow (s i) (Q i) (e i) Z.val))
  have hW (π : K[X]) (hp : π ∈ Axes) (Z : MonicDegK K a) : |W π Z| ≤ B := by
    unfold W compactLowMaskedValue
    split_ifs
    · rw [abs_zero]
      exact hB0
    · exact compactLow_conductor_witness_bound (hAxis π hp).1 hk (hρpos 0) (hρpos 1)
        (hs 0) (hQm 0) (hs 1) (hQm 1) (he 0) (he 1) Z
  have hnd {π : K[X]} (hp : π ∈ Axes) : ¬π ∣ D*M :=
    fun h => (hAxis π hp).2.1.not_isUnit ((hAxis π hp).2.2.isUnit_of_dvd (dvd_mul_of_dvd_left h _))
  have hV : (𝔼 Z : MonicDegK K a,(Y Z-1)^2) ≤ Rv :=
    compactLow_actual_masked_variance Axes hAxes
      (fun π hp => ⟨(hAxis π hp).1,(hAxis π hp).2.1,hnd hp⟩)
      hr hra hm hk (hρr 0) (hρr 1) (fun hz => (by decide : (0:Fin 2) ≠ 1) (hρ hz))
      hρFit (hs 0) (hQm 0) (hs 1) (hQm 1) rfl rfl (he 0) (he 1) hC
  have hVar := compactLow_insert_abs_le Axes (univ : Finset (MonicDegK K a)) C W F Rv
    (fun Z _ => by unfold F; split_ifs <;> simp [hμ Z]) hV
  have hG : |(𝔼 Z : MonicDegK K a, F Z*Y Z) - (𝔼 Z : MonicDegK K a, G Z*Y Z)| ≤ Rg := by
    have hw (Z : MonicDegK K a) : |μ Z*Y Z| ≤ B/C := by
      rw [abs_mul]
      exact (mul_le_mul (hμ Z) (compactLow_axisWitness_abs_le Axes hAxes C B hC0 W Z
        (fun π hp => hW π hp Z)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hhg := hgate (b := e 0) hn hh hdeg hh₁.symm hh₀ ha (fun Z => μ Z*Y Z) (B/C)
      (div_nonneg hB0 hC0) hw
    rw [← expect_sub_distrib, compactLow_full_expect, abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (qK K:ℝ)^a by positivity)]
    have hSum : (∑ Z : MonicDegK K a, (F Z*Y Z-G Z*Y Z)) =
        ∑ Z : MonicDegK K a,
          ((if IsCoprime h (D*(M*Z.val+e 0)) then μ Z*Y Z else 0)-
            compactLowShortGate h H (M*Z.val+e 0)*(μ Z*Y Z)) := by
      apply sum_congr rfl
      intro Z _
      simp only [F,G,IsU,A,ite_mul,zero_mul,mul_assoc]
    rwa [hSum]
  have hRT : |𝔼 Z : MonicDegK K a, G Z*Y Z| ≤ Rt/C := by
    rw [compactLow_expect_axisWitness,abs_div,abs_of_nonneg hC0]
    apply div_le_div_of_nonneg_right _ hC0
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const hAxes Rt]
    apply expect_le_expect
    intro π hp
    obtain ⟨hmπ,hir,hπ⟩ := hAxis π hp
    have h0 := compactLow_marked_short_main_le hmπ hir hr hm hk hk₀ hHr hh
      s Q e ρ hs hQm hQsq he hπ hh₀ hh₁ hlift
      hρ hGap hRoom hOther hsu hku hHu hFit
    have hΔ := compactLow_cross_det_degree (π := π) hlift
    have hdl : (compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)).natDegree ≤ L := by
      unfold L
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_comm,←hmπ.natDegree_eq]
      exact hΔ
    refine h0.trans ?_
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_div_right hdl) hB₁) (by positivity))
  let x := 𝔼 Z : MonicDegK K a, F Z
  let y := 𝔼 Z : MonicDegK K a, F Z*Y Z
  let z := 𝔼 Z : MonicDegK K a, G Z*Y Z
  change |x| ≤ _
  calc
    _ = |(x-y)+(y-z)+z| := by ring_nf
    _ ≤ |x-y|+|y-z|+|z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hVar hG) hRT

end
end SuperPolyChar2.Part63

end Part63LowDiagonalActualAverage

-- Adapted for this bundle from SuperPolyChar2.Part64LowAverageStatement. See entry for licenses and changes.
section Part64LowAverageStatement
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
noncomputable local instance localFinite61x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite61x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def GoldbachLowActualAverageStatement (K : Type*) [Field K] [Fintype K] : Prop :=
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n a r k m u : ℕ} {h : K[X]} (_hn : 2000 ≤ n) (_hh : h ≠ 0)
    (_hdeg : h.natDegree ≤ n) (_ha : n/1000 ≤ a) (_hk₀ : 1 ≤ k)
    (_hr : 0 < r) (_hra : r ≤ a) (_hm : r+2*m=a+1) (_hk : r+a=2*k+1)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (_hs : ∀ i, (s i).Monic) (_hQm : ∀ i, (Q i).Monic) (_hQsq : ∀ i, Squarefree (Q i))
    (_he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (_he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (_hh₀ : IsCoprime ((s 0)^2*Q 0) h) (_hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (_hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (_hρ : Function.Injective ρ)
    (_hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*(n/1000)+3 ≤ ρ i)
    (_hRoom : 2*ρ 0+5*(n/1000)+3 ≤ m) (_hOther : ρ 1+6*(n/1000)+3 ≤ m)
    (_hρFit : ρ 0+ρ 1 ≤ m)
    (_hsu : ∀ i, (s i).natDegree ≤ u) (_hku : 3*u ≤ k) (_hHu : 3*u ≤ n/1000)
    (_hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k)
    (Axes : Finset K[X]) (_hAxes : Axes.Nonempty)
    (_hAxis : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧
      IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h) ∧
      coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (_hC : compactLowWitnessDensity (ρ 0) ((s 1)^2*Q 1) ((s 0)^2*Q 0) *
      compactLowWitnessDensity (ρ 1) ((s 1)^2*Q 1) ((s 0)^2*Q 0) ≠ 0),
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let C := compactLowWitnessDensity (ρ 0) D M * compactLowWitnessDensity (ρ 1) D M
    let B := compactLowWitnessCap k (ρ 0) (ρ 1) (s 0) (Q 0) (s 1) (Q 1)
    let B₁ := ((((s 1).natDegree+(Q 1).natDegree+k)/ρ 1:ℕ):ℝ)
    let H := n/1000
    let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
    |𝔼 Z : MonicDegK K a, if IsCoprime h (D*(M*Z.val+e 0)) then
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)) else 0| ≤
      √(2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)) +
      Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) +
      ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))/C

end
end SuperPolyChar2.Part64

end Part64LowAverageStatement

-- Adapted for this bundle from SuperPolyChar2.Part64LowActualAverage. See entry for licenses and changes.
section Part64LowActualAverage
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite61x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite61x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compactLow_axisWitness_abs_le {I X : Type*}
    (A : Finset I) (hA : A.Nonempty) (p B : ℝ) (hp : 0 ≤ p)
    (W : I → X → ℝ) (Z : X) (hW : ∀ π ∈ A, |W π Z| ≤ B) :
    |axisWitness A p W Z| ≤ B/p := by
  rw [axisWitness,abs_div,abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right
    ((abs_expect_le _ _).trans (by
      rw [← expect_const hA B]
      apply expect_le_expect
      exact hW)) hp

set_option maxHeartbeats 4000000 in
private theorem compactLow_insert_abs_le {I X : Type*}
    (A : Finset I) (S : Finset X) (p : ℝ) (W : I → X → ℝ) (f : X → ℝ) (v : ℝ)
    (hf : ∀ X ∈ S, |f X| ≤ 1)
    (hv : (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) ≤ v) :
    |(𝔼 Z ∈ S, f Z) - (𝔼 Z ∈ S, f Z*axisWitness A p W Z)| ≤ √v := by
  have hv0 : (0:ℝ) ≤ (𝔼 Z ∈ S, (axisWitness A p W Z-1)^2) :=
    expect_nonneg fun Z _ => sq_nonneg _
  have hf1 : (𝔼 Z ∈ S, (f Z)^2) ≤ 1 := by
    by_cases hS : S.Nonempty
    · rw [← expect_const hS (1:ℝ)]
      apply expect_le_expect
      intro Z hz
      rw [← sq_abs,← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf Z hz) _
    · simp [not_nonempty_iff_eq_empty.mp hS]
  have h0 := (axisWitness_insert_sq_le A S p W f).trans
    ((mul_le_mul_of_nonneg_right hf1 hv0).trans ((one_mul _).le.trans hv))
  have h := Real.sqrt_le_sqrt h0
  rw [Real.sqrt_sq_eq_abs] at h
  rwa [abs_sub_comm]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_average : GoldbachLowActualAverageStatement K := by
  unfold GoldbachLowActualAverageStatement
  obtain ⟨Cq,hCq,hgate⟩ := compactLow_weighted_gate_floor (K := K)
  refine ⟨Cq,hCq,?_⟩
  intro n a r k m u h hn hh hdeg ha hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he₀ he₁ hh₀ hh₁
    hlift hρ hGap hRoom hOther hρFit hsu hku hHu hFit Axes hAxes hAxis hC D M C B B₁ H L
  let A (Z : K[X]) := M*Z+e 0
  let IsU (Z : MonicDegK K a) := IsCoprime h (D*A Z.val)
  let μ (Z : MonicDegK K a) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)
  let F (Z : MonicDegK K a) := if IsU Z then μ Z else 0
  let G (Z : MonicDegK K a) := compactLowShortGate h H (A Z.val)*μ Z
  let W := compactLowMaskedValue (a := a) (ρ 0) (ρ 1) D M (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)
  let Y := axisWitness Axes C W
  let Rv := 2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)
  let Rg := Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ))
  let Rt := ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))
  change |𝔼 Z, F Z| ≤ √Rv+Rg+Rt/C
  have hHr : 1 ≤ H := by unfold H; omega
  have hρr (i : Fin 2) : r ≤ ρ i := by have h := hGap i; omega
  have hρpos (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hC0 : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hB0 : 0 ≤ B := by unfold B compactLowWitnessCap; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hμ (Z : MonicDegK K a) : |μ Z| ≤ 1 := by
    unfold μ
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast abs_muK_le_one (compactLowActualRow (s i) (Q i) (e i) Z.val))
  have hW (π : K[X]) (hp : π ∈ Axes) (Z : MonicDegK K a) : |W π Z| ≤ B := by
    unfold W compactLowMaskedValue
    split_ifs
    · rw [abs_zero]
      exact hB0
    · exact goldbachLow_two_conductor_raw_cap (hAxis π hp).1 (hAxis π hp).2.2.2 hk
        (hρpos 0) (hρpos 1) (hs 0) (hQm 0) (hs 1) (hQm 1) he₀ he₁ Z
  have hnd {π : K[X]} (hp : π ∈ Axes) : ¬π ∣ D*M :=
    fun h => (hAxis π hp).2.1.not_isUnit ((hAxis π hp).2.2.1.isUnit_of_dvd (dvd_mul_of_dvd_left h _))
  have hV : (𝔼 Z : MonicDegK K a,(Y Z-1)^2) ≤ Rv :=
    goldbachLow_actual_masked_variance Axes hAxes
      (fun π hp => ⟨(hAxis π hp).1,(hAxis π hp).2.1,hnd hp,(hAxis π hp).2.2.2⟩)
      hr hra hm hk (hρr 0) (hρr 1) (fun hz => (by decide : (0:Fin 2) ≠ 1) (hρ hz))
      hρFit (hs 0) (hQm 0) (hs 1) (hQm 1) rfl rfl he₀ he₁ hC
  have hVar := compactLow_insert_abs_le Axes (univ : Finset (MonicDegK K a)) C W F Rv
    (fun Z _ => by unfold F; split_ifs <;> simp [hμ Z]) hV
  have hG : |(𝔼 Z : MonicDegK K a, F Z*Y Z) - (𝔼 Z : MonicDegK K a, G Z*Y Z)| ≤ Rg := by
    have hw (Z : MonicDegK K a) : |μ Z*Y Z| ≤ B/C := by
      rw [abs_mul]
      exact (mul_le_mul (hμ Z) (compactLow_axisWitness_abs_le Axes hAxes C B hC0 W Z
        (fun π hp => hW π hp Z)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hhg := hgate (b := e 0) hn hh hdeg hh₁.symm hh₀ ha (fun Z => μ Z*Y Z) (B/C)
      (div_nonneg hB0 hC0) hw
    rw [← expect_sub_distrib, compactLow_full_expect, abs_div,
      abs_of_nonneg (show (0:ℝ) ≤ (qK K:ℝ)^a by positivity)]
    have hSum : (∑ Z : MonicDegK K a, (F Z*Y Z-G Z*Y Z)) =
        ∑ Z : MonicDegK K a,
          ((if IsCoprime h (D*(M*Z.val+e 0)) then μ Z*Y Z else 0)-
            compactLowShortGate h H (M*Z.val+e 0)*(μ Z*Y Z)) := by
      apply sum_congr rfl
      intro Z _
      simp only [F,G,IsU,A,ite_mul,zero_mul,mul_assoc]
    rwa [hSum]
  have hRT : |𝔼 Z : MonicDegK K a, G Z*Y Z| ≤ Rt/C := by
    rw [compactLow_expect_axisWitness,abs_div,abs_of_nonneg hC0]
    apply div_le_div_of_nonneg_right _ hC0
    refine (abs_expect_le _ _).trans ?_
    rw [← expect_const hAxes Rt]
    apply expect_le_expect
    intro π hp
    obtain ⟨hmπ,hir,hπ,ht⟩ := hAxis π hp
    have h0 := goldbachLow_marked_short_main_le hmπ hir hr hm hk hk₀ hHr hh
      s Q e ρ hs hQm hQsq he₀ he₁ ht hπ hh₀ hh₁ hlift
      hρ hGap hRoom hOther hsu hku hHu hFit
    have hΔ := compactLow_cross_det_degree (π := π) hlift
    have hdl : (compactLowCrossDet π (s 0) (Q 0) (e 0) (s 1) (Q 1) (e 1)).natDegree ≤ L := by
      unfold L
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_comm,←hmπ.natDegree_eq]
      exact hΔ
    refine h0.trans ?_
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_div_right hdl) hB₁) (by positivity))
  let x := 𝔼 Z : MonicDegK K a, F Z
  let y := 𝔼 Z : MonicDegK K a, F Z*Y Z
  let z := 𝔼 Z : MonicDegK K a, G Z*Y Z
  change |x| ≤ _
  calc
    _ = |(x-y)+(y-z)+z| := by ring_nf
    _ ≤ |x-y|+|y-z|+|z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hVar hG) hRT

end
end SuperPolyChar2.Part64

end Part64LowActualAverage

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalEnd. See entry for licenses and changes.
section Part63LowDiagonalEnd
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite61x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compactLow_pos_pow (j : ℕ) : 0 < (qK K:ℝ)^j :=
  pow_pos (qK_cast_pos (K := K)) _

set_option maxHeartbeats 4000000 in
private theorem compactLow_pow_mono {j l : ℕ} (h : j ≤ l) :
    (qK K:ℝ)^j ≤ (qK K:ℝ)^l :=
  pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (qK_cast_ge_two (K:=K))) h

set_option maxHeartbeats 4000000 in
private theorem compactLow_cubic_mono {j j' H : ℕ} (h : j ≤ j') :
    compactLowCubicRate K j' H ≤ compactLowCubicRate K j H := by
  unfold compactLowCubicRate
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (compactLow_pos_pow j))
    (Real.sqrt_le_sqrt (compactLow_pow_mono h))) le_rfl

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_density_le_one (j : ℕ) (D M : K[X]) :
    compactLowWitnessDensity j D M ≤ 1 := by
  have hS : compactLowWitnessPool j D M ⊆ monicIrredFinsetK K j :=
    fun _ hp => (mem_lowDiagonalWitnessSet.mp hp).1
  have hC : (monicIrredFinsetK K j).card ≤ qK K^j := by
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ,card_monicDegK]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  rw [compactLowWitnessDensity, div_le_one (pow_pos hq _)]
  exact_mod_cast (card_le_card hS).trans hC

set_option maxHeartbeats 4000000 in
def compactLowError (n r : ℕ) (Cq : ℝ) (h : K[X]) : ℝ :=
  let N := (n:ℝ)+1
  √(65536*N^8*((r:ℝ)+1)/(qK K:ℝ)^r) +
    Cq*(64*N^4)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) +
    ((monicDivisorsK h).card:ℝ)*(64*N^4)*
      (compactLowCubicRate K (n/10) (n/1000)+
        ((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000)+
        1/(qK K:ℝ)^(n/10))

set_option maxHeartbeats 4000000 in
theorem compactLow_cell_explicit :
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n i j r b : ℕ} {h : K[X]},
      20000 ≤ n → 100*i ≤ 11*n → 100*j ≤ 11*n → 0 < r → 500*r ≤ n →
      12000*b ≤ n → (n-i-j+r) % 2=1 → 8*n ≤ qK K^r →
      h ≠ 0 → h.degree < (n:WithBot ℕ) →
      |moveCofactorCell n h i j|/(qK K:ℝ)^n ≤
        compactLowError n r Cq h + ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  obtain ⟨Cq,hCq,hAvg⟩ := compactLow_actual_average (K := K)
  refine ⟨Cq,hCq,?_⟩
  intro n i j r b h hn hi hj hr hrn hb hParity hBig hh hdeg
  let a := n-i-j
  let k := (a+r)/2
  let m := (a+1-r)/2
  let H := n/1000
  let u := H/3
  let ρ (i : Fin 2) := if i=0 then 12*n/100 else 13*n/100
  let N : ℝ := (n:ℝ)+1
  have hN : 1 ≤ N := by unfold N; linarith [show (0:ℝ) ≤ n by positivity]
  have hN' : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨ha,haH,hk₀,hH₀,hra,hm,hk,hiGap,hjGap,hroom,hother,hρfit,hρlt,hρn,hkn,_,hρ₀n,hku,hHu,hiFit,hjFit,hub⟩ :=
    compactLow_geometry hn hi hj hr hrn hParity
  have hij : i+j ≤ n := by clear * - hi hj; omega
  have hi' : i ≤ n := by clear * - hi; omega
  have hj' : j ≤ n := by clear * - hj; omega
  have hk' : k ≤ n := by unfold k a; clear * - hrn; omega
  have hdeg' : h.natDegree ≤ n := by
    rw [degree_eq_natDegree hh] at hdeg
    exact_mod_cast (le_of_lt hdeg)
  have hb' : b ≤ n/12000 := by clear * - hb; omega
  have hρinj : Function.Injective ρ := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · rfl
    · exact (hρlt.ne hst).elim
    · exact (hρlt.ne' hst).elim
    · rfl
  have hρr (i : Fin 2) : r ≤ ρ i := by
    fin_cases i
    · change r ≤ 12*n/100
      clear * - hjGap
      omega
    · change r ≤ 13*n/100
      clear * - hiGap
      omega
  have hρ1 (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hρle (i : Fin 2) : ρ i ≤ n := by
    fin_cases i
    · change 12*n/100 ≤ n
      exact hρlt.le.trans hρn
    · exact hρn
  have hQN (t : ℕ) : 0 < (qK K:ℝ)^t := compactLow_pos_pow _
  apply compactLow_cell_remove_outer_square (b := b) hij hdeg (compactLowError n r Cq h) (by
    unfold compactLowError compactLowCubicRate
    positivity)
  intro D M hDM hDMh hDsmall hMsmall
  obtain ⟨Q₀,s₀,hQm₀,hQsq₀,hs₀,hMdecomp⟩ := Part36b2a.exists_monic_sqfree_core_mul_sq M.property.1
  obtain ⟨Q₁,s₁,hQm₁,hQsq₁,hs₁,hDdecomp⟩ := Part36b2a.exists_monic_sqfree_core_mul_sq D.property.1
  have hMfac : M.val = s₀^2*Q₀ := hMdecomp.trans (mul_comm ..)
  have hDfac : D.val = s₁^2*Q₁ := hDdecomp.trans (mul_comm ..)
  have hDeg₀ : 2*s₀.natDegree+Q₀.natDegree=j := by
    rw [← natDegree_pow,←(hs₀.pow 2).natDegree_mul hQm₀,←hMfac]
    exact M.property.2
  have hDeg₁ : 2*s₁.natDegree+Q₁.natDegree=i := by
    rw [← natDegree_pow,←(hs₁.pow 2).natDegree_mul hQm₁,←hDfac]
    exact D.property.2
  have hs₀b : s₀.natDegree ≤ b := le_of_not_gt (fun h =>
    hMsmall ⟨s₀,hs₀,h,⟨Q₀,hMfac⟩⟩)
  have hs₁b : s₁.natDegree ≤ b := le_of_not_gt (fun h =>
    hDsmall ⟨s₁,hs₁,h,⟨Q₁,hDfac⟩⟩)
  obtain ⟨e₀,e₁,hlift,he₀,he₁,hMap⟩ := compactLow_CRT_lift (a := a)
    D.property.1 M.property.1 hDM (by rw [D.property.2,M.property.2]; simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ha) hdeg
  let s (t : Fin 2) := if t=0 then s₀ else s₁
  let Q (t : Fin 2) := if t=0 then Q₀ else Q₁
  let e (t : Fin 2) := if t=0 then e₀ else e₁
  have facM : M.val = (s 0)^2*Q 0 := hMfac
  have facD : D.val = (s 1)^2*Q 1 := hDfac
  have hDcop : IsCoprime D.val h := hDMh.of_isCoprime_of_dvd_left (dvd_mul_right ..)
  have hMcop : IsCoprime M.val h := hDMh.of_isCoprime_of_dvd_left (dvd_mul_left ..)
  have hsize : 4*(D.val*M.val*h).natDegree ≤ qK K^r := by
    have hdm := D.property.1.natDegree_mul M.property.1
    rw [D.property.2,M.property.2] at hdm
    have hh0 := natDegree_mul_le (p := D.val*M.val) (q := h)
    rw [hdm] at hh0
    clear * - hh0 hBig hij hdeg'
    omega
  obtain ⟨Axes,hAxes,hCard,hAxis⟩ := compactLow_axes_card_lower D.property.1 M.property.1 hh hr hsize
  have hPsize : 4*(D.val*M.val).natDegree ≤ qK K^r := by
    exact (Nat.mul_le_mul_left 4 (natDegree_le_of_dvd (dvd_mul_right ..)
      (mul_ne_zero (D.property.1.mul M.property.1).ne_zero hh))).trans hsize
  let p (t : Fin 2) := compactLowWitnessDensity (ρ t) D.val M.val
  let C := p 0*p 1
  have hP (t : Fin 2) : 1 ≤ (4*(ρ t:ℝ))*p t :=
    compactLow_witness_density_lower (D.property.1.mul M.property.1).ne_zero (hρ1 t)
      (hPsize.trans (pow_le_pow_right₀ ((by decide : 1≤2).trans (two_le_qK (K:=K))) (hρr t)))
  have hp0 (t : Fin 2) : 0 ≤ p t := by unfold p compactLowWitnessDensity; positivity
  have hp (t : Fin 2) : 0 < p t := by
    by_contra! hneg
    have h0 : p t = 0 := le_antisymm hneg (hp0 t)
    have ht := hP t
    rw [h0,mul_zero] at ht
    norm_num at ht
  have hCup : C ≤ 1 := by
    exact (mul_le_mul (compactLow_density_le_one (ρ 0) D.val M.val)
      (compactLow_density_le_one (ρ 1) D.val M.val) (hp0 1) zero_le_one).trans_eq (one_mul _)
  have hC : 0 < C := mul_pos (hp 0) (hp 1)
  have hInv (t : Fin 2) : 1/p t ≤ 4*N := by
    apply (div_le_iff₀ (hp t)).2
    apply (hP t).trans
    apply mul_le_mul_of_nonneg_right _ (hp0 t)
    have hn' : (ρ t:ℝ) ≤ n := by exact_mod_cast hρle t
    unfold N
    linarith
  have hCinv : 1/C ≤ 16*N^2 := by
    calc
      _ = (1/p 0)*(1/p 1) := by unfold C; field_simp [(hp 0).ne',(hp 1).ne']
      _ ≤ (4*N)*(4*N) := mul_le_mul (hInv 0) (hInv 1) (div_nonneg zero_le_one (hp 1).le) (by positivity)
      _ = _ := by ring
  have hA0 : (0:ℝ) < Axes.card := by exact_mod_cast card_pos.mpr hAxes
  have hAr : 1/(Axes.card:ℝ) ≤ 4*(r:ℝ)/(qK K:ℝ)^r := by
    apply (div_le_div_iff₀ hA0 (hQN r)).2
    rw [one_mul,mul_assoc]
    exact_mod_cast hCard
  have hs (t : Fin 2) : (s t).Monic := by fin_cases t; exact hs₀; exact hs₁
  have hQm (t : Fin 2) : (Q t).Monic := by fin_cases t; exact hQm₀; exact hQm₁
  have hQsq (t : Fin 2) : Squarefree (Q t) := by fin_cases t; exact hQsq₀; exact hQsq₁
  have he (t : Fin 2) : (e t).degree < ((2*(s t).natDegree+(Q t).natDegree+a:ℕ):WithBot ℕ) := by
    fin_cases t
    · change e₀.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ)
      rwa [hDeg₀,←M.property.2]
    · change e₁.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ)
      rwa [hDeg₁,←D.property.2]
  have hGap (t : Fin 2) : 2*(s t).natDegree+(Q t).natDegree+r+6*H+2 ≤ ρ t := by
    fin_cases t
    · change 2*s₀.natDegree+Q₀.natDegree+r+6*H+2 ≤ 12*n/100
      rwa [hDeg₀]
    · change 2*s₁.natDegree+Q₁.natDegree+r+6*H+2 ≤ 13*n/100
      rwa [hDeg₁]
  have hsb (t : Fin 2) : (s t).natDegree ≤ b := by fin_cases t; exact hs₀b; exact hs₁b
  have ub : b ≤ u := by
    have ht : n/5000 ≤ u-n/12000 := hub
    clear * - hn ht hb'
    omega
  have hsu (t : Fin 2) : (s t).natDegree ≤ u := (hsb t).trans ub
  have hFit (t : Fin 2) : (s t).natDegree+(Q t).natDegree+2*u ≤ k := by
    fin_cases t
    · change s₀.natDegree+Q₀.natDegree+2*u ≤ k
      have ht : j+2*u≤ k := hjFit
      clear * - hDeg₀ ht
      omega
    · change s₁.natDegree+Q₁.natDegree+2*u ≤ k
      have ht : i+2*u≤ k := hiFit
      clear * - hDeg₁ ht
      omega
  let B' (t : Fin 2) : ℝ := ((((s t).natDegree+(Q t).natDegree+k)/ρ t:ℕ):ℝ)
  let B := B' 0*B' 1
  have hB'₀ (t : Fin 2) : 0 ≤ B' t := by unfold B'; positivity
  have hB' (t : Fin 2) : B' t ≤ 2*N := by
    have ht : (s t).natDegree+(Q t).natDegree ≤ n := by
      fin_cases t
      · change s₀.natDegree+Q₀.natDegree ≤ n
        clear * - hDeg₀ hj'
        omega
      · change s₁.natDegree+Q₁.natDegree ≤ n
        clear * - hDeg₁ hi'
        omega
    have hdiv : (((s t).natDegree+(Q t).natDegree+k)/ρ t:ℕ) ≤ 2*n :=
      (Nat.div_le_self ..).trans (by simpa only [two_mul] using Nat.add_le_add ht hk')
    have hreal : B' t ≤ 2*(n:ℝ) := by unfold B'; exact_mod_cast hdiv
    unfold N
    linarith
  have hB0 : 0 ≤ B := mul_nonneg (hB'₀ 0) (hB'₀ 1)
  have hB : B ≤ 4*N^2 := (mul_le_mul (hB' 0) (hB' 1) (hB'₀ 1) (by positivity)).trans_eq (by ring)
  let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
  have hL : L ≤ 2*n := by
    unfold L
    change (r+Q₀.natDegree+Q₁.natDegree+h.natDegree)/2 ≤ 2*n
    clear * - hDeg₀ hDeg₁ hdeg' hij hrn
    omega
  have hL' : ((L/ρ 0:ℕ):ℝ) ≤ 2*N := by
    have hdiv : L/ρ 0 ≤ 2*n := (Nat.div_le_self ..).trans hL
    have hz : ((L/ρ 0:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hdiv
    unfold N
    linarith
  have hLow : n/10 ≤ min k (ρ 0) := le_min
    ((show n/10 ≤ n/3 by clear * - n; omega).trans hkn) hρ₀n
  have hCross : ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) ≤ 2*N*(1/(qK K:ℝ)^(n/10)) := by
    refine (div_le_div_of_nonneg_right hL' (hQN _).le).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) (hQN _) (compactLow_pow_mono hLow)).trans_eq (by ring)
  have hThick (t : Fin 2) :
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s t).natDegree) ≤ ((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000) := by
    have ht : n/5000 ≤ u-(s t).natDegree := by
      exact hub.trans (Nat.sub_le_sub_left ((hsb t).trans hb') _)
    have hK : ((k+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ hk')
    exact (div_le_div_of_nonneg_right hK (hQN _).le).trans
      (div_le_div_of_nonneg_left (by positivity) (hQN _) (compactLow_pow_mono ht))
  let Y (Z : MonicDegK K a) := if IsCoprime h (D.val*(M.val*Z.val+e₀)) then
      (muK (M.val*Z.val+e₀):ℝ)*(muK (D.val*Z.val+e₁):ℝ) else 0
  have hCorr := hAvg (n:=n) (a:=a) (r:=r) (k:=k) (m:=m) (u:=u) (h:=h)
    ((by decide : 2000≤20000).trans hn) hh hdeg' haH hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he
    (by rw [←facM]; exact hMcop) (by rw [←facD]; exact hDcop)
    (by rw [←facM,←facD]; exact hlift) hρinj hGap hroom hother hρfit hsu hku hHu hFit Axes hAxes
    (fun P hP => by rw [←facM,←facD]; exact hAxis P hP)
    (by rw [←facM,←facD]; exact hC.ne')
  dsimp only at hCorr
  simp only [compactLowActualRow,Fin.prod_univ_two,←facM,←facD] at hCorr
  change |𝔼 Z : MonicDegK K a, Y Z| ≤ _ at hCorr
  have hCorr' : |𝔼 Z : MonicDegK K a, Y Z| ≤ compactLowError n r Cq h := by
    refine hCorr.trans ?_
    unfold compactLowError
    refine add_le_add (add_le_add (Real.sqrt_le_sqrt ?_) ?_) ?_
    · exact compactLow_scalar_variance hN hB0 hB hC hCup hCinv hA0 (hQN r) (by positivity) hAr
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (compactLow_scalar_gate hB0 hB hC hCinv) hCq.le) (by positivity)
    · let E (t : Fin 2) := ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s t).natDegree)
      let T₀ : ℝ := ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))
      let T₁ : ℝ := 1/(qK K:ℝ)^(n/10)
      let T : ℝ := (monicDivisorsK h).card
      let R := compactLowCubicRate K (ρ 0) H
      have hR : 0 ≤ R := by unfold R compactLowCubicRate; positivity
      have hTn : 0 ≤ T := Nat.cast_nonneg _
      have hEn (i : Fin 2) : 0 ≤ E i := div_nonneg (Nat.cast_nonneg _) (hQN _).le
      have h₀ : 0 ≤ T₀ := div_nonneg (Nat.cast_nonneg _) (hQN _).le
      have h₁ : 0 ≤ T₁ := div_nonneg zero_le_one (hQN _).le
      have hSc := compactLow_scalar_main (T:=T) (R:=R) (E₀:=E 0) (E₁:=E 1) (T₀:=T₀) (T₁:=T₁)
        hN' hB0 hB (hB'₀ 1) (hB' 1) hC hCinv hTn hR (hEn 0) (hEn 1) h₀ h₁ hCross
      have hEq : B' 1*T₀ = B' 1*((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := by
        unfold T₀
        ring
      rw [hEq] at hSc
      refine hSc.trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (compactLow_cubic_mono hρ₀n) (hThick 0)) (hThick 1)) le_rfl)
        (mul_nonneg hTn (by positivity))
  let f (A B : K[X]) := if IsCoprime h A then (muK A:ℝ)*(muK B:ℝ) else 0
  change |∑ F ∈ compactCRTLayer n D.val M.val h, f (F.val /ₘ D.val) ((F.val+h) /ₘ M.val)| /
      (qK K:ℝ)^a ≤ _
  rw [← abs_of_nonneg (hQN a).le, ← abs_div,hMap f]
  refine le_trans ?_ hCorr'
  apply Eq.le
  congr 1
  apply expect_congr rfl
  intro Z _
  unfold Y f
  have hJ : IsCoprime h (D.val*(M.val*Z.val+e₀)) ↔ IsCoprime h (M.val*Z.val+e₀) :=
    ⟨fun hn => hn.of_isCoprime_of_dvd_right (dvd_mul_left ..),fun hn => hDcop.symm.mul_right hn⟩
  rw [hJ]

end
end SuperPolyChar2.Part63

end Part63LowDiagonalEnd

