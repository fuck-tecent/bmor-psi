import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series07
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series34
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series37
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series44
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series52

private theorem normalizePolynomialLCM {L : Type*} [CommMonoidWithZero L] [NormalizedGCDMonoid L] (f g : L) :
    normalize (lcm f g) = lcm f g := normalize_lcm f g

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisCollision. See entry for licenses and changes.
section Part63CompactAxisCollision
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s Q h M Z : K[X]} {J r k a l t : ℕ} {ρ : Fin J → ℕ}
  {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
def compactAxisSignedE (s Q h M : K[X]) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2

set_option maxHeartbeats 4000000 in
def compactAxisSignedDet (s Q₀ Q₁ h M π : K[X]) : K[X] :=
  Q₁ * axisD (π*Q₀) (compactAxisSignedE s Q₀ h M) -
    Q₀ * axisD (π*Q₁) (compactAxisSignedE s Q₁ h M)

set_option maxHeartbeats 4000000 in
theorem compact_signed_support (hπ : Irreducible π)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0) :
    Squarefree Q ∧ IsCoprime (s^2*Q) M ∧ IsCoprime (s^2*Q*M) h ∧
    IsCoprime Q π ∧ ¬ π ∣ s^2*Q ∧ ¬ π ∣ (s^2*Q*Z+compactAxisSignedE s Q h M) ∧ ¬ π ∣ h := by
  unfold compactSignedQ at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*(s^2*Q*Z+compactAxisSignedE s Q h M)*h := by
      intro hd
      unfold compactAxisSignedE at hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    have hc : IsCoprime Q π :=
      (hπ.coprime_iff_not_dvd.mpr (fun ht => hd (dvd_mul_of_dvd_right ht _))).symm
    exact ⟨hu.1,hu.2.1,hu.2.2,hc,hd,
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      fun ht => hnd (dvd_mul_of_dvd_right ht _)⟩
  · exact False.elim (hn rfl)

set_option maxHeartbeats 4000000 in
theorem compact_signed_det_ne {Q₀ Q₁ : K[X]} (hM : M.Monic)
    (hπ : Irreducible π) (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁) (hn : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0) :
    compactAxisSignedDet s Q₀ Q₁ h M π ≠ 0 := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hπ hn
  have hl : M*compactAxisSignedE s Q₀ h M =
      s^2*Q₀*(compactAxisLift (s^2*Q₀) h M).1 + h := by
    simpa only [compactAxisSignedE,mul_zero,add_zero,zero_add] using
      (compact_axis_lift_gate hM hc h 0).1.symm
  exact longConductor_offdiag_ne _ hl h₀ h₁ hne hsq hp hd.of_mul_left_left.of_mul_left_right

set_option maxHeartbeats 4000000 in
private theorem compact_signed_degree {Q : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π) (hQ : IsMonicOfDegree Q t)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    IsMonicOfDegree (longConductor π s Q (compactAxisSignedE s Q h M) U.val)
      (s.natDegree+t+k) := by
  have hc := (compact_signed_support hi hn).2.1
  have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
    rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow,hQ.natDegree_eq]
    exact hh
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ.monic) hM hc hh').2.2
  rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow] at he
  rw [← hQ.natDegree_eq]
  exact compact_axis_conductor_degree hs hQ.monic hπ U hk he

set_option maxHeartbeats 4000000 in
theorem compact_signed_det_degree {Q₀ Q₁ : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) :
    (compactAxisSignedDet s Q₀ Q₁ h M π).natDegree ≤ t+(s.natDegree+t+k) := by
  let U : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have hc₀ := compact_signed_degree hM hs hπ hi h₀ hn₀ hh hk U
  have hc₁ := compact_signed_degree hM hs hπ hi h₁ hn₁ hh hk U
  have he : compactAxisSignedDet s Q₀ Q₁ h M π =
      Q₁ * longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val -
        Q₀ * longConductor π s Q₁ (compactAxisSignedE s Q₁ h M) U.val := by
    unfold compactAxisSignedDet longConductor
    ring
  rw [he]
  refine (natDegree_sub_le _ _).trans ?_
  rw [h₁.monic.natDegree_mul hc₀.monic,h₀.monic.natDegree_mul hc₁.monic,
    h₁.natDegree_eq,h₀.natDegree_eq,hc₀.natDegree_eq,hc₁.natDegree_eq,max_self]

set_option maxHeartbeats 4000000 in
def compactSignedCollision (s Q₀ Q₁ h M π : K[X]) (j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P ∈ monicIrredFinsetK K j, ¬ P ∣ s^2*Q₀ ∧
    P ∣ longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val ∧
    P ∣ longConductor π s Q₁ (compactAxisSignedE s Q₁ h M) U.val

set_option maxHeartbeats 4000000 in
theorem compact_signed_collision_bound {Q₀ Q₁ : K[X]} {j : ℕ}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (hj : 0 < j) (hj' : j ≤ k) :
    (compactSignedCollision s Q₀ Q₁ h M π j k).card ≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Δ := compactAxisSignedDet s Q₀ Q₁ h M π
  let R := ((monicIrredFinsetK K j).filter (fun P => P ∣ Δ)).filter
    (fun P => ¬ P ∣ s^2*Q₀)
  let T := fun P : K[X] => (univ : Finset (MonicDegK K k)).filter fun U =>
    P ∣ longConductor π s Q₀ (compactAxisSignedE s Q₀ h M) U.val
  have hΔ : Δ ≠ 0 := compact_signed_det_ne hM.monic hi h₀ h₁ hne hn₀
  have hdeg : Δ.natDegree ≤ t+(s.natDegree+t+k) :=
    compact_signed_det_degree hM hs hπ hi h₀ h₁ hn₀ hn₁ hh hk
  have hR : R.card ≤ (t+(s.natDegree+t+k))/j :=
    (card_filter_le _ _).trans ((Part33a.card_irred_dvd_le hΔ hj).trans
      (Nat.div_le_div_right hdeg))
  have hT (P) (hP : P ∈ R) : (T P).card = qK K^(k-j) := by
    obtain ⟨hπP,hnot⟩ := mem_filter.mp hP
    obtain ⟨hm,hd,hp⟩ := mem_monicIrredFinsetK.mp (mem_filter.mp hπP).1
    have hcop : IsCoprime (s*Q₀) P := by
      apply IsCoprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hbad
      apply hnot
      rw [sq,mul_assoc]
      exact dvd_mul_of_dvd_right hbad _
    unfold T longConductor
    rw [Part33a.card_monicDegK_ap_dvd hm hcop (hd.le.trans hj'),hd]
  have hsub : compactSignedCollision s Q₀ Q₁ h M π j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P ∣ Δ := longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR

end
end SuperPolyChar2.Part63

end Part63CompactAxisCollision

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisFrobenius. See entry for licenses and changes.
section Part63CompactAxisFrobenius
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part39a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite55x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s h M : K[X]} {J r k m a l t H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ}
  {tag : K[X] → K[X] → ℂ} {U : MonicDegK K k}

set_option maxHeartbeats 4000000 in
theorem compact_axis_cross_frozen {Q : Fin 2 → K[X]}
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0) :
    ∀ i, compactAxisFrozen ρ β s (Q i) h M π a U ≠ 0 := by
  intro i hn'
  apply hn
  unfold compactAxisCrossRay
  fin_cases i
  · rw [show compactAxisFrozen ρ β s (Q 0) h M π a U = 0 from hn',zero_mul,zero_mul,
      Complex.zero_re]
  · rw [show compactAxisFrozen ρ β s (Q 1) h M π a U = 0 from hn',star_zero,mul_zero,zero_mul,
      Complex.zero_re]

set_option maxHeartbeats 4000000 in
theorem compact_axis_frozen_stats {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < ((2*s.natDegree+Q.natDegree+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisFrozen ρ β s Q h M π a U ≠ 0) :
    Squarefree Q ∧ ¬ π ∣ Q ∧ ¬ π ∣ compactAxisFibreStart s Q h M π a U ∧
    IsCoprime (s^2*Q) (compactAxisSignedE s Q h M) ∧
    (compactAxisSignedE s Q h M).degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ) := by
  unfold compactAxisFrozen at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*compactAxisFibreStart s Q h M π a U*h := by
      intro hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
      exact hh
    obtain ⟨_,hlift,he⟩ := compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hu.2.1 hh'
    have hc := hu.2.2.of_mul_left_left.add_mul_left_right (compactAxisLift (s^2*Q) h M).1
    rw [add_comm,← hlift] at hc
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
    exact ⟨hu.1,fun ht => hd (dvd_mul_of_dvd_right ht _),
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      hc.of_mul_right_right,he⟩
  · exact False.elim (hn rfl)

set_option maxHeartbeats 4000000 in
theorem compact_axis_fibre_conductor (Q : K[X])
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (U : MonicDegK K k) :
    longConductor π s Q (compactAxisSignedE s Q h M) U.val =
      axisD (π*Q) (compactAxisFibreStart s Q h M π a U) := by
  rw [← compact_axis_section_spec hp hi.squarefree ha hk U]
  exact longConductor_eq_axisD π s Q _ _

set_option maxHeartbeats 4000000 in
theorem compact_axis_fibre_sign {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hh : h.degree < ((2*s.natDegree+Q.natDegree+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisFrozen ρ β s Q h M π a U ≠ 0) (x : K[X]) :
    let Y := compactAxisFibreF s Q h M π a U x
    let C := longConductor π s Q (compactAxisSignedE s Q h M) U.val
    let V := axisE (π*Q) (compactAxisFibreStart s Q h M π a U)
    Squarefree (π*Q) ∧ IsCoprime (π*Q) Y ∧
    (π*Q)*Y = (V+π*s*Q*x)^2+X*C^2 ∧
    muK Y = muK (π*Q) * muK ((V+π*s*Q*x)^2+X*C^2) := by
  intro Y C V
  obtain ⟨hsq,hπQ,hπY,hc,_⟩ := compact_axis_frozen_stats hM hs hQ hh hn
  have hsqN := squarefree_mul_of_isCoprime (hi.coprime_iff_not_dvd.mpr hπQ) hi.squarefree hsq
  have hπ : IsCoprime π Y := by
    apply hi.coprime_iff_not_dvd.mpr
    unfold Y compactAxisFibreF
    rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left π (s^2*Q)) (x^2))]
    exact hπY
  have hQY : IsCoprime Q Y := by
    have hv := hc.add_mul_left_right ((compactAxisSection π a U).val+π*x^2)
    rw [add_comm] at hv
    unfold Y
    rw [← compact_axis_fibre_F]
    exact hv.of_mul_left_right
  have hcop := hπ.mul_left hQY
  have heq : (π*Q)*Y = (V+π*s*Q*x)^2+X*C^2 := by
    have hC : C = axisD (π*Q) (compactAxisFibreStart s Q h M π a U) :=
      compact_axis_fibre_conductor Q hp hi ha hk U
    rw [hC,CharTwo.add_sq]
    unfold Y compactAxisFibreF V
    linear_combination axis_frob_identity (π*Q) (compactAxisFibreStart s Q h M π a U)
  refine ⟨hsqN,hcop,heq,?_⟩
  have hsN : muK (π*Q)^2 = 1 := by
    unfold muK
    rw [ite_eq_left hsqN,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [←heq,muK_mul_coprime hcop,←mul_assoc,←sq,hsN,one_mul]

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_s85_freeze (C : Fin 2 → K[X]) (E₀ E₁ : K[X]) :
    compactLowFreeze C (lcm E₀ E₁) =
      s85FrozenModulus univ (fun i => sqfullPartK (C i)) E₀ E₁ := by
  unfold compactLowFreeze s85FrozenModulus axisFreezeBase Part41e.freezeMod
  exact (lcm_assoc _ _ _).symm

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_axis_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h₀ := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h₁ : ¬ 2 ≤ multK C P := fun hh =>
    hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 4000000 in
def compactAxisPairC (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (U : MonicDegK K k) (i : Fin 2) : K[X] :=
  longConductor π s (Q i) (compactAxisSignedE s (Q i) h M) U.val

set_option maxHeartbeats 4000000 in
theorem compact_axis_good_frozen {Q : Fin 2 → K[X]} {R : K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ compactAxisPairC s Q h M π U i ∧ ¬(P i j)^2 ∣ compactAxisPairC s Q h M π U i)
    (hiso : ¬ P 0 j₀ ∣ compactAxisPairC s Q h M π U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (compactAxisPairC s Q h M π U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (compactAxisPairC s Q h M π U) R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := compactAxisPairC s Q h M π U
  let Z := (compactAxisSection π a U).val
  let e := fun i => compactAxisSignedE s (Q i) h M
  have hZ : IsMonicOfDegree Z a :=
    ⟨(compactAxisSection π a U).property.2,(compactAxisSection π a U).property.1⟩
  have hstat (i : Fin 2) := compact_axis_frozen_stats hM hs (hQ i).monic
    (by rw [(hQ i).natDegree_eq]; exact hh) (compact_axis_cross_frozen (Q:=Q) hn i)
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree hs (hQ i).monic hp U hk (hstat i).2.2.2.2
  have hC : (fun i => compactLowOdd π s (Q i) (e i) Z) = C := by
    funext i
    exact (compact_axis_fibre_conductor (s:=s) (h:=h) (M:=M) (Q i) hp hi ha hk U).symm
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hfit : Rf.natDegree ≤ m := by omega
  have hcut : (compactLowFreeze (fun i => compactLowOdd π s (Q i) (e i) Z) R).natDegree ≤ m := by
    rw [hC]
    exact hfit
  have hfreeze := compactLow_frozen_pair_product hp hi hZ ha hk hk₀ (fun _ => s) Q e (fun _ => hs)
    (fun i => (hQ i).monic) (fun i => (hstat i).1) (fun i => (hstat i).2.1)
    (fun i => (hstat i).2.2.1) (fun i => (hstat i).2.2.2.1)
    (fun i => (hstat i).2.2.2.2) hR hcut
  rw [hC] at hfreeze
  obtain ⟨b,hb,hSign⟩ := hfreeze w
  let V (i : Fin 2) := compactLowEven π s (Q i) (e i) Z+(π*s*Q i)*w.val
  let L (i : Fin 2) := (π*s*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} p (splitPairK (V i+L i*x.val)):ℝ)
  have hp' (i j) := mem_monicIrredFinsetK.mp (hmark i j).1
  have hpi (i j) := (hp' i j).2.2
  have hdeg (i j) := (hp' i j).2.1
  have hinj (i) : Function.Injective (P i) := by
    intro j j' h
    exact hρ ((hdeg i j).symm.trans ((congrArg natDegree h).trans (hdeg i j')))
  have hsimple (i j) : P i j ∈ irredSuppK (sqfreePartK (C i)) :=
    compact_axis_mark_simple (hp' i j).1 (hpi i j) (hc i).monic
      (hmark i j).2.1 (hmark i j).2.2
  have hpH : H < (P 0 j₀).natDegree := (hdeg 0 j₀).symm ▸ ht
  have hno := compactLowFreeze_target_unit C (hpi 0 j₀) hH hpH hR hRh hfull
  have hL : ¬P 0 j₀ ∣ L 0 := fun hd =>
    ((hpi 0 j₀).prime.dvd_or_dvd hd).elim hunit hno
  have hrows (i) : (C i).natDegree+H ≤ m-Rf.natDegree+∑ j, (P i j).natDegree := by
    simp_rw [(hc i).natDegree_eq,hdeg]
    omega
  have hshort' (i j) : (P i j).natDegree+H ≤ m-Rf.natDegree := by
    rw [hdeg]
    have := hshort j
    omega
  have hw := compact_axis_multi_walsh j₀ C V L P hpi (fun i => (hc i).monic)
    hinj hsimple hiso (hmark 0 j₀).2.1 (hmark 0 j₀).2.2 hL hrows hshort' hpH.le
    (by rw [hdeg]; omega)
  rw [hdeg] at hw
  let u (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := by
    unfold u
    simp only [← compact_axis_fibre_F]
    exact hSign x
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

set_option maxHeartbeats 4000000 in
def compactAxisGain (q J H v : ℕ) : ℝ :=
  (2 / Real.sqrt ((q:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((q:ℝ)^H)⁻¹) ^
    (((8^(2*J+1) : ℕ) : ℝ)⁻¹)

set_option maxHeartbeats 4000000 in
theorem compact_axis_gain_nonneg (q J H v : ℕ) : 0 ≤ compactAxisGain q J H v := by
  have ht : 0 ≤ (2:ℝ)^(3*(2*J+1))-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold compactAxisGain
  positivity

set_option maxHeartbeats 4000000 in
def compactAxisGated (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ compactAxisFibreF s (Q 0) h M π a U x ∧
      E₁ ∣ compactAxisFibreF s (Q 1) h M π a U x then
     ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U x):ℝ)
  else 0

set_option maxHeartbeats 4000000 in
theorem compact_axis_tag_period (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    {E R : K[X]} (hE : E ∣ R) (w x : K[X]) :
    E ∣ compactAxisFibreF s Q h M π a U (w+R*x) ↔
      E ∣ compactAxisFibreF s Q h M π a U w := by
  have hh : compactAxisFibreF s Q h M π a U (w+R*x) =
      compactAxisFibreF s Q h M π a U w+R*(R*(s^2*Q*π*x^2)) := by
    unfold compactAxisFibreF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_gated_from_classes {Q : Fin 2 → K[X]} {Rf E₀ E₁ : K[X]}
    (H v J : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀ ∣ Rf) (h₁ : E₁ ∣ Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val| ≤
      (qK K:ℝ)^m * compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,← div_le_iff₀ (pow_pos hq m),← abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit
    (compactAxisGated s Q h M π a U E₀ E₁) _ ?_
  intro w
  simp only [compactAxisGated,compact_axis_tag_period s (Q 0) h M π a U h₀,
    compact_axis_tag_period s (Q 1) h M π a U h₁]
  by_cases hg : E₀ ∣ compactAxisFibreF s (Q 0) h M π a U w.val ∧
      E₁ ∣ compactAxisFibreF s (Q 1) h M π a U w.val
  · simp only [ite_eq_left hg]
    have hc := hclass w
    have hn := (pow_nonneg (abs_nonneg _) _).trans hc
    unfold compactAxisGain
    refine (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hn (by positivity)).mpr ?_
    rw [Real.rpow_natCast]
    simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hc
  · simp only [ite_eq_right hg,sum_const_zero,zero_div,abs_zero]
    exact compact_axis_gain_nonneg _ _ _ _

set_option maxHeartbeats 4000000 in
def compactAxisShortTag (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (M F : K[X]) : ℂ :=
  ∑ E ∈ (L M).filter (fun E => E ∣ F), γ M E

set_option maxHeartbeats 4000000 in
private theorem compact_axis_gated_expand (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) :
    compactAxisLeaf (compactAxisShortTag L γ) s (Q 0) h M π a U x *
      star (compactAxisLeaf (compactAxisShortTag L γ) s (Q 1) h M π a U x) =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        (compactAxisGated s Q h M π a U E₀ E₁ x:ℂ) := by
  unfold compactAxisLeaf compactAxisShortTag
  dsimp only
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs; rw [mul_sum]
  conv_lhs => rhs; rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl fun E₀ _ => ?_
  refine sum_congr rfl fun E₁ _ => ?_
  by_cases h₀ : E₀ ∣ compactAxisFibreF s (Q 0) h M π a U x <;>
    by_cases h₁ : E₁ ∣ compactAxisFibreF s (Q 1) h M π a U x <;>
      simp [compactAxisGated,h₀,h₁,Fin.prod_univ_two]
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_gated_identity (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) :
    compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        ((∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val : ℝ) : ℂ) := by
  unfold compactAxisJointLeaf
  simp_rw [compact_axis_gated_expand L γ s Q h M π a U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_gated_norm (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀ ∈ L M, ∀ E₁ ∈ L M,
      |∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val| ≤ B) :
    ‖compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U‖ ≤
      (∑ E ∈ L M, ‖γ M E‖)^2 * B := by
  rw [compact_axis_gated_identity L γ s Q h M π a m U,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem compact_axis_tag_congr (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (Q : Fin 2 → K[X]) (a m : ℕ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    compactAxisJointLeaf tag s (Q 0) (Q 1) h M π a m U =
      compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U := by
  have he (i : Fin 2) (x : K[X]) :
      compactAxisLeaf tag s (Q i) h M π a U x =
        compactAxisLeaf (compactAxisShortTag L γ) s (Q i) h M π a U x := by
    by_cases hz : compactAxisFibreF s (Q i) h M π a U x = 0
    · simp [compactAxisLeaf,hz,muK_zero]
    · simp only [compactAxisLeaf,hTag _ hz]
  simp only [compactAxisJointLeaf,he]

set_option maxHeartbeats 4000000 in
theorem compact_axis_good_ray {Q : Fin 2 → K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ compactAxisPairC s Q h M π U i ∧ ¬(P i j)^2 ∣ compactAxisPairC s Q h M π U i)
    (hiso : ¬ P 0 j₀ ∣ compactAxisPairC s Q h M π U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (compactAxisPairC s Q h M π U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H) :
    |compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖compactAxisFrozen ρ β s (Q 0) h M π a U‖ * ‖compactAxisFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * ((qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))) := by
  unfold compactAxisCrossRay
  rw [compact_axis_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply compact_axis_gated_norm
  intro E₀ h₀ E₁ h₁
  let R := lcm E₀ E₁
  have hE₀ := (hL E₀ h₀).1
  have hE₁ := (hL E₁ h₁).1
  have hR : R.Monic := by
    unfold R
    rw [← normalizePolynomialLCM]
    exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero hE₀.ne_zero hE₁.ne_zero)
      (lcm_dvd_mul ..))
  have hRh : R.natDegree ≤ H := by
    have hdeg := natDegree_le_of_dvd (lcm_dvd_mul E₀ E₁) (mul_ne_zero hE₀.ne_zero hE₁.ne_zero)
    rw [hE₀.natDegree_mul hE₁] at hdeg
    have h₀' := (hL E₀ h₀).2
    have h₁' := (hL E₁ h₁).2
    unfold R
    omega
  let C := compactAxisPairC s Q h M π U
  have hRf := compactLowFreeze_monic C hR
  have hfit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C hR hRh hfull).trans (by omega)
  have hd : R ∣ compactLowFreeze C R := dvd_lcm_right ..
  exact compact_axis_gated_from_classes H (ρ j₀) J hRf hfit
    ((dvd_lcm_left ..).trans hd) ((dvd_lcm_right ..).trans hd)
    (compact_axis_good_frozen j₀ hρ hM hs hQ hp hi ha hk hk₀ hH hh hn P hmark hiso
      hunit hfull hR hRh hrow hshort hbox ht)

set_option maxHeartbeats 4000000 in
theorem compact_axis_plain_ray (Q : Fin 2 → K[X]) (a m : ℕ) (U : MonicDegK K k)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    |compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖compactAxisFrozen ρ β s (Q 0) h M π a U‖ * ‖compactAxisFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * (qK K:ℝ)^m) := by
  unfold compactAxisCrossRay
  rw [compact_axis_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply compact_axis_gated_norm
  intro E₀ _ E₁ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : degreeLT K m, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      unfold compactAxisGated
      split
      · rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        exact_mod_cast abs_muK_le_one _
      · simp
    _ = _ := by simp [card_degreeLTK]

end
end SuperPolyChar2.Part63

end Part63CompactAxisFrobenius

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisThick. See entry for licenses and changes.
section Part63CompactAxisThick
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] {F : K[X]} {u k : ℕ}

set_option maxHeartbeats 4000000 in
theorem compact_sqfull_degree_le (F : K[X]) :
    (sqfullPartK F).natDegree ≤ 3*(sqPartK F).natDegree := by
  unfold sqfullPartK sqPartK
  rw [natDegree_prod_of_monic _ _ (fun _ h => (monic_of_mem_irredSuppK
      (mem_filter.mp h).1).pow _),
    natDegree_prod_of_monic _ _ (fun _ h => (monic_of_mem_irredSuppK h).pow _),
    mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun P => 2 ≤ multK F P) (irredSuppK F)) (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun P hP => ?_
  have h := (mem_filter.mp hP).2
  rw [natDegree_pow,natDegree_pow,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

variable [Fintype K]

set_option maxHeartbeats 4000000 in
theorem compact_square_medium {L : ℕ}
    (hF : F.Monic) (hu : u < F.natDegree) (hL : 2*u ≤ L)
    (hp : ∀ P : K[X], P.Monic → Irreducible P → P ∣ F → P.natDegree ≤ L) :
    ∃ B : K[X], B.Monic ∧ B ∣ F ∧ u < B.natDegree ∧ B.natDegree ≤ L := by
  let S := (monicDivisorsK F).filter (fun B => u < B.natDegree)
  have hS : S.Nonempty := ⟨F,mem_filter.mpr
    ⟨(mem_monicDivisorsK hF.ne_zero).mpr ⟨hF,dvd_refl _⟩,hu⟩⟩
  obtain ⟨B,hB,hmin⟩ := S.exists_min_image natDegree hS
  obtain ⟨hB',hb⟩ := mem_filter.mp hB
  obtain ⟨hm,hd⟩ := (mem_monicDivisorsK hF.ne_zero).mp hB'
  have hnu : ¬ IsUnit B := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨P,hP,hPB⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
  let p := normalize P
  have hpm : p.Monic := monic_normalize hP.ne_zero
  have hpi : Irreducible p := (associated_normalize P).irreducible hP
  have hpd : p ∣ B := (associated_normalize P).symm.dvd.trans hPB
  have hpf := hpd.trans hd
  by_cases ht : u < p.natDegree
  · exact ⟨p,hpm,hpf,ht,hp _ hpm hpi hpf⟩
  obtain ⟨V,hV⟩ := hpd
  have hv : V.Monic := Monic.of_mul_monic_left hpm (hV ▸ hm)
  have hdeg : B.natDegree = p.natDegree+V.natDegree :=
    (congrArg natDegree hV).trans (hpm.natDegree_mul hv)
  have hvd : V ∣ F := dvd_trans (show V ∣ B by rw [hV]; exact dvd_mul_left _ _) hd
  have hvu : V.natDegree ≤ u := by
    by_contra! hbig
    have := hmin V (mem_filter.mpr
      ⟨(mem_monicDivisorsK hF.ne_zero).mpr ⟨hv,hvd⟩,hbig⟩)
    have := hpi.natDegree_pos
    omega
  exact ⟨B,hm,hd,hb,by omega⟩

set_option maxHeartbeats 4000000 in
theorem compact_sqfull_square_dvd {L : ℕ}
    (hF : F.Monic) (hu : 3*u < (sqfullPartK F).natDegree) (hL : 2*u ≤ L)
    (hp : ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ L) :
    ∃ B : K[X], B.Monic ∧ B^2 ∣ F ∧ u < B.natDegree ∧ B.natDegree ≤ L := by
  obtain ⟨hs,_,_,he⟩ := sqPartK_props hF
  have hd : (sqPartK F)^2 ∣ F := ⟨_,he⟩
  have hh := compact_sqfull_degree_le F
  obtain ⟨B,hm,hb,hlo,hhi⟩ := compact_square_medium (u:=u) hs (by omega) hL
    (fun P h₁ h₂ h₃ => hp P h₁ h₂ ((pow_dvd_pow_of_dvd h₃ 2).trans hd))
  exact ⟨B,hm,(pow_dvd_pow_of_dvd hb 2).trans hd,hlo,hhi⟩

set_option maxHeartbeats 4000000 in
theorem compact_axis_witness_prime_cap {J L : ℕ} {ρ : Fin J → ℕ} {D : K[X]}
    (hF : F.Monic) (hZ : axisDivisorCount ρ D F ≠ 0)
    (hp : ∀ i, ρ i ≤ L) (hd : F.natDegree ≤ (∑ i, ρ i)+L)
    (P : K[X]) (_hm : P.Monic) (hi : Irreducible P) (hdvd : P ∣ F) :
    P.natDegree ≤ L := by
  obtain ⟨p,hp',hpF⟩ : ∃ p ∈ axisTuples ρ D, (∏ i, p i) ∣ F := by
    by_contra! hnone
    exact hZ (sum_eq_zero fun p h => ite_eq_right (hnone p h))
  obtain ⟨hpi,hPm,hPdeg,_⟩ := axisTuple_stats hp'
  obtain ⟨G,hG⟩ := hpF
  have hGm := Monic.of_mul_monic_left hPm (hG ▸ hF)
  rw [hG] at hdvd
  rcases hi.prime.dvd_or_dvd hdvd with ht | hg
  · obtain ⟨i,_,hdiv⟩ := (hi.prime.dvd_finsetProd_iff _).mp ht
    exact (natDegree_le_of_dvd hdiv (hpi i).1.ne_zero).trans
      ((hpi i).2.2.1.le.trans (hp i))
  · rw [hG,hPm.natDegree_mul hGm,hPdeg] at hd
    exact (natDegree_le_of_dvd hg hGm.ne_zero).trans (by omega)

set_option maxHeartbeats 4000000 in
def compactAxisThickSet (s Q c : K[X]) (k u : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let F := s*Q*U.val+c
    F.Monic ∧ 3*u < (sqfullPartK F).natDegree ∧
      ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ k-u

set_option maxHeartbeats 4000000 in
theorem compact_axis_thick_count {s Q c : K[X]} (hs : s.Monic)
    (hc : IsCoprime c Q) (hb : s.natDegree ≤ u) (hu : 3*u ≤ k) :
    (compactAxisThickSet s Q c k u).card ≤ (k+1)*qK K^(k+s.natDegree-u) := by
  let I := (range (k+1)).filter (fun j => u < j ∧ j ≤ k-u)
  let A := fun j (B : MonicDegK K j) =>
    (univ : Finset (MonicDegK K k)).filter (fun U => B.val^2 ∣ s*Q*U.val+c)
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (A j)
  have hsub : compactAxisThickSet s Q c k u ⊆ I.biUnion T := by
    intro U hU
    obtain ⟨hm,hbig,hp⟩ := (mem_filter.mp hU).2
    obtain ⟨B,hB,hd,hl,hh⟩ := compact_sqfull_square_dvd hm hbig (by omega : 2*u ≤ k-u) hp
    refine mem_biUnion.mpr ⟨B.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hh⟩,
      mem_biUnion.mpr ⟨⟨B,hB,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
  have hT (j) (hj : j ∈ I) : (T j).card ≤ qK K^(k+s.natDegree-u) := by
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hj).2
    have hB (B : MonicDegK K j) (_ : B ∈ univ) :
        (A j B).card ≤ qK K^(k-(j+u-s.natDegree)) := by
      refine compact_axis_gcd_ap_bound k hs (B.property.1.pow 2) hc ?_
      rw [natDegree_pow,B.property.2]
      omega
    refine card_biUnion_le.trans ((sum_le_sum hB).trans ?_)
    rw [sum_const,card_univ,card_monicDegK,smul_eq_mul,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hT).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)

end
end SuperPolyChar2.Part63

end Part63CompactAxisThick

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisSignedThick. See entry for licenses and changes.
section Part63CompactAxisSignedThick
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

variable [CharP K 2] {s Q M π h Z : K[X]} {J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
def compactAxisThickRows (ρ : Fin J → ℕ) (s Q h M π : K[X]) (k H : ℕ) :
    Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let C := longConductor π s Q (compactAxisSignedE s Q h M) U.val
    axisDivisorCount ρ (s^2*Q) C ≠ 0 ∧ H < (sqfullPartK C).natDegree

set_option maxHeartbeats 4000000 in
theorem compact_axis_thick_rows_bound
    (hs : s.Monic) (hQ : IsMonicOfDegree Q t) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hk : r+a = 2*k+1) (hm : k+1 = r+m)
    (hρ : ∀ i, 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (compactAxisThickRows ρ s Q h M π k H).card ≤
      (k+1)*qK K^(k+s.natDegree-H/3) := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hi hn
  let e := compactAxisSignedE s Q h M
  have hhe : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
    rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow,hQ.natDegree_eq]
    exact hh
  obtain ⟨_,hl,he⟩ := compact_axis_lift_stats ((hs.pow 2).mul hQ.monic) hM hc hhe
  have hunit : IsCoprime (axisD (π*Q) e) Q := by
    simpa only [longConductor,mul_zero,zero_add,compactAxisSignedE,e] using
      (longConductor_coprime 0 hl hsq hp hd.of_mul_left_left.of_mul_left_right).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  rw [(hs.pow 2).natDegree_mul hQ.monic,natDegree_pow] at he
  have hC := compact_axis_conductor_degree hs hQ.monic hπ U hk he
  refine mem_filter.mpr ⟨mem_univ _,hC.monic,lt_of_le_of_lt (by omega : 3*(H/3) ≤ H) hbig,?_⟩
  intro P hmon hirr hdvd
  refine compact_axis_witness_prime_cap (L:=k-H/3) hC.monic hZ ?_ ?_ P hmon hirr
    ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hdvd)
  · intro i
    have := hρ i
    omega
  · rw [hC.natDegree_eq,hQ.natDegree_eq,ht]
    omega

end
end SuperPolyChar2.Part63

end Part63CompactAxisSignedThick

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisMarkers. See entry for licenses and changes.
section Part63CompactAxisMarkers
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite55x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s h M π : K[X]} {Q : Fin 2 → K[X]} {k J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
def compactAxisCrossBad (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m k H : ℕ) (j₀ : Fin J) : Finset (MonicDegK K k) :=
  ((compactAxisThickRows ρ s (Q 0) h M π k H ∪
    compactAxisThickRows ρ s (Q 1) h M π k H) ∪
    compactSignedCollision s (Q 0) (Q 1) h M π (ρ j₀) k).filter fun U =>
      compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0

set_option maxHeartbeats 4000000 in
theorem compact_axis_cross_bad_bound (j₀ : Fin J) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, H < ρ i ∧ 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀).card ≤
      2*((k+1)*qK K^(k+s.natDegree-H/3)) +
        (t+(s.natDegree+t+k))/(ρ j₀) * qK K^(k-ρ j₀) := by
  by_cases he : (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀).Nonempty
  · obtain ⟨U,hU⟩ := he
    obtain ⟨_,Z,_,h₀,h₁⟩ := compact_axis_cross_support hπ hi.squarefree hm hk (mem_filter.mp hU).2
    have heq : k+1 = r+m := by omega
    have h₀' := compact_axis_thick_rows_bound hs (hQ 0) hM hπ hi h₀ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have h₁' := compact_axis_thick_rows_bound hs (hQ 1) hM hπ hi h₁ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have hj := hρ j₀
    have hcoll := compact_signed_collision_bound (j:=ρ j₀) hM hs hπ hi (hQ 0) (hQ 1)
      hne h₀ h₁ hh hk (by omega) (by omega)
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add h₀' h₁')) hcoll
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_simple_from_thin {D P : K[X]} (hD : D ≠ 0)
    (hPm : P.Monic) (hPi : Irreducible P)
    (hdeg : (sqfullPartK D).natDegree < P.natDegree) : ¬ P^2 ∣ D := by
  intro hsq
  have hm := (pow_dvd_iff_multK_le hPm hPi.prime hD 2).mp hsq
  have hs : P ∈ irredSuppK D := (mem_irredSuppK_iff hD).mpr
    ⟨hPm,hPi,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hsq⟩
  have hd : P ∣ sqfullPartK D := dvd_trans (dvd_pow_self _ (by omega : multK D P ≠ 0))
    (Finset.dvd_prod_of_mem (f:=fun Q => Q^multK D Q) (Finset.mem_filter.mpr ⟨hs,hm⟩))
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hd (sqfullPartK_monic D).ne_zero)

set_option maxHeartbeats 4000000 in
private theorem compact_signed_witness_of_support {Z G : K[X]} {U : MonicDegK K k}
    (hn : compactSignedQ ρ β tag s G h M Z π ≠ 0) (hU : axisD π Z = U.val) :
    axisDivisorCount ρ (s^2*G)
      (longConductor π s G (compactAxisSignedE s G h M) U.val) ≠ 0 := by
  rw [← hU,longConductor_eq_axisD]
  intro hz
  unfold compactAxisSignedE at hz
  unfold compactSignedQ at hn
  dsimp only at hn
  split at hn
  · simp only [hz,ite_self,mul_zero,zero_div,ne_eq,not_true_eq_false] at hn
  · exact hn rfl

set_option maxHeartbeats 4000000 in
theorem compact_axis_good_row_markers (j₀ : Fin J)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, H < ρ i ∧ ρ i < r)
    {U : MonicDegK K k}
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (hg : U ∉ compactAxisCrossBad ρ β tag s Q h M π a m k H j₀) :
    let D := fun i => longConductor π s (Q i) (compactAxisSignedE s (Q i) h M) U.val
    ∃ P : Fin 2 → Fin J → K[X],
      (∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧ P i j ∣ D i ∧ ¬ (P i j)^2 ∣ D i) ∧
      ¬ P 0 j₀ ∣ D 1 ∧ ¬ P 0 j₀ ∣ π*s*Q 0 ∧
      (∀ i, (sqfullPartK (D i)).natDegree ≤ H) := by
  intro D
  obtain ⟨x,Z,hZ,h₀,h₁⟩ := compact_axis_cross_support hπ hi.squarefree hm hk hn
  have hU : axisD π Z.val = U.val := by
    exact ((axisD_fiber_iff (G := (compactAxisSection π a U).val) hi.squarefree).mpr
      ⟨x.val,hZ⟩).trans (compact_axis_section_spec hπ hi.squarefree hm hk U)
  have hsup (i : Fin 2) : compactSignedQ ρ β tag s (Q i) h M Z.val π ≠ 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
  have hcount (i) : axisDivisorCount ρ (s^2*Q i) (D i) ≠ 0 :=
    compact_signed_witness_of_support (hsup i) hU
  have hmon (i) : (D i).Monic := by
    have hC := (compact_signed_support hi (hsup i)).2.1
    have hhe : h.degree < (((s^2*Q i).natDegree+l+a:ℕ):WithBot ℕ) := by
      rw [(hs.pow 2).natDegree_mul (hQ i).monic,natDegree_pow,(hQ i).natDegree_eq]
      exact hh
    have he := (compact_axis_lift_stats ((hs.pow 2).mul (hQ i).monic) hM hC hhe).2.2
    rw [(hs.pow 2).natDegree_mul (hQ i).monic,natDegree_pow] at he
    exact (compact_axis_conductor_degree hs (hQ i).monic hπ U hk he).monic
  have hthin (i) : (sqfullPartK (D i)).natDegree ≤ H := by
    by_contra! hbad
    have hthick : U ∈ compactAxisThickRows ρ s (Q i) h M π k H :=
      mem_filter.mpr ⟨mem_univ _,hcount i,hbad⟩
    apply hg
    refine mem_filter.mpr ⟨mem_union_left _ ?_,hn⟩
    fin_cases i
    · exact mem_union_left _ hthick
    · exact mem_union_right _ hthick
  have htuples (i) : ∃ p ∈ axisTuples ρ (s^2*Q i), (∏ j, p j) ∣ D i := by
    by_contra! hnone
    apply hcount i
    apply sum_eq_zero
    exact fun p hp => ite_eq_right (hnone p hp)
  choose p hp hdiv using htuples
  have hpd (i j) : p i j ∣ D i := (dvd_prod_of_mem (p i) (mem_univ j)).trans (hdiv i)
  have hprime (i j) := (axisTuple_stats (hp i)).1 j
  obtain ⟨hpm,hpi,hdeg,hnd⟩ := hprime 0 j₀
  have hP : p 0 j₀ ∈ monicIrredFinsetK K (ρ j₀) :=
    mem_monicIrredFinsetK.mpr ⟨hpm,hdeg,hpi⟩
  refine ⟨p,?_,?_,?_,hthin⟩
  · intro i j
    obtain ⟨hmon',hir,hdeg',_⟩ := hprime i j
    refine ⟨mem_monicIrredFinsetK.mpr ⟨hmon',hdeg',hir⟩,hpd i j,?_⟩
    exact compact_simple_from_thin (hmon i).ne_zero hmon' hir
      ((hthin i).trans_lt ((hρ j).1.trans_eq hdeg'.symm))
  · intro hcross
    apply hg
    refine mem_filter.mpr ⟨mem_union_right _ ?_,hn⟩
    exact mem_filter.mpr ⟨mem_univ _,p 0 j₀,hP,hnd,hpd 0 j₀,hcross⟩
  · intro hd
    rcases hpi.prime.dvd_or_dvd hd with hD | hq
    · rcases hpi.prime.dvd_or_dvd hD with hπ' | hs'
      · have he := eq_of_monic_of_associated hpm hπ.monic (hpi.associated_of_dvd hi hπ')
        have hh' : ρ j₀ = r := hdeg.symm.trans ((congrArg natDegree he).trans hπ.natDegree_eq)
        exact (hρ j₀).2.ne hh'
      · exact hnd (dvd_mul_of_dvd_left (hs'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
    · exact hnd (dvd_mul_of_dvd_right hq _)

end
end SuperPolyChar2.Part63

end Part63CompactAxisMarkers

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisUniformPair. See entry for licenses and changes.
section Part63CompactAxisUniformPair
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite55x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite55x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {k m a : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_cross_sum_bound
    (X : MonicDegK K k → ℝ) (B : Finset (MonicDegK K k))
    {A gain : ℝ} {R : ℕ} (hA : 0 ≤ A) (hg : 0 ≤ gain)
    (ha : k+m=a)
    (hbad : B.card ≤ R)
    (hplain : ∀ U, X U ≠ 0 → |X U| ≤ A*(qK K:ℝ)^m)
    (hgood : ∀ U, X U ≠ 0 → U ∉ B → |X U| ≤ A*((qK K:ℝ)^m*gain)) :
    |∑ U, X U| ≤ (qK K:ℝ)^a * (A * (gain+(R:ℝ)/(qK K:ℝ)^k)) := by
  let z := A*(qK K:ℝ)^m
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ ≤ ∑ U, |X U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ U, (z*gain + if U ∈ B then z else 0) := by
      refine sum_le_sum fun U _ => ?_
      by_cases hx : X U = 0
      · rw [hx,abs_zero]
        split <;> positivity
      by_cases hU : U ∈ B
      · rw [ite_eq_left hU]
        exact (hplain U hx).trans (le_add_of_nonneg_left (mul_nonneg hz hg))
      · rw [ite_eq_right hU,add_zero]
        simpa only [z,mul_assoc] using hgood U hx hU
    _ = (qK K:ℝ)^k*(z*gain)+(B.card:ℝ)*z := by
      rw [sum_add_distrib,←sum_filter]
      simp [card_monicDegK]
    _ ≤ (qK K:ℝ)^k*(z*gain)+(R:ℝ)*z := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) hz)
    _ = _ := by
      rw [←ha,pow_add]
      unfold z
      field_simp

variable [CharP K 2] {π s h M : K[X]} {Q : Fin 2 → K[X]}
  {J l t r v H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_ray_envelope {A W G w₀ w₁ g : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hg : 0 ≤ g) (ha : 0 ≤ A)
    (h₀ : w₀ ≤ W) (h₁ : w₁ ≤ W) (hG : g ≤ G) :
    w₀*w₁*(g^2*A) ≤ W^2*G^2*A := by
  rw [←mul_assoc]
  have hh : w₀*w₁ ≤ W^2 := by
    rw [sq]
    exact mul_le_mul h₀ h₁ hw₁ (hw₀.trans h₀)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hh (pow_le_pow_left₀ hg hG _)
    (sq_nonneg _) (sq_nonneg _)) ha

set_option maxHeartbeats 4000000 in
def compactAxisPairBadCount (q k b t u H : ℕ) : ℕ :=
  2*((k+1)*q^(k+b-H/3)) + ((t+(b+t+k))/u)*q^(k-u)

set_option maxHeartbeats 4000000 in
theorem compact_axis_uniform_pair (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖compactAxisFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * (compactAxisGain (qK K) J H (ρ j₀) +
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H : ℝ) / (qK K:ℝ)^k)) := by
  have hj := hρ j₀
  have hbad := compact_axis_cross_bad_bound j₀ β tag hs hQ hne hM hπ hi hh hm hk
    (H:=H) (fun i => by have := hρ i; omega) ht hb (by omega) (by omega)
  have hg := compact_axis_gain_nonneg (qK K) J H (ρ j₀)
  have hγ : 0 ≤ ∑ E ∈ L M, ‖γ M E‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine compact_axis_cross_sum_bound (m:=m) _ (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀)
    (by positivity) hg (by omega) hbad ?_ ?_
  · intro U hn
    exact (compact_axis_plain_ray (ρ:=ρ) (β:=β) (s:=s) (h:=h) (π:=π) Q a m U L γ hTag).trans
      (compact_axis_ray_envelope (A:=(qK K:ℝ)^m) (norm_nonneg _) (norm_nonneg _) hγ
        (by positivity) (hW U hn 0) (hW U hn 1) hG)
  · intro U hn hgood
    obtain ⟨P,hmark,hiso,hunit,hfull⟩ := compact_axis_good_row_markers j₀ hs hQ hM hπ hi
      hh hm hk (H:=H) (fun i => by have := hρ i; omega) hn hgood
    have hp := compact_axis_good_ray j₀ hinj hM hs hQ hπ hi hm hk (by omega) hH hh hn
      P hmark hiso hunit hfull (by omega) (fun j => by have := hρ j; omega) (by omega)
      (by omega) L γ hTag hL
    exact hp.trans (compact_axis_ray_envelope (A:=(qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))
      (norm_nonneg _) (norm_nonneg _) hγ (by positivity) (hW U hn 0) (hW U hn 1) hG)

set_option maxHeartbeats 4000000 in
theorem compact_axis_gain_power {q J H D u : ℕ} (hq : 2 ≤ q)
    (hH : (D+1)*8^(2*J+1) ≤ H) (hu : 2*H ≤ u) :
    compactAxisGain q J H u ≤ ((q:ℝ)^D)⁻¹ := by
  let L := 8^(2*J+1)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : (0:ℝ) < q := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hLe : (2:ℝ)^(3*(2*J+1)) = (L:ℝ) := by
    rw [pow_mul]
    unfold L
    norm_num
  have hLq : (L:ℝ)+1 ≤ (q:ℝ)^L := by
    exact_mod_cast (show L+1 ≤ q^L from Nat.le_trans Nat.lt_two_pow_self
      (Nat.pow_le_pow_left hq _))
  have hLn : 0 ≤ (L:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hL)
  have hsq : (q:ℝ)^H ≤ Real.sqrt ((q:ℝ)^u) := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul,mul_comm H 2]
    exact pow_le_pow_right₀ hq' hu
  unfold compactAxisGain
  rw [hLe]
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0:ℝ)<(L:ℝ))).mpr
  rw [Real.rpow_natCast,inv_pow,←pow_mul]
  calc
    _ ≤ 2/(q:ℝ)^H + ((L:ℝ)-1)*((q:ℝ)^H)⁻¹ :=
      (add_le_add) (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) le_rfl
    _ = ((L:ℝ)+1)/(q:ℝ)^H := by ring
    _ ≤ (q:ℝ)^L/(q:ℝ)^H := div_le_div_of_nonneg_right hLq (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),←pow_add]
      refine pow_le_pow_right₀ hq' ?_
      rw [add_mul,one_mul] at hH
      rw [add_comm]
      exact hH

set_option maxHeartbeats 4000000 in
theorem compact_axis_pair_exponential {q J H D u n k b t : ℕ}
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ≤ n) (hb : b ≤ n) (ht : t ≤ n)
    (hH : (2*D+1)*8^(2*J+1) ≤ H) (hu : 2*H ≤ u)
    (huk : u ≤ k) (hbH : b+2*D ≤ H/3) (hpoly : 8*n ≤ q^D) :
    compactAxisGain q J H u + (compactAxisPairBadCount q k b t u H:ℝ)/(q:ℝ)^k ≤
      ((q:ℝ)^D)⁻¹ := by
  have hp₀ : q^(k+b-H/3)*q^(2*D) ≤ q^k := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp₁ : q^(k-u)*q^(2*D) ≤ q^k := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbad : compactAxisPairBadCount q k b t u H*q^(2*D) ≤
      (2*(k+1)+(t+(b+t+k))) * q^k := by
    unfold compactAxisPairBadCount
    rw [add_mul,add_mul (2*(k+1)) (t+(b+t+k)),←mul_assoc 2 (k+1),
      mul_assoc (2*(k+1)),mul_assoc ((t+(b+t+k))/u)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hp₀)
      (Nat.mul_le_mul (Nat.div_le_self ..) hp₁)
  have hn' : q^k + compactAxisPairBadCount q k b t u H*q^(2*D) ≤ q^D*q^k := by
    refine (Nat.add_le_add_left hbad (q^k)).trans ?_
    rw [add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : (q:ℝ)^k+(compactAxisPairBadCount q k b t u H:ℝ)*(q:ℝ)^(2*D) ≤
      (q:ℝ)^D*(q:ℝ)^k := by exact_mod_cast hn'
  refine (add_le_add (compact_axis_gain_power hq hH hu) le_rfl).trans ?_
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_comm 2 D,pow_mul] at hh ⊢
  field_simp
  linarith only [hh]

set_option maxHeartbeats 4000000 in
theorem compact_axis_pair_params {J : ℕ} (hJ : 0 < J) :
    ∃ R : ℕ, 0 < R ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 2 ≤ q →
    ∃ v H D : ℕ, J*v ≤ n ∧ 1 ≤ H ∧ 6*H+2 ≤ v ∧ 1 ≤ D ∧ n ≤ R*D ∧ 8*n ≤ q^D ∧
      (2*D+1)*8^(2*J+1) ≤ H ∧ (Nat.clog 2 n)^2+2*D ≤ H/3 ∧
      ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ q^u := by
  let L := 8^(2*J+1)
  let R₀ := 32*J^2*L
  have hL : 8 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 8)
    (show 1 ≤ 2*J+1 by omega)
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  refine ⟨2*R₀,by positivity,2^(10+16*R₀),?_⟩
  intro n hn q hq
  let u := Nat.clog 2 n
  let D := n/R₀
  let H := (4*L)*D
  let v := (8*J)*H
  have hlog : 10+16*R₀ ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hsq : 8*u^2 ≤ D := compact_axis_square_cut (J:=16*R₀) (by positivity) hn
    (b:=u^2) le_rfl (by rw [Nat.mul_div_mul_left n R₀ (by decide : 0 < 16)])
  have hu : 1 ≤ u := by omega
  have hu₂ : u ≤ u^2 := by simpa [sq] using (Nat.mul_le_mul_left u hu)
  have hD : 1 ≤ D := by omega
  have hH : 8*D ≤ H := Nat.mul_le_mul_right D (by omega)
  have hv : 8*H ≤ v := Nat.mul_le_mul_right H (by omega)
  have hJv : J*v ≤ n := by
    calc
      _ = R₀*D := by unfold v H R₀; ring
      _ ≤ n := Nat.mul_div_le n R₀
  have hR : n ≤ 2*R₀*D := by
    have hlt : n < R₀*(D+1) := Nat.lt_mul_div_succ n hR₀
    refine hlt.le.trans ((Nat.mul_le_mul_left R₀ (show D+1 ≤ 2*D by omega)).trans ?_)
    exact le_of_eq (by ring)
  have hpow : 8*n ≤ q^D := by
    have hp : n ≤ q^u :=
      (Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_left hq _)
    have h8 : 8 ≤ q^3 := Nat.pow_le_pow_left hq 3
    refine (Nat.mul_le_mul h8 hp).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨v,H,D,hJv,by omega,by omega,hD,hR,hpow,?_,?_,?_⟩
  · change (2*D+1)*L ≤ 4*L*D
    exact (Nat.mul_le_mul_right L (show 2*D+1 ≤ 4*D by omega)).trans (by exact le_of_eq (by ring))
  · change u^2+2*D ≤ H/3
    omega
  · intro r d w hr hd
    have hvr : 16*v ≤ r := by
      apply le_trans _ hr
      rw [Nat.le_div_iff_mul_le hJ,mul_assoc,Nat.mul_comm v]
      exact Nat.mul_le_mul_left _ hJv
    have h₂ : 2*(J*(6*H+2)) ≤ 16*v := by
      apply le_trans (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left J (show 6*H+2 ≤ 8*H by omega)))
      change 2*(J*(8*H)) ≤ 16*(8*J*H)
      have he : 2*(J*(8*H)) = 2*(8*J*H) := by ring
      rw [he]
      exact Nat.mul_le_mul_right _ (by decide)
    have hw : 6*H+2 < w := Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_mul_lt_mul_left (show 2*(J*(6*H+2)) < 2*(J*w) by omega))
    exact ⟨hw.le,(show 4*n ≤ 8*n by omega).trans
      (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩

set_option maxHeartbeats 4000000 in
theorem compact_axis_scheduled_pair {D d n : ℕ} (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < (n:WithBot ℕ)) (hn : 2 ≤ n) (hd : 2*s.natDegree+t=d)
    (hn' : d+l+a=n) (hb : s.natDegree ≤ (Nat.clog 2 n)^2)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hz : 16*n/J ≤ r)
    (hρ : ∀ i, d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖compactAxisFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * ((qK K:ℝ)^D)⁻¹) := by
  have ht' : (∑ i, ρ i) = 2*s.natDegree+t+r+v := by rw [hd]; exact ht
  have hρ' (i) := (hsch r d (ρ i) hz (hρ i).1).1
  have hfull (i) : 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hy := hρ i
    exact ⟨hρ' i,hy.2.1,by omega⟩
  have hhh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ) := by
    rw [hd,hn']
    exact hh
  have hx := compact_axis_uniform_pair j₀ hinj hs hQ hne hM hπ hi hhh hm hk hfull ht'
    (by omega) hH hv L γ hTag hL hW hG
  have hj := hfull j₀
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact compact_axis_pair_exponential hq hn (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (by omega) hpoly

end
end SuperPolyChar2.Part63

end Part63CompactAxisUniformPair

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalThickTail. See entry for licenses and changes.
section Part63LowDiagonalThickTail
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite55x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem compactLow_thick_offset_units {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hsf₀ : Squarefree Q₀) (hsf₁ : Squarefree Q₁)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (hh₀ : IsCoprime (s₀^2*Q₀) h) (hh₁ : IsCoprime (s₁^2*Q₁) h)
    (hlift : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e + h) :
    IsCoprime (axisD (π*Q₀) e) Q₀ ∧ IsCoprime (axisD (π*Q₁) f) Q₁ := by
  have h0 : Q₀ ∣ ((s₁^2*Q₁)*(s₀^2*Q₀)*h) := ⟨(s₁^2*Q₁)*s₀^2*h,by ring⟩
  have h1 : Q₁ ∣ ((s₁^2*Q₁)*(s₀^2*Q₀)*h) := ⟨s₁^2*(s₀^2*Q₀)*h,by ring⟩
  have hQ₀ := (hπ.of_isCoprime_of_dvd_right h0).symm
  have hQ₁ := (hπ.of_isCoprime_of_dvd_right h1).symm
  have hhQ₀ := hh₀.of_isCoprime_of_dvd_left (dvd_mul_left Q₀ (s₀^2))
  have hhQ₁ := hh₁.of_isCoprime_of_dvd_left (dvd_mul_left Q₁ (s₁^2))
  have hr : (s₁^2*Q₁)*e = (s₀^2*Q₀)*f+h := by rw [hlift,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hC₀ := longConductor_coprime (U := (0:K[X])) hr hsf₀ hQ₀ hhQ₀
  have hC₁ := longConductor_coprime (U := (0:K[X])) hlift hsf₁ hQ₁ hhQ₁
  exact ⟨by simpa only [longConductor,mul_zero,zero_add] using hC₀.symm,
    by simpa only [longConductor,mul_zero,zero_add] using hC₁.symm⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_thick_row_mean {a r k u H : ℕ} {π s Q e : K[X]}
    (hp : IsMonicOfDegree π r) (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ))
    (hc : IsCoprime (axisD (π*Q) e) Q) (hsu : s.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H) (hfit : s.natDegree+Q.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s Q e U.val)).natDegree then (1:ℝ) else 0) ≤
        ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s.natDegree) := by
  let S := (univ : Finset (MonicDegK K k)).filter
    fun U => H < (sqfullPartK (longConductor π s Q e U.val)).natDegree
  let T := compactAxisThickSet s Q (axisD (π*Q) e) k u
  have hsub : S ⊆ T := by
    intro U hU
    have hC := compact_axis_conductor_degree hs hQ hp U hk he
    obtain ⟨_,hV⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨mem_univ _,hC.monic,hHu.trans_lt hV,?_⟩
    intro P _ _ hdiv
    change P^2 ∣ longConductor π s Q e U.val at hdiv
    have h := natDegree_le_of_dvd hdiv hC.monic.ne_zero
    rw [natDegree_pow, hC.natDegree_eq] at h
    omega
  have ht := (card_le_card hsub).trans (compact_axis_thick_count hs hc hsu hku)
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK,Nat.cast_pow]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcN : (S.card:ℝ) ≤ ((k+1:ℕ):ℝ)*(qK K:ℝ)^(k+s.natDegree-u) := by
    exact_mod_cast ht
  refine (div_le_div_of_nonneg_right hcN (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^k =
      (qK K:ℝ)^(k+s.natDegree-u)*(qK K:ℝ)^(u-s.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  field_simp

set_option maxHeartbeats 4000000 in
theorem compactLow_true_thick_pair_mean {a r k u H : ℕ} {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hsf₀ : Squarefree Q₀) (hsf₁ : Squarefree Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (hh₀ : IsCoprime (s₀^2*Q₀) h) (hh₁ : IsCoprime (s₁^2*Q₁) h)
    (hlift : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e + h)
    (hsu₀ : s₀.natDegree ≤ u) (hsu₁ : s₁.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hfit₀ : s₀.natDegree+Q₀.natDegree+2*u ≤ k)
    (hfit₁ : s₁.natDegree+Q₁.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree ∨
          H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree
      then (1:ℝ) else 0) ≤
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s₀.natDegree) +
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s₁.natDegree) := by
  obtain ⟨hC₀,hC₁⟩ := compactLow_thick_offset_units hsf₀ hsf₁ hπ hh₀ hh₁ hlift
  calc
    _ ≤ 𝔼 U : MonicDegK K k,
        ((if H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree then (1:ℝ) else 0) +
          (if H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree then (1:ℝ) else 0)) := by
      apply expect_le_expect
      intro U _
      by_cases h0 : H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree <;>
        by_cases h1 : H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree <;> simp [h0,h1]
    _ ≤ _ := by
      rw [expect_add_distrib]
      exact add_le_add (compactLow_thick_row_mean hp hs₀ hQ₀ hk he hC₀ hsu₀ hku hHu hfit₀)
        (compactLow_thick_row_mean hp hs₁ hQ₁ hk hf hC₁ hsu₁ hku hHu hfit₁)

end
end SuperPolyChar2.Part63

end Part63LowDiagonalThickTail

-- Adapted for this bundle from SuperPolyChar2.Part64LowThickTail. See entry for licenses and changes.
section Part64LowThickTail
namespace SuperPolyChar2.Part64

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part50SwanBridge SuperPolyChar2.Part63 SuperPolyChar2.Part32a
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite55x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbachLow_oddModulus_dvd {F B : K[X]} (hF : F ≠ 0) :
    B ∣ oddModulus F ↔ B ∣ F := by
  have hc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  unfold oddModulus
  constructor
  · intro h
    have h' := dvd_mul_of_dvd_right h (C F.leadingCoeff)
    rwa [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul] at h'
  · exact fun h => dvd_mul_of_dvd_right h _

set_option maxHeartbeats 4000000 in
def goldbachLowThickSet (s Q c : K[X]) (k u : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let F := s*Q*U.val+c
    F ≠ 0 ∧ 3*u < (sqfullPartK F).natDegree ∧
      ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ k-u

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem goldbachLow_nonmonic_thick_count {s Q c : K[X]} {k u : ℕ} (hs : s.Monic)
    (hc : IsCoprime c Q) (hb : s.natDegree ≤ u) (hu : 3*u ≤ k) :
    (goldbachLowThickSet s Q c k u).card ≤ (k+1)*qK K^(k+s.natDegree-u) := by
  let I := (range (k+1)).filter (fun j => u < j ∧ j ≤ k-u)
  let A := fun j (B : MonicDegK K j) =>
    (univ : Finset (MonicDegK K k)).filter (fun U => B.val^2 ∣ s*Q*U.val+c)
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (A j)
  have hsub : goldbachLowThickSet s Q c k u ⊆ I.biUnion T := by
    intro U hU
    obtain ⟨hne,hbig,hp⟩ := (mem_filter.mp hU).2
    let F := s*Q*U.val+c
    have hM : (oddModulus F).Monic := oddModulus_monic hne
    have hsf := (goldbachEvenRow_oddModulus_support hne).2.2
    have hBig : 3*u < (sqfullPartK (oddModulus F)).natDegree := by rw [hsf]; exact hbig
    obtain ⟨B,hB,hd,hl,hh⟩ := compact_sqfull_square_dvd hM hBig (by omega : 2*u ≤ k-u)
      (fun P hm hP hd => hp P hm hP ((goldbachLow_oddModulus_dvd hne).mp hd))
    refine mem_biUnion.mpr ⟨B.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hh⟩,
      mem_biUnion.mpr ⟨⟨B,hB,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    exact (goldbachLow_oddModulus_dvd hne).mp hd
  have hT (j) (hj : j ∈ I) : (T j).card ≤ qK K^(k+s.natDegree-u) := by
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hj).2
    have hB (B : MonicDegK K j) (_ : B ∈ univ) :
        (A j B).card ≤ qK K^(k-(j+u-s.natDegree)) := by
      refine compact_axis_gcd_ap_bound k hs (B.property.1.pow 2) hc ?_
      rw [natDegree_pow,B.property.2]
      omega
    refine card_biUnion_le.trans ((sum_le_sum hB).trans ?_)
    rw [sum_const,card_univ,card_monicDegK,smul_eq_mul,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hT).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_thick_mean {a r k u H : ℕ} {π s Q b : K[X]}
    (hp : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace Q b)
    (hc : IsCoprime (axisD (π*Q) b) Q) (hsu : s.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H) (hfit : s.natDegree+Q.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s Q b U.val)).natDegree then (1:ℝ) else 0) ≤
        ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s.natDegree) := by
  let S := (univ : Finset (MonicDegK K k)).filter
    fun U => H < (sqfullPartK (longConductor π s Q b U.val)).natDegree
  let T := goldbachLowThickSet s Q (axisD (π*Q) b) k u
  have hsub : S ⊆ T := by
    intro U hU
    obtain ⟨hne,hdeg,_⟩ := goldbachLow_even_conductor hp hs hQ hb hk hTrace U
    obtain ⟨_,hV⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨mem_univ _,hne,hHu.trans_lt hV,?_⟩
    intro P _ _ hdiv
    change P^2 ∣ longConductor π s Q b U.val at hdiv
    have h := natDegree_le_of_dvd hdiv hne
    rw [natDegree_pow,hdeg] at h
    omega
  have ht := (card_le_card hsub).trans (goldbachLow_nonmonic_thick_count hs hc hsu hku)
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK,Nat.cast_pow]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcN : (S.card:ℝ) ≤ ((k+1:ℕ):ℝ)*(qK K:ℝ)^(k+s.natDegree-u) := by exact_mod_cast ht
  refine (div_le_div_of_nonneg_right hcN (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^k =
      (qK K:ℝ)^(k+s.natDegree-u)*(qK K:ℝ)^(u-s.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  field_simp

end
end SuperPolyChar2.Part64

end Part64LowThickTail

