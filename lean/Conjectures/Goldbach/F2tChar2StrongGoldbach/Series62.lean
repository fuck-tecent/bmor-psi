import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series52
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series56

private theorem normalizePolynomialLCM {L : Type*} [CommMonoidWithZero L] [NormalizedGCDMonoid L] (f g : L) :
    normalize (lcm f g) = lcm f g := normalize_lcm f g

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneOffDiagonal. See entry for licenses and changes.
section Part64AxisOneOffDiagonal
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite62x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m : ℕ} {π : K[X]}

set_option maxHeartbeats 4000000 in
def axisOneSection (π : K[X]) (a : ℕ) (U : MonicDegK K k) : MonicDegK K a :=
  if h : ∃ Z : MonicDegK K a, axisD π (Z.val+X^(a+1)) = U.val then h.choose
  else ⟨X^a,monic_X_pow a,natDegree_X_pow a⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_single_equiv (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a) (hk : r+a = 2*k) :
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
      ∀ U x, axisD π ((e (U,x)).val+X^(a+1)) = U.val ∧
        (e (U,x)).val = (axisOneSection π a U).val + π*x.val^2 := by
  have hF (Z : MonicDegK K a) : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hU (Z : MonicDegK K a) :
      (axisD π (Z.val+X^(a+1))).Monic ∧ (axisD π (Z.val+X^(a+1))).natDegree = k := by
    have hZ := axisOne_shift_degree (hF Z)
      (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from ⟨natDegree_X_pow _,monic_X_pow _⟩)
    have hd : (π*(Z.val+X^(a+1))).natDegree = 2*k+1 := by rw [(hp.mul hZ).natDegree_eq]; omega
    have ht := axisD_monic_and_deg_of_odd_prod hp.monic hZ.monic hd
    exact ⟨ht.1,ht.2.1⟩
  let U : MonicDegK K a → MonicDegK K k := fun Z => ⟨axisD π (Z.val+X^(a+1)),hU Z⟩
  have hfib (Z : MonicDegK K a) :
      ∃ x : degreeLT K m, Z.val = (axisOneSection π a (U Z)).val + π*x.val^2 := by
    apply (axisOne_monic_fiber_iff hp hs hm (hF Z) (hF _)).mp
    have hex : ∃ Y : MonicDegK K a, axisD π (Y.val+X^(a+1)) = (U Z).val := ⟨Z,rfl⟩
    unfold axisOneSection
    rw [dite_eq_left hex]
    apply add_right_cancel (b:=axisD π (X^(a+1)))
    simpa only [← axisD_add] using hex.choose_spec.symm
  let R : MonicDegK K a → MonicDegK K k × degreeLT K m :=
    fun Z => (U Z,(hfib Z).choose)
  have hrec (Z : MonicDegK K a) :
      Z.val = (axisOneSection π a (R Z).1).val + π*(R Z).2.val^2 :=
    (hfib Z).choose_spec
  have hi : Function.Injective R := by
    intro Z W h
    apply Subtype.ext
    rw [hrec Z,h,hrec W]
  have hcard : Fintype.card (MonicDegK K a) =
      Fintype.card (MonicDegK K k × degreeLT K m) := by
    rw [Fintype.card_prod,card_monicDegK,card_monicDegK,card_degreeLTK,← pow_add,
      show k+m=a by omega]
  let e := Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩)
  refine ⟨e.symm,?_⟩
  intro V x
  have hv : R (e.symm (V,x)) = (V,x) := e.apply_symm_apply _
  refine ⟨congrArg (fun z => z.1.val) hv,?_⟩
  exact (hrec _).trans (by rw [hv])

set_option maxHeartbeats 4000000 in
theorem axisOne_section_spec (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a) (hk : r+a = 2*k) (U : MonicDegK K k) :
    axisD π ((axisOneSection π a U).val+X^(a+1)) = U.val := by
  obtain ⟨e,he⟩ := axisOne_single_equiv hp hs hm hk
  obtain ⟨hx,hy⟩ := he U 0
  simpa only [hy,Submodule.coe_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hx

set_option maxHeartbeats 4000000 in
def axisOneFibreStart (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : K[X] :=
  s^2*Q*(axisOneSection π a U).val + (compactAxisLift (s^2*Q) h M).2

set_option maxHeartbeats 4000000 in
def axisOneFibreF (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) (x : K[X]) : K[X] :=
  axisOneFibreStart s Q h M π a U + s^2*Q*π*x^2

set_option maxHeartbeats 4000000 in
def axisOneFrozen (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let D := s^2*Q
  let e := axisOneRebasedOffset s Q h M a
  let F := axisOneFibreStart s Q h M π a U
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    β D * (if π ∣ D*F*h then 0 else axisDivisorCount ρ D (longConductor π s Q e U.val)) /
      (compactWitnessDensity ρ D : ℂ)
  else 0

set_option maxHeartbeats 4000000 in
def axisOneLeaf (tag : K[X] → K[X] → ℂ) (s Q h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) : ℂ :=
  let F := axisOneFibreF s Q h M π a U x
  (muK F : ℂ) * tag M F

set_option maxHeartbeats 4000000 in
theorem axisOne_fibre_F (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    s^2*Q*((axisOneSection π a U).val+π*x^2)+(compactAxisLift (s^2*Q) h M).2 =
      axisOneFibreF s Q h M π a U x := by
  unfold axisOneFibreF axisOneFibreStart
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_fibre_mask (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    π ∣ s^2*Q*axisOneFibreF s Q h M π a U x*h ↔
      π ∣ s^2*Q*axisOneFibreStart s Q h M π a U*h := by
  unfold axisOneFibreF
  rw [mul_add,add_mul]
  exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_left π _) _) _) _)

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_factor (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a) (hk : r+a = 2*k) (U : MonicDegK K k) (x : K[X]) :
    compactSignedQ ρ β tag s Q h M ((axisOneSection π a U).val+π*x^2) π =
      axisOneFrozen ρ β s Q h M π a U * axisOneLeaf tag s Q h M π a U x := by
  have hU : axisD π (((axisOneSection π a U).val+π*x^2)+X^(a+1)) = U.val := by
    rw [add_right_comm,axisD_add_pi_mul_sq]
    exact axisOne_section_spec hp hs hm hk U
  have hc := axisOne_rebased_conductor π s Q h M
    ((axisOneSection π a U).val+π*x^2) a
  rw [hU,axisOne_fibre_F] at hc
  unfold compactSignedQ axisOneFrozen axisOneLeaf
  dsimp only
  rw [axisOne_fibre_F,← hc,axisOne_fibre_mask]
  split
  · ring
  · exact (zero_mul _).symm

set_option maxHeartbeats 4000000 in
def axisOneJointLeaf (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℂ :=
  ∑ x : degreeLT K m, axisOneLeaf tag s Q₀ h M π a U x.val *
    star (axisOneLeaf tag s Q₁ h M π a U x.val)

set_option maxHeartbeats 4000000 in
def axisOneCrossRay (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℝ :=
  (axisOneFrozen ρ β s Q₀ h M π a U * star (axisOneFrozen ρ β s Q₁ h M π a U) *
    axisOneJointLeaf tag s Q₀ Q₁ h M π a m U).re

set_option maxHeartbeats 4000000 in
theorem axisOne_pair_signed (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a) (hk : r+a = 2*k) :
    (∑ Z : MonicDegK K a, (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re) =
      ∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s Q₀ Q₁ h M π a m U := by
  obtain ⟨e,he⟩ := axisOne_single_equiv hp hs hm hk
  rw [← e.sum_comp (fun Z => (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re),Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [axisOneCrossRay,axisOneJointLeaf,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [(he U x).2,axisOne_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    axisOne_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul]
  apply congrArg Complex.re
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_cross_support {ρ : Fin J → ℕ} {β : K[X] → ℂ}
    {tag : K[X] → K[X] → ℂ} {s Q₀ Q₁ h M : K[X]} {U : MonicDegK K k}
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (hn : axisOneCrossRay ρ β tag s Q₀ Q₁ h M π a m U ≠ 0) :
    ∃ x : degreeLT K m, ∃ Z : MonicDegK K a,
      Z.val = (axisOneSection π a U).val + π*x.val^2 ∧
      compactSignedQ ρ β tag s Q₀ h M Z.val π ≠ 0 ∧
      compactSignedQ ρ β tag s Q₁ h M Z.val π ≠ 0 := by
  obtain ⟨e,he⟩ := axisOne_single_equiv hp hs hm hk
  by_contra hbad
  apply hn
  rw [axisOneCrossRay,axisOneJointLeaf,mul_sum,Complex.re_sum]
  refine sum_eq_zero fun x _ => ?_
  have ht : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π *
      star (compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π) = 0 := by
    by_cases hz : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π = 0
    · rw [hz,zero_mul]
    · have hz' : compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π = 0 := by
        by_contra hh
        exact hbad ⟨x,e (U,x),(he U x).2,hz,hh⟩
      rw [hz',star_zero,mul_zero]
  rw [(he U x).2,axisOne_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    axisOne_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul] at ht
  refine Eq.trans ?_ (congrArg Complex.re ht)
  apply congrArg Complex.re
  ring

variable {b : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_cross_point (ρ : Fin J → ℕ) (d r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (h : K[X]) (s : MonicDegK K b) (M : MonicDegK K l) (Z : MonicDegK K a)
    (u : degreeLT K l) (π : K[X]) :
    compactBlockWeight K d l a r b *
      compactBlockCross ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,Z,u,π⟩ =
      (∑ Q₀ ∈ compactQClass M u (d-2*b), ∑ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (compactSignedQ ρ β tag s.val Q₀.val h M.val Z.val π *
          star (compactSignedQ ρ β tag s.val Q₁.val h M.val Z.val π)).re) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  unfold compactBlockWeight compactBlockCross
  dsimp only
  rw [div_mul_div_comm, sq,show ∀ x y : ℝ, x * (y*y) = y * (x*y) by intros; ring]
  exact mul_div_mul_left _ _ (pow_pos hq _).ne'

set_option maxHeartbeats 4000000 in
def axisOneOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℝ :=
  ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ M : MonicDegK K l, ∑ u : degreeLT K l,
    ∑ π ∈ monicIrredFinsetK K r, ∑ Q₀ ∈ compactQClass M u (d-2*b),
      ∑ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          axisOneCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U) /
          ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l))

set_option maxHeartbeats 4000000 in
theorem axisOne_cross_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (hm : r+2*m = a) (hk : r+a = 2*k) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockCross ρ d β tag h i) =
      axisOneOffDiagonal ρ S d l a r k m β tag h := by
  rw [compactAxisBlocks,sum_sigma,axisOneOffDiagonal]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun M _ => ?_
  simp only [sum_product,compact_cross_point,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun π hπ => ?_
  obtain ⟨hp,hd,hi⟩ := mem_monicIrredFinsetK.mp hπ
  rw [sum_comm]
  refine sum_congr rfl fun Q₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q₁ _ => ?_
  rw [← sum_div,← sum_div]
  exact congrArg (fun x : ℝ => x / _)
    (axisOne_pair_signed ρ β tag s.val Q₀.val Q₁.val h M.val
      ⟨hd,hp⟩ hi.squarefree hm hk)

end
end SuperPolyChar2.Part64

end Part64AxisOneOffDiagonal

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneCollision. See entry for licenses and changes.
section Part64AxisOneCollision
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s Q h M Z : K[X]} {J r k a l t : ℕ} {ρ : Fin J → ℕ}
  {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
theorem axisOne_rebased_det (s Q₀ Q₁ h M π : K[X]) (a : ℕ) :
    Q₁*axisD (π*Q₀) (axisOneRebasedOffset s Q₀ h M a) -
      Q₀*axisD (π*Q₁) (axisOneRebasedOffset s Q₁ h M a) =
      compactAxisSignedDet s Q₀ Q₁ h M π := by
  have hc (Q : K[X]) :
      axisD (π*Q) (axisOneRebasedOffset s Q h M a) =
        axisD (π*Q) (compactAxisLift (s^2*Q) h M).2-s*Q*axisD π (X^(a+1)) := by
    have he := axisOne_conductor_rebase π s Q (compactAxisLift (s^2*Q) h M).2 0 (X^(a+1))
    simp only [longConductor,zero_add,mul_zero] at he
    exact eq_sub_of_add_eq (by rw [add_comm]; exact he)
  rw [hc,hc]
  unfold compactAxisSignedDet compactAxisSignedE
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_degree {Q : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π) (hQ : IsMonicOfDegree Q t)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) (U : MonicDegK K k) :
    IsMonicOfDegree (longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val)
      (s.natDegree+t+k) := by
  have hc := (compact_signed_support hi hn).2.1
  have hh' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by rwa [hQ.natDegree_eq]
  have he := (axisOne_rebased_lift hs hQ.monic hM hc hh').2
  rw [← hQ.natDegree_eq]
  exact compact_axis_conductor_degree (a:=a+1) hs hQ.monic hπ U (by omega) he

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_det_degree {Q₀ Q₁ : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) :
    (compactAxisSignedDet s Q₀ Q₁ h M π).natDegree ≤ t+(s.natDegree+t+k) := by
  let U : MonicDegK K k := ⟨X^k,monic_X_pow k,natDegree_X_pow k⟩
  have hc₀ := axisOne_signed_degree hM hs hπ hi h₀ hn₀ hh hk U
  have hc₁ := axisOne_signed_degree hM hs hπ hi h₁ hn₁ hh hk U
  have he : compactAxisSignedDet s Q₀ Q₁ h M π =
      Q₁ * longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val -
        Q₀ * longConductor π s Q₁ (axisOneRebasedOffset s Q₁ h M a) U.val := by
    rw [← axisOne_rebased_det (a:=a)]
    unfold longConductor
    ring
  rw [he]
  refine (natDegree_sub_le _ _).trans ?_
  rw [h₁.monic.natDegree_mul hc₀.monic,h₀.monic.natDegree_mul hc₁.monic,
    h₁.natDegree_eq,h₀.natDegree_eq,hc₀.natDegree_eq,hc₁.natDegree_eq,max_self]

set_option maxHeartbeats 4000000 in
def axisOneSignedCollision (s Q₀ Q₁ h M π : K[X]) (a j k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U => ∃ P ∈ monicIrredFinsetK K j, ¬ P ∣ s^2*Q₀ ∧
    P ∣ longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val ∧
    P ∣ longConductor π s Q₁ (axisOneRebasedOffset s Q₁ h M a) U.val

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_collision_bound {Q₀ Q₁ : K[X]} {j : ℕ}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hne : Q₀ ≠ Q₁)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) (hj : 0 < j) (hj' : j ≤ k) :
    (axisOneSignedCollision s Q₀ Q₁ h M π a j k).card ≤
      (t+(s.natDegree+t+k))/j * qK K^(k-j) := by
  let Δ := compactAxisSignedDet s Q₀ Q₁ h M π
  let R := ((monicIrredFinsetK K j).filter (fun P => P ∣ Δ)).filter
    (fun P => ¬ P ∣ s^2*Q₀)
  let T := fun P : K[X] => (univ : Finset (MonicDegK K k)).filter fun U =>
    P ∣ longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val
  have hΔ : Δ ≠ 0 := compact_signed_det_ne hM.monic hi h₀ h₁ hne hn₀
  have hdeg : Δ.natDegree ≤ t+(s.natDegree+t+k) :=
    axisOne_signed_det_degree hM hs hπ hi h₀ h₁ hn₀ hn₁ hh hk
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
  have hsub : axisOneSignedCollision s Q₀ Q₁ h M π a j k ⊆ R.biUnion T := by
    intro U hU
    obtain ⟨P,hP,hd,hu,hv⟩ := (mem_filter.mp hU).2
    have hp : P ∣ Δ := by
      unfold Δ
      rw [← axisOne_rebased_det (a:=a)]
      exact longConductor_shared_dvd hu hv
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hp⟩,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl hT,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hR

end
end SuperPolyChar2.Part64

end Part64AxisOneCollision

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneSignedThick. See entry for licenses and changes.
section Part64AxisOneSignedThick
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

variable [CharP K 2] {s Q M π h Z : K[X]} {J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
def axisOneThickRows (ρ : Fin J → ℕ) (s Q h M π : K[X]) (a k H : ℕ) :
    Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let C := longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val
    axisDivisorCount ρ (s^2*Q) C ≠ 0 ∧ H < (sqfullPartK C).natDegree

set_option maxHeartbeats 4000000 in
theorem axisOne_thick_rows_bound
    (hs : s.Monic) (hQ : IsMonicOfDegree Q t) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hn : compactSignedQ ρ β tag s Q h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hk : r+a = 2*k) (hm : k = r+m)
    (hρ : ∀ i, 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (axisOneThickRows ρ s Q h M π a k H).card ≤
      (k+1)*qK K^(k+s.natDegree-H/3) := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hi hn
  let e := axisOneRebasedOffset s Q h M a
  have hhe : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by rwa [hQ.natDegree_eq]
  obtain ⟨hl,he⟩ := axisOne_rebased_lift hs hQ.monic hM hc hhe
  have hunit : IsCoprime (axisD (π*Q) e) Q := by
    simpa only [longConductor,mul_zero,zero_add,e] using
      (longConductor_coprime 0 hl hsq hp hd.of_mul_left_left.of_mul_left_right).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  have hC := compact_axis_conductor_degree (a:=a+1) hs hQ.monic hπ U (by omega) he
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
end SuperPolyChar2.Part64

end Part64AxisOneSignedThick

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneMarkers. See entry for licenses and changes.
section Part64AxisOneMarkers
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite62x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s h M π : K[X]} {Q : Fin 2 → K[X]} {k J t l r a m v H : ℕ}
  {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

set_option maxHeartbeats 4000000 in
def axisOneCrossBad (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m k H : ℕ) (j₀ : Fin J) : Finset (MonicDegK K k) :=
  ((axisOneThickRows ρ s (Q 0) h M π a k H ∪
    axisOneThickRows ρ s (Q 1) h M π a k H) ∪
    axisOneSignedCollision s (Q 0) (Q 1) h M π a (ρ j₀) k).filter fun U =>
      axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0

set_option maxHeartbeats 4000000 in
theorem axisOne_cross_bad_bound (j₀ : Fin J) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, H < ρ i ∧ 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3 ≤ r+v) :
    (axisOneCrossBad ρ β tag s Q h M π a m k H j₀).card ≤
      2*((k+1)*qK K^(k+s.natDegree-H/3)) +
        (t+(s.natDegree+t+k))/(ρ j₀) * qK K^(k-ρ j₀) := by
  by_cases he : (axisOneCrossBad ρ β tag s Q h M π a m k H j₀).Nonempty
  · obtain ⟨U,hU⟩ := he
    obtain ⟨_,Z,_,h₀,h₁⟩ := axisOne_cross_support hπ hi.squarefree hm hk (mem_filter.mp hU).2
    have heq : k = r+m := by omega
    have h₀' := axisOne_thick_rows_bound hs (hQ 0) hM hπ hi h₀ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have h₁' := axisOne_thick_rows_bound hs (hQ 1) hM hπ hi h₁ hh hk heq
      (fun i => (hρ i).2) ht hb hH hv
    have hj := hρ j₀
    have hcoll := axisOne_signed_collision_bound (j:=ρ j₀) hM hs hπ hi (hQ 0) (hQ 1)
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
    (hn : compactSignedQ ρ β tag s G h M Z π ≠ 0) (hU : axisD π (Z+X^(a+1)) = U.val) :
    axisDivisorCount ρ (s^2*G)
      (longConductor π s G (axisOneRebasedOffset s G h M a) U.val) ≠ 0 := by
  rw [← hU,axisOne_rebased_conductor]
  intro hz
  unfold compactSignedQ at hn
  dsimp only at hn
  split at hn
  · simp only [hz,ite_self,mul_zero,zero_div,ne_eq,not_true_eq_false] at hn
  · exact hn rfl

set_option maxHeartbeats 4000000 in
theorem axisOne_good_row_markers (j₀ : Fin J)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, H < ρ i ∧ ρ i < r)
    {U : MonicDegK K k}
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (hg : U ∉ axisOneCrossBad ρ β tag s Q h M π a m k H j₀) :
    let D := fun i => longConductor π s (Q i) (axisOneRebasedOffset s (Q i) h M a) U.val
    ∃ P : Fin 2 → Fin J → K[X],
      (∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧ P i j ∣ D i ∧ ¬ (P i j)^2 ∣ D i) ∧
      ¬ P 0 j₀ ∣ D 1 ∧ ¬ P 0 j₀ ∣ π*s*Q 0 ∧
      (∀ i, (sqfullPartK (D i)).natDegree ≤ H) := by
  intro D
  obtain ⟨x,Z,hZ,h₀,h₁⟩ := axisOne_cross_support hπ hi.squarefree hm hk hn
  have hU : axisD π (Z.val+X^(a+1)) = U.val := by
    rw [hZ,add_right_comm,axisD_add_pi_mul_sq]
    exact axisOne_section_spec hπ hi.squarefree hm hk U
  have hsup (i : Fin 2) : compactSignedQ ρ β tag s (Q i) h M Z.val π ≠ 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
  have hcount (i) : axisDivisorCount ρ (s^2*Q i) (D i) ≠ 0 :=
    compact_signed_witness_of_support (hsup i) hU
  have hmon (i) : (D i).Monic := by
    exact (axisOne_signed_degree hM hs hπ hi (hQ i) (hsup i) hh hk U).monic
  have hthin (i) : (sqfullPartK (D i)).natDegree ≤ H := by
    by_contra! hbad
    have hthick : U ∈ axisOneThickRows ρ s (Q i) h M π a k H :=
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
end SuperPolyChar2.Part64

end Part64AxisOneMarkers

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneFrobenius. See entry for licenses and changes.
section Part64AxisOneFrobenius
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part39a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite62x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s h M : K[X]} {J r k m a l t H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ}
  {tag : K[X] → K[X] → ℂ} {U : MonicDegK K k}

set_option maxHeartbeats 4000000 in
theorem axisOne_cross_frozen {Q : Fin 2 → K[X]}
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0) :
    ∀ i, axisOneFrozen ρ β s (Q i) h M π a U ≠ 0 := by
  intro i hn'
  apply hn
  unfold axisOneCrossRay
  fin_cases i
  · rw [show axisOneFrozen ρ β s (Q 0) h M π a U = 0 from hn',zero_mul,zero_mul,
      Complex.zero_re]
  · rw [show axisOneFrozen ρ β s (Q 1) h M π a U = 0 from hn',star_zero,mul_zero,zero_mul,
      Complex.zero_re]

set_option maxHeartbeats 4000000 in
theorem axisOne_frozen_stats {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hn : axisOneFrozen ρ β s Q h M π a U ≠ 0) :
    Squarefree Q ∧ ¬ π ∣ Q ∧ ¬ π ∣ axisOneFibreStart s Q h M π a U ∧
    IsCoprime (s^2*Q) (axisOneRebasedOffset s Q h M a) ∧
    (axisOneRebasedOffset s Q h M a).degree < ((2*s.natDegree+Q.natDegree+(a+1):ℕ):WithBot ℕ) := by
  unfold axisOneFrozen at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*axisOneFibreStart s Q h M π a U*h := by
      intro hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    obtain ⟨hlift,he⟩ := axisOne_rebased_lift hs hQ hM hu.2.1 hh
    have hc := hu.2.2.of_mul_left_left.add_mul_left_right
      ((compactAxisLift (s^2*Q) h M).1+M*X^(a+1))
    rw [add_comm,← hlift] at hc
    exact ⟨hu.1,fun ht => hd (dvd_mul_of_dvd_right ht _),
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      hc.of_mul_right_right,he⟩
  · exact False.elim (hn rfl)

set_option maxHeartbeats 4000000 in
theorem axisOne_fibre_conductor (Q : K[X])
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (U : MonicDegK K k) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val =
      axisD (π*Q) (axisOneFibreStart s Q h M π a U) := by
  rw [← axisOne_section_spec hp hi.squarefree ha hk U]
  exact axisOne_rebased_conductor π s Q h M (axisOneSection π a U).val a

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
def axisOnePairC (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (i : Fin 2) : K[X] :=
  longConductor π s (Q i) (axisOneRebasedOffset s (Q i) h M a) U.val

set_option maxHeartbeats 4000000 in
theorem axisOne_good_frozen {Q : Fin 2 → K[X]} {R : K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (axisOnePairC s Q h M π a U) R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := axisOnePairC s Q h M π a U
  let Z₀ := (axisOneSection π a U).val
  let Z := Z₀+X^(a+1)
  let e := fun i => axisOneRebasedOffset s (Q i) h M a
  have hZ : IsMonicOfDegree Z (a+1) :=
    axisOne_shift_degree
      (show IsMonicOfDegree Z₀ a from
        ⟨(axisOneSection π a U).property.2,(axisOneSection π a U).property.1⟩)
      (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from ⟨natDegree_X_pow _,monic_X_pow _⟩)
  have hBase (i : Fin 2) (x : K[X]) :
      compactLowActualRow s (Q i) (e i) (Z+π*x^2) = axisOneFibreF s (Q i) h M π a U x := by
    unfold axisOneFibreF axisOneFibreStart compactLowActualRow e Z Z₀ axisOneRebasedOffset
    have hz := add_self_polyK (s^2*Q i*X^(a+1))
    linear_combination hz
  have hBase₀ (i : Fin 2) :
      compactLowActualRow s (Q i) (e i) Z = axisOneFibreStart s (Q i) h M π a U := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero,axisOneFibreF] using hBase i 0
  have hstat (i : Fin 2) := axisOne_frozen_stats hM hs (hQ i).monic
    (by rw [(hQ i).natDegree_eq]; exact hh) (axisOne_cross_frozen (Q:=Q) hn i)
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree (a:=a+1) hs (hQ i).monic hp U (by omega) (hstat i).2.2.2.2
  have hC : (fun i => compactLowOdd π s (Q i) (e i) Z) = C := by
    funext i
    change axisD (π*Q i) (compactLowActualRow s (Q i) (e i) Z)=C i
    rw [hBase₀]
    exact (axisOne_fibre_conductor (s:=s) (h:=h) (M:=M) (Q i) hp hi ha hk U).symm
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hfit : Rf.natDegree ≤ m := by omega
  have hcut : (compactLowFreeze (fun i => compactLowOdd π s (Q i) (e i) Z) R).natDegree ≤ m := by
    rw [hC]
    exact hfit
  have hpi₀ (i : Fin 2) : ¬ π ∣ compactLowActualRow s (Q i) (e i) Z :=
    (hBase₀ i).symm ▸ (hstat i).2.2.1
  have hf := compactLow_frozen_pair_product (m:=m+1) hp hi hZ
    (by omega) (by omega) hk₀ (fun _ => s) Q e (fun _ => hs)
    (fun i => (hQ i).monic) (fun i => (hstat i).1) (fun i => (hstat i).2.1)
    hpi₀ (fun i => (hstat i).2.2.2.1) (fun i => (hstat i).2.2.2.2) hR
    (hcut.trans (Nat.le_succ m))
  have hfreeze := hf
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
    ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := by
    have hle : m - Rf.natDegree ≤ m + 1 - Rf.natDegree := by omega
    let y : degreeLT K (m+1-Rf.natDegree) := ⟨x.val,
      Polynomial.mem_degreeLT.mpr
        ((Polynomial.mem_degreeLT.mp x.property).trans_le (by exact_mod_cast hle))⟩
    have hy := hSign y
    change (∏ i, (muK (compactLowActualRow s (Q i) (e i)
      (Z+π*(w.val+Rf*x.val)^2)):ℝ)) = b*g x at hy
    simp only [hBase] at hy
    exact hy
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

set_option maxHeartbeats 4000000 in
def axisOneGated (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ axisOneFibreF s (Q 0) h M π a U x ∧
      E₁ ∣ axisOneFibreF s (Q 1) h M π a U x then
     ∏ i, (muK (axisOneFibreF s (Q i) h M π a U x):ℝ)
  else 0

set_option maxHeartbeats 4000000 in
theorem axisOne_tag_period (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    {E R : K[X]} (hE : E ∣ R) (w x : K[X]) :
    E ∣ axisOneFibreF s Q h M π a U (w+R*x) ↔
      E ∣ axisOneFibreF s Q h M π a U w := by
  have hh : axisOneFibreF s Q h M π a U (w+R*x) =
      axisOneFibreF s Q h M π a U w+R*(R*(s^2*Q*π*x^2)) := by
    unfold axisOneFibreF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

set_option maxHeartbeats 4000000 in
private theorem axisOne_gated_from_classes {Q : Fin 2 → K[X]} {Rf E₀ E₁ : K[X]}
    (H v J : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀ ∣ Rf) (h₁ : E₁ ∣ Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val| ≤
      (qK K:ℝ)^m * compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,← div_le_iff₀ (pow_pos hq m),← abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit
    (axisOneGated s Q h M π a U E₀ E₁) _ ?_
  intro w
  simp only [axisOneGated,axisOne_tag_period s (Q 0) h M π a U h₀,
    axisOne_tag_period s (Q 1) h M π a U h₁]
  by_cases hg : E₀ ∣ axisOneFibreF s (Q 0) h M π a U w.val ∧
      E₁ ∣ axisOneFibreF s (Q 1) h M π a U w.val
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
private theorem axisOne_gated_expand (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) :
    axisOneLeaf (compactAxisShortTag L γ) s (Q 0) h M π a U x *
      star (axisOneLeaf (compactAxisShortTag L γ) s (Q 1) h M π a U x) =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        (axisOneGated s Q h M π a U E₀ E₁ x:ℂ) := by
  unfold axisOneLeaf compactAxisShortTag
  dsimp only
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs; rw [mul_sum]
  conv_lhs => rhs; rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl fun E₀ _ => ?_
  refine sum_congr rfl fun E₁ _ => ?_
  by_cases h₀ : E₀ ∣ axisOneFibreF s (Q 0) h M π a U x <;>
    by_cases h₁ : E₁ ∣ axisOneFibreF s (Q 1) h M π a U x <;>
      simp [axisOneGated,h₀,h₁,Fin.prod_univ_two]
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_gated_identity (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) :
    axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        ((∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val : ℝ) : ℂ) := by
  unfold axisOneJointLeaf
  simp_rw [axisOne_gated_expand L γ s Q h M π a U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

set_option maxHeartbeats 4000000 in
private theorem axisOne_gated_norm (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀ ∈ L M, ∀ E₁ ∈ L M,
      |∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val| ≤ B) :
    ‖axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U‖ ≤
      (∑ E ∈ L M, ‖γ M E‖)^2 * B := by
  rw [axisOne_gated_identity L γ s Q h M π a m U,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem axisOne_tag_congr (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (Q : Fin 2 → K[X]) (a m : ℕ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    axisOneJointLeaf tag s (Q 0) (Q 1) h M π a m U =
      axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U := by
  have he (i : Fin 2) (x : K[X]) :
      axisOneLeaf tag s (Q i) h M π a U x =
        axisOneLeaf (compactAxisShortTag L γ) s (Q i) h M π a U x := by
    by_cases hz : axisOneFibreF s (Q i) h M π a U x = 0
    · simp [axisOneLeaf,hz,muK_zero]
    · simp only [axisOneLeaf,hTag _ hz]
  simp only [axisOneJointLeaf,he]

set_option maxHeartbeats 4000000 in
theorem axisOne_good_ray {Q : Fin 2 → K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H) :
    |axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖axisOneFrozen ρ β s (Q 0) h M π a U‖ * ‖axisOneFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * ((qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))) := by
  unfold axisOneCrossRay
  rw [axisOne_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply axisOne_gated_norm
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
  let C := axisOnePairC s Q h M π a U
  have hRf := compactLowFreeze_monic C hR
  have hfit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C hR hRh hfull).trans (by omega)
  have hd : R ∣ compactLowFreeze C R := dvd_lcm_right ..
  exact axisOne_gated_from_classes H (ρ j₀) J hRf hfit
    ((dvd_lcm_left ..).trans hd) ((dvd_lcm_right ..).trans hd)
    (axisOne_good_frozen j₀ hρ hM hs hQ hp hi ha hk hk₀ hH hh hn P hmark hiso
      hunit hfull hR hRh hrow hshort hbox ht)

set_option maxHeartbeats 4000000 in
theorem axisOne_plain_ray (Q : Fin 2 → K[X]) (a m : ℕ) (U : MonicDegK K k)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    |axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖axisOneFrozen ρ β s (Q 0) h M π a U‖ * ‖axisOneFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * (qK K:ℝ)^m) := by
  unfold axisOneCrossRay
  rw [axisOne_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply axisOne_gated_norm
  intro E₀ _ E₁ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : degreeLT K m, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      unfold axisOneGated
      split
      · rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        exact_mod_cast abs_muK_le_one _
      · simp
    _ = _ := by simp [card_degreeLTK]

end
end SuperPolyChar2.Part64

end Part64AxisOneFrobenius

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneUniformPair. See entry for licenses and changes.
section Part64AxisOneUniformPair
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite62x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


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
theorem axisOne_uniform_pair (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖axisOneFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * (compactAxisGain (qK K) J H (ρ j₀) +
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H : ℝ) / (qK K:ℝ)^k)) := by
  have hj := hρ j₀
  have hbad := axisOne_cross_bad_bound j₀ β tag hs hQ hne hM hπ hi hh hm hk
    (H:=H) (fun i => by have := hρ i; omega) ht hb (by omega) (by omega)
  have hg := compact_axis_gain_nonneg (qK K) J H (ρ j₀)
  have hγ : 0 ≤ ∑ E ∈ L M, ‖γ M E‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine compact_axis_cross_sum_bound (m:=m) _ (axisOneCrossBad ρ β tag s Q h M π a m k H j₀)
    (by positivity) hg (by omega) hbad ?_ ?_
  · intro U hn
    exact (axisOne_plain_ray (ρ:=ρ) (β:=β) (s:=s) (h:=h) (π:=π) Q a m U L γ hTag).trans
      (compact_axis_ray_envelope (A:=(qK K:ℝ)^m) (norm_nonneg _) (norm_nonneg _) hγ
        (by positivity) (hW U hn 0) (hW U hn 1) hG)
  · intro U hn hgood
    obtain ⟨P,hmark,hiso,hunit,hfull⟩ := axisOne_good_row_markers j₀ hs hQ hM hπ hi
      hh hm hk (H:=H) (fun i => by have := hρ i; omega) hn hgood
    have hp := axisOne_good_ray j₀ hinj hM hs hQ hπ hi hm hk (by omega) hH hh hn
      P hmark hiso hunit hfull (by omega) (fun j => by have := hρ j; omega) (by omega)
      (by omega) L γ hTag hL
    exact hp.trans (compact_axis_ray_envelope (A:=(qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))
      (norm_nonneg _) (norm_nonneg _) hγ (by positivity) (hW U hn 0) (hW U hn 1) hG)

set_option maxHeartbeats 4000000 in
theorem axisOne_scheduled_pair {D d n : ℕ} (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (n+2)) (hn : 2 ≤ n) (hd : 2*s.natDegree+t=d)
    (hn' : d+l+a=n+1) (hb : s.natDegree ≤ (Nat.clog 2 n)^2)
    (hm : r+2*m=a) (hk : r+a=2*k)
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
    (hW : ∀ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖axisOneFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * ((qK K:ℝ)^D)⁻¹) := by
  have ht' : (∑ i, ρ i) = 2*s.natDegree+t+r+v := by rw [hd]; exact ht
  have hρ' (i) := (hsch r d (ρ i) hz (hρ i).1).1
  have hfull (i) : 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hy := hρ i
    exact ⟨hρ' i,hy.2.1,by omega⟩
  have hhh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1) := by
    rwa [show 2*s.natDegree+t+l+a+1=n+2 by omega]
  have hx := axisOne_uniform_pair j₀ hinj hs hQ hne hM hπ hi hhh hm hk hfull ht'
    (by omega) hH hv L γ hTag hL hW hG
  have hj := hfull j₀
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact compact_axis_pair_exponential hq hn (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (by omega) hpoly

end
end SuperPolyChar2.Part64

end Part64AxisOneUniformPair

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneOuter. See entry for licenses and changes.
section Part64AxisOneOuter
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite62x11 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h M π : K[X]} {d l a J k r m n v H D C z : ℕ} {ρ : Fin J → ℕ}
set_option maxHeartbeats 4000000 in
private theorem compact_axis_pair_sum_le {ι : Type*} [DecidableEq ι] (R : Finset ι)
    (f : ι → ι → ℝ) {N B V : ℝ} (hN : 0 < N) (hR : (R.card:ℝ) = N)
    (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ R, ∀ j ∈ R.erase i, f i j ≤ B) :
    (∑ i ∈ R, ∑ j ∈ R.erase i, f i j / (V*N)) ≤ N/V*B := by
  have hu : (∑ i ∈ R, ∑ j ∈ R.erase i, f i j) ≤ N * (N * B) := by
    have hlt (i) (hi : i ∈ R) : (∑ j ∈ R.erase i, f i j) ≤ N*B := by
      refine (sum_le_sum (hf i hi)).trans ?_
      rw [sum_const,nsmul_eq_mul,← hR]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset i R))) hB
    refine (sum_le_sum hlt).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hR]
  simp_rw [← sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V, mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

set_option maxHeartbeats 4000000 in
theorem axisOne_outer_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ b ∈ S, ∀ (s : MonicDegK K b) (M : MonicDegK K l)
      (u : degreeLT K l), ∀ π ∈ monicIrredFinsetK K r,
      ∀ Q₀ ∈ compactQClass M u (d-2*b), ∀ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          axisOneCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U)
          ≤ (qK K:ℝ)^a * B) :
    axisOneOffDiagonal ρ S d l a r k m β tag h ≤ 2 * B := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_block_mass K S d l a r ht hr).2 hB)
  rw [axisOneOffDiagonal,compactAxisBlocks,sum_sigma,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun M _ => ?_
  rw [sum_product]
  simp only [sum_product]
  have hb' := ht b hb
  have hQ (u : degreeLT K l) : ((compactQClass M u (d-2*b)).card:ℝ) =
        (qK K:ℝ)^(d-2*b-l) := by
    rw [compact_Q_class_card M u (by omega),Nat.cast_pow]
  rw [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun π hπ => ?_
  let R := compactQClass M u (d-2*b)
  let f := fun Q₀ Q₁ : MonicDegK K (d-2*b) =>
    ∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U
  refine (compact_axis_pair_sum_le R f (pow_pos hq _) (hQ u)
    (mul_nonneg (pow_nonneg hq.le a) hB)
    (show 0 ≤ (qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) by positivity) (hpair b hb s M u π hπ)).trans_eq ?_
  unfold compactBlockWeight
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_frozen_norm_le (β : K[X] → ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hh : IsMonicOfDegree h (n+2))
    (hk : r+a = 2*k) (hr : r+2≤ a) (hn : 4 ≤ n)
    (he : (s^2*Q).natDegree+l+a = n+1)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    ‖axisOneFrozen ρ β s Q h M π a U‖ ≤ ‖β (s^2*Q)‖*(n:ℝ)^(3*J) := by
  have hd := ((hs.pow 2).mul hQ).ne_zero
  have hp := compact_axis_density_lower hd hn ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (by omega : (s^2*Q).natDegree ≤ n)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  unfold axisOneFrozen
  dsimp only
  split
  · rename_i hgate
    have hde : (s^2*Q).natDegree=2*s.natDegree+Q.natDegree := by
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
    have hhe : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by
      rwa [← hde,he]
    have he' := (axisOne_rebased_lift hs hQ hM hgate.2.1 hhe).2
    rw [hde] at he
    have hC := compact_axis_conductor_degree (a:=a+1) hs hQ hπ U (by omega) he'
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
      div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hpp (by positivity)
      (by positivity)
    split
    · rw [norm_zero]; positivity
    · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
        (fun _ => (Nat.div_le_self _ _).trans (by omega)) _
  · rw [norm_zero]; positivity

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_cross_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hh : IsMonicOfDegree h (n+2)) (hn : 4 ≤ n) (hn' : d+l+a=n+1)
    (hm : r+2*m=a) (hk : r+a=2*k) (hz : 16*n/J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ M F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hγ : ∀ M, ∀ E ∈ L M,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    {R t : ℝ} (hR : 0 < R) (ht' : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ f : K[X], f.Monic → f.natDegree ≤ n → compactDivisorMass f ≤ R)
    (hshort : 2*z ≤ H) :
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let W := R^C*(n:ℝ)^(3*J)
    let G := t*R^(2*C)
    compactAxisSignedCross ρ S d l a r β tag h ≤
      2*(W^2*G^2*((qK K:ℝ)^D)⁻¹) := by
  intro S W G
  have h0 := hρ j₀
  have hr : 0 < r := by omega
  have hrr : r+2≤ a := by omega
  have hsize : z ≤ n := by
    have h' := (hsch r d _ hz h0.2.1).1
    omega
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    exact ⟨hi.1,by omega,(hsch r d _ hz hi.2.1).2⟩
  rw [compactAxisSignedCross,axisOne_cross_identity ρ S d l β tag h hm hk]
  refine axisOne_outer_bound ρ S d l a r k m β tag h
    (fun b hb => (mem_filter.mp hb).2) hr (by positivity) ?_
  intro b hb s M u π hπ Q₀ _ Q₁ hQ
  have hb' := (mem_filter.mp hb).2
  have hbs : s.val.natDegree ≤ (Nat.clog 2 n)^2 := by
    rw [s.property.2]
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hd : 2*s.val.natDegree+(d-2*b) = d := by rw [s.property.2]; omega
  let Q : Fin 2 → K[X] := ![Q₀.val,Q₁.val]
  have hQm (i : Fin 2) : IsMonicOfDegree (Q i) (d-2*b) := by
    fin_cases i
    · exact ⟨Q₀.property.2,Q₀.property.1⟩
    · exact ⟨Q₁.property.2,Q₁.property.1⟩
  have hne : Q 0 ≠ Q 1 := fun he => (mem_erase.mp hQ).1 (Subtype.ext he.symm)
  have hM : IsMonicOfDegree M.val l := ⟨M.property.2,M.property.1⟩
  obtain ⟨hpm,hpd,hpi⟩ := mem_monicIrredFinsetK.mp hπ
  have hpm' : IsMonicOfDegree π r := ⟨hpd,hpm⟩
  have hG : (∑ E ∈ L M.val, ‖γ M.val E‖) ≤ G := by
    have hE (E) (hE : E ∈ L M.val) : compactDivisorMass E ≤ R :=
      hτ E (hL _ E hE).1 ((hL _ E hE).2.trans hsize)
    refine (compact_axis_short_tag_norm _ γ
      (hτ M.val M.property.1 (by rw [M.property.2]; omega)) hE (hγ M.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard := compact_axis_label_card (L M.val) (fun E hE => (hL _ E hE).2)
    exact (show ((L M.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht'
  have hW (U : MonicDegK K k) (i) :
      ‖axisOneFrozen ρ β s.val (Q i) h M.val π a U‖ ≤ W := by
    have hDg : (s.val^2*Q i).natDegree = d := by
      rw [(s.property.1.pow 2).natDegree_mul (hQm i).monic,natDegree_pow,(hQm i).natDegree_eq,hd]
    have hDm := (s.property.1.pow 2).mul (hQm i).monic
    refine (axisOne_frozen_norm_le β U s.property.1 (hQm i).monic hM hpm' hh
      hk hrr hn (by rwa [hDg]) hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,hDm,hDg⟩).trans
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hτ _ hDm (by omega)) _)) (by positivity)
  exact (le_abs_self _).trans (axisOne_scheduled_pair j₀ hinj s.property.1 hQm hne
    hM hpm' hpi hh (by omega) hd hn' hbs hm hk hz (fun i => (hρ i).2) ht
    hH hv hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1,(Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)

end
end SuperPolyChar2.Part64

end Part64AxisOneOuter

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneMask. See entry for licenses and changes.
section Part64AxisOneMask
namespace SuperPolyChar2.Part64
open Polynomial Part63 Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section
noncomputable local instance localFinite62x12 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem axis_mask_sum_bound {I : Type*} (A B : Finset I) (Y Z : I → ℂ)
    (hBA : B ⊆ A) (he : ∀ i ∈ A, i ∉ B → Y i = Z i)
    {R : ℝ} (hR : 0 ≤ R) (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) (hZ : ∀ i ∈ A, ‖Z i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤ ‖∑ i ∈ A, Z i‖^2 + 4 * A.card * B.card * R^2 := by
  have h1 : ‖∑ i ∈ A, Y i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hY
  have h2 : ‖∑ i ∈ A, Z i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hZ
  have hdiff : ‖∑ i ∈ A, Y i‖ - ‖∑ i ∈ A, Z i‖ ≤ B.card * (2 * R) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← sum_sub_distrib, ← sum_subset hBA (by
      intro i hi hni
      exact sub_eq_zero.mpr (he i hi hni))]
    refine (norm_sum_le _ _).trans ?_
    have hu (i : I) (hi : i ∈ B) : ‖Y i - Z i‖ ≤ 2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hY i (hBA hi)) (hZ i (hBA hi)))
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hu
  have h := mul_le_mul hdiff (add_le_add h1 h2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  linarith only [h]

set_option maxHeartbeats 4000000 in
private theorem axis_mask_offdiag {I : Type*} [DecidableEq I] (A : Finset I) (Y : I → ℂ)
    {R : ℝ} (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, (Y i * star (Y j)).re) + A.card * R^2 := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm, star_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add A _ hi, ← hnorm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hY i hi) 2)

variable {K : Type*} [Field K] [Fintype K] {D h M F e : K[X]} {r a : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_mask_point
    (hD : D ≠ 0) (hM : M ≠ 0) (hh : h ≠ 0) (hF : F ≠ 0) (hr : 0 < r)
    (Z : K[X] → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ‖Z π‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (D.natDegree+h.natDegree+M.natDegree+F.natDegree) / r
    ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*F*h then 0 else Z π) - p)‖^2 ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π - p) * star (Z τ - p)).re) +
      (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  let A := monicIrredFinsetK K r
  let bad := A.filter fun π => π ∣ D*h*M*F
  let Y := fun π => (if π ∣ D*F*h then 0 else Z π) - p
  let W := fun π => if ¬ π ∣ D*h*M then Z π - p else 0
  have hbw : bad.card ≤ B := by
    have hx := Part33a.card_irred_dvd_le (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hh) hM) hF) hr
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hD hh) hM) hF,
      natDegree_mul (mul_ne_zero hD hh) hM, natDegree_mul hD hh] at hx
    exact hx
  have heq (π : K[X]) (hπ : π ∈ A) (hne : π ∉ bad) : Y π = W π := by
    have hx : ¬ π ∣ D*h*M*F := fun hd => hne (mem_filter.mpr ⟨hπ,hd⟩)
    have h1 : ¬ π ∣ D*F*h := fun hd =>
      hx ((hd.trans (dvd_mul_right (D*F*h) M)).trans (dvd_of_eq (by ring)))
    have h2 : ¬ π ∣ D*h*M := fun hd => hx (hd.trans (dvd_mul_right _ _))
    unfold Y W
    rw [ite_eq_right h1, ite_eq_left h2]
  have hy (π) (hπ : π ∈ A) : ‖Y π‖ ≤ L+1 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (by split; exact (norm_zero.trans_le hL); exact hZ π hπ) hp
  have hz (π) (hπ : π ∈ A) : ‖Z π-p‖ ≤ L+1 :=
    (norm_sub_le _ _).trans (add_le_add (hZ π hπ) hp)
  have hw (π) (hπ : π ∈ A) : ‖W π‖ ≤ L+1 := by
    unfold W
    split
    · exact hz π hπ
    · rw [norm_zero]; positivity
  have hdrop := axis_mask_sum_bound A bad Y W (filter_subset _ _) heq (by positivity) hy hw
  have hsum : (∑ π ∈ A, W π) = ∑ π ∈ G, (Z π-p) := by
    unfold G W A
    rw [sum_filter]
  rw [hsum] at hdrop
  have hdiag := axis_mask_offdiag G (fun π => Z π-p) (fun π hπ => hz π (mem_filter.mp hπ).1)
  have hcount : (G.card:ℝ) ≤ Iq K r := by exact_mod_cast (card_filter_le _ _)
  have hbad : (bad.card:ℝ) ≤ B := by exact_mod_cast hbw
  have ha : (A.card:ℝ) = Iq K r := rfl
  rw [ha] at hdrop
  have h1 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (L+1))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ 4*(Iq K r:ℝ))) (sq_nonneg (L+1))
  change ‖∑ π ∈ A, Y π‖^2 ≤ _
  linarith only [hdrop,hdiag,h1,h2]

set_option maxHeartbeats 4000000 in
theorem axisOne_mask_second
    (hD : D.Monic) (hM : M.Monic) (hh : h ≠ 0)
    (he : IsMonicOfDegree e (D.natDegree+a+1)) (hr : 0 < r)
    (Z : K[X] → MonicDegK K a → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ∀ X, ‖Z π X‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (2*D.natDegree+h.natDegree+M.natDegree+a+1) / r
    (∑ X : MonicDegK K a, ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2) ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ∑ X : MonicDegK K a,
        ((Z π X - p) * star (Z τ X - p)).re) +
      (qK K:ℝ)^a * (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  have hpt (X : MonicDegK K a) :
      ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2 ≤
        (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π X-p) * star (Z τ X-p)).re) +
        (Iq K r:ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
    have hX : (D*X.val).Monic := hD.mul X.property.1
    have hd : (D*X.val).natDegree = D.natDegree+a := by
      rw [hD.natDegree_mul X.property.1, X.property.2]
    have hF := axisOne_shift_degree (show IsMonicOfDegree (D*X.val) (D.natDegree+a) from
      ⟨hd,hX⟩) he
    have hf : D.natDegree+h.natDegree+M.natDegree+(D*X.val+e).natDegree =
        2*D.natDegree+h.natDegree+M.natDegree+a+1 := by
      rw [hF.natDegree_eq]
      omega
    have hpt' := compact_axis_mask_point hD.ne_zero hM.ne_zero hh hF.ne_zero hr
      (fun π => Z π X) hp hL (fun π hπ => hZ π hπ X)
    dsimp only at hpt'
    rw [hf] at hpt'
    exact hpt'
  refine (sum_le_sum (s := univ) (fun X _ => hpt X)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow,
    sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_comm
  · ring

end
end SuperPolyChar2.Part64

end Part64AxisOneMask

