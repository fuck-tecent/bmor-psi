import Conjectures.Goldbach.FfsumGap.GapWeight

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneOffDiagonal -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneOffDiagonalfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneOffDiagonalfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m : ℕ} {π : K[X]}

set_option maxHeartbeats 4000000 in
def axisOneSection (π : K[X]) (a : ℕ) (U : MonicDegK K k) : MonicDegK K a :=
  if h : ∃ Z : MonicDegK K a, axisD π (Z.val+reb K a) = U.val then h.choose
  else ⟨X^a,monic_X_pow a,natDegree_X_pow a⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_monic_fiber_iff {p F G : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a + phase) (hF : IsMonicOfDegree F a) (hG : IsMonicOfDegree G a) :
    axisD p F = axisD p G ↔ ∃ u : degreeLT K m, F = G + p * u.val^2 := by
  rw [axisD_fiber_iff hs]
  constructor
  · rintro ⟨u,hu⟩
    have hmemb : u ∈ degreeLT K m := by
      by_cases h0 : u = 0
      · simp [h0]
      have he : F-G = p * u^2 := by rw [hu, add_sub_cancel_left]
      have ha : a ≠ 0 := by
        intro ha
        rw [ha] at hF hG
        rw [isMonicOfDegree_zero_iff.mp hF, isMonicOfDegree_zero_iff.mp hG,
          sub_self] at he
        exact mul_ne_zero hp.ne_zero (pow_ne_zero 2 h0) he.symm
      have hlt := hF.natDegree_sub_lt ha hG
      rw [he, natDegree_mul hp.ne_zero (pow_ne_zero 2 h0), hp.natDegree_eq,
        natDegree_pow] at hlt
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    exact ⟨⟨u,hmemb⟩,hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,hu⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_single_equiv (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) :
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
      ∀ U x, axisD π ((e (U,x)).val+reb K a) = U.val ∧
        (e (U,x)).val = (axisOneSection π a U).val + π*x.val^2 := by
  have hF (Z : MonicDegK K a) : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hU (Z : MonicDegK K a) :
      (axisD π (Z.val+reb K a)).Monic ∧ (axisD π (Z.val+reb K a)).natDegree = k := by
    rcases phase_cases with h | h
    · rw [reb,if_pos h]
      have hZ := Part64.axisOne_shift_degree (hF Z)
        (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from ⟨natDegree_X_pow _,monic_X_pow _⟩)
      have hd : (π*(Z.val+X^(a+1))).natDegree = 2*k+1 := by rw [(hp.mul hZ).natDegree_eq]; omega
      have ht := axisD_monic_and_deg_of_odd_prod hp.monic hZ.monic hd
      exact ⟨ht.1,ht.2.1⟩
    · rw [reb,if_neg (by omega),add_zero]
      have hd : (π*Z.val).natDegree = 2*k+1 := by rw [(hp.mul (hF Z)).natDegree_eq]; omega
      have ht := axisD_monic_and_deg_of_odd_prod hp.monic (hF Z).monic hd
      exact ⟨ht.1,ht.2.1⟩
  let U : MonicDegK K a → MonicDegK K k := fun Z => ⟨axisD π (Z.val+reb K a),hU Z⟩
  have hfib (Z : MonicDegK K a) :
      ∃ x : degreeLT K m, Z.val = (axisOneSection π a (U Z)).val + π*x.val^2 := by
    apply (axisOne_monic_fiber_iff hp hs hm (hF Z) (hF _)).mp
    have hex : ∃ Y : MonicDegK K a, axisD π (Y.val+reb K a) = (U Z).val := ⟨Z,rfl⟩
    unfold axisOneSection
    rw [dite_eq_left hex]
    apply add_right_cancel (b:=axisD π (reb K a))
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
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) (U : MonicDegK K k) :
    axisD π ((axisOneSection π a U).val+reb K a) = U.val := by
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
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) (U : MonicDegK K k) (x : K[X]) :
    compactSignedQ ρ β tag s Q h M ((axisOneSection π a U).val+π*x^2) π =
      axisOneFrozen ρ β s Q h M π a U * axisOneLeaf tag s Q h M π a U x := by
  have hU : axisD π (((axisOneSection π a U).val+π*x^2)+reb K a) = U.val := by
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
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) :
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
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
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
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) :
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
end SuperPolyChar2.Gap


/- Source Part64AxisOneCollision -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneCollisionfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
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
        axisD (π*Q) (compactAxisLift (s^2*Q) h M).2-s*Q*axisD π (reb K a) := by
    have he := axisOne_conductor_rebase π s Q (compactAxisLift (s^2*Q) h M).2 0 (reb K a)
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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hk : r+a = 2*k+phase) (U : MonicDegK K k) :
    IsMonicOfDegree (longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val)
      (s.natDegree+t+k+rise) := by
  have hc := (compact_signed_support hi hn).2.1
  have hh' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN) := by rwa [hQ.natDegree_eq]
  have he := (axisOne_rebased_lift hs hQ.monic hM hc hh').2
  rw [← hQ.natDegree_eq]
  exact axisOne_full_conductor hs hQ.monic hπ U hk he

set_option maxHeartbeats 4000000 in
theorem axisOne_signed_det_degree {Q₀ Q₁ : K[X]}
    (hM : IsMonicOfDegree M l) (hs : s.Monic)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (h₀ : IsMonicOfDegree Q₀ t) (h₁ : IsMonicOfDegree Q₁ t)
    (hn₀ : compactSignedQ ρ β tag s Q₀ h M Z π ≠ 0)
    (hn₁ : compactSignedQ ρ β tag s Q₁ h M Z π ≠ 0)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hk : r+a = 2*k+phase) :
    (compactAxisSignedDet s Q₀ Q₁ h M π).natDegree ≤ t+(s.natDegree+t+k+rise) := by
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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hk : r+a = 2*k+phase) (hj : 0 < j) (hj' : j ≤ k) :
    (axisOneSignedCollision s Q₀ Q₁ h M π a j k).card ≤
      (t+(s.natDegree+t+k+rise))/j * qK K^(k-j) := by
  let Δ := compactAxisSignedDet s Q₀ Q₁ h M π
  let R := ((monicIrredFinsetK K j).filter (fun P => P ∣ Δ)).filter
    (fun P => ¬ P ∣ s^2*Q₀)
  let T := fun P : K[X] => (univ : Finset (MonicDegK K k)).filter fun U =>
    P ∣ longConductor π s Q₀ (axisOneRebasedOffset s Q₀ h M a) U.val
  have hΔ : Δ ≠ 0 := compact_signed_det_ne hM.monic hi h₀ h₁ hne hn₀
  have hdeg : Δ.natDegree ≤ t+(s.natDegree+t+k+rise) :=
    axisOne_signed_det_degree hM hs hπ hi h₀ h₁ hn₀ hn₁ hh hk
  have hR : R.card ≤ (t+(s.natDegree+t+k+rise))/j :=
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
end SuperPolyChar2.Gap


/- Source Part64AxisOneSignedThick -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneSignedThickfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hk : r+a = 2*k+phase) (hm : k+phase = r+m)
    (hρ : ∀ i, 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3+rise ≤ r+v) :
    (axisOneThickRows ρ s Q h M π a k H).card ≤
      (k+1)*qK K^(k+s.natDegree-H/3) := by
  obtain ⟨hsq,hc,hd,hp,_⟩ := compact_signed_support hi hn
  let e := axisOneRebasedOffset s Q h M a
  have hhe : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN) := by rwa [hQ.natDegree_eq]
  obtain ⟨hl,he⟩ := axisOne_rebased_lift hs hQ.monic hM hc hhe
  have hunit : IsCoprime (axisD (π*Q) e) Q := by
    simpa only [longConductor,mul_zero,zero_add,e] using
      (longConductor_coprime 0 hl hsq hp hd.of_mul_left_left.of_mul_left_right).symm
  refine (card_le_card ?_).trans (compact_axis_thick_count hs hunit hb (by omega))
  intro U hU
  obtain ⟨hZ,hbig⟩ := (mem_filter.mp hU).2
  have hC := axisOne_full_conductor hs hQ.monic hπ U hk he
  refine mem_filter.mpr ⟨mem_univ _,hC.monic,lt_of_le_of_lt (by omega : 3*(H/3) ≤ H) hbig,?_⟩
  intro P hmon hirr hdvd
  refine compact_axis_witness_prime_cap (L:=k-H/3) hC.monic hZ ?_ ?_ P hmon hirr
    ((dvd_pow_self P (by decide : 2 ≠ 0)).trans hdvd)
  · intro i
    have gs := gap_spec
    have := hρ i
    omega
  · rw [hC.natDegree_eq,hQ.natDegree_eq,ht]
    omega

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneMarkers -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27b1A GoldbachF2tExp2CorrAux.Part27b2A Part36b1b Part34 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneMarkersfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneMarkersfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (hρ : ∀ i, H < ρ i ∧ 3*ρ i < m) (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : H ≤ k) (hv : H/3+rise ≤ r+v) :
    (axisOneCrossBad ρ β tag s Q h M π a m k H j₀).card ≤
      2*((k+1)*qK K^(k+s.natDegree-H/3)) +
        (t+(s.natDegree+t+k+rise))/(ρ j₀) * qK K^(k-ρ j₀) := by
  by_cases he : (axisOneCrossBad ρ β tag s Q h M π a m k H j₀).Nonempty
  · obtain ⟨U,hU⟩ := he
    obtain ⟨_,Z,_,h₀,h₁⟩ := axisOne_cross_support hπ hi.squarefree hm hk (mem_filter.mp hU).2
    have gsp := gap_spec
    have heq : k+phase = r+m := by omega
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

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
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
    (hn : compactSignedQ ρ β tag s G h M Z π ≠ 0) (hU : axisD π (Z+reb K a) = U.val) :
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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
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
  have hU : axisD π (Z.val+reb K a) = U.val := by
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
end SuperPolyChar2.Gap
