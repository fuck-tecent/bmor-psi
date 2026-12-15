import Conjectures.Goldbach.FfsumGap.GapMarkers

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
variable [Lag]
open Finset hiding normalize_lcm
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2C
open Part32a Part39a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneFrobeniusfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneFrobeniusfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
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
def physicalOffset (s Q h M : K[X]) (a : ℕ) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2+s^2*Q*X^(a+gapN)

set_option maxHeartbeats 4000000 in
theorem physical_lift {Q : K[X]} {a : ℕ} {M : K[X]}
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime (s^2*Q) M)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN)) :
    M*physicalOffset s Q h M a =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*X^(a+gapN))+h ∧
    (physicalOffset s Q h M a).degree <
      ((2*s.natDegree+Q.natDegree+(a+gapN):ℕ):WithBot ℕ) := by
  have hD : IsMonicOfDegree (s^2*Q) (2*s.natDegree+Q.natDegree) := by
    refine ⟨?_,(hs.pow 2).mul hQ⟩
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
  obtain ⟨_,hE,hB⟩ := axisOne_lift_stats hD hM hc hh
  refine ⟨?_,?_⟩
  · unfold physicalOffset
    linear_combination hE
  · unfold physicalOffset
    rw [←CharTwo.sub_eq_add]
    have hP : IsMonicOfDegree (s^2*Q*X^(a+gapN)) (2*s.natDegree+Q.natDegree+a+gapN) := by
      simpa only [Nat.add_assoc] using
        (hD.mul (show IsMonicOfDegree (X^(a+gapN):K[X]) (a+gapN) from
          ⟨natDegree_X_pow _,monic_X_pow _⟩))
    have hgap := gap_pos
    by_cases hz : ((compactAxisLift (s^2*Q) h M).2-s^2*Q*X^(a+gapN)) = 0
    · rw [hz,degree_zero]
      exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree hz,Nat.cast_lt]
    have hlt := hB.natDegree_sub_lt (by omega :
      2*s.natDegree+Q.natDegree+a+gapN ≠ 0) hP
    omega

set_option maxHeartbeats 4000000 in
theorem axisOne_frozen_stats {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN))
    (hn : axisOneFrozen ρ β s Q h M π a U ≠ 0) :
    Squarefree Q ∧ ¬ π ∣ Q ∧ ¬ π ∣ axisOneFibreStart s Q h M π a U ∧
    IsCoprime (s^2*Q) (physicalOffset s Q h M a) ∧
    IsMonicOfDegree (axisOneRebasedOffset s Q h M a+s^2*Q*reb K a)
      (2*s.natDegree+Q.natDegree+a+gapN) ∧
    (physicalOffset s Q h M a).degree < ((2*s.natDegree+Q.natDegree+(a+gapN):ℕ):WithBot ℕ) := by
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
    obtain ⟨hlift,he⟩ := physical_lift hs hQ hM hu.2.1 hh
    have hc := hu.2.2.of_mul_left_left.add_mul_left_right
      ((compactAxisLift (s^2*Q) h M).1+M*X^(a+gapN))
    rw [add_comm,← hlift] at hc
    exact ⟨hu.1,fun ht => hd (dvd_mul_of_dvd_right ht _),
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      hc.of_mul_right_right,(axisOne_rebased_lift hs hQ hM hu.2.1 hh).2,he⟩
  · exact False.elim (hn rfl)

set_option maxHeartbeats 4000000 in
theorem axisOne_fibre_conductor (Q : K[X])
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m = a+phase) (hk : r+a = 2*k+phase) (U : MonicDegK K k) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val =
      axisD (π*Q) (axisOneFibreStart s Q h M π a U) := by
  rw [← axisOne_section_spec hp hi.squarefree ha hk U]
  exact axisOne_rebased_conductor π s Q h M (axisOneSection π a U).val a

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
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
    (ha : r+2*m = a+phase) (hk : r+a = 2*k+phase) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+rise+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (axisOnePairC s Q h M π a U) R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := axisOnePairC s Q h M π a U
  let Z₀ := (axisOneSection π a U).val
  let Z := Z₀+X^(a+gapN)
  let e := fun i => physicalOffset s (Q i) h M a
  have hZ : IsMonicOfDegree Z (a+gapN) :=
    axisOne_shift_degree
      (show IsMonicOfDegree Z₀ a from
        ⟨(axisOneSection π a U).property.2,(axisOneSection π a U).property.1⟩)
      (show IsMonicOfDegree (X^(a+gapN):K[X]) (a+gapN) from ⟨natDegree_X_pow _,monic_X_pow _⟩)
  have hBase (i : Fin 2) (x : K[X]) :
      compactLowActualRow s (Q i) (e i) (Z+π*x^2) = axisOneFibreF s (Q i) h M π a U x := by
    unfold axisOneFibreF axisOneFibreStart compactLowActualRow e Z Z₀ physicalOffset
    have hz := add_self_polyK (s^2*Q i*X^(a+gapN))
    linear_combination hz
  have hBase₀ (i : Fin 2) :
      compactLowActualRow s (Q i) (e i) Z = axisOneFibreStart s (Q i) h M π a U := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero,axisOneFibreF] using hBase i 0
  have hstat (i : Fin 2) := axisOne_frozen_stats hM hs (hQ i).monic
    (by rw [(hQ i).natDegree_eq]; exact hh) (axisOne_cross_frozen (Q:=Q) hn i)
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k+rise) := by
    rw [←(hQ i).natDegree_eq]
    exact axisOne_full_conductor hs (hQ i).monic hp U hk (hstat i).2.2.2.2.1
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
  have gsp := gap_spec
  have hf := compactLow_frozen_pair_product (m:=m+extra+1) (k:=k+rise) hp hi hZ
    (by omega) (by omega) (by omega) (fun _ => s) Q e (fun _ => hs)
    (fun i => (hQ i).monic) (fun i => (hstat i).1) (fun i => (hstat i).2.1)
    hpi₀ (fun i => (hstat i).2.2.2.1) (fun i => (hstat i).2.2.2.2.2) hR
    (hcut.trans (by omega))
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
    have hle : m - Rf.natDegree ≤ m + extra + 1 - Rf.natDegree := by omega
    let y : degreeLT K (m+extra+1-Rf.natDegree) := ⟨x.val,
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
    (ha : r+2*m = a+phase) (hk : r+a = 2*k+phase) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+rise+6*H+2 ≤ m+∑ j, ρ j)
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
    rw [← normalize_lcm]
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
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneUniformPairfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneUniformPairfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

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
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN))
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (hρ : ∀ i, 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2+rise ≤ v) (hgr : rise ≤ H)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖axisOneFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * (compactAxisGain (qK K) J H (ρ j₀) +
        (compactAxisPairBadCount (qK K) k s.natDegree (t+rise) (ρ j₀) H : ℝ) / (qK K:ℝ)^k)) := by
  have gs := gap_spec
  have hj := hρ j₀
  have hbad := axisOne_cross_bad_bound j₀ β tag hs hQ hne hM hπ hi hh hm hk
    (H:=H) (fun i => by have := hρ i; omega) ht hb (by omega) (by omega)
  have hg := compact_axis_gain_nonneg (qK K) J H (ρ j₀)
  have hγ : 0 ≤ ∑ E ∈ L M, ‖γ M E‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine compact_axis_cross_sum_bound (m:=m) _ (axisOneCrossBad ρ β tag s Q h M π a m k H j₀)
    (by positivity) hg (by omega) (hbad.trans ?_) ?_ ?_
  · unfold compactAxisPairBadCount
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))) _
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
    (hh : IsMonicOfDegree h (n+1+gapN)) (hn : 2 ≤ n) (hd : 2*s.natDegree+t=d)
    (hn' : d+l+a=n+1) (hb : s.natDegree ≤ (Nat.clog 2 n)^2)
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase)
    (hz : 16*n/J ≤ r)
    (hρ : ∀ i, d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2+rise ≤ v) (hgr : rise ≤ H) (hpoly : 8*n ≤ qK K^D)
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
  have gs := gap_spec
  have ht' : (∑ i, ρ i) = 2*s.natDegree+t+r+v := by rw [hd]; exact ht
  have hρ' (i) := (hsch r d (ρ i) hz (hρ i).1).1
  have hfull (i) : 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hy := hρ i
    exact ⟨hρ' i,hy.2.1,by omega⟩
  have hhh : IsMonicOfDegree h (2*s.natDegree+t+l+a+gapN) := by
    rwa [show 2*s.natDegree+t+l+a+gapN=n+1+gapN by omega]
  have hx := axisOne_uniform_pair j₀ hinj hs hQ hne hM hπ hi hhh hm hk hfull ht'
    (by omega) hH hv hgr L γ hTag hL hW hG
  have hj := hfull j₀
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact compact_axis_pair_exponential hq hn (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (by omega) hpoly

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneOuter -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneOuterfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneOuterfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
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
    (hπ : IsMonicOfDegree π r) (hh : IsMonicOfDegree h (n+1+gapN))
    (hk : r+a = 2*k+phase) (hr : r+2*rise+2≤a) (hn : 4 ≤ n)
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
    have hhe : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+gapN) := by
      rwa [← hde,he]
    have he' := (axisOne_rebased_lift hs hQ hM hgate.2.1 hhe).2
    rw [hde] at he
    have hC := axisOne_full_conductor hs hQ hπ U hk he'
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
    (hh : IsMonicOfDegree h (n+1+gapN)) (hn : 4 ≤ n) (hn' : d+l+a=n+1)
    (hm : r+2*m = a+phase) (hk : r+a = 2*k+phase) (hz : 16*n/J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2+rise ≤ v) (hgr : rise ≤ H) (hpoly : 8*n ≤ qK K^D)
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
  have gs := gap_spec
  have h0 := hρ j₀
  have hlarge := (hsch r d _ hz h0.2.1).1
  have hr : 0 < r := by omega
  have hrr : r+2*rise+2≤a := by omega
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
    hH hv hgr hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1,(Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)

end
end SuperPolyChar2.Gap
