import Conjectures.Goldbach.FfsumGap.GapBlocks
import Conjectures.Goldbach.FfsumGap.GapTransfer

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneSource -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance AxisOneMomentfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

set_option maxHeartbeats 4000000 in
theorem axisOne_full_sum (l a : ℕ) (hD : D.Monic)
    (hh : IsMonicOfDegree h (D.natDegree+(l+a)+gapN))
    (w : K[X] → K[X] → K[X] → W) :
    (∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D A.val h l,
      w A.val M ((D*A.val+h) /ₘ M)) =
    ∑ M ∈ compactShortSide D h l, ∑ X₀ : MonicDegK K a,
      w ((compactAxisLift D h M).1+M*X₀.val) M (D*X₀.val+(compactAxisLift D h M).2) := by
  have hne (A : MonicDegK K (l+a)) : D*A.val+h ≠ 0 :=
    (axisOne_shift_degree ((show IsMonicOfDegree D D.natDegree from ⟨rfl,hD⟩).mul
      (show IsMonicOfDegree A.val (l+a) from ⟨A.property.2,A.property.1⟩)) hh).ne_zero
  simp_rw [fun A => compact_axis_inner_eq (hne A) l, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter]
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  exact compact_axis_lift_sum a hm hc h (fun A F => w A M F)

set_option maxHeartbeats 4000000 in
theorem axisOne_shifted_product_moment (d a c : ℕ)
    (hh : IsMonicOfDegree h (d+a+gapN)) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a,
        (((monicDivisorsK (D.val*A.val)).card:ℝ) *
          ((monicDivisorsK (D.val*A.val+h)).card:ℝ))^c) ≤
        ((↑(d+a:ℕ):ℝ)+gapN+1)^(2^((c+1)*2)-1) * (qK K:ℝ)^(d+a+gapN) := by
  let T := fun X : K[X] => ((monicDivisorsK X).card:ℝ)
  let w := fun X : K[X] => (T X*T (X+h))^c
  refine (divisor_product_sum_le K d a w (by intro F; unfold w T; positivity)).trans ?_
  have hpoint (F : MonicDegK K (d+a)) :
      2 * (T F.val * w F.val) ≤ T F.val^((c+1)*2) + T (F.val+h)^((c+1)*2) := by
    have hf := (axisOne_shift_degree
      (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh).ne_zero
    have hpos : 1 ≤ T (F.val+h) := by
      have hn : 0 < (monicDivisorsK (F.val+h)).card :=
        card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
      unfold T
      exact_mod_cast (show 1 ≤ (monicDivisorsK (F.val+h)).card from hn)
    have ht : T F.val * w F.val ≤ T F.val^(c+1)*T (F.val+h)^(c+1) := by
      rw [← mul_pow,pow_succ]
      calc
        _ = (T F.val*T (F.val+h))^c * T F.val := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by unfold T; positivity) hpos) (by unfold T; positivity)
    rw [pow_mul,pow_mul]
    nlinarith only [ht,sq_nonneg (T F.val^(c+1)-T (F.val+h)^(c+1))]
  have hsum := sum_le_sum (s := univ) (fun F _ => hpoint F)
  rw [← mul_sum,sum_add_distrib] at hsum
  let i : MonicDegK K (d+a) ↪ MonicDegK K (d+a+gapN) :=
    ⟨fun F =>
      let hF := axisOne_shift_degree
        (show IsMonicOfDegree F.val (d+a) from ⟨F.property.2,F.property.1⟩) hh
      ⟨F.val+h,hF.monic,hF.natDegree_eq⟩,
      fun _ _ he => Subtype.ext (add_right_cancel (congrArg Subtype.val he))⟩
  have hshift : (∑ F : MonicDegK K (d+a), T (F.val+h)^((c+1)*2)) ≤
      ∑ F : MonicDegK K (d+a+gapN), T F.val^((c+1)*2) := by
    change (∑ F : MonicDegK K (d+a), T (i F).val ^ ((c+1)*2)) ≤ _
    rw [← Finset.sum_map (s:=univ) i (fun F => T F.val ^ ((c+1)*2))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  let N := (↑(d+a:ℕ):ℝ)+gapN+1
  let E := 2^((c+1)*2)-1
  let q : ℝ := qK K
  have hq : 1≤q := by unfold q; exact_mod_cast (show 1≤qK K from Fintype.card_pos)
  have h₀ : (∑ F : MonicDegK K (d+a), T F.val^((c+1)*2)) ≤ N^E*q^(d+a+gapN) :=
    (divisor_moment_real_le K ((c+1)*2) (d+a)).trans (by
      have hn : (↑(d+a:ℕ):ℝ)+1≤N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) gapN]
      have he : d+a≤d+a+gapN := by omega
      unfold E q
      gcongr)
  have h₁ : (∑ F : MonicDegK K (d+a+gapN), T (F.val)^((c+1)*2)) ≤ N^E*q^(d+a+gapN) := by
    unfold N E q
    push_cast
    convert divisor_moment_real_le K ((c+1)*2) (d+a+gapN) using 1
    push_cast
    ring
  have hs := hsum.trans (add_le_add h₀ (hshift.trans h₁))
  rw [← two_mul] at hs
  exact le_of_mul_le_mul_left hs (by norm_num : (0:ℝ)<2)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisOne_lift_second (R : Finset (MonicDegK K d)) (l a c : ℕ)
    (hh : IsMonicOfDegree h (d+(l+a)+gapN))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
      ‖compactAxisLiftedWeight h w D.val M X₀.val‖^2) ≤
      ((↑(d+(l+a):ℕ):ℝ)+gapN+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+gapN) := by
  let T := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hT (D A) : 0 ≤ T D A := mul_nonneg
    (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
  have hsum : (∑ D, ∑ A, T D A^(2*c+1)) ≤
      ((↑(d+(l+a):ℕ):ℝ)+gapN+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+gapN) :=
    axisOne_shifted_product_moment d (l+a) (2*c+1) hh
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun D _ _ => sum_nonneg fun A _ => pow_nonneg (hT D A) _))
  refine sum_le_sum fun D hD => ?_
  have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+gapN) := by
    rwa [D.property.2]
  have he := axisOne_full_sum l a D.property.1 hh'
    (fun A M F => ‖w D.val A M F‖^2)
  refine le_trans (le_of_eq he.symm) ?_
  refine sum_le_sum fun A _ => ?_
  have hX := (D.property.1.mul A.property.1).ne_zero
  have hc : ((compactAxisInnerSet D.val A.val h l).card:ℝ) ≤ T D A :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hX))
  refine (sum_le_sum (fun M hM => pow_le_pow_left₀ (norm_nonneg _) (hw D hD A M hM) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' (T D A), Nat.mul_comm 2 c,pow_mul (T D A)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

set_option maxHeartbeats 4000000 in
private theorem compact_weight_sum_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

open Part34

set_option maxHeartbeats 4000000 in
theorem axisOne_insert_weight {J : ℕ} (R : Finset (MonicDegK K d)) (l a r c : ℕ)
    (ρ : Fin J → ℕ) (hh : IsMonicOfDegree h (d+(l+a)+gapN))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖^2 ≤
      (((↑(d+(l+a):ℕ):ℝ)+gapN+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)+gapN)) *
        ∑ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r := by
  let f := fun D M (X₀ : MonicDegK K a) => compactAxisLiftedWeight h w D M X₀.val
  let g := fun D M (X₀ : MonicDegK K a) =>
    compactAxisWeight ρ r (sqPartK D) (sqfCoreK D) h (compactAxisLift D h M).2 X₀.val - 1
  let B := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖f D.val M X₀‖^2
  let C := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖g D.val M X₀‖^2
  have hC (D : MonicDegK K d) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r = C D := by
    unfold compactWError
    rw [← (sqPartK_props D.property.1).2.2.2]
  let L := fun D => ∑ M ∈ compactShortSide D h l, ∑ X₀, f D M X₀ * g D M X₀
  have he :
      compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w =
        ∑ D ∈ R, L D.val := by
    unfold compactAxisSourceSum compactAxisInsertedSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    have hh' : IsMonicOfDegree h (D.val.natDegree+(l+a)+gapN) := by
      rwa [D.property.2]
    rw [axisOne_full_sum l a D.property.1 hh' (w D.val)]
    unfold L f g compactAxisLiftedWeight
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [he]
  simp_rw [hC]
  have hpos (D : MonicDegK K d) : 0 ≤ C D := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisOne_lift_second R l a c hh w hw)
    (sum_nonneg fun D _ => hpos D))
  refine compact_weight_sum_cs R (fun D => L D.val) B C
    (fun D _ => by unfold B; positivity) (fun D _ => hpos D) ?_
  intro D _
  refine compact_weight_sum_cs (compactShortSide D.val h l)
    (fun M => ∑ X₀, f D.val M X₀*g D.val M X₀)
    (fun M => ∑ X₀, ‖f D.val M X₀‖^2)
    (fun M => ∑ X₀, ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro M _
  exact compact_weight_sum_cs univ (fun X₀ => f D.val M X₀*g D.val M X₀)
    (fun X₀ => ‖f D.val M X₀‖^2) (fun X₀ => ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by rw [norm_mul,mul_pow])

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisTwoRows -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunAxisTwoRowsfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoTrueRows {V : Type*} [AddCommMonoid V] (N d : ℕ) (H : K[X])
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) : V :=
  ∑ M∈R, ∑ D : MonicDegK K d,
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+gapN-e),
        w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
    else 0

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoTrueModuli (R : Finset (MonicDegK K e)) (H D A : K[X]) : Finset (MonicDegK K e) :=
  R.filter fun M => (IsCoprime M.val D ∧ IsCoprime (M.val*D) H) ∧ M.val ∣ D*A+H

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
def axisTwoTrueCoeff (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) (M D A B : K[X]) : ℂ :=
  if IsCoprime B H then α B*(β M*(muK A:ℂ)*tag D A) else 0

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisTwoTrueRows_eq_source (N e d : ℕ) (H : K[X]) (α β : K[X] → ℂ)
    (tag : K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H (univ : Finset (MonicDegK K e)) (axisTwoTrueCoeff H α β tag) =
      axisTwoSourceSum (N+gapN) H d e α β tag := by
  unfold axisTwoTrueRows axisTwoSourceSum
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_sum]
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · have hc' : IsCoprime (D.val*M.val) H := by simpa only [mul_comm] using hC.2
    rw [ite_eq_left hC,axisTwoBRows,sum_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases hB : IsCoprime B.val H <;> by_cases hdv : D.val ∣ M.val*B.val+H <;>
      by_cases ht : prof (M.val*B.val)=prof H * bump K <;>
      simp [axisTwoTrueCoeff,hC.1,hc',hB,hdv,ht]
    ring
  · rw [ite_eq_right hC]
    symm
    refine sum_eq_zero fun B _ => ?_
    rw [ite_eq_right ?_,mul_zero]
    intro h
    exact hC ⟨h.1,by simpa only [mul_comm M.val D.val] using h.2.1⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_swap {V : Type*} [AddCommMonoid V]
    (hm : H.Monic) (hH : H.natDegree=N+gapN) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (w : K[X] → K[X] → K[X] → K[X] → V) :
    axisTwoTrueRows N d H R w =
      ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d),
        ∑ M ∈ axisTwoTrueModuli R H D.val A.val,
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) := by
  have re (M : MonicDegK K e) (D : MonicDegK K d) :
      (if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
        ∑ B∈axisTwoBRows M.val D.val H (N+gapN-e),w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val
       else 0) =
      ∑ A : MonicDegK K (N-d),
        if (IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H) ∧ M.val∣D.val*A.val+H then
          w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) else 0 := by
    by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
    · rw [ite_eq_left h, axisTwo_A_B_reindex hm hH D M hde]
      simp only [axisTwoARows,sum_filter,h,true_and]
    · simp [h]
  unfold axisTwoTrueRows
  simp_rw [re]
  rw [sum_comm (s:=R) (t:=(univ : Finset (MonicDegK K d)))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  simp only [axisTwoTrueModuli,sum_filter]

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_moment (hm : H.Monic) (hH : H.natDegree=N+gapN) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (c : ℕ) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c) :
    axisTwoTrueRows N d H R w ≤ ((N:ℝ)+gapN+1)^(2^((c+2)*2)-1)*(qK K:ℝ)^(N+gapN) := by
  rw [axisTwo_trueRows_swap hm hH hde]
  let τ := compactDivisorMass (K:=K)
  let T (D : MonicDegK K d) (A : MonicDegK K (N-d)) :=
    τ (D.val*A.val)*τ (D.val*A.val+H)
  have he : d+(N-d)=N := by omega
  have hm' : IsMonicOfDegree H (d+(N-d)+gapN) := by rw [he]; exact ⟨hH,hm⟩
  refine le_trans (b := ∑ D : MonicDegK K d, ∑ A : MonicDegK K (N-d), T D A^(c+1)) ?_ ?_
  · refine sum_le_sum fun D _ => sum_le_sum fun A _ => ?_
    let U := axisTwoTrueModuli R H D.val A.val
    have hX := D.property.1.mul A.property.1
    have hY := axisOne_shift_degree (h:=H)
      ((show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
        (show IsMonicOfDegree A.val (N-d) from ⟨A.property.2,A.property.1⟩)) hm'
    have hcard : (U.card:ℝ) ≤ τ (D.val*A.val+H) := by
      have hsub : U.image Subtype.val ⊆ monicDivisorsK (D.val*A.val+H) := by
        intro P hP
        obtain ⟨M,hM,heq⟩ := mem_image.mp hP
        rw [← heq]
        dsimp only [U] at hM
        rw [axisTwoTrueModuli,mem_filter] at hM
        exact (mem_monicDivisorsK hY.ne_zero).mpr ⟨M.property.1,hM.2.2⟩
      have hc := card_le_card hsub
      rw [card_image_of_injective _ Subtype.val_injective] at hc
      dsimp only [τ,compactDivisorMass]
      exact_mod_cast hc
    refine (sum_le_sum (s:=U) (fun M hM => hw D A M hM)).trans ?_
    rw [sum_const,nsmul_eq_mul,pow_succ']
    have ht := le_mul_of_one_le_left (compactDivisorMass_nonneg (D.val*A.val+H))
      (compactDivisorMass_one_le hX.ne_zero)
    have ht' : 0 ≤ T D A := mul_nonneg (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
    exact mul_le_mul_of_nonneg_right (hcard.trans ht) (pow_nonneg ht' _)
  · have hp := axisOne_shifted_product_moment d (N-d) (c+1) hm'
    rw [he] at hp
    exact hp

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisTwoInsert -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance BrunAxisTwoInsertfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance BrunAxisTwoInsertfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}
  {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
def axisTwoWithW (ρ : Fin J → ℕ) (r N d : ℕ) (H : K[X]) (R : Finset (MonicDegK K e))
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) : ℂ :=
  axisTwoTrueRows N d H R (fun M D A B =>
    w M D A B * axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A)

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_nested_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem axisTwo_trueRows_nonneg (R : Finset (MonicDegK K e)) (w : K[X]→K[X]→K[X]→K[X]→ℝ)
    (hw : ∀ M D A B, 0 ≤ w M D A B) : 0 ≤ axisTwoTrueRows N d H R w := by
  unfold axisTwoTrueRows
  refine sum_nonneg fun M _ => sum_nonneg fun D _ => ?_
  split
  · exact sum_nonneg fun B _ => hw _ _ _ _
  · exact le_rfl

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem axisTwo_trueRows_mul_cs (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    ‖axisTwoTrueRows N d H R (fun M D A B => f M D A B * g M D A B)‖^2 ≤
      axisTwoTrueRows N d H R (fun M D A B => ‖f M D A B‖^2) *
      axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) := by
  let W (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+gapN-e), w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val else 0
  let W' (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : ℝ :=
    if IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H then
      ∑ B∈axisTwoBRows M.val D.val H (N+gapN-e), ‖w M.val D.val ((M.val*B.val+H)/ₘ D.val) B.val‖^2 else 0
  let w := fun M D A B => f M D A B * g M D A B
  have hp (w : K[X]→K[X]→K[X]→K[X]→ℂ) (M : MonicDegK K e) (D : MonicDegK K d) : 0 ≤ W' w M D := by
    unfold W'
    split
    · exact sum_nonneg fun _ _ => sq_nonneg _
    · exact le_rfl
  change ‖∑ M∈R, ∑ D, W w M D‖^2 ≤ (∑ M∈R, ∑ D, W' f M D)*(∑ M∈R,∑ D,W' g M D)
  refine gb_axisTwo_nested_cs R _ _ _ (fun M _ => sum_nonneg fun D _ => hp f M D)
    (fun M _ => sum_nonneg fun D _ => hp g M D) ?_
  intro M _
  refine gb_axisTwo_nested_cs univ _ _ _ (fun D _ => hp f M D) (fun D _ => hp g M D) ?_
  intro D _
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · dsimp only [W,W']
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    refine gb_axisTwo_nested_cs _ _ _ _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
    intro B _
    simp only [w,norm_mul,mul_pow,le_rfl]
  · simp [W,W',h]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem gb_axisTwo_trueRows_sub (R : Finset (MonicDegK K e))
    (f g : K[X]→K[X]→K[X]→K[X]→ℂ) :
    axisTwoTrueRows N d H R f - axisTwoTrueRows N d H R g =
      axisTwoTrueRows N d H R (fun M D A B => f M D A B - g M D A B) := by
  unfold axisTwoTrueRows
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun M _ => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,sum_sub_distrib]
  · simp [h]

set_option maxHeartbeats 4000000 in
theorem axisTwo_trueRows_w_square (hm : H.Monic) (hH : H.natDegree=N+gapN) (hde : d+e≤N)
    (ρ : Fin J → ℕ) (r : ℕ) (R : Finset (MonicDegK K e)) :
    axisTwoTrueRows N d H R (fun M _ A _ =>
      ‖axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A-1‖^2) =
      ∑ M∈R,axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) := by
  unfold axisTwoTrueRows
  refine sum_congr rfl fun M _ => ?_
  unfold axisTwoWError
  rw [← (sqPartK_props M.property.1).2.2.2,M.property.2,
    show e+(N-e-d)=N-d by omega,
    compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun D _ => ?_
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC,ite_eq_left hC]
    exact axisTwo_A_B_reindex hm hH D M hde (fun A _ =>
      ‖axisTwoWeight ρ r (sqPartK M.val) (sqfCoreK M.val) H A-1‖^2)
  · rw [ite_eq_right hC,ite_eq_right hC]

set_option maxHeartbeats 4000000 in
theorem axisTwo_insert_weight_bound (hm : H.Monic) (hH : H.natDegree=N+gapN) (hde : d+e≤N)
    (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {V : ℝ} (hV : 0 ≤ V)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) ≤
      V*(qK K:ℝ)^(N-e)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖^2 ≤
      ((N:ℝ)+gapN+1)^(2^((c+2)*2)-1)*(qK K:ℝ)^gapN*V := by
  let q : ℝ := qK K
  let g (M _D A _B : K[X]) := axisTwoWeight ρ r (sqPartK M) (sqfCoreK M) H A - 1
  have q0 : 0 < q := qK_cast_pos
  have hcs := axisTwo_trueRows_mul_cs (N:=N) (d:=d) (H:=H) R w g
  have hmom := axisTwo_trueRows_moment hm hH hde R c (fun M D A B => ‖w M D A B‖^2) hw
  have hw₀ : 0 ≤ ((N:ℝ)+gapN+1)^(2^((c+2)*2)-1)*q^(N+gapN) := by positivity
  have hE' : axisTwoTrueRows N d H R (fun M D A B => ‖g M D A B‖^2) ≤ V*q^N := by
    dsimp only [g]
    rw [axisTwo_trueRows_w_square hm hH hde]
    calc
      _ ≤ ∑ _M ∈ R, V*q^(N-e) := sum_le_sum hE
      _ = (R.card:ℝ)*(V*q^(N-e)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q^e*(V*q^(N-e)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change (R.card:ℝ) ≤ (qK K:ℝ)^e
        exact_mod_cast ((card_le_card (subset_univ R)).trans_eq (by rw [card_univ,card_monicDegK]))
      _ = V*q^N := by
        rw [mul_left_comm,←pow_add,show e+(N-e)=N by omega]
  have hI : axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w =
      axisTwoTrueRows N d H R (fun M D A B => w M D A B * g M D A B) := by
    unfold axisTwoWithW
    rw [gb_axisTwo_trueRows_sub]
    simp only [g,mul_sub,mul_one]
  rw [hI,norm_div,norm_pow,Complex.norm_natCast,div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (q^N)^2)).mpr
  have ha := mul_le_mul hmom hE' (axisTwo_trueRows_nonneg R _ (fun _ _ _ _ => sq_nonneg _)) hw₀
  refine (hcs.trans ha).trans_eq ?_
  rw [pow_add q N gapN]
  ring

set_option maxHeartbeats 4000000 in
theorem axisTwo_insert_weight_power (hm : H.Monic) (hH : H.natDegree=N+gapN) (hde : d+e≤N)
    (hn : 2 ≤ N) (sg : gapN+1 ≤ N) (R : Finset (MonicDegK K e)) (ρ : Fin J → ℕ) (r c B : ℕ)
    (w : K[X]→K[X]→K[X]→K[X]→ℂ) {C : ℝ} (hC : 0 ≤ C) (hN : (qK K:ℝ)^gapN*C ≤ N)
    (hw : ∀ (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e), M∈axisTwoTrueModuli R H D.val A.val →
      ‖w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val)‖^2 ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^c)
    (hE : ∀ M ∈ R, axisTwoWError ρ r (sqPartK M.val) (sqfCoreK M.val) H d (N-e-d) /
      ((qK K:ℝ)^(N-e)) ≤ C/(N:ℝ)^(2*(2^((c+2)*2)-1)+2*B+1)) :
    ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  let E := 2^((c+2)*2)-1
  let q : ℝ := qK K
  let x := ‖(axisTwoWithW ρ r N d H R w - axisTwoTrueRows N d H R w) / (qK K:ℂ)^N‖
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  have gN : (gapN:ℝ)+1 ≤ N := by exact_mod_cast sg
  have hP : ((N:ℝ)+gapN+1)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hq : 0 < q := qK_cast_pos
  have hp : 0 < (N:ℝ) := by linarith
  have h := axisTwo_insert_weight_bound hm hH hde R ρ r c w
    (V:=C/(N:ℝ)^(2*E+2*B+1)) (by positivity) hw
    (fun M hM => (div_le_iff₀ (pow_pos hq _)).mp (hE M hM))
  change x*(N:ℝ)^B ≤ 1
  apply le_of_sq_le_sq _ zero_le_one
  calc
    (x*(N:ℝ)^B)^2 = x^2*(N:ℝ)^(2*B) := by rw [mul_pow,←pow_mul,Nat.mul_comm B 2]
    _ ≤ (((N:ℝ)+gapN+1)^E*q^gapN*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)
    _ ≤ ((N:ℝ)^(2*E)*q^gapN*(C/(N:ℝ)^(2*E+2*B+1)))*(N:ℝ)^(2*B) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (pow_nonneg hq.le _)) (by positivity)) (by positivity)
    _ = q^gapN*C/(N:ℝ) := by rw [pow_add _ (2*E+2*B) 1,pow_add _ (2*E) (2*B),pow_one]; field_simp
    _ ≤ 1^2 := by rw [one_pow]; exact (div_le_one hp).mpr hN

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisTwoSigned -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
noncomputable local instance BrunAxisTwoSignedfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance BrunAxisTwoSignedfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_axisTwo_ite_sum {ι : Type*} (S : Finset ι) (p : Prop)
    [Decidable p] (f : ι→ℂ) :
    (if p then ∑ x∈S,f x else 0) = ∑ x∈S, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 4000000 in
theorem axisTwo_withW_eq_signed (ρ : Fin J → ℕ) (S : Finset ℕ) (r : ℕ)
    (hde : d+e≤N) (hS : ∀ b∈S,2*b≤e) (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) :
    axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) /
      (qK K:ℂ)^N =
      axisTwoSignedW ρ S d e (N-e-d) r α β tag H := by
  let a := N-e-d
  let f (s Q : K[X]) : ℂ :=
    let M := s^2*Q
    ∑ D : MonicDegK K d,
      if IsCoprime M D.val ∧ IsCoprime (M*D.val) H then
        ∑ B∈axisTwoBRows M D.val H (N+gapN-e),
          let A := (M*B.val+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag M D.val A B.val * axisTwoWeight ρ r s Q H A
      else 0
  have hs : axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) =
      ∑ M∈compactAxisKept K e S, f (sqPartK M.val) (sqfCoreK M.val) := by
    unfold axisTwoWithW axisTwoTrueRows
    refine sum_congr rfl fun M _ => ?_
    dsimp only [f]
    rw [← (sqPartK_props M.property.1).2.2.2]
  rw [hs,compact_axis_square_sum S hS f,axisTwoSignedW,show e+d+a=N by dsimp only [a]; omega]
  apply congrArg (fun x => x/(qK K:ℂ)^N)
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  simp only [sum_filter]
  simp_rw [f,gb_axisTwo_ite_sum (univ : Finset (MonicDegK K d))]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  have hrow (Q : MonicDegK K (e-2*b)) :
      (if Squarefree Q.val then
        if IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H then
          ∑ B∈axisTwoBRows (s.val^2*Q.val) D.val H (N+gapN-e),
            axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val ((s.val^2*Q.val*B.val+H)/ₘ D.val) B.val *
              axisTwoWeight ρ r s.val Q.val H ((s.val^2*Q.val*B.val+H)/ₘ D.val)
        else 0 else 0) =
      ∑ Z : degreeLT K a, axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val := by
    by_cases hQ : Squarefree Q.val
    · by_cases hg : IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H
      · rw [ite_eq_left hQ,ite_eq_left hg]
        let W (B : K[X]) : ℂ :=
          let A := (s.val^2*Q.val*B+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val A B * axisTwoWeight ρ r s.val Q.val H A
        change (∑ B∈axisTwoBRows (s.val^2*Q.val) D.val H (N+gapN-e), W B.val) = _
        rw [axisTwo_trueB_box_sum (H:=H) ((s.property.1.pow 2).mul Q.property.1) D hg.1 hde W]
        refine sum_congr rfl fun Z _ => ?_
        have hT := axisTwo_trace_mul_square s.property.1 Q.property.1
        have hb : axisTwoB D.val (axisTwoBStar (s.val^2*Q.val) H D.val) (N-e-d)
            (prof H / prof (s.val^2*Q.val) / prof D.val * bump K) Z.val =
            axisTwoBReal s.val Q.val H D.val a Z.val := by
          rw [axisTwoBReal,hT]
        rw [hb]
        unfold axisTwoSignedRow
        rw [ite_eq_left (show Squarefree Q.val ∧ IsCoprime (s.val^2*Q.val) D.val ∧
          IsCoprime (s.val^2*Q.val*D.val) H from ⟨hQ,hg⟩)]
        unfold W axisTwoTrueCoeff
        by_cases ge : IsCoprime (axisTwoBReal s.val Q.val H D.val a Z.val) H
        · simp only [ite_eq_left ge]
          unfold axisTwoAReal
          ring
        · simp only [ite_eq_right ge,zero_mul]
      · rw [ite_eq_left hQ,ite_eq_right hg]
        symm
        apply sum_eq_zero
        intro Z _
        exact ite_eq_right (fun h => hg h.2)
    · rw [ite_eq_right hQ]
      symm
      apply sum_eq_zero
      intro Z _
      exact ite_eq_right (fun h => hQ h.1)
  simp_rw [hrow]
  rw [sum_comm]

end
end SuperPolyChar2.Gap
