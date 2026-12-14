import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series28
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series31
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series34
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series45
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48
import Mathlib.Analysis.SpecificLimits.Normed

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisLift. See entry for licenses and changes.
section Part63CompactAxisLift
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite52x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

set_option maxHeartbeats 4000000 in
def compactAxisInnerSet (D A h : K[X]) (l : ℕ) : Finset K[X] :=
  (monicDivisorsK (D*A+h)).filter fun M => M.natDegree = l ∧ IsCoprime (D*M) h

set_option maxHeartbeats 4000000 in
theorem compact_axis_inner_eq {A : K[X]} (hne : D*A+h ≠ 0) (l : ℕ) :
    compactAxisInnerSet D A h l =
      (compactShortSide D h l).filter (fun M => M ∣ D*A+h) := by
  ext M
  rw [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hne,mem_filter,compactShortSide_mem]
  constructor
  · rintro ⟨⟨hm,hd⟩,hl,hg⟩
    have hD : IsCoprime D (D*A+h) := by
      rw [add_comm]
      exact hg.of_mul_left_left.add_mul_left_right A
    exact ⟨⟨⟨hl,hm⟩,hD.of_isCoprime_of_dvd_right hd,hg⟩,hd⟩
  · rintro ⟨⟨hm,_,hg⟩,hd⟩
    exact ⟨⟨hm.monic,hd⟩,hm.natDegree_eq,hg⟩

set_option maxHeartbeats 4000000 in
theorem compact_axis_lift_sum (a : ℕ) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime D M) (h : K[X]) (w : K[X] → K[X] → W) :
    (∑ A ∈ (univ : Finset (MonicDegK K (l+a))).filter (fun A => M ∣ D*A.val+h),
      w A.val ((D*A.val+h) /ₘ M)) =
      ∑ X₀ : MonicDegK K a, w ((compactAxisLift D h M).1+M*X₀.val)
        (D*X₀.val+(compactAxisLift D h M).2) := by
  let p := compactAxisLift D h M
  have hp : p.1.degree < M.degree ∧ M*p.2 = D*p.1+h := by
    unfold p compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime D M from ⟨hM.monic,hc⟩)]
    exact (compact_axis_lift_exists hM.monic hc h).choose_spec
  have H (F : K[X]) (hm : F.Monic) (hf : F.natDegree = l+a) : p.1.degree < F.degree := by
    refine hp.1.trans_le ?_
    rw [degree_eq_natDegree hM.monic.ne_zero,degree_eq_natDegree hm.ne_zero,hf,
      hM.natDegree_eq]
    exact_mod_cast Nat.le_add_right l a
  let g : MonicDegK K a → MonicDegK K (l+a) := fun X₀ => by
    have hm := hM.monic.mul X₀.property.1
    have hf : (M*X₀.val).natDegree = l+a := by
      rw [hM.monic.natDegree_mul X₀.property.1,hM.natDegree_eq,X₀.property.2]
    have hlt := H _ hm hf
    exact ⟨p.1+M*X₀.val,by rw [add_comm]; exact hm.add_of_left hlt,
      (natDegree_add_eq_right_of_degree_lt hlt).trans hf⟩
  have he (X₀ : MonicDegK K a) : D*(g X₀).val+h = M*(D*X₀.val+p.2) :=
    (compact_axis_lift_gate hM.monic hc h X₀.val).1
  symm
  refine sum_bij (fun X₀ _ => g X₀) ?_ ?_ ?_ ?_
  · intro X₀ _
    exact mem_filter.mpr ⟨mem_univ _,⟨_,he X₀⟩⟩
  · intro X₀ _ X₁ _ hEq
    have hv : p.1+M*X₀.val = p.1+M*X₁.val := congrArg Subtype.val hEq
    exact Subtype.ext (mul_left_cancel₀ hM.monic.ne_zero (add_left_cancel hv))
  · intro A hA
    have hd : M ∣ D*A.val+h := (mem_filter.mp hA).2
    have hd' : M ∣ D*p.1+h := ⟨p.2,hp.2.symm⟩
    have hs : M ∣ A.val-p.1 := by
      apply hc.symm.dvd_of_dvd_mul_left
      rw [mul_sub,← add_sub_add_right_eq_sub _ _ h]
      exact dvd_sub hd hd'
    obtain ⟨x,hx⟩ := hs
    have hlt : (-p.1).degree < A.val.degree := by
      rw [degree_neg]
      exact H _ A.property.1 A.property.2
    have hprod : (M*x).Monic := by
      rw [← hx,sub_eq_add_neg]
      exact A.property.1.add_of_left hlt
    have hmon := Monic.of_mul_monic_left hM.monic hprod
    have hnat : (M*x).natDegree = l+a := by
      rw [← hx,sub_eq_add_neg,natDegree_add_eq_left_of_degree_lt hlt,A.property.2]
    rw [hM.monic.natDegree_mul hmon,hM.natDegree_eq] at hnat
    refine ⟨⟨x,hmon,Nat.add_left_cancel hnat⟩,mem_univ _,Subtype.ext ?_⟩
    change p.1+M*x = A.val
    rw [← hx,add_comm,sub_add_cancel]
  · intro X₀ _
    rw [he X₀,mul_divByMonic_cancel_left _ hM.monic]

set_option maxHeartbeats 4000000 in
theorem compact_axis_full_sum (l a : ℕ) (hD : D.Monic)
    (hh : h.degree < ((D.natDegree+l+a:ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → W) :
    (∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D A.val h l,
      w A.val M ((D*A.val+h) /ₘ M)) =
    ∑ M ∈ compactShortSide D h l, ∑ X₀ : MonicDegK K a,
      w ((compactAxisLift D h M).1+M*X₀.val) M (D*X₀.val+(compactAxisLift D h M).2) := by
  have hne (A : MonicDegK K (l+a)) : D*A.val+h ≠ 0 := by
    apply Monic.ne_zero
    apply (hD.mul A.property.1).add_of_left
    rw [degree_eq_natDegree (hD.mul A.property.1).ne_zero,hD.natDegree_mul A.property.1,
      A.property.2,← Nat.add_assoc]
    exact hh
  simp_rw [fun A => compact_axis_inner_eq (hne A) l, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter]
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  exact compact_axis_lift_sum a hm hc h (fun A F => w A M F)

set_option maxHeartbeats 4000000 in
def compactAxisLiftedWeight (h : K[X]) (w : K[X] → K[X] → K[X] → K[X] → W)
    (D M X₀ : K[X]) : W :=
  w D ((compactAxisLift D h M).1+M*X₀) M (D*X₀+(compactAxisLift D h M).2)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def compactAxisLiftExponent (c : ℕ) : ℕ := 2^((2*c+2)*2)-1

set_option maxHeartbeats 4000000 in
theorem compact_axis_lift_second (R : Finset (MonicDegK K d)) (l a c : ℕ)
    (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
      ‖compactAxisLiftedWeight h w D.val M X₀.val‖^2) ≤
      ((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)) := by
  let T := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hT (D A) : 0 ≤ T D A := mul_nonneg
    (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
  have hsum : (∑ D, ∑ A, T D A^(2*c+1)) ≤
      ((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)) :=
    divisor_shifted_product_moment d (l+a) (2*c+1) hh
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun D _ _ => sum_nonneg fun A _ => pow_nonneg (hT D A) _))
  refine sum_le_sum fun D hD => ?_
  have hh' : h.degree < ((D.val.natDegree+l+a:ℕ) : WithBot ℕ) := by
    rwa [D.property.2,Nat.add_assoc]
  have he := compact_axis_full_sum l a D.property.1 hh'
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
def compactAxisSourceSum (h : K[X]) (R : Finset (MonicDegK K d)) (l a : ℕ)
    (w : K[X] → K[X] → K[X] → K[X] → ℂ) : ℂ :=
  ∑ D ∈ R, ∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D.val A.val h l,
    w D.val A.val M ((D.val*A.val+h) /ₘ M)

set_option maxHeartbeats 4000000 in
def compactAxisInsertedSum {J : ℕ} (h : K[X]) (R : Finset (MonicDegK K d))
    (l a r : ℕ) (ρ : Fin J → ℕ) (w : K[X] → K[X] → K[X] → K[X] → ℂ) : ℂ :=
  ∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
    compactAxisLiftedWeight h w D.val M X₀.val *
      compactAxisWeight ρ r (sqPartK D.val) (sqfCoreK D.val) h (compactAxisLift D.val h M).2 X₀.val

set_option maxHeartbeats 4000000 in
theorem compact_axis_insert_weight {J : ℕ} (R : Finset (MonicDegK K d)) (l a r c : ℕ)
    (ρ : Fin J → ℕ) (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖^2 ≤
      (((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a))) *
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
    have hh' : h.degree < ((D.val.natDegree+l+a:ℕ) : WithBot ℕ) := by
      rwa [D.property.2,Nat.add_assoc]
    rw [compact_axis_full_sum l a D.property.1 hh' (w D.val)]
    unfold L f g compactAxisLiftedWeight
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [he]
  simp_rw [hC]
  have hpos (D : MonicDegK K d) : 0 ≤ C D := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_lift_second R l a c hh w hw)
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

set_option maxHeartbeats 4000000 in
private theorem compact_axis_pay_power {B E : ℕ} {z Q V n : ℝ}
    (hn : 2 ≤ n) (hQ : 0 ≤ Q)
    (hz : z^2 ≤ ((n+1)^E*Q)*V)
    (hV : V*n^(2*E+B*2) ≤ Q) :
    z * n^B ≤ Q := by
  have hn0 : 0 < n := by linarith
  have hp : (n+1)^E ≤ n^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  apply le_of_sq_le_sq _ hQ
  apply le_of_mul_le_mul_right _ (pow_pos hn0 (2*E))
  calc
    (z*n^B)^2*n^(2*E) = z^2*n^(2*E+B*2) := by
      rw [mul_pow,←pow_mul,pow_add,mul_right_comm,mul_assoc]
    _ ≤ ((n+1)^E*Q)*V*n^(2*E+B*2) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ ((n+1)^E*Q)*Q := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ n^(2*E)*Q*Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hQ) hQ
    _ = Q^2*n^(2*E) := by ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_insert_power {J : ℕ} (R : Finset (MonicDegK K d))
    (l a r c B : ℕ) (ρ : Fin J → ℕ)
    (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ)) (hn : 2 ≤ d+(l+a))
    (C : ℝ) (hC : C ≤ (↑(d+(l+a):ℕ):ℝ))
    (hW : ∀ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r /
      ((qK K:ℝ)^a*(qK K:ℝ)^l) ≤ C/(↑(d+(l+a):ℕ):ℝ)^(2*compactAxisLiftExponent c+B*2+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖ *
      (↑(d+(l+a):ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+(l+a)) := by
  let n := d+(l+a)
  let p := 2*compactAxisLiftExponent c+B*2
  let q := (qK K:ℝ)
  have hq : 0 < q := by
    unfold q
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine compact_axis_pay_power hn' (pow_pos hq _).le
    (compact_axis_insert_weight R l a r c ρ hh w hw) ?_
  have hD (D) (hd : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r * (n:ℝ)^p ≤ q^a*q^l := by
    have h : compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r / (q^a*q^l) ≤
        C / (n:ℝ)^(p+1) := hW D hd
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,←mul_assoc] at h
    apply le_of_mul_le_mul_right _ hn0
    exact h.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (mul_comm _ _))
  rw [sum_mul]
  refine (sum_le_sum hD).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : (R.card:ℝ) ≤ q^d := by
    have hle : R.card ≤ qK K^d := (card_le_univ _).trans_eq (card_monicDegK d)
    unfold q
    exact_mod_cast hle
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  change q^d*(q^a*q^l) = q^(d+(l+a))
  rw [mul_comm (q^a),← pow_add,← pow_add]

set_option maxHeartbeats 4000000 in
theorem compact_axis_insert_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (c B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ, l ≤ d →
    68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ R : Finset (MonicDegK K d), (∀ D ∈ R, D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2)) →
    ∀ w : K[X] → K[X] → K[X] → K[X] → ℂ,
    (∀ D ∈ R, ∀ A : MonicDegK K (l+(n-d-l)), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) →
    ‖compactAxisInsertedSum h R l (n-d-l) r ρ w - compactAxisSourceSum h R l (n-d-l) w‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^n := by
  obtain ⟨C,hC,h⟩ := compact_axis_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let p := 2*compactAxisLiftExponent c+B*2+1
  obtain ⟨N,hN⟩ := h p
  obtain ⟨L,hL⟩ := exists_nat_gt C
  refine ⟨max N (max L 2),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,h₃⟩ := show N ≤ n ∧ L ≤ n ∧ 2 ≤ n by omega
  have hCn : C ≤ (n:ℝ) := hL.le.trans (Nat.cast_le.mpr h₂)
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n h₁ d l v hl hd hv
  obtain ⟨hmon,ht,hgap,hW⟩ := hpos
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh R hR w hw
  let ρ := witnessDegree J (d+r+v)
  have ha' : d+(l+(n-d-l)) = n := by omega
  have hW' (D : MonicDegK K d) (hD : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l (n-d-l) r /
        ((qK K:ℝ)^(n-d-l)*(qK K:ℝ)^l) ≤ C/(n:ℝ)^p := by
    obtain ⟨hs,hQ,hsq,he⟩ := sqPartK_props D.property.1
    by_cases hu : IsCoprime D.val h
    · have hu' : IsCoprime (sqfCoreK D.val) h := by
        have hco : IsCoprime ((sqPartK D.val)^2*sqfCoreK D.val) h := he ▸ hu
        exact hco.of_mul_left_right
      have hd' : (sqfCoreK D.val).natDegree+2*(sqPartK D.val).natDegree = d := by
        have hdeg := congrArg natDegree he
        rw [D.property.2,(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
        omega
      have hcut : (sqPartK D.val).natDegree ≤ (Nat.clog 2 n)^2 := by
        by_contra! hbad
        exact hR D hD (mem_filter.mpr ⟨mem_univ _,_,hs,hbad,_,he⟩)
      exact (hW _ _ h hs hQ hsq hu' hne hh hd' hcut).2
    · have hempty : compactShortSide D.val h l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro M hM
        exact hu (compactShortSide_mem.mp hM).2.2.of_mul_left_left
      unfold compactWError
      rw [← he,hempty,sum_empty,zero_div]
      positivity
  have H : h.degree < ((d+(l+(n-d-l)):ℕ) : WithBot ℕ) := by rwa [ha']
  have big : 2 ≤ d+(l+(n-d-l)) := by omega
  have hc' := compact_axis_insert_power R l (n-d-l) r c B ρ H big C
    (by rwa [ha']) (by intro D hD; rw [ha']; exact hW' D hD) w hw
  rw [ha'] at hc'
  exact hc'

end
end SuperPolyChar2.Part63

end Part63CompactAxisLift

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisAbsorb. See entry for licenses and changes.
section Part63CompactAxisAbsorb
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 Part32a Part34
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite52x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite52x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem compact_axis_label_card (L : Finset K[X]) {z : ℕ}
    (hl : ∀ E ∈ L, E.natDegree ≤ z) : L.card ≤ qK K ^ (z+1) := by
  let u : L → degreeLT K (z+1) := fun E => ⟨E.val, by
    rw [mem_degreeLT]
    exact lt_of_le_of_lt degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hl E.val E.property)))⟩
  have hi : Function.Injective u := fun _ _ h => Subtype.ext (congrArg (fun x : degreeLT K (z+1) => x.val) h)
  simpa only [Fintype.card_coe,card_degreeLTK] using Fintype.card_le_of_injective u hi

set_option maxHeartbeats 4000000 in
private theorem compact_axis_scalar_identity (A t n : ℝ) (J B C : ℕ) :
    2*(((A*t)^C*n^(3*J))^2 * (t*(A*t)^(2*C))^2)*n^B =
      2*A^(6*C)*n^(6*J+B)*t^(6*C+2) := by
  simp only [mul_pow,pow_add,pow_mul]
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_gain_absorb (q : ℝ) (hq : 1 < q) {R : ℕ} (hR : 0 < R)
    (J C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ*(R:ℝ) ≤ 1 ∧ ∀ A : ℝ, 0 < A → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ D : ℕ, n ≤ R*D →
      let t := q^(δ*(n:ℝ))
      let W := (A*t)^C*(n:ℝ)^(3*J)
      let G := t*(A*t)^(2*C)
      2*(W^2*G^2*(q^D)⁻¹) ≤ 1/(n:ℝ)^B := by
  let c := 6*C+2
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc : 0 < (c:ℝ) := by unfold c; positivity
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  let δ := 1 / (2*(c:ℝ)*(R:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 2*δ*(R:ℝ) ≤ 1 := by
    have ht : (1:ℝ) ≤ c := by exact_mod_cast (by unfold c; omega : 1 ≤ c)
    unfold δ
    field_simp
    linarith
  refine ⟨δ,hδ,hs,?_⟩
  intro A hA
  let base := q^(δ*(c:ℝ))
  have hb : 1 < base := Real.one_lt_rpow hq (by positivity)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(6*J+B) / base^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hb
  have hlim' := hlim.const_mul (2*A^(6*C))
  rw [mul_zero] at hlim'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim'.eventually_lt_const (by norm_num : (0:ℝ)<1))
  refine ⟨max 1 N,?_⟩
  intro n hn D hD t W G
  have hn0 : (0:ℝ) < n := by exact_mod_cast (max_le_iff.mp hn).1
  have hpay : 2*A^(6*C)*(n:ℝ)^(6*J+B) ≤ t^c := by
    have hp : 2*A^(6*C)*((n:ℝ)^(6*J+B)/base^n) < 1 := hN n (max_le_iff.mp hn).2
    rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) _),one_mul] at hp
    refine hp.le.trans_eq ?_
    unfold base t
    rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_mul_natCast hq0.le,mul_right_comm]
  have hsave : t^c*t^c ≤ q^D := by
    have hnD : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hD
    unfold t
    rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_add hq0,
      ← Real.rpow_natCast q D]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold δ
    field_simp
    linarith
  rw [le_div_iff₀ (pow_pos hn0 _),← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hq0 _),one_mul]
  unfold W G
  rw [compact_axis_scalar_identity]
  exact (mul_le_mul_of_nonneg_right hpay (pow_nonneg
    (Real.rpow_nonneg hq0.le _) _)).trans hsave

end
end SuperPolyChar2.Part63

end Part63CompactAxisAbsorb

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisBlocks. See entry for licenses and changes.
section Part63CompactAxisBlocks
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite52x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite52x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K]
  {s Q M D D' h : K[X]} {d b l t a J r : ℕ}

set_option maxHeartbeats 4000000 in
private theorem compact_short_eq {f g : K[X]} (hM : M.Monic)
    (hf : f.degree < M.degree) (hg : g.degree < M.degree) (hd : M ∣ f-g) :
    f = g := by
  by_contra hn
  have hz := sub_ne_zero.mpr hn
  have hlt := (degree_sub_le f g).trans_lt (max_lt hf hg)
  rw [degree_eq_natDegree hz,degree_eq_natDegree hM.ne_zero,Nat.cast_lt] at hlt
  exact hlt.not_ge (natDegree_le_of_dvd hd hz)

set_option maxHeartbeats 4000000 in
theorem compact_axis_lift_congr (hM : M.Monic) (hD : IsCoprime D M)
    (hc : M ∣ D-D') (h : K[X]) :
    IsCoprime D' M ∧ (compactAxisLift D h M).1 = (compactAxisLift D' h M).1 := by
  obtain ⟨t,ht⟩ := hc
  have hD' : IsCoprime D' M := by
    obtain ⟨u,v,hu⟩ := hD
    refine ⟨u,v+u*t,?_⟩
    linear_combination hu - u*ht
  have hl (E) (he : IsCoprime E M) :
      (compactAxisLift E h M).1.degree < M.degree ∧
        M*(compactAxisLift E h M).2 = E*(compactAxisLift E h M).1 + h := by
    unfold compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime E M from ⟨hM,he⟩)]
    exact (compact_axis_lift_exists hM he h).choose_spec
  obtain ⟨hf,he⟩ := hl D hD
  obtain ⟨hg,he'⟩ := hl D' hD'
  refine ⟨hD',compact_short_eq hM hf hg (hD.symm.dvd_of_dvd_mul_left ?_)⟩
  refine ⟨(compactAxisLift D h M).2-(compactAxisLift D' h M).2 -
    t*(compactAxisLift D' h M).1,?_⟩
  linear_combination -he + he' - (compactAxisLift D' h M).1*ht

variable [Fintype K]

set_option maxHeartbeats 4000000 in
def compactQClass (M : MonicDegK K l) (u : degreeLT K l) (t : ℕ) :
    Finset (MonicDegK K t) :=
  univ.filter (fun Q => M.val ∣ Q.val - u.val)

set_option maxHeartbeats 4000000 in
theorem compact_Q_class_card (M : MonicDegK K l) (u : degreeLT K l) (ht : l ≤ t) :
    (compactQClass M u t).card = qK K^(t-l) := by
  have he := Part33a.card_monicDegK_ap_dvd (N:=t) (Q:=(1:K[X])) (C:= -u.val)
    M.property.1 isCoprime_one_left (M.property.2.le.trans ht)
  simpa only [compactQClass,sub_eq_add_neg,one_mul,M.property.2] using he

set_option maxHeartbeats 4000000 in
theorem compact_Q_class_sum {V : Type*} [AddCommMonoid V] (M : MonicDegK K l)
    (f : MonicDegK K t → V) :
    (∑ u : degreeLT K l, ∑ Q ∈ compactQClass M u t, f Q) = ∑ Q, f Q := by
  let rem (Q : MonicDegK K t) : degreeLT K l := ⟨Q.val %ₘ M.val, by
    rw [Polynomial.mem_degreeLT]
    have he := degree_modByMonic_lt Q.val M.property.1
    rwa [degree_eq_natDegree M.property.1.ne_zero,M.property.2] at he⟩
  have hf (u : degreeLT K l) :
      compactQClass M u t = univ.filter (fun Q => rem Q = u) := by
    ext Q
    rw [compactQClass,mem_filter,mem_filter]
    refine and_congr_right fun _ => ?_
    have h₁ : (rem Q).val.degree < M.val.degree := degree_modByMonic_lt _ M.property.1
    have h₂ : u.val.degree < M.val.degree := by
      rw [degree_eq_natDegree M.property.1.ne_zero,M.property.2]
      exact Polynomial.mem_degreeLT.mp u.property
    have hd : M.val ∣ (rem Q).val - Q.val := dvd_modByMonic_sub _ _
    constructor
    · intro he
      exact Subtype.ext (compact_short_eq M.property.1 h₁ h₂
        (by simpa only [sub_add_sub_cancel] using dvd_add hd he))
    · rintro rfl
      exact (dvd_neg.mp (by rwa [neg_sub]))
  simp_rw [hf]
  exact sum_fiberwise_of_maps_to (fun Q _ => mem_univ (rem Q)) f

set_option maxHeartbeats 4000000 in
theorem compact_Q_class_lift {M : MonicDegK K l} {u : degreeLT K l}
    {Q : MonicDegK K t} (hc : Q ∈ compactQClass M u t)
    (hd : IsCoprime (s^2*Q.val) M.val) (h : K[X]) :
    IsCoprime (s^2*u.val) M.val ∧
      (compactAxisLift (s^2*Q.val) h M.val).1 =
        (compactAxisLift (s^2*u.val) h M.val).1 := by
  apply compact_axis_lift_congr M.property.1 hd
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (mem_filter.mp hc).2 _

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def compactOuterA (α : K[X] → ℂ) (D h M X₀ : K[X]) : ℂ :=
  let A := (compactAxisLift D h M).1 + M*X₀
  if IsCoprime h A then α A else 0

set_option maxHeartbeats 4000000 in
def compactSignedRow (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M X₀ : K[X]) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X₀+e
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    compactOuterA α D h M X₀ *
      (β D * (muK F : ℂ) * tag M F * compactAxisWeight ρ r s Q h e X₀)
  else 0

set_option maxHeartbeats 4000000 in
def compactSignedQ (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M X₀ π : K[X]) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X₀+e
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    β D * (muK F : ℂ) * tag M F *
      (if π ∣ D*F*h then 0 else axisDivisorCount ρ D (axisD (π*Q) F)) /
      (compactWitnessDensity ρ D : ℂ)
  else 0

set_option maxHeartbeats 4000000 in
theorem compact_signed_block_row (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s h X₀ : K[X]) {M : MonicDegK K l} {u : degreeLT K l}
    {Q : MonicDegK K t} (hQ : Q ∈ compactQClass M u t) :
    compactSignedRow ρ r α β tag s Q.val h M.val X₀ =
      compactOuterA α (s^2*u.val) h M.val X₀ *
        ((∑ π ∈ monicIrredFinsetK K r, compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
          (Iq K r:ℂ)) := by
  by_cases ht : Squarefree Q.val ∧ IsCoprime (s^2*Q.val) M.val ∧
      IsCoprime (s^2*Q.val*M.val) h
  · have he : compactOuterA α (s^2*Q.val) h M.val X₀ =
        compactOuterA α (s^2*u.val) h M.val X₀ := by
      unfold compactOuterA
      rw [(compact_Q_class_lift hQ ht.2.1 h).2]
    simp only [compactSignedRow,compactSignedQ,ite_eq_left ht,he,compactAxisWeight_eq]
    rw [← sum_div, ← mul_sum]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · simp only [compactSignedRow,compactSignedQ,ite_eq_right ht,sum_const_zero,zero_div,mul_zero]

set_option maxHeartbeats 4000000 in
theorem compact_signed_block_split (ρ : Fin J → ℕ) (r t : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s h X₀ : K[X]) (M : MonicDegK K l) :
    (∑ Q : MonicDegK K t,compactSignedRow ρ r α β tag s Q.val h M.val X₀) =
      ∑ u : degreeLT K l, ∑ π ∈ monicIrredFinsetK K r,
        compactOuterA α (s^2*u.val) h M.val X₀ *
          (∑ Q ∈ compactQClass M u t, compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
            (Iq K r:ℂ) := by
  rw [← compact_Q_class_sum M]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_div,← mul_sum,sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [compact_signed_block_row ρ r α β tag s h X₀ hQ, sum_div,mul_sum]
  simp only [mul_div_assoc]

set_option maxHeartbeats 4000000 in
abbrev CompactAxisBlockIndex (K : Type*) [Field K] (l a : ℕ) :=
  Σ b : ℕ, MonicDegK K b × MonicDegK K l × MonicDegK K a × degreeLT K l × K[X]

set_option maxHeartbeats 4000000 in
def compactAxisBlocks (K : Type*) [Field K] [Fintype K] (S : Finset ℕ) (l a r : ℕ) :
    Finset (CompactAxisBlockIndex K l a) :=
  S.sigma (fun _ => univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ monicIrredFinsetK K r)

set_option maxHeartbeats 4000000 in
def compactBlockWeight (K : Type*) [Field K] [Fintype K] (d l a r b : ℕ) : ℝ :=
  (qK K:ℝ)^(d-2*b-l) / ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ))

set_option maxHeartbeats 4000000 in
def compactBlockedOuter (α : K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℂ :=
  let s := i.2.1.val
  let M := i.2.2.1.val
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1.val
  compactOuterA α (s^2*u) h M X₀

set_option maxHeartbeats 4000000 in
def compactBlockedInner (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℂ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  (∑ Q ∈ compactQClass M u (d-2*i.1), compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
    (qK K:ℂ)^(d-2*i.1-l)

set_option maxHeartbeats 4000000 in
def compactSignedW (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℂ :=
  (∑ b ∈ S, ∑ s : MonicDegK K b, ∑ M : MonicDegK K l,
    ∑ X₀ : MonicDegK K a, ∑ Q : MonicDegK K (d-2*b),
      compactSignedRow ρ r α β tag s.val Q.val h M.val X₀.val) / (qK K:ℂ)^(d+l+a)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_block_scale (K : Type*) [Field K] [Fintype K]
    (x y : ℂ) (d l a r b : ℕ) :
    x*y / (Iq K r:ℂ) / (qK K:ℂ)^(d+l+a) =
    (compactBlockWeight K d l a r b:ℂ) * x * (y / (qK K:ℂ)^(d-2*b-l)) := by
  have hq : (qK K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hqp := pow_ne_zero (d-2*b-l) hq
  unfold compactBlockWeight
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  apply Eq.trans _ (show (qK K:ℂ)^(d-2*b-l) * ((qK K:ℂ)^(d-2*b-l))⁻¹ *
      (x*y * (Iq K r:ℂ)⁻¹ * ((qK K:ℂ)^(d+l+a))⁻¹) = _ by ring)
  rw [mul_inv_cancel₀ hqp,one_mul]

set_option maxHeartbeats 4000000 in
theorem compact_axis_block_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) :
    compactSignedW ρ S d l a r α β tag h =
      ∑ i ∈ compactAxisBlocks K S l a r,
        (compactBlockWeight K d l a r i.1:ℂ) * compactBlockedOuter α h i *
          compactBlockedInner ρ d β tag h i := by
  rw [compactSignedW,compactAxisBlocks,sum_sigma,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun X₀ _ => ?_
  rw [compact_signed_block_split,sum_div,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun π _ => ?_
  exact compact_block_scale K _ _ d l a r b

set_option maxHeartbeats 4000000 in
private theorem compact_geom (q : ℝ) (hq : 2 ≤ q) (t : ℕ) :
    (∑ b ∈ range t, 1/q^b) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ,← div_div]
    rw [← sum_div,pow_zero,div_one]
    have hp : 0 < q := by linarith
    have hle : (∑ b ∈ range t, 1/q^b) / q ≤ 1 :=
      (div_le_one hp).mpr (ih.trans hq)
    linarith

set_option maxHeartbeats 4000000 in
private theorem compact_block_card_cost (b d l a r : ℕ)
    (ht : 2*b+l ≤ d) (hr : 0 < r) :
    ((qK K:ℝ)^b * ((qK K:ℝ)^l * ((qK K:ℝ)^a * ((qK K:ℝ)^l * (Iq K r:ℝ))))) *
      compactBlockWeight K d l a r b = 1/(qK K:ℝ)^b := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hi : (Iq K r:ℝ) ≠ 0 := by
    have hl := Iq_lower_bound (K:=K) hr
    have hx : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast (show Iq K r ≠ 0 from fun h0 => by
      rw [h0,Nat.mul_zero,Nat.mul_zero] at hl; omega)
  unfold compactBlockWeight
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul,show d+l+a = b+l+a+l+(d-2*b-l)+b by omega]
  simp only [pow_add]
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_block_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (S : Finset ℕ) (d l a r : ℕ) (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) =
      (∑ b ∈ S, 1/(qK K:ℝ)^b) ∧
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) ≤ 2 := by
  have he : (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) =
      ∑ b ∈ S, 1/(qK K:ℝ)^b := by
    rw [compactAxisBlocks,sum_sigma]
    refine sum_congr rfl fun b hb => ?_
    dsimp only
    rw [sum_const]
    simp only [card_product,card_univ,card_monicDegK,card_degreeLTK,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_pow]
    exact compact_block_card_cost b d l a r (ht b hb) hr
  refine ⟨he,he.trans_le ?_⟩
  have hs : S ⊆ range (d+1) := fun b hb =>
    mem_range.mpr (by have := ht b hb; omega)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (compact_geom (qK K:ℝ) (by exact_mod_cast (Fintype.one_lt_card : 2 ≤ qK K)) (d+1))

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_outer_degree (D h : K[X]) (M : MonicDegK K l) (X₀ : MonicDegK K a) :
    IsMonicOfDegree ((compactAxisLift D h M.val).1 + M.val*X₀.val) (l+a) := by
  have hlow : (compactAxisLift D h M.val).1.degree < M.val.degree := by
    unfold compactAxisLift
    split
    · rename_i hx
      exact (compact_axis_lift_exists M.property.1 hx.2 h).choose_spec.1
    · rw [degree_eq_natDegree M.property.1.ne_zero]
      simp
  have hm := M.property.1.mul X₀.property.1
  have hd : (M.val*X₀.val).natDegree = l+a := by
    rw [M.property.1.natDegree_mul X₀.property.1,M.property.2,X₀.property.2]
  have hlt := hlow.trans_le (show M.val.degree ≤ (M.val*X₀.val).degree by
    rw [degree_eq_natDegree M.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,hd,M.property.2]
    exact_mod_cast (show l ≤ l+a by omega))
  rw [add_comm]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd,hm.add_of_left hlt⟩

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_outer_cap (α : K[X] → ℂ) (h : K[X]) {B : ℝ} (hb : 0 ≤ B)
    (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B)
    (i : CompactAxisBlockIndex K l a) : ‖compactBlockedOuter α h i‖ ≤ B := by
  unfold compactBlockedOuter compactOuterA
  dsimp only
  split
  · exact hα _ (compact_outer_degree _ _ _ _)
  · rwa [norm_zero]

set_option maxHeartbeats 4000000 in
private theorem compact_weighted_cs {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (f g : ι → ℂ) (hw : ∀ i ∈ S, 0 ≤ w i) {B : ℝ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B) (hm : (∑ i ∈ S, w i) ≤ 2) :
    ‖∑ i ∈ S, (w i:ℂ) * f i * g i‖^2 ≤ 2*B^2 * ∑ i ∈ S, w i * ‖g i‖^2 := by
  have hcs : (∑ i ∈ S, ‖(w i:ℂ) * f i * g i‖)^2 ≤
      (∑ i ∈ S, w i * ‖f i‖^2) * ∑ i ∈ S, w i * ‖g i‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact le_of_eq (by ring)
  have ha : (∑ i ∈ S, w i * ‖f i‖^2) ≤ 2*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ha
      (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))))

set_option maxHeartbeats 4000000 in
theorem compact_axis_block_cauchy (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B) :
    ‖compactSignedW ρ S d l a r α β tag h‖^2 ≤
      2*B^2 * ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
        ‖compactBlockedInner ρ d β tag h i‖^2 := by
  rw [compact_axis_block_identity]
  exact compact_weighted_cs _ _ _ _ (fun _ _ => by unfold compactBlockWeight; positivity)
    (fun i _ => compact_outer_cap α h hb hα i) (compact_axis_block_mass K S d l a r ht hr).2

set_option maxHeartbeats 4000000 in
def compactBlockDiag (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℝ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  (∑ Q ∈ compactQClass M u (d-2*i.1), ‖compactSignedQ ρ β tag s Q.val h M.val X₀ π‖^2) /
    ((qK K:ℝ)^(d-2*i.1-l))^2

set_option maxHeartbeats 4000000 in
def compactBlockCross (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℝ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  let L := compactQClass M u (d-2*i.1)
  let F := fun Q : MonicDegK K (d-2*i.1) => compactSignedQ ρ β tag s Q.val h M.val X₀ π
  (∑ Q ∈ L, ∑ Q' ∈ L.erase Q, (F Q * star (F Q')).re) / ((qK K:ℝ)^(d-2*i.1-l))^2

set_option maxHeartbeats 4000000 in
private theorem compact_norm_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ S, F i‖^2 = (∑ i ∈ S, ‖F i‖^2) + ∑ i ∈ S, ∑ j ∈ S.erase i, (F i * star (F j)).re := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z*star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm,star_sum,sum_mul_sum,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Complex.re_sum,← sum_erase_add S _ hi,hnorm,add_comm]

set_option maxHeartbeats 4000000 in
theorem compact_axis_block_inner_sq (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) :
    ‖compactBlockedInner ρ d β tag h i‖^2 =
      compactBlockDiag ρ d β tag h i + compactBlockCross ρ d β tag h i := by
  unfold compactBlockedInner compactBlockDiag compactBlockCross
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_natCast,div_pow,compact_norm_split,add_div]

set_option maxHeartbeats 4000000 in
theorem compact_axis_block_cauchy_split (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B) :
    ‖compactSignedW ρ S d l a r α β tag h‖^2 ≤
      2*B^2 * ((∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
        compactBlockDiag ρ d β tag h i) +
        ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
          compactBlockCross ρ d β tag h i) := by
  refine (compact_axis_block_cauchy ρ S d l a r α β tag h ht hr hb hα).trans_eq ?_
  simp only [compact_axis_block_inner_sq,mul_add,sum_add_distrib]

end
end SuperPolyChar2.Part63

end Part63CompactAxisBlocks

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisCoupled. See entry for licenses and changes.
section Part63CompactAxisCoupled
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance localFinite52x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] {J : ℕ}

set_option maxHeartbeats 4000000 in
def compactAxisCoupled (h : K[X]) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D A M F : K[X]) : ℂ :=
  (if IsCoprime h A then α A else 0) * (β D * (muK F : ℂ) * tag M F)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_row_inserted (ρ : Fin J → ℕ) (l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (s Q h : K[X]) :
    (if Squarefree Q then
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X₀ : MonicDegK K a,
        compactAxisLiftedWeight h (compactAxisCoupled h α β tag) (s^2*Q) M X₀.val *
          compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X₀.val
     else 0) =
      ∑ M : MonicDegK K l, ∑ X₀ : MonicDegK K a, compactSignedRow ρ r α β tag s Q h M.val X₀.val := by
  by_cases hq : Squarefree Q
  · rw [ite_eq_left hq,compactShortSide,sum_filter,sum_image (by
      intro x _ y _ he
      exact Subtype.ext he)]
    refine sum_congr rfl fun M _ => ?_
    by_cases hm : IsCoprime (s^2*Q) M.val ∧ IsCoprime (s^2*Q*M.val) h
    · rw [ite_eq_left hm]
      refine sum_congr rfl fun X₀ _ => ?_
      simp only [compactSignedRow, ite_eq_left (And.intro hq hm), compactOuterA,
        compactAxisLiftedWeight, compactAxisCoupled]
      rw [mul_assoc]
    · simp [hm,compactSignedRow,hq]
  · simp [hq,compactSignedRow]

set_option maxHeartbeats 4000000 in
theorem compact_axis_inserted_eq_signed (ρ : Fin J → ℕ)
    (S : Finset ℕ) (d l a r : ℕ) (hS : ∀ b ∈ S, 2*b ≤ d)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) :
    compactAxisInsertedSum h (compactAxisKept K d S) l a r ρ (compactAxisCoupled h α β tag) /
      (qK K:ℂ)^(d+l+a) = compactSignedW ρ S d l a r α β tag h := by
  let f := fun s Q : K[X] =>
    ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X₀ : MonicDegK K a,
      compactAxisLiftedWeight h (compactAxisCoupled h α β tag) (s^2*Q) M X₀.val *
        compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X₀.val
  have he : compactAxisInsertedSum h (compactAxisKept K d S) l a r ρ (compactAxisCoupled h α β tag) =
      ∑ D ∈ compactAxisKept K d S, f (sqPartK D.val) (sqfCoreK D.val) := by
    unfold compactAxisInsertedSum
    refine sum_congr rfl fun D _ => ?_
    unfold f
    rw [← (sqPartK_props D.property.1).2.2.2]
  rw [he,compact_axis_square_sum S hS f,compactSignedW]
  congr 1
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  rw [sum_filter]
  calc
    _ = ∑ Q : MonicDegK K (d-2*b), ∑ M : MonicDegK K l, ∑ X₀ : MonicDegK K a,
        compactSignedRow ρ r α β tag s.val Q.val h M.val X₀.val := by
        exact sum_congr rfl fun Q _ =>
          compact_axis_row_inserted ρ l a r α β tag s.val Q.val h
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 4000000 in
def compactAxisTag (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (M F : K[X]) : ℂ :=
  ∑ E ∈ T M F, γ M E

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_coupled_subset_bound
    (C : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {D A h : K[X]} (hX : D*A ≠ 0) (hY : D*A+h ≠ 0)
    (hα : ‖α A‖ ≤ compactDivisorMass A ^ C)
    (hβ : ‖β D‖ ≤ compactDivisorMass D ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    (S : Finset K[X]) (hS : S ⊆ monicDivisorsK (D*A+h)) :
    ‖∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M ((D*A+h) /ₘ M)‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass (D*A+h))^(2*C+2) := by
  let g := if IsCoprime h A then α A else 0
  have hg : ‖g‖ ≤ compactDivisorMass A ^ C := by
    unfold g
    split
    · exact hα
    · rw [norm_zero]
      exact pow_nonneg (compactDivisorMass_nonneg _) _
  let F := fun M : K[X] => (D*A+h) /ₘ M
  let z := fun M E : K[X] => g * (β D * (muK (F M) : ℂ) * γ M E)
  have hsum : (∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M (F M)) =
      ∑ M ∈ S, ∑ E ∈ T M (F M), z M E := by
    unfold compactAxisCoupled compactAxisTag z g
    simp_rw [mul_sum]
  change ‖∑ M ∈ S, compactAxisCoupled h α β (compactAxisTag T γ) D A M (F M)‖ ≤ _
  rw [hsum]
  refine compact_axis_inner_weight_le hX hY C S (fun M => T M (F M)) z hS
    (fun M _ => hT M (F M)) ?_
  intro M _ E hE
  have hμ : ‖(muK (F M) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one (F M)
  have hush : ‖β D‖ * ‖(muK (F M) : ℂ)‖ ≤ compactDivisorMass D ^ C :=
    (mul_le_of_le_one_right (norm_nonneg _) hμ).trans hβ
  unfold z
  rw [norm_mul,norm_mul,norm_mul,← mul_assoc,mul_comm ‖g‖]
  exact mul_le_mul (mul_le_mul hush hg (norm_nonneg _) (pow_nonneg
    (compactDivisorMass_nonneg _) _)) (hγ M _ E hE)
      (norm_nonneg _) (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
        (pow_nonneg (compactDivisorMass_nonneg _) _))

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_coupled_bounds {d b : ℕ}
    (C l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : h.degree < ((d+b:ℕ) : WithBot ℕ))
    (D : MonicDegK K d) (A : MonicDegK K b)
    (hα : ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let w := compactAxisCoupled h α β (compactAxisTag T γ)
    let Y := D.val*A.val+h
    let P := (compactDivisorMass (D.val*A.val)*compactDivisorMass Y)^(2*C+2)
    ‖∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M (Y /ₘ M)‖ ≤ P ∧
      ∀ M ∈ compactAxisInnerSet D.val A.val h l, ‖w D.val A.val M (Y /ₘ M)‖ ≤ P := by
  have hX := D.property.1.mul A.property.1
  have hlt : h.degree < (D.val*A.val).degree := by
    rw [degree_eq_natDegree hX.ne_zero,D.property.1.natDegree_mul A.property.1,
      D.property.2,A.property.2]
    exact hh
  have hY := (hX.add_of_left hlt).ne_zero
  have H := compact_axis_coupled_subset_bound C α β T γ hX.ne_zero hY hα hβ hT hγ
  intro w Y P
  refine ⟨H _ (filter_subset _ _),?_⟩
  intro M hM
  have hI : M ∈ monicDivisorsK Y := (mem_filter.mp hM).1
  have hb := H {M} (singleton_subset_iff.mpr hI)
  rw [sum_singleton] at hb
  exact hb

set_option maxHeartbeats 4000000 in
def compactAxisAlphaClip (n p : ℕ) (α : K[X] → ℂ) (A : K[X]) : ℂ :=
  if (n:ℝ)^p < ‖α A‖ then 0 else α A

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem compact_axis_clip_norm (n p : ℕ) (α : K[X] → ℂ) (A : K[X]) :
    ‖compactAxisAlphaClip n p α A‖ ≤ ‖α A‖ ∧
      ‖compactAxisAlphaClip n p α A‖ ≤ (n:ℝ)^p := by
  unfold compactAxisAlphaClip
  split
  · rw [norm_zero]
    exact ⟨norm_nonneg _,by positivity⟩
  · exact ⟨le_rfl,le_of_not_gt (by assumption)⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_clip_sub {d : ℕ} (h : K[X]) (R : Finset (MonicDegK K d))
    (l a p : ℕ) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) :
    let n := d+(l+a)
    let w := compactAxisCoupled h α β tag
    let w' := compactAxisCoupled h (compactAxisAlphaClip n p α) β tag
    compactAxisSourceSum h R l a w - compactAxisSourceSum h R l a w' =
      ∑ D ∈ R, ∑ A ∈ (univ : Finset (MonicDegK K (l+a))).filter
        (fun A => (n:ℝ)^p < ‖α A.val‖),
        ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M) := by
  intro n w w'
  unfold compactAxisSourceSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  by_cases hb : (n:ℝ)^p < ‖α A.val‖
  · simp [w',w,compactAxisCoupled,compactAxisAlphaClip,hb]
  · simp [w',w,compactAxisCoupled,compactAxisAlphaClip,hb]

set_option maxHeartbeats 4000000 in
theorem compact_axis_source_trim {d a : ℕ}
    (C B l : ℕ) (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) {h : K[X]} (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (hn : 2 ≤ d+(l+a))
    (hbig : 2^(2*(compactAxisMassExponent (2*C+2)+1+B*2)+1) ≤ d+(l+a))
    (hα : ∀ A : MonicDegK K (l+a), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    let n := d+(l+a)
    let R := univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2)
    let α' := compactAxisAlphaClip n (compactAxisAlphaCut B (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a (compactAxisCoupled h α β tag) -
      compactAxisSourceSum h R l a (compactAxisCoupled h α' β tag)‖ *
        (n:ℝ)^B ≤ 2*(qK K:ℝ)^n := by
  intro n R α' tag
  let w := compactAxisCoupled h α β tag
  let u := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    ∑ M ∈ compactAxisInnerSet D.val A.val h l, w D.val A.val M ((D.val*A.val+h) /ₘ M)
  have hw (D A) : ‖u D A‖ ≤
      (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^(2*C+2) :=
    (compact_axis_coupled_bounds C l α β T γ hh D A (hα A) (hβ D) hT hγ).1
  have hs := compact_axis_bad_square_power B (2*C+2) hh hbig u hw
  have ht := compact_axis_bad_alpha B (2*C+2) C hh hn R (fun A => α A.val) hα u hw
  let V := compactAxisSourceSum h R l a w
  have hsplit : compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l a w - V =
      ∑ D ∈ compactAxisBadSquare K d ((Nat.clog 2 n)^2), ∑ A, u D A := by
    change (∑ D, ∑ A, u D A) - (∑ D ∈ R, ∑ A, u D A) = _
    exact sub_eq_iff_eq_add'.mpr (sum_sdiff (subset_univ _)).symm
  have hclip := compact_axis_clip_sub h R l a (compactAxisAlphaCut B (2*C+2) C) α β tag
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ V _)
    (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  rw [add_mul,two_mul,hsplit]
  apply add_le_add hs
  unfold V w α'
  rw [hclip]
  exact ht

set_option maxHeartbeats 4000000 in
private theorem compact_axis_three_errors {N B : ℕ} {q : ℕ} (hq : 0 < q)
    (hn : 3 ≤ N) (X Y Z : ℂ)
    (hxy : ‖X-Y‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^N)
    (hzy : ‖Z-Y‖*(N:ℝ)^(B+1) ≤ (q:ℝ)^N) :
    ‖X/(q:ℂ)^N-Z/(q:ℂ)^N‖ * (N:ℝ)^B ≤ 1 := by
  have hQ : 0 < (q:ℝ)^N := by positivity
  have he : ‖X-Z‖*(N:ℝ)^(B+1) ≤ 2*(q:ℝ)^N+(q:ℝ)^N := by
    refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ Y _)
      (by positivity)).trans ?_
    rw [add_mul,norm_sub_rev Y Z]
    exact add_le_add hxy hzy
  rw [← sub_div,norm_div,norm_pow,Complex.norm_natCast,div_mul_eq_mul_div,
    div_le_iff₀ hQ,one_mul]
  have hN : (3:ℝ) ≤ N := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by linarith)
  rw [mul_assoc,←pow_succ]
  exact he.trans (by nlinarith only [hN,hQ])

set_option maxHeartbeats 4000000 in
theorem compact_axis_coupled_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ,
    2*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M F, T M F ⊆ monicDivisorsK F) →
    (∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let α' := compactAxisAlphaClip n (compactAxisAlphaCut (B+1) (2*C+2) C) α
    let tag := compactAxisTag T γ
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
          (compactAxisCoupled h α β tag) / (qK K:ℂ)^n -
        compactSignedW ρ S d l (n-d-l) r α' β tag h‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨N,hN⟩ := compact_axis_insert_uniform K hJ (2*C+2) (B+1)
  let N' := 2^(2*(compactAxisMassExponent (2*C+2)+1+(B+1)*2)+1)
  refine ⟨max N (max N' 3),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,h₃⟩ := show N ≤ n ∧ N' ≤ n ∧ 3 ≤ n by omega
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,hW⟩ := hN n h₁ d l v (by omega) hd hv
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh α β T γ hα hβ hT hγ S α' tag
  have ha' : d+(l+(n-d-l)) = n := by omega
  have hh' : h.degree < ((d+(l+(n-d-l)):ℕ) : WithBot ℕ) := by rwa [ha']
  have hS (b) (hb : b ∈ S) : 2*b ≤ d := by
    have := (mem_filter.mp hb).2
    omega
  let R := compactAxisKept K d S
  have hR : R = univ \ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    compact_axis_kept_eq K hl
  have hOK (D) (hD : D ∈ R) : D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2) :=
    (mem_sdiff.mp (hR ▸ hD)).2
  have htrim := compact_axis_source_trim (a:=n-d-l) C (B+1) l α β T γ hh'
    (by omega) (by rwa [ha']) hα hβ hT hγ
  dsimp only at htrim
  rw [ha',← hR] at htrim
  have hrest := hW h hne hh R hOK (compactAxisCoupled h α' β tag) (by
    intro D _ A M hM
    exact (compact_axis_coupled_bounds C l α' β T γ hh' D A
      ((compact_axis_clip_norm _ _ α A.val).1.trans (hα A)) (hβ D) hT hγ).2 M hM)
  rw [← compact_axis_inserted_eq_signed _ _ _ _ _ _ hS,ha]
  exact compact_axis_three_errors (show 0 < qK K from Fintype.card_pos)
    h₃ _ _ _ htrim hrest

end
end SuperPolyChar2.Part63

end Part63CompactAxisCoupled

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisOffDiagonal. See entry for licenses and changes.
section Part63CompactAxisOffDiagonal
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite52x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite52x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m : ℕ} {π : K[X]}

set_option maxHeartbeats 4000000 in
def compactAxisSection (π : K[X]) (a : ℕ) (U : MonicDegK K k) : MonicDegK K a :=
  if h : ∃ Z : MonicDegK K a, axisD π Z.val = U.val then h.choose
  else ⟨X^a,monic_X_pow a,natDegree_X_pow a⟩

set_option maxHeartbeats 4000000 in
theorem compact_axis_single_equiv (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    ∃ e : MonicDegK K k × degreeLT K m ≃ MonicDegK K a,
      ∀ U x, axisD π (e (U,x)).val = U.val ∧
        (e (U,x)).val = (compactAxisSection π a U).val + π*x.val^2 := by
  have hF (Z : MonicDegK K a) : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hU (Z : MonicDegK K a) : (axisD π Z.val).Monic ∧ (axisD π Z.val).natDegree = k := by
    have hd : (π * Z.val).natDegree = 2*k+1 := (hp.mul (hF Z)).natDegree_eq.trans hk
    have ht := axisD_monic_and_deg_of_odd_prod hp.monic Z.property.1 hd
    exact ⟨ht.1,ht.2.1⟩
  let U : MonicDegK K a → MonicDegK K k := fun Z => ⟨axisD π Z.val,hU Z⟩
  have hfib (Z : MonicDegK K a) :
      ∃ x : degreeLT K m, Z.val = (compactAxisSection π a (U Z)).val + π*x.val^2 := by
    apply (axisD_monic_fiber_iff hp hs hm (hF Z) (hF _)).mp
    have hex : ∃ Y : MonicDegK K a, axisD π Y.val = (U Z).val := ⟨Z,rfl⟩
    unfold compactAxisSection
    rw [dite_eq_left hex]
    exact hex.choose_spec.symm
  let R : MonicDegK K a → MonicDegK K k × degreeLT K m :=
    fun Z => (U Z,(hfib Z).choose)
  have hrec (Z : MonicDegK K a) :
      Z.val = (compactAxisSection π a (R Z).1).val + π*(R Z).2.val^2 :=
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
theorem compact_axis_section_spec (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    axisD π (compactAxisSection π a U).val = U.val := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  obtain ⟨hx,hy⟩ := he U 0
  simpa only [hy,Submodule.coe_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hx

set_option maxHeartbeats 4000000 in
def compactAxisFibreStart (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : K[X] :=
  s^2*Q*(compactAxisSection π a U).val + (compactAxisLift (s^2*Q) h M).2

set_option maxHeartbeats 4000000 in
def compactAxisFibreF (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) (x : K[X]) : K[X] :=
  compactAxisFibreStart s Q h M π a U + s^2*Q*π*x^2

set_option maxHeartbeats 4000000 in
def compactAxisFrozen (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := compactAxisFibreStart s Q h M π a U
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    β D * (if π ∣ D*F*h then 0 else axisDivisorCount ρ D (longConductor π s Q e U.val)) /
      (compactWitnessDensity ρ D : ℂ)
  else 0

set_option maxHeartbeats 4000000 in
def compactAxisLeaf (tag : K[X] → K[X] → ℂ) (s Q h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) : ℂ :=
  let F := compactAxisFibreF s Q h M π a U x
  (muK F : ℂ) * tag M F

set_option maxHeartbeats 4000000 in
theorem compact_axis_fibre_F (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    s^2*Q*((compactAxisSection π a U).val+π*x^2)+(compactAxisLift (s^2*Q) h M).2 =
      compactAxisFibreF s Q h M π a U x := by
  unfold compactAxisFibreF compactAxisFibreStart
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_fibre_mask (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    (x : K[X]) :
    π ∣ s^2*Q*compactAxisFibreF s Q h M π a U x*h ↔
      π ∣ s^2*Q*compactAxisFibreStart s Q h M π a U*h := by
  unfold compactAxisFibreF
  rw [mul_add,add_mul]
  exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_left π _) _) _) _)

set_option maxHeartbeats 4000000 in
theorem compact_axis_signed_factor (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) (U : MonicDegK K k) (x : K[X]) :
    compactSignedQ ρ β tag s Q h M ((compactAxisSection π a U).val+π*x^2) π =
      compactAxisFrozen ρ β s Q h M π a U * compactAxisLeaf tag s Q h M π a U x := by
  have hU : axisD π ((compactAxisSection π a U).val+π*x^2) = U.val :=
    ((axisD_fiber_iff hs).mpr ⟨x,rfl⟩).trans (compact_axis_section_spec hp hs hm hk U)
  have hc := longConductor_eq_axisD π s Q (compactAxisLift (s^2*Q) h M).2
    ((compactAxisSection π a U).val+π*x^2)
  rw [hU,compact_axis_fibre_F] at hc
  unfold compactSignedQ compactAxisFrozen compactAxisLeaf
  dsimp only
  rw [compact_axis_fibre_F,← hc,compact_axis_fibre_mask]
  split
  · ring
  · exact (zero_mul _).symm

set_option maxHeartbeats 4000000 in
def compactAxisJointLeaf (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℂ :=
  ∑ x : degreeLT K m, compactAxisLeaf tag s Q₀ h M π a U x.val *
    star (compactAxisLeaf tag s Q₁ h M π a U x.val)

set_option maxHeartbeats 4000000 in
def compactAxisCrossRay (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) : ℝ :=
  (compactAxisFrozen ρ β s Q₀ h M π a U * star (compactAxisFrozen ρ β s Q₁ h M π a U) *
    compactAxisJointLeaf tag s Q₀ Q₁ h M π a m U).re

set_option maxHeartbeats 4000000 in
theorem compact_axis_pair_signed (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q₀ Q₁ h M : K[X])
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    (∑ Z : MonicDegK K a, (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re) =
      ∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s Q₀ Q₁ h M π a m U := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  rw [← e.sum_comp (fun Z => (compactSignedQ ρ β tag s Q₀ h M Z.val π *
      star (compactSignedQ ρ β tag s Q₁ h M Z.val π)).re),Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [compactAxisCrossRay,compactAxisJointLeaf,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [(he U x).2,compact_axis_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    compact_axis_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul]
  apply congrArg Complex.re
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_cross_support {ρ : Fin J → ℕ} {β : K[X] → ℂ}
    {tag : K[X] → K[X] → ℂ} {s Q₀ Q₁ h M : K[X]} {U : MonicDegK K k}
    (hp : IsMonicOfDegree π r) (hs : Squarefree π)
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hn : compactAxisCrossRay ρ β tag s Q₀ Q₁ h M π a m U ≠ 0) :
    ∃ x : degreeLT K m, ∃ Z : MonicDegK K a,
      Z.val = (compactAxisSection π a U).val + π*x.val^2 ∧
      compactSignedQ ρ β tag s Q₀ h M Z.val π ≠ 0 ∧
      compactSignedQ ρ β tag s Q₁ h M Z.val π ≠ 0 := by
  obtain ⟨e,he⟩ := compact_axis_single_equiv hp hs hm hk
  by_contra hbad
  apply hn
  rw [compactAxisCrossRay,compactAxisJointLeaf,mul_sum,Complex.re_sum]
  refine sum_eq_zero fun x _ => ?_
  have ht : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π *
      star (compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π) = 0 := by
    by_cases hz : compactSignedQ ρ β tag s Q₀ h M (e (U,x)).val π = 0
    · rw [hz,zero_mul]
    · have hz' : compactSignedQ ρ β tag s Q₁ h M (e (U,x)).val π = 0 := by
        by_contra hh
        exact hbad ⟨x,e (U,x),(he U x).2,hz,hh⟩
      rw [hz',star_zero,mul_zero]
  rw [(he U x).2,compact_axis_signed_factor ρ β tag s Q₀ h M hp hs hm hk,
    compact_axis_signed_factor ρ β tag s Q₁ h M hp hs hm hk,star_mul] at ht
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
def compactAxisOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℝ :=
  ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ M : MonicDegK K l, ∑ u : degreeLT K l,
    ∑ π ∈ monicIrredFinsetK K r, ∑ Q₀ ∈ compactQClass M u (d-2*b),
      ∑ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U) /
          ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l))

set_option maxHeartbeats 4000000 in
theorem compact_axis_cross_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockCross ρ d β tag h i) =
      compactAxisOffDiagonal ρ S d l a r k m β tag h := by
  rw [compactAxisBlocks,sum_sigma,compactAxisOffDiagonal]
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
    (compact_axis_pair_signed ρ β tag s.val Q₀.val Q₁.val h M.val
      ⟨hd,hp⟩ hi.squarefree hm hk)

end
end SuperPolyChar2.Part63

end Part63CompactAxisOffDiagonal

