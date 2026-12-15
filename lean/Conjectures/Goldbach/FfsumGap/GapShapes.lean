import Conjectures.Goldbach.FfsumGap.GapProfile

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneSource -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63 Part36b1b Part34
open scoped Classical
noncomputable section
noncomputable local instance AxisOneSourcefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

set_option maxHeartbeats 4000000 in
def axisOneSourceSum (n : ℕ) (h : K[X]) (d e : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) : ℂ :=
  ∑ D : MonicDegK K d, ∑ A : MonicDegK K (n-gapN-d),
    ∑ M ∈ (compactBrunDivs e (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h),
      if IsCoprime h A.val then
        β D.val * α A.val * (muK ((D.val*A.val+h)/ₘ M):ℂ) *
          tag M ((D.val*A.val+h)/ₘ M) else 0

set_option maxHeartbeats 4000000 in
omit [Fintype K] in
theorem axisOne_shift_degree {n : ℕ} {F : K[X]} (hF : IsMonicOfDegree F n)
    (hh : IsMonicOfDegree h (n+gapN)) : IsMonicOfDegree (F+h) (n+gapN) := by
  have gp := gap_pos
  have hz : F.degree < h.degree := by
    rw [degree_eq_natDegree hF.ne_zero,degree_eq_natDegree hh.ne_zero,
      hF.natDegree_eq,hh.natDegree_eq,Nat.cast_lt]
    omega
  simpa only [add_comm F h] using
    (show IsMonicOfDegree (h+F) (n+gapN) from
      ⟨(natDegree_add_eq_left_of_degree_lt hz).trans hh.natDegree_eq,
        hh.monic.add_of_left hz⟩)

set_option maxHeartbeats 4000000 in
theorem axisOne_source_eq {n : ℕ} (hn : d+l≤n-gapN) (hpos : gapN≤n)
    (hh : IsMonicOfDegree h n) (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) :
    axisOneSourceSum n h d l α β tag =
      compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-gapN-d-l)
        (compactAxisCoupled h α β tag) := by
  have gp := gap_pos
  unfold axisOneSourceSum compactAxisSourceSum
  rw [show l+(n-gapN-d-l)=n-gapN-d by omega]
  refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => ?_
  have hn' : d+(n-gapN-d)+gapN=n := by omega
  have hprod : IsMonicOfDegree (D.val*A.val) (d+(n-gapN-d)) :=
    (show IsMonicOfDegree D.val d from ⟨D.property.2,D.property.1⟩).mul
      (show IsMonicOfDegree A.val (n-gapN-d) from ⟨A.property.2,A.property.1⟩)
  have hs := axisOne_shift_degree hprod (hn'.symm ▸ hh)
  have hsame : (compactBrunDivs l (D.val*A.val+h)).filter
      (fun M => IsCoprime D.val M ∧ IsCoprime (D.val*M) h) =
      compactAxisInnerSet D.val A.val h l := by
    ext M
    simp only [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hs.ne_zero,
      mem_compactBrunDivs]
    constructor
    · rintro ⟨⟨hm,hd,hdiv⟩,_,hg⟩
      exact ⟨⟨hm,hdiv⟩,hd,hg⟩
    · rintro ⟨⟨hm,hd⟩,he,hg⟩
      have hC : IsCoprime D.val (D.val*A.val+h) := by
        rw [add_comm]
        exact hg.of_mul_left_left.add_mul_left_right A.val
      exact ⟨⟨hm,he,hd⟩,hC.of_isCoprime_of_dvd_right hd,hg⟩
  rw [hsame]
  refine sum_congr rfl fun M _ => ?_
  unfold compactAxisCoupled
  split_ifs <;> ring

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisOne -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
noncomputable local instance BrunAxisOnefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] {n d e : ℕ} {H : K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_axisOne_reindex (hd : d ≤ n-gapN)
    (f : K[X] → K[X] → ℂ) (D : MonicDegK K d) :
    (∑ F : MonicDegK K (n-gapN), if D.val ∣ F.val then f (F.val /ₘ D.val) F.val else 0) =
      ∑ A : MonicDegK K (n-gapN-d), f A.val (D.val*A.val) := by
  have gp := gap_pos
  rw [←sum_filter]
  symm
  apply sum_bij (fun A _ => (⟨D.val*A.val,D.property.1.mul A.property.1,
    by rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]; omega⟩ :
      MonicDegK K (n-gapN)))
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_right ..⟩
  · intro A _ B _ hAB
    exact Subtype.ext (mul_left_cancel₀ D.property.1.ne_zero (congrArg Subtype.val hAB))
  · intro F hF
    obtain ⟨hm,hq,hdeg⟩ := compactBrun_quotient F.property.1 D.property.1 (mem_filter.mp hF).2
    rw [D.property.2,F.property.2] at hdeg
    exact ⟨⟨_,hm,by omega⟩,mem_univ _,Subtype.ext hq⟩
  · intro A _
    dsimp only
    rw [mul_divByMonic_cancel_left _ D.property.1]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_axisOne (hd : d ≤ n-gapN) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d β α)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) : ℂ) =
      axisOneSourceSum n H d e (fun A => (α A:ℂ)) (fun D => (β D:ℂ))
        (fun M B => (γ M:ℂ)*(κ B:ℂ)) := by
  have gp := gap_pos
  let w := compactBrunRow e γ (fun B => compactBrunMu B*κ B)
  let g (D A F : K[X]) : ℂ :=
    ((if IsCoprime H F then β D*α A*w (F+H) else 0 : ℝ) : ℂ)
  have key (F : MonicDegK K (n-gapN)) :
      ((if IsCoprime H F.val then compactBrunRow d β α F.val*w (F.val+H) else 0 : ℝ) : ℂ) =
      ∑ D : MonicDegK K d, if D.val∣F.val then g D.val (F.val /ₘ D.val) F.val else 0 := by
    rw [compactBrunRow_univ d]
    by_cases hc : IsCoprime H F.val
    · rw [ite_eq_left hc,sum_mul,Complex.ofReal_sum]
      refine sum_congr rfl fun D _ => ?_
      by_cases hh : D.val∣F.val <;> simp [hc,hh,g]
    · simp [hc,g]
  rw [goldbachGatedBracket,movingGatedBracket,Complex.ofReal_sum,axisOneSourceSum]
  change (∑ F : MonicDegK K (n-gapN), ((if IsCoprime H F.val then
    compactBrunRow d β α F.val * w (F.val+H) else 0 : ℝ) : ℂ)) = _
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [gb_brun_axisOne_reindex hd (g D.val) D]
  refine sum_congr rfl fun A _ => ?_
  have hh (M : K[X]) (hM : M ∈ compactBrunDivs e (D.val*A.val+H)) :
      IsCoprime H (D.val*A.val) ↔ (IsCoprime D.val M ∧ IsCoprime (D.val*M) H) ∧
        IsCoprime H A.val := by
    simpa only [mul_divByMonic_cancel_left _ D.property.1] using
      compactBrun_crt_gate (D.property.1.mul A.property.1) D.property.1 (dvd_mul_right ..)
        (mem_compactBrunDivs.mp hM).2.2
  rw [sum_filter]
  by_cases hA : IsCoprime H (D.val*A.val)
  · simp only [g,hA,ite_true,w,compactBrunRow,mul_sum,Complex.ofReal_sum]
    refine sum_congr rfl fun M hM => ?_
    have hs := (hh M hM).mp hA
    rw [ite_eq_left hs.1,ite_eq_left hs.2]
    simp only [Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
    ring
  · simp only [g,hA,ite_false,Complex.ofReal_zero]
    symm
    apply sum_eq_zero
    intro M hM
    by_cases hp : IsCoprime D.val M ∧ IsCoprime (D.val*M) H
    · rw [ite_eq_left hp,ite_eq_right (fun hb => hA ((hh M hM).mpr ⟨hp,hb⟩))]
    · exact ite_eq_right hp

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisTwo -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunAxisTwofintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e y z R k : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
private theorem gb_brun_axisTwo_reindex (hn : gapN ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (D : MonicDegK K d) (M : MonicDegK K e)
    (w : K[X] → K[X] → ℂ) :
    (∑ F ∈ compactCRTLayer (n-gapN) D.val M.val H,w (F.val /ₘ D.val) ((F.val+H)/ₘ M.val)) =
      ∑ B : MonicDegK K (n-e),
        if D.val ∣ M.val*B.val+H ∧ prof (M.val*B.val) = prof H * bump K then
          w ((M.val*B.val+H)/ₘ D.val) B.val else 0 := by
  have gp := gap_pos
  rw [←sum_filter]
  symm
  have hN : n-gapN+gapN=n := by omega
  have hprod (B : MonicDegK K (n-e)) : (M.val*B.val).natDegree = n := by
    rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]
    omega
  let fb (B : MonicDegK K (n-e)) (hB : B ∈ ((univ : Finset (MonicDegK K (n-e))).filter
      (fun B => D.val ∣ M.val*B.val+H ∧ prof (M.val*B.val) = prof H * bump K))) :
      MonicDegK K (n-gapN) := ⟨M.val*B.val+H,
    (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mp (mem_filter.mp hB).2.2⟩
  apply sum_bij fb
  · intro B hB
    apply mem_compactCRTLayer.mpr
    refine ⟨(mem_filter.mp hB).2.1,?_⟩
    change M.val ∣ (M.val*B.val+H)+H
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact dvd_mul_right ..
  · intro B hB C hC heq
    exact Subtype.ext (mul_left_cancel₀ M.property.1.ne_zero
      (add_right_cancel (congrArg Subtype.val heq)))
  · intro F hF
    obtain ⟨hfd,hfm⟩ := mem_compactCRTLayer.mp hF
    obtain ⟨hgm,hgd⟩ := brun_short_complement (by omega) hm hH F
    obtain ⟨hb,hbq,hbdeg⟩ := compactBrun_quotient hgm M.property.1 hfm
    let B : MonicDegK K (n-e) := ⟨_,hb,by rw [M.property.2,hgd] at hbdeg; omega⟩
    have heq : M.val*B.val+H = F.val := by
      dsimp only [B]
      rw [hbq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have ht := (axisTwo_add_profile (M.property.1.mul B.property.1) hm
      ((hprod B).trans hN.symm) (hH.trans hN.symm)).mpr
        (show (M.val*B.val+H).Monic ∧ (M.val*B.val+H).natDegree=n-gapN from heq ▸ F.property)
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,heq ▸ hfd,ht⟩,Subtype.ext heq⟩
  · intro B hB
    change w _ B.val = w _ (((M.val*B.val+H)+H)/ₘ M.val)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_divByMonic_cancel_left _ M.property.1]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_axisTwo (hn : gapN ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (α β γ κ : K[X] → ℝ) :
    ((goldbachGatedBracket n H (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β α)) : ℂ) =
      axisTwoSourceSum n H d e (fun B => (α B:ℂ)) (fun M => (β M:ℂ))
        (fun D A => (γ D:ℂ)*(κ A:ℂ)) := by
  have gp := gap_pos
  rw [goldbachGatedBracket,compactBrun_bracket_CRT,axisTwoSourceSum]
  simp only [Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun D _ => ?_
  let f (A B : K[X]) : ℂ :=
    (if IsCoprime H A then
      ((γ D.val*(compactBrunMu A*κ A)*(β M.val*α B):ℝ):ℂ) else 0)
  by_cases hc : IsCoprime D.val M.val ∧ IsCoprime (D.val*M.val) H
  · have key (F : MonicDegK K (n-gapN)) :
        ((if IsCoprime H (F.val /ₘ D.val) then
          γ D.val*(compactBrunMu (F.val /ₘ D.val)*κ (F.val /ₘ D.val))*
            (β M.val*α ((F.val+H)/ₘ M.val)) else 0:ℝ):ℂ) =
          f (F.val /ₘ D.val) ((F.val+H)/ₘ M.val) := by
      by_cases h : IsCoprime H (F.val /ₘ D.val) <;> simp [f,h]
    rw [ite_eq_left hc,Complex.ofReal_sum]
    simp only [key]
    rw [gb_brun_axisTwo_reindex hn hm hH he D M f,mul_sum]
    refine sum_congr rfl fun B _ => ?_
    by_cases hd : D.val ∣ M.val*B.val+H
    · by_cases ht : prof (M.val*B.val) = prof H * bump K
      · have hprod := M.property.1.mul B.property.1
        have hbd : (M.val*B.val).natDegree=n-gapN+gapN := by
          rw [M.property.1.natDegree_mul B.property.1,M.property.2,B.property.2]; omega
        have hf := (axisTwo_add_profile hprod hm hbd (by omega : H.natDegree=n-gapN+gapN)).mp ht
        obtain ⟨_,hqa,_⟩ := compactBrun_quotient hf.1 D.property.1 hd
        have hab : M.val*B.val = D.val*((M.val*B.val+H)/ₘ D.val)+H := by
          rw [hqa,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        have hg : IsCoprime H ((M.val*B.val+H)/ₘ D.val) ↔ IsCoprime B.val H :=
          isCoprime_comm.trans (axisTwo_gate_iff hab hc.2)
        by_cases hh : IsCoprime B.val H
        · simp only [f,hd,ht,hc.1.symm,hc.2,and_true,ite_true,hh,hg,
            Complex.ofReal_mul,compactBrunMu,Complex.ofReal_intCast]
          ring
        · simp [f,hd,ht,hh,hg]
      · simp [ht]
    · simp [hd]
  · rw [ite_eq_right hc,Complex.ofReal_zero,mul_sum]
    symm
    apply sum_eq_zero
    intro B _
    rw [ite_eq_right (fun h => hc ⟨h.1.symm,h.2.1⟩),mul_zero]

end
end SuperPolyChar2.Gap


/- Source Part64BrunAxisLabels -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunAxisLabelsfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e y z R k : ℕ} {H : K[X]} {I : Finset K[X]}

set_option maxHeartbeats 4000000 in
def BrunAxisWeights (a b z : ℕ) (α β : K[X] → ℂ)
    (S : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ) : Prop :=
    (∀ A : MonicDegK K a, ‖α A.val‖ ≤ compactDivisorMass A.val ^ 2) ∧
    (∀ D : MonicDegK K b, ‖β D.val‖ ≤ compactDivisorMass D.val ^ 2) ∧
    (∀ M, ∀ E ∈ S M, E.Monic ∧ E.natDegree ≤ z) ∧
    (∀ M, ∀ E ∈ S M, ‖ξ M E‖ ≤ compactDivisorMass M ^ 2 * compactDivisorMass E ^ 2)

set_option maxHeartbeats 4000000 in
def GoldbachBrunOneShape (n : ℕ) (H : K[X]) (d e z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
    BrunAxisWeights (n-gapN-d) d z α β L ξ ∧
      (b:ℂ) = axisOneSourceSum n H d e α β (compactAxisShortTag L ξ)

set_option maxHeartbeats 4000000 in
def GoldbachBrunTwoShape (n : ℕ) (H : K[X]) (d e z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
    BrunAxisWeights (n-e) e z α β L ξ ∧
      (b:ℂ) = axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem gb_brun_tau_one {F : K[X]} (hf : F.Monic) : 1 ≤ compactDivisorMass F ^ 2 :=
  one_le_pow₀ (compactDivisorMass_one_le hf.ne_zero)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem gb_brun_tau_short {F : K[X]} (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F ^ 2 := by
  have gp := gap_pos
  rw [sq]
  exact (compactBrunU_axis_bound R hI hF).trans (le_mul_of_one_le_right
    (compactDivisorMass_nonneg F) (compactDivisorMass_one_le hF.ne_zero))

set_option maxHeartbeats 4000000 in
private def gbBrunLabels (S : Finset K[X]) (M : K[X]) : Finset K[X] :=
  if M.Monic then S else ∅

set_option maxHeartbeats 4000000 in
private def gbBrunXi (γ c : K[X] → ℝ) (M E : K[X]) : ℂ := (γ M:ℂ)*(c E:ℂ)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem gb_brun_weights (a b : ℕ) (β γ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1) :
    BrunAxisWeights a b z (fun A => (muK A:ℂ)) (fun D => (β D:ℂ))
      (gbBrunLabels S) (gbBrunXi γ c) := by
  have gp := gap_pos
  have hmem (M E : K[X]) (he : E ∈ gbBrunLabels S M) : M.Monic ∧ E ∈ S := by
    by_cases hm : M.Monic
    · exact ⟨hm,by simpa only [gbBrunLabels,ite_eq_left hm] using he⟩
    · simp [gbBrunLabels,hm] at he
  refine ⟨?_,?_,fun M E he => hS E (hmem M E he).2,?_⟩
  · intro A
    refine le_trans ?_ (gb_brun_tau_one A.property.1)
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  · intro D
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hβ D.val D.property.1
  · intro M E he
    obtain ⟨hm,hs⟩ := hmem M E he
    simp only [gbBrunXi,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hγ M hm) ((hc E hs).trans (gb_brun_tau_one (hS E hs).1))
      (abs_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem gb_brun_tag_eq {M B : K[X]} (hm : M.Monic) (γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ) (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    (γ M:ℂ)*(κ B:ℂ) = compactAxisShortTag (gbBrunLabels S) (gbBrunXi γ c) M B := by
  have gp := gap_pos
  simp only [compactAxisShortTag,gbBrunLabels,ite_eq_left hm,gbBrunXi,hκ,Complex.ofReal_sum,mul_sum]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem goldbach_brun_oneShape (hd : d ≤ n-gapN) (β γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunOneShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d β compactBrunMu)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) := by
  have gp := gap_pos
  refine ⟨fun A => (muK A:ℂ),fun D => (β D:ℂ),gbBrunLabels S,gbBrunXi γ c,
    gb_brun_weights _ _ β γ S c hβ hγ hS hc,?_⟩
  rw [goldbach_brun_axisOne hd]
  unfold axisOneSourceSum
  refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => sum_congr rfl fun M hM => ?_
  by_cases h : IsCoprime H A.val
  · rw [ite_eq_left h,ite_eq_left h]
    dsimp only
    simp only [compactBrunMu,Complex.ofReal_intCast]
    rw [gb_brun_tag_eq (mem_compactBrunDivs.mp (mem_filter.mp hM).1).1 γ κ S c hκ]
  · simp [h]

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_twoShape (hn : gapN ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (β γ κ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ M : K[X], M.Monic → |β M| ≤ compactDivisorMass M ^ 2)
    (hγ : ∀ D : K[X], D.Monic → |γ D| ≤ compactDivisorMass D ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunTwoShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β compactBrunMu)) := by
  have gp := gap_pos
  refine ⟨fun B => (muK B:ℂ),fun M => (β M:ℂ),gbBrunLabels S,gbBrunXi γ c,
    gb_brun_weights _ _ β γ S c hβ hγ hS hc,?_⟩
  rw [goldbach_brun_axisTwo hn hm hH he]
  unfold axisTwoSourceSum
  refine sum_congr rfl fun M _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun D _ => sum_congr rfl fun B _ => ?_
  split_ifs <;> try rfl
  exact congrArg (_ * ·) (gb_brun_tag_eq D.property.1 γ κ S c hκ)

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem gb_brun_ones_label {F : K[X]} :
    (1:ℝ) = ∑ _E ∈ ({1} : Finset K[X]).filter (fun E => E ∣ F), (1:ℝ) := by
  have gp := gap_pos
  rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)]

set_option maxHeartbeats 4000000 in
omit [Fintype K] [CharP K 2] in
private theorem gb_brun_down_labels (R k : ℕ) (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (F : K[X]) :
    compactBrunTagsOn I R k (fun _ => 1) F =
      ∑ _E ∈ (compactBrunTagPolys I R k).filter (fun E => E ∣ F), (1:ℝ) := by
  have gp := gap_pos
  rw [compactBrunTagsOn_poly_sum R k hI,sum_filter]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem goldbach_brun_plain_one (hd : d ≤ n-gapN) :
    GoldbachBrunOneShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  have gp := gap_pos
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_oneShape (e:=e) (H:=H) (z:=0) hd (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_plain_two (hn : gapN ≤ n) (hm : H.Monic) (hH : H.natDegree=n) (he : e ≤ n) :
    GoldbachBrunTwoShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  have gp := gap_pos
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_twoShape (d:=d) (z:=0) hn hm hH he (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_four_shapes (hn : gapN ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hk : k ≤ R*z) (hd : d+k ≤ n-gapN) (he : e+k ≤ n) :
    GoldbachBrunTwoShape n H (d-k) e (R*z)
      (goldbachGatedBracket n H (compactBrunDown I R d k) (compactBrunPlain e)) ∧
    GoldbachBrunOneShape n H d (e-k) (R*z)
      (goldbachGatedBracket n H (compactBrunShort I R d) (compactBrunDown I R e k)) ∧
    GoldbachBrunOneShape n H (d+k) e (R*z)
      (goldbachGatedBracket n H (compactBrunUp I R d k) (compactBrunShort I R e)) ∧
    GoldbachBrunTwoShape n H d (e+k) (R*z)
      (goldbachGatedBracket n H (compactBrunDouble I R d) (compactBrunUp I R e k)) := by
  have gp := gap_pos
  have hIp (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.1
  have hIz (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.2
  have hU (F : K[X]) (hm : F.Monic) := gb_brun_tau_short R hIp hm
  have hT (F : K[X]) (hm : F.Monic) := compactBrunUp_axis_bound R k hIp hm
  have htag (E : K[X]) (hE : E ∈ compactBrunTagPolys I R k) :
      E.Monic ∧ E.natDegree ≤ R*z := by
    obtain ⟨he,_,hd⟩ := compactBrunTagPolys_spec hIp hE
    exact ⟨he,hd.trans_le hk⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact goldbach_brun_twoShape hn hm hH (show e ≤ n by omega) (fun _ => 1)
      (fun _ => 1) (compactBrunTagsOn I R k (fun _ => 1))
      (compactBrunTagPolys I R k) (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm) htag (by simp)
      (gb_brun_down_labels R k hIp)
  · exact goldbach_brun_oneShape (show d ≤ n-gapN by omega) (compactBrunU I R)
      (fun _ => 1) (compactBrunTagsOn I R k (fun _ => 1))
      (compactBrunTagPolys I R k) (fun _ => 1) hU
      (fun _ hm => by simpa using gb_brun_tau_one hm) htag (by simp)
      (gb_brun_down_labels R k hIp)
  · simpa only [compactBrunShort,compactBrunUp,mul_one] using
      goldbach_brun_oneShape (e:=e) (H:=H) (z:=R*z) hd
        (compactBrunTagsOn I R k (compactBrunU I R)) (compactBrunU I R) (fun _ => 1)
        {1} (fun _ => 1) hT hU (by simp) (by simp) (fun _ => gb_brun_ones_label)
  · exact goldbach_brun_twoShape hn hm hH he
      (compactBrunTagsOn I R k (compactBrunU I R)) (compactBrunU I R) (compactBrunU I R)
      (compactBrunAxisAll I R) (fun E => (muK E:ℝ)) hT hU
      (fun E hE => ⟨(compactBrunAxisAll_spec hIp hE).1,compactBrunAxisAll_degree hIz hE⟩)
      (fun E _ => by exact_mod_cast abs_muK_le_one E)
      (compactBrunU_axis_labels R hIp)

end
end SuperPolyChar2.Gap


/- Source Part64BrunEndpoint -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance BrunEndpointfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def GoldbachBrunOnePower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, e+6*(Nat.clog 2 n)^4 ≤ d →
        (d:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ) → d+e ≤ n-gapN → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunOneShape n H d e z b →
        |b / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^B ≤ 1

set_option maxHeartbeats 4000000 in
def GoldbachBrunTwoPower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, d+6*(Nat.clog 2 n)^4 ≤ e →
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-gapN → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunTwoShape n H d e z b →
        |b / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^B ≤ 1

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_sum6 {S : Finset (ℕ × ℕ)} {n : ℕ} {ε : ℝ}
    (hS : S ⊆ (range (n+1)) ×ˢ (range (n+1)))
    (hn : 1 ≤ n) (hεn : 32 < ε*(n:ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n:ℝ)^6 ≤ 8*n) :
    (n:ℝ)^2 * ∑ p ∈ S, |f p| < ε := by
  have gp := gap_pos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (S.card:ℝ) ≤ 4*(n:ℝ)^2 := by
    have h := card_le_card hS
    rw [card_product,card_range] at h
    have hr : (S.card:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast h
    exact hr.trans (by nlinarith)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (n:ℝ)^4)
  calc
    _ = (∑ p ∈ S, |f p|) * (n:ℝ)^6 := by ring
    _ ≤ ∑ _ ∈ S, (8:ℝ)*n := by rw [sum_mul]; exact sum_le_sum hf
    _ = (S.card:ℝ)*(8*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*(n:ℝ)^2*(8*n) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 32*(n:ℝ)^3 := by ring
    _ < ε*(n:ℝ)*(n:ℝ)^3 := mul_lt_mul_of_pos_right hεn (by positivity)
    _ = ε*(n:ℝ)^4 := by ring

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_four_row {δ : ℝ} {n d e u y z : ℕ} {H : K[X]}
    (hδ : 0 < δ) (hn : 2*gapN ≤ n) (dg : (gapN:ℝ) ≤ n * δ) (hm : H.Monic) (hH : H.natDegree=n)
    (hy : 30*u^4 ≤ y) (hfit : (24*u)*z ≤ min d e)
    (hδn : (((24*u)*z:ℕ):ℝ)+1 ≤ δ/4*n)
    (hd : (d:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ)) (he : (e:ℝ) ≤ (1/2-δ)*(n:ℝ))
    (hde : d ≤ e+6*u^4) (hed : e ≤ d+6*u^4)
    (hA₁ : ∀ d e : ℕ, ∀ b : ℝ, e+6*u^4 ≤ d → (d:ℝ) ≤ (1/2-δ/2)*((n-gapN:ℕ):ℝ) →
      d+e ≤ n-gapN → GoldbachBrunOneShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^6 ≤ 1)
    (hA₂ : ∀ d e : ℕ, ∀ b : ℝ, d+6*u^4 ≤ e → (e:ℝ) ≤ (1/2-δ/2)*(n:ℝ) →
      d+e ≤ n-gapN → GoldbachBrunTwoShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^6 ≤ 1) :
    |goldbachBrunFour n d e u y z H / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^6 ≤ 8*n := by
  have gp := gap_pos
  let I := compactBrunBand K y z
  let R := 24*u
  let qn := (qK K:ℝ)^(n-gapN)
  have hu0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hN : ((n-gapN:ℕ):ℝ)+gapN=n := by rw [Nat.cast_sub (by omega : gapN ≤ n)]; ring
  have hpos : 0 ≤ δ*((n-gapN:ℕ):ℝ) := by positivity
  have hsum : d+e+2*(R*z) ≤ n-gapN := by
    exact_mod_cast (show (d:ℝ)+e+2*((R*z:ℕ):ℝ) ≤ ((n-gapN:ℕ):ℝ) by
      change (((R*z):ℕ):ℝ)+1 ≤ δ/4*n at hδn
      linarith only [hδn,hd,he,hN,dg,hpos,mul_nonneg hδ.le hu0])
  let T (k : ℕ) :=
    (goldbachGatedBracket n H (compactBrunDown I R d k) (compactBrunPlain e) +
     goldbachGatedBracket n H (compactBrunShort I R d) (compactBrunDown I R e k) +
     goldbachGatedBracket n H (compactBrunUp I R d k) (compactBrunShort I R e) +
     goldbachGatedBracket n H (compactBrunDouble I R d) (compactBrunUp I R e k))
  have hpoint (k : ℕ) : |T k/qn| * (n:ℝ)^6 ≤ 4 := by
    by_cases hk : (compactBrunTags I R k).Nonempty
    · obtain ⟨J,hJ⟩ := hk
      obtain ⟨hk₀,hk₁⟩ := compactBrun_tag_degree
        (fun P hP => And.intro (mem_compactBrunBand.mp hP).1 (mem_compactBrunBand.mp hP).2.2) hJ
      have hfit' : R*z ≤ min d e := hfit
      have hkL : (k:ℝ) ≤ δ/2*((n-gapN:ℕ):ℝ) := by
        have hkR : (k:ℝ) ≤ ((R*z:ℕ):ℝ) := Nat.cast_le.mpr hk₁
        have hN₂ : (n:ℝ) ≤ 2*((n-gapN:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-gapN) by omega)
        have ht := mul_le_mul_of_nonneg_left hN₂ (by positivity : 0 ≤ δ/4)
        linarith only [hkR,hδn,ht]
      have hkR : (k:ℝ) ≤ δ/2*(n:ℝ) := by
        have hkz : (k:ℝ) ≤ ((R*z:ℕ):ℝ) := Nat.cast_le.mpr hk₁
        linarith only [hkz,hδn,mul_nonneg hδ.le hu0]
      have hEy (P : K[X]) (hP : P ∈ I) :
          P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
        obtain ⟨hp,hi,_,hz⟩ := mem_compactBrunBand.mp hP
        exact ⟨hp,hi,hz⟩
      obtain ⟨ha,hb,hc,hf⟩ := goldbach_brun_four_shapes (d:=d) (e:=e) (R:=R)
        (by omega) hm hH hEy hk₁ (by omega) (by omega)
      have h₁ := hA₂ _ _ _ (by omega) (by linarith) (by omega) ha
      have h₂ := hA₁ _ _ _ (by omega) (by linarith) (by omega) hb
      have h₃ := hA₁ _ _ _ (by omega) (by push_cast; linarith only [hd,hkL]) (by omega) hc
      have h₄ := hA₂ _ _ _ (by omega) (by push_cast; linarith only [he,hkR]) (by omega) hf
      have quad (a b c f : ℝ) (A : |a| * (n:ℝ)^6 ≤ 1) (B : |b| * (n:ℝ)^6 ≤ 1)
          (C : |c| * (n:ℝ)^6 ≤ 1) (D : |f| * (n:ℝ)^6 ≤ 1) :
          |a+b+c+f| * (n:ℝ)^6 ≤ 4 := by
        have ht : |a+b+c+f| ≤ |a|+|b|+|c|+|f| := by
          linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) f]
        exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^6)).trans (by linarith)
      dsimp only [T]
      rw [add_div,add_div,add_div]
      exact quad _ _ _ _ h₁ h₂ h₃ h₄
    · have hz := not_nonempty_iff_eq_empty.mp hk
      simp [T,goldbachGatedBracket,movingGatedBracket,compactBrunUp,compactBrunDown,
        compactBrunRow,compactBrunTagsOn,hz]
  change |(∑ k ∈ range (R*z+1), T k)/qn| * (n:ℝ)^6 ≤ 8*n
  rw [sum_div]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (n:ℝ)^6)) ?_
  rw [sum_mul]
  refine (sum_le_sum (fun k _ => hpoint k)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast (show (R*z+1)*4 ≤ 8*n by omega)

set_option maxHeartbeats 4000000 in
private theorem gb_brun_larger_square {n : ℕ} :
    ((range n) ×ˢ (range (n+1))) ⊆ ((range (n+1)) ×ˢ (range (n+1))) := by
  have gp := gap_pos
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans (Nat.lt_succ_self n)),h₂⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_four_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachBrunFour n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-gapN)|) < ε := by
  have gp := gap_pos
  obtain ⟨η₁,hη₁,hA₁⟩ := HA₁ (δ/2) (by positivity) 6
  obtain ⟨η₂,hη₂,hA₂⟩ := HA₂ (δ/2) (by positivity) 6
  obtain ⟨b,hb⟩ := exists_nat_gt (32/ε)
  filter_upwards [hA₁,hA₂,goldbach_brun_short_cost hη₁,goldbach_brun_short_cost hη₂,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop (2*gapN),eventually_ge_atTop ⌈(gapN:ℝ)/δ⌉₊,eventually_ge_atTop b] with n h₁ h₂ hc₁ hc₂ hδn h10 hn gd hb'
  have dg : (gapN:ℝ) ≤ n * δ := (div_le_iff₀ hδ).mp (Nat.ceil_le.mp gd)
  intro H hm hH S hS
  have hεn : 32 < ε*(n:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hb'))
  let u := Nat.clog 2 n
  let z := n/u^3
  let L := (24*u)*z
  have h10' : 10*L ≤ n := by
    exact_mod_cast (show (10:ℝ)*(L:ℝ) ≤ n by
      change (L:ℝ)+1 ≤ (1/10:ℝ)*n at h10
      linarith)
  refine goldbach_brun_sum6 ((hS.trans (filter_subset _ _)).trans gb_brun_larger_square)
    (by omega) hεn _ ?_
  intro p hp
  obtain ⟨hi,hj,hd,he,hde,hed⟩ := (mem_filter.mp (hS hp)).2
  have hg : L ≤ min p.1 p.2 := by omega
  exact goldbach_brun_four_row (u:=u) (z:=z) (y:=30*u^4) hδ hn dg hm hH le_rfl hg hδn hd he hde hed
    (fun d e b hgap hcap hsum hs => h₁ H hm hH d e L hgap hcap hsum hc₁ b hs)
    (fun d e b hgap hcap hsum hs => h₂ H hm hH d e L hgap hcap hsum hc₂ b hs)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_thin_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-gapN)|) < ε := by
  have gp := gap_pos
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [goldbach_brun_fifth_uniform (K:=K) hδ hε',
    goldbach_brun_four_uniform HA₁ HA₂ hδ hε',
    goldbach_brun_restoration_uniform (K:=K) hε',
    goldbach_brun_short_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop 1] with n h5 h4 h0 hsmall hn
  intro H hm hd S hS
  have hsub := hS.trans (filter_subset _ _)
  have hF := h5 H hm hd S hS
  have hG := h4 H hm hd S hS
  have hC := h0 H hm hd S (hsub.trans gb_brun_larger_square)
  let u := Nat.clog 2 n
  let z := n/u^3
  let y := 30*u^4
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by
      dsimp only [z,u]
      linarith only [hsmall])
  have he (p : ℕ × ℕ) (hp : p ∈ S) :
      goldbachCofactorCell n H p.1 p.2 = compactBrunFifth (n-gapN) p.1 p.2 u y z H -
        goldbachBrunFour n p.1 p.2 u y z H + goldbachBrunRestoration n p.1 p.2 u y z H := by
    obtain ⟨hi,hj,hp1,_⟩ := (mem_filter.mp (hS hp)).2
    have hpd : p.1 ≤ n-gapN := by
      exact_mod_cast (show (p.1:ℝ) ≤ ((n-gapN:ℕ):ℝ) by
        nlinarith only [hp1,hδ,Nat.cast_nonneg (α:=ℝ) (n-gapN)])
    obtain ⟨hi',hj'⟩ := mem_product.mp (hsub hp)
    have hleft := mem_range.mp hi'
    exact goldbach_brun_reindex hn hm hd (by omega) (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K:ℝ)^(n-gapN)
  calc
    _ ≤ (n:ℝ)^2 * ∑ p ∈ S, (|compactBrunFifth (n-gapN) p.1 p.2 u y z H / qn| +
        |goldbachBrunFour n p.1 p.2 u y z H / qn| +
        |goldbachBrunRestoration n p.1 p.2 u y z H / qn|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => ?_
      rw [he p hp,add_div,sub_div]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < ε := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact (add_lt_add (add_lt_add hF hG) hC).trans_le (by linarith)

set_option maxHeartbeats 4000000 in
theorem goldbach_onePower_of_source
    (Hs : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, e+6*(Nat.clog 2 n)^4 ≤ d →
        (d:ℝ) ≤ (1/2-δ)*((n-gapN:ℕ):ℝ) → d+e ≤ n-gapN → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-gapN-d) d z α β L ξ →
          ‖axisOneSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-gapN)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunOnePower K := by
  have gp := gap_pos
  intro δ hδ B
  obtain ⟨η,hη,hN⟩ := Hs δ hδ B
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with n hN
  intro H hm hd d e z hg hcap hsum hcost b hb
  obtain ⟨α,β,L,ξ,hw,hb⟩ := hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,hb]
  exact hN H hm hd d e z hg hcap hsum hcost α β L ξ hw

set_option maxHeartbeats 4000000 in
theorem goldbach_twoPower_of_source
    (Hs : ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, d+6*(Nat.clog 2 n)^4 ≤ e →
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-gapN → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-e) e z α β L ξ →
          ‖axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-gapN)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunTwoPower K := by
  have gp := gap_pos
  intro δ hδ B
  obtain ⟨η,hη,hN⟩ := Hs δ hδ B
  refine ⟨η,hη,?_⟩
  filter_upwards [hN] with n hN
  intro H hm hd d e z hg hcap hsum hcost b hb
  obtain ⟨α,β,L,ξ,hw,hb⟩ := hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,hb]
  exact hN H hm hd d e z hg hcap hsum hcost α β L ξ hw

set_option maxHeartbeats 4000000 in
private theorem goldbach_box_index {n : ℕ} {δ : ℝ} : goldbachActiveBox δ n ⊆ range n ×ˢ range (n+1) :=
  filter_subset _ _

set_option maxHeartbeats 4000000 in
theorem goldbach_signed_box_glue
    (A₁ : GoldbachBrunOnePower K) (A₂ : GoldbachBrunTwoPower K)
    (Alow : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-gapN)| * (n:ℝ)^5 ≤ 1) :
    GoldbachSignedBoxLimit K := by
  have gp := gap_pos
  intro x hx ε hε
  have hx0 : 0 < x := by linarith
  let δ := 1/x
  have hδ : 0 < δ := by positivity
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨η₁,hη₁,hA₁⟩ := A₁ δ hδ 5
  obtain ⟨η₂,hη₂,hA₂⟩ := A₂ δ hδ 5
  obtain ⟨b,hb⟩ := exists_nat_gt (18 / (ε/4))
  filter_upwards [hA₁,hA₂,Alow,goldbach_brun_thin_uniform A₁ A₂ hδ (by positivity : 0 < ε/36),
    goldbach_brun_short_cost hη₁,goldbach_brun_short_cost hη₂,goldbach_low_width_eventually,
    compactBrun_clog_budget,eventually_ge_atTop (2*gapN),eventually_ge_atTop ⌈(gapN:ℝ)/δ⌉₊,eventually_ge_atTop b]
    with n h₁ h₂ hL hT hη₁n hη₂n hlow hlog hn gd hb'
  have dg : (gapN:ℝ) ≤ n * δ := (div_le_iff₀ hδ).mp (Nat.ceil_le.mp gd)
  intro H hH
  obtain ⟨hm,hdeg,ha⟩ := hH
  have hH : Admissible n H := ⟨hm,hdeg,ha⟩
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 18/(n:ℝ) < ε/4 := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hε').mp (hb.trans_le (Nat.cast_le.mpr hb'))
  have hZ : (0:ℝ) ≤ (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ) := by positivity
  have hz₁ : (0:ℝ)+1 ≤ η₁*n := by linarith only [hZ,hη₁n]
  have hz₂ : (0:ℝ)+1 ≤ η₂*n := by linarith only [hZ,hη₂n]
  have hN : ((n-gapN:ℕ):ℝ)+gapN=n := by rw [Nat.cast_sub (by omega : gapN ≤ n)]; ring
  have hu : 1 ≤ Nat.clog 2 n := (by decide : 1 ≤ 22).trans hlog.2.1
  have hug : 1 ≤ 6*(Nat.clog 2 n)^4 := by have ht : 1 ≤ (Nat.clog 2 n)^4 := one_le_pow₀ hu; omega
  have hR₁ : |goldbachBoxPiece x n H (goldbachBoxOne δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans goldbach_box_index) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxOne_mem hp'
    have hs : p.1+p.2 ≤ n-gapN := by
      have he : (p.2:ℝ) ≤ (p.1:ℝ) := Nat.cast_le.mpr (by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-gapN:ℕ):ℝ) by
        linarith only [hc,he,mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) (n-gapN))])
    refine h₁ H hm hdeg p.1 p.2 0 hg hc hs hz₁ _ ?_
    rw [goldbach_cofactor_plain (d:=p.1) (e:=p.2) (by omega) hm hdeg (by omega) (by omega)]
    exact goldbach_brun_plain_one (by omega)
  have hR₂ : |goldbachBoxPiece x n H (goldbachBoxTwo δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans (sdiff_subset.trans goldbach_box_index)) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxTwo_mem hp'
    have hs : p.1+p.2 ≤ n-gapN := by
      have he : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by
        exact_mod_cast (show p.1+1 ≤ p.2 by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-gapN:ℕ):ℝ) by
        linarith only [hc,he,hN,dg,mul_nonneg hδ.le hp.le])
    refine h₂ H hm hdeg p.1 p.2 0 hg hc hs hz₂ _ ?_
    rw [goldbach_cofactor_plain (d:=p.1) (e:=p.2) (by omega) hm hdeg (by omega) (by omega)]
    exact goldbach_brun_plain_two (by omega) hm hdeg (by omega)
  have hR₃ : |goldbachBoxPiece x n H (goldbachBoxThin δ n)| < ε/4 := by
    refine (goldbach_box_piece_le x hH _).trans_lt ?_
    have h := hT H hm hdeg (goldbachBoxThin δ n) inter_subset_right
    linarith only [h]
  have hR₄ : |goldbachBoxPiece x n H (goldbachBoxLow δ n)| < ε/4 := by
    have hsub : goldbachBoxLow δ n ⊆ range n ×ˢ range (n+1) :=
      sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans goldbach_box_index))
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH hsub ?_) hs
    intro p hp'
    obtain ⟨hi,hj⟩ := goldbach_boxLow_mem hlow hp'
    exact hL H hm hdeg p.1 p.2 hi hj
  have hscale : 0 < scale n H := by
    unfold scale
    have hS := movingSingular_ge_ninth ha
    exact mul_pos (pow_pos (by exact_mod_cast Fintype.card_pos) _) (by linarith)
  rw [← abs_of_pos hscale,← abs_div,goldbach_box_split hx0 hn]
  have hsum (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
    linarith only [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d]
  exact (hsum _ _ _ _).trans_lt (by linarith only [hR₁,hR₂,hR₃,hR₄])

end
end SuperPolyChar2.Gap
