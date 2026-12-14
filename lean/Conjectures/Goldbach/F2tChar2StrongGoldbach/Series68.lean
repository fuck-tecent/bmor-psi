import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series34
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series54
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series55
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series58
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series63
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series64
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series66
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series67

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisLabels. See entry for licenses and changes.
section Part64BrunAxisLabels
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite68x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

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
    BrunAxisWeights (n-1-d) d z α β L ξ ∧
      (b:ℂ) = axisOneSourceSum n H d e α β (compactAxisShortTag L ξ)

set_option maxHeartbeats 4000000 in
def GoldbachBrunTwoShape (n : ℕ) (H : K[X]) (d e z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
    BrunAxisWeights (n-e) e z α β L ξ ∧
      (b:ℂ) = axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_tau_one {F : K[X]} (hf : F.Monic) : 1 ≤ compactDivisorMass F ^ 2 :=
  one_le_pow₀ (compactDivisorMass_one_le hf.ne_zero)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_tau_short {F : K[X]} (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact (compactBrunU_axis_bound R hI hF).trans (le_mul_of_one_le_right
    (compactDivisorMass_nonneg F) (compactDivisorMass_one_le hF.ne_zero))

set_option maxHeartbeats 4000000 in
private def gbBrunLabels (S : Finset K[X]) (M : K[X]) : Finset K[X] :=
  if M.Monic then S else ∅

set_option maxHeartbeats 4000000 in
private def gbBrunXi (γ c : K[X] → ℝ) (M E : K[X]) : ℂ := (γ M:ℂ)*(c E:ℂ)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_weights (a b : ℕ) (β γ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1) :
    BrunAxisWeights a b z (fun A => (muK A:ℂ)) (fun D => (β D:ℂ))
      (gbBrunLabels S) (gbBrunXi γ c) := by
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

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_tag_eq {M B : K[X]} (hm : M.Monic) (γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ) (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    (γ M:ℂ)*(κ B:ℂ) = compactAxisShortTag (gbBrunLabels S) (gbBrunXi γ c) M B := by
  simp only [compactAxisShortTag,gbBrunLabels,ite_eq_left hm,gbBrunXi,hκ,Complex.ofReal_sum,mul_sum]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_oneShape (hd : d ≤ n-1) (β γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunOneShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d β compactBrunMu)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) := by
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
theorem goldbach_brun_twoShape (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (β γ κ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ M : K[X], M.Monic → |β M| ≤ compactDivisorMass M ^ 2)
    (hγ : ∀ D : K[X], D.Monic → |γ D| ≤ compactDivisorMass D ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunTwoShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β compactBrunMu)) := by
  refine ⟨fun B => (muK B:ℂ),fun M => (β M:ℂ),gbBrunLabels S,gbBrunXi γ c,
    gb_brun_weights _ _ β γ S c hβ hγ hS hc,?_⟩
  rw [goldbach_brun_axisTwo hn hm hH he]
  unfold axisTwoSourceSum
  refine sum_congr rfl fun M _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun D _ => sum_congr rfl fun B _ => ?_
  split_ifs <;> try rfl
  exact congrArg (_ * ·) (gb_brun_tag_eq D.property.1 γ κ S c hκ)

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_ones_label {F : K[X]} :
    (1:ℝ) = ∑ _E ∈ ({1} : Finset K[X]).filter (fun E => E ∣ F), (1:ℝ) := by
  rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem gb_brun_down_labels (R k : ℕ) (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (F : K[X]) :
    compactBrunTagsOn I R k (fun _ => 1) F =
      ∑ _E ∈ (compactBrunTagPolys I R k).filter (fun E => E ∣ F), (1:ℝ) := by
  rw [compactBrunTagsOn_poly_sum R k hI,sum_filter]

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem goldbach_brun_plain_one (hd : d ≤ n-1) :
    GoldbachBrunOneShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_oneShape (e:=e) (H:=H) (z:=0) hd (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_plain_two (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n) (he : e ≤ n) :
    GoldbachBrunTwoShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_twoShape (d:=d) (z:=0) hn hm hH he (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_four_shapes (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hk : k ≤ R*z) (hd : d+k ≤ n-1) (he : e+k ≤ n) :
    GoldbachBrunTwoShape n H (d-k) e (R*z)
      (goldbachGatedBracket n H (compactBrunDown I R d k) (compactBrunPlain e)) ∧
    GoldbachBrunOneShape n H d (e-k) (R*z)
      (goldbachGatedBracket n H (compactBrunShort I R d) (compactBrunDown I R e k)) ∧
    GoldbachBrunOneShape n H (d+k) e (R*z)
      (goldbachGatedBracket n H (compactBrunUp I R d k) (compactBrunShort I R e)) ∧
    GoldbachBrunTwoShape n H d (e+k) (R*z)
      (goldbachGatedBracket n H (compactBrunDouble I R d) (compactBrunUp I R e k)) := by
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
  · exact goldbach_brun_oneShape (show d ≤ n-1 by omega) (compactBrunU I R)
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
end SuperPolyChar2.Part64

end Part64BrunAxisLabels

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoDiagMoment. See entry for licenses and changes.
section Part64AxisTwoDiagMoment
namespace SuperPolyChar2.Part64
open Polynomial Finset Part63 Part34 Part36b1b Part46f Part32a
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r k z : ℕ}
noncomputable local instance localFinite68x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite68x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def axisTwoDiagPoint (ρ : Fin J → ℕ) (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (H π M Q D A : K[X]) : ℝ :=
  ‖β M * (muK A:ℂ) * tag D A *
    (if π∣M*A*H then 0 else axisDivisorCount ρ M (axisD (π*Q) A)) /
      (compactWitnessDensity ρ M:ℂ)‖^2

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_eq_trueRows (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X])
    (hroom : e+d+a=N) (hs : ∀ b∈ S,2*b≤ e) :
    axisTwoDiagSum ρ S e d a β tag H π =
      axisTwoTrueRows N d H (compactAxisKept K e S)
        (fun M D A _ => axisTwoDiagPoint ρ β tag H π M (sqfCoreK M) D A) := by
  let f (s Q : K[X]) := ∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2
  have hx : axisTwoDiagSum ρ S e d a β tag H π =
      ∑ b ∈ S, ∑ s : MonicDegK K b, ∑ Q ∈ (univ : Finset (MonicDegK K (e-2*b))).filter
        (fun Q => Squarefree Q.val), f s.val Q.val := by
    unfold axisTwoDiagSum
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro s _
    simp_rw [sum_comm (s := (univ : Finset (degreeLT K a)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    rw [sum_comm (s := (univ : Finset (MonicDegK K d)))
      (t := (univ : Finset (MonicDegK K (e-2*b))))]
    simp only [f, sum_filter]
    apply sum_congr rfl
    intro Q _
    rw [sum_comm]
    by_cases hQ : Squarefree Q.val
    · rw [ite_eq_left hQ]
    · rw [ite_eq_right hQ]
      simp [axisTwoSignedQ,hQ]
  rw [hx, ← compact_axis_square_sum S hs f, axisTwoTrueRows]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  let s := sqPartK M.val
  let Q := sqfCoreK M.val
  have ⟨sm, qm, hQ, hM⟩ := sqPartK_props M.property.1
  by_cases hC : IsCoprime M.val D.val ∧ IsCoprime (M.val*D.val) H
  · rw [ite_eq_left hC]
    have hxtr := axisTwo_trace_mul_square sm qm
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H := by
      rw [hm']
      exact ⟨hQ,hC⟩
    let g (B : K[X]) := axisTwoDiagPoint ρ β tag H π M.val Q D.val ((M.val*B+H)/ₘ D.val)
    have hbx (Z : degreeLT K a) : axisTwoBReal s Q H D.val a Z.val =
        axisTwoB D.val (axisTwoBStar M.val H D.val) a
          (M.val.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val := by
      unfold axisTwoBReal
      rw [← hM]
      rw [← hM] at hxtr
      rw [← hxtr]
    have hde : d+e≤ N := by omega
    have hh : N-e-d=a := by omega
    have he := (axisTwo_trueB_box_sum (H:=H) M.property.1 D hC.1 hde g).symm
    rw [hh] at he
    refine Eq.trans ?_ he
    refine sum_congr rfl fun Z _ => ?_
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_left hgate]
    unfold g axisTwoDiagPoint axisTwoAReal
    rw [hbx,hm']
  · rw [ite_eq_right hC]
    change (∑ Z : degreeLT K a, ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2) = _
    refine sum_eq_zero fun Z _ => ?_
    have hm' : s^2*Q=M.val := hM.symm
    have hgate : ¬(Squarefree Q ∧ IsCoprime (s^2*Q) D.val ∧ IsCoprime (s^2*Q*D.val) H) := by
      rw [hm']
      exact fun h => hC h.2
    change ‖axisTwoSignedQ ρ β tag s Q H D.val a Z.val π‖^2=0
    unfold axisTwoSignedQ
    dsimp only
    rw [ite_eq_right hgate,norm_zero,zero_pow (by decide : 2≠0)]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
private theorem axisTwo_diag_short_tag
    (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ)
    (hL : ∀ D, ∀ E∈ L D, E.Monic)
    (hξ : ∀ D, ∀ E∈ L D, ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass E ^ 2)
    {D A : K[X]} (hA : A ≠ 0) :
    ‖compactAxisShortTag L ξ D A‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 3 := by
  let U := (L D).filter fun E => E∣A
  have hs : U ⊆ monicDivisorsK A := by
    intro E hE
    obtain ⟨hem,hea⟩ := mem_filter.mp hE
    exact (mem_monicDivisorsK hA).mpr ⟨hL D E hem,hea⟩
  have hc : (U.card:ℝ) ≤ compactDivisorMass A := by
    unfold compactDivisorMass
    exact_mod_cast card_le_card hs
  have hp (E : K[X]) (he : E∈ U) :
      ‖ξ D E‖ ≤ compactDivisorMass D ^ 2 * compactDivisorMass A ^ 2 := by
    obtain ⟨heL,heA⟩ := mem_filter.mp he
    exact (hξ D E heL).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono heA hA) _)
      (sq_nonneg _))
  change ‖∑ E∈ U, ξ D E‖ ≤ _
  calc
    _ ≤ ∑ E∈ U,‖ξ D E‖ := norm_sum_le _ _
    _ ≤ ∑ _E∈ U,compactDivisorMass D^2*compactDivisorMass A^2 := sum_le_sum hp
    _ = (U.card:ℝ)*(compactDivisorMass D^2*compactDivisorMass A^2) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ compactDivisorMass A * (compactDivisorMass D^2*compactDivisorMass A^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = compactDivisorMass D^2*compactDivisorMass A^3 := by ring

set_option maxHeartbeats 4000000 in
private theorem axisTwo_diag_point_bound
    (ρ : Fin J → ℕ) (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hroom : e+d+a=N)
    (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+1))
    (hπ : π∈ monicIrredFinsetK K r)
    (D : MonicDegK K d) (A : MonicDegK K (N-d)) (M : MonicDegK K e)
    (hdvd : M.val∣D.val*A.val+H)
    (hp : 1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J))
    (hβ : ‖β M.val‖ ≤ compactDivisorMass M.val ^ 2)
    (htag : ‖tag D.val A.val‖ ≤ compactDivisorMass D.val ^ 2 * compactDivisorMass A.val ^ 3) :
    axisTwoDiagPoint ρ β tag H π M.val (sqfCoreK M.val) D.val A.val ≤
      (N:ℝ)^(6*J) * (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+H))^10 := by
  let Q := sqfCoreK M.val
  let S := sqPartK M.val
  obtain ⟨sm,qm,_,fac⟩ := sqPartK_props M.property.1
  have md : S.natDegree*2+Q.natDegree=e := by
    have hM' := M.property.2
    rw [fac,(sm.pow 2).natDegree_mul qm,natDegree_pow,Nat.mul_comm] at hM'
    exact hM'
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hπ
  have hk : k ≤ a := by omega
  have hL : ((π*Q)*A.val).natDegree=2*(S.natDegree+Q.natDegree+k)+1 := by
    rw [(pm.mul qm).natDegree_mul A.property.1, pm.natDegree_mul qm, pd, A.property.2]
    change r+Q.natDegree+(N-d)=_
    omega
  obtain ⟨cm,cd,_⟩ := axisD_monic_and_deg_of_odd_prod (pm.mul qm) A.property.1 hL
  have hdec : ‖axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤ (N:ℝ)^J :=
    compact_axis_divisor_mass ⟨cd,cm⟩ hρ
      (fun i => (Nat.div_le_self ..).trans (by omega)) M.val
  have hx : ‖if π∣M.val*A.val*H then (0:ℂ) else axisDivisorCount ρ M.val (axisD (π*Q) A.val)‖ ≤
      (N:ℝ)^J := by
    split
    · simp
    · exact hdec
  let p := compactWitnessDensity ρ M.val
  have hp0 : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpI : 1/p ≤ (N:ℝ)^(2*J) := (div_le_iff₀ hp0).mpr (by rwa [mul_comm])
  let t := compactDivisorMass (K:=K)
  let F := D.val*A.val
  have fm : F.Monic := D.property.1.mul A.property.1
  have fn : F.natDegree = N := by
    unfold F
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2]
    omega
  have fg : F+H ≠ 0 := by
    apply (axisOne_shift_degree (show F.IsMonicOfDegree N from ⟨fn,fm⟩) Hm).ne_zero
  have hβ' : ‖β M.val‖ ≤ t (F+H)^2 :=
    hβ.trans (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono hdvd fg) _)
  have tF : 0 ≤ t F := compactDivisorMass_nonneg _
  have tG : 0 ≤ t (F+H) := compactDivisorMass_nonneg _
  have n0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have dD : D.val∣F := dvd_mul_right _ _
  have dA : A.val∣F := dvd_mul_left _ _
  have hTag' : ‖tag D.val A.val‖ ≤ t F ^ 5 := by
    refine htag.trans ((mul_le_mul
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dD fm.ne_zero) _)
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (compactDivisorMass_mono dA fm.ne_zero) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (sq_nonneg _)).trans_eq ?_)
    rw [←pow_add]
  have hμ : ‖(muK A.val : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  let X : ℂ := if π∣M.val*A.val*H then 0 else axisDivisorCount ρ M.val (axisD (π*Q) A.val)
  change ‖β M.val*(muK A.val:ℂ)*tag D.val A.val*X/(p:ℂ)‖^2 ≤
    (N:ℝ)^(6*J)*(t F*t (F+H))^10
  rw [norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp0,div_eq_mul_one_div]
  have b0 := (mul_le_of_le_one_right (norm_nonneg (β M.val)) hμ).trans hβ'
  have b1 := mul_le_mul b0 hTag' (norm_nonneg _) (sq_nonneg _)
  have b1n : 0 ≤ t (F+H)^2*t F^5 := mul_nonneg (sq_nonneg _) (pow_nonneg tF _)
  have b2 := mul_le_mul b1 (show ‖X‖ ≤ (N:ℝ)^J from hx) (norm_nonneg _) b1n
  have b2n : 0 ≤ t (F+H)^2*t F^5*(N:ℝ)^J := mul_nonneg b1n (pow_nonneg n0 _)
  have b3 := mul_le_mul b2 hpI (one_div_nonneg.mpr hp0.le) b2n
  have bn : 0 ≤ ‖β M.val‖*‖(muK A.val:ℂ)‖*‖tag D.val A.val‖*‖X‖*(1/p) := by
    exact mul_nonneg (by positivity) (one_div_nonneg.mpr hp0.le)
  refine (pow_le_pow_left₀ bn b3 2).trans ?_
  have hg1 := compactDivisorMass_one_le fg
  calc
    _ = (N:ℝ)^(6*J)*(t F^10*t (F+H)^4) := by
      rw [show 6*J=(J+2*J)*2 by omega,
        pow_mul (N:ℝ) (J+2*J) 2,pow_add (N:ℝ) J (2*J)]
      ring
    _ ≤ (N:ℝ)^(6*J)*(t F*t (F+H))^10 := by
      rw [mul_pow]
      have hP := pow_le_pow_right₀ hg1 (by decide : 4≤10)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (pow_nonneg tF _)) (pow_nonneg n0 _)

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ)
    (hroom : e+d+a=N) (hs : ∀ b∈ S,2*b≤ e)
    (hr : r ≤ a+1) (hodd : r+a=2*k+1) (hρ : ∀ i, 0 < ρ i)
    {H π : K[X]} (Hm : IsMonicOfDegree H (N+1)) (hπ : π∈ monicIrredFinsetK K r)
    (hW : BrunAxisWeights (N+1-e) e z α β L ξ)
    (hp : ∀ M∈ compactAxisKept K e S,
      1 ≤ compactWitnessDensity ρ M.val * (N:ℝ)^(2*J)) :
    axisTwoDiagSum ρ S e d a β (compactAxisShortTag L ξ) H π / (qK K:ℝ)^(e+d+a) ≤
      (qK K:ℝ)*(N:ℝ)^(6*J)*((N:ℝ)+2)^(2^24-1:ℕ) := by
  let R := compactAxisKept K e S
  let T (D A : K[X]) := compactDivisorMass (D*A)*compactDivisorMass (D*A+H)
  let w (M D A _ : K[X]) :=
    axisTwoDiagPoint ρ β (compactAxisShortTag L ξ) H π M (sqfCoreK M) D A
  let g (_M D A _B : K[X]) := T D A^10
  have hde : d+e≤ N := by omega
  have hlocal (D : MonicDegK K d) (A : MonicDegK K (N-d))
      (M : MonicDegK K e) (hM : M∈ axisTwoTrueModuli R H D.val A.val) :
      w M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) ≤
        (N:ℝ)^(6*J)*g M.val D.val A.val ((D.val*A.val+H)/ₘ M.val) :=
    axisTwo_diag_point_bound ρ β (compactAxisShortTag L ξ) hr hodd hroom hρ
      Hm hπ D A M (mem_filter.mp hM).2.2 (hp M (mem_filter.mp hM).1)
      (hW.2.1 M)
      (axisTwo_diag_short_tag L ξ (fun D E hE => (hW.2.2.1 D E hE).1)
        hW.2.2.2 A.property.1.ne_zero)
  rw [axisTwo_diag_eq_trueRows ρ S β (compactAxisShortTag L ξ) H π hroom hs, hroom]
  change axisTwoTrueRows N d H R w / (qK K:ℝ)^N ≤ _
  have hb : axisTwoTrueRows N d H R w ≤ (N:ℝ)^(6*J)*axisTwoTrueRows N d H R g := by
    rw [axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde,
      axisTwo_trueRows_swap Hm.monic Hm.natDegree_eq hde]
    simp only [mul_sum]
    exact sum_le_sum fun D _ => sum_le_sum fun A _ => sum_le_sum fun M hM => hlocal D A M hM
  have hG := axisTwo_trueRows_moment Hm.monic Hm.natDegree_eq hde R 10 g (fun _ _ _ _ => le_rfl)
  apply (div_le_iff₀ (pow_pos qK_cast_pos _)).mpr
  refine (hb.trans (mul_le_mul_of_nonneg_left hG (by positivity))).trans_eq ?_
  change (N:ℝ)^(6*J)*(((N:ℝ)+2)^(2^24-1:ℕ)*(qK K:ℝ)^(N+1))=_
  rw [pow_succ (qK K:ℝ) N]
  exact (show ∀ x y z q : ℝ,x*(y*(z*q))=q*x*y*z by intros; ring) _ _ _ _

end
end SuperPolyChar2.Part64

end Part64AxisTwoDiagMoment

-- Adapted for this bundle from SuperPolyChar2.Part64BrunEndpoint. See entry for licenses and changes.
section Part64BrunEndpoint
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite68x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def GoldbachBrunOnePower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, e+6*(Nat.clog 2 n)^4 ≤ d →
        (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunOneShape n H d e z b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^B ≤ 1

set_option maxHeartbeats 4000000 in
def GoldbachBrunTwoPower (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e z : ℕ, d+6*(Nat.clog 2 n)^4 ≤ e →
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ b : ℝ, GoldbachBrunTwoShape n H d e z b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^B ≤ 1

set_option maxHeartbeats 4000000 in
private theorem goldbach_brun_sum6 {S : Finset (ℕ × ℕ)} {n : ℕ} {ε : ℝ}
    (hS : S ⊆ (range (n+1)) ×ˢ (range (n+1)))
    (hn : 1 ≤ n) (hεn : 32 < ε*(n:ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n:ℝ)^6 ≤ 8*n) :
    (n:ℝ)^2 * ∑ p ∈ S, |f p| < ε := by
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
    (hδ : 0 < δ) (hn : 2 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hy : 30*u^4 ≤ y) (hfit : (24*u)*z ≤ min d e)
    (hδn : (((24*u)*z:ℕ):ℝ)+1 ≤ δ/4*n)
    (hd : (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ)) (he : (e:ℝ) ≤ (1/2-δ)*(n:ℝ))
    (hde : d ≤ e+6*u^4) (hed : e ≤ d+6*u^4)
    (hA₁ : ∀ d e : ℕ, ∀ b : ℝ, e+6*u^4 ≤ d → (d:ℝ) ≤ (1/2-δ/2)*((n-1:ℕ):ℝ) →
      d+e ≤ n-1 → GoldbachBrunOneShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 1)
    (hA₂ : ∀ d e : ℕ, ∀ b : ℝ, d+6*u^4 ≤ e → (e:ℝ) ≤ (1/2-δ/2)*(n:ℝ) →
      d+e ≤ n-1 → GoldbachBrunTwoShape n H d e ((24*u)*z) b →
        |b / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 1) :
    |goldbachBrunFour n d e u y z H / (qK K:ℝ)^(n-1)| * (n:ℝ)^6 ≤ 8*n := by
  let I := compactBrunBand K y z
  let R := 24*u
  let qn := (qK K:ℝ)^(n-1)
  have hu0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hN : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hpos : 0 ≤ δ*((n-1:ℕ):ℝ) := by positivity
  have hsum : d+e+2*(R*z) ≤ n-1 := by
    exact_mod_cast (show (d:ℝ)+e+2*((R*z:ℕ):ℝ) ≤ ((n-1:ℕ):ℝ) by
      change (((R*z):ℕ):ℝ)+1 ≤ δ/4*n at hδn
      linarith only [hδn,hd,he,hN,hpos,mul_nonneg hδ.le hu0])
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
      have hkL : (k:ℝ) ≤ δ/2*((n-1:ℕ):ℝ) := by
        have hkR : (k:ℝ) ≤ ((R*z:ℕ):ℝ) := Nat.cast_le.mpr hk₁
        have hN₂ : (n:ℝ) ≤ 2*((n-1:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-1) by omega)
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
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_product.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans (Nat.lt_succ_self n)),h₂⟩

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_four_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachBrunFour n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) H / (qK K:ℝ)^(n-1)|) < ε := by
  obtain ⟨η₁,hη₁,hA₁⟩ := HA₁ (δ/2) (by positivity) 6
  obtain ⟨η₂,hη₂,hA₂⟩ := HA₂ (δ/2) (by positivity) 6
  obtain ⟨b,hb⟩ := exists_nat_gt (32/ε)
  filter_upwards [hA₁,hA₂,goldbach_brun_short_cost hη₁,goldbach_brun_short_cost hη₂,
    goldbach_brun_short_cost (by positivity : 0 < δ/4),
    goldbach_brun_short_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop 2,eventually_ge_atTop b] with n h₁ h₂ hc₁ hc₂ hδn h10 hn hb'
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
  exact goldbach_brun_four_row (u:=u) (z:=z) (y:=30*u^4) hδ hn hm hH le_rfl hg hδn hd he hde hed
    (fun d e b hgap hcap hsum hs => h₁ H hm hH d e L hgap hcap hsum hc₁ b hs)
    (fun d e b hgap hcap hsum hs => h₂ H hm hH d e L hgap hcap hsum hc₂ b hs)

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_thin_uniform (HA₁ : GoldbachBrunOnePower K) (HA₂ : GoldbachBrunTwoPower K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ S ⊆ goldbachThinSeam δ n,
        (n:ℝ)^2*(∑ p ∈ S, |goldbachCofactorCell n H p.1 p.2 / (qK K:ℝ)^(n-1)|) < ε := by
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
      goldbachCofactorCell n H p.1 p.2 = compactBrunFifth (n-1) p.1 p.2 u y z H -
        goldbachBrunFour n p.1 p.2 u y z H + goldbachBrunRestoration n p.1 p.2 u y z H := by
    obtain ⟨hi,hj,_⟩ := (mem_filter.mp (hS hp)).2
    obtain ⟨hi',hj'⟩ := mem_product.mp (hsub hp)
    have hleft := mem_range.mp hi'
    exact goldbach_brun_reindex hn hm hd (by omega) (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K:ℝ)^(n-1)
  calc
    _ ≤ (n:ℝ)^2 * ∑ p ∈ S, (|compactBrunFifth (n-1) p.1 p.2 u y z H / qn| +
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
        (d:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-1-d) d z α β L ξ →
          ‖axisOneSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-1)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunOnePower K := by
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
        (e:ℝ) ≤ (1/2-δ)*(n:ℝ) → d+e ≤ n-1 → (z:ℝ)+1 ≤ η*n →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (n-e) e z α β L ξ →
          ‖axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(n-1)‖ * (n:ℝ)^B ≤ 1) :
    GoldbachBrunTwoPower K := by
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
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    GoldbachSignedBoxLimit K := by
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
    compactBrun_clog_budget,eventually_ge_atTop 2,eventually_ge_atTop b]
    with n h₁ h₂ hL hT hη₁n hη₂n hlow hlog hn hb'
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
  have hN : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hu : 1 ≤ Nat.clog 2 n := (by decide : 1 ≤ 22).trans hlog.2.1
  have hug : 1 ≤ 6*(Nat.clog 2 n)^4 := by have ht : 1 ≤ (Nat.clog 2 n)^4 := one_le_pow₀ hu; omega
  have hR₁ : |goldbachBoxPiece x n H (goldbachBoxOne δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans goldbach_box_index) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxOne_mem hp'
    have hs : p.1+p.2 ≤ n-1 := by
      have he : (p.2:ℝ) ≤ (p.1:ℝ) := Nat.cast_le.mpr (by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-1:ℕ):ℝ) by
        linarith only [hc,he,mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) (n-1))])
    refine h₁ H hm hdeg p.1 p.2 0 hg hc hs hz₁ _ ?_
    rw [goldbach_cofactor_plain (d:=p.1) (e:=p.2) (by omega) hm hdeg (by omega) (by omega)]
    exact goldbach_brun_plain_one (by omega)
  have hR₂ : |goldbachBoxPiece x n H (goldbachBoxTwo δ n)| < ε/4 := by
    apply lt_of_le_of_lt (goldbach_box_piece_power x (by omega) hH
      ((filter_subset _ _).trans (sdiff_subset.trans goldbach_box_index)) ?_) hs
    intro p hp'
    obtain ⟨hc,hg⟩ := goldbach_boxTwo_mem hp'
    have hs : p.1+p.2 ≤ n-1 := by
      have he : (p.1:ℝ)+1 ≤ (p.2:ℝ) := by
        exact_mod_cast (show p.1+1 ≤ p.2 by omega)
      exact_mod_cast (show (p.1:ℝ)+p.2 ≤ ((n-1:ℕ):ℝ) by
        linarith only [hc,he,hN,mul_nonneg hδ.le hp.le])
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
end SuperPolyChar2.Part64

end Part64BrunEndpoint

-- Adapted for this bundle from SuperPolyChar2.Part64BrunAxisTransfer. See entry for licenses and changes.
section Part64BrunAxisTransfer
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part32a GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_choose_J {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ (68:ℝ) ≤ δ*J := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (68/δ)
  refine ⟨J, ?_,?_⟩
  · exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 68/δ) hJ)
  · simpa only [mul_comm] using (div_le_iff₀ hδ).mp hJ

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_inner_margin {δ : ℝ} {m D J : ℕ}
    (hδ : 0 < δ) (hm : (1:ℝ) ≤ δ*m) (hJ : (68:ℝ) ≤ δ*J)
    (hd : (D:ℝ) ≤ (1/2-δ)*((m:ℝ)+1)) :
    2*D ≤ m ∧ 68*m ≤ J*(m-2*D) := by
  have h1 : (2:ℝ)*D ≤ (m:ℝ) := by linarith only [hd,hm,hδ]
  have h2 : 2*D ≤ m := by exact_mod_cast h1
  refine ⟨h2,?_⟩
  have h3 : δ*m ≤ ((m-2*D:ℕ):ℝ) := by
    rw [Nat.cast_sub h2]
    push_cast
    linarith only [hd,hm,hδ]
  exact_mod_cast (show (68:ℝ)*m ≤ (J:ℝ)*((m-2*D:ℕ):ℝ) from
    (mul_le_mul_of_nonneg_right hJ (by positivity)).trans
      ((by ring : δ*(J:ℝ)*(m:ℝ) = (J:ℝ)*(δ*(m:ℝ))).le.trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))))

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_inner_gap {m n d e : ℕ} (hm : m ≤ n) (hn : 2 ≤ n)
    (hgap : e+6*(Nat.clog 2 n)^4 ≤ d) :
    e+6*(Nat.clog 2 m)^4 ≤ d ∧ 3*(Nat.clog 2 m)^2+e ≤ d := by
  have hcl := Nat.clog_mono_right 2 hm
  have hu : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hp₄ := Nat.pow_le_pow_left hcl 4
  have hp₂ := (Nat.pow_le_pow_left hcl 2).trans (Nat.pow_le_pow_right hu (by decide : 2 ≤ 4))
  omega

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_label_budget {m n R D H z : ℕ}
    (hm : n ≤ 2*m) (hR : 0 < R) (hD : m ≤ R*D) (hH : 2*D ≤ H)
    (hz : (z:ℝ)+1 ≤ (1/(4*(R:ℝ)))*n) :
    2*z ≤ H := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hmn : (n:ℝ) ≤ 2*((R:ℝ)*D) := by exact_mod_cast hm.trans (Nat.mul_le_mul_left 2 hD)
  have hZ : (4*(R:ℝ))*((z:ℝ)+1) ≤ n := by
    have he := mul_le_mul_of_nonneg_left hz (show 0 ≤ 4*(R:ℝ) by positivity)
    have hprod : (4*(R:ℝ))*(1/(4*(R:ℝ))*(n:ℝ)) = (n:ℝ) := by field_simp
    exact he.trans_eq hprod
  have hle : R*(2*z) ≤ R*D := by
    exact_mod_cast (show (R:ℝ)*(2*(z:ℝ)) ≤ (R:ℝ)*D by
      linarith only [hZ,hmn,hR'])
  exact ((Nat.mul_le_mul_left_iff hR).mp hle).trans (by omega)

set_option maxHeartbeats 4000000 in
theorem goldbach_axis_outer_power {m n B : ℕ} {x C : ℝ}
    (hn : 0 < n) (hm : n ≤ 2*m) (hx : 0 ≤ x)
    (ha : x*(m:ℝ)^(B+1) ≤ C) (hC : (2:ℝ)^(B+1)*C ≤ n) :
    x*(n:ℝ)^B ≤ 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ = x*(n:ℝ)^(B+1) := by rw [pow_succ,mul_assoc]
    _ ≤ x*(2*(m:ℝ))^(B+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _) hx
    _ = (2:ℝ)^(B+1)*(x*(m:ℝ)^(B+1)) := by rw [mul_pow]; ring
    _ ≤ (2:ℝ)^(B+1)*C := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ 1*(n:ℝ) := by simpa only [one_mul] using hC

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def GoldbachAxisOneInner (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ J : ℕ, 0 < J → ∀ B : ℕ, ∃ η C : ℝ, 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ H : K[X], IsMonicOfDegree H (m+2) →
      ∀ d e z : ℕ, 3*(Nat.clog 2 m)^2+e ≤ d →
        68*m ≤ J*(m-2*d) → (z:ℝ)+1 ≤ η*m →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (m+1-d) d z α β L ξ →
          ‖axisOneSourceSum (m+2) H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^(m+1)‖ * (m:ℝ)^B ≤ C

set_option maxHeartbeats 4000000 in
def GoldbachAxisTwoInner (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ J : ℕ, 0 < J → ∀ B : ℕ, ∃ η C : ℝ, 0 < η ∧
    ∀ᶠ N : ℕ in atTop, ∀ H : K[X], IsMonicOfDegree H (N+1) →
      ∀ d e z : ℕ, 3*(Nat.clog 2 N)^2+d ≤ e →
        68*N ≤ J*(N-2*e) → (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) →
        d+e ≤ N → (z:ℝ)+1 ≤ η*N →
      ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
        BrunAxisWeights (N+1-e) e z α β L ξ →
          ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L ξ) /
            (qK K:ℂ)^N‖ * (N:ℝ)^B ≤ C

set_option maxHeartbeats 4000000 in
theorem goldbach_onePower_from_inner (A : GoldbachAxisOneInner K) : GoldbachBrunOnePower K := by
  apply goldbach_onePower_of_source
  intro δ hδ B
  obtain ⟨J,hJ,hJδ⟩ := goldbach_axis_choose_J hδ
  obtain ⟨η,C,hη,hA⟩ := A J hJ (B+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  obtain ⟨b,hb⟩ := exists_nat_ge (1/δ)
  obtain ⟨c,hc⟩ := exists_nat_ge ((2:ℝ)^(B+1)*C)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+2),eventually_ge_atTop (b+2),
    eventually_ge_atTop 4,eventually_ge_atTop c] with n hMn hbn hn hcn
  intro H hm hH d e z hg hd _ hz α β L ξ hw
  let m := n-2
  have hmM : M ≤ m := by dsimp only [m]; omega
  have hmb : b ≤ m := by dsimp only [m]; omega
  have hm2 : n ≤ 2*m := by dsimp only [m]; omega
  have heq : m+2=n := by dsimp only [m]; omega
  have hN : m+1=n-1 := by omega
  have hN' : (m:ℝ)+1=((n-1:ℕ):ℝ) := by exact_mod_cast hN
  have hmb' : (1:ℝ) ≤ δ*m := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hb.trans (Nat.cast_le.mpr hmb))
  have hd' : (d:ℝ) ≤ (1/2-δ)*((m:ℝ)+1) := by rwa [hN']
  have hg' := (goldbach_axis_inner_gap (show m ≤ n by dsimp only [m]; omega) (by omega) hg).2
  have hwidth := (goldbach_axis_inner_margin hδ hmb' hJδ hd').2
  have hhalf : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm2
  have hz' : (z:ℝ)+1 ≤ η*m := by
    have h := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η/2 by positivity)
    linarith only [h,hz]
  have hx := hM m hmM H (show IsMonicOfDegree H (m+2) from ⟨hH.trans heq.symm,hm⟩)
    d e z hg' hwidth hz' α β L ξ (by rwa [hN])
  rw [heq,hN] at hx
  exact goldbach_axis_outer_power (by omega) hm2 (norm_nonneg _) hx (hc.trans (Nat.cast_le.mpr hcn))

set_option maxHeartbeats 4000000 in
theorem goldbach_twoPower_from_inner (A : GoldbachAxisTwoInner K) : GoldbachBrunTwoPower K := by
  apply goldbach_twoPower_of_source
  intro δ hδ B
  obtain ⟨J,hJ,hJδ⟩ := goldbach_axis_choose_J hδ
  obtain ⟨η,C,hη,hA⟩ := A δ hδ J hJ (B+1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  obtain ⟨b,hb⟩ := exists_nat_ge (1/δ)
  obtain ⟨c,hc⟩ := exists_nat_ge ((2:ℝ)^(B+1)*C)
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M+1),eventually_ge_atTop (b+1),
    eventually_ge_atTop 2,eventually_ge_atTop c] with n hMn hbn hn hcn
  intro H hm hH d e z hg he hsum hz α β L ξ hw
  let N := n-1
  have hNM : M ≤ N := by dsimp only [N]; omega
  have hNb : b ≤ N := by dsimp only [N]; omega
  have hN2 : n ≤ 2*N := by dsimp only [N]; omega
  have heq : N+1=n := by dsimp only [N]; omega
  have heq' : (N:ℝ)+1=n := by exact_mod_cast heq
  have hNb' : (1:ℝ) ≤ δ*N := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp (hb.trans (Nat.cast_le.mpr hNb))
  have he' : (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) := by rwa [heq']
  have hg' := (goldbach_axis_inner_gap (show N ≤ n by dsimp only [N]; omega) hn hg).2
  have hwidth := (goldbach_axis_inner_margin hδ hNb' hJδ he').2
  have hhalf : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hN2
  have hz' : (z:ℝ)+1 ≤ η*N := by
    have h := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η/2 by positivity)
    linarith only [h,hz]
  have hx := hM N hNM H (show IsMonicOfDegree H (N+1) from ⟨hH.trans heq.symm,hm⟩)
    d e z hg' hwidth he' hsum hz' α β L ξ (by rwa [heq])
  rw [heq] at hx
  exact goldbach_axis_outer_power (by omega) hN2 (norm_nonneg _) hx (hc.trans (Nat.cast_le.mpr hcn))

set_option maxHeartbeats 4000000 in
theorem goldbach_signed_box_of_inner (A : GoldbachAxisOneInner K) (B : GoldbachAxisTwoInner K)
    (L : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    GoldbachSignedBoxLimit K :=
  goldbach_signed_box_glue (goldbach_onePower_from_inner A) (goldbach_twoPower_from_inner B) L

end
end SuperPolyChar2.Part64

end Part64BrunAxisTransfer

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoEndpointHelpers. See entry for licenses and changes.
section Part64AxisTwoEndpointHelpers
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite68x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite68x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def axisTwoRetainedDegrees (N d e : ℕ) : Finset ℕ :=
  (range ((Nat.clog 2 N)^2+1)).filter fun b => 2*b+(d+1) ≤ e

set_option maxHeartbeats 4000000 in
theorem axisTwo_retained_fit {N d e : ℕ} {b : ℕ} (h : b∈ axisTwoRetainedDegrees N d e) :
    2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2 := by
  obtain ⟨x,y⟩ := mem_filter.mp h
  refine ⟨by omega,Nat.lt_succ_iff.mp (mem_range.mp x)⟩

set_option maxHeartbeats 4000000 in
theorem axisTwo_retained_gap {N d e : ℕ} (h : 3*(Nat.clog 2 N)^2+d ≤ e)
    {b : ℕ} (hb : b∈ axisTwoRetainedDegrees N d e) :
    (Nat.clog 2 N)^2-1 ≤ e-2*b-d-1 := by
  have hb' := (axisTwo_retained_fit hb).2
  omega

set_option maxHeartbeats 4000000 in
theorem axisTwo_error_scale {N B : ℕ} (hN : 3 ≤ N) (z : ℝ)
    (hz : z*(N:ℝ)^(B+2) ≤ 3) :
    z*(N:ℝ)^(B+1) ≤ 1 := by
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < N := by linarith
  have q : z*(N:ℝ)^(B+1) ≤ 3/(N:ℝ) := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  exact q.trans ((div_le_one n0).mpr h3)

end
end SuperPolyChar2.Part64

end Part64AxisTwoEndpointHelpers

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoJointSchedule. See entry for licenses and changes.
section Part64AxisTwoJointSchedule
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
noncomputable local instance localFinite68x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite68x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_joint_schedule (δ : ℝ) (hδ : 0 < δ) (hJ : 0 < J) (C A B : ℕ) :
    ∃ η C₀ : ℝ,0 < η ∧ 0 < C₀ ∧
    ∀ᶠ N : ℕ in atTop,∀ e d z : ℕ,
      3*(Nat.clog 2 N)^2+d ≤ e → 68*N ≤ J*(N-2*e) →
      (e:ℝ) ≤ (1/2-δ)*((N:ℝ)+1) → (z:ℝ)+1 ≤ η*N →
      let a := N-e-d
      let S := axisTwoRetainedDegrees N d e
      ∃ (ρ : Fin J → ℕ) (r k m : ℕ),0 < r ∧ e+d+a=N ∧
        r+2*m=a+1 ∧ r+a=2*k+1 ∧ (∀ i,0 < (ρ i) ∧ ρ i ≤ N ∧ 4*N ≤ qK K^(ρ i)) ∧
        (∀ (s Q H : K[X]),s.Monic → Q.Monic → Squarefree Q →
          IsCoprime (s^2*Q) H → H.Monic → H.natDegree=N+1 →
          Q.natDegree+2*s.natDegree=e → s.natDegree ≤ (Nat.clog 2 N)^2 →
          1 ≤ compactWitnessDensity ρ (s^2*Q)*(N:ℝ)^(2*J) ∧
          axisTwoWError ρ r s Q H d a/((qK K:ℝ)^a*(qK K:ℝ)^d) ≤ C₀/(N:ℝ)^A) ∧
        ∀ (H : K[X]) (β : K[X]→ℂ) (L : K[X]→Finset K[X]) (ξ : K[X]→K[X]→ℂ),
          IsMonicOfDegree H (N+1) →
          (∀ F : MonicDegK K e,‖β F.val‖ ≤ compactDivisorMass F.val^C) →
          (∀ M T,T∈ L M → T.Monic ∧ T.natDegree ≤ z) →
          (∀ M T,T∈ L M → ‖ξ M T‖ ≤ compactDivisorMass M^C*compactDivisorMass T^C) →
          axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^B := by
  obtain ⟨η,hη,Ev⟩ := axisTwo_offdiag_eventually K hJ C B
  obtain ⟨C₀,hC₀,E⟩ := axisTwo_fixedM_w_uniform (K:=K) δ hδ hJ
  obtain ⟨Nw,Hw⟩ := E A
  refine ⟨η,C₀,hη,hC₀,?_⟩
  filter_upwards [Ev,eventually_ge_atTop Nw] with N nV nW
  obtain ⟨v,hv,V⟩ := nV
  intro e d z hg hh he hz a S
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,hsum,hρ,hW⟩ :=
    Hw N nW e d v (by omega) hh hv he
  let ρ := witnessDegree J (e+r+v)
  have hh : 0 < r := by have := (hρ ⟨0,hJ⟩).2.2.2;omega
  obtain ⟨size,cross⟩ := V S e d a r k m z ρ (fun _ hb => axisTwo_retained_fit hb)
    ha hm hk hr hmon.injective hsum hρ hz
  exact ⟨ρ,r,k,m,hh,ha,hm,hk,size,hW,cross⟩

end
end SuperPolyChar2.Part64

end Part64AxisTwoJointSchedule

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoEndpointArithmetic. See entry for licenses and changes.
section Part64AxisTwoEndpointArithmetic
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r : ℕ}
noncomputable local instance localFinite68x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite68x9 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem axisTwo_density_on_kept (ρ : Fin J → ℕ) (S : Finset ℕ)
    (hN : 4 ≤ N) (he : e ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ∀ M∈ compactAxisKept K e S,1 ≤ compactWitnessDensity ρ M.val*(N:ℝ)^(2*J) := by
  intro M _
  apply compact_axis_density_lower M.property.1.ne_zero hN ρ
  intro i
  refine ⟨(hρ i).1,(hρ i).2.1,?_⟩
  rw [M.property.2]
  exact (Nat.mul_le_mul_left _ he).trans (hρ i).2.2

set_option maxHeartbeats 4000000 in
theorem axisTwo_diag_of_actual_moment (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (hN : 2 ≤ N) (hr : 0 < r)
    (hg : 3*(Nat.clog 2 N)^2+d ≤ e)
    (B E : ℕ)
    (pay : (qK K:ℝ)*(N:ℝ)^(6*J+2*E)/(qK K:ℝ)^((Nat.clog 2 N)^2-1) ≤ 1/(N:ℝ)^B)
    (hm : ∀ π∈ monicIrredFinsetK K r,
      axisTwoDiagSum ρ (axisTwoRetainedDegrees N d e) e d a β tag H π/
        (qK K:ℝ)^(e+d+a) ≤ (qK K:ℝ)*(N:ℝ)^(6*J)*((N:ℝ)+2)^E) :
    axisTwoDiagonal ρ (axisTwoRetainedDegrees N d e) e d a r β tag H ≤ 1/(N:ℝ)^B := by
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have w : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (axisTwo_diagonal_reindex ρ _ e d a r ((Nat.clog 2 N)^2-1) β tag H
    (fun _ hb => axisTwo_retained_gap hg hb) hr (C:=(qK K:ℝ)*(N:ℝ)^(6*J+2*E)) ?_).trans pay
  intro π hπ
  refine (hm π hπ).trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_)
  rw [mul_assoc,←pow_add]

end
end SuperPolyChar2.Part64

end Part64AxisTwoEndpointArithmetic

-- Adapted for this bundle from SuperPolyChar2.Part64AxisTwoEndpoint. See entry for licenses and changes.
section Part64AxisTwoEndpoint
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
noncomputable local instance localFinite68x10 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite68x11 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
theorem goldbach_axis_two_inner_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisTwoInner K := by
  intro δ hδ J hJ B
  let B' := B+2
  let p := axisTwoClipPower B' 2
  let E := (2^24-1 : ℕ)
  let L₀ := 2*(B+p)+2
  let A := 2*axisTwoPreprocessExp 2+2*B'+1
  obtain ⟨η,C₀,hη,hC₀,Sc⟩ := axisTwo_joint_schedule (K:=K) δ hδ hJ 2 A L₀
  have diagPay := axisTwo_diag_power_absorb K (qK K:ℝ) (6*J+2*E) L₀
  obtain ⟨Q₀,hQ₀⟩ := exists_nat_ge ((qK K:ℝ)*C₀)
  refine ⟨η,1,hη,?_⟩
  filter_upwards [Sc,diagPay,eventually_ge_atTop Q₀,eventually_ge_atTop (qK K),
    eventually_ge_atTop 4,
    eventually_ge_atTop (2^(2*(2*axisTwoPreprocessExp 2+2*B'+2)+1))] with
      N ready pay nQ nq n4 nlarge
  intro H hh d e z hg hw he hde hz α β L ξ hW
  obtain ⟨ρ,r,k,m,hr,ha,hm,hk,hρ,wcap,cross⟩ := ready e d z hg hw he hz
  let S := axisTwoRetainedDegrees N d e
  let a := N-e-d
  have hfit : ∀ b∈ S,2*b+d+1 ≤ e := fun _ hb => (axisTwo_retained_fit hb).1
  have hcap := axisTwo_density_on_kept ρ S n4 (by omega : e ≤ N) hρ
  have off : axisTwoOffDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ :=
    cross H β L ξ hh hW.2.1 hW.2.2.1 hW.2.2.2
  have diag : axisTwoDiagonal ρ S e d a r β (compactAxisShortTag L ξ) H ≤ 1/(N:ℝ)^L₀ := by
    refine axisTwo_diag_of_actual_moment ρ β (compactAxisShortTag L ξ) H (by omega) hr hg L₀ E pay ?_
    intro π hπ
    exact axisTwo_diag_moment ρ S α β L ξ ha (fun _ hb => by have := hfit _ hb; omega)
      (by omega) hk (fun i => (hρ i).1) hh hπ hW hcap
  have Werr : ‖axisTwoSourceSum (N+1) H d e α β (compactAxisShortTag L ξ)/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β (compactAxisShortTag L ξ) H‖*
        (N:ℝ)^B' ≤ 3 := by

    refine axisTwo_source_preprocessed hh.monic hh.natDegree_eq hde (by omega) nq hg
      ρ r 2 B' hC₀.le (hQ₀.trans (by exact_mod_cast nQ)) nlarge α β L ξ
      hW.1 hW.2.1 (fun D T hT => (hW.2.2.1 D T hT).1) hW.2.2.2 ?_
    intro M hM hMH
    obtain ⟨sm,qm,sqf,eqM⟩ := sqPartK_props M.property.1
    have hb : (sqPartK M.val).natDegree ≤ (Nat.clog 2 N)^2 :=
      (axisTwo_retained_fit (mem_filter.mp hM).2).2
    have hn := congrArg natDegree eqM
    rw [(sm.pow 2).natDegree_mul qm,natDegree_pow,M.property.2] at hn
    have hc : IsCoprime ((sqPartK M.val)^2*sqfCoreK M.val) H := eqM ▸ hMH
    have qn : (sqfCoreK M.val).natDegree+2*(sqPartK M.val).natDegree=e := by omega
    have z := (wcap _ _ _ sm qm sqf hc hh.monic hh.natDegree_eq qn hb).2
    rw [←pow_add,show a+d=N-e by omega] at z
    exact z
  exact axisTwo_real_complete_of_bounds ρ S r d e a N p B α β (compactAxisShortTag L ξ) H n4 hfit hr
    (axisTwo_error_scale (by omega) _ Werr) diag off

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_two_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunTwoPower K :=
  goldbach_twoPower_from_inner (goldbach_axis_two_inner_actual K)

end
end SuperPolyChar2.Part64

end Part64AxisTwoEndpoint

-- Adapted for this bundle from SuperPolyChar2.Part64EndBridge. See entry for licenses and changes.
section Part64EndBridge
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63 Part46f GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_brun_and_collar
    (hLeft : MixedOneLimit K) (hRight : MixedTwoLimit K) (hCollar : CriticalCollarBound K)
    (axisOne : GoldbachBrunOnePower K) (axisTwo : GoldbachBrunTwoPower K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K := by
  exact uniform_limit_of_actual_channels hLeft hRight
    (goldbach_signed_box_glue axisOne axisTwo low) (collar_comparison_of_bound hCollar)

set_option maxHeartbeats 4000000 in
theorem mixed_channel_limits : MixedOneLimit K ∧ MixedTwoLimit K := by
  constructor
  · intro x hx ε e
    filter_upwards [unequal_headline_Ch2 (K:=K) x hx ε e] with n h
    exact fun H ha => (h H ha).1
  · intro x hx ε e
    filter_upwards [unequal_headline_Ch2 (K:=K) x hx ε e] with n h
    exact fun H ha => (h H ha).2

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_signed_boxes (boxes : GoldbachSignedBoxLimit K)
    (collar : CriticalCollarBound K) : UniformLimit K :=
  uniform_limit_of_actual_channels mixed_channel_limits.1 mixed_channel_limits.2 boxes
    (collar_comparison_of_bound collar)

end
end SuperPolyChar2.Part64

end Part64EndBridge

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneBrun. See entry for licenses and changes.
section Part64AxisOneBrun
namespace SuperPolyChar2.Part64
open Polynomial Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
theorem goldbach_axisOneInner (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisOneInner K := by
  intro J hJ B
  obtain ⟨η,hη,N,hN⟩ := axisOne_source_uniform K hJ 2 B
  refine ⟨η,1,hη, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro m hm H hH d e z hd hw hz α β L ξ hW
  exact hN m hm d e z hd hw hz H hH α β L ξ hW.1 hW.2.1 hW.2.2.1 hW.2.2.2

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_one_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunOnePower K :=
  goldbach_onePower_from_inner (goldbach_axisOneInner K)

end SuperPolyChar2.Part64

end Part64AxisOneBrun

-- Adapted for this bundle from SuperPolyChar2.Part64CollarTrichotomy. See entry for licenses and changes.
section Part64CollarTrichotomy
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite68x12 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unsignedCollar (x : ℝ) (m k : ℕ) (h : K[X]) : ℝ :=
  ∑ F∈ monics K m, if IsCoprime h F then absoluteEntry x m k h F else 0

omit [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absoluteEntry_nonneg (x : ℝ) (m k : ℕ) (h F : K[X]) :
    0≤ absoluteEntry x m k h F := by
  unfold absoluteEntry
  exact mul_nonneg (abs_nonneg _) (guardedGamma_nonneg k (F+h))

omit [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unsignedCollar_nonneg (x : ℝ) (m k : ℕ) (h : K[X]) :
    0≤ unsignedCollar x m k h :=
  sum_nonneg fun F _ => by
    split
    · exact absoluteEntry_nonneg x m k h F
    · exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem collar_trichotomy {x : ℝ} (hx : 20000< x) :
    ∃ D : ℝ, 0≤ D ∧ ∀ {n m k : ℕ} {h : K[X]}, 3≤ n →
      n-1≤ m → m≤ n → n-1≤ k → k≤ n → h≠0 → (qK K=2 → X*(X+1)∣h) →
      unsignedCollar x m k h / (qK K:ℝ)^m ≤
        (∑ F∈ family x m h, entry x m h (guardedGamma k) F)/(qK K:ℝ)^m +
        heavyConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*(1/x))) +
        D*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) := by
  let δ : ℝ := 1/x
  have x₀ : 0< x := by linarith
  have d₀ : 0<δ := one_div_pos.mpr x₀
  have d₁ : δ≤1 := (div_le_iff₀ x₀).mpr (by linarith)
  have xx : 1/δ=x := one_div_one_div x
  obtain ⟨C,c₀,EX⟩ := exceptional_adjacent_mass K d₀ d₁
  let A := supBound collarSchwartz * supBound spliceSchwartz
  have a₀ : 0≤ A := mul_nonneg (supBound_nonneg _) (supBound_nonneg _)
  refine ⟨2*A*C,by positivity,?_⟩
  intro n m k h hn ml mu kl ku h0 hA
  have mp : 0 < m := by omega
  let q : ℝ := qK K
  let S := sqfullExceptional (K:=K) δ m
  let P (F : MonicDegK K m) := if IsCoprime h F.val then absoluteEntry x m k h F.val else 0
  let L (F : MonicDegK K m) := if F.val∈ family x m h then absoluteEntry x m k h F.val else 0
  let H (F : MonicDegK K m) := if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
    absoluteEntry x m k h F.val else 0
  let τ (F : MonicDegK K m) :=
    if GoodPair n h F.val then ((monicDivisorsK F.val).card:ℝ)*(monicDivisorsK (F.val+h)).card else 0
  let E (F : MonicDegK K m) := if F∈ S then ((m:ℝ)*(k:ℝ)*A)*τ F else 0
  have τ0 (F : MonicDegK K m) : 0≤τ F := by
    unfold τ
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have en (F) : 0≤ E F := by
    unfold E τ
    split
    · split <;> positivity
    · exact le_rfl
  have ln (F) : 0≤ L F := by
    unfold L
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl
  have hn' (F) : 0≤ H F := by
    unfold H
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl
  have split (F : MonicDegK K m) : P F ≤ L F+H F+E F := by
    by_cases g0 : GoodPair n h F.val
    · rw [show P F=absoluteEntry x m k h F.val from ite_eq_left g0.1]
      by_cases exc : F∈ S
      · have b := entry_divisor_bound mp d₀ d₁ (h:=h) (k:=k) F
        rw [xx] at b
        have be : absoluteEntry x m k h F.val ≤ E F := b.trans_eq (by
          unfold E τ A; rw [ite_eq_left exc,ite_eq_left g0]; ring)
        exact be.trans (le_add_of_nonneg_left (add_nonneg (ln F) (hn' F)))
      have sq : ((sqfullPartK F.val).natDegree:ℝ)≤δ*m := by
        by_contra! d
        exact exc (mem_filter.mpr ⟨mem_univ _,d⟩)
      by_cases heavy : (2:ℝ)/5*m < ((smoothPart (δ*m) F.val).natDegree:ℝ)
      · rw [show H F=absoluteEntry x m k h F.val from ite_eq_left ⟨g0,⟨sq,heavy⟩⟩]
        linarith only [ln F,en F]
      · have sim : Simple ⌈(m:ℝ)/x⌉₊ F.val := by
          intro R r hr
          obtain ⟨rm,ri,_,rd⟩ := rough_properties F.prop.1 r
          have ry : δ*m≤ R.natDegree := by
            have E : (m:ℝ)/x ≤ R.natDegree := Nat.ceil_le.mp rd
            rw [show δ*(m:ℝ)=(m:ℝ)/x by unfold δ; ring]
            exact E
          exact (not_lt_of_ge sq) (rough_repeat_exceptional F.prop.1.ne_zero rm ri.prime hr
            (mul_pos d₀ (by exact_mod_cast mp)) ry)
        have e : δ*m=(m:ℝ)/x := by unfold δ; ring
        have co := smoothPart_eq_cofactor (y:=δ*m) F.prop.1 (by rwa [e])
        have b : (5:ℝ)*((cofactor ⌈(m:ℝ)/x⌉₊ F.val).natDegree:ℝ) ≤ 2*m := by
          rw [e] at co
          rw [←co,←e]
          linarith only [le_of_not_gt heavy]
        have mem : F.val ∈ family x m h :=
          mem_filter.mpr ⟨mem_monic_layer.mpr F.prop,g0.1,sim,by exact_mod_cast b⟩
        rw [show L F=absoluteEntry x m k h F.val from ite_eq_left mem]
        linarith only [hn' F,en F]
    · have zero : P F=0 := by
        by_cases hF : IsCoprime h F.val
        · have noG : ¬ ((F.val+h).Monic ∧ (F.val+h).natDegree=k) :=
            fun good => g0 ⟨hF,good.1,good.2.trans_le ku⟩
          rw [show P F=_ from ite_eq_left hF,absoluteEntry,guardedGamma,ite_eq_right noG,mul_zero]
        · exact ite_eq_right hF
      rw [zero]
      exact add_nonneg (add_nonneg (ln F) (hn' F)) (en F)
  have p : (∑ F,P F) = unsignedCollar x m k h := by
    unfold unsignedCollar monics
    rw [sum_image Subtype.val_injective.injOn]
  have l : (∑ F,L F) = ∑ F∈ family x m h, entry x m h (guardedGamma k) F := by
    let test (F : K[X]) : ℝ := if F∈ family x m h then absoluteEntry x m k h F else 0
    change (∑ F : MonicDegK K m, test F.val)=_
    rw [←show (∑ F∈ monics K m,test F)=(∑ F : MonicDegK K m,test F.val) from by
      unfold monics; rw [sum_image Subtype.val_injective.injOn]]
    unfold test
    rw [←sum_filter]
    have ww : (monics K m).filter (fun F => F∈ family x m h)=family x m h := by
      ext F
      exact ⟨fun e=>(mem_filter.mp e).2,
        fun e=> mem_filter.mpr ⟨(mem_filter.mp e).1,e⟩⟩
    rw [ww]
    rfl
  have KHeavy := guarded_heavy hn ⟨ml,mu⟩ ⟨kl,ku⟩ h0 hA d₀ d₁
  rw [xx] at KHeavy
  have e : (∑ F,E F)/q^m ≤ (2*A*C)*(m:ℝ)^2*q^(-δ*m/4:ℝ) := by
    have es : (∑ F,E F) = ((m:ℝ)*(k:ℝ)*A) * ∑ F∈ S,τ F := by
      unfold E
      rw [←sum_filter,←mul_sum]
      have sq : ((univ : Finset (MonicDegK K m)).filter (fun a=> a∈ S))=S :=
        by ext; simp
      rw [sq]
    rw [es,mul_div_assoc]
    have mm : (k:ℝ)≤2*m := by exact_mod_cast (show k≤2*m by omega)
    have ascal : (m:ℝ)*(k:ℝ)*A ≤ 2*A*(m:ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mm (Nat.cast_nonneg (α:=ℝ) m)) a₀]
    have expB : (∑ F∈ S,τ F)/q^m ≤ C*q^(-δ*m/4:ℝ) := EX (h:=h) ml mu
    exact (mul_le_mul ascal expB
       (div_nonneg (sum_nonneg fun F _=>τ0 F) (pow_nonneg (qK_cast_pos (K:=K)).le _))
       (by positivity)).trans_eq (by ring)
  have S := sum_le_sum (s:=univ) (fun F _=> split F)
  rw [sum_add_distrib,sum_add_distrib,p,l] at S
  have LL := div_le_div_of_nonneg_right S (show 0≤ q^m by positivity)
  rw [add_div,add_div] at LL
  apply LL.trans
  exact add_le_add (add_le_add le_rfl KHeavy) e

end
end SuperPolyChar2.Part64

end Part64CollarTrichotomy

