import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series42
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series45
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series47

-- Adapted for this bundle from SuperPolyChar2.Part64LowTraceVariance. See entry for licenses and changes.
section Part64LowTraceVariance
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part63
open scoped Classical BigOperators
noncomputable section
noncomputable local instance localFinite48x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem allowed_witness_count_le {ρ : ℕ} {F D M : K[X]}
    (hρ : 0<ρ) (hF : F≠0) :
    |compactLowWitnessCount (compactLowWitnessPool ρ D M) F| ≤
      ((F.natDegree/ρ:ℕ):ℝ) := by
  let T := (compactLowWitnessPool ρ D M).filter (·∣F)
  have he : compactLowWitnessCount (compactLowWitnessPool ρ D M) F = (T.card:ℝ) := by
    unfold compactLowWitnessCount
    rw [← sum_filter]
    simp only [T,sum_const,nsmul_eq_mul,mul_one]
  rw [he, abs_of_nonneg (by positivity)]
  have hsub : T ⊆ (monicIrredFinsetK K ρ).filter (·∣F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    obtain ⟨pm,pi,pd,_⟩ := compactLowWitnessPool_spec.mp hp
    exact mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,pd⟩,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_two_conductor_raw_cap [CharP K 2] {a r k ρ σ : ℕ}
    {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hπ : IsMonicOfDegree π r)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q₁ f) (hk : r+a=2*k+1)
    (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1))
    (Z : MonicDegK K a) :
    |compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z| ≤
      compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁ := by
  have hZ : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hπZ := axisD_monic_and_deg_of_odd_prod hπ.monic Z.property.1
    ((hπ.mul hZ).natDegree_eq.trans hk)
  let U : MonicDegK K k := ⟨axisD π Z.val,hπZ.1,hπZ.2.1⟩
  have h0 := compact_axis_conductor_degree hs₀ hQ₀ hπ U hk he
  obtain ⟨h1, hd1, _⟩ := goldbachLow_even_conductor hπ hs₁ hQ₁ hf hk ht U
  unfold compactLowRawValue compactLowConductorWitness compactLowWitnessCap
  rw [abs_mul]
  exact mul_le_mul
    ((allowed_witness_count_le hρ h0.monic.ne_zero).trans_eq (by rw [h0.natDegree_eq]))
    ((allowed_witness_count_le hσ h1).trans_eq (by rw [hd1]))
    (abs_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem mask_difference_sq {I X : Type*} (A : Finset I) (S : Finset X)
    (hA : A.Nonempty) (bad : I → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (p : ℝ) {B δ : ℝ}
    (hf : ∀ i ∈ A, ∀ x ∈ S, |f i x| ≤ B)
    (hb : ∀ i ∈ A, (𝔼 x ∈ S, if bad i x then (1:ℝ) else 0) ≤ δ) :
    (𝔼 x ∈ S, (axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x)^2) ≤
      B^2 * δ / p^2 := by
  let g (i : I) (x : X) : ℝ := if bad i x then f i x else 0
  have heq (x : X) : axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x =
      (𝔼 i ∈ A, g i x)/p := by
    simp only [axisWitness,← sub_div,← expect_sub_distrib]
    congr 1
    apply expect_congr rfl
    intro i _
    by_cases hh : bad i x <;> simp [g,hh]
  have hJ (x : X) : (𝔼 i ∈ A,g i x)^2 ≤ 𝔼 i ∈ A,(g i x)^2 := by
    simpa only [one_mul,one_pow,expect_const hA] using
      expect_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => g i x)
  have hg (i : I) (hi : i∈ A) : (𝔼 x ∈ S,(g i x)^2) ≤ B^2*δ := by
    calc
      _ ≤ 𝔼 x ∈ S,B^2 * (if bad i x then (1:ℝ) else 0) := by
        apply expect_le_expect
        intro x hx
        by_cases h : bad i x
        · simp only [g,h,ite_true,mul_one]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi x hx) _
        · simp [g,h]
      _ ≤ _ := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  simp_rw [heq,div_pow]
  calc
    _ ≤ 𝔼 x ∈ S,(𝔼 i ∈ A,(g i x)^2)/p^2 :=
      expect_le_expect fun x _ => div_le_div_of_nonneg_right (hJ x) (sq_nonneg _)
    _ = (𝔼 i ∈ A,𝔼 x ∈ S,(g i x)^2)/p^2 := by rw [← expect_div,expect_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ 𝔼 _i ∈ A,B^2*δ := expect_le_expect hg
        _ = _ := expect_const hA _

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_mask_error [CharP K 2] {a r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : r≤ a) (hk : r+a=2*k+1) (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1)) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z -
      axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z)^2) ≤
      2*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  have h := mask_difference_sq Axes (univ : Finset (MonicDegK K a)) hAxes
    (fun π Z => π ∣ (M*Z.val+e)*(D*Z.val+f)) (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) C
    (B := B) (fun p hp z _ =>
      goldbachLow_two_conductor_raw_cap (hP p hp).1 (hP p hp).2.2.2 hk hρ hσ
        hs₀ hQ₀ hs₁ hQ₁ he hf z)
    (fun p hp => compactLow_axis_mask_prob (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 hr)
  exact h.trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : 0< r) (hra : r≤ a) (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : r≤ρ) (hσ : r≤σ) (hne : ρ≠σ) (hfit : ρ + σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M=s₀^2*Q₀) (hD : D=s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1))
    (hC : compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M≠0) :
    let C := compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z-1)^2) ≤
      2*(B+C)^2/((Axes.card:ℝ)*C^2) + 4*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  let W₀ := compactLowRawValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let W := compactLowMaskedValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let X := axisWitness Axes C W₀
  let Y := axisWitness Axes C W
  have hCard : (0:ℝ) < Axes.card := by exact_mod_cast (card_pos.mpr hAxes)
  have hC₀ : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hcne : C ≠ 0 := hC
  have hm' : (𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) ≤ 2*B^2/(C^2*(qK K:ℝ)^r) :=
    goldbachLow_actual_mask_error Axes hAxes hP hra hk (hr.trans_le hρ) (hr.trans_le hσ)
      hs₀ hQ₀ hs₁ hQ₁ he hf
  have hdiag : (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) ≤
      (Axes.card:ℝ)*(B+C)^2 := by
    calc
      _ ≤ ∑ _π ∈ Axes,(B+C)^2 := by
        apply sum_le_sum
        intro π hπ
        have hAll : (univ : Finset (MonicDegK K a)).Nonempty :=
          ⟨⟨Polynomial.X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
        rw [← expect_const hAll ((B+C)^2)]
        apply expect_le_expect
        intro Z _
        have hz : |W₀ π Z| ≤ B :=
          goldbachLow_two_conductor_raw_cap (hP π hπ).1 (hP π hπ).2.2.2 hk
            (hr.trans_le hρ) (hr.trans_le hσ) hs₀ hQ₀ hs₁ hQ₁ he hf Z
        have hy : |W₀ π Z-C| ≤ B+C := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg,abs_of_nonneg hC₀]; exact add_le_add hz le_rfl)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy _
      _ = _ := by simp
  have hvar : (𝔼 Z : MonicDegK K a, (X Z-1)^2) ≤ (B+C)^2/((Axes.card:ℝ)*C^2) := by
    have hEq := compactLow_unmasked_variance (ρ := ρ) (σ := σ) Axes hAxes
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hr hm hM hD hρ hσ hne hfit hC e f
    change (𝔼 Z : MonicDegK K a, (X Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) / ((Axes.card:ℝ)*C)^2 at hEq
    rw [hEq]
    exact (div_le_div_of_nonneg_right hdiag (sq_nonneg _)).trans_eq (by field_simp)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a, (2*(X Z-1)^2 + 2*(X Z-Y Z)^2) := by
      apply expect_le_expect
      intro z _
      change (Y z-1)^2 ≤ 2*(X z-1)^2 + 2*(X z-Y z)^2
      nlinarith only [sq_nonneg ((X z-1)+(X z-Y z))]
    _ = 2*(𝔼 Z : MonicDegK K a, (X Z-1)^2) + 2*(𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) := by
      simp only [expect_add_distrib,← mul_expect]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num))
      (mul_le_mul_of_nonneg_left hm' (by norm_num))).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_witness_density_lower {s : ℕ} (hs : 7 ≤ s) {D M : K[X]}
    (hDM : D*M≠0) (hsize : 8*(D*M).natDegree ≤ qK K^s) :
    (1:ℝ)/(4*(s:ℝ)) ≤ compactLowWitnessDensity s D M := by
  have hG := (goldbachLow_axes_lower (K:=K) (Q:=(1:K[X])) (b:=1) hs hDM hsize).2
  have hsub : goldbachLowAxes s (1:K[X]) 1 (D*M) ⊆ compactLowWitnessPool s D M := by
    intro P hP
    obtain ⟨pm, pi, hnot, _⟩ := goldbachLow_axes_stats hP
    exact compactLowWitnessPool_spec.mpr ⟨pm.monic,pi,pm.natDegree_eq,hnot⟩
  have hcount : qK K^s ≤ 4*(s*(compactLowWitnessPool s D M).card) :=
    hG.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left s (card_le_card hsub)))
  have hcount' :
      (qK K:ℝ)^s ≤ 4*((s:ℝ)*(compactLowWitnessPool s D M).card) := by exact_mod_cast hcount
  have sp : (0:ℝ)< s := by exact_mod_cast (show 0< s by omega)
  rw [compactLowWitnessDensity]
  have qp : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  apply (div_le_div_iff₀ (by positivity : 0<4*(s:ℝ)) (pow_pos qp _)).mpr
  convert hcount' using 1 <;> ring

set_option maxHeartbeats 4000000 in
theorem goldbachLow_fixed_axes_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {H D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hH : H≠0) (hr : 7≤ r)
    (hsize : 8*(D*M*H).natDegree ≤ qK K^r)
    (hra : r≤ a) (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : r≤ρ) (hσ : r≤σ) (hne : ρ≠σ) (hfit : ρ + σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M=s₀^2*Q₀) (hD : D=s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1)) :
    let A := goldbachLowAxes r Q₁ f (D*M*H)
    let C := compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness A C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z-1)^2) ≤
      (8*(r:ℝ)*(B+C)^2+4*B^2)/(C^2*(qK K:ℝ)^r) := by
  intro A C B
  have qr : 0< r := by omega
  have hDM : D*M ≠ 0 := by
    rw [hD,hM]
    exact (((hs₁.pow _).mul hQ₁).mul ((hs₀.pow _).mul hQ₀)).ne_zero
  have hdv : (D*M).natDegree ≤ (D*M*H).natDegree :=
    natDegree_le_of_dvd (dvd_mul_right (D*M) H) (mul_ne_zero hDM hH)
  have hs0 : 8*(D*M).natDegree ≤ qK K^r := (Nat.mul_le_mul_left 8 hdv).trans hsize
  have hd (s : ℕ) (hrS : r ≤ s) : 0< compactLowWitnessDensity s D M := by
    have hsp : (0:ℝ)< s := by exact_mod_cast (show 0< s by omega)
    have hsz := hs0.trans (Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) hrS)
    exact (show (0:ℝ)<1/(4*(s:ℝ)) by positivity).trans_le
      (goldbachLow_witness_density_lower (hr.trans hrS) hDM hsz)
  have hCp : 0< C := mul_pos (hd ρ hρ) (hd σ hσ)
  have hA : A.Nonempty ∧ qK K^r ≤ 4*(r*A.card) := goldbachLow_axes_lower hr (mul_ne_zero hDM hH) hsize
  have hAi : (0:ℝ)< A.card := by exact_mod_cast card_pos.mpr hA.1
  have haP (π) (hπ : π∈ A) :
      IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
        coeffTrace π≠lowForbiddenTrace Q₁ f := by
    obtain ⟨pm,pi,hnot,ht⟩ := goldbachLow_axes_stats hπ
    exact ⟨pm,pi,fun h => hnot (h.trans (dvd_mul_right (D*M) H)),ht⟩
  have hva := goldbachLow_actual_masked_variance A hA.1 haP qr hra hm hk hρ hσ hne hfit
    hs₀ hQ₀ hs₁ hQ₁ hM hD he hf hCp.ne'
  have hAi' : (qK K:ℝ)^r ≤ 4*((r:ℝ)*A.card) := by exact_mod_cast hA.2
  have hdg : 2*(B+C)^2/((A.card:ℝ)*C^2) ≤
      8*(r:ℝ)*(B+C)^2/(C^2*(qK K:ℝ)^r) := by
    have qp : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
    apply (div_le_div_iff₀ (mul_pos hAi (pow_pos hCp _))
      (mul_pos (pow_pos hCp _) (pow_pos qp _))).mpr
    convert mul_le_mul_of_nonneg_left hAi' (show 0≤2*(B+C)^2*C^2 by positivity) using 1 <;> ring
  refine hva.trans ?_
  rw [add_div]
  exact add_le_add hdg le_rfl

end
end SuperPolyChar2.Part64

end Part64LowTraceVariance

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisCentered. See entry for licenses and changes.
section Part63CompactAxisCentered
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

noncomputable local instance localFinite48x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite48x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h : K[X]} {r l k m a J B v : ℕ} {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
abbrev CompactTriple (Δ : K[X]) (r : ℕ) := RayAxis Δ r × K[X]

structure CompactTripleGood (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (i : CompactTriple Δ.val r) : Prop where
  monic : IsMonicOfDegree i.2 l
  nonzero : Δ.val ≠ 0
  prime : Irreducible i.1.val.2
  distinct : i.1.val.1 ≠ i.1.val.2
  good₁ : ¬ i.1.val.1 ∣ s^2*Q*h
  good₂ : ¬ i.1.val.2 ∣ s^2*Q*h
  cop₁ : IsCoprime i.1.val.1 i.2
  cop₂ : IsCoprime i.1.val.2 i.2
  lift : IsCoprime (s^2*Q) i.2
  target : IsCoprime (s^2*Q*i.2) h

set_option maxHeartbeats 4000000 in
def compactTriples (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (CompactTriple Δ.val r) :=
  letI := compactRayAxisFintype Δ.val r
  ((univ : Finset (RayAxis Δ.val r)) ×ˢ
    ((univ : Finset (MonicDegK K l)).image Subtype.val)).filter (CompactTripleGood s Q h l Δ)

set_option maxHeartbeats 4000000 in
theorem compactTriples_mem {Δ : degreeLT K r} {i : CompactTriple Δ.val r} :
    i ∈ compactTriples s Q h l Δ ↔ CompactTripleGood s Q h l Δ i := by
  let := compactRayAxisFintype Δ.val r
  unfold compactTriples
  rw [mem_filter]
  refine and_iff_right_of_imp (fun hi => ?_)
  exact mem_product.mpr ⟨mem_univ _,
    mem_image.mpr ⟨⟨i.2,hi.monic.monic,hi.monic.natDegree_eq⟩,mem_univ _,rfl⟩⟩

set_option maxHeartbeats 4000000 in
def compactAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (CompactAxisLabel Δ.val r) :=
  ((compactTriples s Q h l Δ) ×ˢ (univ : Finset (degreeLT K (r-1)))).map
    (Equiv.prodAssoc _ _ _).toEmbedding

set_option maxHeartbeats 4000000 in
theorem compactAllLabels_mem {Δ : degreeLT K r} {i : CompactAxisLabel Δ.val r} :
    i ∈ compactAllLabels s Q h l Δ ↔ (i.1,i.2.1) ∈ compactTriples s Q h l Δ := by
  rw [compactAllLabels,mem_map]
  constructor
  · rintro ⟨⟨j,b⟩,hj,rfl⟩
    exact (mem_product.mp hj).1
  · intro hi
    exact ⟨((i.1,i.2.1),i.2.2),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

set_option maxHeartbeats 4000000 in
theorem compact_retained_iff_small {Δ : degreeLT K r} {row : CompactAxisRows K r k m}
    {i : CompactAxisLabel Δ.val r} :
    i ∈ compactRetained s Q h l row Δ ↔ i ∈ compactAllLabels s Q h l Δ ∧
      4 * (compactAxisGcd s Q h row Δ i).natDegree ≤ m := by
  rw [compactRetained_mem,compactAllLabels_mem,compactTriples_mem]
  constructor
  · rintro ⟨hm,hi⟩
    exact ⟨⟨hm,hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,hi.lift,
      hi.target⟩,hi.small⟩
  · rintro ⟨hi,hg⟩
    exact ⟨hi.monic,⟨hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,
      hi.lift,hi.target,hg⟩⟩

set_option maxHeartbeats 4000000 in
theorem compact_triples_card (s Q h : K[X]) (l r : ℕ) :
    (∑ Δ : degreeLT K r, (compactTriples s Q h l Δ).card) ≤ (Iq K r)^2 * qK K^l := by
  let P := monicIrredFinsetK K r
  let V := (univ : Finset (MonicDegK K l)).image Subtype.val
  let S := (univ : Finset (degreeLT K r)).sigma (compactTriples s Q h l)
  let T := (P ×ˢ P) ×ˢ V
  let f : (Σ Δ : degreeLT K r, CompactTriple Δ.val r) → (K[X] × K[X]) × K[X] :=
    fun p => (p.2.1.val,p.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨Δ,i⟩ ⟨Δ',i'⟩ he
    have hx : i.1.val = i'.1.val := (Prod.mk.inj he).1
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← i.1.property.2.2.2, ← i'.1.property.2.2.2, hx]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext hx) (Prod.mk.inj he).2)
  have hmap : Set.MapsTo f S T := by
    rintro ⟨Δ,i⟩ hi
    have hmem : i ∈ compactTriples s Q h l Δ := (mem_sigma.mp hi).2
    have hi' := compactTriples_mem.mp hmem
    obtain ⟨hπ,hπ',hτ,_⟩ := i.1.property
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hπ.monic,hπ.natDegree_eq,hπ'⟩,
        mem_monicIrredFinsetK.mpr ⟨hτ.monic,hτ.natDegree_eq,hi'.prime⟩⟩,
      mem_image.mpr ⟨⟨i.2,hi'.monic.monic,hi'.monic.natDegree_eq⟩,mem_univ _,rfl⟩⟩
  have hcard : S.card = ∑ Δ : degreeLT K r, (compactTriples s Q h l Δ).card := by
    unfold S
    rw [card_sigma]
  rw [← hcard]
  refine (card_le_card_of_injOn f hmap hinj.injOn).trans_eq ?_
  unfold T V
  rw [card_product,card_product,card_image_of_injective _ Subtype.val_injective,
    card_univ,card_monicDegK,sq]
  rfl

set_option maxHeartbeats 4000000 in
theorem compact_sum_all_labels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactAxisLabel Δ.val r → ℝ) :
    (∑ i ∈ compactAllLabels s Q h l Δ, f i) =
      ∑ b ∈ compactTriples s Q h l Δ, ∑ j : degreeLT K (r-1), f (b.1,b.2,j) := by
  rw [compactAllLabels,sum_map,sum_product]
  rfl

set_option maxHeartbeats 4000000 in
def compactRawRow (ρ : Fin J → ℕ) (D s Q c : K[X])
    (row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (i : degreeLT K (r-1)) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ D (s*Q*(row (i,z)).val+c)) /
    (qK K : ℂ)^m - compactWitnessDensity ρ D

set_option maxHeartbeats 4000000 in
private theorem compactAxis_sq (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

set_option maxHeartbeats 4000000 in
def compactRestoreBudget (q J B r v : ℕ) : ℝ :=
  2 * ((B:ℝ)^(2*J) * r / (q:ℝ)^v) + 2 * ((J:ℝ) * r / (q:ℝ)^v)^2

set_option maxHeartbeats 4000000 in
theorem compact_axis_delta_row {Δ c : K[X]} {L : ℕ}
    (row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hΔ : Δ ≠ 0) (hd : Δ.natDegree ≤ r) (hk : k = r-1 + m)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L/ρ i ≤ B) :
    (∑ i, ‖compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i‖^2)
      ≤ (qK K:ℝ)^(r-1) * compactRestoreBudget (qK K) J B r v := by
  let f (U : MonicDegK K k) := axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
    axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)
  let X (i : degreeLT K (r-1)) :=
    (∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m
  let p : ℂ := (compactWitnessDensity ρ (s^2*Q) : ℂ) - compactWitnessDensity ρ (s*Q*Δ)
  have hq := qK_cast_pos (K:=K)
  have hdp : (Δ.natDegree : ℝ) ≤ r := by exact_mod_cast hd
  have hp : ‖p‖ ≤ (J:ℝ)*r/(qK K:ℝ)^v := by
    unfold p
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (compact_axis_delta_density s Q
      (fun i => ⟨(hρ i).1,(hρ i).2.1⟩) hΔ).trans ?_
    gcongr
  have hX : (∑ i, ‖X i‖^2) ≤
      (qK K : ℝ)^(r-1) * ((B:ℝ)^(2*J) * r / (qK K:ℝ)^v) := by
    refine (compact_axis_row_jensen row f).trans
      ((div_le_div_of_nonneg_right (compact_axis_delta_second_restricted hρ hΔ hU hB)
          (by positivity)).trans ?_)
    rw [hk,pow_add,div_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (qK K:ℝ)^(r-1)*(qK K:ℝ)^m*(B:ℝ)^(2*J)*r := by gcongr
      _ = _ := by field_simp
  have hpt (i) :
      ‖compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i‖^2 ≤
        2*‖X i‖^2 + 2*((J:ℝ)*r/(qK K:ℝ)^v)^2 := by
    have he : compactRawRow ρ (s^2*Q) s Q c row i - compactRawRow ρ (s*Q*Δ) s Q c row i =
        X i - p := by
      unfold X p f compactRawRow
      rw [sum_sub_distrib,sub_div]
      ring
    rw [he]
    exact (compactAxis_sq _ _).trans (by gcongr)
  refine (sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  unfold compactRestoreBudget
  linarith

set_option maxHeartbeats 4000000 in
theorem compact_all_labels_bound
    (f : ∀ Δ : degreeLT K r, CompactAxisLabel Δ.val r → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hrow : ∀ Δ, ∀ b ∈ compactTriples s Q h l Δ,
      (∑ i : degreeLT K (r-1), f Δ (b.1,b.2,i)) ≤ (qK K:ℝ)^(r-1)*E) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, f Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * E := by
  have hc : (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^l := by exact_mod_cast compact_triples_card s Q h l r
  calc
    _ ≤ ∑ Δ : degreeLT K r, ∑ _b ∈ compactTriples s Q h l Δ, (qK K:ℝ)^(r-1) * E := by
      refine sum_le_sum (fun Δ _ => ?_)
      rw [compact_sum_all_labels]
      exact sum_le_sum (hrow Δ)
    _ = (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) *
        ((qK K:ℝ)^(r-1)*E) := by simp only [sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
def compactOriginalError (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℂ :=
  compactRawRow ρ (s^2*Q) s Q
    (Part32a.axisD (i.1.val.1 * Q) (compactAxisLift (s^2*Q) h i.2.1).2)
    (row Δ i.1) i.2.2

set_option maxHeartbeats 4000000 in
private theorem compact_triple_conductor {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (U : MonicDegK K k) :
    IsMonicOfDegree (s*Q*U.val +
      Part32a.axisD (b.1.val.1 * Q) (compactAxisLift (s^2*Q) h b.2).2)
        (s.natDegree + Q.natDegree + k) := by
  have hi := compactTriples_mem.mp hb
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hi.monic hi.lift hh).2.2
  rw [(hs.pow 2).natDegree_mul hQ, natDegree_pow] at he
  exact compact_axis_conductor_degree hs hQ b.1.property.1 U hk he

set_option maxHeartbeats 4000000 in
theorem compact_restore_delta_total (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
      ‖compactOriginalError s Q h row ρ Δ i - compactCenteredError s Q h row ρ Δ i‖^2) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l *
        compactRestoreBudget (qK K) J B r v := by
  refine compact_all_labels_bound _ (by unfold compactRestoreBudget; positivity) ?_
  intro Δ i hi
  have hn := (compactTriples_mem.mp hi).nonzero
  have hU := compact_triple_conductor hi hs hQ hh hk
  have H := compact_axis_delta_row (s := s) (Q := Q)
    (c := Part32a.axisD (i.1.val.1 * Q) (compactAxisLift (s^2*Q) h i.2).2)
    (row Δ i.1) hρ hn (natDegree_lt_of_mem_degreeLTK Δ.property hn).le hkm hU hB
  simpa only [compactOriginalError, compactCenteredError, compactRawRow, longConductor] using H

set_option maxHeartbeats 4000000 in
private theorem compact_shift_budget {W p E x y e : ℝ}
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hx : x ≤ 2*y+2*e) (he : e ≤ W*E) :
    x/(W*p^2) ≤ 2*(y/(W*p^2)) + 2*E/p^2 := by
  by_cases hw : W = 0
  · rw [hw,zero_mul,div_zero,div_zero,mul_zero,zero_add]
    positivity
  refine (div_le_div_of_nonneg_right (hx.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he zero_le_two) _)) (by positivity)).trans_eq ?_
  rw [add_div, ← mul_div_assoc, div_mul_eq_div_div (2*(W*E)), mul_left_comm 2 W,
    mul_div_cancel_left₀ _ hw]

set_option maxHeartbeats 4000000 in
theorem compact_restore_delta (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
      ‖compactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      2*compactRestoreBudget (qK K) J B r v / p^2 := by
  intro p W
  refine compact_shift_budget (by unfold W; positivity) (by unfold compactRestoreBudget; positivity)
    ?_ (compact_restore_delta_total row hs hQ hh hk hkm hρ hB)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun Δ _ => ?_
  have hsub : compactRetained s Q h l row Δ ⊆ compactAllLabels s Q h l Δ :=
    fun _ hi => (compact_retained_iff_small.mp hi).1
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) zero_le_two) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := compactOriginalError s Q h row ρ Δ i
  let y := compactCenteredError s Q h row ρ Δ i
  have hxy := compactAxis_sq y (y-x)
  rw [sub_sub_cancel,norm_sub_rev y] at hxy
  exact hxy

set_option maxHeartbeats 4000000 in
def compactBadMass (s Q h : K[X]) (row : CompactAxisRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : CompactAxisLabel Δ.val r) : ℝ :=
  if m < 4 * (compactAxisGcd s Q h row Δ i).natDegree then
    ‖compactOriginalError s Q h row ρ Δ i‖^2 else 0

set_option maxHeartbeats 4000000 in
theorem compact_original_cap {Δ : degreeLT K r} {i : CompactTriple Δ.val r}
    (hi : i ∈ compactTriples s Q h l Δ)
    (row : CompactAxisRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ j, 0 < ρ j)
    (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    (j : degreeLT K (r-1)) :
    ‖compactOriginalError s Q h row ρ Δ (i.1,i.2,j)‖ ≤ (B:ℝ)^J+1 := by
  unfold compactOriginalError compactRawRow
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) _)]
    refine (norm_sum_le _ _).trans ?_
    have hu := compact_triple_conductor hi hs hQ hh hk
    refine (sum_le_sum (s := univ) (fun z _ =>
      compact_axis_divisor_mass (hu (row Δ i.1 (j,z))) hρ hB (s^2*Q))).trans ?_
    rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold compactWitnessDensity; positivity)]
    exact compact_axis_density_le_one ρ _

set_option maxHeartbeats 4000000 in
theorem compact_restore_gcd_total (row : CompactAxisRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hb : 8*s.natDegree ≤ m) (hk' : m/8 ≤ k)
    (hρ : ∀ j, 0 < ρ j) (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, compactBadMass s Q h row ρ Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * (E*((B:ℝ)^J+1)^2) := by
  refine compact_all_labels_bound _ (by positivity) ?_
  intro Δ i hi
  have htr := compactTriples_mem.mp hi
  have hn := htr.nonzero
  have hπ : IsCoprime Q i.1.val.1 :=
    (i.1.property.2.1.coprime_iff_not_dvd.mpr htr.good₁).of_mul_right_left.of_mul_right_right.symm
  have hcount := compact_axis_gcd_bad_labels row i.1 (hrow Δ hn i.1) hs hQ hn hb hk'
    htr.monic.monic htr.lift hsq hπ hc
  let T := (univ : Finset (degreeLT K (r-1))).filter fun j =>
    m < 4 * (compactAxisGcd s Q h row Δ (i.1,i.2,j)).natDegree
  have hcard : (T.card:ℝ) ≤ (qK K:ℝ)^(r-1) * E := by
    have hcount' : (T.card:ℝ) * (qK K:ℝ)^(m/8) ≤
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card:ℝ) * (qK K:ℝ)^(r-1) := by
      exact_mod_cast hcount
    apply le_of_mul_le_mul_right _ (pow_pos (qK_cast_pos (K:=K)) (m/8))
    exact (hcount'.trans (mul_le_mul_of_nonneg_right (hτ Δ hn) (by positivity))).trans_eq
      (by ring)
  unfold compactBadMass
  rw [← sum_filter]
  refine (sum_le_sum (s := T) (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (compact_original_cap hi row hs hQ hh hk hρ hB j) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem compact_original_split (s Q h : K[X]) (l : ℕ)
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ) (Δ : degreeLT K r) :
    (∑ i ∈ compactAllLabels s Q h l Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) =
      (∑ i ∈ compactRetained s Q h l row Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) +
      ∑ i ∈ compactAllLabels s Q h l Δ, compactBadMass s Q h row ρ Δ i := by
  have he : compactRetained s Q h l row Δ = (compactAllLabels s Q h l Δ).filter
      (fun i => 4 * (compactAxisGcd s Q h row Δ i).natDegree ≤ m) := by
    ext i
    rw [compact_retained_iff_small,mem_filter]
  rw [he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold compactBadMass
  by_cases hsmall : 4*(compactAxisGcd s Q h row Δ i).natDegree ≤ m
  · rw [ite_eq_left hsmall,ite_eq_right (not_lt.mpr hsmall),add_zero]
  · rw [ite_eq_right hsmall,ite_eq_left (lt_of_not_ge hsmall),zero_add]

set_option maxHeartbeats 4000000 in
private theorem compact_cost_drop {W E x p : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hx : x ≤ W*E) : x/(W*p^2) ≤ E/p^2 := by
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  by_cases hw : W = 0
  · rw [hw,zero_mul,zero_div]
    positivity
  rw [mul_div_mul_left _ _ hw]

set_option maxHeartbeats 4000000 in
theorem compact_restore_all (row : CompactAxisRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hb : 8*s.natDegree ≤ m) (hkm : k = r-1 + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
      ‖compactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ compactRetained s Q h l row Δ,
        ‖compactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      (2*compactRestoreBudget (qK K) J B r v + E*((B:ℝ)^J+1)^2)/p^2 := by
  intro p W
  simp_rw [compact_original_split s Q h l row ρ]
  rw [sum_add_distrib,add_div, add_div _ (E*_ ^2),← add_assoc]
  exact add_le_add (compact_restore_delta row hs hQ hh hk hkm hρ hB)
    (compact_cost_drop (by unfold W; positivity) (by positivity)
      (compact_restore_gcd_total row hrow hs hQ hsq hc hh hk hb (by omega)
        (fun i => (hρ i).1) hB hE hτ))

set_option maxHeartbeats 4000000 in
theorem compact_gcd_decay (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n r m z : ℕ}, 9*n ≤ J*z → 16 ≤ z → z ≤ m →
      ∀ s : K[X], s.Monic → s.natDegree+r ≤ n →
      ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤
          C₀^2 / (qK K:ℝ)^(z/32) * (qK K:ℝ)^(m/8) := by
  obtain ⟨C₀,hpos,hτ⟩ := compact_axis_tau_decay K (show 0 < J*3 by omega)
  refine ⟨C₀,hpos,?_⟩
  intro n r m z hJn hz hm s hs hsn Δ hΔ
  let T := s*Δ.val
  let u := C T.leadingCoeff⁻¹
  let R := T*u
  have hT : T ≠ 0 := mul_ne_zero hs.ne_zero hΔ
  have hR : R.Monic := monic_mul_leadingCoeff_inv hT
  have hu : IsUnit u := (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hT))).map C
  have he : Part36b1b.monicDivisorsK T = Part36b1b.monicDivisorsK R := by
    ext f
    rw [Part36b1b.mem_monicDivisorsK hT, Part36b1b.mem_monicDivisorsK hR.ne_zero]
    exact and_congr_right fun _ => hu.dvd_mul_right.symm
  have hdeg : R.natDegree ≤ n := by
    have hd := natDegree_lt_of_mem_degreeLTK Δ.property hΔ
    unfold R u T
    rw [natDegree_mul hT hu.ne_zero, natDegree_C, natDegree_mul hs.ne_zero hΔ]
    omega
  have hJn' : 9*n ≤ J*3*(z/2) := by
    rw [Nat.mul_assoc]
    exact hJn.trans (Nat.mul_le_mul_left J (by omega))
  have hval := hτ R n (z/2) (m/8) hR hdeg hJn' (by omega)
  rw [Nat.div_div_eq_div_mul,show 2*16 = (32:ℕ) by decide] at hval
  rw [he]
  have hq := qK_cast_pos (K := K)
  refine le_trans ?_ ((div_le_iff₀ (pow_pos hq _)).mp hval)
  exact_mod_cast (show (Part36b1b.monicDivisorsK R).card ≤
      (Part36b1b.monicDivisorsK R).card^2 by nlinarith)

set_option maxHeartbeats 4000000 in
private theorem compact_poly_budget {n q z A : ℕ} {p C₀ : ℝ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hJn : J ≤ n) (hr : r ≤ n)
    (hp : 1 ≤ p * (n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+4+A) ≤ (q:ℝ)^v) (hz : v ≤ z/32) :
    (2 * compactRestoreBudget q J n r v + (C₀^2 / (q:ℝ)^(z/32))*((n:ℝ)^J+1)^2) / p^2 ≤
      (8+4*C₀^2) / (n:ℝ)^A := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnr : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hnj : (J:ℝ) ≤ n := by exact_mod_cast hJn
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqv : 1 ≤ (q:ℝ)^v := one_le_pow₀ hq'
  have hQ : 0 < (q:ℝ)^v := zero_lt_one.trans_le hqv
  have hnormal : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have hD : compactRestoreBudget q J n r v ≤ 4*((n:ℝ)^(2*J+4) / (q:ℝ)^v) := by
    have h₁ : (n:ℝ)^(2*J)*r/(q:ℝ)^v ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hnr.trans (le_self_pow₀ hn' (by decide : (4:ℕ) ≠ 0))) (by positivity)) hQ.le
    have h₂ : ((J:ℝ)*r/(q:ℝ)^v)^2 ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [div_pow]
      have hle : ((J:ℝ)*r)^2 ≤ (n:ℝ)^4 := by
        calc
          _ ≤ ((n:ℝ)*n)^2 := by gcongr
          _ = (n:ℝ)^4 := by ring
      exact div_le_div₀ (by positivity) (hle.trans (pow_le_pow_right₀ hn' (by omega)))
        hQ (le_self_pow₀ hqv (by decide : (2:ℕ) ≠ 0))
    unfold compactRestoreBudget
    linarith
  have hC : C₀^2/(q:ℝ)^(z/32)*((n:ℝ)^J+1)^2 ≤
      4*C₀^2*((n:ℝ)^(2*J+4)/(q:ℝ)^v) := by
    have h1 : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n := J) hn']
    have h2 : (n:ℝ)^(J*2) ≤ (n:ℝ)^(2*J+4) := pow_le_pow_right₀ hn' (by omega)
    calc
      _ ≤ C₀^2/(q:ℝ)^v*(2*(n:ℝ)^J)^2 := by
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hQ
          (pow_le_pow_right₀ hq' hz)) (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
          (by positivity)
      _ = 4*C₀^2*((n:ℝ)^(J*2)/(q:ℝ)^v) := by rw [pow_mul]; ring
      _ ≤ _ := by gcongr
  have hf : (n:ℝ)^(2*J+4) / (q:ℝ)^v * ((n:ℝ)^(2*J))^2 ≤ 1/(n:ℝ)^A := by
    have hpn := zero_lt_one.trans_le hn'
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hQ (pow_pos hpn _),one_mul,← pow_mul,← pow_add,
      ← pow_add,show 2*J+4+2*J*2+A = 6*J+4+A by omega]
    exact hpow
  rw [div_eq_mul_one_div _ (p^2),show 1/p^2 = (1/p)^2 by rw [div_pow,one_pow]]
  have hE : 0 ≤ compactRestoreBudget q J n r v := by unfold compactRestoreBudget; positivity
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hD zero_le_two) hC)
    (pow_le_pow_left₀ (by positivity) hnormal 2) (sq_nonneg _) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 8+4*C₀^2 by positivity)).trans_eq ?_)
  · ring
  · ring

set_option maxHeartbeats 4000000 in
private theorem compact_restore_numeric {q z n A : ℕ} (hq : 2 ≤ q) (hJ : 0 < J)
    (hn : (J*(2*J+32)*(6*J+4+A)+6)^2 ≤ n) (hJn : 9*n ≤ J*z) :
    ∃ v : ℕ, v ≤ z/32 ∧ 2*(J*v) ≤ z ∧ 4*n ≤ q^v ∧ n^(6*J+4+A) ≤ q^v := by
  let u := n.sqrt
  let v := u*(6*J+4+A)
  have hl : J*(2*J+32)*(6*J+4+A)+6 ≤ u := Nat.le_sqrt'.mpr hn
  have hb : (2*J+32)*v ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    have he : J*((2*J+32)*v) = u*(J*(2*J+32)*(6*J+4+A)) := by unfold v; ring
    rw [he]
    exact (Nat.mul_le_mul_left u (show J*(2*J+32)*(6*J+4+A) ≤ u by omega)).trans
      ((Nat.sqrt_le n).trans (by omega))
  rw [Nat.add_mul, Nat.mul_assoc] at hb
  have hsq (t : ℕ) (ht : 6 ≤ t) : (t+1)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hu : n ≤ q^u :=
    (show n ≤ (u+1)^2 by simpa [u,sq] using (Nat.lt_succ_sqrt n).le).trans
      ((hsq u (by omega)).trans (Nat.pow_le_pow_left hq _))
  have hp : n^(6*J+4+A) ≤ q^v := by
    unfold v
    rw [pow_mul]
    exact Nat.pow_le_pow_left hu _
  have hn₀ : 4 ≤ n := by have : u ≤ n := Nat.sqrt_le_self n; omega
  refine ⟨v,by omega,by omega, ?_,hp⟩
  exact (Nat.mul_le_mul_right n hn₀).trans
    ((sq n).symm.le.trans ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6*J+4+A by omega)).trans hp))

set_option maxHeartbeats 4000000 in
theorem compact_axis_good_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d → 8*s.natDegree ≤ z →
    ∃ row : CompactAxisRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K (n-d-l)),
          ∀ b i x y, Part32a.axisD b.val.1 (E b (i,x,y)).val = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^(r-1) * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := compact_axis_centered_uniform H hJ
  obtain ⟨C₀,hC₀,hτ⟩ := compact_gcd_decay K hJ
  refine ⟨2*C₁+(8+4*C₀^2),by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨N + (J*(2*J+32)*(6*J+4+A)+6)^2 + (J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n (by omega) d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hrm₀,hbig,hJn,_,_,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ (by omega) hd hv
  obtain ⟨v₀,hv₁,hv₂,h4,hpow⟩ := compact_restore_numeric (A:=A) hq hJ (by omega) hJn
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  have hdegs := (longAxis_witnessDegrees_of_budget (J:=J) (t:=d+r+v) (m:=m) (r:=r)
    hJ (by omega) (by omega) (by omega)).2.2.2
  let ρ := witnessDegree J (d+r+v)
  have hρ (i : Fin J) : 0 < ρ i ∧ v₀ ≤ ρ i ∧ ρ i ≤ k := by
    have he := hdegs i
    have hvlt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
       (hv₂.trans_lt ((show z ≤ d+r+v by omega).trans_lt he.2.1)))
    unfold ρ
    omega
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro s Q h hs hQ hsq hc hh hD hsmall
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD (by omega)
  refine ⟨row,hrow,?_⟩
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : h.degree < (((s^2*Q).natDegree+l+(n-d-l):ℕ) : WithBot ℕ) := by rwa [hdD,ha]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hτ' := hτ (r:=r) hJn (by omega) hm s hs (by omega)
  have hadj := compact_restore_all row (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hsq hc hhh hk
    (by omega) (by omega) hρ hB (E:=C₀^2/(qK K:ℝ)^(z/32)) (by positivity) hτ'
  have hnorm := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.2.trans (by omega),
      (show 4*(s^2*Q).natDegree ≤ 4*n by omega).trans (h4.trans
        (Nat.pow_le_pow_right (by omega) (hρ i).2.1))⟩)
  have hcost := compact_poly_budget (q:=qK K) (z:=z) (v:=v₀) (A:=A) (r:=r) (C₀:=C₀)
    hq (by omega) (by omega) (by omega) hnorm (by exact_mod_cast hpow) hv₁
  refine hadj.trans ((add_le_add (mul_le_mul_of_nonneg_left hmain zero_le_two) hcost).trans_eq ?_)
  ring

end
end SuperPolyChar2.Part63

end Part63CompactAxisCentered

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisCovariance. See entry for licenses and changes.
section Part63CompactAxisCovariance
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a
open scoped Classical
noncomputable section
noncomputable local instance localFinite48x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite48x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]
  {s Q D h M π τ : K[X]} {r l k m a J B : ℕ} {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
def compactShortSide (D h : K[X]) (l : ℕ) : Finset K[X] :=
  ((univ : Finset (MonicDegK K l)).image Subtype.val).filter
    (fun M => IsCoprime D M ∧ IsCoprime (D*M) h)

set_option maxHeartbeats 4000000 in
theorem compactShortSide_mem :
    M ∈ compactShortSide D h l ↔
      IsMonicOfDegree M l ∧ IsCoprime D M ∧ IsCoprime (D*M) h := by
  rw [compactShortSide, mem_filter]
  refine and_congr_left' ?_
  constructor
  · rintro hm
    obtain ⟨U,_,rfl⟩ := mem_image.mp hm
    exact ⟨U.property.2,U.property.1⟩
  · intro hm
    exact mem_image.mpr ⟨⟨M,hm.monic,hm.natDegree_eq⟩,mem_univ _,rfl⟩

set_option maxHeartbeats 4000000 in
theorem compactShortSide_card (D h : K[X]) (l : ℕ) :
    (compactShortSide D h l).card ≤ qK K^l := by
  unfold compactShortSide
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_univ,card_monicDegK]

set_option maxHeartbeats 4000000 in
def compactGoodAxes (D h M : K[X]) (r : ℕ) : Finset K[X] :=
  (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M

set_option maxHeartbeats 4000000 in
theorem compactGoodAxes_mem :
    π ∈ compactGoodAxes D h M r ↔
      IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*h ∧ IsCoprime π M := by
  rw [compactGoodAxes,mem_filter,mem_monicIrredFinsetK]
  constructor
  · rintro ⟨⟨hm,hd,hi⟩,hne⟩
    exact ⟨⟨hd,hm⟩,hi,(fun h₁ => hne (dvd_mul_of_dvd_left h₁ _)),
      hi.coprime_iff_not_dvd.mpr (fun h₂ => hne (dvd_mul_of_dvd_right h₂ _))⟩
  · rintro ⟨hm,hi,hne,hc⟩
    refine ⟨⟨hm.monic,hm.natDegree_eq,hi⟩,?_⟩
    intro hd
    exact (hi.prime.dvd_or_dvd hd).elim hne (hi.coprime_iff_not_dvd.mp hc)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
private theorem compact_axis_det_lt (hr : 0 < r)
    (hp : π.natDegree = r) (ht : τ.natDegree = r) :
    (axisDet π τ).natDegree < r := by
  rw [show axisDet π τ = split1K (π*τ) from (axisD_eq π τ).symm]
  by_cases hz : split1K (π*τ) = 0
  · rw [hz,natDegree_zero]; exact hr
  by_contra! hbig
  have hdeg := Polynomial.natDegree_mul_le (p := π) (q := τ)
  have hc : (split1K (π*τ)).coeff (split1K (π*τ)).natDegree = 0 := by
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rw [Polynomial.coeff_natDegree] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hc

set_option maxHeartbeats 4000000 in
theorem compact_axis_exchange (s Q h : K[X]) (l : ℕ) (hr : 0 < r)
    (f : K[X] → K[X] → K[X] → ℝ) :
    (∑ Δ : degreeLT K r, ∑ b ∈ compactTriples s Q h l Δ, f b.2 b.1.val.1 b.1.val.2) =
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
        ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, f M π τ := by
  let A := compactShortSide (s^2*Q) h l
  let G (M : K[X]) := compactGoodAxes (s^2*Q) h M r
  let T (M : K[X]) := (G M).sigma (fun π => (G M).erase π)
  have hc : (∑ i ∈ A.sigma T, f i.1 i.2.1 i.2.2) =
      ∑ M ∈ A, ∑ π ∈ G M, ∑ τ ∈ (G M).erase π, f M π τ := by
    rw [sum_sigma]
    exact sum_congr rfl fun _ _ => sum_sigma _ _ _
  rw [← hc, sum_sigma']
  apply sum_bij (fun x _ => ⟨x.2.2,⟨x.2.1.val.1,x.2.1.val.2⟩⟩)
  · rintro ⟨Δ,b⟩ hb
    have h' := compactTriples_mem.mp (show b ∈ compactTriples s Q h l Δ from (mem_sigma.mp hb).2)
    obtain ⟨hp,hi,ht,_⟩ := b.1.property
    exact mem_sigma.mpr ⟨compactShortSide_mem.mpr ⟨h'.monic,h'.lift,h'.target⟩,
      mem_sigma.mpr ⟨compactGoodAxes_mem.mpr ⟨hp,hi,h'.good₁,h'.cop₁⟩,
        mem_erase.mpr ⟨Ne.symm h'.distinct,compactGoodAxes_mem.mpr ⟨ht,h'.prime,h'.good₂,h'.cop₂⟩⟩⟩⟩
  · rintro ⟨Δ,b⟩ _ ⟨Δ',b'⟩ _ he
    have h₁ : b.2 = b'.2 := congrArg Sigma.fst he
    have h₂ : b.1.val = b'.1.val :=
      Prod.ext (congrArg (fun x => x.2.1) he) (congrArg (fun x => x.2.2) he)
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← b.1.property.2.2.2,← b'.1.property.2.2.2,h₂]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext h₂) h₁)
  · rintro ⟨M,π,τ⟩ hi
    obtain ⟨hM,hc,hh⟩ := compactShortSide_mem.mp (show M ∈ A from (mem_sigma.mp hi).1)
    have hi' : (⟨π,τ⟩ : Σ _ : K[X], K[X]) ∈ T M := (mem_sigma.mp hi).2
    obtain ⟨hp,hi₁,h₁,h₂⟩ := compactGoodAxes_mem.mp (show π ∈ G M from (mem_sigma.mp hi').1)
    obtain ⟨hne,ht⟩ := mem_erase.mp (show τ ∈ (G M).erase π from (mem_sigma.mp hi').2)
    obtain ⟨ht,hi₂,h₃,h₄⟩ := compactGoodAxes_mem.mp ht
    let Δ : degreeLT K r := ⟨axisDet π τ,mem_degreeLTK_of_natDegree_lt
      (compact_axis_det_lt hr hp.natDegree_eq ht.natDegree_eq)⟩
    have hn : Δ.val ≠ 0 :=
      axisDet_ne_zero_of_monic_irred_ne hp.monic hi₁ ht.monic hi₂ (Ne.symm hne)
    let b : RayAxis Δ.val r := ⟨(π,τ),hp,hi₁,ht,rfl⟩
    exact ⟨⟨Δ,b,M⟩,mem_sigma.mpr ⟨mem_univ _,compactTriples_mem.mpr
      ⟨hM,hn,hi₂,Ne.symm hne,h₁,h₃,h₂,h₄,hc,hh⟩⟩,rfl⟩
  · intros; rfl

set_option maxHeartbeats 4000000 in
private def compactReverse (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (b : CompactTriple Δ.val r) : CompactTriple Δ.val r :=
  if hi : b ∈ compactTriples s Q h l Δ then
    (⟨(b.1.val.2,b.1.val.1),b.1.property.2.2.1,(compactTriples_mem.mp hi).prime,
      b.1.property.1,(axisDet_symm _ _).trans b.1.property.2.2.2⟩,b.2)
  else b

set_option maxHeartbeats 4000000 in
private theorem compactReverse_spec {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    compactReverse s Q h l Δ b ∈ compactTriples s Q h l Δ ∧
      (compactReverse s Q h l Δ b).1.val = (b.1.val.2,b.1.val.1) ∧
      (compactReverse s Q h l Δ b).2 = b.2 := by
  have h' := compactTriples_mem.mp hb
  rw [compactReverse,dite_eq_left hb]
  exact ⟨compactTriples_mem.mpr ⟨h'.monic,h'.nonzero,b.1.property.2.1,
    h'.distinct.symm,h'.good₂,h'.good₁,h'.cop₂,h'.cop₁,h'.lift,h'.target⟩,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
private theorem compactReverse_sum (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactTriple Δ.val r → ℝ) :
    (∑ b ∈ compactTriples s Q h l Δ, f (compactReverse s Q h l Δ b)) =
    ∑ b ∈ compactTriples s Q h l Δ, f b := by
  have inv (b) (hb : b ∈ compactTriples s Q h l Δ) :
      compactReverse s Q h l Δ (compactReverse s Q h l Δ b) = b := by
    obtain ⟨hb',hx,hy⟩ := compactReverse_spec hb
    obtain ⟨_,hx',hy'⟩ := compactReverse_spec hb'
    exact Prod.ext (Subtype.ext (hx'.trans (by rw [hx]))) (hy'.trans hy)
  exact sum_bij' (fun b _ => compactReverse s Q h l Δ b)
    (fun b _ => compactReverse s Q h l Δ b)
    (fun _ hb => (compactReverse_spec hb).1) (fun _ hb => (compactReverse_spec hb).1)
    inv inv (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
def compactAxisValue (ρ : Fin J → ℕ) (s Q h M π U : K[X]) : ℂ :=
  axisDivisorCount ρ (s^2*Q) (longConductor π s Q (compactAxisLift (s^2*Q) h M).2 U)

set_option maxHeartbeats 4000000 in
def compactAxisCenteredValue (ρ : Fin J → ℕ) (s Q h M π U : K[X]) : ℂ :=
  compactAxisValue ρ s Q h M π U - compactWitnessDensity ρ (s^2*Q)

set_option maxHeartbeats 4000000 in
private theorem compact_center_transpose (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (Δ : degreeLT K r) (b : CompactTriple Δ.val r) (i : degreeLT K (r-1)) :
    (∑ z : degreeLT K m, compactAxisCenteredValue ρ s Q h b.2 b.1.val.1
        (row Δ b.1 (i,z)).val) / (qK K:ℂ)^m =
      compactOriginalError s Q h row ρ Δ (b.1,b.2,i) := by
  unfold compactAxisCenteredValue
  rw [sum_sub_distrib,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by
      exact_mod_cast (Fintype.card_pos (α := K)).ne'))]
  rfl

set_option maxHeartbeats 4000000 in
def compactOffDiag (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ) (M π τ : K[X]) : ℝ :=
  ∑ X : MonicDegK K a, (compactAxisCenteredValue ρ s Q h M π (axisD π X.val) *
    star (compactAxisCenteredValue ρ s Q h M τ (axisD τ X.val))).re

set_option maxHeartbeats 4000000 in
def compactRowCost (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (s Q h : K[X]) (Δ : degreeLT K r) (b : CompactTriple Δ.val r) : ℝ :=
  ∑ i : degreeLT K (r-1), ‖compactOriginalError s Q h row ρ Δ (b.1,b.2,i)‖^2

set_option maxHeartbeats 4000000 in
private theorem compact_offdiag_pair
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    2 * compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 ≤
      (qK K:ℝ)^(2*m) * (compactRowCost row ρ s Q h Δ b +
        compactRowCost row ρ s Q h Δ (compactReverse s Q h l Δ b)) := by
  have hs := compactTriples_mem.mp hb
  obtain ⟨_,hx,hy⟩ := compactReverse_spec hb
  obtain ⟨hp,hi,ht,hΔ⟩ := b.1.property
  let c := compactReverse s Q h l Δ b
  have hπ : c.1.val.1 = b.1.val.2 := congrArg Prod.fst hx
  have hbnd := compact_axis_pair_covariance hp ht hi.squarefree hs.prime.squarefree
    (hΔ.trans_ne hs.nonzero) hr hm hk
    (compactAxisCenteredValue ρ s Q h b.2 b.1.val.1)
    (compactAxisCenteredValue ρ s Q h b.2 b.1.val.2)
    (row Δ b.1) (row Δ c.1)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero b.1 i z)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero c.1 i z)
  refine hbnd.trans_eq (congrArg (fun x => (qK K:ℝ)^(2*m)*x) (congrArg₂ (·+·) ?_ ?_))
  · exact sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2)
      (compact_center_transpose row ρ Δ b i)
  · refine sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2) ?_
    refine Eq.trans ?_ (compact_center_transpose row ρ Δ c i)
    change c.2 = b.2 at hy
    rw [hπ,hy]

set_option maxHeartbeats 4000000 in
theorem compact_axis_exchange_cost
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    (∑ b ∈ compactTriples s Q h l Δ, compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2) ≤
      (qK K:ℝ)^(2*m) * ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2 := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_sum]
  refine (sum_le_sum (s:=compactTriples s Q h l Δ)
    (fun _ hb => compact_offdiag_pair row ρ hrow hr hm hk hb)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,compactReverse_sum,compact_sum_all_labels]
  unfold compactRowCost
  ring

set_option maxHeartbeats 4000000 in
theorem compact_axis_covariance
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (s Q h : K[X]) (l : ℕ) :
    (∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
      ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, compactOffDiag ρ s Q h a M π τ) ≤
      (qK K:ℝ)^(2*m) * ∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2 := by
  rw [← compact_axis_exchange s Q h l hr (compactOffDiag ρ s Q h a),mul_sum]
  exact sum_le_sum fun Δ _ => compact_axis_exchange_cost row ρ hrow hr hm hk s Q h l Δ

set_option maxHeartbeats 4000000 in
private theorem compact_raw_cap (s Q h M : K[X]) (ρ : Fin J → ℕ)
    (hs : s.Monic) (hQ : Q.Monic)
    (he : (compactAxisLift (s^2*Q) h M).2.degree <
      (((s^2*Q).natDegree+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (π : K[X]) (hπ : π ∈ monicIrredFinsetK K r) (X : MonicDegK K a) :
    ‖compactAxisValue ρ s Q h M π (axisD π X.val)‖ ≤ (B:ℝ)^J := by
  obtain ⟨hp,hd,_⟩ := mem_monicIrredFinsetK.mp hπ
  obtain ⟨hm,hk',_⟩ := axisD_monic_and_deg_of_odd_prod hp X.property.1 (M:=k)
    (by rw [hp.natDegree_mul X.property.1, hd, X.property.2,hk])
  rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
  have hu := compact_axis_conductor_degree hs hQ (show IsMonicOfDegree π r from ⟨hd,hp⟩)
    (⟨axisD π X.val,hm,hk'⟩ : MonicDegK K k) hk he
  exact compact_axis_divisor_mass hu hρ hB (s^2*Q)

set_option maxHeartbeats 4000000 in
private theorem compact_Iq_pos (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hr : 0 < r) : 0 < (Iq K r : ℝ) := by
  have hi := Iq_lower_bound (K := K) hr
  have hq : 0 < qK K ^ r := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K r = 0 => by
    rw [he, Nat.mul_zero, Nat.mul_zero] at hi; omega)

set_option maxHeartbeats 4000000 in
theorem compact_axis_weight_center (ρ : Fin J → ℕ) (s Q h M X : K[X]) (hr : 0 < r)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let D := s^2*Q
    let p := compactWitnessDensity ρ D
    let e := (compactAxisLift D h M).2
    ‖compactAxisWeight ρ r s Q h e X - 1‖^2 * ((Iq K r:ℝ)^2*p^2) =
      ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X+e)*h then 0 else compactAxisValue ρ s Q h M π (axisD π X)) -
          (p:ℂ))‖^2 := by
  intro D p e
  have hi := compact_Iq_pos K hr
  have hid : (Iq K r : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_ne_zero.mp hi.ne')
  have hp' : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hu : compactAxisWeight ρ r s Q h e X - 1 =
      (∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X+e)*h then 0 else compactAxisValue ρ s Q h M π (axisD π X)) -
          (p:ℂ))) / ((Iq K r:ℂ) * (p:ℂ)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
    change _ = _ - ((Iq K r:ℂ)*p)/((Iq K r:ℂ)*p)
    rw [div_self (mul_ne_zero hid hp'),compactAxisWeight_eq]
    unfold compactAxisValue
    simp_rw [longConductor_eq_axisD]
    rfl
  rw [hu,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,div_pow,mul_pow,div_mul_cancel₀ _ (by positivity)]

set_option maxHeartbeats 4000000 in
def compactWError (ρ : Fin J → ℕ) (s Q h : K[X]) (l a r : ℕ) : ℝ :=
  ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a,
    ‖compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X.val - 1‖^2

set_option maxHeartbeats 4000000 in
theorem compact_axis_w_raw
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a)/r
    compactWError ρ s Q h l a r * ((Iq K r:ℝ)^2*(compactWitnessDensity ρ (s^2*Q))^2) ≤
      (qK K:ℝ)^(2*m) * (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2) +
      (qK K:ℝ)^l * ((qK K:ℝ)^a * (Iq K r:ℝ) * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2) := by
  intro T
  let D := s^2*Q
  let Z := compactAxisValue ρ s Q h
  let I := (Iq K r:ℝ)
  let p := compactWitnessDensity ρ D
  let G (M : K[X]) := compactGoodAxes D h M r
  let U := (qK K:ℝ)^a * I * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2
  have hp' : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp]
    exact compact_axis_density_le_one ρ D
  have hrow' (M) (hM : M ∈ compactShortSide D h l) :
      (∑ X : MonicDegK K a,
        ‖compactAxisWeight ρ r s Q h (compactAxisLift D h M).2 X.val - 1‖^2) *
        (I^2*p^2) ≤
      (∑ π ∈ G M, ∑ τ ∈ (G M).erase π, compactOffDiag ρ s Q h a M π τ) + U := by
    obtain ⟨hM,hc,_⟩ := compactShortSide_mem.mp hM
    have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hc hh).2.2
    have hbnd := compact_axis_mask_second ((hs.pow 2).mul hQ) hM.monic hne he hr
      (fun π X => Z M π (axisD π X.val)) hp' (by positivity : 0 ≤ (B:ℝ)^J)
      (compact_raw_cap s Q h M ρ hs hQ he hk hρ hB)
    dsimp only at hbnd
    rw [hM.natDegree_eq] at hbnd
    rw [sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) hbnd
    exact compact_axis_weight_center ρ s Q h M X.val hr hp
  unfold compactWError
  rw [sum_mul]
  refine (sum_le_sum hrow').trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (compact_axis_covariance row ρ hrow hr hm hk s Q h l)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast compactShortSide_card D h l)
      (by unfold U I; positivity))

set_option maxHeartbeats 4000000 in
private theorem compact_w_divide {F I X Y p R L C E V : ℝ}
    (hf : 0 < F) (hi : 0 < I) (hR : 0 < R) (hl : 0 < L) (hp : 0 < p)
    (hX : X = F * R)
    (hx : V * (I^2*p^2) ≤ F*Y + L * (X*I*C*E)) :
    V / (X*L) ≤ Y/(I^2*R*L*p^2) + C*E/(I*p^2) := by
  subst X
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < I^2*p^2 by positivity)
  refine hx.trans_eq ?_
  field_simp

set_option maxHeartbeats 4000000 in
theorem compact_axis_w_finite
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a)/r
    let p := compactWitnessDensity ρ (s^2*Q)
    compactWError ρ s Q h l a r / ((qK K:ℝ)^a * (qK K:ℝ)^l) ≤
      (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) /
        ((Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * p^2) +
      (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) := by
  intro T p
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  exact compact_w_divide (pow_pos hq _) (compact_Iq_pos K hr)
    (pow_pos hq _) (pow_pos hq _) hp
    (show (qK K:ℝ)^a = (qK K:ℝ)^(2*m) * (qK K:ℝ)^(r-1) by
      rw [← pow_add,show 2*m+(r-1)=a by omega])
    (compact_axis_w_raw row ρ hrow hs hQ hne hh hr hm hk hρ hB hp)

set_option maxHeartbeats 4000000 in
private theorem compact_diag_decay {n A T : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r ≤ n) (hn : 4 ≤ n) (hT : T ≤ 3*n)
    (hp : 1 ≤ p*(n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r) :
    (1+4*(T:ℝ))*((n:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) ≤ 52/(n:ℝ)^A := by
  have hi := compact_Iq_pos K hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hT' : (T:ℝ) ≤ 3*n := by exact_mod_cast hT
  have h₁ : 1+4*(T:ℝ) ≤ 13*(n:ℝ) := by linarith only [hn',hT']
  have h₂ : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n:=J) hn']
  have h₃ : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have h₄ : (qK K:ℝ)^r / (Iq K r:ℝ) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hi]
    have hi₀ := Iq_lower_bound (K:=K) hr
    have hle : 2*r ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hrn
    rw [← Nat.mul_assoc] at hi₀
    exact_mod_cast hi₀.trans (Nat.mul_le_mul_right _ hle)
  rw [div_le_div_iff₀ (mul_pos hi (pow_pos hp' _)) (pow_pos hn0 _)]
  apply le_of_mul_le_mul_right _ (show 0 < (1/p)^2*((qK K:ℝ)^r / Iq K r) by positivity)
  calc
    _ ≤ 13*(n:ℝ)*(2*(n:ℝ)^J)^2 * (n:ℝ)^A *
        (((n:ℝ)^(2*J))^2*(n:ℝ)^2) := by gcongr
    _ = 52*(n:ℝ)^(6*J+3+A) := by
      rw [show 6*J+3+A = J*2+1+A+(2*J)*2+2 by omega, pow_add,pow_add,pow_add,
        pow_add,pow_mul,pow_mul]
      ring
    _ ≤ 52*(qK K:ℝ)^r := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by field_simp

set_option maxHeartbeats 4000000 in
theorem compact_axis_weight_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h → h ≠ 0 →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d →
      s.natDegree ≤ (Nat.clog 2 n)^2 →
    1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J) ∧
    compactWError ρ s Q h l (n-d-l) r / ((qK K:ℝ)^(n-d-l)*(qK K:ℝ)^l) ≤
      C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := compact_axis_good_uniform H hJ
  refine ⟨C₁+52,by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨max N (max (2^(10+J)) ((J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n hn₀ d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hroom,hbig,hJn,hu,hlog,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ hn₂ hd hv
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  obtain ⟨hmono,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget
    (J:=J) (t:=d+r+v) (m:=m) (r:=r) hJ (by omega) (by omega) (by omega)
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro ρ
  refine ⟨hmono,hsum,fun i => ⟨(hdeg i).1,(hdeg i).2.1,(hdeg i).2.2.2.1,(hdeg i).2.2.2.2.1⟩,?_⟩
  intro s Q h hs hQ hsq hc hne hh hD hsmall
  have hcut := compact_axis_square_cut (J:=J) hJ hn₁ hsmall (le_refl z)
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD hcut
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : h.degree < (((s^2*Q).natDegree+l+(n-d-l):ℕ) : WithBot ℕ) := by rwa [hdD,ha]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hρ (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*(s^2*Q).natDegree ≤ qK K ^ ρ i := by
    obtain ⟨hp,ht,_,hm',_⟩ := hdeg i
    have hsg := Nat.mul_le_mul_left n.sqrt (show J*2 ≤ 6*J+5+A by omega)
    rw [Nat.mul_comm J 2, Nat.mul_left_comm, Nat.mul_comm n.sqrt J] at hsg
    have hbig' : 2*n.sqrt ≤ ρ i := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_left_comm]
      unfold ρ
      omega
    refine ⟨hp,by unfold ρ; omega,?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hbig')
    rw [Nat.mul_comm 2, pow_mul]
    exact (Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : (s^2*Q).natDegree ≤ n)).trans
      ((sq n).symm.le.trans (Nat.pow_le_pow_left hu _))
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ hρ
  have hp' := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hadj := compact_axis_w_finite row ρ (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hne hhh
    (by omega) hrm hk (fun i => (hρ i).1) hB hp'
  have hcost : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r := by
    have hb := Nat.mul_le_mul_left n.sqrt (show 6*J+3+A ≤ 6*J+5+A by omega)
    exact_mod_cast ((Nat.pow_le_pow_left hu (6*J+3+A)).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (show n.sqrt*(6*J+3+A) ≤ r by omega)))
  have hdg : h.natDegree < n := by rwa [degree_eq_natDegree hne, Nat.cast_lt] at hh
  have ht : (2*(s^2*Q).natDegree+h.natDegree+l+(n-d-l))/r ≤ 3*n :=
    (Nat.div_le_self _ _).trans (by omega)
  exact ⟨hp,hadj.trans ((add_le_add hmain (compact_diag_decay (by omega) (by omega)
    (by omega) ht hp hcost)).trans_eq (add_div _ _ _).symm)⟩

end
end SuperPolyChar2.Part63

end Part63CompactAxisCovariance

-- Adapted for this bundle from SuperPolyChar2.Part63S94CompactDominance. See entry for licenses and changes.
section Part63S94CompactDominance
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

variable {K ι : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite48x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
theorem movingGatedBracket_linear_left (n : ℕ) (h : K[X]) (S : Finset ι)
    (w : ι → ℝ) (A : ι → K[X] → ℝ) (B : K[X] → ℝ) :
    movingGatedBracket n h (fun f => ∑ i ∈ S, w i * A i f) B =
      ∑ i ∈ S, w i * movingGatedBracket n h (A i) B := by
  unfold movingGatedBracket
  calc
    _ = ∑ f : MonicDegK K n, ∑ i ∈ S, w i *
        (if IsCoprime h f.val then A i f.val * B (f.val+h) else 0) := by
      apply sum_congr rfl
      intro f _
      by_cases hh : IsCoprime h f.val
      · simp only [hh, ite_true, sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      · simp [hh]
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

set_option maxHeartbeats 4000000 in
theorem movingGatedBracket_linear_right [CharP K 2] (n : ℕ) {h : K[X]}
    (hd : h.degree < n) (S : Finset ι) (w : ι → ℝ)
    (A : K[X] → ℝ) (B : ι → K[X] → ℝ) :
    movingGatedBracket n h A (fun f => ∑ i ∈ S, w i * B i f) =
      ∑ i ∈ S, w i * movingGatedBracket n h A (B i) := by
  rw [movingGatedBracket_comm hd A, movingGatedBracket_linear_left]
  apply sum_congr rfl
  intro i _
  rw [movingGatedBracket_comm hd (B i) A]

set_option maxHeartbeats 4000000 in
def moveCofactorCell (n : ℕ) (h : K[X]) (d e : ℕ) : ℝ :=
  movingGatedBracket n h (movingMuRow (n-d)) (movingMuRow (n-e))

set_option maxHeartbeats 4000000 in
theorem s94_cofactor_cells_expansion [CharP K 2] (n : ℕ) {h : K[X]}
    (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) =
      ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e := by
  unfold movingSmoothCofactor moveCofactorCell
  rw [movingGatedBracket_linear_left]
  apply sum_congr rfl
  intro d _
  rw [movingGatedBracket_linear_right n hd]
  simp only [mul_sum, mul_assoc]

set_option maxHeartbeats 4000000 in
theorem s94_smooth_cofactor_domination [CharP K 2] (x : ℝ) (n : ℕ) {h : K[X]}
    (hd : h.degree < n) :
    |movingGatedBracket n h (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| ≤
      ((n:ℝ)/2)^2 * ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), |moveCofactorCell n h d e| := by
  let w := s86SmoothDegreeWeight x n
  rw [s94_cofactor_cells_expansion n hd]
  change |∑ d ∈ range (n+1), ∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e| ≤ _
  calc
    _ ≤ ∑ d ∈ range (n+1), |∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), |w d * w e * moveCofactorCell n h d e| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), ((n:ℝ)/2)^2 * |moveCofactorCell n h d e| := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro e _
      have hd0 : 0 ≤ w d := s94_smooth_weight_nonneg x n d
      have he0 : 0 ≤ w e := s94_smooth_weight_nonneg x n e
      have hp : w d * w e ≤ ((n:ℝ)/2)^2 := by
        rw [pow_two]
        exact mul_le_mul (s94_smooth_weight_le_half x n d) (s94_smooth_weight_le_half x n e)
          he0 (by positivity)
      rw [abs_mul, abs_of_nonneg (mul_nonneg hd0 he0)]
      exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = _ := by simp only [mul_sum]

end
end SuperPolyChar2.Part63

end Part63S94CompactDominance

