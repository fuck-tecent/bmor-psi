import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series14
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series17
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series39
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField

-- Adapted for this bundle from SuperPolyChar2.Part63MovingMangoldt. See entry for licenses and changes.
section Part63MovingMangoldt
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def movingLambda (f : K[X]) : ℝ := mangoldt f

set_option maxHeartbeats 4000000 in
def movingDegreeWeight (n : ℕ) (a : K[X]) : ℝ :=
  (muK a : ℝ) * ((n:ℝ)-a.natDegree)

set_option maxHeartbeats 4000000 in
theorem moving_mangoldt_eq_mobius_degree {f : K[X]} (hf : f.Monic) :
    mangoldt f = Part53AdditiveVaughanArithmetic.convolution muK (fun b => (b.natDegree : ℤ)) f := by
  let O : K[X] → ℤ := fun _ => 1
  have he : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution muK O) mangoldt f = mangoldt f := by
    rw [← convolution_unit_left mangoldt hf]
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_congr rfl
    intro d hd
    have dm := ((mem_monicDivisorsK hf.ne_zero).mp hd).1
    exact congrArg (fun x : ℤ => x * mangoldt (f /ₘ d)) (convolution_mobius_one dm)
  rw [← he, convolution_assoc _ _ _ hf]
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,b,eq⟩ := (mem_monicDivisorsK hf.ne_zero).mp ha
  have bm := Monic.of_mul_monic_left am (eq ▸ hf)
  rw [eq,mul_divByMonic_cancel_left _ am]
  exact congrArg (fun x : ℤ => muK a * x)
    ((convolution_comm O mangoldt bm).trans (convolution_mangoldt_one bm))

set_option maxHeartbeats 4000000 in
def movingRow (n i : ℕ) (f : K[X]) : ℝ :=
  ∑ a ∈ monics K i, if a ∣ f then movingDegreeWeight n a else 0

set_option maxHeartbeats 4000000 in
theorem movingRow_sum (n m : ℕ) (f : K[X]) :
    (∑ i ∈ range (m+1), movingRow n i f) =
      ∑ a ∈ monicDegLeFinsetK K m, if a ∣ f then movingDegreeWeight n a else 0 := by
  have maps (a : K[X]) (ha : a ∈ monicDegLeFinsetK K m) :
      a.natDegree ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK K m).filter (fun a => a.natDegree=i) =
      monics K i := by
    ext a
    simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
    have := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,movingRow]

set_option maxHeartbeats 4000000 in
theorem movingLambda_rows {n : ℕ} {f : K[X]} (hf : f ∈ monics K n) :
    movingLambda f = ∑ i ∈ range (n+1), movingRow n i f := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  rw [movingLambda,moving_mangoldt_eq_mobius_degree fm,Part53AdditiveVaughanArithmetic.convolution,Int.cast_sum,movingRow_sum,← sum_filter]
  have e : (monicDegLeFinsetK K n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [fd]
  rw [e]
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,b,eq⟩ := (mem_monicDivisorsK fm.ne_zero).mp ha
  have bm := Monic.of_mul_monic_left am (eq ▸ fm)
  rw [eq,am.natDegree_mul bm] at fd
  have sum : (a.natDegree:ℝ)+b.natDegree=n := by exact_mod_cast fd
  rw [eq,mul_divByMonic_cancel_left _ am,movingDegreeWeight,Int.cast_mul,Int.cast_natCast,←sum]
  ring

set_option maxHeartbeats 4000000 in
def movingMuRow (i : ℕ) (f : K[X]) : ℝ :=
  ∑ a ∈ monics K i, if a ∣ f then (muK a : ℝ) else 0

set_option maxHeartbeats 4000000 in
theorem movingRow_eq_muRow (n i : ℕ) (f : K[X]) :
    movingRow n i f = ((n : ℝ) - i) * movingMuRow i f := by
  unfold movingRow movingMuRow
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have had := (mem_monic_layer.mp ha).2
  by_cases hd : a ∣ f
  · simp [hd, movingDegreeWeight, had, mul_comm]
  · simp [hd]

set_option maxHeartbeats 4000000 in
theorem movingMuRow_sum_eq {n : ℕ} {f : K[X]} (hf : f ∈ monics K n) :
    (∑ i ∈ range (n+1), movingMuRow i f) = ∑ a ∈ monicDivisorsK f, (muK a : ℝ) := by
  classical
  have hdeg := (mem_monic_layer.mp hf).2
  have hs : ∀ a ∈ monicDegLeFinsetK K n, a.natDegree ∈ range (n+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  have hfilter : (monicDegLeFinsetK K n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [hdeg]
  rw [← hfilter, sum_filter, ← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK K n).filter (fun a => a.natDegree = i) =
      monics K i := by
    ext a
    simp only [mem_filter, mem_monicDegLeFinsetK, mem_monic_layer]
    have hi' := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,movingMuRow]

set_option maxHeartbeats 4000000 in
theorem movingMuRow_sum_zero {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    (∑ i ∈ range (n+1), movingMuRow i f) = 0 := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  have hne : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at fd
    omega
  rw [movingMuRow_sum_eq hf, ← Int.cast_sum, Part47j.monic_divisor_mobius fm]
  simp [hne]

set_option maxHeartbeats 4000000 in
theorem moving_mangoldt_half_complement {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    movingLambda f =
      ∑ d ∈ range (n+1), halfWeight n d * (movingMuRow d f - movingMuRow (n-d) f) := by
  rw [sum_halfWeight_complement, movingLambda_rows hf]
  simp only [movingRow_eq_muRow]
  have h : (∑ i ∈ range (n+1), ((n : ℝ) / 2) * movingMuRow i f) = 0 := by
    rw [← mul_sum, movingMuRow_sum_zero hn hf, mul_zero]
  calc
    _ = ∑ i ∈ range (n+1), (((n : ℝ)/2 - i) * movingMuRow i f +
          ((n : ℝ)/2) * movingMuRow i f) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, h, add_zero]

set_option maxHeartbeats 4000000 in
def movingShortDivisor (n : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * movingMuRow d f

set_option maxHeartbeats 4000000 in
def movingShortCofactor (n : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * movingMuRow (n-d) f

set_option maxHeartbeats 4000000 in
theorem movingLambda_eq_short_sub {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    movingLambda f = movingShortDivisor n f - movingShortCofactor n f := by
  rw [moving_mangoldt_half_complement hn hf]
  simp only [movingShortDivisor, movingShortCofactor, mul_sub, sum_sub_distrib]

noncomputable local instance localFinite41x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def movingGatedBracket (n : ℕ) (h : K[X]) (A B : K[X] → ℝ) : ℝ :=
  ∑ F : MonicDegK K n, if IsCoprime h F.val then A F.val * B (F.val+h) else 0

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem movingGatedBracket_comm {n : ℕ} {h : K[X]} (hd : h.degree < n)
    (A B : K[X] → ℝ) :
    movingGatedBracket n h A B = movingGatedBracket n h B A :=
  gated_moving_bracket_comm hd A B

set_option maxHeartbeats 4000000 in
theorem movingGatedBracket_mangoldt_four {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) :
    movingGatedBracket n h movingLambda movingLambda =
      movingGatedBracket n h (movingShortDivisor n) (movingShortDivisor n) -
      movingGatedBracket n h (movingShortDivisor n) (movingShortCofactor n) -
      movingGatedBracket n h (movingShortCofactor n) (movingShortDivisor n) +
      movingGatedBracket n h (movingShortCofactor n) (movingShortCofactor n) := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hu : IsCoprime h f.val
  · have hf : f.val ∈ monics K n := mem_monic_layer.mpr f.property
    have hg : f.val+h ∈ monics K n :=
      mem_monic_layer.mpr ((monicMovingShift hd) f).property
    simp only [hu, ite_true, movingLambda_eq_short_sub hn hf, movingLambda_eq_short_sub hn hg]
    ring
  · simp [hu]

end
end SuperPolyChar2.Part63

end Part63MovingMangoldt

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3CRTExact. See entry for licenses and changes.
section Part63S94Ch3CRTExact
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite41x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
def Legal (h D E : K[X]) : Prop :=
  IsCoprime D h ∧ IsCoprime E h ∧ IsCoprime D E

set_option maxHeartbeats 4000000 in
def legalWeight (h D E : K[X]) : ℝ :=
  if Legal h D E then (muK D:ℝ)*(muK E:ℝ) else 0

set_option maxHeartbeats 4000000 in
def legalRows (h : K[X]) (i j : ℕ) (F : K[X]) : ℝ :=
  ∑ D∈ monics K i, ∑ E∈ monics K j,
    if D∣F ∧ E∣F+h then legalWeight h D E else 0

set_option maxHeartbeats 4000000 in
def pairMean (h : K[X]) (i j : ℕ) : ℝ :=
  (∑ D∈ monics K i, ∑ E∈ monics K j, legalWeight h D E)/(qK K:ℝ)^(i+j)

set_option maxHeartbeats 4000000 in
def shortMean (h : K[X]) (t : ℕ) : ℝ :=
  ∑ R∈ compactLowShortTags h t,(muK R:ℝ)/(qK K:ℝ)^R.natDegree

set_option maxHeartbeats 4000000 in
def fullMean (h : K[X]) : ℝ :=
  ∑ R∈ monicDivisorsK h,(muK R:ℝ)/(qK K:ℝ)^R.natDegree

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem legal_of_gate {h F D E : K[X]} (hc : IsCoprime h F) (dF : D∣F) (eF : E∣F+h) :
    Legal h D E := by
  have dH : IsCoprime D h := (hc.of_isCoprime_of_dvd_right dF).symm
  have eH : IsCoprime E h := ((shift_unit_self.mpr hc).of_isCoprime_of_dvd_right eF).symm
  have gh : gcd D E ∣ h := by
    simpa using dvd_sub ((gcd_dvd_right D E).trans eF) ((gcd_dvd_left D E).trans dF)
  have gd : IsCoprime (gcd D E) h := dH.of_isCoprime_of_dvd_left (gcd_dvd_left ..)
  exact ⟨dH,eH,(gcd_isUnit_iff ..).mp (gd.isUnit_of_dvd gh)⟩

set_option maxHeartbeats 4000000 in
theorem true_cell_eq_legal (n : ℕ) (h : K[X]) (i j : ℕ) :
    movingGatedBracket n h (movingMuRow i) (movingMuRow j) =
      ∑ F : MonicDegK K n, if IsCoprime h F.val then legalRows h i j F.val else 0 := by
  unfold movingGatedBracket
  apply sum_congr rfl
  intro F _
  by_cases hg : IsCoprime h F.val
  · simp only [hg,ite_true,movingMuRow,legalRows,sum_mul_sum]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro E _
    by_cases d : D∣F.val <;> by_cases e : E∣F.val+h
    · simp [d,e,legalWeight,legal_of_gate hg d e]
    · simp [d,e]
    · simp [d,e]
    · simp [d,e]
  · simp [hg]

set_option maxHeartbeats 4000000 in
private theorem short_pair_mass {n t i j : ℕ} (budget : i+j+t≤ n) {h D E R : K[X]}
    (h0 : h≠0) (hD : D∈ monics K i) (hE : E∈ monics K j) (hR : R∈ compactLowShortTags h t) :
    (∑ F : MonicDegK K n, (if R∣F.val then (muK R:ℝ) else 0) *
      (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) / (qK K:ℝ)^n =
      ((muK R:ℝ)/(qK K:ℝ)^R.natDegree) * (legalWeight h D E/(qK K:ℝ)^(i+j)) := by
  have q0 : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  by_cases H : Legal h D E
  · obtain ⟨dm,dd⟩ := mem_monic_layer.mp hD
    obtain ⟨em,ed⟩ := mem_monic_layer.mp hE
    obtain ⟨rS,tr⟩ := mem_filter.mp hR
    obtain ⟨rm,rd⟩ := (mem_monicDivisorsK h0).mp (mem_filter.mp rS).1
    have dr : IsCoprime D R := H.1.of_isCoprime_of_dvd_right rd
    have er : IsCoprime E R := H.2.1.of_isCoprime_of_dvd_right rd
    have de : IsCoprime (D*R) E := H.2.2.mul_left er.symm
    have degDR := dm.natDegree_mul rm
    have sumdeg : (D*R).natDegree+E.natDegree = (i+j)+R.natDegree := by omega
    have room : (D*R).natDegree+E.natDegree ≤ n := by omega
    have card := card_compactCRTLayer_coprime h (dm.mul rm) em de room
    have hs : (∑ F : MonicDegK K n, (if R∣F.val then (muK R:ℝ) else 0) *
      (if D∣F.val ∧ E∣F.val+h then legalWeight h D E else 0)) =
        ∑ _F∈ compactCRTLayer n (D*R) E h,(muK R:ℝ)*legalWeight h D E := by
      unfold compactCRTLayer
      rw [sum_filter]
      apply sum_congr rfl
      intro F _
      have T : D*R∣F.val ↔ D∣F.val ∧ R∣F.val :=
        ⟨fun f => ⟨(dvd_mul_right D R).trans f,(dvd_mul_left R D).trans f⟩,
          fun p => dr.mul_dvd p.1 p.2⟩
      rw [T]
      by_cases d : D∣F.val <;> by_cases r : R∣F.val <;> by_cases e : E∣F.val+h <;>
        simp [d,r,e]
    rw [hs,sum_const,nsmul_eq_mul,card,sumdeg,Nat.cast_pow]
    have hsum : n-(i+j+R.natDegree) + (i+j+R.natDegree) = n := by omega
    have eq : (qK K:ℝ)^n = (qK K:ℝ)^(n-(i+j+R.natDegree)) *
        ((qK K:ℝ)^(i+j) * (qK K:ℝ)^R.natDegree) := by
      rw [←pow_add,←pow_add,hsum]
    nth_rw 1 [eq]
    field_simp
  · simp [legalWeight, H]

set_option maxHeartbeats 4000000 in
theorem short_cell_exact {n t i j : ℕ} (budget : i+j+t≤ n) {h : K[X]} (h0 : h≠0) :
    (∑ F : MonicDegK K n, compactLowShortGate h t F.val * legalRows h i j F.val) /
      (qK K:ℝ)^n = shortMean h t * pairMean h i j := by
  unfold shortMean pairMean
  rw [sum_mul]
  simp only [compactLowShortGate,sum_mul,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro R hR
  simp only [legalRows,mul_sum,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  rw [sum_comm]
  apply sum_congr rfl
  intro E hE
  rw [←sum_div]
  exact short_pair_mass budget h0 hD hE hR

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3CRTExact

-- Adapted for this bundle from SuperPolyChar2.Part63S94Ch3CRTTail. See entry for licenses and changes.
section Part63S94Ch3CRTTail
namespace SuperPolyChar2.Part63.S94Ch3
open Polynomial Finset Part46f Part46h1 Part36b1b
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite41x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem qpos : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
set_option maxHeartbeats 4000000 in
private theorem qone : 1≤(qK K:ℝ) := by
  exact_mod_cast (Fintype.card_pos (α:=K))

set_option maxHeartbeats 4000000 in
private theorem monics_card (n : ℕ) :
    (monics K n).card = qK K^n := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem legalWeight_abs_le (h D E : K[X]) : |legalWeight h D E|≤1 := by
  unfold legalWeight
  by_cases c : Legal h D E
  · rw [ite_eq_left c,abs_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (by exact_mod_cast abs_muK_le_one D) (by exact_mod_cast abs_muK_le_one E)
      (abs_nonneg _) (by norm_num)
  · rw [ite_eq_right c,abs_zero]
    norm_num

set_option maxHeartbeats 4000000 in
theorem pairMean_abs_le_one (h : K[X]) (i j : ℕ) : |pairMean h i j|≤1 := by
  have z := pow_pos (qpos (K:=K)) (i+j)
  rw [pairMean,abs_div,abs_of_pos z]
  apply (div_le_iff₀ z).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ D∈ monics K i, |∑ E∈ monics K j,legalWeight h D E| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D∈ monics K i, ∑ E∈ monics K j,|legalWeight h D E| :=
      sum_le_sum (fun _ _=> abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D∈ monics K i, ∑ _E∈ monics K j,(1:ℝ) :=
      sum_le_sum (fun D _=> sum_le_sum (fun E _=> legalWeight_abs_le h D E))
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one,monics_card,Nat.cast_pow,pow_add]

set_option maxHeartbeats 4000000 in
theorem legalRows_tau (h : K[X]) (i j : ℕ) {F : K[X]} (hf : F≠0) (hg : F+h≠0) :
    |legalRows h i j F| ≤ ((monicDivisorsK F).card:ℝ)*(monicDivisorsK (F+h)).card := by
  let A := (monics K i).filter (fun D => D∣F)
  let B := (monics K j).filter (fun E => E∣F+h)
  have aS : A⊆ monicDivisorsK F := fun D dp =>
    (mem_monicDivisorsK hf).mpr ⟨(mem_monic_layer.mp (mem_filter.mp dp).1).1,(mem_filter.mp dp).2⟩
  have bS : B⊆ monicDivisorsK (F+h) := fun E ep =>
    (mem_monicDivisorsK hg).mpr ⟨(mem_monic_layer.mp (mem_filter.mp ep).1).1,(mem_filter.mp ep).2⟩
  have eq : legalRows h i j F = ∑ D∈ A, ∑ E∈ B,legalWeight h D E := by
    unfold legalRows A
    rw [sum_filter]
    apply sum_congr rfl
    intro D _
    by_cases d : D∣F
    · rw [ite_eq_left d]
      simp only [d,true_and,B,sum_filter]
    · simp [d]
  rw [eq]
  calc
    _ ≤ ∑ D∈ A, |∑ E∈ B, legalWeight h D E| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D∈ A,∑ E∈ B,|legalWeight h D E| := sum_le_sum (fun _ _=> abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _D∈ A,∑ _E∈ B,(1:ℝ) :=
      sum_le_sum (fun D _=> sum_le_sum (fun E _=> legalWeight_abs_le h D E))
    _ = (A.card:ℝ)*B.card := by simp only [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := mul_le_mul (by exact_mod_cast card_le_card aS) (by exact_mod_cast card_le_card bS)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
theorem ideal_long_gate (h : K[X]) (t : ℕ) :
    |shortMean h t-fullMean h| ≤ ((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let T := compactLowSquarefreeTags h
  let U := compactLowLongTags h t
  let W := fun R : K[X] => (muK R:ℝ)/(qK K:ℝ)^R.natDegree
  have q0 : 0<(qK K:ℝ) := qpos
  have q1 : 1≤(qK K:ℝ) := qone
  have full : fullMean h = ∑R∈ T,W R := by
    unfold fullMean T compactLowSquarefreeTags
    symm
    apply sum_subset (filter_subset ..)
    intro R hR hnot
    have n : ¬ Squarefree R := fun z => hnot (mem_filter.mpr ⟨hR,z⟩)
    simp [W,muK_of_not_squarefree n]
  have splitF : shortMean h t + (∑ R∈ U,W R) = fullMean h := by
    rw [full]
    unfold shortMean U
    have R : compactLowLongTags h t = T.filter (fun R => ¬ R.natDegree≤ t) := by
      simp only [compactLowLongTags,T,not_le]
    rw [R,compactLowShortTags]
    exact sum_filter_add_sum_filter_not T (fun R => R.natDegree≤ t) W
  have eq : shortMean h t-fullMean h = -(∑ R∈ U,W R) := by linarith only [splitF]
  rw [eq,abs_neg]
  have sub : U⊆ monicDivisorsK h := (filter_subset ..).trans (filter_subset ..)
  calc
    _ ≤ ∑ R∈ U,|W R| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _R∈ U,1/(qK K:ℝ)^t := by
      apply sum_le_sum
      intro R r
      have hl : t≤ R.natDegree := le_of_lt (mem_filter.mp r).2
      unfold W
      rw [abs_div,abs_of_pos (pow_pos q0 _)]
      have μ : |(muK R:ℝ)|≤1 := by exact_mod_cast abs_muK_le_one R
      exact (div_le_div_of_nonneg_right μ (by positivity)).trans
        (one_div_le_one_div_of_le (pow_pos q0 _) (pow_le_pow_right₀ q1 hl))
    _ = (U.card:ℝ)/(qK K:ℝ)^t := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

set_option maxHeartbeats 4000000 in
theorem actual_cell_compare {n i j t : ℕ} (hb : i+j+t≤ n) {h : K[X]} (h0 : h≠0)
    {B : ℝ} (b0 : 0≤ B) (WB : ∀ F : MonicDegK K n, |legalRows h i j F.val|≤ B) :
    |movingGatedBracket n h (movingMuRow i) (movingMuRow j)/(qK K:ℝ)^n -
      fullMean h * pairMean h i j| ≤ (B+1)*((monicDivisorsK h).card:ℝ)/(qK K:ℝ)^t := by
  let q : ℝ := qK K
  let p := pairMean h i j
  let a := movingGatedBracket n h (movingMuRow i) (movingMuRow j)/q^n
  let U := ((monicDivisorsK h).card:ℝ)/q^t
  let s := shortMean h t
  let f := fullMean h
  have hq : 0< q := qpos
  have A : |a-s*p|≤ B*U := by
    unfold a s p U
    rw [←short_cell_exact hb h0, ←sub_div,abs_div,abs_of_pos (pow_pos hq _),
      true_cell_eq_legal,←sum_sub_distrib]
    have rt := compactLow_weighted_gate_error (D:=(1:K[X])) (M:=(1:K[X])) (b:=0)
      h0 isCoprime_one_right isCoprime_one_left (show t≤ n by omega)
      (fun F : MonicDegK K n => legalRows h i j F.val) b0 WB
    simpa only [one_mul,add_zero] using rt.trans_eq (by ring)
  have I : |s*p-f*p|≤ U := by
    rw [←sub_mul,abs_mul]
    exact (mul_le_mul (ideal_long_gate h t) (pairMean_abs_le_one h i j)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  change |a-f*p|≤(B+1)*((monicDivisorsK h).card:ℝ)/q^t
  rw [show a-f*p = (a-s*p)+(s*p-f*p) by ring]
  exact ((abs_add_le _ _).trans (add_le_add A I)).trans_eq (by unfold U; ring)

end
end SuperPolyChar2.Part63.S94Ch3

end Part63S94Ch3CRTTail

-- Adapted for this bundle from SuperPolyChar2.Part53RayEuler. See entry for licenses and changes.
section Part53RayEuler
namespace SuperPolyChar2.Part53RayEuler
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RayPolynomial Part53RaySeries Part53HayesUnits
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance localFinite41x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


structure MonicWeight (K : Type*) [Field K] where
  value : ∀ (F : K[X]), F.Monic → ℂ
  one : value 1 monic_one = 1
  mul : ∀ {F G : K[X]} (hF : F.Monic) (hG : G.Monic),
    value (F*G) (hF.mul hG) = value F hF * value G hG

set_option maxHeartbeats 4000000 in
def MonicWeight.coeff (v : MonicWeight K) (n : ℕ) : ℂ :=
  ∑ F : MonicDegK K n, v.value F.1 F.2.1

set_option maxHeartbeats 4000000 in
def MonicWeight.trace (v : MonicWeight K) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d,
    (d : ℂ) * (if hp : P.Monic then v.value P hp else 0)^(n/d)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem value_pow (v : MonicWeight K) {P : K[X]} (hp : P.Monic) (e : ℕ) :
    v.value (P^e) (hp.pow e) = (v.value P hp)^e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {F : K[X] // F.Monic} => v.value z.1 z.2) (Subtype.ext (pow_succ P e) : (⟨P^(e+1),hp.pow (e+1)⟩ : {F : K[X] // F.Monic}) = ⟨P^e*P,(hp.pow e).mul hp⟩)
    rw [pow_succ (v.value P hp) e]
    refine h.trans ?_
    exact (v.mul (hp.pow e) hp).trans (by rw [ih])

set_option maxHeartbeats 4000000 in
private theorem divisor_sum (v : MonicWeight K) {b : K[X]} (hb : b.Monic)
    {j n : ℕ} (dj : b.natDegree=j) (hjn : j≤ n) :
    (∑ F : MonicDegK K n, if b ∣ F.1 then v.value F.1 F.2.1 else 0) =
      v.value b hb * v.coeff (n-j) := by
  classical
  let lift (a : MonicDegK K (n-j)) : MonicDegK K n :=
    ⟨b*a.1,hb.mul a.2.1,by rw [hb.natDegree_mul a.2.1,dj,a.2.2];omega⟩
  have inj : Function.Injective lift := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hb.ne_zero (congrArg Subtype.val h))
  have heq : univ.filter (fun F : MonicDegK K n => b ∣ F.1) = univ.image lift := by
    ext F
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨a,ha⟩
      have am := Monic.of_mul_monic_left hb (ha ▸ F.2.1)
      have deg := F.2.2
      rw [ha,hb.natDegree_mul am,dj] at deg
      exact ⟨⟨a,am,by omega⟩,Subtype.ext ha.symm⟩
    · rintro ⟨a,rfl⟩
      exact dvd_mul_right ..
  rw [← sum_filter,heq,sum_image inj.injOn,MonicWeight.coeff,mul_sum]
  exact sum_congr rfl fun a _ => v.mul hb a.2.1

set_option maxHeartbeats 4000000 in
theorem monicSum_recurrence (v : MonicWeight K) (n : ℕ) :
    (n:ℂ)*v.coeff n = ∑ j ∈ Icc 1 n, v.trace j * v.coeff (n-j) := by
  classical
  calc
    _ = ∑ F : MonicDegK K n, ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors,
        ∑ P ∈ monicIrredFinsetK K d, if P^(j/d) ∣ F.1 then (d:ℂ)*v.value F.1 F.2.1 else 0 := by
      rw [MonicWeight.coeff,mul_sum]
      apply sum_congr rfl
      intro F _
      have H := Part47i.prime_power_degree F.2.1
      rw [F.2.2] at H
      have HC := congrArg (Nat.cast : ℕ→ℂ) H
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] at HC
      rw [← HC]
      simp only [sum_mul,ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [MonicWeight.trace,sum_mul,sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_mul,sum_comm]
      apply sum_congr rfl
      intro P hP
      obtain ⟨hp,hdeg,_⟩ := mem_monicIrredFinsetK.mp hP
      have powerDeg : (P^(j/d)).natDegree=j := by
        rw [hp.natDegree_pow,hdeg,Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
      have H := divisor_sum v (hp.pow (j/d)) powerDeg (mem_Icc.mp hj).2
      calc _ = (d:ℂ) * ∑ F : MonicDegK K n, if P^(j/d) ∣ F.1 then v.value F.1 F.2.1 else 0 := by
                 simp only [mul_sum,mul_ite,mul_zero]
           _ = _ := by rw [H,value_pow,dite_eq_left hp,mul_assoc]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
def rayWeight (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) : MonicWeight K where
  value := rayValue M k chi
  one := by
    have h := value_mul M k chi (P:=1) (Q:=1) monic_one monic_one
    simp only [one_mul] at h
    have nz : rayValue M k chi 1 monic_one ≠ 0 := by
      unfold rayValue point
      have hu : IsUnit (AdjoinRoot.mk M (1 : K[X])) := by simpa only [map_one] using isUnit_one
      simp only [dite_eq_left hu,Option.elim_some]
      intro hz
      have he := congrArg (fun z : ℂ => z * chi ((hu.unit, reverseUnit k (monic_one : (1 : K[X]).Monic))⁻¹)) hz
      rw [zero_mul,← map_mul,mul_inv_cancel,map_one] at he
      exact one_ne_zero he
    exact mul_left_cancel₀ nz (by rw [mul_one,← h])
  mul := fun hF hG => value_mul M k chi hF hG

set_option maxHeartbeats 4000000 in
theorem ray_coeff (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) (n : ℕ) :
    (rayWeight M k chi).coeff n = coeffRay M k chi n := by
  apply sum_congr rfl
  rintro ⟨F,hF,dF⟩ _
  subst n
  rfl

set_option maxHeartbeats 4000000 in
theorem MonicWeight.coeff_zero (v : MonicWeight K) : v.coeff 0 = 1 := by
  let o : MonicDegK K 0 := ⟨1,monic_one,natDegree_one⟩
  unfold MonicWeight.coeff
  rw [sum_eq_single o]
  · exact v.one
  · intro a _ ha
    exact (ha (Subtype.ext (eq_one_of_monic_natDegree_zero a.2.1 a.2.2))).elim
  · simp

set_option maxHeartbeats 4000000 in
theorem trace_from_polynomial (v : MonicWeight K) (p : ℂ[X])
    (hp : ∀ n, p.coeff n = v.coeff n) {d : ℕ} (a : Fin d → ℂ)
    (ha : p = ∏ i, (1 - C (a i) * X)) (j : ℕ) (hj : 1 ≤ j) :
    v.trace j = -(∑ i, (a i)^j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have H := monicSum_recurrence v (n+1)
    have E := Part47i.root_recurrence a p ha n
    simp_rw [hp] at E
    have translate (f : ℕ → ℂ) : (∑ k ∈ Icc 1 (n+1),f k) = ∑ k ∈ range (n+1), f (k+1) := by
      refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range]; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr (by omega)
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k _; omega
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; congr 1; omega
    rw [translate] at H
    simp only [Nat.add_sub_add_right] at H
    rw [sum_range_succ] at H E
    have prior : (∑ k ∈ range n, v.trace (k+1)*v.coeff (n-k)) =
        ∑ k ∈ range n, (-(∑ i, (a i)^(k+1)))*v.coeff (n-k) := by
      apply sum_congr rfl
      intro k hk
      rw [ih (k+1) (by rw [mem_range] at hk; omega) (by omega)]
    rw [prior] at H
    simp only [Nat.sub_self,MonicWeight.coeff_zero,mul_one] at H E
    exact add_left_cancel (H.symm.trans E)

set_option maxHeartbeats 4000000 in
theorem ray_reciprocal_traces {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (non : ∃ g, chi g ≠ 1) :
    ∃ a : Fin (rayPolynomial M k chi).natDegree → ℂ,
      rayPolynomial M k chi = ∏ i, (1 - C (a i) * X) ∧
      ∀ j : ℕ, 1 ≤ j → (rayWeight M k chi).trace j = -(∑ i, (a i)^j) := by
  have hc (n : ℕ) : (rayPolynomial M k chi).coeff n = (rayWeight M k chi).coeff n :=
    (coeff_rayPolynomial hm chi non n).trans (ray_coeff M k chi n).symm
  obtain ⟨a,ha⟩ := Part47i.factor_unit_constant _ _ rfl ((hc 0).trans (rayWeight M k chi).coeff_zero)
  exact ⟨a,ha,trace_from_polynomial _ _ hc a ha⟩

set_option maxHeartbeats 4000000 in
theorem norm_trace_le [CharP K 2] (v : MonicWeight K)
    (b : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j) :
    ‖v.trace j‖ ≤ (qK K : ℝ)^j := by
  classical
  calc
    _ ≤ ∑ d ∈ j.divisors, ‖∑ P ∈ monicIrredFinsetK K d, (d : ℂ) * (if hp : P.Monic then v.value P hp else 0)^(j/d)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ j.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d : ℝ) := by
      apply sum_le_sum
      intro d _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro P hP
      rw [dite_eq_left (mem_monicIrredFinsetK.mp hP).1]
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (norm_nonneg _)
      exact b _ _
    _ = (qK K : ℝ)^j := by
      have h := sum_divisors_mul_Iq_eq_pow (K := K) j hj
      simp only [sum_const, nsmul_eq_mul]
      change ∑ d ∈ j.divisors, (Iq K d : ℝ) * d = (qK K : ℝ)^j
      exact_mod_cast (by simpa only [mul_comm] using h :
        ∑ d ∈ j.divisors, Iq K d * d = qK K ^ j)

set_option maxHeartbeats 4000000 in
theorem norm_rayValue_le [CharP K 2] {M : K[X]} (hm : M.Monic) (k : ℕ)
    (chi : Ray M k →* ℂ) (P : K[X]) (hP : P.Monic) :
    ‖rayValue M k chi P hP‖ ≤ 1 := by
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype (monic_X.pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  unfold rayValue
  cases point M k P.natDegree ⟨P,hP,rfl⟩ with
  | none => simp
  | some g =>
    simp only [Option.elim_some]
    apply le_of_eq
    refine Complex.norm_eq_one_of_pow_eq_one ?_ (orderOf_pos g).ne'
    rw [←map_pow,pow_orderOf_eq_one,map_one]

set_option maxHeartbeats 4000000 in
theorem ray_spectral_radius [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ j : ℕ, 1 ≤ j → (rayWeight M k chi).trace j = -(∑ i, (a i)^j))
    (i : Fin d) : ‖a i‖ ≤ (qK K : ℝ) := by
  apply Part46l.reciprocal_norm_le_of_trace_bound (qK_cast_pos (K:=K)) a _ i
  intro n hn
  have H := norm_trace_le (rayWeight M k chi) (norm_rayValue_le hm k chi) hn
  simpa only [ha n hn,norm_neg] using H

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
def MonicWeight.sq (v : MonicWeight K) : MonicWeight K where
  value := fun P h => (v.value P h)^2
  one := by rw [v.one,one_pow]
  mul := by intro _ _ h g; rw [v.mul h g,mul_pow]

set_option maxHeartbeats 4000000 in
private theorem three_four_one (w : ℂ) (hw : ‖w‖≤1) :
    0 ≤ 3 + 4*w.re + (w^2).re := by
  rw [sq,Complex.mul_re]
  have hsq := mul_self_le_mul_self (norm_nonneg w) hw
  have he := Complex.sq_norm w
  rw [Complex.normSq_apply] at he
  nlinarith only [he,hsq,sq_nonneg (1+w.re)]

set_option maxHeartbeats 4000000 in
theorem trace_positive [CharP K 2] (v : MonicWeight K)
    (b : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1)
    (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0< n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * v.trace n).re +
      ((w^n)^2 * v.sq.trace n).re := by
  classical
  let a (P : K[X]) := if hP : P.Monic then v.value P hP else 0
  have v2 (P : K[X]) :
      (if hp : P.Monic then v.sq.value P hp else 0) = a P ^ 2 := by
    by_cases hP : P.Monic <;> simp [a,MonicWeight.sq,hP]
  have ab (P : K[X]) : ‖a P‖≤1 := by
    by_cases hP : P.Monic
    · simpa only [a,dite_eq_left hP] using b P hP
    · simp [a,hP]
  have term (d : ℕ) (P : K[X]) :
      0 ≤ 3*(d:ℝ) + 4*(w^n * ((d:ℂ)*(a P)^(n/d))).re +
        ((w^n)^2 * ((d:ℂ)*((a P)^2)^(n/d))).re := by
    let z := w^n*(a P)^(n/d)
    have hz : ‖z‖≤1 := by
      simp only [z,norm_mul,norm_pow,hw,one_pow,one_mul]
      exact pow_le_one₀ (norm_nonneg _) (ab P)
    have hsq : ((a P)^2)^(n/d)=((a P)^(n/d))^2 := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm 2]
    rw [hsq, show w^n*((d:ℂ)*(a P)^(n/d))=(d:ℂ)*z by dsimp [z];ring,
      show (w^n)^2*((d:ℂ)*((a P)^(n/d))^2)=(d:ℂ)*z^2 by dsimp [z];ring]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (Nat.cast_nonneg d) (three_four_one z hz)]
  have sumpos := sum_nonneg (s:=n.divisors) (fun d _ =>
    sum_nonneg (s:=monicIrredFinsetK K d) (fun P _ => term d P))
  have total : (∑ d ∈ n.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d:ℝ)) = (qK K:ℝ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℝ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors, Iq K d*d=qK K^n)
  rw [←total]
  unfold MonicWeight.trace
  simp_rw [v2]
  simpa only [a,Finset.mul_sum,Complex.re_sum,Finset.sum_add_distrib] using sumpos

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem weight_ext {v u : MonicWeight K} (h : v.value = u.value) : v = u := by
  cases v
  cases u
  cases h
  rfl

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem ray_square (M : K[X]) (k : ℕ) (chi : Ray M k →* ℂ) :
    (rayWeight M k chi).sq = rayWeight M k (chi^2) := by
  apply weight_ext
  funext P hP
  let pt := point M k P.natDegree ⟨P,hP,rfl⟩
  change (pt.elim (0 : ℂ) fun g => chi g)^2 =
    pt.elim (0 : ℂ) (fun g => (chi^2 : Ray M k →* ℂ) g)
  cases pt with
  | none => simp
  | some g => exact (MonoidHom.pow_apply chi 2 g).symm

set_option maxHeartbeats 4000000 in
theorem ray_trace_positive [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) (w : ℂ) (hw : ‖w‖=1) {n : ℕ} (hn : 0 < n) :
    0 ≤ 3*(qK K:ℝ)^n + 4*(w^n * (rayWeight M k chi).trace n).re +
      ((w^n)^2 * (rayWeight M k (chi^2)).trace n).re := by
  simpa only [ray_square] using
    trace_positive (rayWeight M k chi) (norm_rayValue_le hm k chi) w hw hn

end
end SuperPolyChar2.Part53RayEuler

end Part53RayEuler

-- Adapted for this bundle from SuperPolyChar2.Part53RayPrime. See entry for licenses and changes.
section Part53RayPrime
namespace SuperPolyChar2.Part53RayPrime
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RayEuler Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
def valueOnMonics (v : MonicWeight K) (P : K[X]) : ℂ :=
  if h : P.Monic then v.value P h else 0

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem value_bound (v : MonicWeight K)
    (vb : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1) (P : K[X]) :
    ‖valueOnMonics v P‖ ≤ 1 := by
  by_cases h : P.Monic
  · simpa only [valueOnMonics,dite_eq_left h] using vb P h
  · simp [valueOnMonics,h]

set_option maxHeartbeats 4000000 in
theorem proper_prime_power_error [CharP K 2] (v : MonicWeight K)
    (vb : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1)
    {n : ℕ} (hn : 0< n) :
    ‖v.trace n - n * ∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P‖ ≤
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  classical
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤ qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(valueOnMonics v P)^(n/d)
  have er : v.trace n - n*∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P =
      ∑ d ∈ n.properDivisors, row d := by
    change (∑ d ∈ n.divisors,row d) - _ = _
    rw [←Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hn,pow_one,←mul_sum,row]
    ring
  have bound (d : ℕ) (hd : d∈ n.properDivisors) : ‖row d‖≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤ n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤ k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : ‖row d‖ ≤ d * (Iq K d : ℝ) := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
            (value_bound v vb P))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc ‖row d‖ ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  rw [er]
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

set_option maxHeartbeats 4000000 in
theorem ray_prime_exceptional_error [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ) (saved : Finset (Fin d))
    (t : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    {R : ℝ} (hR : ∀ i ∉ saved, ‖a i‖ ≤ R) {n : ℕ} (hn : 0 < n) :
    ‖(n:ℂ) * (∑ P ∈ monicIrredFinsetK K n, valueOnMonics (rayWeight M k chi) P) +
        (∑ i ∈ saved, (a i)^n)‖ ≤
      ((univ \ saved).card:ℝ)*R^n + (n:ℝ)*(Real.sqrt (qK K))^n := by
  let v := rayWeight M k chi
  let p := (n:ℂ) * (∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P)
  let E := ∑ i ∈ saved, (a i)^n
  let S := univ \ saved
  change ‖p+E‖ ≤ (S.card:ℝ)*R^n + _
  have split : (∑ i, (a i)^n) = (∑ i ∈ S, (a i)^n) + E :=
    (Finset.sum_sdiff (subset_univ saved)).symm
  have te : v.trace n = -((∑ i ∈ S, (a i)^n) + E) := (t n hn).trans (congrArg Neg.neg split)
  have repr : p+E = -(∑ i ∈ S, (a i)^n) - (v.trace n-p) := by rw [te];ring
  rw [repr]
  have er := proper_prime_power_error v (norm_rayValue_le hm k chi) hn
  change ‖v.trace n - p‖ ≤ _ at er
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add _ er
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, R^n := sum_le_sum fun i hi => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i (mem_sdiff.mp hi).2) _
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

end
end SuperPolyChar2.Part53RayPrime

end Part53RayPrime

-- Adapted for this bundle from SuperPolyChar2.Part63HayesPrimeInput. See entry for licenses and changes.
section Part63HayesPrimeInput
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section

structure HayesSqrtRoots (K : Type*) [Field K] [Fintype K] : Prop where
  nonprincipal : ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∀ {z : ℂ}, (rayPolynomial M k χ).IsRoot z →
    ‖z⁻¹‖ ≤ Real.sqrt (qK K)

variable {K : Type*} [Field K] [Fintype K] {M : K[X]} {k : ℕ}

set_option maxHeartbeats 4000000 in
theorem hayes_degree_lt (hm : M.Monic) (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) :
    (rayPolynomial M k χ).natDegree < M.natDegree + k := by
  have h0 : (rayPolynomial M k χ).coeff 0 = 1 := by
    rw [coeff_rayPolynomial hm χ hnp, ← ray_coeff, MonicWeight.coeff_zero]
  have hp : rayPolynomial M k χ ≠ 0 := by
    intro he
    rw [he, coeff_zero] at h0
    exact zero_ne_one h0
  by_contra! hs
  apply leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff, coeff_rayPolynomial hm χ hnp]
  exact coefficient_zero hm hs χ hnp

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.factor_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {d : ℕ} (a : Fin d → ℂ)
    (ha : rayPolynomial M k χ = ∏ i, (1 - C (a i) * X)) (i : Fin d) :
    ‖a i‖ ≤ Real.sqrt (qK K) := by
  by_cases h : a i = 0
  · rw [h, norm_zero]
    exact Real.sqrt_nonneg _
  have hr : (rayPolynomial M k χ).IsRoot (a i)⁻¹ := by
    rw [IsRoot.def, ha, eval_prod]
    apply Finset.prod_eq_zero (mem_univ i)
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_inv_cancel₀ h, sub_self]
  simpa only [inv_inv] using H.nonprincipal hm χ hnp hr

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.trace_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    ‖(rayWeight M k χ).trace j‖ ≤
      ((M.natDegree : ℝ) + k - 1) * (Real.sqrt (qK K))^j := by
  obtain ⟨a, ha, ht⟩ := ray_reciprocal_traces hm χ hnp
  rw [ht j hj, norm_neg]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin (rayPolynomial M k χ).natDegree, (Real.sqrt (qK K))^j := by
      apply sum_le_sum
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (H.factor_bound hm χ hnp a ha i) _
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_sub_iff_add_le]
      exact_mod_cast hayes_degree_lt hm χ hnp

set_option maxHeartbeats 4000000 in
theorem hayes_dirichlet_polynomial (χ : Part47c.PolynomialCharacter M)
    (hnp : ¬ χ.IsPrincipal) :
    ∃ ψ : Ray M 0 →* ℂ, (∃ g, ψ g ≠ 1) ∧ χ.lPolynomial = rayPolynomial M 0 ψ := by
  choose rep hrep using (show ∀ g : AdjoinRoot M, ∃ F, AdjoinRoot.mk M F = g from
    AdjoinRoot.mk_surjective)
  let ψ : Ray M 0 →* ℂ :=
    { toFun := fun x => χ.value (rep (x.1 : AdjoinRoot M))
      map_one' := by
        change χ.value (rep (1 : AdjoinRoot M)) = 1
        apply Eq.trans _ (map_one χ.value)
        apply χ.periodic
        rw [← AdjoinRoot.mk_eq_mk, hrep, map_one]
      map_mul' := by
        intro x y
        change χ.value (rep ((x.1 : AdjoinRoot M) * y.1)) =
          χ.value (rep (x.1 : AdjoinRoot M)) * χ.value (rep (y.1 : AdjoinRoot M))
        rw [← map_mul]
        apply χ.periodic
        rw [← AdjoinRoot.mk_eq_mk, hrep, map_mul, hrep, hrep] }
  have hu (P : K[X]) (h : IsUnit (AdjoinRoot.mk M P))
      (z : Part53HayesUnits.oneUnits (K := K) 0) : ψ (h.unit,z) = χ.value P := by
    apply χ.periodic
    exact AdjoinRoot.mk_eq_mk.mp (hrep _ |>.trans h.unit_spec)
  refine ⟨ψ, ?_, ?_⟩
  · by_contra! h
    apply hnp
    intro P hp
    exact (hu P ((Part46l4.unit_mk_iff M P).mpr hp) 1).symm.trans (h _)
  · unfold Part47c.PolynomialCharacter.lPolynomial rayPolynomial
    rw [Nat.add_zero]
    apply sum_congr rfl
    intro d _
    congr 1
    unfold Part47c.PolynomialCharacter.monicSum coeffRay
    apply sum_congr rfl
    intro P _
    unfold point
    by_cases hp : IsUnit (AdjoinRoot.mk M P.val)
    · rw [dite_eq_left hp, Option.elim_some]
      exact (hu P.val hp _).symm
    · rw [dite_eq_right hp, Option.elim_none, ← norm_eq_zero, χ.norm_eq]
      exact ite_eq_right ((Part46l4.unit_mk_iff M P.val).not.mp hp)

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.toWeil1948Inputs (H : HayesSqrtRoots K) :
    Part47c.Weil1948Inputs K := by
  constructor
  intro m hm _ χ hnp
  obtain ⟨ψ, hψ, eqp⟩ := hayes_dirichlet_polynomial χ hnp
  obtain ⟨a, ha, _⟩ := ray_reciprocal_traces hm ψ hψ
  exact ⟨_, a, hayes_degree_lt hm ψ hψ, eqp.trans ha, H.factor_bound hm ψ hψ a ha⟩

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.prime_bound_basic (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      ((M.natDegree : ℝ) + k - 1 + j) * (Real.sqrt (qK K))^j := by
  obtain ⟨a, ha, ht⟩ := ray_reciprocal_traces hm χ hnp
  have hb := ray_prime_exceptional_error hm χ a ∅ ht
    (fun i _ => H.factor_bound hm χ hnp a ha i) hj
  simp only [sum_empty, add_zero, sdiff_empty, card_univ, Fintype.card_fin,
    norm_mul, Complex.norm_natCast] at hb
  apply hb.trans
  rw [add_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast hayes_degree_lt hm χ hnp

set_option maxHeartbeats 4000000 in
private theorem sum_proper_powers (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (j : ℕ) : (∑ d ∈ j.properDivisors, (qK K : ℝ)^d) ≤
      2 * (Real.sqrt (qK K))^j := by
  have hq : (2 : ℝ) ≤ qK K := qK_cast_ge_two
  have geom (m : ℕ) : (∑ d ∈ range (m+1), (qK K : ℝ)^d) ≤ 2 * (qK K : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left hq (show 0 ≤ (qK K : ℝ)^m by positivity)]
  have sub : j.properDivisors ⊆ range (j/2+1) := by
    intro d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨l,rfl⟩ := dv
    have hl : 2 ≤ l := by
      by_contra! h
      interval_cases l <;> simp_all
    have := Nat.mul_le_mul_left d hl
    rw [mem_range]
    omega
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((geom (j/2)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hq0 : (0 : ℝ) ≤ qK K := by positivity
  calc
    _ = (Real.sqrt (qK K))^(2*(j/2)) := by rw [pow_mul, Real.sq_sqrt hq0]
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by linarith)) (by omega)

set_option maxHeartbeats 4000000 in
theorem hayes_proper_power_bound (hm : M.Monic) (χ : Ray M k →* ℂ)
    {j : ℕ} (hj : 0 < j) :
    ‖(rayWeight M k χ).trace j -
       (j : ℂ) * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      2 * (Real.sqrt (qK K))^j := by
  let v := rayWeight M k χ
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,
    (d : ℂ) * (valueOnMonics v P)^(j/d)
  have er : v.trace j - j * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics v P =
      ∑ d ∈ j.properDivisors, row d := by
    change (∑ d ∈ j.divisors, row d) - _ = _
    rw [← Nat.insert_self_properDivisors hj.ne', sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hj, pow_one, ← mul_sum, row]
    ring
  rw [er]
  apply (norm_sum_le ..).trans
  refine le_trans (sum_le_sum ?_) (sum_proper_powers K j)
  intro d hd
  have dp := Nat.pos_of_mem_properDivisors hd
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _P ∈ monicIrredFinsetK K d, (d : ℝ) := by
      apply sum_le_sum
      intro P hP
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (norm_nonneg _)
      have hp := (mem_monicIrredFinsetK.mp hP).1
      rw [valueOnMonics, dite_eq_left hp]
      exact norm_rayValue_le hm k χ P hp
    _ = d * (Iq K d : ℝ) := by simp only [sum_const, nsmul_eq_mul, Iq]; ring
    _ ≤ _ := by exact_mod_cast Iq_upper_bound (K := K) dp

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.prime_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P‖ ≤
      ((M.natDegree : ℝ) + k + 1) * (Real.sqrt (qK K))^j := by
  let s := (j : ℂ) * ∑ P ∈ monicIrredFinsetK K j, valueOnMonics (rayWeight M k χ) P
  let t := (rayWeight M k χ).trace j
  rw [← Complex.norm_natCast (n := j), ← norm_mul]
  calc
    ‖s‖ = ‖t - (t - s)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖t‖ + ‖t - s‖ := norm_sub_le ..
    _ ≤ _ := by
      apply (add_le_add (H.trace_bound hm χ hnp hj)
        (hayes_proper_power_bound hm χ hj)).trans
      exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem hayes_deleted_prime_bound (hm : M.Monic) (χ : Ray M k →* ℂ)
    {D : K[X]} (hD : D ≠ 0) {j : ℕ} (hj : 0 < j) :
    (j : ℝ) * ‖∑ P ∈ (monicIrredFinsetK K j).filter (fun P => P ∣ D),
      valueOnMonics (rayWeight M k χ) P‖ ≤ D.natDegree := by
  let S := (monicIrredFinsetK K j).filter (fun P => P ∣ D)
  have hc : j * S.card ≤ D.natDegree := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hj).mp (Part33a.card_irred_dvd_le hD hj)
  calc
    _ ≤ (j : ℝ) * ∑ _P ∈ S, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro P hP
      have hp := (mem_monicIrredFinsetK.mp (mem_filter.mp hP).1).1
      rw [valueOnMonics, dite_eq_left hp]
      exact norm_rayValue_le hm k χ P hp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.sifted_prime_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) {D : K[X]} (hD : D ≠ 0)
    {j : ℕ} (hj : 0 < j) :
    ‖∑ P ∈ (monicIrredFinsetK K j).filter (fun P => ¬ P ∣ D),
      valueOnMonics (rayWeight M k χ) P‖ ≤
      (((M.natDegree : ℝ) + k + 1) * (Real.sqrt (qK K))^j + D.natDegree) / j := by
  let f := valueOnMonics (rayWeight M k χ)
  let S := monicIrredFinsetK K j
  have split : (∑ P ∈ S.filter (fun P => ¬ P ∣ D), f P) =
      (∑ P ∈ S, f P) - (∑ P ∈ S.filter (fun P => P ∣ D), f P) := by
    rw [← sum_filter_add_sum_filter_not S (fun P => P ∣ D) f, add_sub_cancel_left]
  rw [le_div_iff₀ (by positivity : 0 < (j : ℝ)), mul_comm, split]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Nat.cast_nonneg j)).trans
  rw [mul_add]
  exact add_le_add (H.prime_bound hm χ hnp hj) (hayes_deleted_prime_bound hm χ hD hj)

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
def asHayesRay (χ : RayChar (Ray M k)) : Ray M k →* ℂ :=
  (Units.coeHom ℂ).comp χ

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem asHayesRay_nonprincipal {χ : RayChar (Ray M k)} (hne : χ ≠ 1) :
    ∃ g, asHayesRay χ g ≠ 1 := by
  by_contra! h
  apply hne
  apply MonoidHom.ext
  intro g
  apply Units.ext
  exact h g

set_option maxHeartbeats 4000000 in
def hayesWitness {J : ℕ} (ρ : Fin J → ℕ) (D : K[X]) (χ : RayChar (Ray M k)) : ℂ :=
  ∏ i, ∑ P ∈ (monicIrredFinsetK K (ρ i)).filter (fun P => ¬ P ∣ D),
    valueOnMonics (rayWeight M k (asHayesRay χ)) P

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.witness_bound (H : HayesSqrtRoots K) (hm : M.Monic)
    {D : K[X]} (hD : D ≠ 0) {J : ℕ} (ρ : Fin J → ℕ) (hρ : ∀ i, 0 < ρ i)
    {C : ℝ} (hbudget : ∀ i, (M.natDegree : ℝ) + k + 1 + D.natDegree ≤ C * ρ i)
    (χ : RayChar (Ray M k)) (hne : χ ≠ 1) :
    ‖hayesWitness ρ D χ‖ ≤ C^J * (Real.sqrt (qK K))^(∑ i, ρ i) := by
  rw [hayesWitness, norm_prod]
  calc
    _ ≤ ∏ i, C * (Real.sqrt (qK K))^(ρ i) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply (H.sifted_prime_bound hm (asHayesRay χ) (asHayesRay_nonprincipal hne)
        hD (hρ i)).trans
      have hj := hρ i
      rw [div_le_iff₀ (by positivity : 0 < (ρ i : ℝ))]
      have hq : (1 : ℝ) ≤ Real.sqrt (qK K) :=
        Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K := K)])
      have h1 := one_le_pow₀ hq (n := ρ i)
      have h2 := mul_le_mul_of_nonneg_right (hbudget i) (zero_le_one.trans h1)
      linarith only [h2, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D.natDegree)]
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]

set_option maxHeartbeats 4000000 in
theorem HayesSqrtRoots.witness_bessel (H : HayesSqrtRoots K) (hm : M.Monic)
    [Fintype (Ray M k)] {D : K[X]} (hD : D ≠ 0) {J : ℕ} (ρ : Fin J → ℕ)
    (hρ : ∀ i, 0 < ρ i)
    {C : ℝ} (hbudget : ∀ i, (M.natDegree : ℝ) + k + 1 + D.natDegree ≤ C * ρ i)
    {X : Type*} (s : Finset X) (label : X → Ray M k)
    (I : Finset (RayChar (Ray M k))) (hnp : ∀ χ ∈ I, χ ≠ 1)
    (B : RayChar (Ray M k) → ℂ) (L : ℕ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ L) :
    (∑ x ∈ s, ‖∑ χ ∈ I, (hayesWitness ρ D χ * B χ) * charVal χ (label x)‖^2) ≤
      (L : ℝ) * ((Fintype.card (Ray M k) : ℝ) *
        ((C^J)^2 * (qK K : ℝ)^(∑ i, ρ i) * ∑ χ ∈ I, ‖B χ‖^2)) := by
  have hb := ray_bucket_bessel s label I (hayesWitness ρ D) B L
    (C^J * (Real.sqrt (qK K))^(∑ i, ρ i)) (by
      intro y
      convert hsize y using 1
      congr 2)
    (fun χ h => H.witness_bound hm hD ρ hρ hbudget χ (hnp χ h))
  rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)] at hb
  exact hb

end
end SuperPolyChar2.Part63

end Part63HayesPrimeInput

-- Adapted for this bundle from SuperPolyChar2.Part63HayesFromMoments. See entry for licenses and changes.
section Part63HayesFromMoments
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical
noncomputable section

structure HayesOneSidedMoments (K : Type*) [Field K] [Fintype K] : Prop where
  nonprincipal : ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → -((rayWeight M k χ).trace (s*n)).re ≤
        C * (Real.sqrt (qK K))^(s*n)

set_option maxHeartbeats 4000000 in
theorem HayesOneSidedMoments.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesOneSidedMoments K) : HayesSqrtRoots K := by
  constructor
  intro M hm k χ hnp z hz
  obtain ⟨a,ha,hta⟩ := ray_reciprocal_traces hm χ hnp
  obtain ⟨s,hs,C,hC,N,hmean⟩ := H.nonprincipal hm χ hnp
  have hzprod := hz
  rw [IsRoot.def,ha,eval_prod] at hzprod
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hzprod
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hi
  have hz0 : z ≠ 0 := by
    intro h0
    simp [h0] at hi
  have he : a i = z⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hz0).mpr (sub_eq_zero.mp hi).symm
  rw [← he]
  have hq : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  apply reciprocal_bound_of_eventual_progression_moments (Real.sqrt_pos.2 hq)
    hC a hs N
  intro n hN hn
  simpa only [hta (s*n) (Nat.mul_pos hs hn), Complex.neg_re, neg_neg] using hmean n hN hn

end
end SuperPolyChar2.Part63

end Part63HayesFromMoments

-- Adapted for this bundle from SuperPolyChar2.Part63HayesSplitFiber. See entry for licenses and changes.
section Part63HayesSplitFiber
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical

structure SplitFiberData (tgt N E D : ℝ) where
  t : ℕ
  tpos : 0 < t
  weight : Fin t → ℝ
  count : Fin t → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_total : (∑ i, weight i) ≤ t
  count_le : ∀ i, count i ≤ (N+E)/t
  count_total : N-D ≤ ∑ i, count i
  trace_eq : tgt = (∑ i, weight i * count i) - (∑ i, count i)

set_option maxHeartbeats 4000000 in
theorem SplitFiberData.trace_le {tgt N E D : ℝ} (S : SplitFiberData tgt N E D)
    (hp : 0 ≤ N+E) : tgt ≤ E+D := by
  rw [S.trace_eq]
  have ht : (0:ℝ) < S.t := by exact_mod_cast S.tpos
  calc
    _ ≤ (S.t:ℝ) * ((N+E)/S.t) - (N-D) :=
      fiber_weighted_upper S.weight S.count ((N+E)/S.t) S.t (N-D)
        S.weight_nonneg S.count_le (div_nonneg hp ht.le) S.weight_total S.count_total
    _ = E+D := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
      ring

set_option maxHeartbeats 4000000 in
def HayesSplitFiberInput (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → Nonempty (SplitFiberData
        (-((rayWeight M k χ).trace (s*n)).re) ((qK K : ℝ)^(s*n))
        (C*(Real.sqrt (qK K))^(s*n)) M.natDegree)

set_option maxHeartbeats 4000000 in
theorem HayesSplitFiberInput.toOneSidedMoments {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesOneSidedMoments K := by
  constructor
  intro M hm k χ hχ
  obtain ⟨s,hs,C,hC,N,hdata⟩ := H hm χ hχ
  refine ⟨s,hs,C+(M.natDegree:ℝ),by positivity,N, ?_⟩
  intro n hN hn
  obtain ⟨data⟩ := hdata n hN hn
  have hq : (1:ℝ) ≤ (qK K : ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  have hpow : 1 ≤ (Real.sqrt (qK K))^(s*n) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hq)
  calc
    _ ≤ C*(Real.sqrt (qK K))^(s*n) + M.natDegree :=
      data.trace_le (by positivity)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_refl _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
          (Nat.cast_nonneg M.natDegree))

set_option maxHeartbeats 4000000 in
theorem HayesSplitFiberInput.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesSqrtRoots K :=
  H.toOneSidedMoments.toSqrtRoots

end SuperPolyChar2.Part63

end Part63HayesSplitFiber

-- Adapted for this bundle from SuperPolyChar2.Part63HayesFixedDeficit. See entry for licenses and changes.
section Part63HayesFixedDeficit
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical

set_option maxHeartbeats 4000000 in
def HayesSplitFiberFixedDeficit (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → Nonempty (SplitFiberData
        (-((rayWeight M k χ).trace (s*n)).re) ((qK K : ℝ)^(s*n))
        (C*(Real.sqrt (qK K))^(s*n)) D)

set_option maxHeartbeats 4000000 in
theorem HayesSplitFiberInput.toFixedDeficit {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberInput K) : HayesSplitFiberFixedDeficit K := by
  intro M hm k χ hχ
  obtain ⟨s,hs,C,hC,N,hdata⟩ := H hm χ hχ
  exact ⟨s,hs,C,(M.natDegree:ℝ),hC,Nat.cast_nonneg _,N,hdata⟩

set_option maxHeartbeats 4000000 in
theorem HayesSplitFiberFixedDeficit.toOneSidedMoments {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberFixedDeficit K) : HayesOneSidedMoments K := by
  constructor
  intro M hm k χ hχ
  obtain ⟨s,hs,C,D,hC,hD,N,hdata⟩ := H hm χ hχ
  refine ⟨s,hs,C+D,add_nonneg hC hD,N,?_⟩
  intro n hN hn
  obtain ⟨data⟩ := hdata n hN hn
  have hq : (1:ℝ) ≤ (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hpow : 1 ≤ (Real.sqrt (qK K))^(s*n) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hq)
  calc
    _ ≤ C*(Real.sqrt (qK K))^(s*n) + D := data.trace_le (by positivity)
    _ ≤ (C+D)*(Real.sqrt (qK K))^(s*n) := by
      rw [add_mul]
      exact add_le_add (le_refl _) (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hD)

set_option maxHeartbeats 4000000 in
theorem HayesSplitFiberFixedDeficit.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesSplitFiberFixedDeficit K) : HayesSqrtRoots K :=
  H.toOneSidedMoments.toSqrtRoots

end SuperPolyChar2.Part63

end Part63HayesFixedDeficit

-- Adapted for this bundle from SuperPolyChar2.Part63HayesFiberWeight. See entry for licenses and changes.
section Part63HayesFiberWeight
namespace SuperPolyChar2.Part63
open Finset
open scoped Classical
noncomputable section

variable {A G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 4000000 in
def labelledFiberCard (S : Finset A) (label : A → G) (g : G) : ℝ :=
  ((S.filter (fun x => label x = g)).card : ℝ)

omit [CommGroup G] in
set_option maxHeartbeats 4000000 in
theorem labelledFiberCard_weighted (S : Finset A) (label : A → G) (w : G → ℝ) :
    (∑ g : G, w g * labelledFiberCard S label g) = ∑ x ∈ S, w (label x) := by
  classical
  calc
    _ = ∑ g : G, ∑ _x ∈ S.filter (fun x => label x = g), w g := by
      simp [labelledFiberCard, mul_comm]
    _ = ∑ g : G, ∑ x ∈ S.filter (fun x => label x = g), w (label x) := by
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (s := S) (t := univ) (g := label)
      (fun _ _ => mem_univ _) (fun x => w (label x))

set_option maxHeartbeats 4000000 in
theorem hayes_weight_nonneg (χ : RayChar G) (g : G) : 0 ≤ 1 - (charVal χ g).re := by
  have h := Complex.re_le_norm (charVal χ g)
  rw [norm_charVal] at h
  exact sub_nonneg.mpr h

set_option maxHeartbeats 4000000 in
theorem hayes_weight_total (χ : RayChar G) (hnp : χ ≠ 1) :
    (∑ g : G, (1 - (charVal χ g).re)) = (Fintype.card G : ℝ) := by
  rw [sum_sub_distrib, ← Complex.re_sum, sum_charVal, ite_eq_right hnp]
  simp

set_option maxHeartbeats 4000000 in
theorem hayes_weight_total_le (χ : RayChar G) :
    (∑ g : G, (1 - (charVal χ g).re)) ≤ (Fintype.card G : ℝ) := by
  by_cases h : χ = 1
  · subst χ
    simp [charVal]
  · exact (hayes_weight_total χ h).le

set_option maxHeartbeats 4000000 in
theorem splitFiberData_of_labelled_points_allow_principal (S : Finset A) (label : A → G)
    (χ : RayChar G) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ)) :
    Nonempty (SplitFiberData (-(∑ x ∈ S, (charVal χ (label x)).re)) N E D) := by
  classical
  let e := Fintype.equivFin G
  let weight : G → ℝ := fun g => 1-(charVal χ g).re
  let count := labelledFiberCard S label
  have hperm (f : G → ℝ) : (∑ i : Fin (Fintype.card G), f (e.symm i)) = ∑ g : G, f g :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hc : (∑ g : G, count g) = (S.card : ℝ) := by
    simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
      (labelledFiberCard_weighted S label (fun _ => (1:ℝ)))
  refine ⟨⟨Fintype.card G, Fintype.card_pos, (fun i => weight (e.symm i)),
    (fun i => count (e.symm i)), fun i => hayes_weight_nonneg χ (e.symm i), ?_,
    fun i => hcount (e.symm i), ?_, ?_⟩⟩
  · rw [hperm weight]
    exact hayes_weight_total_le χ
  · rwa [hperm count, hc]
  · rw [hperm (fun g => weight g * count g), hperm count, hc]
    change _ = (∑ g : G, weight g * labelledFiberCard S label g) - (S.card:ℝ)
    rw [labelledFiberCard_weighted, show (∑ x ∈ S, weight (label x)) =
      ∑ x ∈ S, (1 - (charVal χ (label x)).re) from rfl, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    ring

set_option maxHeartbeats 4000000 in
theorem splitFiberData_of_labelled_points (S : Finset A) (label : A → G)
    (χ : RayChar G) (_hnp : χ ≠ 1) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ)) :
    Nonempty (SplitFiberData (-(∑ x ∈ S, (charVal χ (label x)).re)) N E D) :=
  splitFiberData_of_labelled_points_allow_principal S label χ N E D hcount htotal

end
end SuperPolyChar2.Part63

end Part63HayesFiberWeight

-- Adapted for this bundle from SuperPolyChar2.Part63HayesLabelledRay. See entry for licenses and changes.
section Part63HayesLabelledRay
namespace SuperPolyChar2.Part63

open Finset Polynomial GoldbachF2tExp2CorrAux.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53HayesUnits
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [Fintype K]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem rayCharacterUnits_nonprincipal {M : K[X]} {k : ℕ} (χ : Ray M k →* ℂ)
    (hnp : ∃ g, χ g ≠ 1) : χ.toHomUnits ≠ 1 := by
  obtain ⟨g,hg⟩ := hnp
  intro ht
  exact hg (congrArg (fun ψ : Ray M k →* ℂˣ => (ψ g : ℂ)) ht)

set_option maxHeartbeats 4000000 in
theorem splitFiberData_of_actual_ray_labels {M : K[X]} (hm : M.Monic) {k : ℕ}
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) (j : ℕ)
    (S : Finset A) (label : A → Ray M k) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Nat.card (Ray M k):ℝ))
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re = ∑ x ∈ S, (χ (label x)).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N E D) := by
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  rw [htrace]
  exact splitFiberData_of_labelled_points S label χ.toHomUnits
    (rayCharacterUnits_nonprincipal χ hnp) N E D
    (fun g => by simpa only [Nat.card_eq_fintype_card] using hcount g) htotal

set_option maxHeartbeats 4000000 in
theorem splitFiberData_of_split_ray_pullback {G : Type*} [CommGroup G] [Fintype G]
    {M : K[X]} {k : ℕ} (χ : Ray M k →* ℂ) (j : ℕ) (pull : G →* Ray M k)
    (S : Finset A) (label : A → G) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re = ∑ x ∈ S, (χ (pull (label x))).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N E D) := by
  rw [htrace]
  exact splitFiberData_of_labelled_points_allow_principal S label
    (χ.comp pull).toHomUnits N E D hcount htotal

end
end SuperPolyChar2.Part63

end Part63HayesLabelledRay

-- Adapted for this bundle from SuperPolyChar2.Part63HayesTraceRootCensus. See entry for licenses and changes.
section Part63HayesTraceRootCensus
namespace SuperPolyChar2.Part63
open Polynomial Finset Part53RayEuler Part53RaySeries GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]

set_option maxHeartbeats 4000000 in
private theorem finite_power_poly_monic (n : ℕ) (hn : n ≠ 0) :
    (X ^ (Nat.card K)^n - X : K[X]).Monic := by
  apply (monic_X (R := K)).pow _ |>.sub_of_left
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [degree_X, degree_X_pow]
  exact_mod_cast (Nat.one_lt_pow hn hq)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem finite_aeval_power_poly {n : ℕ} (hc : Nat.card E = (Nat.card K)^n)
    (x : E) : aeval x (X ^ (Nat.card K)^n - X : K[X]) = 0 := by
  rw [map_sub, map_pow, aeval_X, ← hc, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

set_option maxHeartbeats 4000000 in
theorem hayes_finite_minpoly_degree_dvd {n : ℕ} (hn : n ≠ 0)
    (hc : Nat.card E = (Nat.card K)^n) (x : E) :
    (minpoly K x).Monic ∧ Irreducible (minpoly K x) ∧ (minpoly K x).natDegree ∣ n := by
  have hz := finite_aeval_power_poly hc x
  have hi : IsIntegral K x := ⟨_, finite_power_poly_monic n hn, hz⟩
  exact ⟨minpoly.monic hi, minpoly.irreducible hi,
    (minpoly.irreducible hi).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly.dvd K x hz)⟩

set_option maxHeartbeats 4000000 in
theorem hayes_finite_root_census {n : ℕ} (hc : Nat.card E = (Nat.card K)^n)
    {P : K[X]} (pm : P.Monic) (pi : Irreducible P) (hd : P.natDegree ∣ n) :
    ((univ : Finset E).filter (fun x => minpoly K x = P)).card = P.natDegree := by
  have H : (P.map (algebraMap K E)) ∣ (X ^ Nat.card E - X : E[X]) := by
    have h := Polynomial.map_dvd (algebraMap K E)
      (pi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, ← hc] using h
  have he : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hsplit : (P.map (algebraMap K E)).Splits :=
    (Polynomial.splits_X_pow_nat_card_sub_X (K := E)).of_dvd
      (X_pow_sub_X_ne_zero he) H
  have hset : (↑((univ : Finset E).filter (fun x => minpoly K x = P)) : Set E) =
      P.rootSet E := by
    ext x
    change x ∈ univ.filter (fun x : E => minpoly K x = P) ↔ x ∈ P.rootSet E
    rw [mem_filter, mem_rootSet_of_ne pi.ne_zero]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      rw [← h]
      exact minpoly.aeval K x
    · intro hx
      exact (minpoly.eq_of_irreducible_of_monic pi hx pm).symm
  let e : ↥((univ : Finset E).filter (fun x => minpoly K x = P)) ≃ P.rootSet E :=
    { toFun := fun x => ⟨x.val, by rw [← hset]; exact x.property⟩
      invFun := fun x => ⟨x.val, by
        change x.val ∈ (↑((univ : Finset E).filter (fun y => minpoly K y = P)) : Set E)
        rw [hset]
        exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  exact Polynomial.card_rootSet_eq_natDegree (K := E)
    (PerfectField.separable_of_irreducible pi) hsplit

set_option maxHeartbeats 4000000 in
theorem hayes_euler_trace_eq_minpoly_power_sum (v : MonicWeight K) {n : ℕ} (hn : n ≠ 0)
    (hc : Nat.card E = (Nat.card K)^n) :
    v.trace n = ∑ x : E, (if hp : (minpoly K x).Monic then
      v.value (minpoly K x) hp else 0)^(n/(minpoly K x).natDegree) := by
  classical
  let T : Finset K[X] := n.divisors.biUnion (monicIrredFinsetK K)
  let w (P : K[X]) : ℂ := (if hp : P.Monic then v.value P hp else 0)^(n/P.natDegree)
  have hmap (x : E) (_hx : x ∈ (univ : Finset E)) : minpoly K x ∈ T := by
    obtain ⟨hm,hi,hd⟩ := hayes_finite_minpoly_degree_dvd hn hc x
    exact mem_biUnion.mpr ⟨_, Nat.mem_divisors.mpr ⟨hd,hn⟩,
      mem_monicIrredFinsetK.mpr ⟨hm,rfl,hi⟩⟩
  have hT (P : K[X]) (hP : P ∈ T) : P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n := by
    obtain ⟨d,hd,hPd⟩ := mem_biUnion.mp hP
    obtain ⟨hm,hdeg,hi⟩ := mem_monicIrredFinsetK.mp hPd
    exact ⟨hm,hi,hdeg ▸ (Nat.mem_divisors.mp hd).1⟩
  have hw : (∑ x : E, w (minpoly K x)) = ∑ P ∈ T, (P.natDegree:ℂ)*w P := by
    rw [← sum_fiberwise_of_maps_to hmap]
    apply sum_congr rfl
    intro P hP
    have hP' := hT P hP
    calc
      _ = ∑ _x ∈ univ.filter (fun x : E => minpoly K x = P), w P := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, hayes_finite_root_census hc hP'.1 hP'.2.1 hP'.2.2]
  change v.trace n = ∑ x : E, w (minpoly K x)
  rw [hw, MonicWeight.trace]
  have hmaps (P : K[X]) (hP : P ∈ T) : P.natDegree ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(hT P hP).2.2, hn⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro d hd
  have heq : T.filter (fun P => P.natDegree = d) = monicIrredFinsetK K d := by
    ext P
    rw [mem_filter, mem_monicIrredFinsetK]
    constructor
    · rintro ⟨hp,hdeg⟩
      have H := hT P hp
      exact ⟨H.1,hdeg,H.2.1⟩
    · rintro ⟨hm,hdeg,hi⟩
      exact ⟨mem_biUnion.mpr ⟨d,hd,mem_monicIrredFinsetK.mpr ⟨hm,hdeg,hi⟩⟩,hdeg⟩
  rw [heq]
  apply sum_congr rfl
  intro P hp
  have hdeg := (mem_monicIrredFinsetK.mp hp).2.1
  simp only [w, hdeg]

end
end SuperPolyChar2.Part63

end Part63HayesTraceRootCensus

-- Adapted for this bundle from SuperPolyChar2.Part53RayPrincipal. See entry for licenses and changes.
section Part53RayPrincipal
namespace SuperPolyChar2.Part53RayPrincipal
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53RayEuler Part53RaySeries Part53RayPolynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem value_one (M : K[X]) (k : ℕ) {P : K[X]} (hP : P.Monic) :
    rayValue M k (1 : Ray M k →* ℂ) P hP = if IsCoprime P M then 1 else 0 := by
  unfold rayValue point
  rw [← Part46l4.unit_mk_iff M P]
  split_ifs with h
  · rfl
  · rfl

set_option maxHeartbeats 4000000 in
theorem trace_one [CharP K 2] (M : K[X]) (k : ℕ) {n : ℕ} (hn : 0< n) :
    (rayWeight M k (1 : Ray M k →* ℂ)).trace n =
      (qK K:ℂ)^n -
        ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, if P∣M then (d:ℂ) else 0 := by
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℂ))=(qK K:ℂ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℂ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total,←sum_sub_distrib]
  unfold MonicWeight.trace
  apply sum_congr rfl
  intro d hd
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pi⟩ := mem_monicIrredFinsetK.mp hP
  rw [dite_eq_left pm]
  change (d:ℂ)*(rayValue M k 1 P pm)^(n/d) = (d:ℂ)-(if P∣M then (d:ℂ) else 0)
  have pos : 0< n/d := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)
    (Nat.pos_of_mem_divisors hd)
  rw [value_one,pi.coprime_iff_not_dvd]
  by_cases h : P∣M <;> simp [h,pos.ne']

end
end SuperPolyChar2.Part53RayPrincipal

end Part53RayPrincipal

