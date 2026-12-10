import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorContrP3

namespace GoldbachAppendixC

open Finset ChowlaRUON ChowlaRMC
open KcThm26.CM (ScaleConditions Vj VV)

noncomputable section
open Classical

local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
def restrictKernel {ι : Type*} (Q : ι → Prop) (K : ι → ι → ℂ) (i j : ι) : ℂ :=
  if Q i ∧ Q j then K i j else 0

set_option maxHeartbeats 1800000 in
theorem restrict_weightedBound {ι : Type*} [Fintype ι] (Q : ι → Prop)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (K : ι → ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : weightedBound μ K B) : weightedBound μ (restrictKernel Q K) B := by
  let cut (x : ι → ℂ) (i : ι) := if Q i then x i else 0
  have hlen (x : ι → ℂ) : length₂ μ (cut x) ≤ length₂ μ x := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : Q i
    · simp [cut, hi]
    · simpa [cut, hi] using mul_nonneg (hμ i) (sq_nonneg ‖x i‖)
  intro x y
  have he : pairing μ x (matVec (restrictKernel Q K) y) =
      pairing μ (cut x) (matVec K (cut y)) := by
    rw [pairing_double_sum, pairing_double_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : Q i <;> by_cases hj : Q j <;> simp [restrictKernel, cut, hi, hj]
  rw [he]
  exact (h (cut x) (cut y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hlen x) hB) (hlen y)
      (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

set_option maxHeartbeats 1800000 in
def sharpSource (P : KcThm26.CM.MomentParams) (x : P.Space) : Prop :=
  let c := x.1.val.2
  let w := x.1.val.1
  ∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (49/100 : ℝ)⌋₊,
    (P.Y : ℝ) ^ (-(51/100 : ℝ)) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * rrel P.r w)

set_option maxHeartbeats 1800000 in
private theorem unlinked_scale {L Y : ℝ} (hL : 2 ≤ L) (hY : L ^ (2800 : ℝ) ≤ 4 * Y) :
    2 * L ^ (869/200 : ℝ) ≤ Y ∧ Y ^ (-(1:ℝ)/10) ≤ L ^ (-(869/200 : ℝ)) := by
  have hL1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hY44 : L ^ (44:ℝ) ≤ Y := by
    have aux : 4 * L ^ (44:ℝ) ≤ L ^ (2800:ℝ) := calc
      4 * L ^ (44:ℝ) ≤ L ^ (2:ℝ) * L ^ (44:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_two]; nlinarith
      _ = L ^ (2 + 44 : ℝ) := (Real.rpow_add hpos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · calc
      2 * L ^ (869/200 : ℝ) ≤ L ^ 1 * L ^ (869/200 : ℝ) := by
        rw [pow_one]; gcongr
      _ = L ^ (1 + 869/200 : ℝ) := by rw [Real.rpow_add hpos, Real.rpow_one, pow_one]
      _ ≤ L ^ (44 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ ≤ _ := hY44
  · have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos 44) hY44
      (by norm_num : -(1:ℝ)/10 ≤ 0)
    rw [← Real.rpow_mul hpos.le] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))

set_option maxHeartbeats 1800000 in
def birthWeight (u : ℕ → ℂ) (a : ℕ) : ℂ := ∏ p ∈ a.primeFactors, u p

set_option maxHeartbeats 1800000 in
private theorem birthWeight_bound (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H)
    (hcard : P.Jp.card = 7) {d a : ℕ} (ha : a ∈ KcThm26.CM.Ad P.lam P.H P.Jp P.Y d)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ ≤ 2) : ‖birthWeight u a‖ ≤ 128 := by
  obtain ⟨f, hf, haeq⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hinj : Set.InjOn f (P.Jp : Set ℕ) := by
    intro j hj j' hj' he
    by_contra hne
    have h := hf j hj
    have h' := hf j' hj'
    rw [he] at h
    exact KcThm26.CM.ADPARAMS_inInt_disjoint (lam := P.lam) hH hne
      ⟨h.2.2.1, h.2.2.2⟩ ⟨h'.2.2.1, h'.2.2.2⟩
  have hpf := (ADPARAMS_sqfree_prod P.Jp f (fun j hj => (hf j hj).1) hinj).2.1
  rw [← haeq] at hpf
  have hc : a.primeFactors.card ≤ 7 := by rw [hpf, ← hcard]; exact card_image_le
  calc ‖birthWeight u a‖ = ∏ p ∈ a.primeFactors, ‖u p‖ := by simp [birthWeight]
       _ ≤ ∏ _p ∈ a.primeFactors, (2 : ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hu p)
       _ = (2 : ℝ) ^ a.primeFactors.card := by simp
       _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hc
       _ = 128 := by norm_num

set_option maxHeartbeats 1800000 in
private theorem column_bound {ι : Type*} (S : Finset ι) (K : ι → ι → ℂ) (f : ι → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hK : OpBound S K B) (hf : ∀ x ∈ S, ‖f x‖ ≤ 128) :
    OpBound S (fun x y => K x y * f y) (128*B) := by
  intro x y
  have h := hK x (fun j => y j * f j)
  have hsum : (∑ i ∈ S, ∑ j ∈ S, star (x i) * y j * (K i j * f j)) =
      ∑ i ∈ S, ∑ j ∈ S, star (x i) * (y j * f j) * K i j :=
    sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [hsum]
  apply h.trans
  have hy : Real.sqrt (∑ j ∈ S, ‖y j * f j‖ ^ 2) ≤
      128 * Real.sqrt (∑ j ∈ S, ‖y j‖ ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 128), ← Real.sqrt_mul (sq_nonneg (128:ℝ))]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf j hj) 2) (sq_nonneg _)
  calc _ ≤ B * Real.sqrt (∑ i ∈ S, ‖x i‖^2) * (128 * Real.sqrt (∑ j ∈ S, ‖y j‖^2)) :=
          mul_le_mul_of_nonneg_left hy (mul_nonneg hB (Real.sqrt_nonneg _))
       _ = _ := by ring

set_option maxHeartbeats 1800000 in
def birthDiag (P : KcThm26.CM.MomentParams) (m : ℕ) (u : ℕ → ℂ) (x y : P.Space) : ℂ :=
  P.diagMatrix m x y * birthWeight u (KcThm26.CM.MomentParams.incoming x.1.val y.1.val)

set_option maxHeartbeats 1800000 in
private theorem birth_cover (P : KcThm26.CM.MomentParams) (m : ℕ) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hk : P.k = 7) (hV : 0 < VV P.lam P.H P.Jp)
    (u : ℕ → ℂ) (hu : ∀ p, ‖u p‖ ≤ 2) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ j, OpBound (blockSet (P.slots m) j) (P.blockKernel j) B) :
    weightedBound P.weight (birthDiag P m u) (128*B) := by
  let T (j : P.Block) (x y : P.Space) := P.blockKernel j x y * birthWeight u (y.1.val.2 / j.1)
  apply cover_by_values (ι := P.Space) (β := P.Block) (N := (P.Jn+1)^P.k)
    P.weight P.weight_nonneg (P.slots m) (birthDiag P m u) T (pow_pos (Nat.succ_pos _) _)
    (by positivity) (fun x => P.block_degree m x hH hJ)
  · intro j
    apply column_bound _ _ _ hB (hblock j)
    intro y hy
    exact birthWeight_bound P hH (hJ.trans hk)
      (P.in_block_facts (m := m) (x := y) (j := j) ((mem_blockSet (P.slots m) j y).mp hy) hH).2.2.1 u hu
  · intro x y
    unfold birthDiag
    rw [← mul_assoc, P.cover_entry m x y hH hV, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hboth : j ∈ P.slots m x ∧ j ∈ P.slots m y
    · simp only [coveredValue, ite_eq_left hboth, T]
      by_cases hc : Nat.Coprime (x.1.val.2 / j.1) (y.1.val.2 / j.1)
      · have hd : j.1 = KcThm26.CM.MomentParams.divisor x.1.val y.1.val :=
          congrArg (@Prod.fst ℕ (Finset Point × P.Memory))
            (P.block_edge (m := m) (x := x) (y := y) (j := j) hH hboth.1 hboth.2 hc).2
        simp only [KcThm26.CM.MomentParams.incoming, ← hd, mul_assoc]
      · have hz : P.blockKernel j x y = 0 := by
          simp [KcThm26.CM.MomentParams.blockKernel, KcThm26.CM.MomentParams.blockCoords,
            KcThm26.CM.unlinkKernel, hc]
        simp [hz]
    · simp [coveredValue, hboth]

set_option maxHeartbeats 1800000 in
theorem sharp_unlinked_birth_seven (η ψ : ℝ → ℝ) (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : KcThm26.CM.MomentParams),
      P.η = η → P.ψ = ψ → P.k = 7 → P.A = (869/200 : ℝ) → 4 ≤ P.H →
      ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
      (∀ j ∈ P.Jp, (1:ℝ)/30 ≤ Vj P.lam P.H j) → 2 ≤ LL P.H →
      LL P.H ^ (2800 : ℝ) ≤ 4 * (P.Y : ℝ) →
      Real.log (P.Y : ℝ) ≤ 4 * LL P.H ^ (1/1000 : ℝ) →
      ∀ m u, (∀ p, ‖u p‖ ≤ 2) → weightedBound P.weight (restrictKernel (sharpSource P) (birthDiag P m u))
        (C * LL P.H ^ (-(769/200 : ℝ))) := by
  obtain ⟨C, hC, hbase⟩ := KcThm26.CM.unlinked_main (A₀ := 869/200) (by norm_num)
    7 η hη ψ hψ hsupp
  refine ⟨128*(10*C), by positivity, ?_⟩
  intro P hηP hψP hk hA hH sc hv hL hY hlog m u hu
  let L := LL P.H
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨hbig, hsmall⟩ := unlinked_scale hL hY
  have hV : 0 < VV P.lam P.H P.Jp := Finset.prod_pos fun j hj => by linarith [hv j hj]
  have hn : 0 ≤ 10*C * L ^ (-(769/200:ℝ)) := by positivity
  rw [mul_assoc]
  refine restrict_weightedBound _ _ P.weight_nonneg _ (mul_nonneg (by norm_num) hn) ?_
  apply birth_cover P m hH sc.card hk hV u hu hn
  intro j
  apply P.assembled_block_bound m hH sc.dOne hn _ j
  intro d _ hd _ v hv'
  have hyp := hbase P.lam P.H hH P.Jp (sc.card.trans hk) hv P.M P.N₀ P.Y P.D
    sc.yOne (Real.one_le_rpow hL1 (by norm_num)) hbig sc.dOne P.s sc.sRange P.t P.r
    sc.rRange d hd v hv'
  apply OpBound.mono (N := C * (L ^ (-(869/200:ℝ)) + (P.Y:ℝ) ^ (-(1:ℝ)/10)) *
    (Real.log (P.Y:ℝ) + 1))
  · intro f g
    simpa only [KcThm26.CM.unlinkKernel, hA, hηP, hψP, det, Finset.sum_filter,
      mul_ite, mul_zero, mul_assoc] using hyp f g
  · have hy1 : (1:ℝ) ≤ P.Y := by exact_mod_cast sc.yOne
    have h1 := Real.one_le_rpow hL1 (by norm_num : 0 ≤ (1/1000:ℝ))
    have hlog' : Real.log (P.Y:ℝ) + 1 ≤ 5 * L ^ (1/1000:ℝ) := by change _ ≤ 5 * LL P.H ^ _; linarith
    calc
      _ ≤ C * (L ^ (-(869/200:ℝ)) + L ^ (-(869/200:ℝ))) * (5 * L ^ (1/1000:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hC.le) hlog'
          (by linarith [Real.log_nonneg hy1]) (by positivity)
      _ = 10*C * L ^ (-(869/200:ℝ) + 1/1000) := by rw [Real.rpow_add hLp]; ring
      _ ≤ 10*C * L ^ (-(769/200:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by positivity)

set_option maxHeartbeats 1800000 in
theorem sharp_unlinked_seven (η ψ : ℝ → ℝ) (hη : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ u, 5 ≤ |u| → ψ u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : KcThm26.CM.MomentParams),
      P.η = η → P.ψ = ψ → P.k = 7 → P.A = (869/200 : ℝ) → 4 ≤ P.H →
      ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
      (∀ j ∈ P.Jp, (1:ℝ)/30 ≤ Vj P.lam P.H j) → 2 ≤ LL P.H →
      LL P.H ^ (2800 : ℝ) ≤ 4 * (P.Y : ℝ) →
      Real.log (P.Y : ℝ) ≤ 4 * LL P.H ^ (1/1000 : ℝ) →
      ∀ m, weightedBound P.weight (restrictKernel (sharpSource P) (P.diagMatrix m))
        (C * LL P.H ^ (-(769/200 : ℝ))) := by
  obtain ⟨C, hC, h⟩ := sharp_unlinked_birth_seven η ψ hη hψ hsupp
  refine ⟨C, hC, ?_⟩
  intro P hηP hψP hk hA hH sc hv hL hY hlog m
  have he : birthDiag P m (fun _ => (1 : ℂ)) = P.diagMatrix m := by
    funext x y
    simp only [birthDiag, birthWeight, Finset.prod_const_one, mul_one]
  rw [← he]
  exact h P hηP hψP hk hA hH sc hv hL hY hlog m (fun _ => (1 : ℂ)) (fun _ => by norm_num)

end
end GoldbachAppendixC
