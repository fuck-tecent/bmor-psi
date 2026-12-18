import Conjectures.TriangleLogSaving.Pr08.Recovery
import Mathlib.NumberTheory.Chebyshev

/- The weighted mean estimate and prime-power decomposition are from
   lixiang90 and contributors, AnalyticNumberTheory, Apache-2.0,
   via the community LixiangGoldbachExceptionalSet modules.
   The lower-tail argument here allows positive but insufficient counts. -/
namespace BuyiPr08

namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical ArithmeticFunction.vonMangoldt Asymptotics

def weighted (n : ℕ) := ∑ i ∈ Icc 1 (n-1), Λ i * Λ (n-i)

def residual (i : ℕ) : ℝ := if i.Prime then 0 else Λ i

theorem residual_nonneg (i : ℕ) : 0 ≤ residual i := by
  unfold residual
  split
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem residual_bound {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 1 (n-1), residual i) ≤ 2 * Real.sqrt n * Real.log n := by
  have h := Chebyshev.psi_sub_theta_le (x := n) (by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter] at h
  have hs : Icc 1 (n-1) ⊆ Ioc 0 n := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact mem_Ioc.mpr ⟨l,by omega⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => residual_nonneg i)) ?_
  simpa only [residual,ite_not] using h

theorem remove_powers {n : ℕ} (hn : 2 ≤ n) :
    weighted n ≤ ((ordered n).card:ℝ)*(Real.log n)^2 +
      4*Real.sqrt n*(Real.log n)^2 := by
  let J := Icc 1 (n-1)
  let L := Real.log n
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsub (i : ℕ) (hi : i ∈ J) : n-i ∈ J := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hlog (i : ℕ) (hi : i ∈ J) : Λ i ≤ L := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast l) (by exact_mod_cast (show i ≤ n by omega)))
  have hrev : (∑ i ∈ J, residual (n-i)) = ∑ i ∈ J, residual i := by
    refine sum_bij (fun i _ => n-i) hsub ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      have := (mem_Icc.mp hi).2
      have := (mem_Icc.mp hj).2
      omega
    · intro j hj
      exact ⟨n-j,hsub j hj,by have := (mem_Icc.mp hj).2; omega⟩
  have hp : (J.filter fun i => i ∈ ordered n) ⊆ ordered n :=
    fun _ hi => (mem_filter.mp hi).2
  have hpart : (∑ i ∈ J, if i ∈ ordered n then L^2 else 0) ≤
      ((ordered n).card:ℝ)*L^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hp)) (sq_nonneg _)
  have hpair (i : ℕ) (hi : i ∈ J) : Λ i * Λ (n-i) ≤
      (if i ∈ ordered n then L^2 else 0) + (residual i+residual (n-i))*L := by
    have ha := hlog i hi
    have hb := hlog (n-i) (hsub i hi)
    have hr := mul_nonneg (add_nonneg (residual_nonneg i) (residual_nonneg (n-i))) hL
    have hf : 0 ≤ (if i ∈ ordered n then L^2 else 0) := by split <;> positivity
    by_cases hi' : i.Prime
    · by_cases hj : (n-i).Prime
      · have hm : i ∈ ordered n :=
          mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega),hi',hj⟩
        simp only [hm,↓reduceIte,sq L]
        exact le_add_of_le_of_nonneg
          (mul_le_mul ha hb ArithmeticFunction.vonMangoldt_nonneg hL) hr
      · refine le_add_of_nonneg_of_le hf ?_
        rw [show residual (n-i) = Λ (n-i) by simp [residual,hj], mul_comm (Λ i)]
        exact mul_le_mul (le_add_of_nonneg_left (residual_nonneg i)) ha
          ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (residual_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    · refine le_add_of_nonneg_of_le hf ?_
      rw [show residual i = Λ i by simp [residual,hi']]
      exact mul_le_mul (le_add_of_nonneg_right (residual_nonneg _)) hb
        ArithmeticFunction.vonMangoldt_nonneg (add_nonneg ArithmeticFunction.vonMangoldt_nonneg (residual_nonneg _))
  have hr : (∑ i ∈ J, residual i) ≤ 2*Real.sqrt n*L := residual_bound (by omega)
  refine (sum_le_sum hpair).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,hrev]
  refine add_le_add hpart ?_
  change _ ≤ 4*Real.sqrt n*L^2
  nlinarith [mul_le_mul_of_nonneg_right hr hL]

end
end Subtable

namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical Asymptotics

def dev (S : ℕ → ℝ) (n : ℕ) := |weighted n - S n * (n-1:ℕ)|

def MeanInput (S : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, (fun N : ℕ => ∑ n ∈ Ioc 0 N, dev S n) =O[atTop]
    (fun N : ℕ => (N:ℝ)^2/(Real.log N)^j)

def LowerInput (S : ℕ → ℝ) : Prop := ∀ n : ℕ, Even n → 2 ≤ n → 1 ≤ S n

def Sparse (P : ℕ → Prop) : Prop :=
  ∀ A : ℕ, (fun N : ℕ => (((evens N).filter P).card:ℝ)) =O[atTop]
    (fun N : ℕ => (N:ℝ)/(Real.log N)^A)

theorem slow_scale (j : ℕ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log n)^j ≤ Real.sqrt n := by
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := K)).mul ho).eventually (gt_mem_nhds (by simp : K*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n h hn
  change K*((Real.log n)^(j:ℝ)/(n:ℝ)^(1/2:ℝ)) < 1 at h
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,← mul_div_assoc,
    div_lt_one (Real.sqrt_pos.mpr (by exact_mod_cast hn))] at h
  exact h.le

theorem residual_small {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 4*Real.sqrt n*(Real.log n)^2 + 1 ≤ b*n := by
  filter_upwards [slow_scale 2 (5/b),eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with n hs hn hl
  change 1 ≤ Real.log n at hl
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt hnn
  have h1 := one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hl (n:=2))
  rw [div_mul_eq_mul_div,div_le_iff₀ hb] at hs
  have h2 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg n)
  rw [← mul_assoc (Real.sqrt n) (Real.sqrt n),← sq,Real.sq_sqrt (by positivity)] at h2
  nlinarith

theorem gap_large {S : ℕ → ℝ} (hs : LowerInput S) {a : ℝ} (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ¬ enough a n → (1-a)/2*n ≤ dev S n := by
  filter_upwards [residual_small (show 0 < (1-a)/2 by linarith),
    eventually_ge_atTop (2:ℕ)] with n h hn he hbad
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hp := (lt_div_iff₀ (pow_pos hL 2)).mp (lt_of_not_ge hbad)
  have h0 := mul_le_mul_of_nonneg_right (hs n he hn) (Nat.cast_nonneg (α:=ℝ) (n-1))
  refine le_trans ?_ (neg_le_abs (weighted n - S n*(n-1:ℕ)))
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h0 ⊢
  linarith [remove_powers hn]

end
end Subtable

namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical Asymptotics

theorem separate_gap {N : ℕ} {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    {S : ℕ → ℝ} {P : ℕ → Prop}
    (h : ∀ n : ℕ, t < n → Even n → P n → b*n ≤ dev S n) :
    (((evens N).filter P).card:ℝ) ≤
      t + (∑ n ∈ Ioc 0 N, dev S n)/(b*t) := by
  let E := (evens N).filter P
  let F := E.filter fun i : ℕ => (i:ℝ) ≤ t
  let G := E.filter fun i : ℕ => ¬(i:ℝ) ≤ t
  have hf : F ⊆ Ioc 0 ⌊t⌋₊ := by
    intro i hi
    obtain ⟨he,hi⟩ := mem_filter.mp hi
    have h0 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    exact mem_Ioc.mpr ⟨by omega,(Nat.le_floor_iff ht.le).mpr hi⟩
  have hf' : (F.card:ℝ) ≤ t := by
    have h0 := card_le_card hf
    rw [Nat.card_Ioc,Nat.sub_zero] at h0
    exact le_trans (Nat.cast_le.mpr h0) (Nat.floor_le ht.le)
  have hg : G ⊆ Ioc 0 N := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
    exact mem_Ioc.mpr ⟨by omega,h2⟩
  have hm (i : ℕ) (hi : i ∈ G) : b*t ≤ dev S i := by
    obtain ⟨he,hi⟩ := mem_filter.mp hi
    obtain ⟨hh,hp⟩ := mem_filter.mp he
    have hgt := lt_of_not_ge hi
    exact (mul_le_mul_of_nonneg_left hgt.le hb.le).trans (h i hgt (mem_filter.mp hh).2 hp)
  have hg' : (G.card:ℝ) ≤ (∑ n ∈ Ioc 0 N, dev S n)/(b*t) := by
    apply (le_div_iff₀ (mul_pos hb ht)).mpr
    calc
      _ = ∑ _i ∈ G, b*t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ G, dev S i := sum_le_sum hm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => abs_nonneg _)
  have hs : F.card + G.card = E.card := card_filter_add_card_filter_not _
  change (E.card:ℝ) ≤ _
  rw [← hs,Nat.cast_add]
  exact add_le_add hf' hg'

theorem sparse_of_gap {S : ℕ → ℝ} (hm : MeanInput S) {P : ℕ → Prop}
    {b : ℝ} (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, Even n → P n → b*n ≤ dev S n) : Sparse P := by
  intro A
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,hbound⟩ := (hm (2*A)).exists_pos
  apply Asymptotics.IsBigO.of_bound (1+C/b)
  filter_upwards [slow_scale A B,hbound,eventually_ge_atTop (2:ℕ)] with N hs he hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hcut : (B:ℝ) ≤ (N:ℝ)/(Real.log N)^A :=
    (le_div_iff₀ (by positivity)).mpr (hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hN)))
  have hN0 : 0 < (N:ℝ) := by linarith
  have he' : 0 ≤ ∑ i ∈ Ioc 0 N, dev S i := sum_nonneg (fun _ _ => abs_nonneg _)
  have ht := separate_gap (N:=N) (t:=(N:ℝ)/(Real.log N)^A) (P:=P) (S:=S)
    (by positivity) hb (fun n hn => hB n (by exact_mod_cast (hcut.trans hn.le)))
  rw [Real.norm_of_nonneg he',Real.norm_of_nonneg (by positivity)] at he
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  refine ht.trans ?_
  calc
    _ ≤ (N:ℝ)/(Real.log N)^A + (C*((N:ℝ)^2/(Real.log N)^(2*A)))/
        (b*((N:ℝ)/(Real.log N)^A)) := by gcongr
    _ = _ := by rw [mul_comm 2 A,pow_mul]; field_simp

theorem sparse_enough {S : ℕ → ℝ} (hm : MeanInput S) (hs : LowerInput S)
    {a : ℝ} (ha : a < 1) : Sparse (fun n => ¬ enough a n) :=
  sparse_of_gap hm (by linarith : 0 < (1-a)/2) (gap_large hs ha)

end
end Subtable

namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical Asymptotics

def FastRecovery : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/2 → ∀ δ : ℝ, 0 < δ → ∀ B : ℕ,
    Sparse (fun n => n < B ∨ ¬ goodSizes η δ n)

theorem fast_recovery {S : ℕ → ℝ} (hm : MeanInput S) (hs : LowerInput S)
    (H : SieveMoment.HB) : FastRecovery := by
  intro η he hh δ hd B
  have hpos : (0:ℝ) < 1/2 := by norm_num
  apply sparse_of_gap hm (b:=(1-1/2)/2) (by norm_num)
  filter_upwards [gap_large hs (show (1:ℝ)/2 < 1 by norm_num), many hpos,
    uniform_on_thick (show (0:ℝ) < 1/2/4 by norm_num) H he hh hd,
    eventually_ge_atTop B] with n hgap hm' hu hb
  intro hev hp
  exact hgap hev (fun hg => hp.elim (not_lt.mpr hb) (fun hbad => hbad (hu (hm' hg).1)))

theorem bulk_from_mean {S : ℕ → ℝ} (hm : MeanInput S) (hs : LowerInput S) :
    GoldbachBulk := by
  refine ⟨1/2,by norm_num,fun ε he => ?_⟩
  obtain ⟨C,hC,h⟩ := (sparse_enough hm hs (by norm_num : (1:ℝ)/2 < 1) 1).exists_pos
  filter_upwards [h,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_gt_atTop (C/ε))] with N hN hn hl
  change C/ε < Real.log N at hl
  have hl' := (div_lt_iff₀ he).mp hl
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  rw [pow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hN
  have hbound' : C * ((N:ℝ)/Real.log N) < ε*N := by
    rw [← mul_div_assoc,div_lt_iff₀ hL]
    nlinarith [mul_lt_mul_of_pos_right hl' hn0]
  have hh := lt_of_le_of_lt hN hbound'
  convert hh using 3
  ext i
  simp only [mem_filter]

theorem quantitative {S : ℕ → ℝ} (hm : MeanInput S) (hs : LowerInput S)
    (H : SieveMoment.HB) :
    FastRecovery ∧ SizeDensity ∧ PR08 :=
  ⟨fast_recovery hm hs H, main (bulk_from_mean hm hs) H⟩

theorem via_community (W S : ℕ → ℝ)
    (eqW : ∀ n : ℕ, W n = weighted n)
    (pos : ∀ {n : ℕ}, Even n → 2 ≤ n → 1 ≤ S n)
    (avg : ∀ j : ℕ, (fun N : ℕ => ∑ n ∈ Ioc 0 N, |W n - S n * (n-1:ℕ)|) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(Real.log N)^j))
    (H : SieveMoment.HB) : FastRecovery ∧ SizeDensity ∧ PR08 := by
  have hm : MeanInput S := by
    intro j
    unfold dev
    rw [← funext eqW]
    exact avg j
  exact quantitative hm (fun _ => pos) H

end
end Subtable

end BuyiPr08
