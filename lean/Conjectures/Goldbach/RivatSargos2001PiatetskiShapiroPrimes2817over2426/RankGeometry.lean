import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankCoefficients
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FactorGrouping

/-! Classification of active coordinate boxes at the genuine fifth-root cutoff. -/
namespace RivatSargos2001
open Finset
noncomputable section

private theorem hb_group_logs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, 1 ≤ d i) (mark : ι → Prop) (j : ι) (hj : ¬mark j)
    {α Y C : ℝ} (ha : 1/10 ≤ α) (ha' : α ≤ 1/6) (hY : 1 < Y)
    (h1 : (∏ i, d i) ≤ Y) (hC : Y ≤ C*(∏ i, d i)) (hm : ∀ i, mark i → d i ≤ Y^(1/5:ℝ)) :
    (∃ u : Finset ι, Y^α ≤ C*(∏ i ∈ u, d i) ∧ (∏ i ∈ u, d i) ≤ Y^(2*α)) ∨
    (∃ i, ¬mark i ∧ Y^(2*α) ≤ C*d i ∧ d i ≤ Y^(1/3:ℝ)) ∨
    (∃ i, ¬mark i ∧ Y^((1-α)/2) ≤ C*d i) := by
  let D := ∏ i, d i
  let R := Y/D
  have hdp (i) : 0 < d i := zero_lt_one.trans_le (hd i)
  have hD : 0 < D := prod_pos (fun i _ => hdp i)
  have hYp := zero_lt_one.trans hY
  have hR : 1 ≤ R := (one_le_div hD).mpr h1
  have hRC : R ≤ C := (div_le_iff₀ hD).mpr hC
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let v := fun i => if i=j then R*d i else d i
  have hv1 (i) : 1 ≤ v i := by
    dsimp only [v]; split_ifs
    · exact one_le_mul_of_one_le_of_one_le hR (hd i)
    · exact hd i
  have hvp (i) : 0 < v i := zero_lt_one.trans_le (hv1 i)
  have hprod (u : Finset ι) :
      (∏ i ∈ u, v i) = (if j ∈ u then R else 1)*(∏ i ∈ u, d i) := by
    have hv (i) : v i = (if i=j then R else 1)*d i := by dsimp only [v]; split_ifs <;> simp
    simp only [hv,prod_mul_distrib,prod_ite_eq']
  have hvY : (∏ i, v i)=Y := by
    rw [hprod,ite_eq_left (mem_univ j)]
    change Y/D*D=Y
    field_simp
  let w := fun i => Real.log (v i)/Real.log Y
  have hYlog := Real.log_pos hY
  have hsum (u : Finset ι) : ∑ i ∈ u, w i = Real.log (∏ i ∈ u, v i)/Real.log Y := by
    dsimp only [w]; rw [←sum_div,Real.log_prod (fun i _ => (hvp i).ne')]
  have hwm (i) (h : mark i) : w i ≤ 1/5 := by
    have hij : i≠j := by rintro rfl; exact hj h
    apply (div_le_iff₀ hYlog).mpr
    have hle := Real.log_le_log (hdp i) (hm i h)
    rw [Real.log_rpow hYp] at hle
    simpa only [v,ite_eq_right hij] using hle
  have hgrp := heath_brown_factor_grouping univ w mark ha ha'
    (fun i _ => div_nonneg (Real.log_nonneg (hv1 i)) hYlog.le)
    (by rw [hsum,hvY,div_self hYlog.ne']) (fun i _ h => hwm i h)
  have hrpow (u : Finset ι) : Y^(∑ i ∈ u, w i)=∏ i ∈ u, v i := by
    rw [hsum,Real.rpow_def_of_pos hYp]
    rw [show Real.log Y*(Real.log (∏ i ∈ u, v i)/Real.log Y)=Real.log (∏ i ∈ u, v i) by field_simp]
    exact Real.exp_log (prod_pos (fun i _ => hvp i))
  have hcomp (u : Finset ι) : (∏ i ∈ u, d i) ≤ (∏ i ∈ u, v i) ∧
      (∏ i ∈ u, v i) ≤ C*(∏ i ∈ u, d i) := by
    rw [hprod]
    have hp := (prod_pos (s := u) (fun i _ => hdp i)).le
    by_cases h : j ∈ u
    · rw [ite_eq_left h]
      exact ⟨le_mul_of_one_le_left hp hR,mul_le_mul_of_nonneg_right hRC hp⟩
    · simp only [ite_eq_right h,one_mul,le_refl,true_and]
      exact le_mul_of_one_le_left hp (hR.trans hRC)
  have hlo (u : Finset ι) (b : ℝ) (h : b ≤ ∑ i ∈ u, w i) : Y^b ≤ C*(∏ i ∈ u, d i) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hY.le h
    rw [hrpow] at hh
    exact hh.trans (hcomp u).2
  have hhi (u : Finset ι) (b : ℝ) (h : (∑ i ∈ u, w i) ≤ b) : (∏ i ∈ u, d i) ≤ Y^b := by
    have hh := Real.rpow_le_rpow_of_exponent_le hY.le h
    rw [hrpow] at hh
    exact (hcomp u).1.trans hh
  rcases hgrp with ⟨u,_,hl,hu⟩|⟨i,_,hi,hl,hu⟩|⟨i,_,hi,hl⟩
  · exact Or.inl ⟨u,hlo u _ hl,hhi u _ hu⟩
  · right; left
    exact ⟨i,hi,by simpa using hlo {i} _ (by simpa using hl.le),by simpa using hhi {i} _ (by simpa using hu)⟩
  · right; right
    exact ⟨i,hi,by simpa using hlo {i} _ (by simpa using hl)⟩

/-- The finite geometry returned for a box. For Type I the index is always a
free coordinate and its weight is the original logarithm or the unit weight. -/
def hbBoxTypes {r s : ℕ} (ef : FactorTuple r s) (X : ℕ) (α : ℝ) : Prop :=
  (∃ u, (X:ℝ)^α ≤ 65536*(hbHead ef u:ℝ) ∧ (hbHead ef u:ℝ) ≤ 32*(X:ℝ)^(2*α)) ∨
  (∃ i : Fin (r+s), r ≤ i.val ∧ (X:ℝ)^(2*α) ≤ 65536*(2:ℝ)^(hbExp ef i) ∧
    (2:ℝ)^(hbExp ef i) ≤ 32*(X:ℝ)^(1/3:ℝ)) ∨
  (∃ i : Fin (r+s), r ≤ i.val ∧ (X:ℝ)^((1-α)/2) ≤ 65536*(2:ℝ)^(hbExp ef i))

theorem hb_active_box_types {r s : ℕ} (ef : FactorTuple r s) (hs : 1 ≤ s) (hd : r+s ≤ 10)
    {X k : ℕ} (hX : 2 ≤ X) (hk : k ∈ Ioc (X/2) X) (hn : hbCoeff (fifthRootCut X) ef univ k ≠ 0)
    {α : ℝ} (ha : 1/10 ≤ α) (ha' : α ≤ 1/6) : hbBoxTypes ef X α := by
  let z := fifthRootCut X
  let Y := (z:ℝ)^5
  let d := fun i => (2:ℝ)^(hbExp ef i)
  have hhead (u : Finset (Fin (r+s))) : (hbHead ef u:ℝ) = ∏ i ∈ u, d i := by simp [hbHead,d]
  obtain ⟨hL,hU,hmark⟩ := hbCoeff_support (fifthRootCut X) ef univ hn
  rw [card_fin] at hU
  have hXr : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hYr : (X:ℝ) ≤ Y := by dsimp [Y,z]; exact_mod_cast fifthRootCut_pow X
  have hY : 1 < Y := by linarith
  have hYX : Y ≤ 32*(X:ℝ) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (fifthRootCut_le (by omega : 1 ≤ X)) 5
    rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg X),show (1/5:ℝ)*(5:ℕ)=1 by norm_num,Real.rpow_one] at h
    dsimp [Y,z]; norm_num at h ⊢; exact h
  have hDx : (∏ i, d i) ≤ Y := by
    rw [←hhead]
    exact (show (hbHead ef univ:ℝ) ≤ X by exact_mod_cast hL.trans (mem_Ioc.mp hk).2).trans hYr
  have hsmall : (X:ℝ) ≤ 2048*(∏ i, d i) := by
    rw [←hhead]
    have hpow := pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ)) hd
    have hm := Nat.mul_le_mul_right (hbHead ef univ) hpow
    have hk' := (mem_Ioc.mp hk).1
    exact_mod_cast (show X ≤ 2048*hbHead ef univ by norm_num at hm; omega)
  have hbig : Y ≤ 65536*(∏ i, d i) := by linarith
  let j : Fin (r+s) := Fin.natAdd r (⟨0,hs⟩ : Fin s)
  have hYrt : Y^(1/5:ℝ)=(z:ℝ) := by
    dsimp only [Y]; rw [←Real.rpow_natCast (x := (z:ℝ)) (n := 5),←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hc := hb_group_logs d (fun _ => one_le_pow₀ (by norm_num)) (fun i => i.val<r) j
    (by simp [j]) ha ha' hY hDx hbig (fun i hi => by
      rw [hYrt]; dsimp [d,z]; exact_mod_cast hmark i (mem_univ i) hi)
  have hLo (b : ℝ) (hb : 0≤b) : (X:ℝ)^b ≤ Y^b := Real.rpow_le_rpow (Nat.cast_nonneg _) hYr hb
  have hHi (b : ℝ) (hb : 0≤b) (hb' : b≤1) : Y^b ≤ 32*(X:ℝ)^b := by
    have h := Real.rpow_le_rpow (by linarith : 0≤Y) hYX hb
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(32:ℝ)) hb').trans_eq (Real.rpow_one _)) (by positivity))
  rcases hc with ⟨u,h1,h2⟩|⟨i,hi,h1,h2⟩|⟨i,hi,h1⟩
  · left; refine ⟨u,?_,?_⟩ <;> rw [hhead]
    · exact (hLo _ (by linarith)).trans h1
    · exact h2.trans (hHi _ (by linarith) (by linarith))
  · right; left
    exact ⟨i,Nat.le_of_not_gt hi,(hLo _ (by linarith)).trans h1,h2.trans (hHi _ (by norm_num) (by norm_num))⟩
  · right; right
    exact ⟨i,Nat.le_of_not_gt hi,(hLo _ (by linarith)).trans h1⟩

end
end RivatSargos2001
