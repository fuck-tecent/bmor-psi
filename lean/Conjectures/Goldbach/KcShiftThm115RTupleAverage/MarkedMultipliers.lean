import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Struct
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MultiplierScale

open Finset Filter KcShiftTII

namespace KcShiftTuple

noncomputable def markLambda (B Q : ℝ) (n : ℕ) : ℝ := (7:ℝ)^(n-1)*B*Real.log (Real.log Q)

private theorem admissible {k : ℕ} {B Q : ℝ} (hB : 0 < B) (hQ : 1 < Real.log Q) :
    KcShiftTII.F.Adm k (markLambda B Q) := by
  constructor
  · simpa [markLambda] using mul_pos hB (Real.log_pos hQ)
  · intro i hi _
    have h : i = i-1+1 := by omega
    simp only [markLambda, Nat.add_sub_cancel]
    nth_rewrite 2 [h]
    rw [pow_succ]; ring_nf; rfl

private theorem mark_exp {B Q : ℝ} (hL : 0 < Real.log Q) {k : ℕ} (i : Fin k) :
    Real.exp (markLambda B Q (i+1)) = (Real.log Q)^((7:ℝ)^(i:ℕ)*B) := by
  simp only [markLambda,Nat.add_sub_cancel,Real.rpow_def_of_pos hL,mul_comm (Real.log _)]

theorem multiplier_marked {k : ℕ} {B Q x : ℝ} (hB : 2 ≤ B) (hL : 4 ≤ Real.log Q)
    (hcap : multiplierHeight k B Q ≤ 5*x) (N : ℤ) {a : ℕ} (ha : a ∈ multiplierSet k B Q) :
    a ∈ Aset x N k (markLambda B Q) := by
  classical
  obtain ⟨hap,hab⟩ := multiplier_height_mem ha (by linarith)
  have ham : a ≤ ⌊5*x⌋₊+N.natAbs := (Nat.le_floor (hab.trans hcap)).trans (Nat.le_add_right _ _)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hap,ham⟩,?_⟩
  apply (KcThm26.BadB.Sh.inA_iff_prod_s (fun _ _ hij => KcShiftTII.F.markSet_disjoint
    (admissible (by linarith : 0 < B) (by linarith : 1 < Real.log Q)) hij) a).mpr
  obtain ⟨f,hp,hf,he⟩ := (mem_filter.mp ha).2
  refine ⟨f,fun i => ?_,he⟩
  have hd : f i ∣ a := he ▸ dvd_prod_of_mem f (mem_univ i)
  let y := (Real.log Q)^((7:ℝ)^(i:ℕ)*B)
  have hy : 4 ≤ y := hL.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log Q)
      (show 1 ≤ (7:ℝ)^(i:ℕ)*B by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := (i:ℕ))]))
  have h₁ : 2*y < f i := (hf i).1
  have h₂ : (f i:ℝ) ≤ 4*y := (hf i).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hp i).one_le,(Nat.le_of_dvd hap hd).trans ham⟩,hp i,?_,?_⟩
  · rw [mark_exp (by linarith)]
    change y < f i; linarith
  · rw [two_mul,Real.exp_add,mark_exp (by linarith)]
    change (f i:ℝ) ≤ y*y
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (le_trans (by norm_num) hy : 0 ≤ y)]

private theorem band_mass : ∀ᶠ y : ℝ in atTop, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ y^2) → ∑ p ∈ S, 1/(p:ℝ) ≤ 1 := by
  classical
  obtain ⟨D,hD,hh⟩ := KcLem72Hunt.band_bound
  have hlog := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)
  have hgap : 0 < 1-Real.log 2 := by linarith
  filter_upwards [eventually_ge_atTop (4:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (D/(1-Real.log 2)))] with y hy hdy
  intro S hs
  let P := (range (⌊y^2⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ y < (p:ℝ))
  have hm (p : ℕ) : p ∈ P ↔ p.Prime ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ y^2 := by
    simp only [P,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (sq_nonneg y)]
    tauto
  have h := (abs_le.mp (hh y hy P hm)).2
  have hout : D / Real.log y ≤ 1-Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by linarith))).mpr (by linarith [(div_le_iff₀ hgap).mp hdy])
  calc _ ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_le_sum_of_subset_of_nonneg (fun p hp => (hm p).mpr (hs p hp)) (fun _ _ _ => by positivity)
       _ ≤ ∑ p ∈ P, 1/(p:ℝ) * (((p:ℝ)-1)/((p:ℝ)-2)) := by
         apply sum_le_sum
         intro p hp
         have hp' := ((hm p).mp hp).2.1
         apply le_mul_of_one_le_right (by positivity)
         exact (one_le_div (by linarith)).mpr (by linarith)
       _ ≤ 1 := by linarith

theorem multiplier_mass (k : ℕ) {B : ℝ} (hB : 2 ≤ B) (N : ℤ) :
    ∀ᶠ Q : ℝ in atTop, ∀ x : ℝ, multiplierHeight k B Q ≤ 5*x →
      0 < Vmass x N k (markLambda B Q) ∧ Vmass x N k (markLambda B Q) ≤ 1 := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.mp band_mass
  obtain ⟨C,hC,hcard⟩ := multiplier_family_card k hB
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 T)),hcard] with Q hL hcard
  intro x hcap
  have hl := (le_max_left _ _).trans hL
  have hL0 : 0 < Real.log Q := by linarith
  have hn : (multiplierSet k B Q).Nonempty := by
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero] at hcard
    exact (Real.rpow_pos_of_pos hL0 _).not_ge hcard
  obtain ⟨a,ha⟩ := hn
  have hma := (mem_filter.mp (multiplier_marked hB hl hcap N ha)).2
  obtain ⟨f,hf,_⟩ := (KcThm26.BadB.Sh.inA_iff_prod_s (fun _ _ hij => KcShiftTII.F.markSet_disjoint
    (admissible (by linarith : 0 < B) (by linarith : 1 < Real.log Q)) hij) a).mp hma
  constructor
  · apply prod_pos
    intro i _
    apply sum_pos' (fun _ _ => by positivity)
    exact ⟨f i,hf i,one_div_pos.mpr (by exact_mod_cast (mem_filter.mp (hf i)).2.1.pos)⟩
  · apply prod_le_one₀ (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    intro i _
    let y := Real.exp (markLambda B Q (i+1))
    have hy : Real.log Q ≤ y := by
      dsimp only [y]; rw [mark_exp hL0]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log Q)
        (show 1 ≤ (7:ℝ)^(i:ℕ)*B by nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := (i:ℕ))])
    apply hT y (((le_max_right _ _).trans hL).trans hy)
    intro p hp
    obtain ⟨_,hh,hl,hu⟩ := mem_filter.mp hp
    exact ⟨hh,hl,by simpa only [y,two_mul,Real.exp_add,pow_two] using hu⟩

end KcShiftTuple
