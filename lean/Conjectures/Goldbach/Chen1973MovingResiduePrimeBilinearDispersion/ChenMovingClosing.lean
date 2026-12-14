import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingClosingDefs
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem finalMass_crude (X Q : ℕ) (S : Finset ℕ) (β : ℕ→ℝ) (hb : ∀m,|β m|≤1) :
    finalMass X Q S β ≤ (Q:ℝ)*(S.card:ℝ)*(2*(X:ℝ)) := by
  have each (p:ℕ) (V:Finset ℕ) (hV:V ⊆ Icc 1 ((X-1)/p)) : |∑m∈V,β m|≤X := calc
    _ ≤ ∑m∈V,|β m| := abs_sum_le_sum_abs ..
    _ ≤ ∑_m∈V,1 := sum_le_sum (fun m _=>hb m)
    _ = (V.card:ℝ) := by simp
    _ ≤ X := by
      exact_mod_cast (calc V.card ≤ (Icc 1 ((X-1)/p)).card := card_le_card hV
                          _ ≤ (X-1)/p := by simp
                          _ ≤ X-1 := Nat.div_le_self ..
                          _ ≤ X := Nat.sub_le ..)
  have row (d p : ℕ) (hd : 0<d) : |finalDiff X d p β|≤2*(X:ℝ) := by
    have hφ : (1:ℝ) ≤ d.totient := by exact_mod_cast (Nat.totient_pos.mpr hd)
    unfold finalDiff
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (X:ℝ)+X := by
        apply add_le_add (each _ _ (filter_subset _ _))
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/(d.totient:ℝ))]
        exact (mul_le_mul (one_div_le_one_div_of_le (by norm_num) hφ) (each _ _ (filter_subset _ _)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = _ := by ring
  unfold finalMass
  calc
    _ ≤ ∑ _d∈(Icc 1 Q).filter (fun d=>d.Coprime X), (S.card:ℝ)*(2*(X:ℝ)) := by
      apply sum_le_sum; intro d hd
      apply (abs_sum_le_sum_abs ..).trans
      simpa using (sum_le_sum (s:=S) (f:=fun p=>|finalDiff X d p β|) (g:=fun _=>2*(X:ℝ))
        (fun p _=>row d p (mem_Icc.mp (mem_filter.mp hd).1).1))
    _ ≤ (Q:ℝ)*((S.card:ℝ)*(2*(X:ℝ))) := by
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((card_filter_le ..).trans (by simp) : ((Icc 1 Q).filter _).card≤Q)) (by positivity)
    _ = _ := by ring

def BlockControl : Prop := ∀ a:ℝ, 0<a → ∃ B C:ℝ,0<B ∧ 0<C ∧ ∀ᶠ X:ℕ in atTop,
  Even X → ∀ (β:ℕ→ℝ), (∀m, |β m|≤1) → ∀ j:ℕ, (finalBlock X j).Nonempty →
    finalMass X (finalLevel X B) (finalBlock X j) β ≤ C*(X:ℝ)*(Real.log (X:ℝ))^(-a)

theorem full_bound_of_blocks (blocks:BlockControl) (A:ℝ) (hA:0<A) :
    ∃ B C:ℝ,0<B ∧ 0<C ∧ ∀ (N:ℕ) (β:ℕ→ℝ),16≤N → (∀m,|β m|≤1) →
      let X:=2*N
      finalMass X (finalLevel X B) (finalBand X) β ≤ C*(X:ℝ)/(Real.log (X:ℝ))^A := by
  obtain ⟨B,C,hB,hC,he⟩ := blocks (A+2) (by linarith)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp he
  let cost (n:ℕ) := (finalLevel n B:ℝ)*((finalBand n).card:ℝ)*(2*(n:ℝ))*(Real.log (n:ℝ))^A
  have cost_nn (n:ℕ) : 0≤cost n := by dsimp [cost]; positivity [Real.log_natCast_nonneg n]
  let D:=∑n∈range X₀, cost n
  have hD:0≤D := sum_nonneg fun n _=>cost_nn n
  refine ⟨B,3*C+D,hB,by positivity,?_⟩
  intro N β hN hb X
  have hX:16≤X := by dsimp [X];omega
  have h1:(1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hlog:1≤Real.log (X:ℝ) := by
    apply (Real.le_log_iff_exp_le (by positivity : (0:ℝ)<X)).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤X by omega))
  have hpos:0<Real.log (X:ℝ) := zero_lt_one.trans_le hlog
  by_cases hlarge:X₀≤X
  · have hsingle (j:ℕ) : finalMass X (finalLevel X B) (finalBlock X j) β ≤ C*(X:ℝ)*(Real.log (X:ℝ))^(-(A+2)) := by
      by_cases hj:(finalBlock X j).Nonempty
      · exact hX₀ X hlarge (by dsimp [X];exact even_two_mul _) β hb j hj
      · simp [finalMass,not_nonempty_iff_eq_empty.mp hj]; positivity
    have mass := (finalMass_blocks X (finalLevel X B) (by omega) β).trans (sum_le_sum (fun j _=>hsingle j))
    simp only [sum_const,card_range,nsmul_eq_mul] at mass
    have size : ((Nat.log 2 X+1:ℕ):ℝ) ≤ 3*(Real.log (X:ℝ))^2 := by
      rw [Nat.cast_add,Nat.cast_one]; nlinarith [nat_log_two_growth X (by omega),sq_nonneg (Real.log (X:ℝ)-1)]
    have bound := mass.trans (mul_le_mul_of_nonneg_right size (by positivity))
    calc
      _ ≤ _ := bound
      _ = 3*C*(X:ℝ)/(Real.log (X:ℝ))^A := by
        rw [Real.rpow_neg hpos.le,Real.rpow_add hpos,Real.rpow_two]
        field_simp [hpos.ne',(Real.rpow_pos_of_pos hpos A).ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : 3*C ≤ 3*C+D) (by positivity)) (by positivity)
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos A)).mpr
    have hcost : finalMass X (finalLevel X B) (finalBand X) β*(Real.log (X:ℝ))^A ≤ cost X :=
      mul_le_mul_of_nonneg_right (finalMass_crude X _ _ β hb) (by positivity)
    have hd : cost X ≤ D := single_le_sum (fun n _=>cost_nn n) (mem_range.mpr (by omega))
    exact (hcost.trans hd).trans (by nlinarith [mul_le_mul_of_nonneg_left h1 hD, mul_nonneg hC.le (Nat.cast_nonneg X)])

end ChenMoving
