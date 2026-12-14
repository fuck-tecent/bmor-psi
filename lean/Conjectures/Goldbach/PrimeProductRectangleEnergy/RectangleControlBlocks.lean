import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlExtract
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlUnion
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleFinitePeel

namespace RectangleControlBlocks
open Finset
open RectangleControlMaximum (control)

noncomputable def tag (K : ℕ) (R : Finset ℤ) : ℕ := Nat.log 2 (Nat.floor (control K R))

noncomputable def coeff (K M j y : ℕ) : ℝ :=
  500000*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5*(y:ℝ)^2/(2:ℝ)^j

def Profile (K M j : ℕ) (X : Finset ℤ) : Prop :=
    control K X ≤ (2:ℝ)^(j+1) ∧
    ∀ (p : ℕ) [Fact p.Prime], K < p → M^3 ≤ p →
      ∀ Y : Finset (ZMod p), (∀ y∈Y,y≠0) →
      (RectangleControlModular.moment p (RectangleControlModular.nzImage p X) Y:ℝ)
        ≤ coeff K M j Y.card*(X.card:ℝ)^3

theorem tag_top {K : ℕ} (hK : 0 < K) (R : Finset ℤ) :
    control K R ≤ (2:ℝ)^(tag K R+1) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (Nat.floor (control K R))
  have hr := (Nat.floor_lt (RectangleControlMaximum.control_nonneg hK R)).mp hn
  have hr' : control K R < ((2^(tag K R+1):ℕ):ℝ) := hr
  exact_mod_cast hr'.le

theorem tag_bottom {K : ℕ} (hK : 0 < K) (R : Finset ℤ) (hR : R.Nonempty) :
    (2:ℝ)^(tag K R) ≤ control K R := by
  have h1 : 1 ≤ control K R := by
    have h0 : (1:ℝ) ≤ R.card := by exact_mod_cast Finset.card_pos.mpr hR
    exact h0.trans (RectangleControlMaximum.control_bounds hK R).1
  have hn : Nat.floor (control K R) ≠ 0 := by
    have hh := (Nat.one_le_floor_iff (control K R)).2 h1
    omega
  have hp : ((2^(tag K R):ℕ):ℝ) ≤ (Nat.floor (control K R):ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have he := hp.trans (Nat.floor_le (RectangleControlMaximum.control_nonneg hK R))
  exact_mod_cast he

theorem tag_range {K M : ℕ} (hK : 0 < K) (R : Finset ℤ) (hR : R.card ≤ M) :
    tag K R ≤ Nat.log 2 (M^2) := by
  apply Nat.log_mono_right
  have h1 : ((Nat.floor (control K R)):ℝ) ≤ (M:ℝ)^2 :=
    (Nat.floor_le (RectangleControlMaximum.control_nonneg hK R)).trans
      ((RectangleControlMaximum.control_bounds hK R).2.trans
        (by exact_mod_cast Nat.pow_le_pow_left hR 2))
  exact_mod_cast h1

theorem empty_profile {K M j : ℕ} (hK : 0 < K) : Profile K M j ∅ := by
  constructor
  · have h0 : control K (∅:Finset ℤ)≤0 := by simpa using (RectangleControlMaximum.control_bounds hK ∅).2
    exact h0.trans (by positivity)
  · intro p _ _ _ Y _
    simp [RectangleControlModular.moment,RectangleControlModular.prodWeight,
      RectangleControlModular.prodPairs,RectangleControlModular.nzImage,RectangleControlModular.nzSource]

theorem merge_profile {K M : ℕ} (hK : 0 < K) (R X Y : Finset ℤ)
    (hX : X⊆R) (hY : Y⊆R) (hD : Disjoint X Y)
    (h₁ : Profile K M (tag K R) X) (h₂ : Profile K M (tag K R) Y) :
    Profile K M (tag K R) (X∪Y) := by
  constructor
  · exact (RectangleControlMaximum.control_mono K (Finset.union_subset hX hY)).trans (tag_top hK R)
  · intro p _ hp hs B hb
    apply RectangleControlUnion.combine_test
    · unfold coeff
      positivity
    · exact hD
    · exact h₁.2 p hp hs B hb
    · exact h₂.2 p hp hs B hb

theorem single_profile {K M : ℕ} (hK : 0 < K) (R : Finset ℤ) (hR : R.Nonempty)
    (hRM : R.card ≤ M) (hw : ∀ x∈R,∀ y∈R,y-x < (K:ℤ)) :
    ∃ X⊆R, X.Nonempty ∧ Profile K M (tag K R) X := by
  obtain ⟨X,hX,hsub,hu⟩ := RectangleControlExtract.uniform_piece hK R hR hw
  refine ⟨X,hsub,hX,?_,?_⟩
  · exact (RectangleControlMaximum.control_mono K hsub).trans (tag_top hK R)
  · intro p _ hp hps B hb
    let N := (RectangleControlModular.moment p (RectangleControlModular.nzImage p X) B:ℝ)
    let j := tag K R
    change N ≤ coeff K M j B.card*(X.card:ℝ)^3
    have hNat : R.card^3 ≤ p := (Nat.pow_le_pow_left hRM 3).trans hps
    have hLg : ((Nat.log 2 (R.card+K)+1:ℕ):ℝ) ≤ ((Nat.log 2 (M+K)+1:ℕ):ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right hRM _))
    have h0 : 0 ≤ N := Nat.cast_nonneg _
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^j)
    calc
      _ ≤ control K R*N := mul_le_mul_of_nonneg_right (tag_bottom hK R hR) h0
      _ ≤ 500000*((Nat.log 2 (R.card+K)+1:ℕ):ℝ)^5*(X.card:ℝ)^3*(B.card:ℝ)^2 := hu p hp hNat B hb
      _ ≤ 500000*((Nat.log 2 (M+K)+1:ℕ):ℝ)^5*(X.card:ℝ)^3*(B.card:ℝ)^2 := by gcongr
      _ = _ := by
        unfold coeff
        field_simp <;> ring


theorem blocks {K M : ℕ} (hK : 0 < K) (A : Finset ℤ) (hA : A.card ≤ M)
    (hw : ∀ x∈A,∀ y∈A,y-x < (K:ℤ)) :
    Nonempty (RectangleFinitePeel.Family A (Nat.log 2 (M^2)) (Profile K M)) := by
  apply RectangleFinitePeel.regroup A (Nat.log 2 (M^2)) (tag K)
  · intro j
    exact empty_profile hK
  · intro R hR hn
    have hh : R.card ≤ M := (Finset.card_le_card hR).trans hA
    obtain ⟨X,hXR,hX,hP⟩ := single_profile hK R hn hh (fun x hx y hy => hw x (hR hx) y (hR hy))
    exact ⟨X,hXR,hX,tag_range hK R hh,hP⟩
  · intro R _ X Y hX hY hD h₁ h₂
    exact merge_profile hK R X Y hX hY hD h₁ h₂

end RectangleControlBlocks
