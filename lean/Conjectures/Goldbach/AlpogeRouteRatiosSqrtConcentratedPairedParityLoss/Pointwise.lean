import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss.Algebra
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPairedParityLoss.Partition
open Finset
namespace ConcentratedPairedLoss
noncomputable section

def form {α : Type*} (s : Finset α) (sign : α → ℝ)
    (J : α → ℕ → ℝ → ℂ) (a b : ℂ) (θ : ℝ) :=
    (1-|θ|) * ∑ χ ∈ s, sign χ * ∑ j ∈ range 65,
      (Nat.choose 64 j:ℝ) * (‖a*J χ j θ + b*J χ (64-j) (-θ)‖^2 -
        ‖a*J χ j θ - b*J χ (64-j) (-θ)‖^2)

lemma pointwise {α : Type*} [DecidableEq α] (s : Finset α) (p : Finset (α × α))
    (sign : α → ℝ) (J : α → ℕ → ℝ → ℂ) (c : ℝ) (A : α → ℕ → ℝ)
    (D : α × α → ℕ → ℝ) (a b : ℂ) (θ : ℝ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (ht : θ ∈ Set.Icc (-1:ℝ) 1)
    (hs : ∀ i ∈ s, |sign i| = 1)
    (hu : ∀ v ∈ p, ∀ w ∈ p, v.1=w.1 ∨ v.2=w.2 → v=w)
    (hm : ∀ v ∈ p, v.1∈s ∧ v.2∈s ∧ sign v.1=1 ∧ sign v.2=(-1))
    (hA : ∀ i ∈ s, ∀ j ≤ 64, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖(c:ℂ)*J i j t‖ ≤ A i j)
    (hD : ∀ v ∈ p, ∀ j ≤ 64, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      ‖(c:ℂ)*J v.1 j t-(c:ℂ)*J v.2 j t‖ ≤ D v j) :
    let H := fun i => ∑ j ∈ range 65, (Nat.choose 64 j:ℝ)*A i j*A i (64-j)
    let E := fun v : α × α => ∑ j ∈ range 65,
      (Nat.choose 64 j:ℝ)*D v j*(A v.1 (64-j)+A v.2 (64-j))
    (-4*((∑ v ∈ p, E v) + ∑ i ∈ (s \ p.image Prod.fst) \ p.image Prod.snd, H i))*(1-|θ|) ≤
      c^2 * form s sign J a b θ := by
  classical
  intro H E
  let X := fun i j => a*((c:ℂ)*J i j θ)
  let Y := fun i (j:ℕ) => b*((c:ℂ)*J i (64-j) (-θ))
  let val := fun i => ∑ j ∈ range 65, (Nat.choose 64 j:ℝ)*cross (X i j) (Y i j)
  have hnt : -θ ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hX (i : α) (hi : i ∈ s) (j : ℕ) (hj : j ≤ 64) : ‖X i j‖ ≤ A i j := by
    simpa only [X,norm_mul,ha,one_mul] using (show ‖(c:ℂ)*J i j θ‖ ≤ _ from hA i hi j hj θ ht)
  have hY (i : α) (hi : i ∈ s) (j : ℕ) : ‖Y i j‖ ≤ A i (64-j) := by
    simpa only [Y,norm_mul,hb,one_mul] using hA i hi (64-j) (Nat.sub_le _ _) (-θ) hnt
  have hpair (v : α × α) (hv : v ∈ p) : -(E v) ≤ val v.1-val v.2 := by
    apply pair_bound
    · exact fun j _ => hY _ (hm v hv).1 j
    · exact fun j hj => hX _ (hm v hv).2.1 j hj
    · intro j hj
      dsimp only [X]
      rw [← mul_sub,norm_mul,ha,one_mul]
      exact hD v hv j hj θ ht
    · intro j _
      dsimp only [Y]
      rw [← mul_sub,norm_mul,hb,one_mul]
      exact hD v hv (64-j) (Nat.sub_le _ _) (-θ) hnt
  have hrest (i : α) (hi : i ∈ s) : -H i ≤ sign i*val i := by
    apply (abs_le.mp _).1
    rw [abs_mul,hs i hi,one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hh := (cross_bound (X i j) (Y i j)).trans (mul_le_mul
      (hX i hi j (mem_range_succ_iff.mp hj)) (hY i hi j)
      (norm_nonneg _) ((norm_nonneg _).trans (hX i hi j (mem_range_succ_iff.mp hj))))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have hlo := partition s p sign val E H hu hm hpair hrest
  have hid : c^2 * form s sign J a b θ =
      (4*(1-|θ|))*(∑ i ∈ s, sign i*val i) := by
    unfold form
    rw [mul_left_comm (c^2) (1-|θ|),mul_assoc (4:ℝ) (1-|θ|),mul_left_comm (4:ℝ) (1-|θ|)]
    congr 1
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [val]
    rw [mul_left_comm (c^2) (sign i),mul_left_comm (4:ℝ) (sign i)]
    apply congrArg (fun y:ℝ => sign i*y)
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [X,Y]
    rw [polar,show a*((c:ℂ)*J i j θ) = (c:ℂ)*(a*J i j θ) by ring,
      show b*((c:ℂ)*J i (64-j) (-θ)) = (c:ℂ)*(b*J i (64-j) (-θ)) by ring,cross_scale]
    ring
  rw [hid]
  have hweight : 0 ≤ 4*(1-|θ|) := by linarith [(abs_le.mpr ht : |θ| ≤ 1)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hlo hweight)

end
end ConcentratedPairedLoss

