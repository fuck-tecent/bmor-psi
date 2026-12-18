import Conjectures.Goldbach.FfsumOdd.Erase

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
A linear dependence on the total mass of the exceptions in the
mixing estimate. Adapted from FFErase.score_energy in
Conjectures.Goldbach.FfsumMass, CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, Apache 2.0.
-/
open FqMonicThree.Jet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [CommGroup G] [Fintype G] {g : Poly} {j : ℕ}

theorem score_linear (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) {W : ℕ} (w : G → ℕ) (hw : ∀ z, w z ≤ W) :
    (∑ z : G, ((score D q w z:ℝ) -
      (unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) / Fintype.card G)^2) ≤
      (↑((g.natDegree+j+2)^(2*Fintype.card ι)*𝓺^(∑ i, D i)*(∑ t : G, w t)*W : ℕ):ℝ) := by
  let a := bucket q (slots D) (fun _ => 1) slotProduct
  let f (t : G) := (w t:ℂ)
  have hm (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ‖rayMoment a χ‖ ≤ slotError g j D := by
    unfold a
    rw [bucket_moment]
    simp only [one_mul]
    apply slot_square_root hg D hd
    intro he
    apply hχ
    apply MonoidHom.ext
    intro t
    obtain ⟨u,rfl⟩ := hq t
    exact DFunLike.congr_fun he u
  have he := bucket_moment q (slots D) (fun _ => 1) slotProduct 1
  have h1 : (1 : G →* ℂˣ).comp q = 1 := rfl
  rw [h1] at he
  simp only [rayMoment,MonoidHom.one_apply,Units.val_one,mul_one,one_mul,principal_slots] at he
  have hh (z : G) : shiftTest a f z =
      ((score D q w z:ℝ) - (unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) /
        Fintype.card G : ℝ) := by
    unfold shiftTest a f
    rw [he,bucket_test q _ _ _ (fun t => (w (z*t):ℂ))]
    push_cast
    rw [score_eq]
    simp only [one_mul]
  have h := shiftTest_energy a f hm
  simp_rw [hh,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  apply h.trans
  have hw' : (∑ t : G, ‖f t‖^2) ≤ ((∑ t : G, w t : ℕ):ℝ)*W := by
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun z _ => ?_
    simp only [f,Complex.norm_natCast,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw z) (by positivity)
  apply (mul_le_mul_of_nonneg_left hw' (sq_nonneg (slotError g j D))).trans
  rw [slotError,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm _ 2]
  push_cast
  exact le_of_eq (by ring)

theorem class_mass (D : ι → ℕ) (q : Hayes g j →* G) :
    (∑ t : G, (classSlots D q t).card) = (unitSlots D g).card := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,← principal_slots D g j]
  have hv := slot_class_sum D q (fun _ => 1)
  simp only [mul_one] at hv
  rw [hv]
  refine sum_congr rfl fun x hx => ?_
  rw [ray_trivial (slot_degree hx).1]
  by_cases h : IsCoprime (slotProduct x) g
  · rw [onRay,dite_eq_left ⟨(slot_degree hx).1,h⟩,ite_eq_left h]
  simp [onRay,h]

def tooMany (s : G → ℕ) (T : ℕ) := univ.filter fun z => T ≤ 4*s z

omit [CommGroup G] in
theorem large_score_bound (s : G → ℕ) (T L : ℕ) (a : ℝ)
    (ha : 8*a ≤ T) (he : ∑ z : G, ((s z:ℝ)-a)^2 ≤ (L:ℝ)) :
    (tooMany s T).card * T^2 ≤ 64*L := by
  have h : ((tooMany s T).card:ℝ)*(T:ℝ)^2 ≤ 64*L := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num))
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (tooMany s T))
      fun _ _ _ => by positivity)
    refine sum_le_sum fun z hz => ?_
    have hh : (T:ℝ) ≤ 4*s z := by exact_mod_cast (mem_filter.mp hz).2
    rw [show (64:ℝ)=8^2 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hh,ha]) 2
  exact_mod_cast h

theorem few_large_scores (hg : g.Monic) (q : Hayes g j →* G) (hq : Function.Surjective q)
    (D : ι → ℕ) (hd : ∀ i, 0 < D i) {W : ℕ} (hW : 0 < W)
    (w : G → ℕ) (hw : ∀ z, w z ≤ W) (h : 8*(∑ t : G, w t) ≤ W*Fintype.card G) :
    (tooMany (score D q w) (W*(unitSlots D g).card)).card *
        (W*(unitSlots D g).card^2) ≤
      64*(g.natDegree+j+2)^(2*Fintype.card ι)*𝓺^(∑ i, D i)*(∑ z : G, w z) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ha : 8*((unitSlots D g).card * (↑(∑ t : G, w t) : ℝ) / Fintype.card G) ≤
      ((W*(unitSlots D g).card:ℕ):ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ hc]
    have hh : ((unitSlots D g).card:ℝ)*(8*↑(∑ t : G, w t)) ≤
        (unitSlots D g).card*((W:ℝ)*Fintype.card G) := by
      exact_mod_cast Nat.mul_le_mul_left (unitSlots D g).card h
    push_cast at hh ⊢
    linarith only [hh]
  have ht := large_score_bound _ _ _ _ ha (score_linear hg q hq D hd w hw)
  apply (Nat.mul_le_mul_right_iff hW).mp
  convert ht using 1 <;> ring


theorem scarce_implies_large {U H V : ℕ} (hV : 4 ≤ V)
    (D : ι → ℕ) (q : Hayes g j →* G)
    (s m : G → ℕ) (h : ∀ t, U*V ≤ H*s t + U*(1+m t)) (z : G)
    (hz : 2*H*score D q s z < U*V*(unitSlots D g).card) :
    V*(unitSlots D g).card ≤ 4*score D q m z := by
  have hv (t : G) : U*V*(classSlots D q t).card ≤
      H*((classSlots D q t).card * s (z*t)) +
        U*((classSlots D q t).card + (classSlots D q t).card*m (z*t)) := by
    refine (Nat.mul_le_mul_right _ (h (z*t))).trans_eq ?_
    ring
  have hs := sum_le_sum (s := univ) fun t _ => hv t
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,class_mass] at hs
  have h₁ := Nat.mul_le_mul_left (U*(unitSlots D g).card) hV
  have hu : 0 < U := by by_contra! hu;rw [Nat.eq_zero_of_le_zero hu,zero_mul,zero_mul] at hz;omega
  apply Nat.le_of_mul_le_mul_left _ hu
  unfold score at *
  linarith only [hs,hz,h₁]

end
end OddGoldbach.Critical.Wide
