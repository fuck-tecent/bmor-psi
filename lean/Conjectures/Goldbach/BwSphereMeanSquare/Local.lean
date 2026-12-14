import Conjectures.Goldbach.BwSphereMeanSquare.Budget
namespace Sphere
open Finset Real
noncomputable section

variable {b n t N : ℕ} {C X H K c Y d A : ℝ} {m₀ : ℤ} {u : ℕ → ℤ}

lemma Y_range (v : Scale b C X H) (hl : H/C ≤ (b:ℝ)^n) (hu : (b:ℝ)^n ≤ X)
    (hd : 0 < d) (hd' : d ≤ 1/512) (t : ℕ) :
    1 ≤ exp (d*(radius n t:ℝ)*om X H) ∧ exp (d*(radius n t:ℝ)*om X H) ≤ root X := by
  obtain ⟨ho,ho'⟩ := v.om_bounds
  have hr : (radius n t:ℝ) ≤ 4*log X := le_trans
    (by exact_mod_cast (show radius n t ≤ n by unfold radius; omega)) (v.bound hl hu).2.1
  have lp := v.lp
  refine ⟨one_le_exp (by positivity),exp_le_exp.mpr ?_⟩
  calc
    _ ≤ 1/512 * (4*log X) * 2 := by gcongr
    _ = _ := by ring

lemma count_cost {R : ℝ} (hr : 0 ≤ R) (hd : 0 < d) (hd' : 4*d ≤ c) (hK : 0 < K)
    (hY : Y = exp (d*R)) (hn : (N:ℝ) + 1 ≤ 3*Y) :
    ((N:ℝ)+1)^2 * (K*exp (-c*R)) + (1/Y)^2 ≤
      (9*K+1)*exp (-d*R) := by
  subst Y
  have ht : exp (d*R)^2 * exp (-c*R) ≤ exp (-d*R) := by
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    nlinarith
  have hu : (1/exp (d*R))^2 ≤ exp (-d*R) := by
    rw [one_div,← exp_neg,sq,← exp_add,exp_le_exp]
    nlinarith
  calc
    _ ≤ (3*exp (d*R))^2*(K*exp (-c*R)) + exp (-d*R) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht hK.le]

def bigK (C A K : ℝ) := 2 * cost C A ^ 2 * (9*K+1)
lemma good_layer (v : Scale b C X H) (hK : 0 < K)
    (hf : Fixed b C K c X H n t m₀ u)
    (hl : H/C ≤ (b:ℝ)^n) (hu : (b:ℝ)^n ≤ H) (hx : (b:ℝ)^n ≤ X)
    (hu' : digits b n u) (hv : ∀ B ∈ layer n t, Valid C X (target b m₀ u B))
    (ha : 0 < A) (hs : TailBound A) (hd : 0 < d) (hd' : d ≤ 1/512) (hdc : 4*d ≤ c) :
    ∑ B ∈ layer n t, loss H (target b m₀ u B) ≤
      ((layer n t).card:ℝ)*(bigK C A K * exp (-d*(radius n t:ℝ)*om X H)) := by
  let Y := exp (d*(radius n t:ℝ)*om X H)
  let N := ⌈Y⌉₊
  obtain ⟨hY,hY'⟩ := Y_range v hl hx hd hd' t
  change 1 ≤ Y at hY
  have hN : Y ≤ N := Nat.le_ceil _
  have hp : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have hN' : (N:ℝ)+1 ≤ 3*Y := by
    have h : (N:ℝ) < Y+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  let o := origin m₀ C H
  have hE := energy_bound v hp o hf
  have hdB (B : F) (hB : B ∈ layer n t) := loss_bound v (hv B hB)
    (encloses v hu hu' (mem_powersetCard.mp hB).1 (hv B hB)) ha hs hY hY' hN
  apply (sum_le_sum hdB).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hscalar : ((N:ℝ)+1)^2 * (K*exp (-c*(radius n t:ℝ)*om X H)) + (1/Y)^2 ≤
      (9*K+1)*exp (-d*(radius n t:ℝ)*om X H) := by
    simp only [mul_assoc]
    exact count_cost (mul_nonneg (Nat.cast_nonneg _) v.om_bounds.1) hd hdc hK (by unfold Y;rw [mul_assoc]) hN'
  apply (mul_le_mul_of_nonneg_left (add_le_add_left hE _) (by positivity :
    0 ≤ 2*cost C A ^ 2)).trans
  rw [← mul_add]
  unfold bigK
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscalar
    (Nat.cast_nonneg (layer n t).card)) (by positivity : 0 ≤ 2*cost C A ^ 2)).trans_eq (by ring)

def Local (b : ℕ) (C K d X H : ℝ) (n : ℕ) :=
  ∀ t : ℕ, ∀ m₀ u, digits b n u → (∀ B ∈ layer n t, Valid C X (target b m₀ u B)) →
    ∑ B ∈ layer n t, loss H (target b m₀ u B) ≤
      ((layer n t).card:ℝ)*(K * exp (-d*(radius n t:ℝ)*om X H))

lemma local_est (gr : SpBWA.GR) (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K d X₀ : ℝ, 0 < K ∧ 0 < d ∧ d ≤ 1/512 ∧ 256 ≤ X₀ ∧ C^4 ≤ X₀ ∧
    ∀ X H, Scale b C X H → X₀ ≤ X → ∀ n : ℕ, H/C ≤ (b:ℝ)^n →
      (b:ℝ)^n ≤ H → (b:ℝ)^n ≤ X → Local b C K d X H n := by
  obtain ⟨K,c,T,hK,hc',hT,hf⟩ := fixed gr b hb C hc
  obtain ⟨A,ha,hs⟩ := tail (by norm_num : (0:ℝ) < 1/128)
  obtain ⟨Z,hZ,hp⟩ := point
  let d := min (1/512) (c/4)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/512 := min_le_left ..
  have hdc : 4*d ≤ c := by linarith [show d ≤ c/4 from min_le_right ..]
  let R := (300000*C+2)^2 * exp 8
  have cp : 0 < C := by nlinarith [show 2 ≤ (b:ℝ) by exact_mod_cast hb]
  have rp : 0 < R := by unfold R; positivity
  let U := max (max T Z) (C^4)
  refine ⟨max (bigK C A K) R,d,U,rp.trans_le (le_max_right ..),hd,hd',
    hZ.trans ((le_max_right T Z).trans (le_max_left ..)),le_max_right ..,?_⟩
  intro X H v hx n hl hu hn t m₀ u hu' hv
  have htx : T ≤ X := (le_max_left T Z).trans ((le_max_left ..).trans hx)
  have hzx : Z ≤ X := (le_max_right T Z).trans ((le_max_left ..).trans hx)
  by_cases ht : t ≤ n
  · by_cases hrt : 4 ≤ radius n t
    · apply (good_layer v hK (hf X H v htx n t m₀ u hl hu ht hrt hu' hv)
        hl hu hn hu' hv ha hs hd hd' hdc).trans
      gcongr; exact le_max_left ..
    have hr : (radius n t:ℝ) ≤ 4 := by exact_mod_cast (show radius n t ≤ 4 by omega)
    have he : 1 ≤ exp 8 * exp (-d*(radius n t:ℝ)*om X H) := by
      rw [← exp_add]
      apply one_le_exp
      have ht' : d*(radius n t:ℝ)*om X H ≤ 1*4*2 :=
        mul_le_mul (mul_le_mul (by linarith) hr (Nat.cast_nonneg _) zero_le_one)
          v.om_bounds.2 v.om_bounds.1 (by norm_num)
      linarith
    apply le_trans _ (le_of_eq (show (∑ _ ∈ layer n t,
        max (bigK C A K) R * exp (-d*(radius n t:ℝ)*om X H)) = _ by rw [sum_const,nsmul_eq_mul]))
    apply sum_le_sum
    intro B hB
    apply (loss_point v (hv B hB) (hp _ _ _ _ v hzx _ ((hv B hB).good v.xp))).trans
    calc
      _ ≤ R * exp (-d*(radius n t:ℝ)*om X H) := by
        unfold R
        rw [mul_assoc]
        exact le_mul_of_one_le_right (sq_nonneg _) he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
  have he : layer n t = ∅ :=
    card_eq_zero.mp ((layer_card _ _).trans (Nat.choose_eq_zero_of_lt (lt_of_not_ge ht)))
  simp [he]
end
end Sphere
