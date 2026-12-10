import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankInputs

/-! Summation of the five ranks and all coordinate boxes with explicit
room for the divisor weights and the number of dyadic choices. -/
namespace RivatSargos2001
open Finset
noncomputable section

private theorem hb_number_of_boxes (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {q X : ℕ}, q≤5 → 2≤X →
      ((rankBoxes q q X).card:ℝ) ≤ D*((X:ℝ)+1)^δ := by
  let u := δ/10
  have hu : 0 < u := by dsimp [u]; positivity
  let c := 1/(u*Real.log 2)+1
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c^10,by positivity,?_⟩
  intro q X hq hX
  let Z := (X:ℝ)+1
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hZp := zero_lt_one.trans_le hZ
  have h1 := Real.one_le_rpow hZ hu.le
  have hh : (2:ℝ)^(Nat.log 2 X) ≤ Z := by
    have h := Nat.pow_log_le_self 2 (show X≠0 by omega)
    exact (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast h).trans (by dsimp [Z]; linarith)
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hlog
  have hu' := Real.log_le_rpow_div hZp.le hu
  have hk : (Nat.log 2 X : ℝ) ≤ (1/(u*Real.log 2))*Z^u := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : 0<u*Real.log 2)]
    have h := (le_div_iff₀ hu).mp (hlog.trans hu')
    linarith
  have hk' : ((Nat.log 2 X+1:ℕ):ℝ) ≤ c*Z^u := by
    dsimp only [c]; rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
  rw [rankBoxes_card,Nat.cast_pow]
  calc
    _ ≤ ((Nat.log 2 X+1:ℕ):ℝ)^10 := pow_le_pow_right₀ (by exact_mod_cast (show 1≤Nat.log 2 X+1 by omega)) (by omega)
    _ ≤ (c*Z^u)^10 := pow_le_pow_left₀ (by positivity) hk' _
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hZp.le]
      congr 2; dsimp [u]; norm_num

/-- Uniform bounds with frequency head at most (X+1)^(1−γ+ρ) and saving σ
give the required von Mangoldt cancellation with κ=min(ρ,σ/4). -/
theorem mangoldt_of_type_I_II {γ α ρ σ A : ℝ} (ha : 1/10 ≤ α) (ha' : α ≤ 1/6)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hA : 0 ≤ A) {N : ℕ}
    (hb : ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ, ((2^j:ℕ):ℝ) ≤ ((X:ℝ)+1)^(1-γ+ρ) →
      hbTypeIInput γ α X r (2^j) (A*((X:ℝ)+1)^(1-σ)) ∧
      hbTypeIIInput γ α X r (2^j) (A*((X:ℝ)+1)^(1-σ))) : mangoldtBlockCancellation γ := by
  let κ := min ρ (σ/4)
  have hκ : 0 < κ := lt_min hρ (by positivity)
  have hκρ : κ≤ρ := min_le_left _ _
  have hκσ : κ≤σ/4 := min_le_right _ _
  obtain ⟨B,hB,hcg⟩ := hb_group_coefficient_growth κ hκ
  obtain ⟨D,hD,hn⟩ := hb_number_of_boxes κ hκ
  have hBp : 0 < B := zero_lt_one.trans_le hB
  apply mangoldtBlock_of_multilinear (N := max 2 N) hκ (show 0 ≤ D*B^2*A by positivity)
  intro X hX r hr j hf i hi
  let Z := (X:ℝ)+1
  let K := Ioc (X/2) r
  let H := Ico (2^j) (2*2^j)
  let F := fun (h k : ℕ) => circlePhase ((h:ℝ)*(k:ℝ)^γ)
  let P := B*Z^κ
  let T := A*Z^(1-σ)
  have hx := (le_max_left 2 N).trans hX
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hp := zero_lt_one.trans_le hZ
  have hp1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hZ hκ.le)
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have hh := hb X ((le_max_right 2 N).trans hX) r hr j
    (hf.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)))
  have hK (k) (hk : k ∈ K) : 0 < k ∧ k ≤ X := by
    have h := mem_Ioc.mp hk
    exact ⟨by omega,h.2.trans (mem_Ioc.mp hr).2⟩
  have hd : i+i≤10 := by have := (mem_Icc.mp hi).2; omega
  have hper (ef : FactorTuple i i) :
      (∑ h ∈ H, ‖rankBoxSum (fifthRootCut X) X K ef (F h)‖) ≤ P^2*T := by
    apply hb_rank_norm_of_types hi hx hr ef ha ha' ht hp1 _ hh.1 hh.2
    intro u n hmem
    obtain ⟨h1,h2⟩ := mem_Icc.mp hmem
    apply (hcg hd h1 h2 (fifthRootCut X) ef u).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by dsimp [Z]; linarith : (X:ℝ)≤Z) hκ.le) hBp.le
  have hj := hn (mem_Icc.mp hi).2 hx
  change (∑ h ∈ H, ‖∑ k ∈ K, (PSScratch.HeathBrownDyadic.multilinearConv (fifthRootCut X) i i k:ℂ)*F h k‖) ≤ _
  calc
    _ ≤ ∑ h ∈ H, ∑ ef ∈ rankBoxes i i X, ‖rankBoxSum (fifthRootCut X) X K ef (F h)‖ := by
      apply sum_le_sum
      intro h _
      rw [multilinear_rank_boxes _ _ hK]
      exact norm_sum_le _ _
    _ ≤ ∑ _ef ∈ rankBoxes i i X, P^2*T := by rw [sum_comm]; exact sum_le_sum fun ef _ => hper ef
    _ ≤ (D*Z^κ)*(P^2*T) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hj (by positivity)
    _ = D*B^2*A*Z^(κ+κ*2+(1-σ)) := by
      dsimp only [P,T]
      rw [Real.rpow_add hp,Real.rpow_add hp,show Z^(κ*2)=(Z^κ)^2 by rw [←Real.rpow_mul_natCast hp.le]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)

end
end RivatSargos2001
