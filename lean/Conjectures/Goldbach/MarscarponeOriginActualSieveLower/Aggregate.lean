import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Defect

namespace OriginSieve
open Finset Filter
noncomputable section

def radius (T : ℕ) : ℝ := (T : ℝ)^(2129/5000:ℝ)
def noise (N : ℕ) : ℝ := (N : ℝ)^(5001/10000:ℝ)
def defect (N T : ℕ) := 2*Real.log N * (2*T/((N : ℝ)^αg) + 2)
def Twists := Uniform fun N T => ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ radius T → N.Coprime q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖twist N T χ‖ ≤ noise N

lemma radius_eq {N T : ℕ} (ht : 8 ≤ T) (hn : 2*T ≤ N) :
    (N:ℝ)^theta N T = radius T := by
  have hp : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl := Real.log_pos hp
  unfold radius theta
  rw [Real.rpow_def_of_pos (by linarith : (0:ℝ) < N),
    Real.rpow_def_of_pos (by positivity : (0:ℝ) < T)]
  congr 1
  field_simp

lemma aggregate (hh : Twists) : Uniform fun N T =>
    remSum N T ≤ radius T * noise N + defect N T * (Real.exp 1 * (1 + Real.log N)) := by
  unfold Twists Uniform at hh
  unfold Uniform
  filter_upwards [hh] with N h
  intro he T ht hn hT
  have hn' : 2 ≤ N := by omega
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hrad : radius T ≤ N := by
    refine le_trans (b := (T:ℝ)^((1:ℝ))) (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)) ?_
    rw [Real.rpow_one]
    exact_mod_cast (show T ≤ N by omega)
  have hd : 0 ≤ defect N T := by
    have := Real.log_natCast_nonneg N
    unfold defect
    positivity
  let S := (VariableSieve.moduli (theta N T) N).filter
    (fun m => VariableSieve.tag N m = Nat.primeFactors 1)
  have hsub : S ⊆ Icc 1 ⌊radius T⌋₊ := by
    unfold S VariableSieve.moduli
    rw [radius_eq ht hn]
    exact (filter_subset _ _).trans (filter_subset _ _)
  have hsub' : S ⊆ Icc 1 N := fun q hq => mem_Icc.mpr
    ⟨(mem_Icc.mp (hsub hq)).1,(mem_Icc.mp (hsub hq)).2.trans (Nat.floor_le_of_le hrad)⟩
  have hcount : (S.card : ℝ) ≤ radius T := by
    have hs := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hs
    exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (by unfold radius; positivity))
  have htots : ∑ q ∈ S, 1 / (q.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log N) :=
    (sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)).trans
      (ExceptionalModuli.sum_inv_totient_le N (by omega))
  unfold remSum VariableSieve.gRemSum
  calc
    _ ≤ ∑ q ∈ S, (noise N + defect N T * (1/(q.totient:ℝ))) := by
      refine sum_le_sum fun q hq => ?_
      have hc := (mem_filter.mp (mem_filter.mp hq).1).2
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hsub hq)
      have h3 := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by unfold radius; positivity))
      letI : NeZero q := ⟨by omega⟩
      refine (character_bound N T q hn hc (noise N) (by unfold noise; positivity)
        (h he T ht hn hT q h1 h3 hc)).trans ?_
      rw [mul_one_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (defect_bound hn hn' h1 (mem_Icc.mp (hsub' hq)).2) (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right hcount (by unfold noise; positivity))
        (mul_le_mul_of_nonneg_left htots hd)
end
end OriginSieve
