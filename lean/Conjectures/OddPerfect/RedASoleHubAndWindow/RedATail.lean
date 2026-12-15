import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAExclusion

/-! The cubic Euler tail controls ALL increases of old exponents, even
when the additional factor is not coprime to the least square cover. -/
namespace RedAMulti
open Finset RedAOneStep
noncomputable section
variable {j n r s m p : ℕ} {S : Finset ℕ}

def abund (m : ℕ) : ℚ := (sig m : ℚ) / m
def localA (m p : ℕ) : ℚ :=
  (∑ i ∈ range (m.factorization p + 1), (p:ℚ)^i) / (p:ℚ)^m.factorization p
def freshSet (s m : ℕ) := m.primeFactors \ s.primeFactors
def loss (s p : ℕ) : ℚ := if p ∈ s.primeFactors then 1/(p:ℚ)^3 else 1/(p:ℚ)

theorem cover_support (s : ℕ) : (sqCover s).primeFactors = s.primeFactors := by
  by_cases hs : s = 0
  · simp [hs,sqCover]
  have h := cover_eq (Nat.pos_of_ne_zero hs)
  rw [h,Nat.primeFactors_mul hs (residual_pos s).ne']
  exact union_eq_left.mpr (Nat.primeFactors_mono (residual_dvd s) hs)

theorem product_abund (hm : 0 < m) (sub : m.primeFactors ⊆ S) :
    ∏ p ∈ S, localA m p = abund m := by
  have ht : ∏ p ∈ S, localA m p = ∏ p ∈ m.primeFactors, localA m p := by
    symm
    refine prod_subset sub ?_
    intro p _ hp
    have he : m.factorization p = 0 := by
      by_contra h
      exact hp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h)
    simp [localA,he]
  rw [ht]
  unfold localA abund
  rw [prod_div_distrib]
  have e1 : (sig m : ℚ) = ∏ p ∈ m.primeFactors,
      ∑ i ∈ range (m.factorization p + 1), (p:ℚ)^i := by
    change ((∑ x ∈ m.divisors, x : ℕ) : ℚ) = _
    rw [Nat.sum_divisors hm.ne']
    push_cast
    rfl
  have e2 : (m:ℚ) = ∏ p ∈ m.primeFactors, (p:ℚ)^m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  exact congrArg₂ (· / ·) e1.symm e2.symm

theorem local_pos (m : ℕ) (hp : 1 < p) : 0 < localA m p := by
  unfold localA
  have hp0 : 0 < p := by omega
  apply div_pos _ (by positivity)
  exact sum_pos (fun _ _ => by positivity) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩

theorem geometric (m : ℕ) (hp : 1 < p) :
    localA m p * (1-1/(p:ℚ)) = 1 - 1/(p:ℚ)^(m.factorization p+1) := by
  have hp0 : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold localA
  have h := geom_sum_mul (p:ℚ) (m.factorization p+1)
  rw [pow_succ] at h ⊢
  field_simp
  nlinarith only [h]

theorem loss_bounds (s : ℕ) (hp : 1 < p) : 0 ≤ loss s p ∧ loss s p ≤ 1 := by
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  unfold loss
  split
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
      (one_le_pow₀ hp1) |>.trans (by norm_num)⟩
  · exact ⟨by positivity,(div_le_one (by positivity : (0:ℚ) < p)).mpr hp1⟩

theorem gain_compare (s m : ℕ) (hp : 1 < p) :
    1 - loss s p ≤ localA (sqCover s) p / localA m p := by
  have h : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h0 : (0:ℚ) < p := by positivity
  have old : 1 - loss s p ≤ localA (sqCover s) p * (1-1/(p:ℚ)) := by
    rw [geometric _ hp]
    apply sub_le_sub_left
    unfold loss
    split
    next ht =>
      have hlo := (Nat.prime_of_mem_primeFactors ht).factorization_pos_of_dvd
        (Nat.mem_primeFactors.mp ht).2.2 (Nat.dvd_of_mem_primeFactors ht)
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_right₀ h
      rw [cover_val ht]
      omega
    next =>
      apply one_div_le_one_div_of_le h0
      exact le_self_pow₀ h (by omega)
  refine old.trans ((le_div_iff₀ (local_pos m hp)).mpr ?_)
  rw [mul_assoc,mul_comm (1-1/(p:ℚ)),geometric m hp]
  exact mul_le_of_le_one_right (local_pos _ hp).le (sub_le_self _ (by positivity))

theorem loss_sum (s m : ℕ) (pr : ∀ p ∈ S, 1 < p) :
    1 - ∑ p ∈ S, loss s p ≤ ∏ p ∈ S, localA (sqCover s) p / localA m p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp1 := pr p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, 1 < q := fun q hq => pr q (mem_insert_of_mem hq)
    have hu := prod_nonneg (s := S) (f := fun q => localA (sqCover s) q / localA m q)
      (fun q hq => (div_pos (local_pos _ (hS q hq)) (local_pos _ (hS q hq))).le)
    have hn := sum_nonneg (s := S) (f := loss s) fun q hq => (loss_bounds s (hS q hq)).1
    have hl := loss_bounds s hp1
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (gain_compare s m hp1) hu)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr hl.2))
    nlinarith only [mul_nonneg hl.1 hn]

theorem global_loss (hm : 0 < m) (hs : s ∣ m) :
    1 - mass (freshSet s m) - (∑ p ∈ s.primeFactors, 1/(p:ℚ)^3) ≤
      abund (sqCover s) / abund m := by
  have sub := Nat.primeFactors_mono hs hm.ne'
  have h := loss_sum (S := m.primeFactors) s m (fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h1 : (∑ p ∈ freshSet s m, loss s p) = mass (freshSet s m) := by
    exact sum_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2
  have h2 : (∑ p ∈ s.primeFactors, loss s p) = ∑ p ∈ s.primeFactors, 1/(p:ℚ)^3 :=
    sum_congr rfl fun p hp => ite_eq_left hp
  have hsub : (sqCover s).primeFactors ⊆ m.primeFactors := by rwa [cover_support]
  rw [prod_div_distrib,product_abund (cover_pos s) hsub,product_abund hm (Subset.refl _),
    ← sum_sdiff sub,h2,← sub_sub] at h
  rwa [← h1]

def tailFn (k : ℕ) : ℚ := -(1/(2*((k:ℚ)-1)^2))

theorem tail_step (hp : 1 < p) : 1/(p:ℚ)^3 ≤ tailFn (p+1) - tailFn p := by
  have h : (1:ℚ) < p := by exact_mod_cast hp
  have h0 : (0:ℚ) < p := by linarith
  have h1 : 0 < (p:ℚ)-1 := by linarith
  unfold tailFn
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  linarith

theorem tail_bound (d : Seed j n r s) :
    ∑ p ∈ s.primeFactors, 1/(p:ℚ)^3 ≤ 1/(2*(j:ℚ)^2) := by
  let N := j+s+1
  have hN : j+1 ≤ N := by unfold N; omega
  have sub : s.primeFactors ⊆ Ico (j+1) N := by
    intro p hp
    have hh := d.rough p hp
    have ht := Nat.le_of_mem_primeFactors hp
    apply mem_Ico.mpr
    unfold N
    omega
  calc
    _ ≤ ∑ p ∈ Ico (j+1) N, 1/(p:ℚ)^3 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico (j+1) N, (tailFn (p+1) - tailFn p) := by
      refine sum_le_sum fun p hp => tail_step ?_
      have := (mem_Ico.mp hp).1
      have := d.hj
      omega
    _ = tailFn N - tailFn (j+1) := sum_Ico_sub tailFn hN
    _ ≤ _ := by
      have he : tailFn (j+1) = -(1/(2*(j:ℚ)^2)) := by simp [tailFn]
      have ht : tailFn N ≤ 0 := neg_nonpos.mpr (by positivity)
      rw [he]
      linarith

end
end RedAMulti

