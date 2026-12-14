import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FinalGeometry
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.PrimeWeight
namespace KcShift95
open scoped BigOperators
open Finset Classical KcShiftP71 Bilinear
noncomputable section

lemma mem_rng_iff {y : ℝ} {N : ℤ} {q : ℕ} (hy : 0 ≤ y) :
    q ∈ rng y N ↔ (q:ℝ) ≤ y+(N.natAbs:ℝ) := by
  unfold rng
  rw [mem_range_succ_iff,Nat.le_floor_iff (by positivity)]
lemma rng_mono {x y : ℝ} (h : x ≤ y) (N : ℤ) : rng x N ⊆ rng y N := by
  unfold rng
  exact range_mono (Nat.succ_le_succ (Nat.floor_mono (by linarith)))
lemma absN_cast (N : ℤ) : |(N:ℝ)| = (N.natAbs:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs]

lemma pair_cofactor_le {N : ℤ} {a p q : ℕ} {b : ℝ} (ha : 1 ≤ a) (hp : (p:ℝ) ≤ b)
    (h : (p:ℤ)-N = (a:ℤ)*(q:ℤ)) :
    (q:ℝ) ≤ b+(N.natAbs:ℝ) ∧ (q:ℝ) ≤ (b+(N.natAbs:ℝ))/(a:ℝ) := by
  have har : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hn := neg_abs_le (N:ℝ)
  rw [absN_cast] at hn
  have hpq : (p:ℝ)-(N:ℝ)=(a:ℝ)*(q:ℝ) := by exact_mod_cast h
  have hh : (q:ℝ) ≤ (a:ℝ)*(q:ℝ) := le_mul_of_one_le_left (by positivity) har
  exact ⟨by linarith,(le_div_iff₀ (by linarith)).mpr (by linarith)⟩

lemma pairCount_height {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a)
    (u v : ℝ) (hv : v ≤ x) : pairCount x N a u v = pairCount y N a u v := by
  rw [pairCount_unfold,pairCount_unfold]
  have hs := rng_mono hxy N
  rw [sum_subset hs]
  · refine sum_congr rfl fun p hp => ?_
    refine sum_subset hs fun q _ hq => ?_
    refine if_neg fun g => hq ?_
    exact (mem_rng_iff hx).mpr (pair_cofactor_le ha (g.2.2.2.1.trans hv) g.2.2.2.2).1
  · intro p _ hp
    refine sum_eq_zero fun q _ => if_neg ?_
    intro h
    have hp' := h.2.2.2.1.trans hv
    exact hp ((mem_rng_iff hx).mpr (hp'.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N.natAbs])))

lemma lhs_scaled {x : ℝ} {H k : ℕ} (hx : 0 ≤ x) (hH : 1 ≤ H) (hxH : x ≤ H)
    (N : ℤ) (hN : (N.natAbs:ℝ) ≤ H) (lam : ℕ → ℝ) (u v : ℕ → ℝ)
    (ha : ∀ a ∈ Aset71 k lam, 1 ≤ a) (hv : ∀ a ∈ Aset71 k lam,v a ≤ x) :
    Real.log (5*(H:ℝ))*lhs71 (H:ℝ) N k lam (logWeight H) u v =
      ∑ a ∈ Aset71 k lam,pairCount x N a (u a) (v a) := by
  have hH0 : 0 ≤ (H:ℝ) := by positivity
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hL : Real.log (5*(H:ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold lhs71
  rw [mul_sum]
  refine sum_congr rfl fun a haa => ?_
  rw [pairCount_height hx hxH N a (ha a haa) _ _ (hv a haa),pairCount_unfold,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  split_ifs with h
  · have hq1 : (1:ℝ) ≤ q := by exact_mod_cast h.2.1.one_lt.le
    have hq5 : (q:ℝ) ≤ 5*(H:ℝ) := by
      have hh := (mem_rng_iff hH0).mp hq
      linarith
    rw [logWeight_eq hH hq1 hq5]
    field_simp
  · simp

lemma local_factor (p : ℕ) :
    0 ≤ (if 2 < p then ((p : ℝ)-1)/((p : ℝ)-2) else 1) ∧
    (if 2 < p then ((p : ℝ)-1)/((p : ℝ)-2) else 1) ≤ 2 := by
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩
  · norm_num

lemma local_Sa_abs (N : ℤ) {a k : ℕ} (hk : a.primeFactors.card=k) :
    |Sa N a| ≤ |Ser N| * 2^k := by
  unfold Sa
  rw [abs_mul,abs_of_nonneg (prod_nonneg fun p _ => (local_factor p).1)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _p ∈ a.primeFactors,(2:ℝ) := prod_le_prod₀ (fun p _ => (local_factor p).1) (fun p _ => (local_factor p).2)
    _ = _ := by rw [prod_const,hk]

lemma pairCount_near {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hbx : b ≤ x) (N : ℤ) (a : ℕ) (ha : 1 ≤ a)
    (u v : ℝ) (hv : v ≤ b) (L : ℝ) (hL : 0 ≤ L) (hLx : Real.log (x+(N.natAbs:ℝ)) ≤ L) :
    0 ≤ pairCount x N a u v ∧ pairCount x N a u v ≤
      L^2*(b+(N.natAbs:ℝ))/(a:ℝ) := by
  rw [pairCount_unfold]
  constructor
  · refine sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
    split_ifs with h
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1.one_lt.le))
        (Real.log_nonneg (by exact_mod_cast h.2.1.one_lt.le))
    · rfl
  · rw [sum_comm]
    let Q := (b+(N.natAbs:ℝ))/(a:ℝ)
    have hQ : 0 ≤ Q := by unfold Q; positivity
    have ht : ((Icc 1 ⌊Q⌋₊ : Finset ℕ).card:ℝ) ≤ Q := by
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le hQ
    let F := fun q p : ℕ => if p.Prime ∧ q.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v ∧ (p:ℤ)-N=(a:ℤ)*(q:ℤ)
      then Real.log (p:ℝ)*Real.log (q:ℝ) else 0
    have hF : ∀ q ∈ rng x N, (∑ p ∈ rng x N,F q p) ≤ if q ∈ Icc 1 ⌊Q⌋₊ then L^2 else 0 := by
      intro q hq
      by_cases h : ∃ p ∈ rng x N,F q p ≠ 0
      · obtain ⟨p₀,hp₀,hr₀⟩ := h
        have hp : p₀.Prime ∧ q.Prime ∧ u ≤ (p₀:ℝ) ∧ (p₀:ℝ) ≤ v ∧ (p₀:ℤ)-N=(a:ℤ)*(q:ℤ) := by
          by_contra h
          exact hr₀ (if_neg h)
        have hqm : q ∈ Icc 1 ⌊Q⌋₊ :=
          mem_Icc.mpr ⟨hp.2.1.one_lt.le,Nat.le_floor (pair_cofactor_le ha (hp.2.2.2.1.trans hv) hp.2.2.2.2).2⟩
        rw [if_pos hqm,sum_eq_single_of_mem p₀ hp₀]
        · unfold F
          rw [if_pos hp,pow_two]
          have hlp : 0 ≤ Real.log (p₀:ℝ) := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)
          have hlq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1.one_lt.le)
          have hpz : (0:ℝ) < p₀ := by exact_mod_cast hp.1.pos
          have hqz : (0:ℝ) < q := by exact_mod_cast hp.2.1.pos
          exact mul_le_mul ((Real.log_le_log hpz ((mem_rng_iff hx).mp hp₀)).trans hLx)
            ((Real.log_le_log hqz ((mem_rng_iff hx).mp hq)).trans hLx) hlq hL
        · intro p _ hne
          apply if_neg
          intro hp'
          apply hne
          have hh := hp'.2.2.2.2.trans hp.2.2.2.2.symm
          exact_mod_cast (show (p:ℤ)=(p₀:ℤ) by linarith)
      · have hf : ∀ p ∈ rng x N,F q p=0 := fun p hp => not_not.mp (fun hn => h ⟨p,hp,hn⟩)
        rw [sum_eq_zero hf]
        split_ifs <;> positivity
    change (∑ q ∈ rng x N,∑ p ∈ rng x N,F q p) ≤ _
    refine (sum_le_sum hF).trans ?_
    rw [← sum_filter]
    calc
      _ ≤ ∑ _q ∈ Icc 1 ⌊Q⌋₊,L^2 := by
        exact sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.mp hq).2) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right ht (sq_nonneg L)).trans_eq (by unfold Q; ring)

end
end KcShift95
