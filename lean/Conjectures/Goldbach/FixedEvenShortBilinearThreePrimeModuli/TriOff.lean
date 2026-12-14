import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriCorr

/- TriOffPoint -/
section

/-! Separate repeated primes before completing the two-dimensional row
sum. Only the remaining terms require membership in the row set. -/
namespace Tri.Off
open Finset Filter
noncomputable section

def repeated (x D Q U : ℕ) : ℝ := 4*M x U/((Q:ℝ)*D^2) + 1

theorem repeated_nn (x D Q U : ℕ) : 0 ≤ repeated x D Q U := by
  unfold repeated M
  positivity

def Same (x D Q U : ℕ) : Prop :=
  ∀ {R : ℝ}, ValidR x U R → ∀ {q t n y f : ℕ},
    q ∈ qset x Q → t ∈ sset x D → n = y+q*f → 0 < f → (f:ℝ) ≤ F Q U →
    ‖corr x q t t n y R‖ ≤ repeated x D Q U

theorem same : ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U → Same x D Q U := by
  filter_upwards [corr_same] with x hx
  intro D Q U h R hr q t n y f hq ht he hf hf'
  have hq' : (Q:ℝ) ≤ q := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp hq).1).1
  have ht' : (D:ℝ) ≤ t := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp ht).1).1
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x from h.hx)
  have hlt : (f:ℝ) < t := (hf'.trans h.f_upper).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx' (by norm_num : (0.086:ℝ) < 0.14868)).trans_le
      (h.dlo.trans ht'))
  refine (hx h hr hq ht he hf (Nat.cast_lt.mp hlt)).trans ?_
  have hR : 0 < R := (half_pos h.m_pos).trans_le hr.1
  have hM := h.m_pos
  have hQ := h.q_pos
  have hD := h.d_pos
  have hr' := hr.2
  unfold repeated
  gcongr

def distinct (x Q U f t : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (z : ℕ × ℕ) : ℝ :=
  if z ∈ rowSet x Q U f t then ‖ringRow x z.1 t z.2 (z.2-z.1*f) R S a‖ else 0

theorem distinct_nn (x Q U f t : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (z : ℕ × ℕ) :
    0 ≤ distinct x Q U f t R S a z := by unfold distinct; split <;> positivity

private theorem row_le {x Q U q n y f : ℕ} (hq : q ∈ qset x Q) (hn : n ∈ Ico U (2*U))
    (hy : y ∈ Ico U (2*U)) (hrn : rough x n) (hry : rough x y) (he : n = y+q*f)
    (t : ℕ) (R : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) :
    ‖ringRow x q t n y R S a‖ ≤ distinct x Q U f t R S a (q,n) := by
  have hey : n-q*f = y := by omega
  by_cases h₁ : n.Coprime q
  · by_cases h₂ : y.Coprime (q*t)
    · have hm : (q,n) ∈ rowSet x Q U f t := by
        classical
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hq,hn⟩, ?_⟩
        simp only [hey]
        exact ⟨(mem_Ico.mp hy).1,hrn,hry,h₁,h₂⟩
      simp [distinct, hm, hey]
    · have hz : ringRow x q t n y R S a = 0 := by simp [ringRow, corr, row, h₂]
      rw [hz, norm_zero]
      exact distinct_nn _ _ _ _ _ _ _ _ _
  · have hz : ringRow x q t n y R S a = 0 := by
      refine sum_eq_zero fun s _ => ?_
      have hs : ¬ n.Coprime (q*s) := fun h => h₁ (Nat.coprime_mul_iff_right.mp h).1
      simp [corr, row, hs]
    rw [hz, norm_zero]
    exact distinct_nn _ _ _ _ _ _ _ _ _

theorem point {x D Q U q n y f : ℕ} {R : ℝ} {S : Finset ℕ} {a : ℕ → ℂ}
    (h : Same x D Q U) (hr : ValidR x U R) (hq : q ∈ qset x Q)
    (hs : S ⊆ sset x D) (hn : n ∈ Ico U (2*U)) (hy : y ∈ Ico U (2*U))
    (hrn : rough x n) (hry : rough x y) (ha : ∀ s ∈ S, ‖a s‖ ≤ 1)
    (he : n = y+q*f) (hf : 0 < f) (hf' : (f:ℝ) ≤ F Q U) :
    ‖pair x q S a n y R‖ ≤
      ∑ t ∈ S, (repeated x D Q U + distinct x Q U f t R S a (q,n)) := by
  rw [pair, sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
  have eq : (∑ s ∈ S, a s * star (a t) * corr x q s t n y R) =
      star (a t) * (a t * corr x q t t n y R + ringRow x q t n y R S a) := by
    unfold ringRow
    rw [add_comm, sum_erase_add S _ ht, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [eq, norm_mul, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ha t ht)).trans ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ (row_le hq hn hy hrn hry he t R S a))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha t ht)).trans (h hr hq (hs ht) he hf hf')

end
end Tri.Off

end

/- TriOffSum -/
section

/-! Reindex by f = (n-y)/q before changing the order of summation.
The shift is positive and at most U/Q. For each fixed shift and prime
we may enlarge the remaining set of pairs to the full admissible row. -/
namespace Tri.Off
open Finset
noncomputable section

private theorem index {x D Q U q n : ℕ} {R : ℝ} {S N : Finset ℕ} {a : ℕ → ℂ}
    (h : Scale x D Q U) (h0 : Same x D Q U) (hr : ValidR x U R) (hq : q ∈ qset x Q)
    (hs : S ⊆ sset x D) (hN : N ⊆ Ico U (2*U)) (hrN : ∀ n ∈ N, rough x n)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) (hn : n ∈ N) :
    (∑ y ∈ N.filter (fun y => y < n ∧ Nat.ModEq q n y), ‖pair x q S a n y R‖) ≤
    ∑ f ∈ Icc 1 ⌊F Q U⌋₊, ∑ t ∈ S,
      (repeated x D Q U + distinct x Q U f t R S a (q,n)) := by
  let u (y : ℕ) := (n-y)/q
  let J := N.filter (fun y => y < n ∧ Nat.ModEq q n y)
  have hq' : Q ≤ q := (mem_Ico.mp (mem_filter.mp hq).1).1
  have eq (y : ℕ) (hy : y ∈ J) : n = y+q*u y := by
    obtain ⟨_,hy',hmod⟩ := mem_filter.mp hy
    have hd := (Nat.modEq_iff_dvd' hy'.le).mp hmod.symm
    rw [show q*u y = n-y from Nat.mul_div_cancel' hd]
    omega
  have bounds (y : ℕ) (hy : y ∈ J) : 0 < u y ∧ (u y:ℝ) ≤ F Q U := by
    obtain ⟨hyN,hy',_⟩ := mem_filter.mp hy
    constructor
    · by_contra! hh
      have he := eq y hy
      rw [Nat.eq_zero_of_le_zero hh, mul_zero] at he
      omega
    have hh : n-y ≤ U := by
      have hs := (mem_Ico.mp (hN hyN)).1
      have hb := (mem_Ico.mp (hN hn)).2
      omega
    have hu : u y ≤ U / Q :=
      (Nat.div_le_div_left hq' h.hq).trans (Nat.div_le_div_right hh)
    exact (Nat.cast_le.mpr hu).trans Nat.cast_div_le
  refine sum_le_sum_of_injOn u ?_ ?_ ?_ (fun _ _ _ =>
    sum_nonneg fun _ _ => add_nonneg (repeated_nn _ _ _ _) (distinct_nn _ _ _ _ _ _ _ _ _))
  · intro y hy z hz h'
    have he := eq y hy
    rw [h', eq z hz] at he
    exact (Nat.add_right_cancel he).symm
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
    exact mem_Icc.mpr ⟨(bounds y hy).1,Nat.le_floor (bounds y hy).2⟩
  · intro y hy
    have hyN := (mem_filter.mp hy).1
    exact point h0 hr hq hs (hN hn) (hN hyN) (hrN n hn) (hrN y hyN) ha
      (eq y hy) (bounds y hy).1 (bounds y hy).2

private theorem collect {x D Q U f t : ℕ} {R : ℝ} {T S N : Finset ℕ} {a : ℕ → ℂ}
    (h : RowAt x D Q U f t) (hr : ValidR x U R) (hs : S ⊆ sset x D)
    (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) :
    (∑ q ∈ T, ∑ n ∈ N, (repeated x D Q U + distinct x Q U f t R S a (q,n))) ≤
      T.card * (N.card:ℝ) * repeated x D Q U +
      (M x U * U / D) * ((extra x f:ℝ) + 1) / (L x)^145 := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_assoc]
  refine add_le_add le_rfl (le_trans ?_ (h hr hs a ha))
  rw [← sum_product' T N (fun q n => distinct x Q U f t R S a (q,n))]
  change (∑ z ∈ T ×ˢ N, distinct x Q U f t R S a z) ≤ _
  unfold distinct
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hz => (mem_filter.mp hz).2) (fun _ _ _ => norm_nonneg _)

theorem total {x D Q U : ℕ} {R : ℝ} {T S N : Finset ℕ} {a : ℕ → ℂ}
    (h : Scale x D Q U) (h0 : Same x D Q U) (rows : RowAll x D Q U)
    (hr : ValidR x U R) (ht : T ⊆ qset x Q) (hs : S ⊆ sset x D)
    (hN : N ⊆ Ico U (2*U)) (hrN : ∀ n ∈ N, rough x n) (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) :
    (∑ q ∈ T, ∑ n ∈ N, ∑ y ∈ N.filter (fun y => y < n ∧ Nat.ModEq q n y),
      ‖pair x q S a n y R‖) ≤
    ∑ f ∈ Icc 1 ⌊F Q U⌋₊, (D:ℝ) * (Q * (U:ℝ) * repeated x D Q U +
      (M x U * U / D) * ((extra x f:ℝ) + 1) / (L x)^145) := by
  have card {V : Finset ℕ} {k : ℕ} (hv : V ⊆ Ico k (2*k)) : (V.card:ℝ) ≤ k := by
    apply Nat.cast_le.mpr
    refine (card_le_card hv).trans ?_
    rw [Nat.card_Ico]
    omega
  have ht' := card (ht.trans (filter_subset _ _))
  have hs' := card (hs.trans (filter_subset _ _))
  have hn' := card hN
  have hc := mul_le_mul ht' hn' (by positivity) (by positivity)
  have hrep := repeated_nn x D Q U
  have hm := h.m_pos
  have hl : 0 ≤ L x := by unfold L; positivity
  refine le_trans (sum_le_sum fun q hq => sum_le_sum fun n hn =>
    index h h0 hr (ht hq) hs hN hrN ha hn) ?_
  simp_rw [sum_comm (s := N) (t := Icc 1 ⌊F Q U⌋₊), sum_comm (s := N) (t := S),
    sum_comm (s := T) (t := Icc 1 ⌊F Q U⌋₊), sum_comm (s := T) (t := S)]
  refine sum_le_sum fun f hf => ?_
  obtain ⟨hf₁,hf₂⟩ := mem_Icc.mp hf
  have hfu : (f:ℝ) ≤ F Q U := (Nat.cast_le.mpr hf₂).trans (Nat.floor_le h.f_pos.le)
  refine (sum_le_sum fun t ht₁ =>
    collect (T := T) (N := N) (rows hf₁ hfu (hs ht₁)) hr hs ha).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul hs' (add_le_add (mul_le_mul_of_nonneg_right hc hrep) le_rfl)
    (by positivity) (by positivity)

end
end Tri.Off

end

/- TriOff -/
section

/-! Aggregate the cost of the repeated prime and of the complete rows.
Both inverse D and QD/M save more than the power of L needed here. -/
namespace Tri
open Finset Filter
noncomputable section

namespace Off

private theorem range_le {x D Q U : ℕ} (h : Scale x D Q U) :
    ⌊F Q U⌋₊ ≤ x := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  apply Nat.floor_le_of_le
  refine h.f_upper.trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.086:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one _)

private theorem rate_le {x D Q U : ℕ} (h : Scale x D Q U) (hl : 6 ≤ L x) :
    4 / (D:ℝ) + Q * (D:ℝ) / M x U + 1 / (L x)^140 ≤ 1 / (L x)^120 := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  have hu : 0 < L x := by linarith
  have hz : 1 ≤ L x := by linarith
  have hm := h.m_pos
  have hd := h.d_pos
  have hq := h.q_pos
  have hld : L x ^ 140 ≤ D := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h.dlo
  have hlm : L x ^ 140 ≤ M x U / ((Q:ℝ)*D) := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h.mdq
  have h₁ : 4 / (D:ℝ) ≤ 4 / (L x)^140 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hld
  have h₂ : (Q:ℝ)*D / M x U ≤ 1 / (L x)^140 := by
    rw [div_le_div_iff₀ hm (by positivity), one_mul, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hlm
  calc
    _ ≤ 4 / (L x)^140 + 1 / (L x)^140 + 1 / (L x)^140 := add_le_add
      (add_le_add h₁ h₂) le_rfl
    _ = 6 / (L x)^140 := by ring
    _ ≤ (L x)^20 / (L x)^140 :=
      div_le_div_of_nonneg_right (hl.trans (le_self_pow₀ hz (by decide : (20:ℕ) ≠ 0)))
        (by positivity)
    _ = _ := by
      rw [show (140:ℕ) = 20 + 120 by decide, pow_add]
      field_simp

private theorem aggregate {x D Q U : ℕ} (h : Scale x D Q U) (hl : 6 ≤ L x)
    (he : ExtraAt x) :
    (∑ f ∈ Icc 1 ⌊F Q U⌋₊, (D:ℝ) * (Q * (U:ℝ) * repeated x D Q U +
      (M x U * U / D) * ((extra x f:ℝ) + 1) / (L x)^145)) ≤ budget x Q U / (L x)^120 := by
  have hL : 0 < L x := by linarith
  have hM := h.m_pos
  have hD := h.d_pos
  have hQ := h.q_pos
  have hb : 0 ≤ budget x Q U := by unfold budget; positivity
  have hrep := repeated_nn x D Q U
  have hf := Nat.floor_le h.f_pos.le
  have hsum := (he _ (range_le h)).trans (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ L x ^ 5 by positivity))
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← sum_div, ← mul_sum]
  calc
    _ ≤ (D:ℝ) * (F Q U * (Q * (U:ℝ) * repeated x D Q U) +
        (M x U * U / D) * (F Q U * (L x)^5) / (L x)^145) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hf (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
            (by positivity))) hD.le
    _ = budget x Q U * (4 / (D:ℝ) + Q * (D:ℝ) / M x U + 1 / (L x)^140) := by
      unfold budget F repeated
      rw [show (145:ℕ) = 140 + 5 by decide, pow_add]
      field_simp
    _ ≤ budget x Q U * (1 / (L x)^120) :=
      mul_le_mul_of_nonneg_left (rate_le h hl) hb
    _ = _ := by rw [mul_one_div]

end Off

theorem off_at :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U →
      ExtraAt x → RowAll x D Q U → OffAt x D Q U := by
  filter_upwards [Off.same, l_big 6] with x h0 hl
  intro D Q U h he rows R hr T S N ht hs hn hrn a ha
  exact (Off.total h (h0 h) rows hr ht hs hn hrn ha).trans (Off.aggregate h hl he)

end
end Tri

end
