import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixChoiceDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixProtect

/-! Each possible reservation uses the same multiset of seven entries.
Select one placement for the chosen label and one placement that also
reserves the minimum, then take the smaller of the two upper bounds. -/

namespace Wang2.Tail.Six

theorem choice_bound {a b : ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)} {y t r : ℝ}
    {ys : List ℝ} {v : Multiset ℝ} (hb : b ≤ 72510) (ht : InBin t (a,b))
    (hx : InBin y x) (hs : List.Forall₂ InBin ys xs)
    (hv : y ::ₘ (↑ys : Multiset ℝ) = r ::ₘ v) (hr : RiskAt t v r) :
    2*10^6*(0.58002-v.sum-r-3*t) ≤ (choice a b x xs : ℝ) := by
  have ht' : t ≤ 0.07251 := by
    have hu : 10^6*t ≤ (b:ℝ) := ht.2
    have hb' : (b:ℝ) ≤ 72510 := by exact_mod_cast hb
    linarith
  have hx' : List.Forall₂ InBin [y] [x] := .cons hx .nil
  have ht₁ : List.Forall₂ InBin [t] [(a,b)] := .cons ht .nil
  have hxt : List.Forall₂ InBin [y,t] [x,(a,b)] := .cons hx ht₁
  have he₀ : List.Forall₂ InBin [] [] := .nil
  have he₁ : (↑(List.replicate 2 t ++ ys ++ [] ++ [y] : List ℝ) : Multiset ℝ) =
      t ::ₘ t ::ₘ r ::ₘ v := by
    rw [← hv]
    simp only [List.append_nil, List.replicate_succ, List.replicate_zero,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]
    ac_rfl
  have he₂ : (↑(List.replicate 1 t ++ ys ++ [] ++ [y,t] : List ℝ) : Multiset ℝ) =
      t ::ₘ t ::ₘ r ::ₘ v := by
    rw [← hv]
    simp only [List.append_nil, List.replicate_succ, List.replicate_zero,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.coe_nil, add_zero]
    ac_rfl
  unfold Wang2.Tail.Six.choice
  rw [Nat.cast_min, le_min_iff]
  constructor
  · split
    · exact protect_bound hs he₀ hx' he₁ ht.1 ht' hr
    · refine protect_bound hs hx' he₀ ?_ ht.1 ht' hr
      simpa only [List.append_nil] using he₁
  split
  · norm_num
    linarith only [hr.2.2.2.1, ht']
  split
  · exact protect_bound hs he₀ hxt he₂ ht.1 ht' hr
  split
  · refine protect_bound hs ht₁ hx' ?_ ht.1 ht' hr
    rw [← he₂]
    simp only [List.append_nil, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    ac_rfl
  split
  · refine protect_bound hs hx' ht₁ ?_ ht.1 ht' hr
    simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using he₂
  · refine protect_bound hs hxt he₀ ?_ ht.1 ht' hr
    simpa only [List.append_nil] using he₂

end Wang2.Tail.Six
