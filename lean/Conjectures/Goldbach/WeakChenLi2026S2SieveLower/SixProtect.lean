import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixGreedy
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SixReserve

/-!
# Charging the remaining gap after the right-hand reservation

Copies of the exact minimum can be placed directly before the interval
test begins. The minimum's own interval need not have equal endpoints.
-/

noncomputable section
namespace Wang2.Tail.Six

theorem lo_le {xs : List (ℕ × ℕ)} {ys : List ℝ} (h : List.Forall₂ InBin ys xs) :
    (lo xs:ℝ) ≤ 10^6 * ys.sum := by
  induction h with
  | nil => simp [lo]
  | cons h _ ih =>
    simp only [lo, List.map_cons, List.sum_cons, Nat.cast_add] at *
    linarith only [h.1, ih]

theorem le_hi {xs : List (ℕ × ℕ)} {ys : List ℝ} (h : List.Forall₂ InBin ys xs) :
    10^6 * ys.sum ≤ (hi xs:ℝ) := by
  induction h with
  | nil => simp [hi]
  | cons h _ ih =>
    simp only [hi, List.map_cons, List.sum_cons, Nat.cast_add] at *
    linarith only [h.2, ih]

private theorem cover_min {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Quad.Cover t (List.replicate n t : Multiset ℝ) := by
  induction n with
  | zero => exact Quad.cover_zero _
  | succ n ih =>
    rw [List.replicate_succ]
    apply Quad.cover_cons ih
    change t ≤ (List.replicate n t).sum + t
    rw [List.sum_replicate, nsmul_eq_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem protect_bound {a n : ℕ} {xs bs cs : List (ℕ × ℕ)} {ys b c : List ℝ}
    {t r : ℝ} {v : Multiset ℝ} (h1 : List.Forall₂ InBin ys xs)
    (h2 : List.Forall₂ InBin b bs) (h3 : List.Forall₂ InBin c cs)
    (h4 : (↑(List.replicate n t ++ ys ++ b ++ c) : Multiset ℝ) = t ::ₘ t ::ₘ r ::ₘ v)
    (ht : (a:ℝ) ≤ 10^6*t) (ht' : t ≤ 0.07251) (hr : RiskAt t v r) :
    2*10^6*(0.58002-v.sum-r-3*t) ≤ (protect a n xs bs cs:ℝ) := by
  obtain ⟨_,_,h0,h1',A,ha,ha',hn⟩ := hr
  unfold protect
  split
  next hd =>
    obtain ⟨hbu,hku,hs⟩ := hd
    by_contra! hb
    have hbe : (160200:ℝ) ≤ ↑(160200 - (lo bs + 2 * lo cs) : ℕ) +
        (lo bs:ℝ) + 2 * (lo cs:ℝ) := by
      exact_mod_cast (show 160200 ≤ 160200 - (lo bs + 2 * lo cs) + lo bs + 2 * lo cs by omega)
    have he := congrArg Multiset.sum h4
    simp only [Multiset.sum_cons] at he
    change (List.replicate n t ++ ys ++ b ++ c).sum = _ at he
    simp only [List.sum_append] at he
    have hpos : 0 ≤ t := by linarith only [ht,Nat.cast_nonneg (α:=ℝ) a]
    apply hn
    rw [← h4]
    refine fits_of_safe_seed hs h1 (cover_min hpos n) hpos ?_ ha ha' ?_ ?_ ?_ ?_ ?_ ?_
    · rw [List.sum_replicate, nsmul_eq_mul]
      push_cast
      linarith only [ht, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
    · rw [Nat.cast_add]
      linarith only [lo_le h2,lo_le h3]
    · have hu : (hi bs:ℝ) + hi cs ≤ 162550 := by exact_mod_cast hbu
      linarith only [le_hi h2,le_hi h3,hu]
    · linarith only [lo_le h3,Nat.cast_nonneg (α:=ℝ) (lo cs)]
    · have hu : (hi bs:ℝ) + 2 * hi cs ≤ 177450 := by exact_mod_cast hku
      linarith only [le_hi h2,le_hi h3,hu]
    · linarith only [h0,he]
    · linarith only [lo_le h2,lo_le h3,hbe,hb,he]
  next =>
    norm_num
    linarith only [h1',ht']

end Wang2.Tail.Six
end
