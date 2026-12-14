import Conjectures.LonelyRunner.CoreForbiddenOverlap.Grid
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

open Finset
namespace CoreOverlap

def marked (ws : List ℕ) (i : ℕ) : Bool :=
  ws.any fun w => decide ((i/w + 1) % 20 < 2)

-- The flag changes only at the first and nineteenth multiples in each period.
def nextDiv (q : ℕ) : ℕ :=
  let base := 20*((q+1)/20)
  if (q+1) % 20 < 2 then base+1 else base+19

def boundary (N i : ℕ) (ws : List ℕ) : ℕ :=
  ws.foldr (fun w k => min (nextDiv (i/w)*w) k) N

def walk (N : ℕ) (ws : List ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ recStep i =>
      if i < N then
        let j := boundary N i ws
        (if marked ws i then j-i else 0) + recStep j
      else 0) fuel

def widths (l : List ℕ) : List ℕ := l.map (fun v => l.prod/v)
def unionCount (l : List ℕ) : ℕ := walk (20*l.prod) (widths l) (20*l.prod) 0

theorem mark_slot {w : ℕ} (hw : 0 < w) (i : ℕ) :
    slot w i ↔ (i/w+1) % 20 < 2 := by
  rw [slot_nat hw, ← Nat.div_lt_iff_lt_mul hw, Nat.mod_mul_left_div_self,
    Nat.add_div_right _ hw]

theorem nextDiv_gt (q : ℕ) : q < nextDiv q := by
  simp only [nextDiv]
  split <;> omega

theorem before_nextDiv {x y : ℕ} (h : x ≤ y) (h' : y < nextDiv x) :
    (y+1) % 20 < 2 ↔ (x+1) % 20 < 2 := by
  simp only [nextDiv] at h'
  split at h' <;> omega

theorem boundary_bounds {N i : ℕ} (hi : i < N) {ws : List ℕ} (hw : ∀ w ∈ ws, 0 < w) :
    i < boundary N i ws ∧ boundary N i ws ≤ N := by
  induction ws with
  | nil => exact ⟨hi,le_rfl⟩
  | cons w ws ih =>
    have hp := hw w List.mem_cons_self
    obtain ⟨ha,hb⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hl : i < nextDiv (i/w)*w := (Nat.div_lt_iff_lt_mul hp).mp (nextDiv_gt _)
    change i < min _ (boundary N i ws) ∧ min _ (boundary N i ws) ≤ N
    exact ⟨lt_min hl ha, (min_le_right _ _).trans hb⟩

theorem boundary_limit {N i w : ℕ} {ws : List ℕ} (h : w ∈ ws) :
    boundary N i ws ≤ nextDiv (i/w)*w := by
  induction ws with
  | nil => contradiction
  | cons a ws ih =>
    change min (nextDiv (i/a)*a) (boundary N i ws) ≤ _
    rcases List.mem_cons.mp h with e|h
    · rw [e]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem same_mark {N i j : ℕ} {ws : List ℕ}
    (h₁ : i ≤ j) (h₂ : j < boundary N i ws) :
    marked ws j = marked ws i := by
  have he (w : ℕ) (hw : w ∈ ws) : (j/w+1) % 20 < 2 ↔ (i/w+1) % 20 < 2 := by
    by_cases hh : w = 0
    · simp [hh]
    exact before_nextDiv (Nat.div_le_div_right h₁)
      ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hh)).mpr (h₂.trans_le (boundary_limit hw)))
  apply Bool.eq_iff_iff.mpr
  simp only [marked, List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨w,hw,hh⟩
    rw [he w hw] at hh
    exact ⟨w,hw,hh⟩
  · rintro ⟨w,hw,hh⟩
    refine ⟨w,hw,?_⟩
    rwa [he w hw]

theorem block_sum (N i : ℕ) (ws : List ℕ) :
    (∑ j ∈ Ico i (boundary N i ws), if marked ws j then 1 else 0 : ℕ) =
    (if marked ws i then boundary N i ws - i else 0) := by
  have he : (∑ j ∈ Ico i (boundary N i ws), if marked ws j then 1 else 0 : ℕ) =
      ∑ _ ∈ Ico i (boundary N i ws), if marked ws i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [same_mark (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
  rw [he, Finset.sum_const, smul_eq_mul, Nat.card_Ico]
  split <;> simp

theorem walk_sum {N : ℕ} {ws : List ℕ} (hw : ∀ w ∈ ws, 0 < w) (fuel i : ℕ)
    (hf : N ≤ i + fuel) :
    walk N ws fuel i = ∑ j ∈ Ico i N, if marked ws j then 1 else 0 := by
  induction fuel generalizing i with
  | zero =>
    have hh : N ≤ i := by omega
    rw [Ico_eq_empty_of_le hh, sum_empty]
    rfl
  | succ n ih =>
    change (if i < N then (if marked ws i then boundary N i ws - i else 0) +
        walk N ws n (boundary N i ws) else 0) = _
    by_cases hi : i < N
    · have ⟨hl,hu⟩ := boundary_bounds hi hw
      rw [ite_eq_left hi, ih _ (by omega), ← block_sum, ← Finset.sum_union
        (Ico_disjoint_Ico_consecutive _ _ _), Ico_union_Ico_eq_Ico hl.le hu]
    · rw [ite_eq_right hi, Ico_eq_empty_of_le (le_of_not_gt hi), sum_empty]

theorem prod_pos_of_list {l : List ℕ} (hp : ∀ v ∈ l, 0 < v) : 0 < l.prod := by
  induction l with
  | nil => decide
  | cons v l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hp v List.mem_cons_self) (ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)))

theorem widths_pos {l : List ℕ} (hp : ∀ v ∈ l, 0 < v) :
    ∀ w ∈ widths l, 0 < w := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact Nat.div_pos (Nat.le_of_dvd (prod_pos_of_list hp) (List.dvd_prod hv)) (hp v hv)

theorem union_grid {l : List ℕ} (hp : ∀ v ∈ l, 0 < v) {i : ℕ} (hi : i < 20*l.prod)
    {t : ℝ} (ht : t ∈ strip (20*l.prod) i) :
    t ∈ forbidden l.toFinset ↔ marked (widths l) i = true := by
  have hn : 0 < 20*l.prod := Nat.mul_pos (by decide) (prod_pos_of_list hp)
  have h (v : ℕ) (hv : v ∈ l) : hits v t ↔ (i/(l.prod/v)+1) % 20 < 2 := by
    have hw := widths_pos hp (l.prod/v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    have he : 20*l.prod = 20*(l.prod/v)*v := by
      rw [mul_assoc, Nat.div_mul_cancel (List.dvd_prod hv)]
    rw [slot_grid_zero hn hw he ht, mark_slot hw]
  simp only [marked,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,hb⟩
    have hv' := List.mem_toFinset.mp hv
    exact ⟨_,List.mem_map.mpr ⟨v,hv',rfl⟩,(h v hv').mp hb.2⟩
  · rintro ⟨w,hw,hm⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact ⟨v,List.mem_toFinset.mpr hv,strip_sub hn hi ht,(h v hv).mpr hm⟩

theorem union_exact {l : List ℕ} (hp : ∀ v ∈ l, 0 < v) :
    vol (forbidden l.toFinset) * ((20*l.prod:ℕ):ℝ) = (unionCount l:ℝ) := by
  have hn : 0 < 20*l.prod := Nat.mul_pos (by decide) (prod_pos_of_list hp)
  have h := grid_count hn _ (forbidden_sub l.toFinset) (fun i => marked (widths l) i = true)
    (fun _ hi _ ht => union_grid hp hi ht)
  rw [h,unionCount,walk_sum (widths_pos hp) _ _ (by omega),Nat.Ico_zero_eq_range,
    ← sum_filter,← card_eq_sum_ones]

end CoreOverlap
