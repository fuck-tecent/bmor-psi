import Conjectures.LonelyRunner.CoreForbiddenOverlap.Sweep
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Expansion

namespace CoreOverlap

def lowerCheck (k p q : ℕ) (l : List ℕ) :=
  decide (20*p*l.prod + q*unionCount l ≤ q*(2*k*l.prod))

def equalCheck (k p q : ℕ) (l : List ℕ) :=
  decide (20*p*l.prod + q*unionCount l = q*(2*k*l.prod))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem minima_four :
    fours.all (lowerCheck 4 31 1008) = true ∧ [1,14,16,18] ∈ fours ∧
    equalCheck 4 31 1008 [1,14,16,18] = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem minima_five :
    fives.all (lowerCheck 5 1957 42900) = true ∧ [1,9,10,11,13] ∈ fives ∧
    equalCheck 5 1957 42900 [1,9,10,11,13] = true := by
  decide +kernel

theorem rescale_saving {l : List ℕ} {k : ℕ} (h : small k l.toFinset) :
    0 < 20*(l.prod:ℝ) ∧
    saving l.toFinset * (20*(l.prod:ℝ)) + (unionCount l:ℝ) = 2*(k:ℝ)*l.prod := by
  have hp : ∀ a ∈ l, 0 < a := fun a ha => h.2.1 a (List.mem_toFinset.mpr ha)
  have hL := prod_pos_of_list hp
  have he := union_exact hp
  rw [Nat.cast_mul, Nat.cast_ofNat] at he
  rw [saving, h.1]
  exact ⟨by positivity,by linarith only [he]⟩

theorem saving_lower {l : List ℕ} {k p q : ℕ} (h : small k l.toFinset) (hq : 0 < q)
    (hh : lowerCheck k p q l = true) : (p:ℝ)/q ≤ saving l.toFinset := by
  have h' : 20*(p:ℝ)*l.prod + (q:ℝ)*unionCount l ≤ q*(2*(k:ℝ)*l.prod) := by
    exact_mod_cast of_decide_eq_true hh
  obtain ⟨hl,he⟩ := rescale_saving h
  rw [div_le_iff₀ (by positivity : 0 < (q:ℝ))]
  apply le_of_mul_le_mul_right _ hl
  have hm := congrArg (fun x : ℝ => (q:ℝ)*x) he
  linarith only [h',hm]

theorem saving_exact {l : List ℕ} {k p q : ℕ} (h : small k l.toFinset) (hq : 0 < q)
    (hh : equalCheck k p q l = true) : saving l.toFinset = (p:ℝ)/q := by
  have h' : 20*(p:ℝ)*l.prod + (q:ℝ)*unionCount l = q*(2*(k:ℝ)*l.prod) := by
    exact_mod_cast of_decide_eq_true hh
  obtain ⟨hl,he⟩ := rescale_saving h
  rw [eq_div_iff (by positivity : (q:ℝ) ≠ 0)]
  apply mul_right_cancel₀ hl.ne'
  have hm := congrArg (fun x : ℝ => (q:ℝ)*x) he
  linarith only [h',hm]

theorem family_min {ls : List (List ℕ)} {k p q : ℕ} {w : List ℕ} (hq : 0 < q)
    (hs : ∀ {T}, T ∈ family ls → small k T)
    (h : ls.all (lowerCheck k p q) = true ∧ w ∈ ls ∧ equalCheck k p q w = true) :
    IsLeast (saving '' (↑(family ls) : Set (Finset ℕ))) ((p:ℝ)/q) := by
  have hw : w.toFinset ∈ family ls := family_mem.mpr ⟨w,h.2.1,rfl⟩
  refine ⟨⟨w.toFinset,hw,saving_exact (hs hw) hq h.2.2⟩,?_⟩
  rintro y ⟨T,hT,rfl⟩
  obtain ⟨l,hl,rfl⟩ := family_mem.mp hT
  exact saving_lower (hs hT) hq (List.all_eq_true.mp h.1 l hl)

theorem least_four : IsLeast (saving '' (↑fourSet : Set (Finset ℕ))) (31/1008) := by
  simpa only [fourSet, Nat.cast_ofNat] using family_min (by decide : 0 < 1008) four_small minima_four

theorem least_five : IsLeast (saving '' (↑fiveSet : Set (Finset ℕ))) (1957/42900) := by
  simpa only [fiveSet, Nat.cast_ofNat] using family_min (by decide : 0 < 42900) five_small minima_five

end CoreOverlap
