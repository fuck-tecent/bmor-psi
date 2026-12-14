import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighPeriod

/-! A cyclic pair of translated sites agrees with its arithmetic progression
outside two strips at the ends of the interval. -/
noncomputable section
namespace Five.Line.Model
open Finset
open scoped BigOperators

variable {T M l : ℕ} [NeZero T] {I : Finset ℕ} {r : ℕ → ℕ} {v : ℕ → ZMod T}
  {i j : ℕ}

private theorem shift_add (M : ℕ) (t v : ZMod T) :
    (M:ZMod (M*T)) * (t+v).val = M * (t.val:ZMod (M*T)) + M * (v.val:ZMod (M*T)) := by
  have h : (t+v).val ≡ t.val + v.val [MOD T] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.mul_left' M)
  simpa only [Nat.cast_add, Nat.cast_mul, mul_add] using e

omit [NeZero T] in
private theorem coordinate {u : ℕ} (hu : u < T) {r : ℕ} (hr : r < M) :
    r+M*u < M*T := by
  have h := Nat.mul_le_mul_left M (show u+1 ≤ T from hu)
  rw [Nat.mul_succ] at h
  omega

def edge (T l : ℕ) := range (2^l) ∪ Ico (T-2^l) T

private theorem edge_card (T l : ℕ) : (edge T l).card ≤ 2^l + 2^l := by
  apply (card_union_le _ _).trans
  rw [card_range, Nat.card_Ico]
  have h := Nat.sub_le T (2^l)
  omega

theorem translate_eq (hf : Family M T l I r v) (hi : i ∈ I) (hj : j ∈ I)
    (t : ZMod T) (ht : (t+v i).val ∉ edge T l) :
    ((r j+M*(t+v j).val:ℕ):ℤ) =
      ((r i+M*(t+v i).val:ℕ):ℤ) + ((2:ℤ)^(i+1)-2^(j+1)) := by
  have hi' : 2^(i+1) ≤ (2:ℕ)^l :=
    Nat.pow_le_pow_right (by omega) (mem_range.mp (hf.subset hi))
  have hj' : 2^(j+1) ≤ (2:ℕ)^l :=
    Nat.pow_le_pow_right (by omega) (mem_range.mp (hf.subset hj))
  have hr := hf.rlt i hi
  have hM : 0 < M := by omega
  have hi₁ := ZMod.val_lt (t+v i)
  rw [edge, mem_union, mem_range, mem_Ico] at ht
  have h₁ := Nat.le_mul_of_pos_left (t+v i).val hM
  have h₂ := coordinate (T:=T) (show (t+v i).val+2^l < T by omega) hr
  rw [Nat.mul_add] at h₂
  have hm := Nat.le_mul_of_pos_left (2^l) hM
  have h₃ := coordinate (ZMod.val_lt (t+v j)) (hf.rlt j hj)
  have h₄ : 0 ≤ ((r i+M*(t+v i).val:ℕ):ℤ) + ((2:ℤ)^(i+1)-2^(j+1)) ∧
      ((r i+M*(t+v i).val:ℕ):ℤ) + ((2:ℤ)^(i+1)-2^(j+1)) < ((M*T:ℕ):ℤ) := by
    have hi'' : (2:ℤ)^(i+1) ≤ ((2^l:ℕ):ℤ) := by exact_mod_cast hi'
    have hj'' : (2:ℤ)^(j+1) ≤ ((2^l:ℕ):ℤ) := by exact_mod_cast hj'
    have := show 0 ≤ (2:ℤ)^(i+1) by positivity
    have := show 0 ≤ (2:ℤ)^(j+1) by positivity
    omega
  have hcast := (ZMod.intCast_eq_intCast_iff'
    ((r j+M*(t+v j).val:ℕ):ℤ)
    (((r i+M*(t+v i).val:ℕ):ℤ) + ((2:ℤ)^(i+1)-2^(j+1))) (M*T)).mp (by
    push_cast
    rw [shift_add, shift_add]
    linear_combination hf.delta i hi j hj)
  rw [Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast h₃), Int.emod_eq_of_lt h₄.1 h₄.2] at hcast
  exact hcast

def term (M E : ℕ) (r : ℕ → ℕ) (v : ℕ → ZMod T) (i : ℕ) (t : ZMod T) : ℝ :=
  core E ((r i+M*(t+v i).val:ℕ):ℤ)

private theorem rotate (v : ZMod T) (f : ℕ → ℝ) :
    (∑ t : ZMod T, f (t+v).val) = ∑ u ∈ range T, f u := by
  refine sum_bij (fun t _ => (t+v).val) (fun t _ => mem_range.mpr (ZMod.val_lt _))
    (fun _ _ _ _ h => add_right_cancel (ZMod.val_injective T h)) ?_ (fun _ _ => rfl)
  intro u hu
  exact ⟨(u:ZMod T)-v, mem_univ _, by rw [sub_add_cancel, ZMod.val_natCast_of_lt
    (mem_range.mp hu)]⟩

theorem pairs (E : ℕ) (hc : E.Coprime M) (hs : Squarefree E)
    (hf : Family M T l I r v) (hi : i ∈ I) (hj : j ∈ I) :
    (𝔼 t, term M E r v i t * term M E r v j t) ≤
      major E ((2:ℤ)^(i+1)-2^(j+1)) + ((E:ℝ) + 4 * (2:ℝ)^l) * (E+1)^2 / T := by
  let h := (2:ℤ)^(i+1)-2^(j+1)
  let B := ((E:ℝ)+1)^2
  let f := fun u => kernel M E (r i) h u + (if u ∈ edge T l then 2*B else 0)
  have hp : 0 ≤ B := sq_nonneg _
  have hsum : (∑ t : ZMod T, term M E r v i t * term M E r v j t) ≤
      ∑ u ∈ range T, f u := by
    rw [← rotate (v i)]
    refine sum_le_sum fun t _ => ?_
    dsimp only [f]
    by_cases ht : (t+v i).val ∈ edge T l
    · rw [ite_eq_left ht]
      have ha : term M E r v i t * term M E r v j t ≤ B :=
        (le_abs_self _).trans (core_mul _ _ _)
      have hb : -B ≤ kernel M E (r i) h (t+v i).val :=
        (abs_le.mp (core_mul _ _ _)).1
      linarith only [ha,hb]
    · rw [ite_eq_right ht, add_zero]
      simp only [term, translate_eq hf hi hj t ht, kernel, h, le_refl]
  have hedge : (∑ u ∈ range T, if u ∈ edge T l then 2*B else 0) ≤ 4 * (2:ℝ)^l * B := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hs : ((range T).filter (fun u => u ∈ edge T l)).card ≤ 2^l + 2^l :=
      (card_le_card (show (range T).filter (fun u => u ∈ edge T l) ⊆ edge T l from
        fun _ hu => (mem_filter.mp hu).2)).trans (edge_card T l)
    refine le_trans (mul_le_mul_of_nonneg_right (show
      (((range T).filter (fun u => u ∈ edge T l)).card:ℝ) ≤ 2^l+2^l by
        exact_mod_cast hs) (by positivity : 0 ≤ 2*B)) (le_of_eq ?_)
    ring
  dsimp only [f] at hsum
  rw [sum_add_distrib] at hsum
  have hT := NeZero.pos T
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ (by positivity : (0:ℝ) < T)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (T:ℝ) ≠ 0)]
  refine hsum.trans ((add_le_add (short_bound hc hs (hf.rlt i hi) h T) hedge).trans_eq ?_)
  dsimp only [B,h]
  ring

end Five.Line.Model
