import Conjectures.Goldbach.BwSphereMeanSquare.Draw
namespace Sphere
open Finset Real
noncomputable section

lemma grow (s : F) (k : ℕ) (f : F → ℝ) (v w : ℝ) (hw : 0 ≤ w)
    (hi : ∑ A ∈ s.powersetCard k, f A ≤ ((s.powersetCard k).card:ℝ)*v)
    (h : ∀ A ∈ s.powersetCard k, ∑ j ∈ s \ A, f (insert j A) ≤
        ((s \ A).card:ℝ)*w*f A) :
    ∑ B ∈ s.powersetCard (k+1), f B ≤ ((s.powersetCard (k+1)).card:ℝ)*(w*v) := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  rw [← sum_draw, ← nsmul_eq_mul, ← sum_const, ← sum_draw s k (fun _ => w*v)]
  have he (A : F) (ha : A ∈ s.powersetCard k) : (s \ A).card = s.card - k := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp ha).1,(mem_powersetCard.mp ha).2]
  calc
    _ ≤ ∑ A ∈ s.powersetCard k, ((s.card-k:ℕ):ℝ)*w*f A :=
      sum_le_sum fun A ha => by rw [← he A ha]; exact h A ha
    _ ≤ ∑ _A ∈ s.powersetCard k, ((s.card-k:ℕ):ℝ)*(w*v) := by
      rw [← mul_sum,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((s.card-k:ℕ):ℝ)*w)).trans_eq (by ring)
    _ = _ := sum_congr rfl fun A ha => by rw [sum_const,nsmul_eq_mul,he A ha]

def test (x : ℝ) (l A : F) := exp (-x*((A ∩ l).card:ℝ))

lemma test_step {s l A : F} (hl : l ⊆ s) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    {y : ℝ} (hy : y ≤ x/16) (hf : y ≤ 0 ∨ (s \ A).card ≤ 8*(l \ A).card) :
    ∑ j ∈ s \ A, test x l (insert j A) ≤
        ((s \ A).card:ℝ)*exp (-y)*test x l A := by
  have eq (j) (hj : j ∈ s \ A) :
      test x l (insert j A) =
        (1 - (if j ∈ l then 1-exp (-x) else 0)) * test x l A := by
    unfold test
    by_cases hj' : j ∈ l
    · rw [insert_inter_of_mem hj',card_insert_of_notMem (fun h => (mem_sdiff.mp hj).2 (mem_inter.mp h).1),
        if_pos hj',sub_sub_cancel,← exp_add]
      push_cast
      congr 1
      ring
    rw [insert_inter_of_notMem hj',if_neg hj',sub_zero,one_mul]
  have he : (s \ A).filter (fun j => j ∈ l) = l \ A := by
    ext i
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hl h.1,h.2⟩,h.1⟩⟩
  rw [sum_congr rfl eq,← sum_mul,sum_sub_distrib,← sum_filter,he,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hdrop : x/2 ≤ 1-exp (-x) := by
    rw [exp_neg]
    have hh : (exp x)⁻¹ ≤ 1-x/2 := (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)])
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (Nat.cast_nonneg _))
  have h0 := Nat.cast_nonneg (α:=ℝ) (s \ A).card
  have h2 := Nat.cast_nonneg (α:=ℝ) (l \ A).card
  rcases hf with h|h
  · nlinarith
  · have hi : ((s \ A).card:ℝ) ≤ 8*((l \ A).card:ℝ) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hi hx, mul_le_mul_of_nonneg_left hy h0,
      mul_le_mul_of_nonneg_left hdrop h2]

lemma hit {s l : F} (hl : l ⊆ s) (hf : s.card ≤ 4*l.card)
    {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) :
    ∑ A ∈ s.powersetCard k, test x l A ≤ ((s.powersetCard k).card:ℝ)*
      exp (-x/128 * ((min (8*k) s.card:ℕ):ℝ)) := by
  induction k with
  | zero => simp [test]
  | succ k ih =>
    let y := x/128*(((min (8*(k+1)) s.card:ℕ):ℝ)-((min (8*k) s.card:ℕ):ℝ))
    have hd : ((min (8*(k+1)) s.card:ℕ):ℝ) ≤ ((min (8*k) s.card:ℕ):ℝ)+8 := by
      exact_mod_cast (show min (8*(k+1)) s.card ≤ min (8*k) s.card+8 by omega)
    have hy : y ≤ x/16 := by unfold y; nlinarith
    rw [show -x/128 * ((min (8*(k+1)) s.card:ℕ):ℝ) =
      -y + -x/128 * ((min (8*k) s.card:ℕ):ℝ) by unfold y; ring,exp_add]
    apply grow s k _ _ _ (exp_pos _).le ih
    intro A ha
    apply test_step hl hx h1 hy
    by_cases h : s.card ≤ 8*k
    · left
      simp [y,min_eq_right h,min_eq_right (show s.card ≤ 8*(k+1) by omega)]
    right
    have := (mem_powersetCard.mp ha).2
    have := card_le_card_sdiff_add_card (s:=l) (t:=A)
    have := card_le_card (show s \ A ⊆ s from sdiff_subset)
    omega

theorem two_hits {s l : F} (hl : l ⊆ s) (hf : s.card ≤ 4*l.card)
    {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {k : ℕ} (hk : k ≤ s.card) :
    ∑ A ∈ s.powersetCard k, exp (-x * (radius l.card (A ∩ l).card:ℝ)) ≤
      ((s.powersetCard k).card:ℝ)*(2 * exp (-x/128 * (radius s.card k:ℝ))) := by
  have h (j : ℕ) (hj : j ≤ s.card) (hr : radius s.card k ≤ j) :
      ∑ A ∈ s.powersetCard j, test x l A ≤ ((s.powersetCard j).card:ℝ)*
        exp (-x/128 * (radius s.card k:ℝ)) := by
    apply (hit hl hf hx h1 j).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by
      exact_mod_cast (show radius s.card k ≤ min (8*j) s.card by omega)) (by linarith))
  calc
    _ ≤ ∑ A ∈ s.powersetCard k, (test x l A + test x l (s \ A)) := by
      apply sum_le_sum
      intro A ha
      have he : ((s \ A) ∩ l).card = l.card - (A ∩ l).card := by
        rw [show (s \ A) ∩ l = l \ A by ext i; simp only [mem_sdiff,mem_inter]; grind,card_sdiff]
      unfold test radius
      rw [he]
      rcases min_choice (A ∩ l).card (l.card - (A ∩ l).card) with hm|hm <;>
        rw [hm] <;> linarith [exp_pos (-x * ((A ∩ l).card:ℝ)),
          exp_pos (-x * ((l.card - (A ∩ l).card:ℕ):ℝ))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_compl s k hk (test x l)]
      apply (add_le_add (h k hk (min_le_left ..)) (h _ (Nat.sub_le _ _) (min_le_right ..))).trans_eq
      rw [card_powersetCard,card_powersetCard,Nat.choose_symm hk]
      ring
end
end Sphere
