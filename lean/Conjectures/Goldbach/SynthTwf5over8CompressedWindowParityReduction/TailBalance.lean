import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PackExpansion

/-! Greedy grouping with a variable residual level. The excess over the
remaining tail, with multiplicities one and two, governs the two losses
in the dispersion inequalities. No ordering hypothesis on the atoms is used. -/

noncomputable section
namespace Compressed
open WangS1.Split (mass mass_cons mass_nil mass_append)
variable {α : Type*} {v : α → ℝ} {xs ys : List α} {x : α}
variable {U V A K : ℝ}

def excess (v : α → ℝ) (c : ℝ) : List α → ℝ
  | [] => 0
  | i :: l => max (c*v i - mass v l) (excess v c l)

lemma excess_pos (v : α → ℝ) (c : ℝ) (l : List α) : 0 ≤ excess v c l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [excess]; exact ih.trans (le_max_right _ _)

def Profile (v : α → ℝ) : ℝ → List α → Prop
  | R, [] => 0 ≤ R
  | R, i :: l => 0 ≤ v i ∧ 2.75*v i ≤ R ∧
      ∃ T, T ≤ R-v i ∧ T ≤ 2*R-4*v i ∧ Profile v T l

lemma Profile.small (ht : mass v xs + 0.00011 ≤ U)
    (hc : ∀ i ∈ xs, 0 ≤ v i ∧ v i ≤ 0.000055) : Profile v U xs := by
  induction xs generalizing U with
  | nil => rw [Profile]; rw [mass_nil] at ht; linarith
  | cons i l ih =>
    have hp : 0 ≤ mass v l :=
      List.sum_nonneg fun y hy => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        exact (hc j (List.mem_cons_of_mem _ hj)).1
    obtain ⟨hi,hu⟩ := hc i List.mem_cons_self
    rw [mass_cons] at ht
    rw [Profile]
    refine ⟨hi,by linarith,U-v i,le_rfl,by linarith,ih (by linarith) ?_⟩
    exact fun j hj => hc j (List.mem_cons_of_mem _ hj)

structure Balance (v : α → ℝ) (xs : List α) (U : ℝ) : Prop where
  pos : 0 ≤ mass v xs
  single : 1.75 * excess v 1 xs ≤ U - mass v xs
  linear : excess v 2 xs ≤ U - mass v xs + 0.25 * mass v xs
  both : excess v 2 xs + 1.5 * excess v 1 xs ≤ 2*(U - mass v xs)

set_option maxHeartbeats 650000 in
lemma Profile.balance (h : Profile v U xs) : Balance v xs U := by
  induction xs generalizing U with
  | nil =>
    rw [Profile] at h
    constructor <;> simp only [mass_nil,excess] <;> linarith
  | cons i l ih =>
    rw [Profile] at h
    obtain ⟨hi,hu,T,hT,hT',hp⟩ := h
    obtain ⟨hl,h₁,h₂,h₃⟩ := ih hp
    have hz := excess_pos v 1 l
    constructor
    · rw [mass_cons]; linarith only [hi,hl]
    · rw [excess,mass_cons]
      rcases le_total (v i - mass v l) (excess v 1 l) with e|e
      · rw [one_mul,max_eq_right e]; linarith only [hT,h₁]
      · rw [one_mul,max_eq_left e]; linarith only [hu,hl]
    · rw [excess,mass_cons]
      rcases le_total (2*v i - mass v l) (excess v 2 l) with e|e
      · rw [max_eq_right e]; linarith only [hT,h₂,hi]
      · rw [max_eq_left e]; linarith only [hu,hl]
    · rw [excess,excess,mass_cons,one_mul]
      rcases le_total (2*v i - mass v l) (excess v 2 l) with e|e <;>
        rcases le_total (v i - mass v l) (excess v 1 l) with f|f
      · rw [max_eq_right e,max_eq_right f]; linarith only [h₃,hT]
      · rw [max_eq_right e,max_eq_left f]; linarith only [h₂,hT,hu,hl,hi]
      · rw [max_eq_left e,max_eq_right f]; linarith only [h₁,hT',hz]
      · rw [max_eq_left e,max_eq_left f]; linarith only [hu,hl]

private lemma shift (i : α) (a b c : List α) :
    (i :: (a ++ b ++ c)).Perm (a ++ (i::b) ++ c) := by
  rw [List.append_assoc,List.append_assoc,List.cons_append]
  exact List.perm_middle.symm

set_option maxHeartbeats 900000 in
theorem greedy (v : α → ℝ) (xs : List α) (ha : 0 ≤ A) (hk : 0 ≤ K) :
    ∃ q w d : List α, xs.Perm (q ++ w ++ d) ∧ mass v q ≤ A ∧ mass v d ≤ K ∧
      (w = [] ∧ d = [] ∨ A - mass v q ≤ excess v 1 xs) ∧
      (w = [] ∨ A - mass v q + (K - mass v d) ≤ excess v 2 xs) := by
  induction xs generalizing A K with
  | nil => exact ⟨[],[],[],List.Perm.nil,by simpa,by simpa,.inl ⟨rfl,rfl⟩,.inl rfl⟩
  | cons i l ih =>
    by_cases hq : v i ≤ A
    · obtain ⟨q,w,d,hp,h1,h2,h3,h4⟩ := ih (A := A-v i) (by linarith) hk
      refine ⟨i::q,w,d,hp.cons _,by rw [mass_cons]; linarith,h2,?_,?_⟩
      · exact h3.imp_right fun e => by
          rw [mass_cons,excess]; exact le_max_of_le_right (by linarith)
      · exact h4.imp_right fun e => by
          rw [mass_cons,excess]; exact le_max_of_le_right (by linarith)
    by_cases hd : v i ≤ K
    · obtain ⟨q,w,d,hp,h1,h2,h3,h4⟩ := ih ha (K := K-v i) (by linarith)
      refine ⟨q,w,i::d,(hp.cons _).trans List.perm_middle.symm,h1,
        by rw [mass_cons]; linarith,.inr ?_,?_⟩
      · rw [excess]
        rcases h3 with ⟨rfl,rfl⟩|h
        · have e := (hp.map v).sum_eq
          simp only [List.append_nil] at e
          change mass v l = mass v q at e
          exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right h
      · exact h4.imp_right fun e => by
          rw [mass_cons,excess]; exact le_max_of_le_right (by linarith)
    obtain ⟨q,w,d,hp,h1,h2,h3,h4⟩ := ih ha hk
    have e : mass v l = mass v q + mass v w + mass v d := by
      rw [← mass_append,← mass_append]; exact (hp.map v).sum_eq
    refine ⟨q,i::w,d,(hp.cons _).trans (shift _ _ _ _),h1,h2,.inr ?_,.inr ?_⟩
    · rw [excess]
      rcases h3 with ⟨rfl,rfl⟩|h
      · rw [mass_nil] at e
        exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right h
    · rw [excess]
      rcases h4 with rfl|h
      · rw [mass_nil] at e
        exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right h

end Compressed
