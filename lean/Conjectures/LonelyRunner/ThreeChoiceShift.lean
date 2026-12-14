import Mathlib

/- Formulation and greedy choice argument by lXiaoSel1, in the official brief
for L-lonely-runner-three-choice-shift. Background survey by Guillem Perarnau
and Oriol Serra, https://arxiv.org/abs/2409.20160v3.
The formal argument below preserves every previously settled row for every
admissible completion of the chosen initial segment. -/

namespace RunnerThree
open Finset
noncomputable section

def gap (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

theorem norm_gap (x : ℝ) : gap x = ‖(x : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq,abs_sub_round_eq_min]
  rfl

theorem gap_add (x y : ℝ) : gap (x+y) ≤ gap x + gap y := by
  rw [norm_gap,norm_gap,norm_gap,QuotientAddGroup.mk_add]
  exact norm_add_le _ _

theorem gap_neg (x : ℝ) : gap (-x) = gap x := by
  rw [norm_gap,norm_gap,QuotientAddGroup.mk_neg,norm_neg]

theorem gap_lost (x d : ℝ) : gap x - gap d ≤ gap (x+d) := by
  have h := gap_add (x+d) (-d)
  rw [add_neg_cancel_right,gap_neg] at h
  exact sub_le_iff_le_add.mpr h

def digit (d : ℤ) := d = -1 ∨ d = 0 ∨ d = 1

theorem gap_digit (x : ℝ) {d : ℤ} (hd : digit d) : gap (x * d) ≤ gap x := by
  rcases hd with rfl | rfl | rfl
  · simp [gap_neg]
  · simpa [gap] using (show 0 ≤ min (Int.fract x) (1 - Int.fract x) from
      le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le))
  · simp

theorem gap_sum {e : ℕ} (s : Finset (Fin e)) (a : Fin e → ℝ)
    (d : Fin e → ℤ) (hd : ∀ j, digit (d j)) :
    gap (∑ j ∈ s, a j * d j) ≤ ∑ j ∈ s, gap (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [gap]
  | @insert j t hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (gap_add _ _).trans (add_le_add (gap_digit _ (hd j)) ih)

theorem safe {x : ℝ} (m : ℤ) (hl : 1/3 ≤ x - m) (hu : x - m ≤ 2/3) :
    1/3 ≤ gap x := by
  have he : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [gap,Int.fract,he]
  exact le_min hl (by linarith)

theorem choose (x : ℝ) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    ∃ d : ℤ, digit d ∧ 1/3 ≤ gap (x + (s:ℝ)/3*d) := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  by_cases hl : x - ⌊x⌋ < 1/3
  · refine ⟨s,by unfold digit; tauto,?_⟩
    apply safe ⌊x⌋ <;> rcases hs with rfl | rfl <;> norm_num <;> linarith
  by_cases hu : x - ⌊x⌋ ≤ 2/3
  · refine ⟨0,Or.inr (Or.inl rfl),?_⟩
    simpa using safe ⌊x⌋ (not_lt.mp hl) hu
  · refine ⟨-s,?_,?_⟩
    · rcases hs with rfl | rfl <;> norm_num [digit]
    · apply safe ⌊x⌋ <;> rcases hs with rfl | rfl <;> norm_num <;> linarith

theorem partition_row {e : ℕ} (i : Fin e) (f : Fin e → ℝ) :
    (∑ j, f j) = (∑ j ∈ univ.filter (fun j => j < i), f j) +
      f i + (∑ j ∈ univ.filter (fun j => i < j), f j) := by
  calc
    _ = ∑ j, ((if j < i then f j else 0) + (if i = j then f j else 0) +
        (if i < j then f j else 0)) := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [h,h.ne,not_lt.mpr h.le]
      · subst j
        simp
      · simp [h,h.ne',not_lt.mpr h.le]
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sum_filter,sum_filter]

theorem protect {e : ℕ} (i : Fin e) (a : Fin e → ℝ) (s : ℤ) (v : ℝ)
    (hs : s = -1 ∨ s = 1)
    (hbudget : gap (a i - (s:ℝ)/3) +
      (∑ j ∈ univ.filter (fun j => i < j), gap (a j)) ≤ 1/4)
    (b : Fin e → ℤ) :
    ∃ d : ℤ, digit d ∧ ∀ c : Fin e → ℤ, (∀ j, digit (c j)) →
      (∀ j, j < i → c j = b j) → c i = d →
      1/12 ≤ gap (v + ∑ j, a j * c j) := by
  let x := v + ∑ j ∈ univ.filter (fun j => j < i), a j * b j
  obtain ⟨d,hd,hideal⟩ := choose x s hs
  refine ⟨d,hd,?_⟩
  intro c hc hleft hhere
  let r := ∑ j ∈ univ.filter (fun j => i < j), a j * c j
  let u := (a i - (s:ℝ)/3) * d
  have hbound : gap (u+r) ≤ 1/4 :=
    (gap_add u r).trans ((add_le_add (gap_digit _ hd) (gap_sum _ a c hc)).trans hbudget)
  have hpre : (∑ j ∈ univ.filter (fun j => j < i), a j * c j) =
      ∑ j ∈ univ.filter (fun j => j < i), a j * b j := by
    apply sum_congr rfl
    intro j hj
    rw [hleft j (mem_filter.mp hj).2]
  have heq : (v + ∑ j, a j * c j) = (x + (s:ℝ)/3*d) + (u+r) := by
    rw [partition_row i (fun j => a j * c j), hpre, hhere]
    unfold x u r
    ring
  rw [heq]
  exact le_trans (by linarith only [hbound,hideal]) (gap_lost _ _)

theorem greedy {e : ℕ} (A : Fin e → Fin e → ℝ) (σ : Fin e → ℤ)
    (hs : ∀ i, σ i = -1 ∨ σ i = 1)
    (hbudget : ∀ i, gap (A i i - (σ i:ℝ)/3) +
      (∑ j ∈ univ.filter (fun j => i < j), gap (A i j)) ≤ 1/4)
    (z : Fin e → ℝ) :
    ∃ b : Fin e → ℤ, (∀ j, digit (b j)) ∧ (∀ i, 1/12 ≤ gap (z i + ∑ j, A i j * b j)) := by
  have rowsUntil (n : ℕ) (hn : n ≤ e) : ∃ b : Fin e → ℤ, (∀ j, digit (b j)) ∧
      ∀ i : Fin e, i.val < n → ∀ c : Fin e → ℤ, (∀ j, digit (c j)) →
        (∀ j, j ≤ i → c j = b j) → 1/12 ≤ gap (z i + ∑ j, A i j * c j) := by
    induction n with
    | zero =>
      exact ⟨fun _ => 0, fun _ => Or.inr (Or.inl rfl), fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ n ih =>
      obtain ⟨b,hb,hprev⟩ := ih (by omega)
      let k : Fin e := ⟨n,hn⟩
      obtain ⟨d,hd,hrow⟩ := protect k (A k) (σ k) (z k) (hs k) (hbudget k) b
      let b' : Fin e → ℤ := fun j => if j = k then d else b j
      have hkeep (j : Fin e) (hj : j < k) : b' j = b j := ite_eq_right hj.ne
      refine ⟨b',?_,?_⟩
      · intro j
        unfold b'
        split_ifs
        · exact hd
        · exact hb j
      · intro i hi c hc hmatch
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · refine hprev i hlt c hc ?_
          intro j hj
          exact (hmatch j hj).trans (hkeep j (lt_of_le_of_lt hj (show i < k from hlt)))
        · have he : i = k := Fin.ext heq
          subst i
          refine hrow c hc (fun j hj => (hmatch j hj.le).trans (hkeep j hj)) ?_
          exact (hmatch k le_rfl).trans (ite_eq_left rfl)
  obtain ⟨b,hb,h⟩ := rowsUntil e le_rfl
  exact ⟨b,hb,fun i => h i i.isLt b hb (fun _ _ => rfl)⟩

end
end RunnerThree

theorem Conjectures.LonelyRunner.ThreeChoiceShift : (by
  classical
  exact ∀ (e : ℕ), 1 ≤ e → ∀ (A : Fin e → Fin e → ℝ) (σ : Fin e → ℤ),
    (∀ i, σ i = -1 ∨ σ i = 1) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    (∀ i, ρ (A i i - (σ i : ℝ) / 3) +
      (∑ j ∈ Finset.univ.filter (fun j => i < j), ρ (A i j)) ≤ 1 / 4) →
    ∀ z : Fin e → ℝ, ∃ ε : Fin e → ℤ,
      (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) ∧
      (∀ i, 1 / 12 ≤ ρ (z i + ∑ j, A i j * (ε j : ℝ)))) := by
  intro e _ A σ hs ρ hb z
  exact RunnerThree.greedy A σ hs hb z
