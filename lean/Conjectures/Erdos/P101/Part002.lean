import Mathlib
import Conjectures.Erdos.P101.Part001

/-
Part of the port of ThVerg/open-math-agents pull request 275917 (commit 0d405e1df0902c7aacd088d16ad724480742e6c1,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P101.
-/


section SourceFiniteMask

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}

abbrev Mask (Ω : ℕ → Type*) := ∀ n, Ω n → Prop
abbrev Objective (Ω : ℕ → Type*) := ∀ n, (Ω n → Prop) → ℝ

def light (A : Mask Ω) : Values Ω := fun n x => gate (A n x)

def eval (J : Objective Ω) (A : Mask Ω) : ℕ → ℝ := fun n => J n (A n)

def Stable (π : Perms Ω) (A : Mask Ω) : Prop := Invariant π (light A)

structure Optimal (π : Perms Ω) (J : Objective Ω) (A : Mask Ω) : Prop where
  stable : Stable π A
  maximal : ∀ B, Stable π B → limit (eval J B) ≤ limit (eval J A)

def upper (J : Objective Ω) (K : ℝ) : Prop := ∀ n A, |J n A| ≤ K

omit [∀ n, Fintype (Ω n)] in
theorem light_bounded (A : Mask Ω) : Bounded (light A) 1 :=
  fun _ _ => (abs_of_nonneg (gate_nonneg _)).le.trans (gate_le _)

omit [∀ n, Fintype (Ω n)] in
theorem upper.converges {J : Objective Ω} {K : ℝ} (h : upper J K) (A : Mask Ω) :
    Tendsto (eval J A) U (𝓝 (limit (eval J A))) :=
  limit_bounded (.of_forall fun n => h n (A n))

theorem Stable.all (π : Perms Ω) : Stable π (fun _ _ => True) :=
  Near.refl (light (fun _ _ => True))

theorem optimal_exists (π : Perms Ω) {J : Objective Ω} {K : ℝ} (h : upper J K) :
    ∃ A : Mask Ω, Optimal π J A := by
  let S := (fun A => limit (eval J A)) '' {A | Stable π A}
  have hs : S.Nonempty := ⟨_, _, Stable.all π, rfl⟩
  have hb : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    exact le_of_tendsto (h.converges A) (.of_forall fun n =>
      (le_abs_self (eval J A n)).trans (h n (A n)))
  let β := sSup S
  let t := fun j : ℕ => (1 : ℝ)/(j+1)
  have ht (j) : 0 < t j := by unfold t; positivity
  have hx (j : ℕ) : ∃ A, Stable π A ∧ β - t j < limit (eval J A) := by
    obtain ⟨_, ⟨A, hA, rfl⟩, hA'⟩ := exists_lt_of_lt_csSup hs (sub_lt_self β (ht j))
    exact ⟨A, hA, hA'⟩
  choose A hA hA' using hx
  let p := fun j n => diff (act π (light (A j))) (light (A j)) n ≤ t j ∧
    β - t j < eval J (A j) n
  have hp (j) : ∀ᶠ n in U, p j n :=
    (Near.eventually (hA j) (ht j)).and ((tendsto_order.mp (h.converges (A j))).1 _ (hA' j))
  obtain ⟨ν, hν, hv⟩ := slow p hp
  let B : Mask Ω := fun n => A (ν n) n
  have htend : Tendsto (fun n => t (ν n)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
  refine ⟨B, ⟨?_, ?_⟩⟩
  · apply squeeze_zero' (.of_forall (diff_nonneg _ _)) _ htend
    exact hv.mono fun n hn => (hn (ν n) le_rfl).1
  · intro C hC
    apply (show limit (eval J C) ≤ β from le_csSup hb ⟨C, hC, rfl⟩).trans
    have hl := htend.const_sub β
    rw [sub_zero] at hl
    exact le_of_tendsto_of_tendsto hl (h.converges B)
      (hv.mono fun n hn => (hn (ν n) le_rfl).2.le)

section
variable {α : Type*} [Fintype α] [Nonempty α]

theorem sparse_band (f : α → ℝ) {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 0 < d) :
    ∃ i ∈ range m, freq (fun x => i*d ≤ f x ∧ f x < (i+1)*d) ≤ 1/(m : ℝ) := by
  let p := fun (i : ℕ) (x : α) => i*d ≤ f x ∧ f x < (i+1)*d
  have he (x : α) : ∑ i ∈ range m, gate (p i x) ≤ 1 := by
    by_cases h : ∃ i ∈ range m, p i x
    · obtain ⟨i, hi, hix⟩ := h
      rw [sum_eq_single_of_mem i hi _]
      · exact gate_le _
      · intro j _ hji
        apply gate_of_not
        intro hjx
        rcases lt_or_gt_of_ne hji with hj | hj
        · have hh : ((j : ℝ)+1)*d ≤ i*d := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hj : (j : ℝ) + 1 ≤ i) hd.le
          exact (hjx.2.trans_le (hh.trans hix.1)).false
        · have hh : ((i : ℝ)+1)*d ≤ j*d := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hj : (i : ℝ) + 1 ≤ j) hd.le
          exact (hix.2.trans_le (hh.trans hjx.1)).false
    · rw [sum_eq_zero (fun i hi => gate_of_not (fun hx => h ⟨i, hi, hx⟩))]
      exact zero_le_one
  have hb : ∑ i ∈ range m, freq (p i) ≤ 1 := by
    unfold freq
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun x _ => he x
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne')
  apply hb.trans
  rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self (by positivity : (m : ℝ) ≠ 0)]

omit [Fintype α] [Nonempty α] in
theorem gate_delta_le (p q : Prop) : |gate p - gate q| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith only [gate_nonneg p, gate_nonneg q, gate_le p, gate_le q]

omit [Fintype α] [Nonempty α] in
theorem gate_jump (x y r d : ℝ) (hd : 0 < d) :
    |gate (y < r + d/2) - gate (x < r + d/2)| ≤
      gate (r ≤ x ∧ x < r+d) + (2/d) * |y - x| := by
  by_cases h : r ≤ x ∧ x < r+d
  · rw [gate_of h]
    exact (gate_delta_le _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [gate_of_not h, zero_add]
  by_cases he : y < r + d/2 ↔ x < r + d/2
  · rw [propext he, sub_self, abs_zero]
    positivity
  apply (gate_delta_le _ _).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have hb := abs_le.mp (le_refl |y-x|)
  rcases le_or_gt r x with hx | hx
  · have hx' : r + d ≤ x := le_of_not_gt (fun h' => h ⟨hx, h'⟩)
    have hy : y < r + d/2 := by
      by_contra hn
      exact he (iff_of_false hn (by linarith))
    linarith
  · have hy : r + d/2 ≤ y := le_of_not_gt (fun hn => he (iff_of_true hn (by linarith)))
    linarith

theorem finite_threshold (π : Equiv.Perm α) (f : α → ℝ) {m : ℕ} (hm : 0 < m)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧
      (𝔼 x, |gate (f (π x) < r) - gate (f x < r)|) ≤
        1/(m : ℝ) + (2/(b/m)) * 𝔼 x, |f (π x) - f x| := by
  let d := b / m
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨i, hi, h⟩ := sparse_band f hm hd
  refine ⟨i*d + d/2, by positivity, ?_, ?_⟩
  · have hi' : ((i : ℝ)+1)*d ≤ m*d := mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi : (i : ℝ) + 1 ≤ m) hd.le
    have he : (m : ℝ)*d = b := by unfold d; field_simp
    linarith
  · apply le_trans _ (add_le_add h (le_refl _))
    rw [freq, mul_expect, ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    rw [add_mul, one_mul]
    exact gate_jump _ _ _ d hd

end

theorem Invariant.threshold [∀ n, Nonempty (Ω n)] {f : Values Ω} (h : Invariant π f)
    {b : ℝ} (hb : 0 < b) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n ∧ r n < b) ∧ Stable π (fun n x => f n x < r n) := by
  let c := fun j : ℕ => 2/(b/((j : ℝ)+1))
  let t := fun j : ℕ => 1/((j : ℝ)+1)
  have ht (j) : 0 < t j := by unfold t; positivity
  have hc (j) : Tendsto (fun n => c j * diff (act π f) f n) U (𝓝 0) := Near.scale_zero h
  obtain ⟨ν, hν, hv⟩ := slow (fun j n => c j * diff (act π f) f n < t j)
    (fun j => (tendsto_order.mp (hc j)).2 _ (ht j))
  choose r hr hr' hd using fun n =>
    finite_threshold (π n) (f n) (Nat.succ_pos (ν n)) hb
  refine ⟨r, fun n => ⟨hr n, hr' n⟩, ?_⟩
  have htend : Tendsto (fun n => t (ν n)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
  have h2 := htend.add htend
  rw [zero_add] at h2
  apply squeeze_zero' (.of_forall (diff_nonneg _ _)) _ h2
  filter_upwards [hv] with n hn
  have he := hd n
  rw [Nat.cast_succ] at he
  exact he.trans (add_le_add le_rfl (hn (ν n) le_rfl).le)

def meet (A B : Mask Ω) : Mask Ω := fun n x => A n x ∧ B n x
def omitMask (A : Mask Ω) : Mask Ω := fun n x => ¬ A n x

theorem gate_not (p : Prop) : gate (¬p) = 1 - gate p := by
  by_cases h : p
  · rw [gate_of h, gate_of_not (not_not.mpr h), sub_self]
  · rw [gate_of_not h, gate_of h, sub_zero]

theorem gate_and_gap (p q p' q' : Prop) :
    |gate (p ∧ q) - gate (p' ∧ q')| ≤ |gate p - gate p'| + |gate q - gate q'| := by
  have h₁ (u v w : Prop) : |gate (u ∧ w) - gate (v ∧ w)| ≤ |gate u - gate v| := by
    by_cases hw : w
    · simp only [hw, and_true, le_refl]
    · simp only [hw, and_false, sub_self, abs_zero, abs_nonneg]
  apply (abs_sub_le _ (gate (p' ∧ q)) _).trans
  apply add_le_add (h₁ p p' q)
  rw [show p' ∧ q ↔ q ∧ p' from and_comm, show p' ∧ q' ↔ q' ∧ p' from and_comm]
  exact h₁ _ _ _

theorem Stable.compl {A : Mask Ω} (h : Stable π A) : Stable π (omitMask A) := by
  have he : diff (act π (light (omitMask A))) (light (omitMask A)) =
      diff (act π (light A)) (light A) := by
    funext n
    apply expect_congr rfl
    intro x _
    simp only [act, light, omitMask, gate_not, sub_sub_sub_cancel_left, abs_sub_comm]
  rwa [Stable, Invariant, Near, he]

theorem Stable.inter {A B : Mask Ω} (ha : Stable π A) (hb : Stable π B) :
    Stable π (meet A B) := by
  have hh := Filter.Tendsto.add ha hb
  rw [add_zero] at hh
  apply squeeze_zero (diff_nonneg _ _) _ hh
  intro n
  unfold diff
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => gate_and_gap _ _ _ _

theorem Invariant.const (π : Perms Ω) (r : ℝ) : Invariant π (fun _ _ => r) :=
  Near.refl (fun _ _ => r)

theorem Invariant.lipschitz {f : Values Ω} (h : Invariant π f) {c : ℝ} (φ : ℝ → ℝ)
    (hφ : ∀ x y, |φ x - φ y| ≤ c * |x-y|) :
    Invariant π (fun n x => φ (f n x)) := by
  apply squeeze_zero (diff_nonneg _ _) _ (Near.scale_zero (r := c) h)
  intro n
  unfold diff
  rw [mul_expect]
  exact expect_le_expect fun _ _ => hφ _ _

theorem Invariant.abs {f : Values Ω} (h : Invariant π f) :
    Invariant π (fun n x => |f n x|) :=
  h.lipschitz (c := 1) _ fun x y => by rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub _ _

theorem Invariant.scale {f : Values Ω} (h : Invariant π f) (r : ℝ) :
    Invariant π (fun n x => r * f n x) :=
  h.lipschitz (c := |r|) (fun x => r*x) fun x y => by rw [← mul_sub, abs_mul]

theorem Invariant.add {f g : Values Ω} (h : Invariant π f) (h' : Invariant π g) :
    Invariant π (fun n x => f n x + g n x) := by
  have hh := Filter.Tendsto.add h h'
  rw [add_zero] at hh
  apply squeeze_zero (diff_nonneg _ _) _ hh
  intro n
  unfold diff
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  unfold act
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem Invariant.sub {f g : Values Ω} (h : Invariant π f) (h' : Invariant π g) :
    Invariant π (fun n x => f n x - g n x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.scale (-1))

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteMask

section SourceFiniteRoot

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

abbrev Root (Ω : ℕ → Type*) := ∀ n, Ω n

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

def sample (r : Root Ω) (f : Values Ω) : ℕ → ℝ := fun n => f n (r n)
def here (r : Root Ω) (f : Values Ω) : ℝ := limit (sample r f)
def move (π : Perms Ω) (r : Root Ω) : Root Ω := fun n => π n (r n)

def Typical (P : Root Ω → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : Mask Ω, (∀ᶠ n in U, freq (A n) ≤ ε) ∧
    ∀ r : Root Ω, (∀ᶠ n in U, ¬ A n (r n)) → P r

def dyad (j : ℕ) : ℝ := (1 / (2 : ℝ))^j

theorem dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity

theorem dyad_zero : Tendsto dyad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyad_sum (S : Finset ℕ) : ∑ i ∈ S, dyad i ≤ 2 := by
  apply (summable_geometric_two.sum_le_tsum S (fun i _ => (dyad_pos i).le)).trans_eq
  exact tsum_geometric_two

theorem dyad_add (j k : ℕ) : dyad (j+k) = dyad j * dyad k := pow_add _ _ _

variable {P Q : Root Ω → Prop}

theorem Typical.of_forall (h : ∀ r, P r) : Typical P := by
  intro ε hε
  refine ⟨fun _ _ => False, .of_forall ?_, fun r _ => h r⟩
  intro n
  simp [freq, gate, Finset.expect, hε.le]

theorem Typical.mono (h : Typical P) (h' : ∀ r, P r → Q r) : Typical Q := by
  intro ε hε
  obtain ⟨A, hA, hp⟩ := h _ hε
  exact ⟨A, hA, fun r hr => h' _ (hp r hr)⟩

theorem Typical.and (hp : Typical P) (hq : Typical Q) : Typical (fun r => P r ∧ Q r) := by
  intro ε hε
  obtain ⟨A, hA, hp'⟩ := hp _ (half_pos hε)
  obtain ⟨B, hB, hq'⟩ := hq _ (half_pos hε)
  refine ⟨fun n x => A n x ∨ B n x, ?_, ?_⟩
  · filter_upwards [hA, hB] with n hn hn'
    exact (freq_or _ _).trans ((add_le_add hn hn').trans (by linarith))
  · intro r hr
    exact ⟨hp' r (hr.mono fun _ hn hx => hn (.inl hx)),
      hq' r (hr.mono fun _ hn hx => hn (.inr hx))⟩

theorem Typical.move (h : Typical P) (π : Perms Ω) :
    Typical (fun r => P (Arrays.move π r)) := by
  intro ε hε
  obtain ⟨A, hA, hp⟩ := h _ hε
  exact ⟨fun n x => A n (π n x), hA.mono fun n hn => (freq_perm (π n) _).le.trans hn,
    fun r hr => hp _ hr⟩

theorem unite (A : ℕ → Mask Ω) (c : ℕ → ℝ) {ε : ℝ}
    (hc : ∀ j, ∀ᶠ n in U, freq (A j n) ≤ c j)
    (hs : ∀ S : Finset ℕ, ∑ j ∈ S, c j ≤ ε) :
    ∃ B : Mask Ω, (∀ᶠ n in U, freq (B n) ≤ ε) ∧
      ∀ r : Root Ω, (∀ᶠ n in U, ¬ B n (r n)) → ∀ j, ∀ᶠ n in U, ¬ A j n (r n) := by
  obtain ⟨ν, hν, hv⟩ := slow (fun j n => freq (A j n) ≤ c j) hc
  refine ⟨fun n x => ∃ j ∈ range (ν n + 1), A j n x, ?_, ?_⟩
  · filter_upwards [hv] with n hn
    exact (freq_union _ (fun j => A j n)).trans
      ((sum_le_sum (fun j hj => hn j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans (hs _))
  · intro r hr j
    filter_upwards [hr, hν.eventually (eventually_ge_atTop j)] with n hn hj
    exact fun hx => hn ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), hx⟩

theorem Typical.nat {T : ℕ → Root Ω → Prop} (h : ∀ j, Typical (T j)) :
    Typical (fun r => ∀ j, T j r) := by
  intro ε hε
  choose A hA hT using fun j => h j (ε/2 * dyad j) (mul_pos (half_pos hε) (dyad_pos j))
  have hs (S : Finset ℕ) : ∑ j ∈ S, ε/2 * dyad j ≤ ε := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (dyad_sum S) (half_pos hε).le).trans (by linarith)
  obtain ⟨B, hB, hu⟩ := unite A _ hA hs
  exact ⟨B, hB, fun r hr j => hT j r (hu r hr j)⟩

theorem Typical.all {ι : Type*} [Countable ι] {T : ι → Root Ω → Prop}
    (h : ∀ i, Typical (T i)) : Typical (fun r => ∀ i, T i r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact .of_forall fun _ i => isEmptyElim i
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  apply (Typical.nat (fun j => h (f j))).mono
  intro r hr i
  obtain ⟨j, rfl⟩ := hf i
  exact hr j

theorem Typical.exists [∀ n, Nonempty (Ω n)] (h : Typical P) (A : Mask Ω) {δ : ℝ}
    (hδ : 0 < δ) (hA : ∀ᶠ n in U, δ ≤ freq (A n)) :
    ∃ r : Root Ω, P r ∧ ∀ᶠ n in U, A n (r n) := by
  obtain ⟨B, hB, hp⟩ := h _ (half_pos hδ)
  let r := fun n => Classical.epsilon (fun x => A n x ∧ ¬ B n x)
  have he : ∀ᶠ n in U, A n (r n) ∧ ¬ B n (r n) := by
    filter_upwards [hA, hB] with n ha hb
    apply Classical.epsilon_spec (p := fun x => A n x ∧ ¬ B n x)
    by_contra! h'
    have h₁ := freq_mono h'
    linarith
  exact ⟨r, hp r (he.mono fun _ hn => hn.2), he.mono fun _ hn => hn.1⟩

theorem Typical.tail {A : ℕ → Mask Ω} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ∀ᶠ n in U, freq (A j n) ≤ C * dyad j) :
    Typical (fun r => ∀ᶠ j in atTop, ∀ᶠ n in U, ¬ A j n (r n)) := by
  intro ε hε
  have ht := (dyad_zero.const_mul C).mul_const 2
  rw [mul_zero, zero_mul] at ht
  obtain ⟨m, hm⟩ := ((tendsto_order.mp ht).2 _ hε).exists
  have hs (S : Finset ℕ) : ∑ j ∈ S, C * dyad (m+j) ≤ ε := by
    simp only [dyad_add, ← mul_assoc, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (dyad_sum S) (mul_nonneg hC (dyad_pos m).le)).trans hm.le
  obtain ⟨B, hB, h'⟩ := unite (fun j => A (m+j)) _ (fun j => h (m+j)) hs
  refine ⟨B, hB, ?_⟩
  intro r hr
  filter_upwards [eventually_ge_atTop m] with j hj
  simpa only [Nat.add_sub_of_le hj] using h' r hr (j-m)

theorem Typical.rare {A : Mask Ω} (h : Tendsto (fun n => freq (A n)) U (𝓝 0)) :
    Typical (fun r => ∀ᶠ n in U, ¬ A n (r n)) := by
  intro ε hε
  exact ⟨A, ((tendsto_order.mp h).2 _ hε).mono fun _ hn => hn.le, fun _ hr => hr⟩

omit [∀ n, Fintype (Ω n)] in
theorem Bounded.sample_limit {f : Values Ω} {M : ℝ} (hf : Bounded f M) (r : Root Ω) :
    Tendsto (sample r f) U (𝓝 (here r f)) := limit_bounded (.of_forall fun n => hf n (r n))

omit [∀ n, Fintype (Ω n)] in
theorem Bounded.here_le {f : Values Ω} {M : ℝ} (hf : Bounded f M) (r : Root Ω) :
    |here r f| ≤ M := le_of_tendsto (hf.sample_limit r).abs (.of_forall fun n => hf n _)

theorem Typical.finite {f : Values Ω} {M : ℝ} (h : ∀ᶠ n in U, mass f n ≤ M) :
    Typical (fun r => Tendsto (sample r f) U (𝓝 (here r f))) := by
  intro ε hε
  have ht : Tendsto (fun j : ℕ => M/j) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  obtain ⟨J, hJ, hJ0⟩ := (((tendsto_order.mp ht).2 _ hε).and (eventually_gt_atTop 0)).exists
  refine ⟨fun n x => (J : ℝ) < |f n x|, ?_, ?_⟩
  · filter_upwards [h] with n hn
    have hpos : (0 : ℝ) < J := by exact_mod_cast hJ0
    exact (freq_markov hpos (fun x => abs_nonneg (f n x)) (fun _ hx => hx.le)).trans
      ((div_le_div_of_nonneg_right hn hpos.le).trans hJ.le)
  · intro r hr
    exact limit_bounded (M := J) (hr.mono fun _ hn => le_of_not_gt hn)

theorem Near.typical {f g : Values Ω} (h : Near f g) :
    Typical (fun r => Tendsto (fun n => f n (r n) - g n (r n)) U (𝓝 0)) := by
  have ht (j) : Tendsto (fun n => freq (fun x => dyad j < |f n x - g n x|)) U (𝓝 0) := by
    have hh := Filter.Tendsto.div_const h (dyad j)
    rw [zero_div] at hh
    exact squeeze_zero (fun _ => freq_nonneg _) (fun n => freq_diff_le _ _ n (dyad_pos j)) hh
  apply (Typical.nat (T := fun j r => ∀ᶠ n in U, ¬dyad j < |f n (r n) - g n (r n)|)
    (fun j => Typical.rare (ht j))).mono
  intro r hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_order.mp dyad_zero).2 _ hε).exists
  filter_upwards [hr j] with n hn
  rw [Real.dist_eq, sub_zero]
  exact (le_of_not_gt hn).trans_lt hj

theorem Near.here_eq {f g : Values Ω} {M K : ℝ} (h : Near f g)
    (hf : Bounded f M) (hg : Bounded g K) :
    Typical (fun r => here r f = here r g) :=
  h.typical.mono fun r hr => sub_eq_zero.mp
    (tendsto_nhds_unique ((hf.sample_limit r).sub (hg.sample_limit r)) hr)

theorem Typical.small {F : ℕ → Values Ω} {M : ℝ} (hb : ∀ j, Bounded (F j) M)
    (h : ∀ t : ℝ, 0 < t → ∃ j, ∀ᶠ n in U, mass (F j) n ≤ t) :
    Typical (fun r => ∀ ε : ℝ, 0 < ε → ∃ j, |here r (F j)| < ε) := by
  have ht (k : ℕ) : Typical (fun r => ∃ j, |here r (F j)| ≤ dyad k) := by
    intro δ hδ
    have hk := dyad_pos k
    obtain ⟨j, hj⟩ := h (δ*dyad k) (by positivity)
    refine ⟨fun n x => dyad k < |F j n x|, ?_, ?_⟩
    · filter_upwards [hj] with n hn
      exact (freq_markov hk (fun x => abs_nonneg (F j n x)) (fun _ hx => hx.le)).trans
        ((div_le_iff₀ hk).mpr hn)
    · intro r hr
      exact ⟨j, le_of_tendsto ((hb j).sample_limit r).abs
        (hr.mono fun _ hn => le_of_not_gt hn)⟩
  apply (Typical.nat ht).mono
  intro r hr ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.mp dyad_zero).2 _ hε).exists
  obtain ⟨j, hj⟩ := hr k
  exact ⟨j, hj.trans_lt hk⟩

def Long (F : ℕ → Values Ω) (g : Values Ω) (r : Root Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in U, |F j n (r n) - g n (r n)| < ε

theorem Profile.typical {F : ℕ → Values Ω} {g : Values Ω} (h : Profile F g) :
    Typical (Long F g) := by
  have ht (i : ℕ) :
      Typical (fun r => ∀ᶠ j in atTop, ∀ᶠ n in U, |F j n (r n) - g n (r n)| ≤ dyad i) := by
    intro ε hε
    obtain ⟨m, hm⟩ := h _ (dyad_pos i) _ hε
    let A := fun k n (x : Ω n) => ∃ j : ℕ, m ≤ j ∧ j ≤ k ∧ dyad i < |F j n x - g n x|
    obtain ⟨ν, hν, hv⟩ := slow (fun k n => freq (A k n) ≤ ε) hm
    refine ⟨fun n => A (ν n) n, hv.mono (fun n hn => hn (ν n) le_rfl), ?_⟩
    intro r hr
    filter_upwards [eventually_ge_atTop m] with j hj
    filter_upwards [hr, hν.eventually (eventually_ge_atTop j)] with n hn hjn
    exact le_of_not_gt (fun hx => hn ⟨j, hj, hjn, hx⟩)
  apply (Typical.nat ht).mono
  intro r hr ε hε
  obtain ⟨i, hi⟩ := ((tendsto_order.mp dyad_zero).2 _ hε).exists
  exact (hr i).mono fun _ hj => hj.mono fun _ hn => hn.trans_lt hi

omit [∀ n, Fintype (Ω n)] in
theorem Long.converges {F : ℕ → Values Ω} {g : Values Ω} {r : Root Ω} (h : Long F g r)
    (hf : ∀ j, Tendsto (sample r (F j)) U (𝓝 (here r (F j))))
    (hg : Tendsto (sample r g) U (𝓝 (here r g))) :
    Tendsto (fun j => here r (F j)) atTop (𝓝 (here r g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with j hj
  rw [Real.dist_eq]
  exact (le_of_tendsto ((hf j).sub hg).abs (hj.mono fun _ hn => hn.le)).trans_lt (half_lt_self hε)

theorem Profile.converges {F : ℕ → Values Ω} {g : Values Ω} {M K : ℝ}
    (h : Profile F g) (hf : ∀ j, Bounded (F j) M) (hg : Bounded g K) :
    Typical (fun r => Tendsto (fun j => here r (F j)) atTop (𝓝 (here r g))) :=
  h.typical.mono fun r hr => hr.converges (fun j => (hf j).sample_limit r) (hg.sample_limit r)

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteRoot

section SourceFiniteSpatial

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

open Average

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

structure Plane (Ω : ℕ → Type*) where
  x : Perms Ω
  y : Perms Ω
  commute : ∀ n, Commute (x n) (y n)

def orient (π : Perms Ω) (b : Bool) : Perms Ω := if b then π else inv π
def signed (b : Bool) (i : ℕ) : ℤ := if b then i else -(i : ℤ)

def rectangle (f : ℤ × ℤ → ℝ) (u v : Bool) (i j : ℕ) : ℝ :=
  𝔼 b ∈ range j, 𝔼 a ∈ range i, f (signed u a, signed v b)

def RectMean (f : ℤ × ℤ → ℝ) (c : ℝ) : Prop :=
  ∀ u v : Bool, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, |rectangle f u v i j - c| < ε

def rectShift (f : ℤ × ℤ → ℝ) (k : ℕ) (p : ℤ × ℤ) : ℝ :=
  rectangle (fun q => f (q+p)) true true k k

def Homogeneous (f : ℤ × ℤ → ℝ) (c : ℝ) : Prop :=
  RectMean f c ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∃ d : ℝ, |d| < ε ∧
    RectMean (fun p => |rectShift f k p - c|) d

namespace Plane

variable (T : Plane Ω)

def translate (p : ℤ × ℤ) : Perms Ω := fun n => T.x n ^ p.1 * T.y n ^ p.2

def field (r : Root Ω) (f : Values Ω) (p : ℤ × ℤ) : ℝ :=
  here (move (T.translate p) r) f

def rect (f : Values Ω) (u v : Bool) (i j : ℕ) : Values Ω :=
  shifts (orient T.y v) (shifts (orient T.x u) f i) j

def square (f : Values Ω) (k : ℕ) : Values Ω := T.rect f true true k k

omit [∀ n, Fintype (Ω n)] in
theorem translate_add (p q : ℤ × ℤ) (n : ℕ) :
    T.translate (p+q) n = T.translate p n * T.translate q n := by
  simp only [translate, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [mul_assoc, ← mul_assoc (T.x n ^ q.1), ((T.commute n).zpow_zpow q.1 p.2).eq]
  group

omit [∀ n, Fintype (Ω n)] in
theorem translate_zero (n) : T.translate (0,0) n = 1 := by simp [translate]

omit [∀ n, Fintype (Ω n)] in
theorem translated (r : Root Ω) (f : Values Ω) (p q : ℤ × ℤ) :
    T.field (move (T.translate p) r) f q = T.field r f (q+p) := by
  have he : move (T.translate q) (move (T.translate p) r) = move (T.translate (q+p)) r := by
    funext n
    rw [move, move, move, T.translate_add, Equiv.Perm.mul_apply]
  rw [field, field, he]

omit [∀ n, Fintype (Ω n)] in
theorem field_zero (r : Root Ω) (f : Values Ω) :
    T.field r f (0,0) = here r f := by
  have he : move (T.translate (0,0)) r = r := by
    funext n
    rw [move, T.translate_zero, Equiv.Perm.one_apply]
  rw [field, he]

omit [∀ n, Fintype (Ω n)] in
theorem signed_eq (π : Perms Ω) (u : Bool) (a n : ℕ) :
    π n ^ signed u a = orient π u n ^ a := by
  cases u <;> simp [orient, signed, inv, inv_pow, zpow_neg]

omit [∀ n, Fintype (Ω n)] in
theorem translated_rect (f : Values Ω) (u v : Bool) (i j n : ℕ) (x : Ω n) :
    T.rect f u v i j n x = rectangle (fun p => f n (T.translate p n x)) u v i j := by
  simp only [rect, shifts, shift, rectangle, translate, Equiv.Perm.mul_apply, signed_eq]

omit [∀ n, Fintype (Ω n)] in
theorem rect_bound {f : Values Ω} {M : ℝ} (hf : Bounded f M) (hM : 0 ≤ M)
    (u v : Bool) (i j : ℕ) : Bounded (T.rect f u v i j) M :=
  (hf.average hM (orient T.x u) i).average hM (orient T.y v) j

end Plane

theorem tendsto_average {α : Type*} (S : Finset α) {f : α → ℕ → ℝ} {a : α → ℝ}
    (h : ∀ i, Tendsto (f i) U (𝓝 (a i))) :
    Tendsto (fun n => 𝔼 i ∈ S, f i n) U (𝓝 (𝔼 i ∈ S, a i)) := by
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum S (fun i _ => h i)).div_const _

omit [∀ n, Fintype (Ω n)] in
theorem Plane.here_rect (T : Plane Ω) (r : Root Ω) {f : Values Ω} {M : ℝ} (hf : Bounded f M)
    (u v : Bool) (i j : ℕ) :
    here r (T.rect f u v i j) = rectangle (T.field r f) u v i j := by
  apply Filter.Tendsto.limUnder_eq
  change Tendsto (fun n => T.rect f u v i j n (r n)) U (𝓝 (rectangle (T.field r f) u v i j))
  simp only [T.translated_rect, rectangle]
  refine tendsto_average (range j) (fun b => tendsto_average (range i) (fun a => ?_))
  exact hf.sample_limit (move (T.translate (signed u a, signed v b)) r)

def RectControl (F : ℕ → ℕ → Values Ω) (g : Values Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ k : ℕ, ∀ᶠ n in U,
    ∃ E : Ω n → ℝ, (∀ x, 0 ≤ E x) ∧ (𝔼 x, E x) ≤ ε ∧
      ∀ i ≥ m, i ≤ k → ∀ j ≥ m, j ≤ k → ∀ x, |F i j n x - g n x| ≤ E x

variable {f g h : Values Ω} {M : ℝ} {T : Plane Ω}

theorem Controlled.rectangle [∀ n, Nonempty (Ω n)] {F : ℕ → Values Ω} {σ : Perms Ω}
    (hF : Controlled F g) (hb : ∀ j, Bounded (F j) M) (hg : Bounded g M)
    (hh : Controlled (shifts σ g) h) :
    RectControl (fun i j => shifts σ (F i) j) h := by
  intro ε hε
  have he : 0 < ε/3 := by linarith
  have hM := hg.nonneg
  obtain ⟨t, ht, ht'⟩ := small_mul he (2*M/(ε/3))
  obtain ⟨m, hm⟩ := hF t ht
  obtain ⟨l, hl⟩ := hh _ he
  refine ⟨max m l, ?_⟩
  intro k
  filter_upwards [hm k, hl k] with n hn hn'
  obtain ⟨E, hE, hmean, hbound⟩ := hn
  obtain ⟨D, hD, hmean', hbound'⟩ := hn'
  let d := fun x => min (E x) (2*M)
  have hd (x) : 0 ≤ d x := le_min (hE x) (by positivity)
  have hc : (𝔼 x, d x) ≤ t := (expect_le_expect (fun _ _ => min_le_left _ _)).trans hmean
  refine ⟨fun x => maximal (σ n) k d x + D x, ?_, ?_, ?_⟩
  · exact fun x => add_nonneg (maximal_nonneg _ _ _ _) (hD x)
  · rw [expect_add_distrib]
    have h' := (maximal_L1 (σ n) k (M := 2*M) (by positivity) hd
      (fun _ => min_le_right _ _) he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))
    linarith only [h', hmean', ht']
  · intro i hi hi' j hj hj' x
    apply (abs_sub_le _ (shifts σ g j n x) _).trans
    apply add_le_add _ (hbound' j (max_le_iff.mp hj).2 hj' x)
    unfold shifts
    rw [← shift_sub]
    apply (shift_abs_le _ _ _ _).trans
    apply le_trans _ (le_maximal (σ n) hj' d x)
    apply shift_le
    intro y
    exact le_min (hbound i (max_le_iff.mp hi).1 hi' y) ((abs_sub _ _).trans
      ((add_le_add (hb i n y) (hg n y)).trans (by linarith)))

theorem RectControl.typical {F : ℕ → ℕ → Values Ω} (h : RectControl F g)
    (hb : ∀ i j, Bounded (F i j) M) (hg : Bounded g M) :
    Typical (fun r => ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m,
      |here r (F i j) - here r g| < ε) := by
  have ht (a : ℕ) : Typical (fun r => ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m,
      |here r (F i j) - here r g| ≤ dyad a) := by
    intro δ hδ
    have ha := dyad_pos a
    obtain ⟨m, hm⟩ := h _ (mul_pos hδ ha)
    let A := fun k n (x : Ω n) => ∃ i ≥ m, i ≤ k ∧ ∃ j ≥ m, j ≤ k ∧
      dyad a < |F i j n x - g n x|
    have hp (k) : ∀ᶠ n in U, freq (A k n) ≤ δ := by
      filter_upwards [hm k] with n hn
      obtain ⟨E, hE, hmean, hbound⟩ := hn
      apply le_trans _ ((div_le_iff₀ ha).mpr hmean)
      apply freq_markov ha hE
      rintro x ⟨i, hi, hi', j, hj, hj', hx⟩
      exact hx.le.trans (hbound i hi hi' j hj hj' x)
    obtain ⟨ν, hν, hv⟩ := slow (fun k n => freq (A k n) ≤ δ) hp
    refine ⟨fun n => A (ν n) n, hv.mono (fun n hn => hn (ν n) le_rfl), ?_⟩
    intro r hr
    refine ⟨m, ?_⟩
    intro i hi j hj
    apply le_of_tendsto (((hb i j).sample_limit r).sub (hg.sample_limit r)).abs
    filter_upwards [hr, hν.eventually (eventually_ge_atTop i), hν.eventually (eventually_ge_atTop j)]
      with n hn hin hjn
    exact le_of_not_gt (fun hx => hn ⟨i, hi, hin, j, hj, hjn, hx⟩)
  apply (Typical.nat ht).mono
  intro r hr ε hε
  obtain ⟨a, ha⟩ := ((tendsto_order.mp dyad_zero).2 _ hε).exists
  obtain ⟨m, hm⟩ := hr a
  exact ⟨m, fun i hi j hj => (hm i hi j hj).trans_lt ha⟩

structure Prediction (T : Plane Ω) (f g : Values Ω) (M : ℝ) : Prop where
  input : Bounded f M
  output : Bounded g M
  witness : ∃ h : Values Ω, Bounded h M ∧ Projects T.x f h ∧ Projects T.y h g

theorem predict [∀ n, Nonempty (Ω n)] (T : Plane Ω) (hf : Bounded f M) :
    ∃ g, Prediction T f g M := by
  obtain ⟨h, hh, hp⟩ := hf.projects T.x
  obtain ⟨g, hg, hq⟩ := hh.projects T.y
  exact ⟨g, hf, hg, h, hh, hp, hq⟩

theorem Invariant.signed {π : Perms Ω} (h : Invariant π f) (z : ℤ) :
    Invariant (fun n => π n ^ z) f := by
  cases z with
  | ofNat j =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact h.iterate _
  | negSucc j =>
    have he : (fun n => π n ^ Int.negSucc j) = power (inv π) (j+1) := by
      funext n
      rw [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast, power, inv, inv_pow]
    rw [he]
    exact h.inverse.iterate _

theorem Invariant.translate (hx : Invariant T.x f) (hy : Invariant T.y f) (p : ℤ × ℤ) :
    Invariant (T.translate p) f := by
  have ha := Near.map (hx.signed p.1) (fun n => T.y n ^ p.2)
  exact ha.trans (hy.signed p.2)

theorem Projects.oriented {π : Perms Ω} (h : Projects π f g) (hi : Invariant π g) (u : Bool) :
    Projects (orient π u) f g := by
  cases u
  · exact h.inverse hi
  · exact h

namespace Prediction

variable [∀ n, Nonempty (Ω n)] (h : Prediction T f g M)

theorem invariantX (h : Prediction T f g M) : Invariant T.x g := by
  obtain ⟨_, _, hp, hq⟩ := h.witness
  exact hq.transverse (hp.invariant h.input) (fun n => (T.commute n).symm)

theorem invariantY (h : Prediction T f g M) : Invariant T.y g := by
  obtain ⟨_, hb, _, hq⟩ := h.witness
  exact hq.invariant hb

theorem invariant (h : Prediction T f g M) (p : ℤ × ℤ) : Invariant (T.translate p) g :=
  h.invariantX.translate h.invariantY p

theorem field_const (h : Prediction T f g M) :
    Typical (fun r => ∀ p : ℤ × ℤ, T.field r g p = here r g) := by
  apply Typical.all
  intro p
  have hb : Bounded (act (T.translate p) g) M := fun n x => h.output n _
  exact Near.here_eq (h.invariant p) hb h.output

theorem controls (h : Prediction T f g M) (u v : Bool) :
    RectControl (T.rect f u v) g := by
  obtain ⟨_, hb, hp, hq⟩ := h.witness
  exact ((hp.oriented (hp.invariant h.input) u).controlled h.input hb).rectangle
    (h.input.average h.input.nonneg _) hb ((hq.oriented h.invariantY v).controlled hb h.output)

theorem rectangular (h : Prediction T f g M) :
    Typical (fun r => RectMean (T.field r f) (here r g)) := by
  apply Typical.all
  intro u
  apply Typical.all
  intro v
  apply ((h.controls u v).typical (T.rect_bound h.input h.input.nonneg u v) h.output).mono
  intro r hr
  simpa only [T.here_rect r h.input] using hr

omit [∀ n, Nonempty (Ω n)] in
theorem squares (h : Prediction T f g M) : Approaches (T.square f) g := by
  obtain ⟨_, _, hp, hq⟩ := h.witness
  exact hp.square hq

omit [∀ n, Nonempty (Ω n)] in
theorem means (h : Prediction T f g M) :
    Tendsto (fun n => mean g n - mean f n) U (𝓝 0) := by
  obtain ⟨_, _, hp, hq⟩ := h.witness
  simpa only [sub_add_sub_cancel, add_zero] using hq.means.add hp.means

theorem tester {z : Values Ω} {K : ℝ} (h : Prediction T f g M)
    (hz : Bounded z K) (hx : Invariant T.x z) (hy : Invariant T.y z) :
    Tendsto (fun n => (𝔼 x, z n x * g n x) - 𝔼 x, z n x * f n x) U (𝓝 0) := by
  obtain ⟨_, hb, hp, hq⟩ := h.witness
  simpa only [sub_add_sub_cancel, add_zero] using
    (hq.tester hb hz hy).add (hp.tester h.input hz hx)

end Prediction

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteSpatial

section SourceFiniteGeneric

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}
    {f g : Values Ω} {T : Plane Ω} {M : ℝ}

theorem Projects.mass_bound (h : Projects π f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, mass g n ≤ mass f n + ε := by
  obtain ⟨j, hj⟩ := (h _ hε).exists
  filter_upwards [hj] with n hn
  have he := (abs_le.mp ((diff_masses (shifts π f j) g n).trans hn)).1
  linarith only [he, mass_shifts π f j n]

theorem Prediction.mass_bound (h : Prediction T f g M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, mass g n ≤ mass f n + ε := by
  obtain ⟨_, _, hp, hq⟩ := h.witness
  filter_upwards [hp.mass_bound (half_pos hε), hq.mass_bound (half_pos hε)] with n hn hn'
  linarith only [hn, hn']

def deviation (T : Plane Ω) (f g : Values Ω) (k : ℕ) : Values Ω :=
  fun n x => |T.square f (k+1) n x - g n x|

namespace Prediction

variable [∀ n, Nonempty (Ω n)]

theorem deviation_bound (h : Prediction T f g M) (k : ℕ) :
    Bounded (deviation T f g k) (2*M) := by
  intro n x
  unfold deviation
  rw [abs_abs]
  exact (abs_sub _ _).trans ((add_le_add
    (T.rect_bound h.input h.input.nonneg true true (k+1) (k+1) n x)
    (h.output n x)).trans (by linarith))

omit [∀ n, Nonempty (Ω n)] in
theorem deviation_small (h : Prediction T f g M) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ᶠ n in U, mass (deviation T f g k) n ≤ ε := by
  obtain ⟨j, hj, hj0⟩ := ((h.squares _ hε).and (eventually_gt_atTop 0)).exists
  rcases j with _ | k
  · omega
  · refine ⟨k, ?_⟩
    simpa only [mass, deviation, abs_abs, diff] using hj

theorem deviation_eq (h : Prediction T f g M) {r : Root Ω}
    (hc : ∀ p, T.field r g p = here r g) (k : ℕ) (p : ℤ × ℤ) :
    T.field r (deviation T f g k) p =
      |rectShift (T.field r f) (k+1) p - here r g| := by
  let s := move (T.translate p) r
  have hb : Bounded (T.square f (k+1)) M :=
    T.rect_bound h.input h.input.nonneg _ _ _ _
  have he : T.field r (deviation T f g k) p =
      |here s (T.square f (k+1)) - here s g| :=
    Filter.Tendsto.limUnder_eq (((hb.sample_limit s).sub (h.output.sample_limit s)).abs)
  have he' : here s g = here r g := hc p
  rw [he, he', Plane.square, T.here_rect s h.input, rectShift]
  exact congrArg (fun q => |rectangle q true true (k+1) (k+1) - here r g|)
    (funext (T.translated r f p))

theorem homogeneous (h : Prediction T f g M) :
    Typical (fun r => Homogeneous (T.field r f) (here r g)) := by
  choose D hD using fun k => predict T (h.deviation_bound k)
  have hs (t : ℝ) (ht : 0 < t) : ∃ k, ∀ᶠ n in U, mass (D k) n ≤ t := by
    obtain ⟨k, hk⟩ := h.deviation_small (half_pos ht)
    refine ⟨k, ?_⟩
    filter_upwards [hk, (hD k).mass_bound (half_pos ht)] with n hn hn'
    linarith only [hn, hn']
  have hs' := Typical.small (fun k => (hD k).output) hs
  have hh := Typical.nat (fun k => (hD k).rectangular)
  apply (h.rectangular.and (h.field_const.and (hs'.and hh))).mono
  rintro r ⟨hr, hc, hsmall, hrect⟩
  refine ⟨hr, ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := hsmall _ hε
  refine ⟨k+1, Nat.succ_pos _, _, hk, ?_⟩
  rw [← funext (h.deviation_eq hc k)]
  exact hrect k

end Prediction

def cutoff (t x : ℝ) : ℝ := max (t - max x 0) 0

theorem cutoff_nonneg (t x : ℝ) : 0 ≤ cutoff t x := le_max_right _ _

theorem cutoff_le {t : ℝ} (ht : 0 < t) (x : ℝ) : cutoff t x ≤ t :=
  max_le (sub_le_self _ (le_max_right _ _)) ht.le

theorem cutoff_lipschitz (t x y : ℝ) :
    |cutoff t x - cutoff t y| ≤ 1 * |x - y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm, one_mul]
  exact abs_max_sub_max_le_abs _ _ _

theorem cutoff_product {t : ℝ} (ht : 0 < t) (x : ℝ) : cutoff t x * x ≤ t^2 := by
  rcases le_total x t with hx | hx
  · rw [sq]
    exact (mul_le_mul_of_nonneg_left hx (cutoff_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_right (cutoff_le ht _) ht.le)
  · rw [cutoff, max_eq_right (sub_nonpos.mpr (hx.trans (le_max_left _ _))), zero_mul]
    exact sq_nonneg _

variable [∀ n, Nonempty (Ω n)]

theorem Prediction.low (h : Prediction T f g M) (hf : ∀ n x, 0 ≤ f n x)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∀ᶠ n in U, freq (fun x => δ < f n x ∧ g n x < t/2) ≤ 4*t/δ := by
  let z := fun n x => cutoff t (g n x)
  have hz : Bounded z t := fun _ _ =>
    (abs_of_nonneg (cutoff_nonneg _ _)).le.trans (cutoff_le ht _)
  have hi := h.tester hz (h.invariantX.lipschitz _ (cutoff_lipschitz t))
    (h.invariantY.lipschitz _ (cutoff_lipschitz t))
  filter_upwards [(tendsto_order.mp hi).1 (-(t^2)) (neg_neg_of_pos (by positivity))] with n hn
  have he : (𝔼 x, z n x * g n x) ≤ t^2 :=
    expect_le univ_nonempty fun _ _ => cutoff_product ht _
  have hb : (𝔼 x, z n x * f n x) ≤ 2*t^2 := by linarith only [he, hn]
  have hc : 0 < t/2*δ := by positivity
  apply le_trans _ (show (𝔼 x, z n x * f n x) / (t/2*δ) ≤ 4*t/δ from
    (div_le_div_of_nonneg_right hb hc.le).trans (le_of_eq (by field_simp; ring)))
  apply freq_markov hc (fun x => mul_nonneg (cutoff_nonneg _ _) (hf n x))
  rintro x ⟨hx, hx'⟩
  have hv : t/2 ≤ z n x := by
    have hh : max (g n x) 0 ≤ t/2 := max_le hx'.le (by positivity)
    exact le_max_of_le_left (by linarith only [hh])
  exact mul_le_mul hv hx.le hδ.le (cutoff_nonneg _ _)

theorem Prediction.positive (h : Prediction T f g M) (hf : ∀ n x, 0 ≤ f n x) :
    Typical (fun r => 0 < here r f → 0 < here r g) := by
  have hh (j) : Typical (fun r => dyad j < here r f → 0 < here r g) := by
    intro ε hε
    let t := ε * dyad j / 4
    have hj := dyad_pos j
    have ht : 0 < t := by unfold t; positivity
    refine ⟨fun n x => dyad j < f n x ∧ g n x < t/2, ?_, ?_⟩
    · have he : 4*t / dyad j = ε := by unfold t; field_simp
      simpa only [he] using h.low hf hj ht
    · intro r hr hr'
      apply (half_pos ht).trans_le
      apply ge_of_tendsto (h.output.sample_limit r)
      filter_upwards [hr, (tendsto_order.mp (h.input.sample_limit r)).1 _ hr'] with n hn hn'
      exact le_of_not_gt (fun h' => hn ⟨hn', h'⟩)
  apply (Typical.nat hh).mono
  intro r hr hr'
  obtain ⟨j, hj⟩ := ((tendsto_order.mp dyad_zero).2 _ hr').exists
  exact hr j hj

theorem Prediction.recurrent (h : Prediction T f g M) (hf : ∀ n x, 0 ≤ f n x) :
    Typical (fun r => ∀ p : ℤ × ℤ, 0 < T.field r f p → 0 < here r g) := by
  apply Typical.all
  intro p
  apply (((h.positive hf).move (T.translate p)).and h.field_const).mono
  rintro r ⟨hr, hc⟩ h'
  rw [← hc p]
  exact hr h'

theorem Prediction.positive_density (h : Prediction T f g M) (hf : ∀ n x, 0 ≤ f n x) :
    Typical (fun r => Homogeneous (T.field r f) (here r g) ∧
      ∀ p : ℤ × ℤ, 0 < T.field r f p → 0 < here r g) :=
  h.homogeneous.and (h.recurrent hf)

end Arrays

end FourLines.FiniteRank

end
end SourceFiniteGeneric

section SourceFinitePatches

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

variable {F : Family} {L a δ : ℝ}

theorem GraphPatch.center_bound (P : GraphPatch F L a) :
    F.centers.card ≤ (2 * (GraphPatch.outer L a * P.labels.card) + 1)^2 := by
  rw [← card_box (0,0)]
  exact card_le_card_of_injOn P.siteIndex (fun _ hx => P.siteIndex_mem hx) P.siteIndex_inj

structure Patches (L a δ : ℝ) where
  fam : ℕ → Family
  patch : ∀ n, GraphPatch (fam n) L a
  dense : ∀ n, δ * (patch n).n^2 ≤ (fam n).centers.card
  nonempty : ∀ n, (fam n).centers.Nonempty
  positive : 0 < δ
  grow : Tendsto (fun n => (patch n).labels.card) atTop atTop

theorem patches_of_arbitrary_with (Q : ∀ {F : Family}, GraphPatch F L a → Prop) (hδ : 0 < δ)
    (h : ∀ m : ℕ, ∃ F : Family, ∃ P : GraphPatch F L a, Q P ∧
      m ≤ F.points.card ∧ δ * (F.points.card : ℝ)^2 ≤ F.centers.card) :
    ∃ S : Patches L a δ, ∀ n, Q (S.patch n) := by
  choose F P hQ hP using fun n => h (n+1)
  have hc (n : ℕ) : (n : ℝ)+1 ≤ (F n).points.card := by exact_mod_cast (hP n).1
  have hd (n) := (hP n).2
  have ht : Tendsto (fun n => ((F n).points.card : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
    exact .of_forall fun n => by linarith only [hc n]
  refine ⟨⟨F, P, ?_, ?_, hδ, ?_⟩, hQ⟩
  · intro n
    exact le_trans (by
      unfold GraphPatch.n
      gcongr
      exact (P n).subset) (hd n)
  · intro n
    have hp : (0 : ℝ) < (F n).points.card := by linarith [hc n, Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (F n).centers.card := lt_of_lt_of_le (by positivity) (hd n)
    exact card_pos.mp (by exact_mod_cast hpos)
  · apply tendsto_atTop.mpr
    intro m
    let B := (2 * (GraphPatch.outer L a * m) + 1)^2
    have hlarge : Tendsto (fun n => δ * ((F n).points.card : ℝ)^2) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).const_mul_atTop hδ
    filter_upwards [hlarge.eventually (eventually_gt_atTop (B : ℝ))] with n hn
    by_contra! hlt
    have hub : (F n).centers.card ≤ B := (P n).center_bound.trans (by unfold B; gcongr)
    exact (hn.trans_le (hd n)).not_ge (by exact_mod_cast hub)

theorem patches_of_arbitrary (hδ : 0 < δ)
    (h : ∀ m : ℕ, ∃ F : Family, ∃ _ : GraphPatch F L a,
      m ≤ F.points.card ∧ δ * (F.points.card : ℝ)^2 ≤ F.centers.card) :
    Nonempty (Patches L a δ) := by
  have hh (m : ℕ) : ∃ F : Family, ∃ _ : GraphPatch F L a, True ∧
      m ≤ F.points.card ∧ δ * (F.points.card : ℝ)^2 ≤ F.centers.card := by
    obtain ⟨F, P, hP⟩ := h m
    exact ⟨F, P, trivial, hP⟩
  obtain ⟨S, _⟩ := patches_of_arbitrary_with (L := L) (a := a) (fun _ => True) hδ hh
  exact ⟨S⟩

namespace Patches

variable (S : Patches L a δ)

abbrev Flags (n : ℕ) := Flag (S.fam n)
abbrev Sites (n : ℕ) := ↥(S.fam n).centers

instance sitesNonempty (n : ℕ) : Nonempty (S.Sites n) := (S.nonempty n).to_subtype
instance flagsNonempty (n : ℕ) : Nonempty (S.Flags n) :=
  ⟨(Classical.arbitrary (S.Sites n), 0)⟩

def shift : Perms S.Flags := fun n => (S.patch n).succFlag
def first : Values S.Flags := fun n f => ((S.patch n).flagRank f).1
def second : Values S.Flags := fun n f => ((S.patch n).flagRank f).2
def slope : Values S.Flags := fun n f => (S.patch n).slope (label f) ((S.patch n).abscissa f)
def length : Values S.Flags := fun n f => (S.patch n).linkCost f

def budget (L δ : ℝ) := 4 * (drift L + 8*L + 4) / δ

theorem size_one (n : ℕ) : 1 ≤ (S.patch n).n := by
  obtain ⟨x, hx⟩ := S.nonempty n
  exact (S.patch n).n_one hx

theorem size_pos (n : ℕ) : 0 < (S.patch n).n := zero_lt_one.trans_le (S.size_one n)

theorem sizes : Tendsto (fun n => (S.patch n).n) U atTop :=
  (tendsto_natCast_atTop_atTop.comp S.grow).mono_left U_le

theorem flags_dense (n : ℕ) : δ * (S.patch n).n^2 ≤ Fintype.card (S.Flags n) := by
  apply (S.dense n).trans
  change ((S.fam n).centers.card : ℝ) ≤ (Fintype.card (Flag (S.fam n)) : ℝ)
  rw [card_flags]
  exact_mod_cast Nat.le_mul_of_pos_right _ (by decide : 0 < 4)

theorem flags_positive (n : ℕ) : (0 : ℝ) < Fintype.card (S.Flags n) := by
  exact_mod_cast Fintype.card_pos

theorem length_nonneg (n : ℕ) (f : S.Flags n) : 0 ≤ S.length n f := gap_nonneg _ _

theorem cost_bound (n : ℕ) : mean S.length n ≤ budget L δ := by
  have hL := (S.patch n).L_pos
  have hδ := S.positive
  have hd : 0 ≤ drift L := by unfold drift; positivity
  rw [mean, expect_eq_sum_div_card, card_univ, budget,
    div_le_div_iff₀ (S.flags_positive n) hδ]
  apply (mul_le_mul_of_nonneg_right (S.patch n).sum_linkCost hδ.le).trans
  have h := mul_le_mul_of_nonneg_left (S.flags_dense n)
    (show 0 ≤ 4 * (drift L + 8*L + 4) by positivity)
  exact le_trans (le_of_eq (by ring)) h

theorem first_bound (n : ℕ) :
    mass (increment S.shift S.first) n ≤ budget L δ := by
  apply le_trans _ (S.cost_bound n)
  exact expect_le_expect fun f _ => gap_fst ((S.patch n).flagRank f)
    ((S.patch n).flagRank ((S.patch n).succFlag f))

theorem second_bound (n : ℕ) :
    mass (increment S.shift S.second) n ≤ budget L δ := by
  apply le_trans _ (S.cost_bound n)
  exact expect_le_expect fun f _ => gap_snd ((S.patch n).flagRank f)
    ((S.patch n).flagRank ((S.patch n).succFlag f))

theorem slope_bound : Bounded S.slope L :=
  fun n f => (S.patch n).slope_bound _ ((S.patch n).flag_label f) _ ((S.patch n).flag_bound f)

theorem slope_invariant : Invariant S.shift S.slope := by
  have ht := S.sizes.const_div_atTop ((L*2) * budget L δ)
  apply squeeze_zero (diff_nonneg _ _) _ ht
  intro n
  have hl := (S.patch n).L_pos
  have hn := S.size_pos n
  rw [le_div_iff₀ hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (S.cost_bound n) (show 0 ≤ L*2 by positivity))
  rw [diff, mean, expect_mul, mul_expect]
  apply expect_le_expect
  intro f _
  let P := S.patch n
  change |P.slope (label (P.succFlag f)) (P.abscissa (P.succFlag f)) -
    P.slope (label f) (P.abscissa f)| * P.n ≤ L*2 * P.linkCost f
  rw [P.succ_label]
  have hb := P.slope_lip _ (P.flag_label f) _ _ (P.flag_bound f) (P.flag_bound (P.succFlag f))
  apply (mul_le_mul_of_nonneg_right hb hn.le).trans
  rw [mul_assoc, mul_comm _ P.n, mul_assoc L 2]
  exact mul_le_mul_of_nonneg_left (P.abscissa_inverse f (P.succFlag f)) hl.le

theorem closing_rare :
    Tendsto (fun n => freq (fun f : S.Flags n => f ∈ (S.patch n).closing)) U (𝓝 0) := by
  have ht := S.sizes.const_div_atTop (1/δ)
  apply squeeze_zero (fun _ => freq_nonneg _) _ ht
  intro n
  let P := S.patch n
  have hδ := S.positive
  have hn := S.size_pos n
  rw [freq, expect_eq_sum_div_card, card_univ, show (1 : ℝ) / δ / (S.patch n).n = 1/(δ * (S.patch n).n) by ring,
    div_le_div_iff₀ (S.flags_positive n) (by positivity)]
  have he : (∑ f : S.Flags n, gate (f ∈ P.closing)) = (P.closing.card : ℝ) := by
    calc
      _ = ∑ f : S.Flags n, if f ∈ P.closing then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro f _
        by_cases h : f ∈ P.closing
        · rw [gate_of h, if_pos h]
        · rw [gate_of_not h, if_neg h]
      _ = _ := by rw [← sum_filter]; simp
  rw [he]
  have hc : (P.closing.card : ℝ) ≤ P.n := Nat.cast_le.mpr P.closing_bound
  have h := mul_le_mul_of_nonneg_right hc (mul_pos hδ hn).le
  exact h.trans (by linarith only [S.flags_dense n])

end Patches

end FourLines.FiniteRank

end
end SourceFinitePatches

section SourceFinitePrune

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

namespace Arrays

abbrev Three (Ω : ℕ → Type*) := fun n => Ω n × Fin 4

section
variable {α : Type*}

def complete (A : α × Fin 4 → Prop) (x : α × Fin 4) : Prop := ∀ i, A (x.1, i)

def localCost [Fintype α] (W : α × Fin 4 → ℝ) (A : α × Fin 4 → Prop) : ℝ :=
  𝔼 x, gate (A x) * W x

def remain (A R : α × Fin 4 → Prop) (x : α × Fin 4) : Prop := A x ∧ ¬R x

def removed (A R : α × Fin 4 → Prop) (x : α × Fin 4) : Prop := A x ∧ R x

theorem role_sum [Fintype α] (f : α × Fin 4 → ℝ) :
    (𝔼 x : α × Fin 4, ∑ i : Fin 4, f (x.1, i)) = 4 * 𝔼 x, f x := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type, Fintype.sum_prod_type f]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

theorem loss_bound [Fintype α] (A R : α × Fin 4 → Prop) :
    freq (complete A) - freq (complete (remain A R)) ≤
      4 * 𝔼 x, gate (removed A R x) * gate (complete A x) := by
  let f := fun x => gate (removed A R x) * gate (complete A x)
  rw [← role_sum f, freq, freq, ← expect_sub_distrib]
  apply expect_le_expect
  intro x _
  have hf (i : Fin 4) (_ : i ∈ univ) : 0 ≤ f (x.1, i) :=
    mul_nonneg (gate_nonneg _) (gate_nonneg _)
  by_cases ha : complete A x
  · rw [gate_of ha]
    by_cases hr : complete (remain A R) x
    · rw [gate_of hr, sub_self]
      exact sum_nonneg hf
    rw [gate_of_not hr, sub_zero]
    unfold complete remain at hr
    push Not at hr
    obtain ⟨i, hi⟩ := hr
    have hh : removed A R (x.1, i) := ⟨ha i, hi (ha i)⟩
    have he : f (x.1, i) = 1 := by
      unfold f
      rw [gate_of hh, gate_of (show complete A (x.1, i) from ha), one_mul]
    exact he.ge.trans (single_le_sum hf (mem_univ i))
  · rw [gate_of_not ha]
    exact (sub_nonpos.mpr (gate_nonneg _)).trans (sum_nonneg hf)

theorem cost_split [Fintype α] (W : α × Fin 4 → ℝ) (A R : α × Fin 4 → Prop) :
    localCost W A = localCost W (remain A R) + localCost W (removed A R) := by
  unfold localCost
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  by_cases hp : R x <;> simp only [remain, removed, hp, not_true, not_false_eq_true,
    and_false, and_true, gate_of_not (not_false), zero_mul, zero_add, add_zero]

theorem complete_mono (A R : α × Fin 4 → Prop) (x) : complete (remain A R) x → complete A x :=
  fun h i => (h i).1

theorem localCost_nonneg [Fintype α] {W : α × Fin 4 → ℝ} (hW : ∀ x, 1 ≤ W x)
    (A : α × Fin 4 → Prop) : 0 ≤ localCost W A :=
  expect_nonneg fun x _ => mul_nonneg (gate_nonneg _) (zero_le_one.trans (hW x))

theorem localCost_le [Fintype α] {W : α × Fin 4 → ℝ} (hW : ∀ x, 1 ≤ W x)
    (A : α × Fin 4 → Prop) : localCost W A ≤ 𝔼 x, W x :=
  expect_le_expect fun x _ => mul_le_of_le_one_left (zero_le_one.trans (hW x)) (gate_le _)

theorem localCost_lower [Fintype α] {W : α × Fin 4 → ℝ} (hW : ∀ x, 1 ≤ W x)
    (A : α × Fin 4 → Prop) : freq A ≤ localCost W A :=
  expect_le_expect fun x _ => le_mul_of_one_le_right (gate_nonneg _) (hW x)

end

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]

def selected (A : Mask (Three Ω)) : Mask (Three Ω) := fun n => complete (A n)

def objective (W : Values (Three Ω)) (b : ℝ) : Objective (Three Ω) :=
  fun n A => freq (complete A) - 12*b * localCost (W n) A

variable {π : Perms (Three Ω)} {W p : Values (Three Ω)} {A R : Mask (Three Ω)} {b K : ℝ}

theorem objective_upper (hW : ∀ n x, 1 ≤ W n x) (hK : ∀ n, mean W n ≤ K)
    (hb : 0 < b) (hbK : 12*b*K ≤ 1/2) : upper (objective W b) 1 := by
  intro n A
  have hc : 0 ≤ 12*b * localCost (W n) A :=
    mul_nonneg (by positivity) (localCost_nonneg (hW n) A)
  have hc' : 12*b * localCost (W n) A ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left ((localCost_le (hW n) A).trans (hK n))
      (show 0 ≤ 12*b by positivity)).trans hbK
  unfold objective
  exact abs_le.mpr ⟨by linarith only [hc', freq_nonneg (complete A)],
    by linarith only [hc, freq_le (complete A)]⟩

theorem Optimal.dense (h : Optimal π (objective W b) A)
    (hW : ∀ n x, 1 ≤ W n x) (hK : ∀ n, mean W n ≤ K)
    (hb : 0 < b) (hbK : 12*b*K ≤ 1/2) :
    1/2 ≤ limit (mean (light (selected A))) := by
  have hu := objective_upper hW hK hb hbK
  let B : Mask (Three Ω) := fun _ _ => True
  have hB (n) : 1/2 ≤ eval (objective W b) B n := by
    have hu' := (mul_le_mul_of_nonneg_left ((localCost_le (hW n) (B n)).trans (hK n))
      (show 0 ≤ 12*b by positivity)).trans hbK
    have he : freq (complete (B n)) = 1 := by
      have hh (x) : gate (complete (B n) x) = 1 := gate_of (fun _ => trivial)
      simp only [freq, hh, Fintype.expect_const]
    rw [eval, objective, he]
    linarith
  apply (ge_of_tendsto (hu.converges B) (.of_forall hB)).trans
  apply (h.maximal B (Stable.all π)).trans
  exact le_of_tendsto_of_tendsto' (hu.converges A) (light_bounded _).limit_mean
    (fun n => sub_le_self _ (mul_nonneg (by positivity) (localCost_nonneg (hW n) _)))

theorem deletion_estimate {α : Type*} [Fintype α] (A R : α × Fin 4 → Prop)
    (W p : α × Fin 4 → ℝ) (b : ℝ) (hp : ∀ x, R x → p x ≤ 2*b * W x) :
    let a := freq (complete A)
    let c := freq (complete (remain A R))
    let JA := a - 12*b * localCost W A
    let JC := c - 12*b * localCost W (remain A R)
    a - c ≤ 2*(JC-JA) - 12*((𝔼 x, gate (removed A R x) * p x) -
      𝔼 x, gate (removed A R x) * gate (complete A x)) := by
  have hh : (𝔼 x, gate (removed A R x) * p x) ≤ 2*b * localCost W (removed A R) := by
    rw [localCost, mul_expect]
    apply expect_le_expect
    intro x _
    by_cases h : removed A R x
    · rw [gate_of h, one_mul, one_mul]
      exact hp x h.2
    · rw [gate_of_not h, zero_mul, zero_mul, mul_zero]
  dsimp only
  rw [cost_split W A R]
  linarith only [loss_bound A R, hh]

omit [∀ n, Nonempty (Ω n)] in
theorem deletion_diff (A R : Mask (Three Ω)) (n : ℕ) :
    diff (light (selected A)) (light (selected (meet A (omitMask R)))) n =
      freq (complete (A n)) - freq (complete (remain (A n) (R n))) := by
  rw [freq, freq, ← expect_sub_distrib]
  exact expect_congr rfl fun x _ =>
    abs_of_nonneg (sub_nonneg.mpr (gate_mono (complete_mono (A n) (R n) x)))

theorem Optimal.delete (h : Optimal π (objective W b) A)
    (hu : upper (objective W b) 1) (hr : Stable π R)
    (hp : Projects π (light (selected A)) p) (hrp : ∀ n x, R n x → p n x ≤ 2*b * W n x) :
    Near (light (selected A)) (light (selected (meet A (omitMask R)))) := by
  let C := meet A (omitMask R)
  let D := meet A R
  let J := objective W b
  have ht := hp.tester (light_bounded _) (light_bounded D) (h.stable.inter hr)
  have he := ((hu.converges C).sub (hu.converges A)).const_mul 2 |>.sub (ht.const_mul 12)
  have hsup := h.maximal C (h.stable.inter hr.compl)
  apply Near.of_eventually
  intro ε hε
  have he' : 2 * (limit (eval J C) - limit (eval J A)) - 12*0 < ε := by
    change limit (eval J C) ≤ limit (eval J A) at hsup
    linarith only [hsup, hε]
  filter_upwards [(tendsto_order.mp he).2 _ he'] with n hn
  rw [deletion_diff]
  exact (deletion_estimate (A n) (R n) (W n) (p n) b (hrp n)).trans hn.le

structure Retained (π : Perms (Three Ω)) (W : Values (Three Ω)) (b : ℝ) where
  mask : Mask (Three Ω)
  p : Values (Three Ω)
  stable : Stable π mask
  bounded : Bounded p 1
  nonnegative : ∀ n x, 0 ≤ p n x
  projects : Projects π (light (selected mask)) p
  dense : 1/2 ≤ limit (mean (light (selected mask)))
  lower : ∀ n x, mask n x → b * W n x ≤ p n x

omit [∀ n, Nonempty (Ω n)] in
theorem Near.mean_eq {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {u v : Values X} {M N : ℝ} (h : Near u v) (hu : Bounded u M) (hv : Bounded v N) :
    limit (mean u) = limit (mean v) := by
  have ht := squeeze_zero (fun n => abs_nonneg (mean u n - mean v n)) (diff_means u v) h
  have he := tendsto_nhds_unique (hu.limit_mean.sub hv.limit_mean).abs ht
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

theorem prune (hi : Invariant π W) (hW : ∀ n x, 1 ≤ W n x)
    (hK : ∀ n, mean W n ≤ K) (hb : 0 < b) (hbK : 12*b*K ≤ 1/2) :
    Nonempty (Retained π W b) := by
  have hu := objective_upper hW hK hb hbK
  obtain ⟨A, hA⟩ := optimal_exists π hu
  let f := light (selected A)
  have hf : Bounded f 1 := light_bounded _
  obtain ⟨ν, _, hp⟩ := hf.project π
  let p := fun n => shifts π f (ν n) n
  have hp0 (n x) : 0 ≤ p n x :=
    Average.shift_nonneg (π n) (ν n) (fun _ => gate_nonneg _) x
  have hp1 : Bounded p 1 := fun n => hf.average zero_le_one π (ν n) n
  have hv : Invariant π (fun n x => p n x - b*W n x) :=
    (hp.invariant hf).sub (hi.scale b)
  obtain ⟨r, hr, hR⟩ := hv.threshold hb
  let R : Mask (Three Ω) := fun n x => p n x - b*W n x < r n
  have hRp (n x) (h : R n x) : p n x ≤ 2*b * W n x := by
    change p n x - b*W n x < r n at h
    linarith only [h, (hr n).2, le_mul_of_one_le_right hb.le (hW n x)]
  have he : Near f (light (selected (meet A (omitMask R)))) :=
    hA.delete hu hR hp hRp
  refine ⟨⟨meet A (omitMask R), p, hA.stable.inter (Stable.compl hR), hp1, hp0,
    hp.left he, ?_, ?_⟩⟩
  · rw [← he.mean_eq hf (light_bounded _)]
    exact hA.dense hW hK hb hbK
  · intro n x hx
    have hh : r n ≤ p n x - b*W n x := le_of_not_gt hx.2
    linarith only [hh, (hr n).1]

namespace Retained

variable (R : Retained π W b)

theorem constant : Invariant π R.p := R.projects.invariant (light_bounded _)

theorem forward : Profile (shifts π (light (selected R.mask))) R.p :=
  (R.projects.controlled (light_bounded _) R.bounded).profile

theorem backward :
    Profile (fun j => act (inv π) (shifts (inv π) (light (selected R.mask)) j)) R.p :=
  (((R.projects.inverse R.constant).controlled (light_bounded _) R.bounded).profile).pullback
    R.constant.inverse

theorem density : ∀ᶠ n in U, 1/4 ≤ mean (light (selected R.mask)) n :=
  ((tendsto_order.mp (light_bounded (selected R.mask)).limit_mean).1 (1/4)
    (lt_of_lt_of_le (by norm_num) R.dense)).mono fun _ hn => hn.le

end Retained

end Arrays

namespace Patches

open Arrays

variable {L a δ : ℝ} (S : Patches L a δ)

def threshold (L δ : ℝ) : ℝ := 1/(24*(1+2*budget L δ))

def weight {Ω : ℕ → Type*} (w z : Values Ω) : Values Ω :=
  fun n x => 1 + |w n x| + |z n x|

structure Data where
  w : Values S.Flags
  z : Values S.Flags
  speedX : Speed S.shift (increment S.shift S.first) w
  speedY : Speed S.shift (increment S.shift S.second) z
  meanX : ∀ n, mass w n ≤ budget L δ
  meanY : ∀ n, mass z n ≤ budget L δ
  keep : Retained (Ω := S.Sites) S.shift (weight w z) (threshold L δ)

include S in
theorem budget_nonneg : 0 ≤ budget L δ :=
  (mass_nonneg (increment S.shift S.first) 0).trans (S.first_bound 0)

include S in
theorem threshold_pos : 0 < threshold L δ := by
  have h := S.budget_nonneg
  unfold threshold
  positivity

theorem data_exists : Nonempty S.Data := by
  obtain ⟨w, hw, hw'⟩ := speed_exists S.shift S.first_bound
  obtain ⟨z, hz, hz'⟩ := speed_exists S.shift S.second_bound
  have hi : Invariant S.shift (weight w z) :=
    ((Invariant.const S.shift 1).add hw.constant.abs).add hz.constant.abs
  have hW (n x) : 1 ≤ weight w z n x :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hm (n) : mean (weight w z) n ≤ 1+2*budget L δ := by
    unfold mean weight
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const]
    have h₁ := hw' n
    have h₂ := hz' n
    unfold mass at h₁ h₂
    linarith only [h₁, h₂]
  have hb : 12 * threshold L δ * (1+2*budget L δ) ≤ 1/2 := by
    have h := S.budget_nonneg
    unfold threshold
    apply le_of_eq
    field_simp
    ring
  obtain ⟨R⟩ := prune (Ω := S.Sites) hi hW hm S.threshold_pos hb
  exact ⟨⟨w, z, hw, hz, hw', hz', R⟩⟩

namespace Data

variable {S} (D : S.Data)

def chosen (n : ℕ) (x : S.Sites n) : Prop := ∀ i, D.keep.mask n (x, i)

def marked : Values S.Flags := light (selected D.keep.mask)

theorem marked_eq (n : ℕ) (f : S.Flags n) : D.marked n f = gate (D.chosen n f.1) := rfl

theorem dense : ∀ᶠ n in U, 1/4 ≤ mean D.marked n := D.keep.density

theorem retained_bound {n : ℕ} {f : S.Flags n} (h : D.keep.mask n f) :
    1 + |D.w n f| + |D.z n f| ≤ 1 / threshold L δ := by
  rw [le_div_iff₀ S.threshold_pos, mul_comm]
  exact (D.keep.lower _ _ h).trans ((le_abs_self _).trans (D.keep.bounded _ _))

theorem count_forward : Profile (shifts S.shift D.marked) D.keep.p := D.keep.forward

theorem count_backward :
    Profile (fun j => act (inv S.shift) (shifts (inv S.shift) D.marked j)) D.keep.p :=
  D.keep.backward

end Data

end Patches

end FourLines.FiniteRank

end
end SourceFinitePrune

section SourceFiniteTorus

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

abbrev Torus (d : ℕ) := ZMod (2*d+1) × ZMod (2*d+1)

def tile (d : ℕ) (p : Index) : Torus d := (p.1, p.2)

theorem tile_add (d : ℕ) (p q : Index) : tile d (p+q) = tile d p + tile d q := by
  simp [tile, Prod.mk_add_mk]

theorem tile_zero (d : ℕ) : tile d (0,0) = 0 := by simp [tile]

theorem tile_inj (d : ℕ) : Set.InjOn (tile d) ↑(box (0,0) d) := by
  intro p hp q hq he
  have hp' := mem_box.mp hp
  have hq' := mem_box.mp hq
  have h₁ := (ZMod.intCast_eq_intCast_iff_dvd_sub p.1 q.1 (2*d+1)).mp (congrArg Prod.fst he)
  have h₂ := (ZMod.intCast_eq_intCast_iff_dvd_sub p.2 q.2 (2*d+1)).mp (congrArg Prod.snd he)
  have e₁ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₁ (by omega)
  have e₂ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₂ (by omega)
  exact Prod.ext (by omega) (by omega)

theorem card_torus (d : ℕ) : Fintype.card (Torus d) = (2*d+1)^2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem translation_pow {G : Type*} [AddCommGroup G] (u : G) (z : ℤ) (x : G) :
    (Equiv.addRight u ^ z) x = x + z • u := by
  induction z using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, add_smul, one_smul]
    change x + u + _ = _
    abel
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def, Equiv.addRight_symm,
      sub_smul, one_smul]
    change x + (-u) + _ = _
    abel

def torusPlane (d : ℕ → ℕ) : Plane (fun n => Torus (d n)) where
  x _ := Equiv.addRight (1,0)
  y _ := Equiv.addRight (0,1)
  commute n := by
    apply Equiv.ext
    intro x
    change x + (0,1) + (1,0) = x + (1,0) + (0,1)
    exact add_right_comm _ _ _

theorem torus_translate (d : ℕ → ℕ) (p : Index) (n : ℕ) (x : Torus (d n)) :
    (torusPlane d).translate p n x = x + tile (d n) p := by
  rw [Plane.translate, Equiv.Perm.mul_apply]
  change (Equiv.addRight (1, 0) ^ p.1) ((Equiv.addRight (0, 1) ^ p.2) x) = _
  rw [translation_pow, translation_pow]
  ext <;> simp [tile, zsmul_eq_mul]

namespace Patches

variable {L a δ : ℝ} (S : Patches L a δ)

def radius (n : ℕ) : ℕ := (GraphPatch.outer L a + 1) * (S.patch n).labels.card
abbrev Cells (n : ℕ) := Torus (S.radius n)

def plane : Plane S.Cells := torusPlane S.radius
def key (n : ℕ) (s : S.Sites n) : S.Cells n := tile (S.radius n) ((S.patch n).siteIndex s)
def read (n : ℕ) : S.Cells n → S.Sites n := Function.invFun (S.key n)
def occupied (n : ℕ) (x : S.Cells n) : Prop := S.key n (S.read n x) = x

theorem key_injective (n : ℕ) : Function.Injective (S.key n) := by
  intro x y he
  have hb : GraphPatch.outer L a * (S.patch n).labels.card ≤ S.radius n := by
    unfold radius
    gcongr
    omega
  apply Subtype.ext
  exact (S.patch n).siteIndex_inj x.2 y.2
    (tile_inj _ (box_mono hb ((S.patch n).siteIndex_mem x.2))
      (box_mono hb ((S.patch n).siteIndex_mem y.2)) he)

theorem read_key (n : ℕ) (s : S.Sites n) : S.read n (S.key n s) = s :=
  Function.leftInverse_invFun (S.key_injective n) s

theorem occupied_key (n : ℕ) (s : S.Sites n) : S.occupied n (S.key n s) :=
  congrArg _ (S.read_key n s)

theorem translated_key (p : Index) :
    ∀ᶠ n in U, ∀ s t : S.Sites n, S.plane.translate p n (S.key n s) = S.key n t ↔
      (S.patch n).siteIndex s + p = (S.patch n).siteIndex t := by
  have hg := S.grow.mono_left U_le
  filter_upwards [hg.eventually (eventually_ge_atTop (p.1.natAbs + p.2.natAbs))] with n hn
  intro s t
  rw [plane, torus_translate, key, key, ← tile_add]
  refine ⟨?_, congrArg _⟩
  apply tile_inj (S.radius n)
  · have hs := mem_box.mp ((S.patch n).siteIndex_mem s.2)
    rw [mem_coe, mem_box, radius, add_mul, one_mul]
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · have ht := mem_box.mp ((S.patch n).siteIndex_mem t.2)
    rw [mem_coe, mem_box, radius, add_mul, one_mul]
    omega

def lift (f : Values S.Sites) : Values S.Cells :=
  fun n x => if S.occupied n x then f n (S.read n x) else 0

def liftMask (A : Mask S.Sites) : Mask S.Cells :=
  fun n x => S.occupied n x ∧ A n (S.read n x)

def fraction (n : ℕ) : ℝ := (Fintype.card (S.Sites n) : ℝ) / Fintype.card (S.Cells n)

theorem fraction_nonneg (n : ℕ) : 0 ≤ S.fraction n := by unfold fraction; positivity

theorem fraction_le (n : ℕ) : S.fraction n ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (S.Cells n) : ℝ))).mpr
  rw [one_mul]
  exact_mod_cast Fintype.card_le_of_injective (S.key n) (S.key_injective n)

def floorFraction (L a δ : ℝ) : ℝ := δ / (2*(GraphPatch.outer L a + (1:ℝ)) + 1)^2

include S in
theorem floorFraction_pos : 0 < floorFraction L a δ := by
  have hd := S.positive
  unfold floorFraction
  positivity

theorem fraction_ge (n : ℕ) : floorFraction L a δ ≤ S.fraction n := by
  have hd := S.positive
  have hn := S.size_one n
  rw [floorFraction, fraction, div_le_div_iff₀ (by positivity) (by positivity)]
  have he : Fintype.card (S.Sites n) = (S.fam n).centers.card := Fintype.card_coe _
  rw [he, card_torus]
  have hh : (2*(S.radius n : ℝ)+1) ≤ (2*(GraphPatch.outer L a + (1:ℝ))+1)*(S.patch n).n := by
    unfold radius GraphPatch.n
    push_cast
    unfold GraphPatch.n at hn
    linarith
  push_cast
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hd.le).trans
  rw [mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (S.dense n) (sq_nonneg _))

theorem lift_key (f : Values S.Sites) (n : ℕ) (s : S.Sites n) :
    S.lift f n (S.key n s) = f n s := by
  rw [lift, if_pos (S.occupied_key n s), S.read_key]

theorem sum_lift (f : Values S.Sites) (n : ℕ) :
    ∑ x, S.lift f n x = ∑ s, f n s := by
  have he : (∑ x ∈ univ.image (S.key n), S.lift f n x) = ∑ x, S.lift f n x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hh : ¬ S.occupied n x := fun h =>
      hx (mem_image.mpr ⟨S.read n x, mem_univ _, h⟩)
    rw [lift, if_neg hh]
  rw [← he, sum_image (S.key_injective n).injOn]
  simp only [S.lift_key]

theorem mean_lift (f : Values S.Sites) (n : ℕ) :
    mean (S.lift f) n = S.fraction n * mean f n := by
  rw [mean, mean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    S.sum_lift, fraction]
  have h : (0 : ℝ) < Fintype.card (S.Sites n) := by positivity
  field_simp

theorem mass_lift (f : Values S.Sites) (n : ℕ) :
    mass (S.lift f) n ≤ mass f n := by
  have he : mass (S.lift f) n = mean (S.lift (fun n x => |f n x|)) n := by
    apply expect_congr rfl
    intro x _
    unfold lift
    split <;> simp
  rw [he, mean_lift]
  exact mul_le_of_le_one_left (mass_nonneg _ _) (S.fraction_le n)

theorem gate_liftMask (A : Mask S.Sites) :
    light (S.liftMask A) = S.lift (light A) := by
  funext n x
  by_cases h : S.occupied n x <;> simp [light, liftMask, lift, h, gate]

theorem freq_liftMask (A : Mask S.Sites) (n : ℕ) :
    freq (S.liftMask A n) = S.fraction n * freq (A n) := by
  change mean (light (S.liftMask A)) n = S.fraction n * mean (light A) n
  rw [gate_liftMask, mean_lift]

theorem lift_bound {f : Values S.Sites} {M : ℝ} (hf : Bounded f M) :
    Bounded (S.lift f) M := by
  intro n x
  unfold lift
  split
  · exact hf _ _
  · rw [abs_zero]
    exact hf.nonneg

theorem role_expect (n : ℕ) (g : S.Sites n → ℝ) :
    (𝔼 f : S.Flags n, g f.1) = 𝔼 s, g s := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

theorem role_le (n : ℕ) (i : Fin 4) {f : S.Flags n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (𝔼 s : S.Sites n, f (s, i)) ≤ 4 * 𝔼 x, f x := by
  rw [← S.role_expect, ← role_sum f]
  exact expect_le_expect fun x _ =>
    single_le_sum (f := fun j => f (x.1, j)) (fun _ _ => hf _) (mem_univ i)

def localFlag (i : Fin 4) (r : Root S.Cells) : Root S.Flags :=
  fun n => (S.read n (r n), i)

def active (r : Root S.Cells) : Prop := ∀ᶠ n in U, S.occupied n (r n)

def atIndex (r : Root S.Cells) (p : Index) : Root S.Cells :=
  move (S.plane.translate p) r

theorem typical_flags (i : Fin 4) {P : Root S.Flags → Prop} (h : Typical P) :
    Typical (fun r : Root S.Cells => S.active r → P (S.localFlag i r)) := by
  intro ε hε
  obtain ⟨A, hA, hp⟩ := h (ε/4) (by positivity)
  let B : Mask S.Sites := fun n s => A n (s,i)
  refine ⟨S.liftMask B, ?_, ?_⟩
  · filter_upwards [hA] with n hn
    rw [S.freq_liftMask]
    apply (mul_le_of_le_one_left (freq_nonneg _) (S.fraction_le n)).trans
    apply (S.role_le n i (f := fun x => gate (A n x)) (fun _ => gate_nonneg _)).trans
    change 4 * freq (A n) ≤ ε
    linarith only [hn]
  · intro r hr hr'
    apply hp
    filter_upwards [hr, hr'] with n hn hn'
    exact fun hx => hn ⟨hn', hx⟩

theorem typical_everywhere {P : Root S.Cells → Prop} (h : Typical P) :
    Typical (fun r => ∀ p : Index, P (S.atIndex r p)) :=
  Typical.all fun p => h.move (S.plane.translate p)

theorem typical_each_flag {P : Root S.Flags → Prop} (h : Typical P) :
    Typical (fun r => ∀ p : Index, S.active (S.atIndex r p) →
      ∀ i, P (S.localFlag i (S.atIndex r p))) := by
  apply S.typical_everywhere (P := fun r => S.active r → ∀ i, P (S.localFlag i r))
  apply (Typical.all fun i => S.typical_flags i h).mono
  exact fun _ hr ha i => hr i ha

theorem active_key (r : Root S.Cells) (p : Index) (hr : S.active r)
    (hp : S.active (S.atIndex r p)) :
    ∀ᶠ n in U, (S.patch n).siteIndex (S.read n (r n)) + p =
      (S.patch n).siteIndex (S.read n (S.atIndex r p n)) := by
  filter_upwards [hr, hp, S.translated_key p] with n hn hn' ht
  apply (ht _ _).mp
  rw [show S.key n (S.read n (r n)) = r n from hn]
  exact hn'.symm

namespace Data

variable {S} (D : S.Data)

def markedCells : Mask S.Cells := S.liftMask D.chosen

theorem marked_mean (n : ℕ) :
    freq (D.markedCells n) = S.fraction n * mean D.marked n := by
  rw [markedCells, S.freq_liftMask, mean]
  have ht := S.role_expect n (fun s => gate (D.chosen n s))
  exact congrArg (S.fraction n * ·) ht.symm

theorem many : ∀ᶠ n in U, floorFraction L a δ / 4 ≤ freq (D.markedCells n) := by
  filter_upwards [D.dense] with n hn
  rw [D.marked_mean, div_eq_mul_one_div]
  exact mul_le_mul (S.fraction_ge n) hn (by norm_num) (S.fraction_nonneg n)

theorem root {P : Root S.Cells → Prop} (h : Typical P) :
    ∃ r : Root S.Cells, P r ∧ S.active r ∧ ∀ᶠ n in U, D.chosen n (S.read n (r n)) := by
  obtain ⟨r, hr, h'⟩ := h.exists D.markedCells (div_pos S.floorFraction_pos (by norm_num)) D.many
  exact ⟨r, hr, h'.mono fun _ hn => hn.1, h'.mono fun _ hn => hn.2⟩

end Data

end Patches

end FourLines.FiniteRank

end
end SourceFiniteTorus

section SourceFiniteBlowup

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

variable {L a δ : ℝ} {Site Label : Type*}

def magnify (o : ℝ × ℝ) (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1 - o.1)/s, (x.2 - o.2)/s)

structure Blowup (S : Patches L a δ) (atRole : Site → Fin 4 → Label)
    (X : Site → ℝ × ℝ) (m : Label → ℝ) where
  scale : ℕ → ℝ
  positive : ∀ n, 0 < scale n
  shrink : Tendsto scale U (𝓝 0)
  origin : ℕ → ℝ × ℝ
  horiz : ∀ n, |(origin n).1| ≤ 1
  vert : ∀ n, |(origin n).2| ≤ L
  z : Site → ℕ → (EuclideanSpace ℝ (Fin 2))
  i : Label → ℕ → (EuclideanSpace ℝ (Fin 2))
  site : ∀ s, ∀ᶠ n in U, z s n ∈ (S.fam n).centers
  label : ∀ l, ∀ᶠ n in U, i l n ∈ (S.patch n).labels
  sepSite : ∀ s t, s ≠ t → ∀ᶠ n in U, z s n ≠ z t n
  sepLabel : ∀ l k, l ≠ k → ∀ᶠ n in U, i l n ≠ i k n
  through : ∀ s r, ∀ᶠ n in U, port (S.fam n) r (z s n) = i (atRole s r) n
  loc : ∀ s, Tendsto (fun n => magnify (origin n) (scale n) ((S.patch n).loc (z s n))) U (𝓝 (X s))
  slope : ∀ s r, Tendsto (fun n => (S.patch n).slope (i (atRole s r) n)
    ((S.patch n).loc (z s n)).1) U (𝓝 (m (atRole s r)))

namespace Blowup

variable {S : Patches L a δ} {atRole : Site → Fin 4 → Label}
    {X : Site → ℝ × ℝ} {m : Label → ℝ}

theorem locX (B : Blowup S atRole X m) (s : Site) :
    Tendsto (fun n => (((S.patch n).loc (B.z s n)).1 - (B.origin n).1)/B.scale n)
      U (𝓝 (X s).1) := (B.loc s).fst_nhds

theorem locY (B : Blowup S atRole X m) (s : Site) :
    Tendsto (fun n => (((S.patch n).loc (B.z s n)).2 - (B.origin n).2)/B.scale n)
      U (𝓝 (X s).2) := (B.loc s).snd_nhds

theorem transverse (B : Blowup S atRole X m) (s t : Site) {r q : Fin 4} (hr : r ≠ q) :
    a ≤ |m (atRole s r) - m (atRole t q)| := by
  apply ge_of_tendsto ((B.slope s r).sub (B.slope t q)).abs
  filter_upwards [B.site s, B.site t, B.through s r, B.through t q] with n hs ht hs' ht'
  rw [← hs', ← ht']
  exact (S.patch n).transverse _ hs _ ht _ _ hr

theorem bounded (B : Blowup S atRole X m) (s : Site) (r : Fin 4) : |m (atRole s r)| ≤ L := by
  apply le_of_tendsto (B.slope s r).abs
  filter_upwards [B.site s, B.label (atRole s r)] with n hs hl
  exact (S.patch n).slope_bound _ hl _ ((S.patch n).horiz _ hs)

theorem incidence (B : Blowup S atRole X m) {s t : Site} {r q : Fin 4}
    (h : atRole s r = atRole t q) :
    (X t).2 - (X s).2 = m (atRole s r) * ((X t).1 - (X s).1) := by
  let U₁ := fun s n => ((S.patch n).loc (B.z s n)).1
  let U₂ := fun s n => ((S.patch n).loc (B.z s n)).2
  let a := fun n => (S.patch n).slope (B.i (atRole s r) n) (U₁ s n)
  let dx := fun n => (U₁ t n - U₁ s n)/B.scale n
  let dy := fun n => (U₂ t n - U₂ s n)/B.scale n
  have hx : Tendsto dx U (𝓝 ((X t).1 - (X s).1)) := by
    simpa only [← sub_div, sub_sub_sub_cancel_right] using (B.locX t).sub (B.locX s)
  have hy : Tendsto dy U (𝓝 ((X t).2 - (X s).2)) := by
    simpa only [← sub_div, sub_sub_sub_cancel_right] using (B.locY t).sub (B.locY s)
  have ha : Tendsto a U (𝓝 (m (atRole s r))) := B.slope _ _
  have hb := (B.shrink.const_mul L).mul (hx.pow 2)
  rw [mul_zero, zero_mul] at hb
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_tendsto_of_tendsto (hy.sub (ha.mul hx)).abs hb
  filter_upwards [B.site s, B.site t, B.through s r, B.through t q, B.label (atRole s r)]
    with n hs ht hs' ht' hl
  have ht'' : (S.patch n).graph (B.i (atRole s r) n) (U₁ t n) = U₂ t n := by
    rw [h, ← ht']
    exact ((S.patch n).through _ ht q).2
  have hs'' : (S.patch n).graph (B.i (atRole s r) n) (U₁ s n) = U₂ s n := by
    rw [← hs']
    exact ((S.patch n).through _ hs r).2
  have he := (S.patch n).taylor _ hl (U₁ s n) (U₁ t n)
    ((S.patch n).horiz _ hs) ((S.patch n).horiz _ ht)
  rw [ht'', hs''] at he
  have hn := B.positive n
  unfold dy dx a
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hn]
  exact (div_le_div_of_nonneg_right he hn.le).trans (le_of_eq (by field_simp))

def restrict (B : Blowup S atRole X m) {Site' Label' : Type*}
    (u : Site' ↪ Site) (v : Label' ↪ Label) (atRole' : Site' → Fin 4 → Label')
    (huv : ∀ s r, atRole (u s) r = v (atRole' s r)) :
    Blowup S atRole' (X ∘ u) (m ∘ v) where
  scale := B.scale
  positive := B.positive
  shrink := B.shrink
  origin := B.origin
  horiz := B.horiz
  vert := B.vert
  z := B.z ∘ u
  i := B.i ∘ v
  site s := B.site (u s)
  label l := B.label (v l)
  sepSite _ _ h := B.sepSite _ _ (u.injective.ne h)
  sepLabel _ _ h := B.sepLabel _ _ (v.injective.ne h)
  through s r := by simpa only [Function.comp_apply, huv] using B.through (u s) r
  loc s := B.loc (u s)
  slope s r := by simpa only [Function.comp_apply, huv] using B.slope (u s) r

end Blowup

end FourLines.FiniteRank

end
end SourceFiniteBlowup

section SourceFiniteNodes

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

theorem stabilize {α : Type*} (f : ℕ → α) {K : Finset α}
    (h : ∀ᶠ n in U, f n ∈ K) : ∃ a : α, ∀ᶠ n in U, f n = a := by
  induction K using Finset.induction_on with
  | empty => obtain ⟨_, hn⟩ := h.exists; simp at hn
  | insert a K _ ih =>
    simp only [mem_insert] at h
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact ⟨a, h⟩
    · exact ih h

theorem limit_gap {p q : ℕ → ℝ × ℝ} {a b : ℝ × ℝ}
    (hp : Tendsto p U (𝓝 a)) (hq : Tendsto q U (𝓝 b)) :
    Tendsto (fun n => gap (p n) (q n)) U (𝓝 (gap a b)) :=
  (hq.fst_nhds.sub hp.fst_nhds).abs.add (hq.snd_nhds.sub hp.snd_nhds).abs

theorem gap_sub_right (p q z : ℝ × ℝ) : gap (p-z) (q-z) = gap p q := by
  simp only [gap, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]

theorem lattice_add (h : ℝ) (p q : Index) : lattice h (p+q) = lattice h p + lattice h q := by
  ext <;> simp [lattice, mul_add]

theorem lattice_sub (h : ℝ) (p q : Index) : lattice h (p-q) = lattice h p - lattice h q := by
  ext <;> simp [lattice, mul_sub]

variable {L a δ : ℝ} {S : Patches L a δ}

structure Rooted (S : Patches L a δ) where
  root : Root S.Cells
  occupied : S.active root

namespace Rooted

variable (B : Rooted S)

abbrev Node := {p : Index // S.active (S.atIndex B.root p)}
abbrev Incident := B.Node × Fin 4

def center : B.Node := by
  refine ⟨(0,0), ?_⟩
  have he : S.atIndex B.root (0,0) = B.root := by
    funext n
    rw [Patches.atIndex, move, S.plane.translate_zero, Equiv.Perm.one_apply]
  rw [he]
  exact B.occupied

instance nodeNonempty : Nonempty B.Node := ⟨B.center⟩

def site (p : B.Node) : Root S.Sites := fun n => S.read n (S.atIndex B.root p n)
def flag (i : B.Incident) : Root S.Flags := fun n => (B.site i.1 n, i.2)
def z (p : B.Node) (n : ℕ) : (EuclideanSpace ℝ (Fin 2)) := B.site p n
def raw (p : B.Node) (n : ℕ) := (S.patch n).loc (B.z p n)
def rank (p : B.Node) (n : ℕ) := (S.patch n).rank (B.raw p n)
def base (n : ℕ) := (S.patch n).siteIndex (S.read n (B.root n))
def mesh (L a : ℝ) := sep L a / 2
def localRank (p : B.Node) (n : ℕ) := B.rank p n - lattice (mesh L a) (B.base n)
def u (p : B.Node) : ℝ × ℝ := limit (B.localRank p)

theorem mesh_pos (S : Patches L a δ) : 0 < mesh L a := half_pos (S.patch 0).sep_pos

theorem z_mem (p : B.Node) (n : ℕ) : B.z p n ∈ (S.fam n).centers := (B.site p n).2

theorem record (p : B.Node) :
    ∀ᶠ n in U, B.base n + p.val = (S.patch n).siteIndex (B.z p n) :=
  S.active_key _ _ B.occupied p.2

theorem distinct {p q : B.Node} (h : p ≠ q) :
    ∀ᶠ n in U, B.z p n ≠ B.z q n := by
  filter_upwards [B.record p, B.record q] with n hp hq
  intro he
  rw [he] at hp
  exact h (Subtype.ext (add_left_cancel (hp.trans hq.symm)))

theorem local_bound (p : B.Node) :
    ∀ᶠ n in U, gap (lattice (mesh L a) p) (B.localRank p n) < 2 * mesh L a := by
  filter_upwards [B.record p] with n hn
  have h := cell_error (mesh_pos S) (B.rank p n)
  change gap (lattice (mesh L a) ((S.patch n).siteIndex (B.z p n))) (B.rank p n) < _ at h
  rw [← hn, lattice_add, add_comm] at h
  rw [← gap_sub_right _ _ (lattice (mesh L a) (B.base n)), add_sub_cancel_right] at h
  exact h

theorem rank_limit (p : B.Node) : Tendsto (B.localRank p) U (𝓝 (B.u p)) := by
  let c := lattice (mesh L a) p
  let K := 2 * mesh L a
  apply limit_compact (isCompact_Icc (a := (c.1-K,c.2-K)) (b := (c.1+K,c.2+K)))
  filter_upwards [B.local_bound p] with n hn
  change gap c (B.localRank p n) < K at hn
  have h₁ := abs_le.mp ((gap_fst _ _).trans hn.le)
  have h₂ := abs_le.mp ((gap_snd _ _).trans hn.le)
  exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
    ⟨by linarith only [h₁], by linarith only [h₂]⟩⟩

theorem u_cell (p : B.Node) : gap (lattice (mesh L a) p) (B.u p) ≤ 2 * mesh L a :=
  le_of_tendsto (limit_gap tendsto_const_nhds (B.rank_limit p))
    ((B.local_bound p).mono fun _ hn => hn.le)

theorem displacement (p q : B.Node) :
    Tendsto (fun n => B.rank q n - B.rank p n) U (𝓝 (B.u q - B.u p)) := by
  simpa only [localRank, sub_sub_sub_cancel_right] using (B.rank_limit q).sub (B.rank_limit p)

theorem distance (p q : B.Node) :
    Tendsto (fun n => gap (B.rank p n) (B.rank q n)) U (𝓝 (gap (B.u p) (B.u q))) := by
  simpa only [localRank, gap_sub_right] using limit_gap (B.rank_limit p) (B.rank_limit q)

theorem separated {p q : B.Node} (h : p ≠ q) : sep L a ≤ gap (B.u p) (B.u q) := by
  apply ge_of_tendsto (B.distance p q)
  filter_upwards [B.distinct h] with n hn
  exact (S.patch n).separated (B.z_mem p n) (B.z_mem q n) hn

theorem raw_close (p q : B.Node) :
    Tendsto (fun n => gap (B.raw p n) (B.raw q n)) U (𝓝 0) := by
  apply squeeze_zero (fun _ => gap_nonneg _ _) _
    (((B.distance p q).const_mul 2).div_atTop S.sizes)
  intro n
  rw [le_div_iff₀ (S.size_pos n), mul_comm]
  exact (S.patch n).inverse_lip _ _ ((S.patch n).horiz _ (B.z_mem p n))
    ((S.patch n).horiz _ (B.z_mem q n))

theorem unique {p q : B.Node} (h : ∀ᶠ n in U, B.site p n = B.site q n) : p = q := by
  by_contra hp
  obtain ⟨n, hn, hn'⟩ := (h.and (B.distinct hp)).exists
  exact hn' (congrArg Subtype.val hn)

theorem flag_unique {i j : B.Incident} (h : ∀ᶠ n in U, B.flag i n = B.flag j n) : i = j := by
  refine Prod.ext (B.unique (h.mono fun _ hn => congrArg Prod.fst hn)) ?_
  obtain ⟨n, hn⟩ := h.exists
  exact congrArg (fun f : S.Flags n => f.2) hn

theorem flag_at (i : B.Incident) (n) : (S.patch n).flagRank (B.flag i n) = B.rank i.1 n := rfl

theorem capture (p : B.Node) (s : Root S.Sites) {K : ℝ}
    (h : ∀ᶠ n in U, gap (B.rank p n) ((S.patch n).rank ((S.patch n).loc (s n))) ≤ K) :
    ∃ q : B.Node, ∀ᶠ n in U, B.site q n = s n := by
  let d := fun n => (S.patch n).siteIndex (s n) - (S.patch n).siteIndex (B.z p n)
  let t := mesh L a
  have ht := mesh_pos S
  have hd : ∀ᶠ n in U, d n ∈ box (0,0) ⌈(K+4*t)/t⌉₊ := by
    filter_upwards [h] with n hn
    let P := S.patch n
    let x := B.rank p n
    let y := P.rank (P.loc (s n))
    let i := P.siteIndex (B.z p n)
    let j := P.siteIndex (s n)
    have hx : gap (lattice t i) x < 2*t := cell_error ht x
    have hy : gap (lattice t j) y < 2*t := cell_error ht y
    have he : gap (lattice t i) (lattice t j) ≤ K+4*t := by
      rw [gap_comm] at hy
      change gap x y ≤ K at hn
      linarith only [hx, hy, hn, gap_triangle (lattice t i) x (lattice t j),
        gap_triangle x y (lattice t j)]
    have hb := mem_box.mp (mem_box_of_gap ht he)
    change j-i ∈ _
    rw [mem_box]
    simp only [Prod.fst_sub, Prod.snd_sub]
    unfold t at hb ⊢
    omega
  obtain ⟨q, hq⟩ := stabilize d hd
  have he : ∀ᶠ n in U, S.key n (s n) = S.atIndex B.root (p.val+q) n := by
    filter_upwards [hq, B.record p, B.occupied] with n hn hp ho
    have he : (S.patch n).siteIndex (s n) = B.base n + (p.val+q) := by
      change (S.patch n).siteIndex (s n) - (S.patch n).siteIndex (B.z p n) = q at hn
      rw [← add_assoc, hp, add_comm, ← hn, sub_add_cancel]
    rw [Patches.key, he, tile_add, Patches.atIndex, move, Patches.plane, torus_translate]
    exact congrArg (· + tile (S.radius n) (p.val+q)) ho
  have ha : S.active (S.atIndex B.root (p.val+q)) := by
    filter_upwards [he] with n hn
    rw [← hn]
    exact S.occupied_key _ _
  refine ⟨⟨p.val+q, ha⟩, ?_⟩
  filter_upwards [he] with n hn
  change S.read n (S.atIndex B.root (p.val+q) n) = s n
  rw [← hn, S.read_key]

theorem capture_flag (p : B.Node) (f : Root S.Flags) {K : ℝ}
    (h : ∀ᶠ n in U, gap (B.rank p n) ((S.patch n).flagRank (f n)) ≤ K) :
    ∃ j : B.Incident, ∀ᶠ n in U, B.flag j n = f n := by
  obtain ⟨q, hq⟩ := B.capture p (fun n => (f n).1) h
  obtain ⟨i, hi⟩ := stabilize (fun n => (f n).2) (.of_forall fun _ => mem_univ _)
  exact ⟨(q,i), (hq.and hi).mono fun _ hn => Prod.ext hn.1 hn.2.symm⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteNodes

section SourceFiniteCarrier

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Rooted

variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)

def labelAt (i : B.Incident) (n : ℕ) := label (B.flag i n)

def same (i j : B.Incident) : Prop := ∀ᶠ n in U, B.labelAt i n = B.labelAt j n

def labelSetoid : Setoid B.Incident where
  r := B.same
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,
    fun h => h.mono fun _ hn => hn.symm,
    fun h h' => (h.and h').mono fun _ hn => hn.1.trans hn.2⟩

abbrev Carrier := Quotient B.labelSetoid
def carrier (i : B.Incident) : B.Carrier := Quotient.mk B.labelSetoid i
def atRole (s : B.Node) (r : Fin 4) : B.Carrier := B.carrier (s,r)
def rep (l : B.Carrier) : B.Incident := l.out
def role (l : B.Carrier) := (B.rep l).2
def labelSeq (l : B.Carrier) := B.labelAt (B.rep l)
def slope (l : B.Carrier) : ℝ := here (B.flag (B.rep l)) S.slope

theorem carrier_rep (l : B.Carrier) : B.carrier (B.rep l) = l := Quotient.out_eq _

theorem same_iff {i j : B.Incident} : B.same i j ↔ B.carrier i = B.carrier j :=
  (@Quotient.eq _ B.labelSetoid i j).symm

theorem label_realized (i : B.Incident) :
    ∀ᶠ n in U, B.labelAt i n = B.labelSeq (B.carrier i) n :=
  B.same_iff.mpr (B.carrier_rep _).symm

theorem label_distinct {l k : B.Carrier} (h : l ≠ k) :
    ∀ᶠ n in U, B.labelSeq l n ≠ B.labelSeq k n := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  have hh : B.carrier (B.rep l) = B.carrier (B.rep k) := B.same_iff.mp he
  exact h ((B.carrier_rep l).symm.trans (hh.trans (B.carrier_rep k)))

theorem label_mem (l : B.Carrier) (n) : B.labelSeq l n ∈ (S.patch n).labels :=
  (S.patch n).flag_label _

theorem slope_limit (i : B.Incident) :
    Tendsto (sample (B.flag i) S.slope) U (𝓝 (B.slope (B.carrier i))) := by
  let j := B.rep (B.carrier i)
  have he : B.same i j := B.label_realized i
  have hlim : Tendsto (fun n => |S.slope n (B.flag i n) - S.slope n (B.flag j n)|)
      U (𝓝 0) := by
    have hh := (B.raw_close j.1 i.1).const_mul L
    rw [mul_zero] at hh
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ hh
    filter_upwards [he] with n hn
    let P := S.patch n
    change B.labelAt i n = B.labelAt j n at hn
    change |P.slope (B.labelAt i n) _ - P.slope (B.labelAt j n) _| ≤ _
    rw [hn]
    apply (P.slope_lip _ (P.flag_label (B.flag j n)) _ _
      (P.flag_bound (B.flag j n)) (P.flag_bound (B.flag i n))).trans
    exact mul_le_mul_of_nonneg_left (gap_fst (B.raw j.1 n) (B.raw i.1 n)) P.L_pos.le
  have h₁ := tendsto_nhds_unique
    ((S.slope_bound.sample_limit (B.flag i)).sub (S.slope_bound.sample_limit (B.flag j))).abs hlim
  have hh := sub_eq_zero.mp (abs_eq_zero.mp h₁)
  change Tendsto _ _ (𝓝 (here (B.flag j) S.slope))
  rw [← hh]
  exact S.slope_bound.sample_limit (B.flag i)

theorem slope_bound (l : B.Carrier) : |B.slope l| ≤ L :=
  S.slope_bound.here_le _

theorem cross {i j : B.Incident} (h : i.2 ≠ j.2) :
    a ≤ |B.slope (B.carrier i) - B.slope (B.carrier j)| := by
  apply ge_of_tendsto ((B.slope_limit i).sub (B.slope_limit j)).abs
  exact .of_forall fun n => (S.patch n).transverse _ (B.z_mem _ n) _ (B.z_mem _ n) _ _ h

theorem same_role {i j : B.Incident} (h : B.carrier i = B.carrier j) : i.2 = j.2 := by
  by_contra he
  have hs := B.cross he
  rw [h, sub_self, abs_zero] at hs
  exact (S.patch 0).pos.not_ge hs

theorem role_carrier (i : B.Incident) : B.role (B.carrier i) = i.2 :=
  B.same_role (B.carrier_rep _)

theorem role_at (p : B.Node) (r : Fin 4) : B.role (B.atRole p r) = r :=
  B.role_carrier (p,r)

theorem role_inj (p : B.Node) : Function.Injective (B.atRole p) := by
  intro r s h
  exact B.same_role (i := (p,r)) (j := (p,s)) h

theorem label_slope (p : B.Node) (r : Fin 4) :
    Tendsto (fun n => (S.patch n).slope (B.labelSeq (B.atRole p r) n) (B.raw p n).1)
      U (𝓝 (B.slope (B.atRole p r))) := by
  apply (B.slope_limit (p,r)).congr'
  filter_upwards [B.label_realized (p,r)] with n hn
  exact congrArg (fun l => (S.patch n).slope l (B.raw p n).1) hn

def incident (l : B.Carrier) (p : B.Node) : Prop := ∃ i : Fin 4, B.atRole p i = l

theorem incident_at (p : B.Node) (i : Fin 4) : B.incident (B.atRole p i) p := ⟨i, rfl⟩

theorem incident_rep (l : B.Carrier) : B.incident l (B.rep l).1 :=
  ⟨(B.rep l).2, B.carrier_rep l⟩

theorem incident_role {l : B.Carrier} {p : B.Node} (h : B.incident l p) :
    B.atRole p (B.role l) = l := by
  obtain ⟨i, rfl⟩ := h
  rw [B.role_at]

theorem finite_incident {l : B.Carrier} {p : B.Node} (h : B.incident l p) :
    ∀ᶠ n in U, (S.patch n).graph (B.labelSeq l n) (B.raw p n).1 = (B.raw p n).2 := by
  obtain ⟨i, rfl⟩ := h
  filter_upwards [B.label_realized (p,i)] with n hn
  change B.labelAt (p,i) n = B.labelSeq (B.atRole p i) n at hn
  rw [← hn]
  exact ((S.patch n).through _ (B.z_mem p n) i).2

theorem finite_distinct (T : Finset B.Node) :
    ∀ᶠ n in U, Set.InjOn (fun p => B.z p n) ↑T := by
  have he : ∀ᶠ n in U, ∀ p ∈ (T : Set B.Node), ∀ q ∈ (T : Set B.Node),
      p ≠ q → B.z p n ≠ B.z q n := by
    refine (eventually_all_finite T.finite_toSet).mpr fun p _ =>
      (eventually_all_finite T.finite_toSet).mpr fun q _ => ?_
    by_cases h : p = q
    · exact .of_forall fun _ h' => (h' h).elim
    · exact (B.distinct h).mono fun _ hn _ => hn
  exact he.mono fun _ hn p hp q hq h => by_contra (fun he' => hn p hp q hq he' h)

theorem pair_cap {l k : B.Carrier} (hne : l ≠ k) (T : Finset B.Node)
    (hT : ∀ p ∈ T, B.incident l p ∧ B.incident k p) : T.card ≤ 2 := by
  have h : ∀ᶠ n in U, ∀ p ∈ (T : Set B.Node),
      (S.patch n).graph (B.labelSeq l n) (B.raw p n).1 = (B.raw p n).2 ∧
      (S.patch n).graph (B.labelSeq k n) (B.raw p n).1 = (B.raw p n).2 := by
    exact (eventually_all_finite T.finite_toSet).mpr fun p hp =>
      (B.finite_incident (hT p hp).1).and (B.finite_incident (hT p hp).2)
  obtain ⟨n, hn, hd, he⟩ := (h.and ((B.label_distinct hne).and (B.finite_distinct T))).exists
  let x := fun p => (B.raw p n).1
  have hx : Set.InjOn x ↑T := by
    intro p hp q hq h'
    have hh := (hn p hp).1
    change (B.raw p n).1 = (B.raw q n).1 at h'
    rw [h', (hn q hq).1] at hh
    exact he hp hq ((S.patch n).inj (B.z_mem p n) (B.z_mem q n) (Prod.ext h' hh.symm))
  rw [← card_image_of_injOn hx]
  apply (S.patch n).pair _ (B.label_mem l n) _ (B.label_mem k n) hd
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  exact ⟨(S.patch n).horiz _ (B.z_mem p n), (hn p hp).1.trans (hn p hp).2.symm⟩

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteCarrier

section SourceFiniteWalk

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

variable {L a δ : ℝ} {S : Patches L a δ}

namespace Patches

variable (S)

def traversable (f : Root S.Flags) : Prop :=
  Tendsto (sample f S.length) U (𝓝 (here f S.length)) ∧
  Tendsto (sample (move (inv S.shift) f) S.length) U
    (𝓝 (here (move (inv S.shift) f) S.length)) ∧
  ∀ᶠ n in U, f n ∉ (S.patch n).closing

theorem lengths : ∀ n, mass S.length n ≤ budget L δ := by
  intro n
  have he : mass S.length n = mean S.length n :=
    expect_congr rfl fun x _ => abs_of_nonneg (S.length_nonneg n x)
  exact he.le.trans (S.cost_bound n)

theorem typical_walk : Typical S.traversable := by
  have h := Typical.finite (.of_forall S.lengths)
  exact h.and ((h.move (inv S.shift)).and (Typical.rare S.closing_rare))

end Patches

namespace Rooted

variable (B : Rooted S)

structure Routing where
  next : Equiv.Perm B.Incident
  follows : ∀ i, ∀ᶠ n in U, B.flag (next i) n = S.shift n (B.flag i n)
  internal : ∀ i, ∀ᶠ n in U, B.flag i n ∉ (S.patch n).closing

theorem route (h : ∀ i, S.traversable (B.flag i)) : Nonempty B.Routing := by
  have hs (i : B.Incident) : ∃ j, ∀ᶠ n in U, B.flag j n = S.shift n (B.flag i n) := by
    have hh := (h i).1
    have he := (tendsto_order.mp hh).2 _ (lt_add_one _)
    exact B.capture_flag i.1 _ (he.mono fun _ hn => hn.le)
  have ht (i : B.Incident) : ∃ j, ∀ᶠ n in U, B.flag j n = (S.shift n)⁻¹ (B.flag i n) := by
    have hh := (h i).2.1
    have he := (tendsto_order.mp hh).2 _ (lt_add_one _)
    apply B.capture_flag i.1 _ (K := here (move (inv S.shift) (B.flag i)) S.length + 1)
    filter_upwards [he] with n hn
    let j := (S.shift n)⁻¹ (B.flag i n)
    change gap ((S.patch n).flagRank j) ((S.patch n).flagRank (S.shift n j)) < _ at hn
    have hj : S.shift n j = B.flag i n := by
      unfold j
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hj, gap_comm] at hn
    exact hn.le
  choose s hs' using hs
  choose t ht' using ht
  have hst (i) : s (t i) = i := by
    apply B.flag_unique
    filter_upwards [hs' (t i), ht' i] with n hn hn'
    rw [hn, hn', ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hts (i) : t (s i) = i := by
    apply B.flag_unique
    filter_upwards [ht' (s i), hs' i] with n hn hn'
    rw [hn, hn', ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  exact ⟨⟨⟨s,t,hts,hst⟩, hs', fun i => (h i).2.2⟩⟩

namespace Routing

variable {B} (R : B.Routing)

theorem follows_inv (i : B.Incident) :
    ∀ᶠ n in U, B.flag (R.next⁻¹ i) n = (S.shift n)⁻¹ (B.flag i n) := by
  filter_upwards [R.follows (R.next⁻¹ i)] with n hn
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hn
  rw [hn, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

theorem follows_pow (i : B.Incident) (k : ℕ) :
    ∀ᶠ n in U, B.flag ((R.next ^ k) i) n = (S.shift n ^ k) (B.flag i n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih, R.follows ((R.next ^ k) i)] with n hn hn'
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn', hn]

theorem follows_zpow (i : B.Incident) (k : ℤ) :
    ∀ᶠ n in U, B.flag ((R.next ^ k) i) n = (S.shift n ^ k) (B.flag i n) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (R.next i), R.follows i] with n hn hn'
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, hn']
  | pred k ih =>
    filter_upwards [ih (R.next⁻¹ i), R.follows_inv i] with n hn hn'
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hn, hn']

theorem carrier_next (i : B.Incident) : B.carrier (R.next i) = B.carrier i := by
  apply B.same_iff.mp
  filter_upwards [R.follows i] with n hn
  unfold labelAt
  rw [hn]
  exact (S.patch n).succ_label _

theorem role_next (i : B.Incident) : (R.next i).2 = i.2 :=
  B.same_role (R.carrier_next i)

theorem carrier_zpow (i : B.Incident) (k : ℤ) :
    B.carrier ((R.next ^ k) i) = B.carrier i := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, R.carrier_next]
  | pred k ih =>
    have h := R.carrier_next (R.next⁻¹ i)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← h]

include R in
theorem forward_reaches {i j : B.Incident} (he : B.carrier i = B.carrier j)
    (ho : ∀ᶠ n in U, (S.patch n).ordinal (B.flag i n) ≤ (S.patch n).ordinal (B.flag j n)) :
    ∃ k : ℕ, (R.next ^ k) i = j := by
  let d := fun n => (S.patch n).ordinal (B.flag j n) - (S.patch n).ordinal (B.flag i n)
  let c := L + 2 * L * (L+1)
  have hc : 0 ≤ c := by unfold c; have := (S.patch 0).L_pos; positivity
  let r := gap (B.u i.1) (B.u j.1)+1
  let K := ⌈c*r / sep L a⌉₊
  have hs := B.same_iff.mpr he
  have hd : ∀ᶠ n in U, d n ∈ Finset.Iic K := by
    filter_upwards [hs, (tendsto_order.mp (B.distance i.1 j.1)).2 _ (lt_add_one _)] with n hn hn'
    apply Finset.mem_Iic.mpr
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ (S.patch n).sep_pos]
    exact ((S.patch n).ordinal_bound (f := B.flag i n) (g := B.flag j n) hn).trans
      (mul_le_mul_of_nonneg_left hn'.le hc)
  obtain ⟨k, hk⟩ := stabilize d hd
  refine ⟨k, B.flag_unique ?_⟩
  filter_upwards [hs, ho, hk, R.follows_pow i k] with n hn ho' hk' hf
  rw [hf, ← hk']
  exact ((S.patch n).walk_to (f := B.flag i n) (g := B.flag j n) hn ho').1

theorem same_orbit {i j : B.Incident} (he : B.carrier i = B.carrier j) :
    ∃ k : ℤ, (R.next ^ k) i = j := by
  have h : ∀ᶠ n in U, (S.patch n).ordinal (B.flag i n) ≤ (S.patch n).ordinal (B.flag j n) ∨
      (S.patch n).ordinal (B.flag j n) ≤ (S.patch n).ordinal (B.flag i n) :=
    .of_forall fun _ => le_total _ _
  rcases Ultrafilter.eventually_or.mp h with h | h
  · obtain ⟨k, hk⟩ := R.forward_reaches he h
    exact ⟨k, by rw [zpow_natCast, hk]⟩
  · obtain ⟨k, hk⟩ := R.forward_reaches he.symm h
    exact ⟨-(k : ℤ), by
      rw [zpow_neg, zpow_natCast, ← hk, ← Equiv.Perm.mul_apply, inv_mul_cancel,
        Equiv.Perm.one_apply]⟩

theorem constant_on_carrier {α : Type*} (v : B.Incident → α)
    (h : ∀ i, v (R.next i) = v i) {i j : B.Incident} (he : B.carrier i = B.carrier j) :
    v i = v j := by
  obtain ⟨k, rfl⟩ := R.same_orbit he
  clear he
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ← ih, h]
  | pred k ih =>
    have hh := h (R.next⁻¹ i)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hh
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ← ih, ← hh]

theorem directed (i : B.Incident) :
    sep L a ≤ (B.u (R.next i).1).1 - (B.u i.1).1 + B.slope (B.carrier i) *
      ((B.u (R.next i).1).2 - (B.u i.1).2) := by
  let j := R.next i
  have h₁ := (B.displacement i.1 j.1).fst_nhds
  have h₂ := (B.displacement i.1 j.1).snd_nhds
  apply ge_of_tendsto (h₁.add ((B.slope_limit i).mul h₂))
  filter_upwards [R.follows i, R.internal i] with n hn hn'
  let P := S.patch n
  let f := B.flag i n
  have hl : label f = label (B.flag j n) := by
    rw [show B.flag j n = P.succFlag f from hn]
    exact (P.succ_label f).symm
  have hx : P.abscissa f < P.abscissa (B.flag j n) := by
    rw [show B.flag j n = P.succFlag f from hn]
    exact P.next_lt hn'
  have key := P.directed_step hl hx
  have ej : B.rank j.1 n = P.flagRank (B.flag j n) := rfl
  have ei : B.rank i.1 n = P.flagRank f := rfl
  have es : sample (B.flag i) S.slope n = P.slope (label f) (P.abscissa f) := rfl
  rw [ej, ei, es, Prod.fst_sub, Prod.snd_sub]
  exact key

def phase (B : Rooted S) (i : B.Incident) : ℝ :=
  (B.u i.1).1 + B.slope (B.carrier i) * (B.u i.1).2

theorem phase_step (i : B.Incident) : phase B i + sep L a ≤ phase B (R.next i) := by
  unfold phase
  rw [R.carrier_next]
  linarith only [R.directed i]

theorem phase_pow (i : B.Incident) (k : ℕ) :
    phase B i + k * sep L a ≤ phase B ((R.next ^ k) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ]
    linarith only [ih, R.phase_step ((R.next ^ k) i)]

theorem phase_zpow (i : B.Incident) (k : ℤ) :
    phase B ((R.next ^ k) i) + sep L a ≤ phase B ((R.next ^ (k+1)) i) := by
  rw [add_comm k 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  exact R.phase_step _

theorem phase_separation (i : B.Incident) (k l : ℤ) (h : k ≤ l) :
    phase B ((R.next ^ k) i) + (l-k : ℤ) * sep L a ≤ phase B ((R.next ^ l) i) := by
  let d := (l-k).toNat
  have hd : (d : ℤ) = l-k := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have he : (R.next ^ d) ((R.next ^ k) i) = (R.next ^ l) i := by
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, hd, sub_add_cancel]
  have hh := R.phase_pow ((R.next ^ k) i) d
  rw [he] at hh
  rw [← hd, Int.cast_natCast]
  exact hh

theorem orbit_injective (i : B.Incident) :
    Function.Injective (fun k : ℤ => (R.next ^ k) i) := by
  have hlt : StrictMono (fun k : ℤ => phase B ((R.next ^ k) i)) := by
    intro k l hkl
    have hh := R.phase_separation i k l hkl.le
    have hd : (0 : ℝ) < ((l-k : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hkl
    exact (lt_add_of_pos_right _ (mul_pos hd (S.patch 0).sep_pos)).trans_le hh
  exact fun _ _ he => hlt.injective (congrArg (phase B) he)

theorem site_injective (i : B.Incident) :
    Function.Injective (fun k : ℤ => ((R.next ^ k) i).1) := by
  intro k l he
  exact R.orbit_injective i
    (Prod.ext he (B.same_role ((R.carrier_zpow i k).trans (R.carrier_zpow i l).symm)))

theorem phase_gap {i j : B.Incident} (he : B.carrier i = B.carrier j) :
    |phase B j - phase B i| ≤ L * gap (B.u i.1) (B.u j.1) := by
  have hL := (S.patch 0).one_le
  unfold phase
  rw [← he, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul, gap, mul_add]
  exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hL)
    (mul_le_mul_of_nonneg_right (B.slope_bound _) (abs_nonneg _))

theorem travel (i : B.Incident) (k l : ℤ) :
    |((l-k : ℤ) : ℝ)| * sep L a ≤
      L * gap (B.u ((R.next ^ k) i).1) (B.u ((R.next ^ l) i).1) := by
  have he := (R.carrier_zpow i k).trans (R.carrier_zpow i l).symm
  apply le_trans _ (phase_gap he)
  rcases le_total k l with h | h
  · rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr h : (0 : ℝ) ≤ ((l-k : ℤ) : ℝ))]
    apply le_trans _ (le_abs_self _)
    linarith only [R.phase_separation i k l h]
  · rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr h : ((l-k : ℤ) : ℝ) ≤ (0 : ℝ))]
    apply le_trans _ (neg_le_abs _)
    have hh := R.phase_separation i l k h
    rw [Int.cast_sub] at hh ⊢
    linarith only [hh]

end Routing

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteWalk

section SourceFiniteProfiles

open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace FourLines.FiniteRank

open Arrays

namespace Arrays

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {π : Perms Ω}

def Settled (π : Perms Ω) (v : Values Ω) (r : Root Ω) : Prop :=
  Tendsto (sample r v) U (𝓝 (here r v)) ∧
  Tendsto (fun n => v n (π n (r n)) - v n (r n)) U (𝓝 0)

theorem Invariant.settled {v : Values Ω} (h : Invariant π v) {M : ℝ}
    (hv : ∀ n, mass v n ≤ M) : Typical (Settled π v) :=
  (Typical.finite (.of_forall hv)).and (Near.typical h)

theorem Invariant.settled_bounded {v : Values Ω} (h : Invariant π v) {M : ℝ}
    (hv : Bounded v M) : Typical (Settled π v) :=
  (Typical.of_forall hv.sample_limit).and (Near.typical h)

theorem gate_limit (P : ℕ → Prop) :
    Tendsto (fun n => gate (P n)) U (𝓝 (gate (∀ᶠ n in U, P n))) := by
  by_cases hp : ∀ᶠ n in U, P n
  · rw [gate_of hp]
    exact tendsto_const_nhds.congr' (hp.mono fun _ hn => (gate_of hn).symm)
  · rw [gate_of_not hp]
    exact tendsto_const_nhds.congr'
      ((Ultrafilter.eventually_not.mpr hp).mono fun _ hn => (gate_of_not hn).symm)

theorem gate_inj {p q : Prop} (h : gate p = gate q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [gate, hp, hq] at h ⊢

end Arrays

variable {L a δ : ℝ} {S : Patches L a δ}

namespace Patches.Data

variable (D : S.Data)

structure GoodAt (r : Root S.Flags) : Prop where
  walk : S.traversable r
  w : Settled S.shift D.w r
  z : Settled S.shift D.z r
  p : Settled S.shift D.keep.p r
  live : Settled S.shift (light D.keep.mask) r
  xp : Long (forwardSlope S.shift S.first) D.w r
  xm : Long (backwardSlope S.shift S.first) D.w r
  yp : Long (forwardSlope S.shift S.second) D.z r
  ym : Long (backwardSlope S.shift S.second) D.z r
  cp : Long (shifts S.shift D.marked) D.keep.p r
  cm : Long (fun j => act (inv S.shift) (shifts (inv S.shift) D.marked j)) D.keep.p r

theorem typical_good : Typical D.GoodAt := by
  have hw := D.speedX.constant.settled D.meanX
  have hz := D.speedY.constant.settled D.meanY
  have hp := D.keep.constant.settled_bounded D.keep.bounded
  have hl := Invariant.settled_bounded D.keep.stable (light_bounded _)
  have hc := (D.count_forward.typical.and D.count_backward.typical)
  have hx := (D.speedX.plus.typical.and D.speedX.minus.typical)
  have hy := (D.speedY.plus.typical.and D.speedY.minus.typical)
  apply (S.typical_walk.and (((hw.and hz).and (hp.and hl)).and ((hx.and hy).and hc))).mono
  rintro r ⟨h₁, ⟨⟨h₂,h₃⟩,h₄,h₅⟩, ⟨⟨h₆,h₇⟩, h₈,h₉⟩, h₁₀,h₁₁⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩

end Patches.Data

namespace Rooted

variable (B : Rooted S) (D : S.Data)

def value (v : Values S.Flags) (l : B.Carrier) := here (B.flag (B.rep l)) v
def wx (l : B.Carrier) := B.value D.w l
def wy (l : B.Carrier) := B.value D.z l
def velocity (l : B.Carrier) := (B.wx D l, B.wy D l)
def rate (l : B.Carrier) := B.value D.keep.p l
def live (l : B.Carrier) := ∀ᶠ n in U, D.keep.mask n (B.flag (B.rep l) n)
def chosen (p : B.Node) := ∀ᶠ n in U, D.chosen n (B.site p n)

structure Good : Prop where
  all : ∀ i, D.GoodAt (B.flag i)
  origin : B.chosen D B.center

theorem Good.routing {B : Rooted S} {D : S.Data} (h : B.Good D) :
    Nonempty B.Routing := B.route (fun i => (h.all i).walk)

theorem generic_exists (D : S.Data) {P : Root S.Cells → Prop} (hp : Typical P) :
    ∃ B : Rooted S, B.Good D ∧ P B.root := by
  obtain ⟨r, ⟨hr, hg⟩, ha, hc⟩ := D.root (hp.and (S.typical_each_flag D.typical_good))
  let B : Rooted S := ⟨r, ha⟩
  refine ⟨B, ⟨fun i => hg i.1.val i.1.2 i.2, ?_⟩, hr⟩
  have he : B.site B.center = fun n => S.read n (r n) := by
    funext n
    change S.read n (S.plane.translate (0,0) n (r n)) = _
    rw [S.plane.translate_zero, Equiv.Perm.one_apply]
  rw [chosen, he]
  exact hc

theorem value_const {v : Values S.Flags} (R : B.Routing)
    (h : ∀ i, Settled S.shift v (B.flag i)) (i : B.Incident) :
    here (B.flag i) v = B.value v (B.carrier i) := by
  let V := fun j => here (B.flag j) v
  have he (j) : V (R.next j) = V j := by
    have hh := ((h (R.next j)).1.sub (h j).1)
    have h' := (h j).2
    apply sub_eq_zero.mp
    apply tendsto_nhds_unique_of_eventuallyEq hh h'
    filter_upwards [R.follows j] with n hn
    simp only [sample, hn]
  exact R.constant_on_carrier V he (B.carrier_rep _).symm

theorem live_gate (l : B.Carrier) :
    gate (B.live D l) = B.value (light D.keep.mask) l :=
  (Filter.Tendsto.limUnder_eq (gate_limit (fun n => D.keep.mask n (B.flag (B.rep l) n)))).symm

theorem chosen_limit (p : B.Node) (i : Fin 4) :
    Tendsto (sample (B.flag (p,i)) D.marked) U (𝓝 (gate (B.chosen D p))) :=
  gate_limit (fun n => D.chosen n (B.site p n))

theorem rate_bound (l : B.Carrier) : |B.rate D l| ≤ 1 := D.keep.bounded.here_le _

namespace Good

variable {B D} (h : B.Good D)

include h

theorem wx_limit (i : B.Incident) :
    Tendsto (sample (B.flag i) D.w) U (𝓝 (B.wx D (B.carrier i))) := by
  obtain ⟨R⟩ := h.routing
  rw [wx, ← B.value_const R (fun j => (h.all j).w) i]
  exact (h.all i).w.1

theorem wy_limit (i : B.Incident) :
    Tendsto (sample (B.flag i) D.z) U (𝓝 (B.wy D (B.carrier i))) := by
  obtain ⟨R⟩ := h.routing
  rw [wy, ← B.value_const R (fun j => (h.all j).z) i]
  exact (h.all i).z.1

theorem rate_limit (i : B.Incident) :
    Tendsto (sample (B.flag i) D.keep.p) U (𝓝 (B.rate D (B.carrier i))) := by
  obtain ⟨R⟩ := h.routing
  rw [rate, ← B.value_const R (fun j => (h.all j).p) i]
  exact (h.all i).p.1

theorem live_iff (i : B.Incident) :
    B.live D (B.carrier i) ↔ ∀ᶠ n in U, D.keep.mask n (B.flag i n) := by
  obtain ⟨R⟩ := h.routing
  apply gate_inj
  rw [B.live_gate, ← B.value_const R (fun j => (h.all j).live) i]
  exact (gate_limit (fun n => D.keep.mask n (B.flag i n))).limUnder_eq

theorem chosen_live {p : B.Node} (hp : B.chosen D p) (r : Fin 4) :
    B.live D (B.atRole p r) :=
  (h.live_iff (p,r)).mpr (hp.mono fun _ hn => hn r)

theorem chosen_iff (p : B.Node) :
    B.chosen D p ↔ ∀ r : Fin 4, B.live D (B.atRole p r) := by
  refine ⟨h.chosen_live, ?_⟩
  intro hl
  exact eventually_all.mpr fun r => (h.live_iff (p,r)).mp (hl r)

theorem live_rate {l : B.Carrier} (hl : B.live D l) :
    Patches.threshold L δ * (1 + |B.wx D l| + |B.wy D l|) ≤ B.rate D l := by
  let i := B.rep l
  have hw := (h.all i).w.1
  have hz := (h.all i).z.1
  have hp := (h.all i).p.1
  apply le_of_tendsto_of_tendsto (((hw.abs.const_add 1).add hz.abs).const_mul _) hp
  exact hl.mono fun n hn => D.keep.lower n _ hn

theorem live_bound {l : B.Carrier} (hl : B.live D l) :
    1 + |B.wx D l| + |B.wy D l| ≤ 1 / Patches.threshold L δ := by
  rw [le_div_iff₀ S.threshold_pos, mul_comm]
  exact (h.live_rate hl).trans ((le_abs_self _).trans (B.rate_bound D l))

end Good

end Rooted

end FourLines.FiniteRank

end
end SourceFiniteProfiles
