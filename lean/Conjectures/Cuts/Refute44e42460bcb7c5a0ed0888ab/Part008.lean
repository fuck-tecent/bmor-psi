import Mathlib
import Conjectures.Cuts.Refute44e42460bcb7c5a0ed0888ab.Part007

/- Vendored from the open-math-agents registry (Apache-2.0): github.com/lefttosolve2/open-math-agents
   file proofs/Erdos713.erdos_713.parts.i.lean, PR 266490 by jsk1004ha (head 894b82023a149da3f5fe50ded2ecc17828eb83ea,
   merged into main as 349cb6593b810f34beb1ed69f1a1ff8c1073db11 on 2026-12-12). Mathematics: Wang and Zhao,
   A Turan number with no asymptotic leading coefficient, hexagonmath 2612.00389; Janzer and Sudakov, Forum Math Sigma 12 (2024).
   Changes: comments removed, the final wrapper over the upstream statement removed, a few identifiers renamed for the
   static guard, split into parts. -/
/- Further changes in this part: limit options (maxHeartbeats, maxRecDepth) added; the proof of walk_clean_word
   is split into the lemmas walk_clean_lt, walk_clean_exists and walk_clean_finish (same statement and steps). -/

section

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def arcMatrix (src dst : σ → ι) : Matrix ι ι ℝ :=
  ∑ s, arcUnit src dst s

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def arcMarked (src dst : σ → ι) (p : σ → Prop) : Matrix ι ι ℝ :=
  ∑ s, if p s then arcUnit src dst s else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def arcIndicator (p : ι → Prop) (i : ι) : ℝ := if p i then 1 else 0

omit [Fintype ι] [Fintype σ] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_unit_pos (src dst : σ → ι) (s : σ) (i j : ι) : 0 ≤ arcUnit src dst s i j := by
  simp only [arcUnit, Matrix.of_apply]
  split <;> norm_num

omit [Fintype σ] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_unit_row (src dst : σ → ι) (v : ι → ℝ) (s : σ) (i : ι) :
    (∑ j, arcUnit src dst s i j * v j) = if src s = i then v (dst s) else 0 := by
  by_cases h : src s = i <;> simp [arcUnit, h, ite_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_row (src dst : σ → ι) (i : ι) :
    (∑ j, arcMatrix src dst i j) = ((univ.filter fun s => src s = i).card : ℝ) := by
  simp only [arcMatrix, Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  simpa using arc_unit_row src dst (fun _ => 1) s i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_edge_row (src dst : σ → ι) (p : σ → Prop) (i : ι) :
    (∑ j, arcMarked src dst p i j) =
      ((univ.filter fun s => src s = i ∧ p s).card : ℝ) := by
  simp only [arcMarked, Matrix.sum_apply]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hp : p s
  · simpa [hp] using arc_unit_row src dst (fun _ => 1) s i
  · simp [hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_state_row (src dst : σ → ι) (p : ι → Prop) (i : ι) :
    (∑ j, arcMatrix src dst i j * arcIndicator p j) =
      ((univ.filter fun s => src s = i ∧ p (dst s)).card : ℝ) := by
  simp only [arcMatrix, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [arc_unit_row]
  by_cases hi : src s = i <;> simp [hi, arcIndicator]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_edge_sum (src dst : σ → ι) (edgeMark : C → σ → Prop) (k : ℝ)
    (hk : ∀ s, ((univ.filter fun c => edgeMark c s).card : ℝ) ≤ k) (i j : ι) :
    (∑ c, arcMarked src dst (edgeMark c) i j) ≤ k * arcMatrix src dst i j := by
  simp only [arcMarked, arcMatrix, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  apply le_trans _ (mul_le_mul_of_nonneg_right (hk s) (arc_unit_pos src dst s i j))
  rw [Finset.natCast_card_filter, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  by_cases he : edgeMark c s <;> simp [he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem arc_incidence {src dst : σ → ι} {edgeMark : C → σ → Prop}
    {stateMark : D → ι → Prop} {k q : ℝ}
    (core : ArcCore src dst edgeMark stateMark k q) :
    WalkIncidence (arcMatrix src dst) (fun c => arcMarked src dst (edgeMark c))
      (fun c => arcIndicator (stateMark c)) k q := by
  obtain ⟨rev, hs, hd, hm⟩ := core.reverse
  have ht (s : σ) : (arcUnit src dst (rev s))ᵀ = arcUnit src dst s := by
    ext i j
    simp [arcUnit, hs, hd, and_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, core.k0, core.q0, ?_, ?_,
    arc_edge_sum src dst edgeMark k core.edgeTotal, ?_⟩
  · intro i
    rw [arc_row]
    exact_mod_cast core.degree i
  · unfold arcMatrix
    rw [transpose_sum, ← Equiv.sum_comp rev]
    simp only [ht]
  · intro i j
    rw [arcMatrix, Matrix.sum_apply]
    exact Finset.sum_nonneg fun s _ => arc_unit_pos _ _ _ _ _
  · intro c
    unfold arcMarked
    rw [transpose_sum, ← Equiv.sum_comp rev]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : edgeMark c s <;> simp [hm, h, ht]
  · intro c i j
    rw [arcMarked, Matrix.sum_apply]
    apply Finset.sum_nonneg
    intro s _
    by_cases g : edgeMark c s
    · rw [if_pos g]; exact arc_unit_pos _ _ _ _ _
    · simp [g]
  · intro c i
    unfold arcIndicator
    split <;> norm_num
  · intro c i
    rw [arc_edge_row, arc_row]
    exact core.edgeRow c i
  · intro c i
    rw [arc_state_row, arc_row]
    exact core.stateRow c i
  · intro i
    unfold arcIndicator
    rw [Finset.sum_boole]
    exact core.stateTotal i

end Long713

namespace Long713
open Matrix Finset
open scoped Classical

variable {ι σ C D : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype σ] [Fintype C] [Fintype D]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_normalize_sum (src dst : σ → ι) (h : ι → ℝ) :
    (∑ s, walkNormalize h (arcUnit src dst s)) = walkNormalize h (arcMatrix src dst) := by
  ext i j
  simp only [walkNormalize, arcMatrix, Matrix.sum_apply, Matrix.of_apply, div_eq_mul_inv,
    Finset.sum_mul]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_normalize_mark (src dst : σ → ι) (h : ι → ℝ) (p : σ → Prop) :
    (∑ s, if p s then walkNormalize h (arcUnit src dst s) else 0) =
      walkNormalize h (arcMarked src dst p) := by
  ext i j
  simp only [walkNormalize, arcMarked, Matrix.sum_apply, Matrix.of_apply, div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : p s <;> simp [hs]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_normalize_state (src dst : σ → ι) (h : ι → ℝ) (p : ι → Prop) :
    (∑ s, if p (src s) then walkNormalize h (arcUnit src dst s) else 0) =
      diagonal (arcIndicator p) * walkNormalize h (arcMatrix src dst) := by
  rw [← arc_normalize_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hs : src s = i
  · subst i
    by_cases hp : p (src s) <;> simp [arcIndicator, hp]
  · by_cases hp : p (src s) <;> simp [walkNormalize, arcUnit, hp, hs]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma arc_normalize_adjacent (src dst : σ → ι) (h : ι → ℝ) (p : ι → Prop)
    (hadj : ∀ s, p (src s) → ¬ p (dst s)) :
    diagonal (arcIndicator p) * walkNormalize h (arcMatrix src dst) *
      diagonal (arcIndicator p) = 0 := by
  rw [← arc_normalize_state, Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro s _
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases hp : p (src s)
  · by_cases he : dst s = j
    · subst j
      simp [arcIndicator, hadj s hp]
    · simp [walkNormalize, arcUnit, hp, he]
  · simp [hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem arc_clean_cycle [Nonempty ι] {src dst : σ → ι}
    {edgeMark : C → σ → Prop} {stateMark : D → ι → Prop} {k q : ℝ}
    (core : ArcCore src dst edgeMark stateMark k q)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (k*q) * z < 1) :
    ∃ w : Fin 256 → σ, (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → ∀ c, edgeMark c (w i) → ¬ edgeMark c (w j)) ∧
      (∀ i j, i ≠ j → ∀ c, stateMark c (src (w i)) → ¬ stateMark c (src (w j))) := by
  let h := degreeRoot (arcMatrix src dst)
  let X (s : σ) := walkNormalize h (arcUnit src dst s)
  have w := walk_normal_core (arc_incidence core)
  have hX (s : σ) (i j : ι) : 0 ≤ X s i j :=
    div_nonneg (arc_unit_pos src dst s i j) (mul_nonneg (w.positive i).le (w.positive j).le)
  obtain ⟨f, hf, he, hv⟩ := walk_clean_word w z hz hN small X edgeMark
    (fun c s => stateMark c (src s)) hX (arc_normalize_sum src dst h)
    (fun c => arc_normalize_mark src dst h (edgeMark c))
    (fun c => arc_normalize_state src dst h (stateMark c))
    (fun c => arc_normalize_adjacent src dst h (stateMark c) (core.adjacent c))
  exact ⟨f, arc_walk_compatible src dst h f hf, he, hv⟩

end Long713

end

section

namespace Long713
open Finset
open scoped Classical

variable {ι σ C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem CoreInput.clean_cycle {S : Finset σ} {src dst : σ → ι} {rev : σ → σ}
    {edge : σ → Finset C} {state : ι → Finset C}
    (h : CoreInput S src dst rev edge state) (L : ℕ) (hL : 0 < L)
    (he : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ edge s).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (hv : ∀ c i, L * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card * Fintype.card ι ≤
      (S.filter fun s => src s = i).card * Fintype.card ι + S.card)
    (z : ℝ) (hz : 0 < z) (hN : (Fintype.card ι : ℝ) ≤ z^128)
    (small : 130048 * (12 * (32768 / (L : ℝ))) * z < 1) :
    ∃ w : Fin 256 → σ, (∀ i, w i ∈ S) ∧
      (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → Disjoint (edge (w i)) (edge (w j))) ∧
      (∀ i j, i ≠ j → Disjoint (state (src (w i))) (state (src (w j)))) ∧
      (∀ i j, Disjoint (edge (w i)) (state (src (w j)))) := by
  obtain ⟨P⟩ := h.prune
  obtain ⟨v,hv'⟩ := P.nonempty
  let : Nonempty P.X := ⟨⟨v,hv'⟩⟩
  have hsize : (Fintype.card P.X : ℝ) ≤ z^128 := by
    apply le_trans _ hN
    rw [Fintype.card_coe]
    exact_mod_cast card_le_univ P.X
  obtain ⟨w,closed,edgeClean,stateClean⟩ :=
    arc_clean_cycle (P.toArcCore h L hL he hv) z hz hsize small
  refine ⟨fun i => (w i).val, fun i => P.sub (w i).property,
    fun i => congrArg Subtype.val (closed i), ?_, ?_, ?_⟩
  · exact fun i j hij => disjoint_left.mpr (fun {c} => edgeClean i j hij c)
  · exact fun i j hij => disjoint_left.mpr (fun {c} => stateClean i j hij c)
  · intro i j
    apply disjoint_left.mpr
    intro c hc hd
    have ht := P.edgeMark _ (w i).property c hc
    have hf := P.stateMark _ (P.left _ (w j).property) c hd
    exact Bool.noConfusion (ht.symm.trans hf)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem CoreInput.clean_cycle_sq {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset σ} {src dst : σ → V × V} {rev : σ → σ}
    {edge : σ → Finset C} {state : V × V → Finset C}
    (h : CoreInput S src dst rev edge state) (q : ℕ)
    (hq : 10^15 ≤ q) (hn : Fintype.card V ≤ q^201)
    (he : ∀ c i, q^5 * (S.filter fun s => src s = i ∧ c ∈ edge s).card *
      Fintype.card (V × V) ≤
      (S.filter fun s => src s = i).card * Fintype.card (V × V) + S.card)
    (hv : ∀ c i, q^5 * (S.filter fun s => src s = i ∧ c ∈ state (dst s)).card *
      Fintype.card (V × V) ≤
      (S.filter fun s => src s = i).card * Fintype.card (V × V) + S.card) :
    ∃ w : Fin 256 → σ, (∀ i, w i ∈ S) ∧
      (∀ i, dst (w i) = src (w (i+1))) ∧
      (∀ i j, i ≠ j → Disjoint (edge (w i)) (edge (w j))) ∧
      (∀ i j, i ≠ j → Disjoint (state (src (w i))) (state (src (w j)))) ∧
      (∀ i j, Disjoint (edge (w i)) (state (src (w j)))) := by
  have hp : 0 < q := by omega
  refine h.clean_cycle (q^5) (by positivity) he hv ((q : ℝ)^4) (by positivity) ?_ ?_
  · have size : Fintype.card (V × V) ≤ (q^4)^128 := by
      rw [Fintype.card_prod, ← pow_two]
      have hu : Fintype.card V ≤ (q^4)^64 := by
        rw [← pow_mul]
        exact hn.trans (Nat.pow_le_pow_right hp (by decide))
      exact (Nat.pow_le_pow_left hu 2).trans (pow_mul (q^4) 64 2).ge
    exact_mod_cast size
  · have hq' : (130048:ℝ) * (12 * 32768) < q := by
      exact_mod_cast (show 130048 * (12 * 32768) < q by omega)
    rw [Nat.cast_pow,← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity),one_mul,pow_succ (q : ℝ) 4,mul_comm ((q : ℝ)^4)]
    exact mul_lt_mul_of_pos_right hq' (by positivity)

end Long713

end

section

namespace Long713.StepFamily
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (L : StepFamily G I)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem force {M B : ℕ} (q : ℕ) (hq : 10^110 ≤ q) (hn : Fintype.card V = q^200)
    (hc : L.Costs M B) (hnx : L.LightNext q ∨ L.BoundedCosts M B)
    (hs : 0 < L.S.card) (hb : 14*q^200*B ≤ L.S.card)
    (ht : 6*q^5*(q^200)^3*M*B ≤ L.S.card^2) : ¬ H.Free G := by
  have hp : 0 < q := by omega
  have hnpos : 0 < Fintype.card V := by rw [hn]; positivity
  have hm := L.arc_mass_lower hc (by rw [hn]; exact hb)
  have hne : L.arcs.Nonempty := by
    rw [← card_pos]
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
    exact (not_le.mpr (pow_pos hs 2)) hm
  have pin (a : ℕ) (ha : a ≤ 3*M*B) :
      q^5 * a * Fintype.card (V × V) ≤ L.arcs.card := by
    rw [Fintype.card_prod]
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card V by positivity)
    calc
      _ ≤ 2*Fintype.card V*(q^5*(3*M*B)*(Fintype.card V*Fintype.card V)) := by gcongr
      _ = 6*q^5*(Fintype.card V)^3*M*B := by ring
      _ ≤ L.S.card^2 := by rw [hn]; exact ht
      _ ≤ _ := hm
  have hn' : Fintype.card V ≤ q^201 := hn.le.trans (Nat.pow_le_pow_right hp (by decide))
  apply Exists.elim ((L.core hne).clean_cycle_sq q (by omega) hn'
      (fun c i => (pin _ (L.mark_pin hc c i)).trans (Nat.le_add_left _ _)) ?_)
  · rintro w ⟨hw,hcl,he,hv,hx⟩
    exact L.contains w hw hcl he hv hx
  · intro c i
    rcases hnx with hl | hbc
    · exact (Nat.mul_le_mul_right _ (hl c i)).trans (Nat.le_add_right _ _)
    · exact (pin _ (L.next_pin hbc c i)).trans (Nat.le_add_left _ _)

end Long713.StepFamily

end
