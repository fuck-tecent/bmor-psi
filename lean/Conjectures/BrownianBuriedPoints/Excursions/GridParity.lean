import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.Compact

namespace Conjectures.BrownianBuriedPoints.ExcursionsGridParity

noncomputable section

open Set Topology

/-! ### Part 1: Self-contained Mod-2 Grid Parity on `ℤ × ℤ` -/

def bdry (h v : ℤ × ℤ → ZMod 2) (p : ℤ × ℤ) : ZMod 2 :=
  h p + h (p.1 - 1, p.2) + v p + v (p.1, p.2 - 1)

def parity (v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ) : ZMod 2 :=
  ∑ k ∈ Finset.Ioc c.1 B, v (k, c.2)

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_cancel_mid (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

lemma bdry_add (h₁ v₁ h₂ v₂ : ℤ × ℤ → ZMod 2) (p : ℤ × ℤ) :
    bdry (h₁ + h₂) (v₁ + v₂) p = bdry h₁ v₁ p + bdry h₂ v₂ p := by
  simp only [bdry, Pi.add_apply]; ring

lemma parity_step_right (v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ)
    (hsupp : ∀ k : ℤ, B < k → v (k, c.2) = 0) :
    parity v B c + parity v B (c.1 + 1, c.2) = v (c.1 + 1, c.2) := by
  unfold parity
  by_cases h : c.1 + 1 ≤ B
  · have hIoc : Finset.Ioc c.1 B = insert (c.1 + 1) (Finset.Ioc (c.1 + 1) B) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : c.1 + 1 ∉ Finset.Ioc (c.1 + 1) B := by simp
    rw [hIoc, Finset.sum_insert hnot]
    dsimp only
    rw [add_assoc, zmod2_add_self, add_zero]
  · have h1 : Finset.Ioc c.1 B = ∅ := Finset.Ioc_eq_empty (by omega)
    have h2 : Finset.Ioc (c.1 + 1) B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h1, h2, Finset.sum_empty, add_zero, hsupp (c.1 + 1) (by omega)]

lemma parity_step_up (h v : ℤ × ℤ → ZMod 2) (B : ℤ) (c : ℤ × ℤ)
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k : ℤ, B ≤ k → h (k, c.2 + 1) = 0) :
    parity v B c + parity v B (c.1, c.2 + 1) = h (c.1, c.2 + 1) := by
  unfold parity
  dsimp only
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k : ℤ, v (k, c.2) + v (k, c.2 + 1) = h (k, c.2 + 1) + h (k - 1, c.2 + 1) := by
    intro k
    have hb := hbd (k, c.2 + 1)
    unfold bdry at hb
    simp only [add_sub_cancel_right] at hb
    have h1 : v (k, c.2) + v (k, c.2 + 1) + (h (k, c.2 + 1) + h (k - 1, c.2 + 1)) = 0 := by
      rw [← hb]; ring
    exact zmod2_eq_of_add_eq_zero h1
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  by_cases hlt : c.1 < B
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ B - c.1 by omega)
    have hB : B = c.1 + n := by omega
    subst hB
    clear hlt hn
    have htele : ∀ m : ℕ,
        ∑ k ∈ Finset.Ioc c.1 (c.1 + (m : ℤ)), (h (k, c.2 + 1) + h (k - 1, c.2 + 1)) =
          h (c.1 + (m : ℤ), c.2 + 1) + h (c.1, c.2 + 1) := by
      intro m
      induction m with
      | zero => simp [zmod2_add_self]
      | succ m ih =>
        have hIoc : Finset.Ioc c.1 (c.1 + ((m + 1 : ℕ) : ℤ)) =
            insert (c.1 + ((m + 1 : ℕ) : ℤ)) (Finset.Ioc c.1 (c.1 + (m : ℤ))) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
        have hnot : c.1 + ((m + 1 : ℕ) : ℤ) ∉ Finset.Ioc c.1 (c.1 + (m : ℤ)) := by
          simp only [Finset.mem_Ioc, Nat.cast_add, Nat.cast_one]; omega
        rw [hIoc, Finset.sum_insert hnot, ih]
        have hsub : c.1 + ((m + 1 : ℕ) : ℤ) - 1 = c.1 + (m : ℤ) := by push_cast; ring
        rw [hsub]
        exact zmod2_cancel_mid _ _ _
    rw [htele n, hsuppH (c.1 + (n : ℤ)) le_rfl, zero_add]
  · have hE : Finset.Ioc c.1 B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hE, Finset.sum_empty, hsuppH c.1 (by omega)]

def GridAdj (p q : ℤ × ℤ) : Prop :=
  q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)

def stepH (p q e : ℤ × ℤ) : ZMod 2 :=
  if (q = (p.1 + 1, p.2) ∧ e = p) ∨ (q = (p.1 - 1, p.2) ∧ e = q) then 1 else 0

def stepV (p q e : ℤ × ℤ) : ZMod 2 :=
  if (q = (p.1, p.2 + 1) ∧ e = p) ∨ (q = (p.1, p.2 - 1) ∧ e = q) then 1 else 0

lemma stepH_right (p : ℤ × ℤ) : stepH p (p.1 + 1, p.2) = fun e => if e = p then 1 else 0 := by
  ext e; unfold stepH
  have hne : (p.1 + 1, p.2) ≠ (p.1 - 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [hne]

lemma stepH_left (p : ℤ × ℤ) :
    stepH p (p.1 - 1, p.2) = fun e => if e = (p.1 - 1, p.2) then 1 else 0 := by
  ext e; unfold stepH
  have hne : (p.1 - 1, p.2) ≠ (p.1 + 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [hne]

lemma stepH_up (p : ℤ × ℤ) : stepH p (p.1, p.2 + 1) = 0 := by
  ext e; unfold stepH
  have h1 : (p.1, p.2 + 1) ≠ (p.1 + 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h2 : (p.1, p.2 + 1) ≠ (p.1 - 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [h1, h2]

lemma stepH_down (p : ℤ × ℤ) : stepH p (p.1, p.2 - 1) = 0 := by
  ext e; unfold stepH
  have h1 : (p.1, p.2 - 1) ≠ (p.1 + 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h2 : (p.1, p.2 - 1) ≠ (p.1 - 1, p.2) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [h1, h2]

lemma stepV_right (p : ℤ × ℤ) : stepV p (p.1 + 1, p.2) = 0 := by
  ext e; unfold stepV
  have h1 : (p.1 + 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h2 : (p.1 + 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [h1, h2]

lemma stepV_left (p : ℤ × ℤ) : stepV p (p.1 - 1, p.2) = 0 := by
  ext e; unfold stepV
  have h1 : (p.1 - 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  have h2 : (p.1 - 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [h1, h2]

lemma stepV_up (p : ℤ × ℤ) : stepV p (p.1, p.2 + 1) = fun e => if e = p then 1 else 0 := by
  ext e; unfold stepV
  have hne : (p.1, p.2 + 1) ≠ (p.1, p.2 - 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [hne]

lemma stepV_down (p : ℤ × ℤ) :
    stepV p (p.1, p.2 - 1) = fun e => if e = (p.1, p.2 - 1) then 1 else 0 := by
  ext e; unfold stepV
  have hne : (p.1, p.2 - 1) ≠ (p.1, p.2 + 1) := by intro h; simp only [Prod.mk.injEq] at h; omega
  simp [hne]

lemma bdry_single_H (e x : ℤ × ℤ) :
    bdry (fun z => if z = e then 1 else 0) 0 x =
      (if x = e then 1 else 0) + (if x = (e.1 + 1, e.2) then 1 else 0) := by
  unfold bdry; simp only [Pi.zero_apply, add_zero]
  have hiff : (x.1 - 1, x.2) = e ↔ x = (e.1 + 1, e.2) := by
    rcases x with ⟨x1, x2⟩; rcases e with ⟨e1, e2⟩; simp only [Prod.mk.injEq]; omega
  simp [hiff]

lemma bdry_single_V (e x : ℤ × ℤ) :
    bdry 0 (fun z => if z = e then 1 else 0) x =
      (if x = e then 1 else 0) + (if x = (e.1, e.2 + 1) then 1 else 0) := by
  unfold bdry; simp only [Pi.zero_apply, zero_add]
  have hiff : (x.1, x.2 - 1) = e ↔ x = (e.1, e.2 + 1) := by
    rcases x with ⟨x1, x2⟩; rcases e with ⟨e1, e2⟩; simp only [Prod.mk.injEq]; omega
  simp [hiff]

lemma bdry_step {p q : ℤ × ℤ} (hadj : GridAdj p q) (x : ℤ × ℤ) :
    bdry (stepH p q) (stepV p q) x = (if x = p then 1 else 0) + (if x = q then 1 else 0) := by
  rcases hadj with rfl | rfl | rfl | rfl
  · rw [stepH_right, stepV_right, bdry_single_H]
  · rw [stepH_left, stepV_left, bdry_single_H, add_comm]
    have h1 : (p.1 - 1 + 1, p.2) = p := by ext <;> simp
    rw [h1]
  · rw [stepH_up, stepV_up, bdry_single_V]
  · rw [stepH_down, stepV_down, bdry_single_V, add_comm]
    have h1 : (p.1, p.2 - 1 + 1) = p := by ext <;> simp
    rw [h1]

def IsGridWalk : List (ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => GridAdj a b ∧ IsGridWalk (b :: rest)

def walkH : List (ℤ × ℤ) → ℤ × ℤ → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: rest => stepH a b + walkH (b :: rest)

def walkV : List (ℤ × ℤ) → ℤ × ℤ → ZMod 2
  | [] => 0
  | [_] => 0
  | a :: b :: rest => stepV a b + walkV (b :: rest)

lemma bdry_walk : ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []), IsGridWalk P → ∀ x : ℤ × ℤ,
    bdry (walkH P) (walkV P) x =
      (if x = P.head hP then 1 else 0) + (if x = P.getLast hP then 1 else 0)
  | [], hP, _, _ => absurd rfl hP
  | [a], _, _, x => by
    simp only [bdry, walkH, walkV, Pi.zero_apply, add_zero, List.head_cons, List.getLast_singleton]
    exact (zmod2_add_self _).symm
  | a :: b :: rest, _, ⟨hadj, hrest⟩, x => by
    simp only [walkH, walkV, bdry_add, bdry_step hadj,
      bdry_walk (b :: rest) (List.cons_ne_nil _ _) hrest, List.head_cons,
      List.getLast_cons (List.cons_ne_nil b rest)]
    exact zmod2_cancel_mid _ _ _

lemma walkH_ne_zero_mem : ∀ {P : List (ℤ × ℤ)} {e : ℤ × ℤ},
    walkH P e ≠ 0 → e ∈ P ∧ (e.1 + 1, e.2) ∈ P
  | [], _, h => absurd rfl h
  | [_], _, h => absurd rfl h
  | a :: b :: rest, e, h => by
    simp only [walkH, Pi.add_apply] at h
    by_cases hs : stepH a b e = 0
    · rw [hs, zero_add] at h
      rcases walkH_ne_zero_mem h with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · unfold stepH at hs
      split_ifs at hs with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have : (a.1 - 1 + 1, a.2) = a := by ext <;> simp
          rw [this]; exact List.mem_cons_self
      · exact absurd rfl hs

lemma walkV_ne_zero_mem : ∀ {P : List (ℤ × ℤ)} {e : ℤ × ℤ},
    walkV P e ≠ 0 → e ∈ P ∧ (e.1, e.2 + 1) ∈ P
  | [], _, h => absurd rfl h
  | [_], _, h => absurd rfl h
  | a :: b :: rest, e, h => by
    simp only [walkV, Pi.add_apply] at h
    by_cases hs : stepV a b e = 0
    · rw [hs, zero_add] at h
      rcases walkV_ne_zero_mem h with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
    · unfold stepV at hs
      split_ifs at hs with hc
      · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          have : (a.1, a.2 - 1 + 1) = a := by ext <;> simp
          rw [this]; exact List.mem_cons_self
      · exact absurd rfl hs

/-! ### Part 2: Geometric realization & connected-set parity invariance -/

def gridPt (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

def hSeg (e : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (e.1 : ℝ) ≤ z.re ∧ z.re ≤ (e.1 : ℝ) + 1 ∧ z.im = (e.2 : ℝ)}

def vSeg (e : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | z.re = (e.1 : ℝ) ∧ (e.2 : ℝ) ≤ z.im ∧ z.im ≤ (e.2 : ℝ) + 1}

def cellSq (c : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (c.1 : ℝ) ≤ z.re ∧ z.re ≤ (c.1 : ℝ) + 1 ∧ (c.2 : ℝ) ≤ z.im ∧ z.im ≤ (c.2 : ℝ) + 1}

def stepSeg (p q : ℤ × ℤ) : Set ℂ := segment ℝ (gridPt p) (gridPt q)

lemma isClosed_cellSq (c : ℤ × ℤ) : IsClosed (cellSq c) := by
  unfold cellSq
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

lemma stepSeg_eq_hSeg_right (p : ℤ × ℤ) : stepSeg p (p.1 + 1, p.2) = hSeg p := by
  ext z
  simp only [stepSeg, segment_eq_image, hSeg, gridPt, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.re - (p.1 : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      linarith

lemma stepSeg_eq_vSeg_up (p : ℤ × ℤ) : stepSeg p (p.1, p.2 + 1) = vSeg p := by
  ext z
  simp only [stepSeg, segment_eq_image, vSeg, gridPt, Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.im - (p.2 : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      linarith
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Int.cast_add, Int.cast_one]
      ring

lemma stepSeg_symm (p q : ℤ × ℤ) : stepSeg p q = stepSeg q p := segment_symm ℝ (gridPt p) (gridPt q)

lemma stepH_eq_one_seg {p q e : ℤ × ℤ} (h : stepH p q e = 1) : hSeg e = stepSeg p q := by
  unfold stepH at h
  split_ifs at h with hc
  · rcases hc with ⟨hq, he⟩ | ⟨hq, he⟩
    · rw [he, hq]; exact (stepSeg_eq_hSeg_right p).symm
    · rw [he, hq, stepSeg_symm]
      have h1 := stepSeg_eq_hSeg_right (p.1 - 1, p.2)
      have hp : ((p.1 - 1, p.2).1 + 1, (p.1 - 1, p.2).2) = p := by ext <;> simp
      rw [hp] at h1; exact h1.symm
  · exact absurd h (by decide)

lemma stepV_eq_one_seg {p q e : ℤ × ℤ} (h : stepV p q e = 1) : vSeg e = stepSeg p q := by
  unfold stepV at h
  split_ifs at h with hc
  · rcases hc with ⟨hq, he⟩ | ⟨hq, he⟩
    · rw [he, hq]; exact (stepSeg_eq_vSeg_up p).symm
    · rw [he, hq, stepSeg_symm]
      have h1 := stepSeg_eq_vSeg_up (p.1, p.2 - 1)
      have hp : ((p.1, p.2 - 1).1, (p.1, p.2 - 1).2 + 1) = p := by ext <;> simp
      rw [hp] at h1; exact h1.symm
  · exact absurd h (by decide)

lemma parity_eq_of_mem_cellSq_inter {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    {c₁ c₂ : ℤ × ℤ} {z : ℂ} (hz₁ : z ∈ cellSq c₁) (hz₂ : z ∈ cellSq c₂)
    (hH : ∀ e, h e ≠ 0 → z ∉ hSeg e) (hV : ∀ e, v e ≠ 0 → z ∉ vSeg e) :
    parity v B c₁ = parity v B c₂ := by
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
  rcases hz₁ with ⟨ha1, hb1, hc1, hd1⟩; rcases hz₂ with ⟨ha2, hb2, hc2, hd2⟩
  have hdx : -1 ≤ i₂ - i₁ ∧ i₂ - i₁ ≤ 1 := by
    have h1 : i₁ ≤ i₂ + 1 := by exact_mod_cast (ha1.trans hb2)
    have h2 : i₂ ≤ i₁ + 1 := by exact_mod_cast (ha2.trans hb1)
    omega
  have hdy : -1 ≤ j₂ - j₁ ∧ j₂ - j₁ ≤ 1 := by
    have h1 : j₁ ≤ j₂ + 1 := by exact_mod_cast (hc1.trans hd2)
    have h2 : j₂ ≤ j₁ + 1 := by exact_mod_cast (hc2.trans hd1)
    omega
  have hstepX : ∀ i j : ℤ, (i : ℝ) + 1 = z.re → (j : ℝ) ≤ z.im → z.im ≤ (j : ℝ) + 1 →
      parity v B (i, j) = parity v B (i + 1, j) := by
    intro i j hre him1 him2
    have hst := parity_step_right v B (i, j) (fun k hk => hsuppV k j hk)
    have hv0 : v (i + 1, j) = 0 := by
      by_contra hne; exact hV (i + 1, j) hne ⟨by push_cast; linarith, him1, him2⟩
    rw [hv0] at hst; exact zmod2_eq_of_add_eq_zero hst
  have hstepY : ∀ i j : ℤ, (i : ℝ) ≤ z.re → z.re ≤ (i : ℝ) + 1 → (j : ℝ) + 1 = z.im →
      parity v B (i, j) = parity v B (i, j + 1) := by
    intro i j hre1 hre2 him
    have hst := parity_step_up h v B (i, j) hbd (fun k hk => hsuppH k (j + 1) hk)
    have hh0 : h (i, j + 1) = 0 := by
      by_contra hne; exact hH (i, j + 1) hne ⟨hre1, hre2, by push_cast; linarith⟩
    rw [hh0] at hst; exact zmod2_eq_of_add_eq_zero hst
  have h1 : parity v B (i₁, j₁) = parity v B (i₂, j₁) := by
    rcases (show i₂ = i₁ ∨ i₂ = i₁ + 1 ∨ i₁ = i₂ + 1 by omega) with rfl | rfl | rfl
    · rfl
    · exact hstepX i₁ j₁ (by push_cast at ha2; linarith) hc1 hd1
    · exact (hstepX i₂ j₁ (by push_cast at ha1; linarith) hc1 hd1).symm
  have h2 : parity v B (i₂, j₁) = parity v B (i₂, j₂) := by
    rcases (show j₂ = j₁ ∨ j₂ = j₁ + 1 ∨ j₁ = j₂ + 1 by omega) with rfl | rfl | rfl
    · rfl
    · exact hstepY i₂ j₁ ha2 hb2 (by push_cast at hc2; linarith)
    · exact (hstepY i₂ j₂ ha2 hb2 (by push_cast at hc1; linarith)).symm
  exact h1.trans h2

lemma parity_const_on_connected {h v : ℤ × ℤ → ZMod 2} {B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ k y : ℤ, B ≤ k → h (k, y) = 0)
    (hsuppV : ∀ k y : ℤ, B < k → v (k, y) = 0)
    {K : Set ℂ} (hK : IsConnected K)
    (hK_bdd : ∀ z ∈ K, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ))
    (hKH : ∀ e, h e ≠ 0 → Disjoint K (hSeg e))
    (hKV : ∀ e, v e ≠ 0 → Disjoint K (vSeg e))
    {c₁ c₂ : ℤ × ℤ} {z₁ z₂ : ℂ}
    (hz₁K : z₁ ∈ K) (hz₁c : z₁ ∈ cellSq c₁)
    (hz₂K : z₂ ∈ K) (hz₂c : z₂ ∈ cellSq c₂) :
    parity v B c₁ = parity v B c₂ := by
  classical
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B - 1) (B + 1) ×ˢ Finset.Icc (-B - 1) (B + 1)
  let U (b : ZMod 2) : Set ℂ := ⋃ c ∈ box.filter (fun c => parity v B c = b), cellSq c
  have hclosed : ∀ b : ZMod 2, IsClosed (U b) := fun b =>
    (Finset.finite_toSet _).isClosed_biUnion fun c _ => isClosed_cellSq c
  have hcov : K ⊆ U 0 ∪ U 1 := by
    intro z hz
    let c : ℤ × ℤ := (⌊z.re⌋, ⌊z.im⌋)
    have hzc : z ∈ cellSq c := ⟨Int.floor_le z.re, (Int.lt_floor_add_one z.re).le,
      Int.floor_le z.im, (Int.lt_floor_add_one z.im).le⟩
    have hb := hK_bdd z hz
    have hc_box : c ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc, c]
      have h1 : -B - 1 ≤ ⌊z.re⌋ := by
        have := Int.le_floor.mpr (show ((-B : ℤ) : ℝ) ≤ z.re by push_cast; exact hb.1); omega
      have h2 : ⌊z.re⌋ ≤ B + 1 := by
        have := Int.floor_lt.mpr (show z.re < ((B + 1 : ℤ) : ℝ) by push_cast; linarith); omega
      have h3 : -B - 1 ≤ ⌊z.im⌋ := by
        have := Int.le_floor.mpr (show ((-B : ℤ) : ℝ) ≤ z.im by push_cast; exact hb.2.2.1); omega
      have h4 : ⌊z.im⌋ ≤ B + 1 := by
        have := Int.floor_lt.mpr (show z.im < ((B + 1 : ℤ) : ℝ) by push_cast; linarith); omega
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases zmod2_eq_zero_or_one (parity v B c) with hp0 | hp1
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_box, hp0⟩) hzc)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_box, hp1⟩) hzc)
  have hdisj : Disjoint (K ∩ U 0) (K ∩ U 1) := by
    rw [Set.disjoint_left]
    intro z ⟨hzK, hz0⟩ ⟨_, hz1⟩
    simp only [U, Set.mem_iUnion, Finset.mem_filter] at hz0 hz1
    rcases hz0 with ⟨d₀, ⟨_, hp0⟩, hzd₀⟩
    rcases hz1 with ⟨d₁, ⟨_, hp1⟩, hzd₁⟩
    have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzd₀ hzd₁
      (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
      (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
    rw [hp0, hp1] at heq; exact absurd heq (by decide)
  by_contra hne
  have hz_mem_U : ∀ {z : ℂ} {c : ℤ × ℤ}, z ∈ K → z ∈ cellSq c → z ∈ U (parity v B c) := by
    intro z c hzK hzc
    rcases hcov hzK with h0 | h1
    · simp only [U, Set.mem_iUnion, Finset.mem_filter] at h0
      rcases h0 with ⟨d, ⟨hd_box, hpd⟩, hzd⟩
      have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzc hzd
        (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
        (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
      rw [heq, hpd]; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hd_box, hpd⟩) hzd
    · simp only [U, Set.mem_iUnion, Finset.mem_filter] at h1
      rcases h1 with ⟨d, ⟨hd_box, hpd⟩, hzd⟩
      have heq := parity_eq_of_mem_cellSq_inter hbd hsuppH hsuppV hzc hzd
        (fun e he => Set.disjoint_left.mp (hKH e he) hzK)
        (fun e he => Set.disjoint_left.mp (hKV e he) hzK)
      rw [heq, hpd]; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hd_box, hpd⟩) hzd
  have hne01 : (K ∩ U 0).Nonempty ∧ (K ∩ U 1).Nonempty := by
    rcases zmod2_eq_zero_or_one (parity v B c₁) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (parity v B c₂) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨⟨z₁, hz₁K, h1 ▸ hz_mem_U hz₁K hz₁c⟩, ⟨z₂, hz₂K, h2 ▸ hz_mem_U hz₂K hz₂c⟩⟩
    · exact ⟨⟨z₂, hz₂K, h2 ▸ hz_mem_U hz₂K hz₂c⟩, ⟨z₁, hz₁K, h1 ▸ hz_mem_U hz₁K hz₁c⟩⟩
    · exact absurd (h1.trans h2.symm) hne
  have hpre := isPreconnected_iff_subset_of_disjoint_closed.mp hK.isPreconnected
    (U 0) (U 1) (hclosed 0) (hclosed 1) hcov
    (Set.disjoint_iff_inter_eq_empty.mp (by
      rw [Set.disjoint_left]; intro z hzK ⟨hz0, hz1⟩
      exact Set.disjoint_left.mp hdisj ⟨hzK, hz0⟩ ⟨hzK, hz1⟩))
  rcases hpre with hsub0 | hsub1
  · rcases hne01.2 with ⟨z, hzK, hz1⟩; exact Set.disjoint_left.mp hdisj ⟨hzK, hsub0 hzK⟩ ⟨hzK, hz1⟩
  · rcases hne01.1 with ⟨z, hzK, hz0⟩; exact Set.disjoint_left.mp hdisj ⟨hzK, hz0⟩ ⟨hzK, hsub1 hzK⟩

/-! ### Part 3: Outside-box zero parity, `leZero` telescoping, and walk append -/

lemma parity_zero_outside_box {h v : ℤ × ℤ → ZMod 2} {R B : ℤ}
    (hbd : ∀ p : ℤ × ℤ, bdry h v p = 0)
    (hsuppH : ∀ e : ℤ × ℤ, (R ≤ e.1 ∨ e.1 < -R ∨ R ≤ e.2 ∨ e.2 < -R) → h e = 0)
    (hsuppV : ∀ e : ℤ × ℤ, (R < e.1 ∨ e.1 < -R ∨ R ≤ e.2 ∨ e.2 < -R) → v e = 0)
    (hRB : R ≤ B) (c : ℤ × ℤ) (hc : R ≤ c.1 ∨ c.1 < -R ∨ R ≤ c.2 ∨ c.2 < -R) :
    parity v B c = 0 := by
  have hsupH' : ∀ k y, B ≤ k → h (k, y) = 0 := fun k y hk => hsuppH (k, y) (Or.inl (by omega))
  have hdirect : ∀ d : ℤ × ℤ, (R ≤ d.1 ∨ R ≤ d.2 ∨ d.2 < -R) → parity v B d = 0 := by
    intro d hd
    unfold parity
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd := (Finset.mem_Ioc.mp hk).1
    rcases hd with h1 | h2 | h3
    · exact hsuppV (k, d.2) (Or.inl (by omega))
    · exact hsuppV (k, d.2) (Or.inr (Or.inr (Or.inl h2)))
    · exact hsuppV (k, d.2) (Or.inr (Or.inr (Or.inr h3)))
  rcases hc with h1 | h2 | h3 | h4
  · exact hdirect c (Or.inl h1)
  · by_cases hy : R ≤ c.2 ∨ c.2 < -R
    · exact hdirect c (Or.inr hy)
    · push Not at hy
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ R - c.2 by omega)
      have hup : ∀ m : ℕ, parity v B (c.1, c.2) = parity v B (c.1, c.2 + (m : ℤ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [ih]
          have hst := parity_step_up h v B (c.1, c.2 + (m : ℤ)) hbd (fun k hk => hsupH' k _ hk)
          have hh0 : h (c.1, c.2 + (m : ℤ) + 1) = 0 := hsuppH _ (Or.inr (Or.inl h2))
          rw [hh0] at hst
          have heq := zmod2_eq_of_add_eq_zero hst
          simpa [Nat.cast_add, Nat.cast_one, add_assoc] using heq
      rw [hup n]
      exact hdirect (c.1, c.2 + (n : ℤ)) (Or.inr (Or.inl (by dsimp; omega)))
  · exact hdirect c (Or.inr (Or.inl h3))
  · exact hdirect c (Or.inr (Or.inr h4))

def leZero (p : ℤ × ℤ) : ZMod 2 := if p.2 ≤ 0 then 1 else 0

lemma parity_step_right_half (B : ℤ) {p q : ℤ × ℤ} (hadj : GridAdj p q)
    (hp : 0 < p.1 ∧ p.1 ≤ B) (_hq : 0 < q.1 ∧ q.1 ≤ B) :
    parity (stepV p q) B (0, 0) = leZero p + leZero q := by
  unfold parity
  rcases hadj with rfl | rfl | rfl | rfl
  · rw [stepV_right]; simp [leZero, zmod2_add_self]
  · rw [stepV_left]; simp [leZero, zmod2_add_self]
  · rw [stepV_up]
    have hterm : ∀ k ∈ Finset.Ioc (0 : ℤ) B,
        (if (k, (0 : ℤ)) = p then (1 : ZMod 2) else 0) =
          if k = p.1 ∧ p.2 = 0 then 1 else 0 := by
      intro k _; rcases p with ⟨px, py⟩
      simp only [Prod.mk.injEq]; by_cases h : k = px ∧ py = 0 <;> simp [h]
      · intro h1 h2; exact h ⟨h1, h2.symm⟩
    rw [Finset.sum_congr rfl hterm]
    by_cases hp0 : p.2 = 0
    · simp only [hp0, and_true, Finset.sum_ite_eq', Finset.mem_Ioc, hp.1, hp.2, and_self, ite_true]
      unfold leZero; dsimp; rw [hp0]; decide
    · simp only [hp0, and_false, ite_false, Finset.sum_const_zero]
      unfold leZero; dsimp; by_cases hle : p.2 ≤ 0
      · have hle2 : p.2 + 1 ≤ 0 := by omega
        rw [ite_eq_left hle, ite_eq_left hle2, zmod2_add_self]
      · have hle2 : ¬ p.2 + 1 ≤ 0 := by omega
        rw [ite_eq_right hle, ite_eq_right hle2, add_zero]
  · rw [stepV_down]
    have hterm : ∀ k ∈ Finset.Ioc (0 : ℤ) B,
        (if (k, (0 : ℤ)) = (p.1, p.2 - 1) then (1 : ZMod 2) else 0) =
          if k = p.1 ∧ p.2 = 1 then 1 else 0 := by
      intro k _; simp only [Prod.mk.injEq]
      have hiff : (k = p.1 ∧ (0 : ℤ) = p.2 - 1) ↔ (k = p.1 ∧ p.2 = 1) := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hterm]
    by_cases hp1 : p.2 = 1
    · simp only [hp1, and_true, Finset.sum_ite_eq', Finset.mem_Ioc, hp.1, hp.2, and_self, ite_true]
      unfold leZero; dsimp; rw [hp1]; decide
    · simp only [hp1, and_false, ite_false, Finset.sum_const_zero]
      unfold leZero; dsimp; by_cases hle : p.2 ≤ 0
      · have hle2 : p.2 - 1 ≤ 0 := by omega
        rw [ite_eq_left hle, ite_eq_left hle2, zmod2_add_self]
      · have hle2 : ¬ p.2 - 1 ≤ 0 := by omega
        rw [ite_eq_right hle, ite_eq_right hle2, add_zero]

lemma parity_walk_right_half (B : ℤ) :
    ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []), IsGridWalk P →
      (∀ w ∈ P, 0 < w.1 ∧ w.1 ≤ B) →
      parity (walkV P) B (0, 0) = leZero (P.head hP) + leZero (P.getLast hP)
  | [], hP, _, _ => absurd rfl hP
  | [a], _, _, _ => by simp [parity, walkV, zmod2_add_self]
  | a :: b :: rest, _, ⟨hadj, hrest⟩, hpos => by
    have hadd : parity (stepV a b + walkV (b :: rest)) B (0, 0) =
        parity (stepV a b) B (0, 0) + parity (walkV (b :: rest)) B (0, 0) := by
      unfold parity; simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp only [walkV, hadd,
      parity_step_right_half B hadj (hpos a List.mem_cons_self)
        (hpos b (List.mem_cons_of_mem _ List.mem_cons_self)),
      parity_walk_right_half B (b :: rest) (List.cons_ne_nil _ _) hrest
        (fun w hw => hpos w (List.mem_cons_of_mem _ hw)),
      List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)]
    exact zmod2_cancel_mid _ _ _

lemma walk_append_isGridWalk : ∀ (P Q : List (ℤ × ℤ)) (hP : P ≠ []) (hQ : Q ≠ []),
    IsGridWalk P → IsGridWalk Q → P.getLast hP = Q.head hQ →
    IsGridWalk (P ++ Q.tail)
  | [], _, hP, _, _, _, _ => absurd rfl hP
  | [a], Q, _, hQ, _, hQw, hlink => by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons b bs =>
      simp only [List.getLast_singleton, List.head_cons] at hlink
      subst hlink; simpa using hQw
  | a :: b :: rest, Q, _, hQ, ⟨hadj, hrest⟩, hQw, hlink => by
    have h1 : (a :: b :: rest) ++ Q.tail = a :: ((b :: rest) ++ Q.tail) := rfl
    rw [h1]
    have hlink' : (b :: rest).getLast (List.cons_ne_nil _ _) = Q.head hQ := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlink
    have hrec := walk_append_isGridWalk (b :: rest) Q (List.cons_ne_nil _ _) hQ hrest hQw hlink'
    cases htail : (b :: rest) ++ Q.tail with
    | nil => simp at htail
    | cons c cs =>
      have hcb : c = b := by
        have := congrArg List.head? htail; simpa using this.symm
      subst hcb; exact ⟨hadj, htail ▸ hrec⟩

lemma walkH_append : ∀ (P Q : List (ℤ × ℤ)) (hP : P ≠ []) (hQ : Q ≠ []),
    P.getLast hP = Q.head hQ → walkH (P ++ Q.tail) = walkH P + walkH Q
  | [], _, hP, _, _ => absurd rfl hP
  | [a], Q, _, hQ, hlink => by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons b bs =>
      simp only [List.getLast_singleton, List.head_cons] at hlink
      subst hlink; simp [walkH]
  | a :: b :: rest, Q, _, hQ, hlink => by
    have hlink' : (b :: rest).getLast (List.cons_ne_nil _ _) = Q.head hQ := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlink
    have hrec := walkH_append (b :: rest) Q (List.cons_ne_nil _ _) hQ hlink'
    show walkH (a :: (b :: (rest ++ Q.tail))) = (stepH a b + walkH (b :: rest)) + walkH Q
    simp only [walkH]
    rw [show b :: (rest ++ Q.tail) = (b :: rest) ++ Q.tail from rfl, hrec, add_assoc]

lemma walkV_append : ∀ (P Q : List (ℤ × ℤ)) (hP : P ≠ []) (hQ : Q ≠ []),
    P.getLast hP = Q.head hQ → walkV (P ++ Q.tail) = walkV P + walkV Q
  | [], _, hP, _, _ => absurd rfl hP
  | [a], Q, _, hQ, hlink => by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons b bs =>
      simp only [List.getLast_singleton, List.head_cons] at hlink
      subst hlink; simp [walkV]
  | a :: b :: rest, Q, _, hQ, hlink => by
    have hlink' : (b :: rest).getLast (List.cons_ne_nil _ _) = Q.head hQ := by
      simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlink
    have hrec := walkV_append (b :: rest) Q (List.cons_ne_nil _ _) hQ hlink'
    show walkV (a :: (b :: (rest ++ Q.tail))) = (stepV a b + walkV (b :: rest)) + walkV Q
    simp only [walkV]
    rw [show b :: (rest ++ Q.tail) = (b :: rest) ++ Q.tail from rfl, hrec, add_assoc]

/-! ### Part 4: Discretization & Rectangle Crossing Lemma -/

lemma discretize_path_on_Icc {γ : ℝ → ℂ} (hγ : Continuous γ) {u v : ℝ} (huv : u ≤ v) :
    ∃ (P : List (ℤ × ℤ)) (hP : P ≠ []),
      IsGridWalk P ∧
      P.head hP = (⌊(γ u).re⌋, ⌊(γ u).im⌋) ∧
      P.getLast hP = (⌊(γ v).re⌋, ⌊(γ v).im⌋) ∧
      (∀ w ∈ P, ∃ t ∈ Set.Icc u v, dist (gridPt w) (γ t) < 3) := by
  have hunif : UniformContinuousOn γ (Set.Icc u v) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt ((v - u + 1) / δ)
  have hK1 : 1 ≤ K := by
    by_contra h0; have hK0 : K = 0 := by omega
    rw [hK0] at hK; simp at hK
    have : 0 < (v - u + 1) / δ := div_pos (by linarith) hδ_pos; linarith
  let pt (j : ℕ) : ℝ := u + (j : ℝ) * (v - u) / (K : ℝ)
  let q (j : ℕ) : ℤ × ℤ := (⌊(γ (pt j)).re⌋, ⌊(γ (pt j)).im⌋)
  have hpt_mem : ∀ j ≤ K, pt j ∈ Set.Icc u v := by
    intro j hj
    have h1 : 0 ≤ (j : ℝ) * (v - u) / (K : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
    have h2 : (j : ℝ) * (v - u) / (K : ℝ) ≤ v - u := by
      rw [div_le_iff₀ (by positivity)]
      have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
      nlinarith
    exact ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
  have hq_close : ∀ j < K, |(q (j + 1)).1 - (q j).1| ≤ 1 ∧ |(q (j + 1)).2 - (q j).2| ≤ 1 := by
    intro j hj
    have hd_t : dist (pt (j + 1)) (pt j) < δ := by
      rw [Real.dist_eq]
      have hdiff : pt (j + 1) - pt j = (v - u) / (K : ℝ) := by dsimp [pt]; push_cast; ring
      rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_lt_iff₀ (by positivity)]
      have hK' : v - u + 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
      linarith
    have hdist : dist (γ (pt (j + 1))) (γ (pt j)) < 1 / 2 :=
      hδ (pt (j + 1)) (hpt_mem (j + 1) (by omega)) (pt j) (hpt_mem j (by omega)) hd_t
    have hre : |(γ (pt (j + 1))).re - (γ (pt j)).re| < 1 / 2 :=
      (show |(γ (pt (j + 1))).re - (γ (pt j)).re| ≤ dist (γ (pt (j + 1))) (γ (pt j)) by
        simpa [Complex.sub_re, dist_eq_norm] using Complex.abs_re_le_norm (γ (pt (j + 1)) - γ (pt j))).trans_lt hdist
    have him : |(γ (pt (j + 1))).im - (γ (pt j)).im| < 1 / 2 :=
      (show |(γ (pt (j + 1))).im - (γ (pt j)).im| ≤ dist (γ (pt (j + 1))) (γ (pt j)) by
        simpa [Complex.sub_im, dist_eq_norm] using Complex.abs_im_le_norm (γ (pt (j + 1)) - γ (pt j))).trans_lt hdist
    have hfl : ∀ a b : ℝ, |a - b| < 1 / 2 → |⌊a⌋ - ⌊b⌋| ≤ 1 := by
      intro a b hab
      have := Int.floor_le a; have := Int.lt_floor_add_one a
      have := Int.floor_le b; have := Int.lt_floor_add_one b
      rw [abs_lt] at hab
      have h1 : ⌊a⌋ - ⌊b⌋ < 2 := by exact_mod_cast (show (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) < 2 by linarith)
      have h2 : -2 < ⌊a⌋ - ⌊b⌋ := by exact_mod_cast (show -2 < (⌊a⌋ : ℝ) - (⌊b⌋ : ℝ) by linarith)
      rw [abs_le]; omega
    exact ⟨hfl _ _ hre, hfl _ _ him⟩
  have hpt_ball : ∀ j ≤ K, ∀ w : ℤ × ℤ, |w.1 - (q j).1| ≤ 1 → |w.2 - (q j).2| ≤ 1 →
      gridPt w ∈ Metric.ball (γ (pt j)) 3 := by
    intro j _ w hw1 hw2
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |(gridPt w - γ (pt j)).re| ≤ 2 := by
      have := Int.floor_le (γ (pt j)).re; have := Int.lt_floor_add_one (γ (pt j)).re
      have hab := abs_le.mp hw1
      have h1 : -1 ≤ (w.1 : ℝ) - (⌊(γ (pt j)).re⌋ : ℝ) := by exact_mod_cast hab.1
      have h2 : (w.1 : ℝ) - (⌊(γ (pt j)).re⌋ : ℝ) ≤ 1 := by exact_mod_cast hab.2
      simp only [Complex.sub_re, gridPt, Complex.add_re, Complex.intCast_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [abs_le]; constructor <;> linarith
    have him : |(gridPt w - γ (pt j)).im| ≤ 2 := by
      have := Int.floor_le (γ (pt j)).im; have := Int.lt_floor_add_one (γ (pt j)).im
      have hab := abs_le.mp hw2
      have h1 : -1 ≤ (w.2 : ℝ) - (⌊(γ (pt j)).im⌋ : ℝ) := by exact_mod_cast hab.1
      have h2 : (w.2 : ℝ) - (⌊(γ (pt j)).im⌋ : ℝ) ≤ 1 := by exact_mod_cast hab.2
      simp only [Complex.sub_im, gridPt, Complex.add_im, Complex.intCast_im, Complex.mul_im,
        Complex.intCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [abs_le]; constructor <;> linarith
    have hsq : ‖gridPt w - γ (pt j)‖ ^ 2 < 3 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (gridPt w - γ (pt j)).re ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (gridPt w - γ (pt j)).re]
      have h2 : (gridPt w - γ (pt j)).im ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (gridPt w - γ (pt j)).im]
      nlinarith
    nlinarith [norm_nonneg (gridPt w - γ (pt j))]
  have happ : ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []) (w : ℤ × ℤ) (t : ℝ), t ∈ Set.Icc u v →
      IsGridWalk P → GridAdj (P.getLast hP) w → gridPt w ∈ Metric.ball (γ t) 3 →
      (∀ z ∈ P, ∃ s ∈ Set.Icc u v, dist (gridPt z) (γ s) < 3) →
      ∃ (P' : List (ℤ × ℤ)) (hP' : P' ≠ []),
        IsGridWalk P' ∧ P'.head hP' = P.head hP ∧ P'.getLast hP' = w ∧
        (∀ z ∈ P', ∃ s ∈ Set.Icc u v, dist (gridPt z) (γ s) < 3) := by
    intro P hP w t ht hPw hadj hw_b hPv
    let Q := [P.getLast hP, w]
    refine ⟨P ++ Q.tail, List.append_ne_nil_of_left_ne_nil hP _,
      walk_append_isGridWalk P Q hP (List.cons_ne_nil _ _) hPw ⟨hadj, trivial⟩ rfl,
      List.head_append_of_ne_nil hP, by simp [Q], ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hzP | hzQ
    · exact hPv z hzP
    · simp only [Q, List.tail_cons, List.mem_singleton] at hzQ
      subst hzQ; exact ⟨t, ht, hw_b⟩
  have hbuild : ∀ k ≤ K, ∃ (P : List (ℤ × ℤ)) (hP : P ≠ []),
      IsGridWalk P ∧ P.head hP = q 0 ∧ P.getLast hP = q k ∧
      (∀ z ∈ P, ∃ s ∈ Set.Icc u v, dist (gridPt z) (γ s) < 3) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[q 0], List.cons_ne_nil _ _, trivial, rfl, rfl, ?_⟩
      intro z hz; simp only [List.mem_singleton] at hz; subst hz
      exact ⟨pt 0, hpt_mem 0 (by omega), hpt_ball 0 (by omega) (q 0) (by simp) (by simp)⟩
    | succ k ih =>
      obtain ⟨P, hP, hPw, hPh, hPl, hPv⟩ := ih (by omega)
      have hcl := hq_close k (by omega)
      have hdx : (q (k + 1)).1 = (q k).1 ∨ (q (k + 1)).1 = (q k).1 + 1 ∨
          (q (k + 1)).1 = (q k).1 - 1 := by have := abs_le.mp hcl.1; omega
      have hdy : (q (k + 1)).2 = (q k).2 ∨ (q (k + 1)).2 = (q k).2 + 1 ∨
          (q (k + 1)).2 = (q k).2 - 1 := by have := abs_le.mp hcl.2; omega
      by_cases heq : q (k + 1) = q k
      · exact ⟨P, hP, hPw, hPh, hPl.trans heq.symm, hPv⟩
      · by_cases haxis : (q (k + 1)).1 = (q k).1 ∨ (q (k + 1)).2 = (q k).2
        · have hadj : GridAdj (P.getLast hP) (q (k + 1)) := by
            rw [hPl]; unfold GridAdj
            rcases haxis with hx | hy
            · rcases hdy with h | h | h
              · exact absurd (Prod.ext hx h) heq
              · exact Or.inr (Or.inr (Or.inl (Prod.ext hx h)))
              · exact Or.inr (Or.inr (Or.inr (Prod.ext hx h)))
            · rcases hdx with h | h | h
              · exact absurd (Prod.ext h hy) heq
              · exact Or.inl (Prod.ext h hy)
              · exact Or.inr (Or.inl (Prod.ext h hy))
          obtain ⟨P', hP', h1, h2, h3, h4⟩ := happ P hP (q (k + 1)) (pt k) (hpt_mem k (by omega))
            hPw hadj (hpt_ball k (by omega) _ hcl.1 hcl.2) hPv
          exact ⟨P', hP', h1, h2.trans hPh, h3, h4⟩
        · push Not at haxis
          let mid : ℤ × ℤ := ((q (k + 1)).1, (q k).2)
          have hadj1 : GridAdj (P.getLast hP) mid := by
            rw [hPl]; unfold GridAdj
            rcases hdx with h | h | h
            · exact absurd h haxis.1
            · exact Or.inl (Prod.ext h rfl)
            · exact Or.inr (Or.inl (Prod.ext h rfl))
          obtain ⟨P1, hP1, h1w, h1h, h1l, h1v⟩ := happ P hP mid (pt k) (hpt_mem k (by omega))
            hPw hadj1 (hpt_ball k (by omega) mid hcl.1 (by simp [mid])) hPv
          have hadj2 : GridAdj (P1.getLast hP1) (q (k + 1)) := by
            rw [h1l]; unfold GridAdj
            rcases hdy with h | h | h
            · exact absurd h haxis.2
            · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
            · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h)))
          obtain ⟨P2, hP2, h2w, h2h, h2l, h2v⟩ := happ P1 hP1 (q (k + 1)) (pt k) (hpt_mem k (by omega))
            h1w hadj2 (hpt_ball k (by omega) _ hcl.1 hcl.2) h1v
          exact ⟨P2, hP2, h2w, h2h.trans (h1h.trans hPh), h2l, h2v⟩
  obtain ⟨P, hP, hPw, hPh, hPl, hPv⟩ := hbuild K le_rfl
  have hpt0 : pt 0 = u := by simp [pt]
  have hptK : pt K = v := by
    dsimp [pt]; rw [mul_div_cancel_left₀ _ (by positivity : (K : ℝ) ≠ 0)]; ring
  exact ⟨P, hP, hPw, hPh.trans (by simp [q, hpt0]), hPl.trans (by simp [q, hptK]), hPv⟩

/-- Recursive horizontal / vertical grid line walks (ultra-clean induction!). -/
def hLineFrom (dir x₀ y : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(x₀, y)]
  | n + 1 => (x₀, y) :: hLineFrom dir (x₀ + dir) y n

def vLineFrom (dir x y₀ : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(x, y₀)]
  | n + 1 => (x, y₀) :: vLineFrom dir x (y₀ + dir) n

lemma hLineFrom_ne_nil (dir x₀ y : ℤ) (n : ℕ) : hLineFrom dir x₀ y n ≠ [] := by
  cases n <;> simp [hLineFrom]

lemma vLineFrom_ne_nil (dir x y₀ : ℤ) (n : ℕ) : vLineFrom dir x y₀ n ≠ [] := by
  cases n <;> simp [vLineFrom]

lemma hLineFrom_head (dir x₀ y : ℤ) (n : ℕ) :
    (hLineFrom dir x₀ y n).head (hLineFrom_ne_nil dir x₀ y n) = (x₀, y) := by
  cases n <;> simp [hLineFrom]

lemma vLineFrom_head (dir x y₀ : ℤ) (n : ℕ) :
    (vLineFrom dir x y₀ n).head (vLineFrom_ne_nil dir x y₀ n) = (x, y₀) := by
  cases n <;> simp [vLineFrom]

lemma hLineFrom_last (dir x₀ y : ℤ) (n : ℕ) :
    (hLineFrom dir x₀ y n).getLast (hLineFrom_ne_nil dir x₀ y n) = (x₀ + dir * (n : ℤ), y) := by
  induction n generalizing x₀ with
  | zero => simp [hLineFrom]
  | succ n ih =>
    simp only [hLineFrom, List.getLast_cons (hLineFrom_ne_nil dir (x₀ + dir) y n), ih]
    ext <;> simp; ring

lemma vLineFrom_last (dir x y₀ : ℤ) (n : ℕ) :
    (vLineFrom dir x y₀ n).getLast (vLineFrom_ne_nil dir x y₀ n) = (x, y₀ + dir * (n : ℤ)) := by
  induction n generalizing y₀ with
  | zero => simp [vLineFrom]
  | succ n ih =>
    simp only [vLineFrom, List.getLast_cons (vLineFrom_ne_nil dir x (y₀ + dir) n), ih]
    ext <;> simp; ring

lemma hLineFrom_walk (dir : ℤ) (hdir : dir = 1 ∨ dir = -1) (x₀ y : ℤ) (n : ℕ) :
    IsGridWalk (hLineFrom dir x₀ y n) := by
  induction n generalizing x₀ with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero =>
      simp only [hLineFrom, IsGridWalk]
      refine ⟨?_, trivial⟩
      rcases hdir with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by ext <;> simp [sub_eq_add_neg]))
    | succ m =>
      simp only [hLineFrom, IsGridWalk]
      refine ⟨?_, ih (x₀ + dir)⟩
      rcases hdir with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by ext <;> simp [sub_eq_add_neg]))

lemma vLineFrom_walk (dir : ℤ) (hdir : dir = 1 ∨ dir = -1) (x y₀ : ℤ) (n : ℕ) :
    IsGridWalk (vLineFrom dir x y₀ n) := by
  induction n generalizing y₀ with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero =>
      simp only [vLineFrom, IsGridWalk]
      refine ⟨?_, trivial⟩
      rcases hdir with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [sub_eq_add_neg])))
    | succ m =>
      simp only [vLineFrom, IsGridWalk]
      refine ⟨?_, ih (y₀ + dir)⟩
      rcases hdir with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by ext <;> simp [sub_eq_add_neg])))

lemma hLineFrom_mem (dir x₀ y : ℤ) (n : ℕ) :
    ∀ w ∈ hLineFrom dir x₀ y n, w.2 = y ∧ ∃ k ≤ n, w.1 = x₀ + dir * (k : ℤ) := by
  induction n generalizing x₀ with
  | zero =>
    intro w hw; simp only [hLineFrom, List.mem_singleton] at hw; subst hw
    exact ⟨rfl, 0, le_rfl, by simp⟩
  | succ n ih =>
    intro w hw; simp only [hLineFrom, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨rfl, 0, Nat.zero_le _, by simp⟩
    · obtain ⟨hy, k, hk, hx⟩ := ih (x₀ + dir) w hw'
      exact ⟨hy, k + 1, Nat.succ_le_succ hk, by rw [hx]; push_cast; ring⟩

lemma vLineFrom_mem (dir x y₀ : ℤ) (n : ℕ) :
    ∀ w ∈ vLineFrom dir x y₀ n, w.1 = x ∧ ∃ k ≤ n, w.2 = y₀ + dir * (k : ℤ) := by
  induction n generalizing y₀ with
  | zero =>
    intro w hw; simp only [vLineFrom, List.mem_singleton] at hw; subst hw
    exact ⟨rfl, 0, le_rfl, by simp⟩
  | succ n ih =>
    intro w hw; simp only [vLineFrom, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨rfl, 0, Nat.zero_le _, by simp⟩
    · obtain ⟨hx, k, hk, hy⟩ := ih (y₀ + dir) w hw'
      exact ⟨hx, k + 1, Nat.succ_le_succ hk, by rw [hy]; push_cast; ring⟩

lemma walkV_vLineFrom_up (x y₀ : ℤ) (n : ℕ) (k y : ℤ) :
    walkV (vLineFrom 1 x y₀ n) (k, y) = if k = x ∧ y₀ ≤ y ∧ y < y₀ + (n : ℤ) then 1 else 0 := by
  induction n generalizing y₀ with
  | zero => simp [vLineFrom, walkV]
  | succ n ih =>
    cases htail : vLineFrom 1 x (y₀ + 1) n with
    | nil => exact absurd htail (vLineFrom_ne_nil 1 x (y₀ + 1) n)
    | cons b bs =>
      have hb : b = (x, y₀ + 1) := by
        have := vLineFrom_head 1 x (y₀ + 1) n; simp only [htail, List.head_cons] at this; exact this
      subst hb
      rw [vLineFrom, htail]
      simp only [walkV, Pi.add_apply]
      rw [show stepV (x, y₀) (x, y₀ + 1) (k, y) = if (k, y) = (x, y₀) then 1 else 0 from congrFun (stepV_up (x, y₀)) (k, y)]
      rw [← htail, ih (y₀ + 1)]
      by_cases hkx : k = x
      · by_cases hy0 : y = y₀
        · have h1 : ¬ (y₀ + 1 ≤ y ∧ y < y₀ + 1 + (n : ℤ)) := by omega
          have h2 : y₀ ≤ y ∧ y < y₀ + ((n : ℤ) + 1) := by omega
          push_cast
          simp [hkx, hy0, h1, h2]
        · have hiff : (y₀ + 1 ≤ y ∧ y < y₀ + 1 + (n : ℤ)) ↔
              (y₀ ≤ y ∧ y < y₀ + ((n : ℤ) + 1)) := by omega
          push_cast
          simp [hkx, hy0, hiff]
      · simp [hkx]

def hLineWalk (x₁ x₂ y : ℤ) : List (ℤ × ℤ) :=
  if x₁ ≤ x₂ then hLineFrom 1 x₁ y (x₂ - x₁).toNat else hLineFrom (-1) x₁ y (x₁ - x₂).toNat

def vLineWalk (x y₁ y₂ : ℤ) : List (ℤ × ℤ) :=
  if y₁ ≤ y₂ then vLineFrom 1 x y₁ (y₂ - y₁).toNat else vLineFrom (-1) x y₁ (y₁ - y₂).toNat

lemma hLineWalk_spec (x₁ x₂ y : ℤ) :
    ∃ hne : hLineWalk x₁ x₂ y ≠ [],
      IsGridWalk (hLineWalk x₁ x₂ y) ∧
      (hLineWalk x₁ x₂ y).head hne = (x₁, y) ∧
      (hLineWalk x₁ x₂ y).getLast hne = (x₂, y) ∧
      (∀ w ∈ hLineWalk x₁ x₂ y, w.2 = y ∧ min x₁ x₂ ≤ w.1 ∧ w.1 ≤ max x₁ x₂) := by
  unfold hLineWalk
  by_cases hle : x₁ ≤ x₂
  · rw [ite_eq_left hle]
    refine ⟨hLineFrom_ne_nil _ _ _ _, hLineFrom_walk 1 (Or.inl rfl) _ _ _,
      hLineFrom_head _ _ _ _, ?_, ?_⟩
    · rw [hLineFrom_last]; exact Prod.ext (by dsimp; omega) rfl
    · intro w hw; obtain ⟨hy, k, hk, hx⟩ := hLineFrom_mem _ _ _ _ w hw
      exact ⟨hy, by rw [min_eq_left hle]; omega, by rw [max_eq_right hle]; omega⟩
  · rw [ite_eq_right hle]
    refine ⟨hLineFrom_ne_nil _ _ _ _, hLineFrom_walk (-1) (Or.inr rfl) _ _ _,
      hLineFrom_head _ _ _ _, ?_, ?_⟩
    · rw [hLineFrom_last]; exact Prod.ext (by dsimp; omega) rfl
    · intro w hw; obtain ⟨hy, k, hk, hx⟩ := hLineFrom_mem _ _ _ _ w hw
      exact ⟨hy, by rw [min_eq_right (by omega)]; omega, by rw [max_eq_left (by omega)]; omega⟩

lemma vLineWalk_spec (x y₁ y₂ : ℤ) :
    ∃ hne : vLineWalk x y₁ y₂ ≠ [],
      IsGridWalk (vLineWalk x y₁ y₂) ∧
      (vLineWalk x y₁ y₂).head hne = (x, y₁) ∧
      (vLineWalk x y₁ y₂).getLast hne = (x, y₂) ∧
      (∀ w ∈ vLineWalk x y₁ y₂, w.1 = x ∧ min y₁ y₂ ≤ w.2 ∧ w.2 ≤ max y₁ y₂) := by
  unfold vLineWalk
  by_cases hle : y₁ ≤ y₂
  · rw [ite_eq_left hle]
    refine ⟨vLineFrom_ne_nil _ _ _ _, vLineFrom_walk 1 (Or.inl rfl) _ _ _,
      vLineFrom_head _ _ _ _, ?_, ?_⟩
    · rw [vLineFrom_last]; exact Prod.ext rfl (by dsimp; omega)
    · intro w hw; obtain ⟨hx, k, hk, hy⟩ := vLineFrom_mem _ _ _ _ w hw
      exact ⟨hx, by rw [min_eq_left hle]; omega, by rw [max_eq_right hle]; omega⟩
  · rw [ite_eq_right hle]
    refine ⟨vLineFrom_ne_nil _ _ _ _, vLineFrom_walk (-1) (Or.inr rfl) _ _ _,
      vLineFrom_head _ _ _ _, ?_, ?_⟩
    · rw [vLineFrom_last]; exact Prod.ext rfl (by dsimp; omega)
    · intro w hw; obtain ⟨hx, k, hk, hy⟩ := vLineFrom_mem _ _ _ _ w hw
      exact ⟨hx, by rw [min_eq_right (by omega)]; omega, by rw [max_eq_left (by omega)]; omega⟩

def walkSet : List (ℤ × ℤ) → Set ℂ
  | [] => ∅
  | [a] => {gridPt a}
  | a :: b :: rest => stepSeg a b ∪ walkSet (b :: rest)

lemma isConnected_walkSet : ∀ (P : List (ℤ × ℤ)), P ≠ [] → IsConnected (walkSet P)
  | [], hP => absurd rfl hP
  | [a], _ => isConnected_singleton
  | a :: b :: rest, _ => by
    have hrec := isConnected_walkSet (b :: rest) (List.cons_ne_nil _ _)
    have hb_in : gridPt b ∈ walkSet (b :: rest) := by
      cases rest with
      | nil => exact Set.mem_singleton _
      | cons c cs => exact Or.inl (left_mem_segment ℝ _ _)
    exact IsConnected.union ⟨gridPt b, right_mem_segment ℝ _ _, hb_in⟩
      ((convex_segment _ _).isConnected ⟨gridPt a, left_mem_segment ℝ _ _⟩) hrec

lemma head_mem_walkSet : ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []), gridPt (P.head hP) ∈ walkSet P
  | [], hP => absurd rfl hP
  | [_], _ => Set.mem_singleton _
  | _ :: _ :: _, _ => Or.inl (left_mem_segment ℝ _ _)

lemma getLast_mem_walkSet : ∀ (P : List (ℤ × ℤ)) (hP : P ≠ []), gridPt (P.getLast hP) ∈ walkSet P
  | [], hP => absurd rfl hP
  | [a], _ => Set.mem_singleton _
  | a :: b :: rest, _ => by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact Or.inr (getLast_mem_walkSet (b :: rest) (List.cons_ne_nil _ _))

/-- Two grid unit segments that intersect must share an integer endpoint. -/
lemma grid_seg_hit_hSeg {a b e : ℤ × ℤ} (hab : GridAdj a b)
    (hne : (stepSeg a b ∩ hSeg e).Nonempty) :
    a = e ∨ a = (e.1 + 1, e.2) ∨ b = e ∨ b = (e.1 + 1, e.2) := by
  rcases hne with ⟨z, hz1, ⟨he1, he2, he3⟩⟩
  rcases hab with rfl | rfl | rfl | rfl
  · rw [stepSeg_eq_hSeg_right] at hz1
    rcases hz1 with ⟨ha1, ha2, ha3⟩
    have hy : a.2 = e.2 := by exact_mod_cast (ha3.symm.trans he3)
    have h1 : a.1 ≤ e.1 + 1 := by exact_mod_cast (ha1.trans he2)
    have h2 : e.1 ≤ a.1 + 1 := by exact_mod_cast (he1.trans ha2)
    rcases (show a.1 = e.1 ∨ a.1 = e.1 + 1 ∨ a.1 + 1 = e.1 by omega) with h | h | h
    · exact Or.inl (Prod.ext h hy)
    · exact Or.inr (Or.inl (Prod.ext h hy))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h hy)))
  · rw [stepSeg_symm] at hz1
    have h0 := stepSeg_eq_hSeg_right (a.1 - 1, a.2)
    have hp : ((a.1 - 1, a.2).1 + 1, (a.1 - 1, a.2).2) = a := by ext <;> simp
    rw [hp] at h0; rw [h0] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    dsimp only at ha1 ha2 ha3
    have hy : a.2 = e.2 := by exact_mod_cast (ha3.symm.trans he3)
    have h1 : a.1 - 1 ≤ e.1 + 1 := by exact_mod_cast (ha1.trans he2)
    have h2 : e.1 ≤ a.1 := by exact_mod_cast (show (e.1 : ℝ) ≤ (a.1 : ℝ) by push_cast at ha2; linarith)
    rcases (show a.1 = e.1 ∨ a.1 = e.1 + 1 ∨ a.1 - 1 = e.1 + 1 by omega) with h | h | h
    · exact Or.inl (Prod.ext h hy)
    · exact Or.inr (Or.inl (Prod.ext h hy))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h hy)))
  · rw [stepSeg_eq_vSeg_up] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    have hx1 : e.1 ≤ a.1 := by exact_mod_cast (he1.trans_eq ha1)
    have hx2 : a.1 ≤ e.1 + 1 := by exact_mod_cast (ha1.symm.trans_le he2)
    have hy1 : a.2 ≤ e.2 := by exact_mod_cast (ha2.trans_eq he3)
    have hy2 : e.2 ≤ a.2 + 1 := by exact_mod_cast (he3.symm.trans_le ha3)
    rcases (show a.1 = e.1 ∨ a.1 = e.1 + 1 by omega) with hx | hx <;>
      rcases (show a.2 = e.2 ∨ a.2 + 1 = e.2 by omega) with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
  · rw [stepSeg_symm] at hz1
    have h0 := stepSeg_eq_vSeg_up (a.1, a.2 - 1)
    have hp : ((a.1, a.2 - 1).1, (a.1, a.2 - 1).2 + 1) = a := by ext <;> simp
    rw [hp] at h0; rw [h0] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    dsimp only at ha1 ha2 ha3
    have hx1 : e.1 ≤ a.1 := by exact_mod_cast (he1.trans_eq ha1)
    have hx2 : a.1 ≤ e.1 + 1 := by exact_mod_cast (ha1.symm.trans_le he2)
    have hy1 : a.2 - 1 ≤ e.2 := by exact_mod_cast (ha2.trans_eq he3)
    have hy2 : e.2 ≤ a.2 := by exact_mod_cast (show (e.2 : ℝ) ≤ (a.2 : ℝ) by push_cast at ha3; linarith)
    rcases (show a.1 = e.1 ∨ a.1 = e.1 + 1 by omega) with hx | hx <;>
      rcases (show a.2 = e.2 ∨ a.2 - 1 = e.2 by omega) with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))

lemma grid_seg_hit_vSeg {a b e : ℤ × ℤ} (hab : GridAdj a b)
    (hne : (stepSeg a b ∩ vSeg e).Nonempty) :
    a = e ∨ a = (e.1, e.2 + 1) ∨ b = e ∨ b = (e.1, e.2 + 1) := by
  rcases hne with ⟨z, hz1, ⟨he1, he2, he3⟩⟩
  rcases hab with rfl | rfl | rfl | rfl
  · rw [stepSeg_eq_hSeg_right] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    have hx1 : a.1 ≤ e.1 := by exact_mod_cast (ha1.trans_eq he1)
    have hx2 : e.1 ≤ a.1 + 1 := by exact_mod_cast (he1.symm.trans_le ha2)
    have hy1 : e.2 ≤ a.2 := by exact_mod_cast (he2.trans_eq ha3)
    have hy2 : a.2 ≤ e.2 + 1 := by exact_mod_cast (ha3.symm.trans_le he3)
    rcases (show a.1 = e.1 ∨ a.1 + 1 = e.1 by omega) with hx | hx <;>
      rcases (show a.2 = e.2 ∨ a.2 = e.2 + 1 by omega) with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
  · rw [stepSeg_symm] at hz1
    have h0 := stepSeg_eq_hSeg_right (a.1 - 1, a.2)
    have hp : ((a.1 - 1, a.2).1 + 1, (a.1 - 1, a.2).2) = a := by ext <;> simp
    rw [hp] at h0; rw [h0] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    dsimp only at ha1 ha2 ha3
    have hx1 : a.1 - 1 ≤ e.1 := by exact_mod_cast (ha1.trans_eq he1)
    have hx2 : e.1 ≤ a.1 := by exact_mod_cast (show (e.1 : ℝ) ≤ (a.1 : ℝ) by push_cast at ha2; linarith)
    have hy1 : e.2 ≤ a.2 := by exact_mod_cast (he2.trans_eq ha3)
    have hy2 : a.2 ≤ e.2 + 1 := by exact_mod_cast (ha3.symm.trans_le he3)
    rcases (show a.1 = e.1 ∨ a.1 - 1 = e.1 by omega) with hx | hx <;>
      rcases (show a.2 = e.2 ∨ a.2 = e.2 + 1 by omega) with hy | hy
    · exact Or.inl (Prod.ext hx hy)
    · exact Or.inr (Or.inl (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx hy)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx hy)))
  · rw [stepSeg_eq_vSeg_up] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    have hx : a.1 = e.1 := by exact_mod_cast (ha1.symm.trans he1)
    have h1 : a.2 ≤ e.2 + 1 := by exact_mod_cast (ha2.trans he3)
    have h2 : e.2 ≤ a.2 + 1 := by exact_mod_cast (he2.trans ha3)
    rcases (show a.2 = e.2 ∨ a.2 = e.2 + 1 ∨ a.2 + 1 = e.2 by omega) with h | h | h
    · exact Or.inl (Prod.ext hx h)
    · exact Or.inr (Or.inl (Prod.ext hx h))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext hx h)))
  · rw [stepSeg_symm] at hz1
    have h0 := stepSeg_eq_vSeg_up (a.1, a.2 - 1)
    have hp : ((a.1, a.2 - 1).1, (a.1, a.2 - 1).2 + 1) = a := by ext <;> simp
    rw [hp] at h0; rw [h0] at hz1; rcases hz1 with ⟨ha1, ha2, ha3⟩
    dsimp only at ha1 ha2 ha3
    have hx : a.1 = e.1 := by exact_mod_cast (ha1.symm.trans he1)
    have h1 : a.2 - 1 ≤ e.2 + 1 := by exact_mod_cast (ha2.trans he3)
    have h2 : e.2 ≤ a.2 := by exact_mod_cast (show (e.2 : ℝ) ≤ (a.2 : ℝ) by push_cast at ha3; linarith)
    rcases (show a.2 = e.2 ∨ a.2 = e.2 + 1 ∨ a.2 - 1 = e.2 + 1 by omega) with h | h | h
    · exact Or.inl (Prod.ext hx h)
    · exact Or.inr (Or.inl (Prod.ext hx h))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext hx h)))

lemma walkSet_disjoint_hSeg {R : List (ℤ × ℤ)} (hRw : IsGridWalk R) {e : ℤ × ℤ}
    (h1 : e ∉ R) (h2 : (e.1 + 1, e.2) ∉ R) : Disjoint (walkSet R) (hSeg e) := by
  induction R with
  | nil => simp [walkSet]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [walkSet, Set.mem_singleton_iff] at hz1; subst hz1
      rcases hz2 with ⟨ha, hb, hc⟩
      simp only [gridPt, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add] at ha hb hc
      have hx1 : e.1 ≤ x.1 := by exact_mod_cast ha
      have hx2 : x.1 ≤ e.1 + 1 := by exact_mod_cast hb
      have hy : x.2 = e.2 := by exact_mod_cast hc
      rcases (show x.1 = e.1 ∨ x.1 = e.1 + 1 by omega) with h | h
      · have hxeq : x = e := Prod.ext h hy
        exact h1 (hxeq ▸ List.mem_cons_self)
      · have hxeq : x = (e.1 + 1, e.2) := Prod.ext h hy
        exact h2 (hxeq ▸ List.mem_cons_self)
    | cons y ys =>
      refine Set.disjoint_union_left.mpr ⟨?_, ih hRw.2 (fun h => h1 (List.mem_cons_of_mem _ h))
        (fun h => h2 (List.mem_cons_of_mem _ h))⟩
      rw [Set.disjoint_left]; intro z hz1 hz2
      rcases grid_seg_hit_hSeg hRw.1 ⟨z, hz1, hz2⟩ with rfl | rfl | rfl | rfl
      · exact h1 List.mem_cons_self
      · exact h2 List.mem_cons_self
      · exact h1 (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact h2 (List.mem_cons_of_mem _ List.mem_cons_self)

lemma walkSet_disjoint_vSeg {R : List (ℤ × ℤ)} (hRw : IsGridWalk R) {e : ℤ × ℤ}
    (h1 : e ∉ R) (h2 : (e.1, e.2 + 1) ∉ R) : Disjoint (walkSet R) (vSeg e) := by
  induction R with
  | nil => simp [walkSet]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [walkSet, Set.mem_singleton_iff] at hz1; subst hz1
      rcases hz2 with ⟨ha, hb, hc⟩
      simp only [gridPt, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add] at ha hb hc
      have hx : x.1 = e.1 := by exact_mod_cast ha
      have hy1 : e.2 ≤ x.2 := by exact_mod_cast hb
      have hy2 : x.2 ≤ e.2 + 1 := by exact_mod_cast hc
      rcases (show x.2 = e.2 ∨ x.2 = e.2 + 1 by omega) with h | h
      · have hxeq : x = e := Prod.ext hx h
        exact h1 (hxeq ▸ List.mem_cons_self)
      · have hxeq : x = (e.1, e.2 + 1) := Prod.ext hx h
        exact h2 (hxeq ▸ List.mem_cons_self)
    | cons y ys =>
      refine Set.disjoint_union_left.mpr ⟨?_, ih hRw.2 (fun h => h1 (List.mem_cons_of_mem _ h))
        (fun h => h2 (List.mem_cons_of_mem _ h))⟩
      rw [Set.disjoint_left]; intro z hz1 hz2
      rcases grid_seg_hit_vSeg hRw.1 ⟨z, hz1, hz2⟩ with rfl | rfl | rfl | rfl
      · exact h1 List.mem_cons_self
      · exact h2 List.mem_cons_self
      · exact h1 (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact h2 (List.mem_cons_of_mem _ List.mem_cons_self)

lemma grid_rect_cross {L : ℕ} (hL : 10 ≤ L)
    {P₁ P₅ : List (ℤ × ℤ)} (hP₁ : P₁ ≠ []) (hP₅ : P₅ ≠ [])
    (hw₁ : IsGridWalk P₁) (hw₅ : IsGridWalk P₅)
    (h₁_box : ∀ w ∈ P₁, -(10 * (L : ℤ)) ≤ w.1 ∧ w.1 ≤ -(L : ℤ) ∧
      -(L : ℤ) ≤ w.2 ∧ w.2 ≤ (L : ℤ))
    (h₁_head : -(3 * (L : ℤ)) ≤ (P₁.head hP₁).1)
    (h₁_last : (P₁.getLast hP₁).1 ≤ -(7 * (L : ℤ)))
    (h₅_box : ∀ w ∈ P₅, -(6 * (L : ℤ)) ≤ w.1 ∧ w.1 ≤ -(4 * (L : ℤ)) ∧
      -(4 * (L : ℤ)) ≤ w.2 ∧ w.2 ≤ 10 * (L : ℤ))
    (h₅_head : 6 * (L : ℤ) ≤ (P₅.head hP₅).2)
    (h₅_last : (P₅.getLast hP₅).2 ≤ -(2 * (L : ℤ))) :
    ∃ v₀ : ℤ × ℤ, v₀ ∈ P₁ ∧ v₀ ∈ P₅ := by
  by_contra hdisj
  push Not at hdisj
  set pH := P₁.head hP₁
  set pL := P₁.getLast hP₁
  set xL : ℤ := -(11 * (L : ℤ))
  set yB : ℤ := -(11 * (L : ℤ))
  set xR : ℤ := -(2 * (L : ℤ))
  let A1 := hLineWalk pL.1 xL pL.2
  let A2 := vLineWalk xL pL.2 yB
  let A3 := hLineWalk xL xR yB
  let A4 := vLineWalk xR yB pH.2
  let A5 := hLineWalk xR pH.1 pH.2
  obtain ⟨hA1, hA1w, hA1h, hA1l, hA1m⟩ := hLineWalk_spec pL.1 xL pL.2
  obtain ⟨hA2, hA2w, hA2h, hA2l, hA2m⟩ := vLineWalk_spec xL pL.2 yB
  obtain ⟨hA3, hA3w, hA3h, hA3l, hA3m⟩ := hLineWalk_spec xL xR yB
  obtain ⟨hA4, hA4w, hA4h, hA4l, hA4m⟩ := vLineWalk_spec xR yB pH.2
  obtain ⟨hA5, hA5w, hA5h, hA5l, hA5m⟩ := hLineWalk_spec xR pH.1 pH.2
  let hE : ℤ × ℤ → ZMod 2 := walkH P₁ + walkH A1 + walkH A2 + walkH A3 + walkH A4 + walkH A5
  let vE : ℤ × ℤ → ZMod 2 := walkV P₁ + walkV A1 + walkV A2 + walkV A3 + walkV A4 + walkV A5
  set B : ℤ := 12 * (L : ℤ)
  have hpL := h₁_box pL (List.getLast_mem hP₁)
  have hpH := h₁_box pH (List.head_mem hP₁)
  have hE_bdry : ∀ p, bdry hE vE p = 0 := by
    intro p; dsimp only [hE, vE]
    rw [bdry_add, bdry_add, bdry_add, bdry_add, bdry_add,
      bdry_walk P₁ hP₁ hw₁, bdry_walk A1 hA1 hA1w, bdry_walk A2 hA2 hA2w,
      bdry_walk A3 hA3 hA3w, bdry_walk A4 hA4 hA4w, bdry_walk A5 hA5 hA5w,
      hA1h, hA1l, hA2h, hA2l, hA3h, hA3l, hA4h, hA4l, hA5h, hA5l]
    set a := (if p = pH then (1 : ZMod 2) else 0)
    set b := (if p = pL then (1 : ZMod 2) else 0)
    set c := (if p = (xL, pL.2) then (1 : ZMod 2) else 0)
    set d := (if p = (xL, yB) then (1 : ZMod 2) else 0)
    set e := (if p = (xR, yB) then (1 : ZMod 2) else 0)
    set f := (if p = (xR, pH.2) then (1 : ZMod 2) else 0)
    have hring : a + b + (b + c) + (c + d) + (d + e) + (e + f) + (f + a) =
        (a + a) + (b + b) + (c + c) + (d + d) + (e + e) + (f + f) := by ring
    rw [hring, zmod2_add_self a, zmod2_add_self b, zmod2_add_self c,
      zmod2_add_self d, zmod2_add_self e, zmod2_add_self f]; simp
  have hE_suppH : ∀ k y, B ≤ k → hE (k, y) = 0 := by
    intro k y hk
    have h0 : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, w.1 < B) → walkH Q (k, y) = 0 := fun Q hQ => by
      by_contra hne; have := hQ _ (walkH_ne_zero_mem hne).1; dsimp at this; omega
    dsimp only [hE, Pi.add_apply]
    rw [h0 P₁ (fun w hw => by have := h₁_box w hw; omega),
      h0 A1 (fun w hw => by have := hA1m w hw; omega),
      h0 A2 (fun w hw => by have := hA2m w hw; omega),
      h0 A3 (fun w hw => by have := hA3m w hw; omega),
      h0 A4 (fun w hw => by have := hA4m w hw; omega),
      h0 A5 (fun w hw => by have := hA5m w hw; omega)]; simp
  have hE_suppV : ∀ k y, B < k → vE (k, y) = 0 := by
    intro k y hk
    have h0 : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, w.1 ≤ B) → walkV Q (k, y) = 0 := fun Q hQ => by
      by_contra hne; have := hQ _ (walkV_ne_zero_mem hne).1; dsimp at this; omega
    dsimp only [vE, Pi.add_apply]
    rw [h0 P₁ (fun w hw => by have := h₁_box w hw; omega),
      h0 A1 (fun w hw => by have := hA1m w hw; omega),
      h0 A2 (fun w hw => by have := hA2m w hw; omega),
      h0 A3 (fun w hw => by have := hA3m w hw; omega),
      h0 A4 (fun w hw => by have := hA4m w hw; omega),
      h0 A5 (fun w hw => by have := hA5m w hw; omega)]; simp
  have hP₅_notA : ∀ (Q : List (ℤ × ℤ)),
      (∀ w ∈ Q, w.1 < -(6 * (L : ℤ)) ∨ -(4 * (L : ℤ)) < w.1 ∨ w.2 < -(4 * (L : ℤ))) →
      ∀ w ∈ Q, w ∉ P₅ := fun Q hQ w hw hw5 => by
    have := hQ w hw; have := h₅_box w hw5; omega
  have hdisj_A1 : ∀ w ∈ A1, w ∉ P₅ := hP₅_notA A1 fun w hw => by have := hA1m w hw; left; omega
  have hdisj_A2 : ∀ w ∈ A2, w ∉ P₅ := hP₅_notA A2 fun w hw => by have := hA2m w hw; left; omega
  have hdisj_A3 : ∀ w ∈ A3, w ∉ P₅ := hP₅_notA A3 fun w hw => by have := hA3m w hw; right; right; omega
  have hdisj_A4 : ∀ w ∈ A4, w ∉ P₅ := hP₅_notA A4 fun w hw => by have := hA4m w hw; right; left; omega
  have hdisj_A5 : ∀ w ∈ A5, w ∉ P₅ := hP₅_notA A5 fun w hw => by have := hA5m w hw; right; left; omega
  have hKH : ∀ e, hE e ≠ 0 → Disjoint (walkSet P₅) (hSeg e) := by
    intro e he
    have hcases : walkH P₁ e ≠ 0 ∨ walkH A1 e ≠ 0 ∨ walkH A2 e ≠ 0 ∨
        walkH A3 e ≠ 0 ∨ walkH A4 e ≠ 0 ∨ walkH A5 e ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      apply he; dsimp only [hE, Pi.add_apply]; rw [h1, h2, h3, h4, h5, h6]; simp
    rcases hcases with h | h | h | h | h | h
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj _ hm.1) (hdisj _ hm.2)
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj_A1 _ hm.1) (hdisj_A1 _ hm.2)
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj_A2 _ hm.1) (hdisj_A2 _ hm.2)
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj_A3 _ hm.1) (hdisj_A3 _ hm.2)
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj_A4 _ hm.1) (hdisj_A4 _ hm.2)
    · have hm := walkH_ne_zero_mem h; exact walkSet_disjoint_hSeg hw₅ (hdisj_A5 _ hm.1) (hdisj_A5 _ hm.2)
  have hKV : ∀ e, vE e ≠ 0 → Disjoint (walkSet P₅) (vSeg e) := by
    intro e he
    have hcases : walkV P₁ e ≠ 0 ∨ walkV A1 e ≠ 0 ∨ walkV A2 e ≠ 0 ∨
        walkV A3 e ≠ 0 ∨ walkV A4 e ≠ 0 ∨ walkV A5 e ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      apply he; dsimp only [vE, Pi.add_apply]; rw [h1, h2, h3, h4, h5, h6]; simp
    rcases hcases with h | h | h | h | h | h
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj _ hm.1) (hdisj _ hm.2)
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj_A1 _ hm.1) (hdisj_A1 _ hm.2)
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj_A2 _ hm.1) (hdisj_A2 _ hm.2)
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj_A3 _ hm.1) (hdisj_A3 _ hm.2)
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj_A4 _ hm.1) (hdisj_A4 _ hm.2)
    · have hm := walkV_ne_zero_mem h; exact walkSet_disjoint_vSeg hw₅ (hdisj_A5 _ hm.1) (hdisj_A5 _ hm.2)
  have hpar_head : parity vE B (P₅.head hP₅) = 0 := by
    unfold parity; refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : ∀ Q : List (ℤ × ℤ), (∀ w ∈ Q, w.2 ≤ (L : ℤ)) → walkV Q (k, (P₅.head hP₅).2) = 0 := by
      intro Q hQ; by_contra hne; have := hQ _ (walkV_ne_zero_mem hne).1; dsimp at this; omega
    dsimp only [vE, Pi.add_apply]
    rw [h0 P₁ (fun w hw => (h₁_box w hw).2.2.2),
      h0 A1 (fun w hw => by have := hA1m w hw; omega),
      h0 A2 (fun w hw => by have := hA2m w hw; omega),
      h0 A3 (fun w hw => by have := hA3m w hw; omega),
      h0 A4 (fun w hw => by have := hA4m w hw; omega),
      h0 A5 (fun w hw => by have := hA5m w hw; omega)]; simp
  have hpar_last : parity vE B (P₅.getLast hP₅) = 1 := by
    set y₀ := (P₅.getLast hP₅).2
    have hy₀_box := h₅_box (P₅.getLast hP₅) (List.getLast_mem hP₅)
    have hsum_add : parity vE B (P₅.getLast hP₅) =
        parity (walkV P₁) B (P₅.getLast hP₅) + parity (walkV A1) B (P₅.getLast hP₅) +
        parity (walkV A2) B (P₅.getLast hP₅) + parity (walkV A3) B (P₅.getLast hP₅) +
        parity (walkV A4) B (P₅.getLast hP₅) + parity (walkV A5) B (P₅.getLast hP₅) := by
      unfold parity; simp only [vE, Pi.add_apply, Finset.sum_add_distrib]
    have hzero_walk : ∀ Q : List (ℤ × ℤ),
        (∀ w ∈ Q, w.1 ≤ (P₅.getLast hP₅).1 ∨ w.2 ≥ -(L : ℤ) ∨ w.2 < -(10 * (L : ℤ))) →
        parity (walkV Q) B (P₅.getLast hP₅) = 0 := by
      intro Q hQ; unfold parity; refine Finset.sum_eq_zero fun k hk => ?_
      have hkd := (Finset.mem_Ioc.mp hk).1
      by_contra hne; have := hQ _ (walkV_ne_zero_mem hne).1; dsimp at this; omega
    have hA4_one : parity (walkV A4) B (P₅.getLast hP₅) = 1 := by
      have hA4_eq : A4 = vLineFrom 1 xR yB (pH.2 - yB).toNat := by
        dsimp only [A4, vLineWalk]; exact ite_eq_left (by omega)
      have hval : ∀ k ∈ Finset.Ioc (P₅.getLast hP₅).1 B,
          walkV A4 (k, y₀) = if k = xR then 1 else 0 := by
        intro k _; rw [hA4_eq, walkV_vLineFrom_up]
        have hy_rng : yB ≤ y₀ ∧ y₀ < yB + ((pH.2 - yB).toNat : ℤ) := by omega
        simp only [hy_rng.1, hy_rng.2, and_true]
      unfold parity; rw [Finset.sum_congr rfl hval, Finset.sum_ite_eq']
      have hmem : xR ∈ Finset.Ioc (P₅.getLast hP₅).1 B := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      simp [hmem]
    rw [hsum_add,
      hzero_walk P₁ (fun w hw => Or.inr (Or.inl (h₁_box w hw).2.2.1)),
      hzero_walk A1 (fun w hw => Or.inr (Or.inl (by have := hA1m w hw; omega))),
      hzero_walk A2 (fun w hw => Or.inl (by have := hA2m w hw; omega)),
      hzero_walk A3 (fun w hw => Or.inr (Or.inr (by have := hA3m w hw; omega))),
      hA4_one,
      hzero_walk A5 (fun w hw => Or.inr (Or.inl (by have := hA5m w hw; omega)))]
    simp
  have hP₅_bdd : ∀ z ∈ walkSet P₅, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ) := by
    have hrec : ∀ (R : List (ℤ × ℤ)), (∀ w ∈ R, -(B : ℤ) ≤ w.1 ∧ w.1 ≤ B ∧ -(B : ℤ) ≤ w.2 ∧ w.2 ≤ B) →
        ∀ z ∈ walkSet R, -(B : ℝ) ≤ z.re ∧ z.re ≤ (B : ℝ) ∧ -(B : ℝ) ≤ z.im ∧ z.im ≤ (B : ℝ) := by
      intro R hR z hz
      induction R with
      | nil => simp [walkSet] at hz
      | cons a xs ih =>
        cases xs with
        | nil =>
          simp only [walkSet, Set.mem_singleton_iff] at hz; subst hz
          have ha := hR a List.mem_cons_self
          simp only [gridPt, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_add]
          exact ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2.1,
            by exact_mod_cast ha.2.2.1, by exact_mod_cast ha.2.2.2⟩
        | cons b ys =>
          rcases hz with hz_seg | hz_rest
          · rcases hz_seg with ⟨t, s, ht, hs, hts, rfl⟩
            have ha := hR a List.mem_cons_self
            have hb := hR b (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, gridPt, Complex.intCast_re,
              Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, add_zero, zero_add]
            have ha1 : -(B : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast ha.1
            have ha2 : (a.1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast ha.2.1
            have ha3 : -(B : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast ha.2.2.1
            have ha4 : (a.2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast ha.2.2.2
            have hb1 : -(B : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hb.1
            have hb2 : (b.1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb.2.1
            have hb3 : -(B : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hb.2.2.1
            have hb4 : (b.2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb.2.2.2
            refine ⟨?_, ?_, ?_, ?_⟩
            · have := mul_le_mul_of_nonneg_left ha1 ht; have := mul_le_mul_of_nonneg_left hb1 hs
              have : t * (-(B : ℝ)) + s * (-(B : ℝ)) = -(B : ℝ) := by rw [← add_mul, hts, one_mul]
              linarith
            · have := mul_le_mul_of_nonneg_left ha2 ht; have := mul_le_mul_of_nonneg_left hb2 hs
              have : t * (B : ℝ) + s * (B : ℝ) = (B : ℝ) := by rw [← add_mul, hts, one_mul]
              linarith
            · have := mul_le_mul_of_nonneg_left ha3 ht; have := mul_le_mul_of_nonneg_left hb3 hs
              have : t * (-(B : ℝ)) + s * (-(B : ℝ)) = -(B : ℝ) := by rw [← add_mul, hts, one_mul]
              linarith
            · have := mul_le_mul_of_nonneg_left ha4 ht; have := mul_le_mul_of_nonneg_left hb4 hs
              have : t * (B : ℝ) + s * (B : ℝ) = (B : ℝ) := by rw [← add_mul, hts, one_mul]
              linarith
          · exact ih (fun w hw => hR w (List.mem_cons_of_mem _ hw)) hz_rest
    exact hrec P₅ fun w hw => by have := h₅_box w hw; omega
  have hgridPt_cell : ∀ p : ℤ × ℤ, gridPt p ∈ cellSq p := fun p => by
    simp only [cellSq, gridPt, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
  have hpeq := parity_const_on_connected hE_bdry hE_suppH hE_suppV
    (isConnected_walkSet P₅ hP₅) hP₅_bdd hKH hKV
    (head_mem_walkSet P₅ hP₅) (hgridPt_cell _)
    (getLast_mem_walkSet P₅ hP₅) (hgridPt_cell _)
  rw [hpar_head, hpar_last] at hpeq
  exact absurd hpeq (by decide)

end

end Conjectures.BrownianBuriedPoints.ExcursionsGridParity
