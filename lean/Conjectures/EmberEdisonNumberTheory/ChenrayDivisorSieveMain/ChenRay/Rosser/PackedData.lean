import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedDom

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedData (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack

def ofChunks : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 ^ 8192 * ofChunks as

inductive StepMeta where
  | single (p : ℕ)
  | cell (mn md rn rd : ℕ)

def singleChk (s : ℕ) (d : StepData) (p : ℕ) : Bool :=
  singleOk s d && decide (3 ≤ p) && decide (2 ^ s ≤ d.E.getD 1 0 * (p - 1)) &&
  decide (2 ^ s * (p - 1) ≤ d.IP * (p - 2))

def metaChk (n s : ℕ) (d : StepData) : StepMeta → Bool
  | .single p => singleChk s d p
  | .cell mn md rn rd => cellOk n s d mn md rn rd

def metaOk (n s : ℕ) : List StepData → List StepMeta → Bool
  | [], [] => true
  | d :: ds, m :: ms => metaChk n s d m && metaOk n s ds ms
  | _, _ => false

theorem run_append (W n s b : ℕ) : ∀ (as bs : List StepData) (Y : ℕ × ℕ),
    run W n s b (as ++ bs) Y = (run W n s b as Y).bind (run W n s b bs)
  | [], bs, Y => rfl
  | a :: as, bs, Y => by
    simp only [List.cons_append, run]
    split_ifs
    · exact run_append W n s b as bs _
    · rfl

theorem metaOk_append (n s : ℕ) : ∀ (as bs : List StepData) (cs ds : List StepMeta),
    metaOk n s as cs = true → metaOk n s bs ds = true → metaOk n s (as ++ bs) (cs ++ ds) = true
  | [], bs, [], ds, _, h => h
  | a :: as, bs, c :: cs, ds, h1, h2 => by
    simp only [List.cons_append, metaOk, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, metaOk_append n s as bs cs ds h1.2 h2⟩
  | [], _, _ :: _, _, h, _ => by simp [metaOk] at h
  | _ :: _, _, [], _, h, _ => by simp [metaOk] at h

def MetaReal (d : StepData) : StepMeta → (Tab → Tab) → Prop
  | .single p, R => R = stepsDet d.j [1 / ((p : ℝ) - 1)]
  | .cell mn md rn rd, R => ∃ gs : List ℝ, (∀ g ∈ gs, 0 ≤ g ∧ g < 1) ∧
      lsum gs ≤ (mn : ℝ) / md ∧ (rd : ℝ) / rn ≤ prodc gs ∧ R = stepsDet d.j gs

theorem dom_of_meta (n s : ℕ) (d : StepData) (m : StepMeta) (R : Tab → Tab)
    (hc : metaChk n s d m = true) (hR : MetaReal d m R) : Dom n s d R := by
  cases m with
  | single p =>
    simp only [metaChk, singleChk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hs, hp⟩, h1⟩, h2⟩ := hc
    simp only [MetaReal] at hR; subst hR
    have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hS : (0 : ℝ) < 2 ^ s := by positivity
    apply dom_single n s d hs _ (by positivity)
    · rw [div_lt_one hpos]; linarith
    · rw [div_le_div_iff₀ hpos hS]
      have h : ((2 ^ s : ℕ) : ℝ) ≤ ((d.E.getD 1 0 * (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [show 1 ≤ p by omega] at h
      unfold Eg; linarith
    · have hIP : 0 < d.IP := by
        simp only [singleOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2
      have hIP' : (0 : ℝ) < d.IP := by exact_mod_cast hIP
      have h : ((2 ^ s * (p - 1) : ℕ) : ℝ) ≤ ((d.IP * (p - 2) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast [show 1 ≤ p by omega, show 2 ≤ p by omega] at h
      rw [show 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) by field_simp; ring,
        div_le_div_iff₀ hIP' hpos]
      linarith
  | cell mn md rn rd =>
    obtain ⟨gs, hg, hm, hP, rfl⟩ := hR
    exact dom_cell n s d mn md rn rd hc gs hg hm hP

theorem forall₂_dom (n s : ℕ) : ∀ (ds : List StepData) (ms : List StepMeta) (Rs : List (Tab → Tab)),
    metaOk n s ds ms = true → List.Forall₂ (fun (dm : StepData × StepMeta) R => MetaReal dm.1 dm.2 R)
      (ds.zip ms) Rs → List.Forall₂ (Dom n s) ds Rs
  | [], [], [], _, _ => List.Forall₂.nil
  | d :: ds, m :: ms, R :: Rs, h, hR => by
    simp only [metaOk, Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.forall₂_cons] at hR
    exact List.Forall₂.cons (dom_of_meta n s d m R h.1 hR.1) (forall₂_dom n s ds ms Rs h.2 hR.2)
  | [], [], _ :: _, _, hR => by simp at hR
  | [], _ :: _, _, h, _ => by simp [metaOk] at h
  | _ :: _, [], _, h, _ => by simp [metaOk] at h
  | _ :: _, _ :: _, [], _, hR => by simp at hR

theorem run_sound_zero (n s b : ℕ) (hn : 1 ≤ n) (hs : s ≤ 96) (hb : b ≤ 96) {ds : List StepData}
    {Rs : List (Tab → Tab)} (hD : List.Forall₂ (Dom n s) ds Rs) (Y : ℕ × ℕ)
    (hrun : run 96 n s b ds (0, 0) = some Y) :
    ∀ ε, ∀ k < n, Rs.foldl (fun T R => R T) (fun _ _ => 0) ε k ≤
      (slot 96 (if ε then Y.1 else Y.2) k : ℝ) / 2 ^ s := by
  have h0 : (0 : ℕ) = pk 96 (tab (fun _ => 0) n) := (pk_tab_zero 96 n).symm
  rw [h0] at hrun
  refine run_sound 96 n s b (by norm_num) hn hs hb hD _ _ _ (fun _ _ => le_rfl)
    (fun _ _ => ⟨Nat.two_pow_pos b, Nat.two_pow_pos b⟩) ?_ Y hrun
  intro ε k _; cases ε <;> simp

end ChenRay.Rosser.Packed
