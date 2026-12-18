import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BottomPairMellin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkIntegrands
import Mathlib.Data.List.OfFn
import Mathlib.Combinatorics.Pigeonhole
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/ReciprocalDiagonal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem fieldBottomPair_eq_bottomPairValue {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (d t : (ZMod p)ˣ) :
    fieldBottomPair g d t = bottomPairValue g d t := by
  classical
  by_cases ht : t = 1
  · subst t
    simp [fieldBottomPair, bottomPairValue, hg]
  · simp only [bottomPairValue, ht, ite_false, fieldBottomPair]

theorem mellinDiagonal_reciprocal {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0) (η : MulChar (ZMod p) ℂ)
    (a : ZMod p) (lam : (ZMod p)ˣ) :
    mellinDiagonal (bottomPairValue g)
      (fun d : (ZMod p)ˣ => η d * ZMod.stdAddChar (-(a * (d : ZMod p)))) lam =
        conj (η lam) *
          affineAverage (fun r : (ZMod p)ˣ => conj (reciprocalTwist g η a r))
            (reciprocalTwist g η a) ((lam : ZMod p)⁻¹) := by
  classical
  let G := reciprocalTwist g η a
  let H : ZMod p → ℂ := fun d =>
    fieldBottomPair g d ((lam : ZMod p) * d) * η d * ZMod.stdAddChar (-(a * d))
  let F : ZMod p → ℂ := fun r => conj (G r) * G (r - r ^ 2 / (lam : ZMod p))
  have hH0 : H 0 = 0 := by simp [H, fieldBottomPair, hg]
  have hF0 : F 0 = 0 := by simp [F, G, reciprocalTwist_zero g hg]
  have hpoint (d : ZMod p) : H d = conj (η lam) * F ((lam : ZMod p) - d⁻¹) :=
    reciprocal_diagonal_pair g hg η a lam d
  have hreindex : (∑ d : ZMod p, F ((lam : ZMod p) - d⁻¹)) = ∑ r : ZMod p, F r :=
    (reciprocalCoordinates (lam : ZMod p)).bijective.sum_comp F
  calc
    _ = (p : ℂ)⁻¹ * ∑ d : (ZMod p)ˣ, H d := by
      unfold mellinDiagonal
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [H]
      rw [← Units.val_mul, fieldBottomPair_eq_bottomPairValue g hg]
      ring
    _ = (p : ℂ)⁻¹ * ∑ d : ZMod p, H d := by
      rw [sum_units_eq_sum_of_zero H hH0]
    _ = conj (η lam) * ((p : ℂ)⁻¹ * ∑ r : ZMod p, F r) := by
      simp_rw [hpoint]
      rw [← Finset.mul_sum, hreindex]
      ring
    _ = _ := by
      rw [← sum_units_eq_sum_of_zero F hF0]
      simp only [F, G, affineAverage, affineGenerator, div_eq_mul_inv]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/PreorderNodePaths.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def nodePathIndex : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, b :: p => (if b then 2 ^ n else 1) + nodePathIndex n p

theorem nodePathIndex_lt (n : ℕ) (p : List Bool) (hp : p.length < n) :
    nodePathIndex n p < 2 ^ n - 1 := by
  induction n generalizing p with
  | zero => simp at hp
  | succ n ih =>
    cases p with
    | nil =>
      simp only [nodePathIndex]
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]
      omega
    | cons b p =>
      have hp' : p.length < n := by simpa using hp
      have hi := ih p hp'
      have := Nat.one_le_two_pow (n := n)
      cases b <;> simp only [nodePathIndex, Bool.false_eq_true, ite_false, ite_true]
      all_goals rw [pow_succ]; omega

def preorderNodePath : (n : ℕ) → Fin (2 ^ n - 1) → List Bool
  | 0, j => Fin.elim0 j
  | n + 1, j =>
      if h0 : j.val = 0 then []
      else if hL : j.val < 2 ^ n then
        false :: preorderNodePath n ⟨j.val - 1, by omega⟩
      else true :: preorderNodePath n ⟨j.val - 2 ^ n, by
        have hj : j.val < 2 ^ n * 2 - 1 := by
          calc
            j.val < 2 ^ (n + 1) - 1 := j.isLt
            _ = 2 ^ n * 2 - 1 := by rw [pow_succ]
        have := Nat.one_le_two_pow (n := n)
        omega⟩

theorem preorderNodePath_length (n : ℕ) (j : Fin (2 ^ n - 1)) :
    (preorderNodePath n j).length < n := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [preorderNodePath]
    split_ifs
    · simp
    · simpa only [List.length_cons, Nat.add_lt_add_iff_right] using ih _
    · simpa only [List.length_cons, Nat.add_lt_add_iff_right] using ih _

theorem nodePathIndex_preorderNodePath (n : ℕ) (j : Fin (2 ^ n - 1)) :
    nodePathIndex n (preorderNodePath n j) = j.val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [preorderNodePath]
    split_ifs with h0 hL
    · exact h0.symm
    · simp only [nodePathIndex, Bool.false_eq_true, ite_false, ih]
      omega
    · simp only [nodePathIndex, ite_true, ih]
      omega

theorem preorderNodePath_nodePathIndex (n : ℕ) (p : List Bool) (hp : p.length < n) :
    preorderNodePath n ⟨nodePathIndex n p, nodePathIndex_lt n p hp⟩ = p := by
  induction n generalizing p with
  | zero => simp at hp
  | succ n ih =>
    cases p with
    | nil => simp [nodePathIndex, preorderNodePath]
    | cons b p =>
      have hp' : p.length < n := by simpa using hp
      have hi := nodePathIndex_lt n p hp'
      have hpow := Nat.one_le_two_pow (n := n)
      cases b
      · have hzero : 1 + nodePathIndex n p ≠ 0 := by omega
        have hleft : 1 + nodePathIndex n p < 2 ^ n := by omega
        simp only [nodePathIndex, Bool.false_eq_true, ite_false, preorderNodePath,
          hzero, dite_false, hleft, dite_true]
        congr 1
        simpa only [Nat.add_sub_cancel_left] using ih p hp'
      · have hzero : 2 ^ n + nodePathIndex n p ≠ 0 := by positivity
        have hleft : ¬2 ^ n + nodePathIndex n p < 2 ^ n := by omega
        simp only [nodePathIndex, ite_true, preorderNodePath, hzero, dite_false, hleft]
        congr 1
        simpa only [Nat.add_sub_cancel_left] using ih p hp'

theorem nodePathIndex_nonempty_pos (n : ℕ) (p : List Bool)
    (hp : p.length < n) (hne : p ≠ []) : 0 < nodePathIndex n p := by
  cases n with
  | zero => simp at hp
  | succ n =>
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons b p =>
      have := Nat.one_le_two_pow (n := n)
      cases b <;> simp only [nodePathIndex, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem nodePathIndex_proper_prefix (n : ℕ) (p s : List Bool)
    (hps : (p ++ s).length < n) (hs : s ≠ []) :
    nodePathIndex n p < nodePathIndex n (p ++ s) := by
  induction n generalizing p with
  | zero => simp at hps
  | succ n ih =>
    cases p with
    | nil =>
      simpa only [List.nil_append, nodePathIndex] using nodePathIndex_nonempty_pos (n + 1) s hps hs
    | cons b p =>
      have hi := ih p (by simpa only [List.cons_append, List.length_cons, Nat.add_lt_add_iff_right] using hps)
      simp only [List.cons_append, nodePathIndex]
      exact Nat.add_lt_add_left hi _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CellListPigeonhole.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def boundedCellLists (N B : ℕ) : Finset (List ℕ) :=
  (Finset.range (N + 1)).biUnion (fun n =>
    (Finset.univ : Finset (Fin n → Fin (B + 1))).image
      (fun f => List.ofFn (fun i => (f i : ℕ))))

theorem mem_boundedCellLists (N B : ℕ) (w : List ℕ)
    (hlen : w.length ≤ N) (hw : ∀ a ∈ w, a ≤ B) : w ∈ boundedCellLists N B := by
  apply Finset.mem_biUnion.mpr
  refine ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
  let f : Fin w.length → Fin (B + 1) := fun i =>
    ⟨w.get i, Nat.lt_succ_of_le (hw _ (List.get_mem _ _))⟩
  exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, List.ofFn_get w⟩

theorem boundedCellLists_nonempty (N B : ℕ) : (boundedCellLists N B).Nonempty :=
  ⟨[], mem_boundedCellLists N B [] (by simp) (by simp)⟩

theorem boundedCellLists_card_le (N B : ℕ) :
    (boundedCellLists N B).card ≤ (N + 1) * (B + 1) ^ N := by
  calc
    (boundedCellLists N B).card ≤ ∑ n ∈ Finset.range (N + 1),
        ((Finset.univ : Finset (Fin n → Fin (B + 1))).image
          (fun f => List.ofFn (fun i => (f i : ℕ)))).card := Finset.card_biUnion_le
    _ ≤ ∑ n ∈ Finset.range (N + 1), (B + 1) ^ n := by
      apply Finset.sum_le_sum
      intro n _
      simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n → Fin (B + 1))))
        (f := fun f => List.ofFn (fun i => (f i : ℕ))))
    _ ≤ ∑ _n ∈ Finset.range (N + 1), (B + 1) ^ N := by
      apply Finset.sum_le_sum
      intro n hn
      have : n ≤ N := by have := Finset.mem_range.mp hn; omega
      gcongr
    _ = _ := by simp


theorem common_cell_list (E : Finset ℕ) (N B : ℕ) (w : ℕ → List ℕ)
    (hlen : ∀ a ∈ E, (w a).length ≤ N)
    (hentry : ∀ a ∈ E, ∀ h ∈ w a, h ≤ B) :
    ∃ v : List ℕ, ∃ S : Finset ℕ, S ⊆ E ∧
      E.card ≤ ((N + 1) * (B + 1) ^ N) * S.card ∧ ∀ a ∈ S, w a = v := by
  let V := boundedCellLists N B
  have hmap : ∀ a ∈ E, w a ∈ V := fun a ha => mem_boundedCellLists N B (w a) (hlen a ha) (hentry a ha)
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image V
    (fun v => (E.filter (fun a => w a = v)).card) (boundedCellLists_nonempty N B)
  refine ⟨v, E.filter (fun a => w a = v), Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      E.card = ∑ v ∈ V, (E.filter (fun a => w a = v)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _v ∈ V, (E.filter (fun a => w a = v)).card :=
        Finset.sum_le_sum (fun u hu => hv u hu)
      _ = V.card * (E.filter (fun a => w a = v)).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (boundedCellLists_card_le N B)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CellGroupPigeonhole.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def encodeCellGroups : List (List ℕ) → List ℕ
  | [] => []
  | w :: ws => w.length :: (w ++ encodeCellGroups ws)

def decodeCellGroups : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | _ + 1, [] => []
  | r + 1, n :: xs => xs.take n :: decodeCellGroups r (xs.drop n)

theorem decode_encodeCellGroups (ws : List (List ℕ)) :
    decodeCellGroups ws.length (encodeCellGroups ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [encodeCellGroups, decodeCellGroups, ih]

theorem encodeCellGroups_injective_of_length {ws vs : List (List ℕ)}
    (hlen : ws.length = vs.length) (he : encodeCellGroups ws = encodeCellGroups vs) : ws = vs := by
  calc
    ws = decodeCellGroups ws.length (encodeCellGroups ws) := (decode_encodeCellGroups ws).symm
    _ = decodeCellGroups vs.length (encodeCellGroups vs) := by rw [hlen, he]
    _ = vs := decode_encodeCellGroups vs

theorem encodeCellGroups_length (ws : List (List ℕ)) :
    (encodeCellGroups ws).length = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [encodeCellGroups, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons, ih]; omega

theorem encodeCellGroups_entries (ws : List (List ℕ)) (N B : ℕ)
    (hl : ∀ w ∈ ws, w.length ≤ N) (he : ∀ w ∈ ws, ∀ h ∈ w, h ≤ B) :
    ∀ h ∈ encodeCellGroups ws, h ≤ max N B := by
  induction ws with
  | nil => simp [encodeCellGroups]
  | cons w ws ih =>
    intro h hh
    simp only [encodeCellGroups, List.mem_cons, List.mem_append] at hh
    rcases hh with rfl | hw | hws
    · exact (hl w (by simp)).trans (le_max_left _ _)
    · exact (he w (by simp) h hw).trans (le_max_right _ _)
    · exact ih (fun v hv => hl v (by simp [hv]))
        (fun v hv => he v (by simp [hv])) h hws


theorem common_cell_groups (E : Finset ℕ) (hE : E.Nonempty) (r N B : ℕ)
    (ws : ℕ → List (List ℕ))
    (hr : ∀ a ∈ E, (ws a).length = r)
    (hlen : ∀ a ∈ E, ((ws a).map List.length).sum ≤ N)
    (hentry : ∀ a ∈ E, ∀ w ∈ ws a, ∀ h ∈ w, h ≤ B) :
    ∃ v : List (List ℕ), ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
      E.card ≤ ((N + r + 1) * (max N B + 1) ^ (N + r)) * S.card ∧
      ∀ a ∈ S, ws a = v := by
  have hlength (a : ℕ) (ha : a ∈ E) : (encodeCellGroups (ws a)).length ≤ N + r := by
    rw [encodeCellGroups_length, hr a ha]
    exact Nat.add_le_add_right (hlen a ha) r
  have hbound (a : ℕ) (ha : a ∈ E) :
      ∀ h ∈ encodeCellGroups (ws a), h ≤ max N B := by
    apply encodeCellGroups_entries
    · intro w hw
      apply le_trans _ (hlen a ha)
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) w.length (List.mem_map.mpr ⟨w, hw, rfl⟩)
    · exact hentry a ha
  obtain ⟨code, S, hSE, hcard, hsame⟩ := common_cell_list E (N + r) (max N B)
    (fun a => encodeCellGroups (ws a)) hlength hbound
  have hS : S.Nonempty := by
    by_contra hn
    have hz : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    rw [hz, Nat.mul_zero] at hcard
    exact (Nat.not_le_of_gt hE.card_pos) hcard
  obtain ⟨a₀, ha₀⟩ := hS
  refine ⟨ws a₀, S, hSE, ⟨a₀, ha₀⟩, hcard, ?_⟩
  intro a ha
  exact encodeCellGroups_injective_of_length ((hr a (hSE ha)).trans (hr a₀ (hSE ha₀)).symm)
    ((hsame a ha).trans (hsame a₀ ha₀).symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Tree/CellGroupExponentialCost.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem eventual_cell_group_cost (N r : ℕ) (C z : ℝ)
    (hC : 0 ≤ C) (hz : 1 ≤ z) (hsize : (N + r : ℕ) ≤ z) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (m : ℝ),
      (B + 1 : ℕ) ≤ Real.exp (C * L) → z * L ≤ 2 * m →
      (((N + r + 1) * (max N B + 1) ^ (N + r) : ℕ) : ℝ) ≤
        Real.exp (2 * (C + 2) * m) := by
  filter_upwards [eventually_ge_atTop (max 0 (max (Real.log (N + r + 1 : ℕ))
    (Real.log (N + 1 : ℕ))))] with L hL
  intro B m hB hm
  have hL0 : 0 ≤ L := (le_max_left _ _).trans hL
  have hLr : Real.log (N + r + 1 : ℕ) ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLN : Real.log (N + 1 : ℕ) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hpref : (N + r + 1 : ℕ) ≤ Real.exp L := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (N + r + 1 : ℕ))]
    exact Real.exp_le_exp.mpr hLr
  have hN : (N + 1 : ℕ) ≤ Real.exp L := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (N + 1 : ℕ))]
    exact Real.exp_le_exp.mpr hLN
  have hmax : (max N B + 1 : ℕ) ≤ Real.exp ((C + 1) * L) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_max, ← max_add_add_right]
    apply max_le
    · exact (show (N : ℝ) + 1 ≤ Real.exp L from by simpa only [Nat.cast_add, Nat.cast_one] using hN).trans
        (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hC hL0]))
    · exact (show (B : ℝ) + 1 ≤ Real.exp (C * L) from by simpa only [Nat.cast_add, Nat.cast_one] using hB).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hL0]))
  calc
    _ ≤ Real.exp L * (Real.exp ((C + 1) * L)) ^ (N + r) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul hpref (pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _)
        (by positivity) (Real.exp_nonneg _)
    _ = Real.exp ((1 + (C + 1) * (N + r : ℕ)) * L) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp ((C + 2) * z * L) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hsize (by linarith : 0 ≤ C + 1)
      have hcoef : 1 + (C + 1) * (N + r : ℕ) ≤ (C + 2) * z := by nlinarith only [hh, hz]
      exact mul_le_mul_of_nonneg_right hcoef hL0
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ C + 2)
      nlinarith only [hh])


theorem cell_group_endpoint_rate (e s : ℕ) (F X A B m : ℝ)
    (hcount : (e : ℝ) ≤ F * s) (hF : F ≤ Real.exp (B * m))
    (he : Real.sqrt X * Real.exp (-A * m) ≤ e) :
    Real.sqrt X * Real.exp (-(A + B) * m) ≤ s := by
  have hb : Real.sqrt X * Real.exp (-A * m) ≤ Real.exp (B * m) * s :=
    he.trans (hcount.trans (mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg s)))
  have hh := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (-B * m))
  have hid : Real.exp (-B * m) * (Real.exp (B * m) * (s : ℝ)) = s := by
    rw [← mul_assoc, ← Real.exp_add, show -B * m + B * m = 0 by ring, Real.exp_zero, one_mul]
  rw [hid] at hh
  calc
    _ = Real.exp (-B * m) * (Real.sqrt X * Real.exp (-A * m)) := by
      calc
        _ = Real.sqrt X * (Real.exp (-B * m) * Real.exp (-A * m)) := by
          rw [← Real.exp_add]
          congr 1
          congr 1
          ring
        _ = _ := by ring
    _ ≤ _ := hh

end Ostmann

end OAI

end
