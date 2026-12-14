import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.MCompare
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.RealiseMom
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Labels.PrimeWindows

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Support.RealMoments (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Support

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Labels Real

def LabelPremise : Prop :=
  ∀ z : ℝ, exp 20 ≤ z → ∀ i (hi : i < (primesDesc z).length),
    (1 - 1 / 2000) * Real.log ((primesDesc z)[i] : ℝ) ≤
      Real.log z * endpoint (gOf (primesDesc z)) (i + 1)

noncomputable def labelP (ps : List ℕ) (Z i : ℕ) : PItem :=
  let e := endpoint (gOf ps)
  let g := 1 - e (i + 1) / e i
  ⟨ps.getD i 0,
    if ct e Z i = cl e Z i then ⟨[(ct e Z i, 1)]⟩
    else ⟨[(cl e Z i, (1 - e (i + 1) / ((cl e Z i : ℝ) / Z)) / g),
      (cl e Z i + 1, ((1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z))) / g)]⟩⟩

def smallP (jp : ℕ × ℕ) : PItem := ⟨jp.2, ⟨[(jp.1, 1)]⟩⟩

noncomputable def realPItems (z : ℝ) (Z : ℕ) (js : List (ℕ × ℕ)) : List PItem :=
  (List.range (primesDesc z).length).map (labelP (primesDesc z) Z) ++ (js.map smallP).reverse

lemma MDom.append : ∀ {A' A : List Item} {F : ℝ} {B' B : List Item} {G : ℝ},
    MDom A' A F → MDom B' B G → MDom (A' ++ B') (A ++ B) (F * G)
  | _, _, _, _, _, _, .nil, hB => by simpa using hB
  | _, _, _, _, _, _, .cons f hf hx hA, hB => by
    rw [mul_assoc]; exact .cons f hf hx (MDom.append hA hB)

lemma uw_le_K {k p : ℕ} (hk : k ≤ 2) (hp : 3 ≤ p) {Lz e1 zl : ℝ} {Z c : ℕ} (hZ : 0 < Z)
    (hlab : (1 - 1 / 2000) * Real.log p ≤ Lz * e1) (he1 : 0 ≤ e1) (hLz : Lz ≤ zl)
    (hc : e1 * Z < c) {α : ℝ} (hα : α = (1 - (k : ℝ) / 2) * zl / (Z * (1 - 1 / 2000))) :
    uw k p ≤ exp (α * c) * (1 / ((p : ℝ) - 1)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hs : (0 : ℝ) ≤ 1 - (k : ℝ) / 2 := by
    have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  rw [mul_one_div, le_div_iff₀ hp1]
  have h1 : uw k p * ((p : ℝ) - 1) ≤ (p : ℝ) ^ (1 - (k : ℝ) / 2) := by
    unfold uw
    rw [show (1 : ℝ) - (k : ℝ) / 2 = 1 + -((k : ℝ) / 2) by ring, rpow_add hp0, rpow_one]
    have := rpow_nonneg hp0.le (-((k : ℝ) / 2))
    nlinarith
  refine h1.trans ?_
  rw [rpow_def_of_pos hp0, exp_le_exp]
  have hzl0 : 0 ≤ zl := by
    have hl := Real.log_pos (show (1 : ℝ) < p by linarith)
    by_contra hneg; push Not at hneg
    have : Lz * e1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) he1
    nlinarith
  have h2 : Real.log p ≤ zl * (c / Z) / (1 - 1 / 2000) := by
    rw [le_div_iff₀ (by norm_num)]
    calc Real.log p * (1 - 1 / 2000) = (1 - 1 / 2000) * Real.log p := by ring
      _ ≤ Lz * e1 := hlab
      _ ≤ zl * e1 := mul_le_mul_of_nonneg_right hLz he1
      _ ≤ zl * (c / Z) := by
          apply mul_le_mul_of_nonneg_left _ hzl0
          rw [le_div_iff₀ hZR]; exact hc.le
  rw [hα]
  calc Real.log p * (1 - (k : ℝ) / 2) ≤ zl * (c / Z) / (1 - 1 / 2000) * (1 - (k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right h2 hs
    _ = (1 - (k : ℝ) / 2) * zl / (Z * (1 - 1 / 2000)) * c := by field_simp

lemma g_endpoint (ps : List ℕ) (h3 : ∀ p ∈ ps, 3 ≤ p) {i : ℕ} (hi : i < ps.length) :
    1 - endpoint (gOf ps) (i + 1) / endpoint (gOf ps) i = 1 / ((ps[i] : ℝ) - 1) := by
  have hA : Admissible (gOf ps) :=
    ⟨fun j => (gOf_bounds ps h3 j).1, fun j => (gOf_bounds ps h3 j).2⟩
  have hpos := endpoint_pos hA i
  rw [endpoint_succ, mul_div_cancel_left₀ _ hpos.ne']
  simp only [gOf, dif_pos hi]; ring

theorem label_partsLe (ps : List ℕ) {Z : ℕ} (hZ : 0 < Z)
    (H : WinHyp (endpoint (gOf ps)) Z ps.length) (h3 : ∀ p ∈ ps, 3 ≤ p) {i : ℕ}
    (hi : i < ps.length) {k : ℕ} (hk : k ≤ 2) {Lz zl α : ℝ}
    (hlab : (1 - 1 / 2000) * Real.log (ps[i] : ℝ) ≤ Lz * endpoint (gOf ps) (i + 1))
    (hLz : Lz ≤ zl) (hα : α = (1 - (k : ℝ) / 2) * zl / (Z * (1 - 1 / 2000))) (hα0 : 0 ≤ α) :
    PartsLe 1 (scale (uw k) (labelP ps Z i))
      (mlabelItem (endpoint (gOf ps)) Z (fun c => exp (α * c)) i) := by
  set e := endpoint (gOf ps) with he
  have hp3 : 3 ≤ ps[i] := h3 _ (List.getElem_mem hi)
  have hgetD : ps.getD i 0 = ps[i] := by simp [List.getD, hi]
  have hg := g_endpoint ps h3 hi
  rw [← he] at hg
  have hp1 : (0 : ℝ) < (ps[i] : ℝ) - 1 := by
    have : (3 : ℝ) ≤ ps[i] := by exact_mod_cast hp3
    linarith
  have hg0 : 0 < 1 - e (i + 1) / e i := by rw [hg]; positivity
  have he1 : 0 ≤ e (i + 1) := (H.pos (i + 1) (by omega)).le
  have hcl := e_lt_cl H hi
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hclZ : e (i + 1) * Z < cl e Z i := by rwa [lt_div_iff₀ hZR] at hcl
  have hu0 := uw_nonneg k ps[i]

  have hK : ∀ c : ℕ, cl e Z i ≤ c → uw k ps[i] ≤ exp (α * c) * (1 - e (i + 1) / e i) := by
    intro c hc
    rw [hg]
    refine uw_le_K hk hp3 hZ hlab he1 hLz (hclZ.trans_le (by exact_mod_cast hc)) hα
  have hdiv : ∀ c : ℕ, cl e Z i ≤ c → ∀ X : ℝ, 0 ≤ X →
      uw k ps[i] * (X / (1 - e (i + 1) / e i)) ≤ 1 * (exp (α * c) * X) := by
    intro c hc X hX
    rw [one_mul, ← mul_div_assoc, div_le_iff₀ hg0]
    have := mul_le_mul_of_nonneg_right (hK c hc) hX
    nlinarith
  unfold labelP mlabelItem PartsLe scale
  simp only [hgetD, ← he]
  by_cases hs : ct e Z i = cl e Z i
  · simp only [hs, ↓reduceIte, List.map_cons, List.map_nil]
    refine List.Forall₂.cons ⟨rfl, by simpa using hu0, ?_⟩ List.Forall₂.nil
    simpa using hK _ le_rfl
  · simp only [hs, ↓reduceIte, List.map_cons, List.map_nil]
    have hs' : ct e Z i = cl e Z i + 1 := by
      have := cl_le_ct H hi; have := H.width i hi; omega
    have hb2 : ((cl e Z i : ℕ) : ℝ) / Z ≤ e i := by
      have := ctm1_lt_e H hi.le
      rw [hs', Nat.add_sub_cancel] at this; exact this.le
    have hbpos : (0 : ℝ) < ((cl e Z i : ℕ) : ℝ) / Z := he1.trans_lt hcl
    have hX1 : 0 ≤ 1 - e (i + 1) / ((cl e Z i : ℝ) / Z) := by
      rw [sub_nonneg, div_le_one hbpos]; exact hcl.le
    have hX2 : 0 ≤ (1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z)) := by
      apply mul_nonneg
      · rw [sub_nonneg, div_le_one (H.pos i hi.le)]; exact hb2
      · exact div_nonneg he1 hbpos.le
    refine List.Forall₂.cons ⟨rfl, mul_nonneg hu0 (div_nonneg hX1 hg0.le), hdiv _ le_rfl _ hX1⟩
      (List.Forall₂.cons ⟨rfl, mul_nonneg hu0 (div_nonneg hX2 hg0.le), ?_⟩ List.Forall₂.nil)
    have := hdiv (cl e Z i + 1) (by omega) _ hX2
    push_cast at this ⊢; exact this

lemma mdom_labels (ps : List ℕ) {Z : ℕ} (hZ : 0 < Z)
    (H : WinHyp (endpoint (gOf ps)) Z ps.length) (h3 : ∀ p ∈ ps, 3 ≤ p) {k : ℕ} (hk : k ≤ 2)
    {Lz zl α : ℝ}
    (hlab : ∀ i (hi : i < ps.length),
      (1 - 1 / 2000) * Real.log (ps[i] : ℝ) ≤ Lz * endpoint (gOf ps) (i + 1))
    (hLz : Lz ≤ zl) (hα : α = (1 - (k : ℝ) / 2) * zl / (Z * (1 - 1 / 2000))) (hα0 : 0 ≤ α) :
    ∀ l : List ℕ, (∀ i ∈ l, i < ps.length) →
      MDom (l.map fun i => scale (uw k) (labelP ps Z i))
        (l.map (mlabelItem (endpoint (gOf ps)) Z (fun c => exp (α * c)))) 1
  | [], _ => .nil
  | i :: l, h => by
    have hi := h i (by simp)
    have := MDom.cons 1 le_rfl (label_partsLe ps hZ H h3 hi hk (hlab i hi) hLz hα hα0)
      (mdom_labels ps hZ H h3 hk hlab hLz hα hα0 l fun j hj => h j (by simp [hj]))
    simpa using this

lemma mdom_smalls (k : ℕ) : ∀ l : List (ℕ × ℕ),
    MDom (l.map fun jp => scale (uw k) (smallP jp)) (l.map fun jp => det jp.1 (uw k jp.2)) 1
  | [] => .nil
  | jp :: l => by
    have hu := uw_nonneg k jp.2
    have hx : PartsLe 1 (scale (uw k) (smallP jp)) (det jp.1 (uw k jp.2)) := by
      unfold PartsLe scale smallP det
      simp only [List.map_cons, List.map_nil, mul_one, one_mul]
      exact List.Forall₂.cons ⟨rfl, hu, le_rfl⟩ List.Forall₂.nil
    have := MDom.cons 1 le_rfl hx (mdom_smalls k l)
    simpa using this

theorem real_mom_le (hP : LabelPremise) {z : ℝ} (hz1 : exp 20 ≤ z)
    {Z : ℕ} (hZ : 0 < Z) (hZp : Z + 2 ≤ 3001) {zl : ℝ} (hzl : Real.log z ≤ zl) {k : ℕ}
    (hk : k ≤ 2) {α : ℝ} (hα : α = (1 - (k : ℝ) / 2) * zl / (Z * (1 - 1 / 2000)))
    (hα0 : 0 ≤ α) (js : List (ℕ × ℕ)) :
    ∀ ε kk, M ε kk ((realPItems z Z js).map (scale (uw k))) ≤
      M ε kk (segMItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length α k js) := by
  set ps := primesDesc z with hps
  have hge := primesDesc_ge z
  rw [← hps] at hge
  have h3 : ∀ p ∈ ps, 3 ≤ p := fun p hp => by have := hge p hp; omega
  have H := winHyp_primes ps hZ fun p hp => by have := hge p hp; omega
  have hL := mdom_labels ps hZ H h3 hk (Lz := Real.log z) (hP z hz1) hzl hα hα0
    (List.range ps.length) (fun i hi => by simpa using hi)
  have hS := mdom_smalls k js.reverse
  have hD := MDom.append hL hS
  rw [one_mul] at hD
  have hK : ∀ c, 0 ≤ (fun c : ℕ => exp (α * c)) c := fun c => (exp_pos _).le
  have hNN : ∀ x ∈ segMItems (endpoint (gOf ps)) Z ps.length α k js, NN x := by
    intro x hx
    simp only [segMItems, List.mem_append] at hx
    rcases hx with hx | hx
    · exact mlabelList_NN H hK _ le_rfl x hx
    · simp only [msmallItems, List.mem_reverse, List.mem_map] at hx
      obtain ⟨jp, _, rfl⟩ := hx
      exact NN_det (uw_nonneg _ _)
  have hEq : segMItems (endpoint (gOf ps)) Z ps.length α k js =
      List.map (mlabelItem (endpoint (gOf ps)) Z fun c => exp (α * c)) (List.range ps.length) ++
        List.map (fun jp => det jp.1 (uw k jp.2)) js.reverse := by
    simp [segMItems, mlabelList, msmallItems, List.map_reverse]
  rw [hEq] at hNN ⊢
  intro ε kk
  have := M_le_of_MDom hD hNN ε kk
  rw [one_mul] at this
  convert this using 2
  simp [realPItems, List.map_append, List.map_map, List.map_reverse, ← hps]; rfl

theorem Ea_uw_eq (k : ℕ) (ε : Bool) (kk : ℤ) (L : List PItem) :
    Ea (prodg (uw k)) ε kk L [] = M ε kk (L.map (scale (uw k))) := by
  rw [Ea_mul]; simp [prodg]

end ChenRay.Support
