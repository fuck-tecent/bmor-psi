import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace E1191RootedFiniteAux

private def SidonSum (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private def SidonDiff (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → c < d → b - a = d - c → a = c ∧ b = d

private lemma sidonSum_of_sidonDiff {A : Set ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → b - a = d - c → a = c ∧ b = d) :
    SidonSum A := by
  intro a ha b hb c hc d hd hsum
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd; left; omega
    · exfalso
      rcases lt_or_gt_of_ne hcd with hlt | hgt
      · have h1 : c < a := by omega
        have h2 : a < d := by omega
        have hdiff : a - c = d - a := by omega
        have := h c hc a ha a ha d hd h1 h2 hdiff
        omega
      · have h1 : d < a := by omega
        have h2 : a < c := by omega
        have hdiff : a - d = c - a := by omega
        have := h d hd a ha a ha c hc h1 h2 hdiff
        omega
  · by_cases hcd : c = d
    · subst hcd
      exfalso
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 : a < c := by omega
        have h2 : c < b := by omega
        have hdiff : c - a = b - c := by omega
        have := h a ha c hc c hc b hb h1 h2 hdiff
        omega
      · have h1 : b < c := by omega
        have h2 : c < a := by omega
        have hdiff : c - b = a - c := by omega
        have := h b hb c hc c hc a ha h1 h2 hdiff
        omega
    · by_cases hac : a = c
      · left; exact ⟨hac, by omega⟩
      · by_cases had : a = d
        · right; exact ⟨had, by omega⟩
        · exfalso
          rcases lt_or_gt_of_ne hac with hlt | hgt
          · have hdb : d < b := by omega
            have hdiff : c - a = b - d := by omega
            have := h a ha c hc d hd b hb hlt hdb hdiff
            exact had this.1
          · have hbd : b < d := by omega
            have hdiff : a - c = d - b := by omega
            have := h c hc a ha b hb d hd hgt hbd hdiff
            exact had this.2

private def Good (m J : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 (2 ^ J) ∧ 1 ∈ S ∧ 2 ∈ S ∧ SidonDiff S ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ J → 2 ^ j ≤ m ^ 2 * j * (S.filter (fun x => x ≤ 2 ^ j)).card ^ 2

private lemma good_restrict {m J K : ℕ} {T : Finset ℕ} (hT : Good m K T) (hJ1 : 1 ≤ J) (hJK : J ≤ K) :
    Good m J (T.filter (fun x => x ≤ 2 ^ J)) := by
  rcases hT with ⟨hsub, h1, h2, hsid, hcnt⟩
  have h2J : 2 ≤ 2 ^ J := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxT, hxle⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hxT)).1, hxle⟩
  · exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  · exact Finset.mem_filter.mpr ⟨h2, h2J⟩
  · intro a ha b hb c hc d hd hab hcd hdiff
    exact hsid a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1 hab hcd hdiff
  · intro j hj1 hjJ
    have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hjJ
    have hfilt : (T.filter (fun x => x ≤ 2 ^ J)).filter (fun x => x ≤ 2 ^ j) =
        T.filter (fun x => x ≤ 2 ^ j) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hx, _⟩, hxj⟩; exact ⟨hx, hxj⟩
      · rintro ⟨hx, hxj⟩; exact ⟨⟨hx, le_trans hxj hpow⟩, hxj⟩
    rw [hfilt]
    exact hcnt j hj1 (le_trans hjJ hJK)

private def Extensible (m J : ℕ) (S : Finset ℕ) : Prop :=
  Good m J S ∧ ∀ K : ℕ, J ≤ K → ∃ T : Finset ℕ, Good m K T ∧ T.filter (fun x => x ≤ 2 ^ J) = S

private lemma exists_frequently_eq {α : Type*} [DecidableEq α] (C : Finset α) (f : ℕ → α)
    (hf : ∀ k, f k ∈ C) : ∃ s ∈ C, ∀ N : ℕ, ∃ k ≥ N, f k = s := by
  by_contra hall
  push Not at hall
  choose N hN using hall
  let M : ℕ := C.sup (fun s => if hs : s ∈ C then N s hs else 0)
  have hmem : f M ∈ C := hf M
  have hle : N (f M) hmem ≤ M := by
    have := Finset.le_sup (f := fun s => if hs : s ∈ C then N s hs else 0) hmem
    simpa [hmem] using this
  exact hN (f M) hmem M hle rfl

private lemma exists_extensible_one {m : ℕ} (h : ∀ J : ℕ, 1 ≤ J → ∃ S, Good m J S) :
    ∃ S : Finset ℕ, Extensible m 1 S := by
  classical
  let C : Finset (Finset ℕ) := (Finset.Icc 1 (2 ^ 1)).powerset
  choose W hW using h
  let f : ℕ → Finset ℕ := fun k => (W (k + 1) (by omega)).filter (fun x => x ≤ 2 ^ 1)
  have hf : ∀ k, f k ∈ C := by
    intro k
    refine Finset.mem_powerset.mpr ?_
    exact (good_restrict (hW (k + 1) (by omega)) le_rfl (by omega)).1
  obtain ⟨S, _, hfreq⟩ := exists_frequently_eq C f hf
  obtain ⟨k0, _, hk0⟩ := hfreq 0
  have hS_good : Good m 1 S := by
    rw [← hk0]; exact good_restrict (hW (k0 + 1) (by omega)) le_rfl (by omega)
  refine ⟨S, hS_good, fun K hK => ?_⟩
  obtain ⟨k, hk, hfk⟩ := hfreq K
  let T := (W (k + 1) (by omega)).filter (fun x => x ≤ 2 ^ K)
  refine ⟨T, good_restrict (hW (k + 1) (by omega)) hK (by omega), ?_⟩
  have hpow : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have heq : T.filter (fun x => x ≤ 2 ^ 1) = f k := by
    ext x; simp only [T, f, Finset.mem_filter]; constructor
    · rintro ⟨⟨hx, _⟩, h1⟩; exact ⟨hx, h1⟩
    · rintro ⟨hx, h1⟩; exact ⟨⟨hx, le_trans h1 hpow⟩, h1⟩
  rw [heq, hfk]

private lemma extensible_step {m J : ℕ} {S : Finset ℕ} (hJ : 1 ≤ J) (hS : Extensible m J S) :
    ∃ S' : Finset ℕ, Extensible m (J + 1) S' ∧ S'.filter (fun x => x ≤ 2 ^ J) = S := by
  classical
  let C : Finset (Finset ℕ) := (Finset.Icc 1 (2 ^ (J + 1))).powerset
  let f : ℕ → Finset ℕ := fun k =>
    (Classical.choose (hS.2 (J + 1 + k) (by omega))).filter (fun x => x ≤ 2 ^ (J + 1))
  have hf : ∀ k, f k ∈ C := by
    intro k
    have hT := (Classical.choose_spec (hS.2 (J + 1 + k) (by omega))).1
    exact Finset.mem_powerset.mpr (good_restrict hT (by omega) (by omega)).1
  obtain ⟨S', _, hfreq⟩ := exists_frequently_eq C f hf
  obtain ⟨k0, _, hk0⟩ := hfreq 0
  have hT0 := Classical.choose_spec (hS.2 (J + 1 + k0) (by omega))
  have hS'_good : Good m (J + 1) S' := by
    rw [← hk0]; exact good_restrict hT0.1 (by omega) (by omega)
  have hS'_filt : S'.filter (fun x => x ≤ 2 ^ J) = S := by
    rw [← hk0]
    have hpow : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have heq : (f k0).filter (fun x => x ≤ 2 ^ J) =
        (Classical.choose (hS.2 (J + 1 + k0) (by omega))).filter (fun x => x ≤ 2 ^ J) := by
      ext x; simp only [f, Finset.mem_filter]; constructor
      · rintro ⟨⟨hx, _⟩, h1⟩; exact ⟨hx, h1⟩
      · rintro ⟨hx, h1⟩; exact ⟨⟨hx, le_trans h1 hpow⟩, h1⟩
    rw [heq]; exact hT0.2
  refine ⟨S', ⟨hS'_good, fun K hK => ?_⟩, hS'_filt⟩
  obtain ⟨k, hk, hfk⟩ := hfreq K
  have hTk := (Classical.choose_spec (hS.2 (J + 1 + k) (by omega))).1
  let T := (Classical.choose (hS.2 (J + 1 + k) (by omega))).filter (fun x => x ≤ 2 ^ K)
  refine ⟨T, good_restrict hTk (by omega) (by omega), ?_⟩
  have hpow : 2 ^ (J + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have heq : T.filter (fun x => x ≤ 2 ^ (J + 1)) = f k := by
    ext x; simp only [T, f, Finset.mem_filter]; constructor
    · rintro ⟨⟨hx, _⟩, h1⟩; exact ⟨hx, h1⟩
    · rintro ⟨hx, h1⟩; exact ⟨⟨hx, le_trans h1 hpow⟩, h1⟩
  rw [heq, hfk]

private lemma sq_lt_two_pow : ∀ k : ℕ, 5 ≤ k → k ^ 2 < 2 ^ k := by
  intro k
  induction k with
  | zero => omega
  | succ n ih =>
    intro h
    by_cases hn5 : n < 5
    · have : n = 4 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have h2 : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add_left h2 _
        _ = 2 * n ^ 2 := by ring
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ = 2 ^ (n + 1) := by ring

private lemma forward_dir
    (hL : ∀ A : Set ℕ, A.Infinite → SidonSum A →
      Filter.liminf (fun x : ℕ => ENNReal.ofReal
        ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
          (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))) Filter.atTop = 0) :
    ∀ m : ℕ, 1 ≤ m → ∃ J : ℕ, 1 ≤ J ∧ ¬ ∃ S : Finset ℕ, Good m J S := by
  classical
  intro m hm
  by_contra hno
  push Not at hno
  obtain ⟨S0, hS0⟩ := exists_extensible_one hno
  let step : (k : ℕ) → {S : Finset ℕ // Extensible m (k + 1) S} →
      {S : Finset ℕ // Extensible m (k + 2) S} := fun k p =>
    ⟨Classical.choose (extensible_step (by omega) p.2),
      (Classical.choose_spec (extensible_step (by omega) p.2)).1⟩
  let seq : (k : ℕ) → {S : Finset ℕ // Extensible m (k + 1) S} :=
    Nat.rec ⟨S0, hS0⟩ step
  let chain : ℕ → Finset ℕ := fun k => (seq k).1
  have hchain_good : ∀ k, Good m (k + 1) (chain k) := fun k => (seq k).2.1
  have hchain_succ : ∀ k, (chain (k + 1)).filter (fun x => x ≤ 2 ^ (k + 1)) = chain k := fun k =>
    (Classical.choose_spec (extensible_step (by omega) (seq k).2)).2
  have hchain_compat : ∀ k₁ k₂, k₁ ≤ k₂ → (chain k₂).filter (fun x => x ≤ 2 ^ (k₁ + 1)) = chain k₁ := by
    intro k₁ k₂ hle
    induction k₂ with
    | zero =>
      have hk : k₁ = 0 := by omega
      subst hk
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; exact (Finset.mem_Icc.mp ((hchain_good 0).1 hx)).2
    | succ n ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx; exact (Finset.mem_Icc.mp ((hchain_good (n + 1)).1 hx)).2
      · have hle' : k₁ ≤ n := Nat.lt_succ_iff.mp hlt
        have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [← ih hle', ← hchain_succ n]
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hx, h1⟩; exact ⟨⟨hx, le_trans h1 hpow⟩, h1⟩
        · rintro ⟨⟨hx, _⟩, h1⟩; exact ⟨hx, h1⟩
  have hchain_mono : ∀ k₁ k₂, k₁ ≤ k₂ → chain k₁ ⊆ chain k₂ := by
    intro k₁ k₂ hle x hx
    rw [← hchain_compat k₁ k₂ hle] at hx
    exact (Finset.mem_filter.mp hx).1
  let A : Set ℕ := {x : ℕ | ∃ k, x ∈ chain k}
  have hA_cap : ∀ j : ℕ, 1 ≤ j → A ∩ Set.Icc 1 (2 ^ j) = (chain (j - 1) : Set ℕ) := by
    intro j hj
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe]
    constructor
    · rintro ⟨⟨k, hxk⟩, _, hxle⟩
      have hkj : j - 1 + 1 = j := by omega
      rcases le_total k (j - 1) with hle | hle
      · exact hchain_mono k (j - 1) hle hxk
      · rw [← hchain_compat (j - 1) k hle, hkj]
        exact Finset.mem_filter.mpr ⟨hxk, hxle⟩
    · intro hx
      have hI := Finset.mem_Icc.mp ((hchain_good (j - 1)).1 hx)
      have hkj : j - 1 + 1 = j := by omega
      rw [hkj] at hI
      exact ⟨⟨j - 1, hx⟩, hI⟩
  have hA_sidon : SidonSum A := by
    refine sidonSum_of_sidonDiff (fun a ha b hb c hc d hd hab hcd hdiff => ?_)
    rcases ha with ⟨ka, hka⟩; rcases hb with ⟨kb, hkb⟩
    rcases hc with ⟨kc, hkc⟩; rcases hd with ⟨kd, hkd⟩
    let K := max (max ka kb) (max kc kd)
    exact (hchain_good K).2.2.2.1 a (hchain_mono ka K (le_trans (le_max_left _ _) (le_max_left _ _)) hka)
      b (hchain_mono kb K (le_trans (le_max_right _ _) (le_max_left _ _)) hkb)
      c (hchain_mono kc K (le_trans (le_max_left _ _) (le_max_right _ _)) hkc)
      d (hchain_mono kd K (le_trans (le_max_right _ _) (le_max_right _ _)) hkd) hab hcd hdiff
  have hA_cnt : ∀ j : ℕ, 1 ≤ j → 2 ^ j ≤ m ^ 2 * j * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 := by
    intro j hj
    rw [hA_cap j hj, Set.ncard_coe_finset]
    have hkj : j - 1 + 1 = j := by omega
    have h := (hchain_good (j - 1)).2.2.2.2 j hj (by omega)
    have hfilt : (chain (j - 1)).filter (fun x => x ≤ 2 ^ j) = chain (j - 1) := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; have hI := (Finset.mem_Icc.mp ((hchain_good (j - 1)).1 hx)).2; rwa [hkj] at hI
    rwa [hfilt] at h
  have hA_inf : A.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let M := hfin.toFinset.card
    let j := max 5 (m ^ 2 * M ^ 2 + 1)
    have hj1 : 1 ≤ j := by omega
    have hle_M : (A ∩ Set.Icc 1 (2 ^ j)).ncard ≤ M := by
      dsimp only [M]
      rw [← Set.ncard_eq_toFinset_card A hfin]
      exact Set.ncard_le_ncard Set.inter_subset_left hfin
    have h1 := hA_cnt j hj1
    have h2 : m ^ 2 * j * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 ≤ m ^ 2 * j * M ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle_M 2)
    have h3 : m ^ 2 * j * M ^ 2 < j ^ 2 := by
      have hjM : m ^ 2 * M ^ 2 < j := by omega
      have hjpos : 0 < j := by omega
      calc m ^ 2 * j * M ^ 2 = (m ^ 2 * M ^ 2) * j := by ring
        _ < j * j := Nat.mul_lt_mul_of_pos_right hjM hjpos
        _ = j ^ 2 := by ring
    have h4 := sq_lt_two_pow j (by omega)
    omega
  have hlim0 := hL A hA_inf hA_sidon
  let c : ℝ := Real.sqrt (Real.log 2 / (2 * (m : ℝ) ^ 2))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by positivity))
  have hev : ∀ᶠ x : ℕ in Filter.atTop, ENNReal.ofReal c ≤
      ENNReal.ofReal ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
        (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2)) := by
    rw [Filter.eventually_atTop]
    refine ⟨4, fun x hx => ENNReal.ofReal_le_ofReal ?_⟩
    set j : ℕ := Nat.log 2 x
    have hj2 : 2 ≤ j := by
      have : Nat.log 2 4 ≤ Nat.log 2 x := Nat.log_mono_right hx
      have hlog4 : Nat.log 2 4 = 2 := by decide
      omega
    have hj1 : 1 ≤ j := by omega
    have h2j_le : 2 ^ j ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hx_lt : x < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have hcard_le : (A ∩ Set.Icc 1 (2 ^ j)).ncard ≤ (A ∩ Set.Icc 1 x).ncard := by
      refine Set.ncard_le_ncard (fun y hy => ⟨hy.1, hy.2.1, le_trans hy.2.2 h2j_le⟩) ?_
      exact (Set.finite_Icc 1 x).subset Set.inter_subset_right
    have hcntR : ((2 ^ j : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 * (j : ℝ) * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 := by
      have h1 : 2 ^ j ≤ m ^ 2 * j * (A ∩ Set.Icc 1 x).ncard ^ 2 :=
        le_trans (hA_cnt j hj1) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard_le 2))
      exact_mod_cast h1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlogx_ge : (j : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      have h1 : Real.log ((2 ^ j : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2j_le)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      exact h1
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    have hx_le2 : (x : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
      have : x ≤ 2 * 2 ^ j := by
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        omega
      exact_mod_cast this
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hrhs_nn : 0 ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ) * Real.sqrt (Real.log (x : ℝ)) := by
      positivity
    rw [Real.sqrt_le_left hrhs_nn, mul_pow, div_pow, Real.sq_sqrt hx_pos.le, Real.sq_sqrt hlogx_nn]
    rw [div_le_iff₀ (by positivity)]
    have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul1 : Real.log 2 * (x : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hx_le2 hlog2_nn
      linarith
    have hmul2 : 2 * ((2 ^ j : ℕ) : ℝ) * Real.log 2 ≤
        2 * (m : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * ((j : ℝ) * Real.log 2) := by
      have := mul_le_mul_of_nonneg_left hcntR (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
      linarith
    have hmul3 : 2 * (m : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * ((j : ℝ) * Real.log 2) ≤
        2 * (m : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_left hlogx_ge (by positivity)
    have hfinal : Real.log 2 * (x : ℝ) ≤
        2 * (m : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) :=
      le_trans hmul1 (le_trans hmul2 hmul3)
    have heq_rhs : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 / (x : ℝ) * Real.log (x : ℝ) * (2 * (m : ℝ) ^ 2) =
        (2 * (m : ℝ) ^ 2 * ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ)) / (x : ℝ) := by ring
    rw [heq_rhs, le_div_iff₀ hx_pos]
    exact hfinal
  have hle_lim : ENNReal.ofReal c ≤ Filter.liminf (fun x : ℕ => ENNReal.ofReal
      ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
        (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))) Filter.atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) hev
  rw [hlim0] at hle_lim
  have hc_le0 : c ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle_lim bot_le)
  linarith

private lemma dilated_sidon {A : Set ℕ} (hAsid : SidonSum A) :
    let B : Set ℕ := {1, 2} ∪ (fun a => 5 * a) '' (A \ {0})
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      a < b → c < d → b - a = d - c → a = c ∧ b = d := by
  intro B a ha b hb c hc d hd hab hcd hdiff
  have hmem : ∀ z ∈ B, z = 1 ∨ z = 2 ∨ ∃ u ∈ A, 0 < u ∧ z = 5 * u := by
    intro z hz
    rcases hz with (rfl | rfl) | ⟨u, ⟨huA, hu0⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨u, huA, Nat.pos_of_ne_zero hu0, rfl⟩)
  rcases hmem a ha with rfl | rfl | ⟨ua, hua, hua0, rfl⟩ <;>
  rcases hmem b hb with rfl | rfl | ⟨ub, hub, hub0, rfl⟩ <;>
  rcases hmem c hc with rfl | rfl | ⟨uc, huc, huc0, rfl⟩ <;>
  rcases hmem d hd with rfl | rfl | ⟨ud, hud, hud0, rfl⟩ <;>
  try omega
  have hsum : ua + ud = ub + uc := by omega
  rcases hAsid ua hua ud hud ub hub uc huc hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · exact ⟨by omega, by omega⟩

private lemma backward_dir
    (hR : ∀ m : ℕ, 1 ≤ m → ∃ J : ℕ, 1 ≤ J ∧ ¬ ∃ S : Finset ℕ, Good m J S) :
    ∀ A : Set ℕ, A.Infinite → SidonSum A →
      Filter.liminf (fun x : ℕ => ENNReal.ofReal
        ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
          (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))) Filter.atTop = 0 := by
  classical
  intro A _ hAsid
  by_contra hne0
  let f : ℕ → ENNReal := fun x => ENNReal.ofReal
    ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
      (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))
  have hlim_pos : 0 < Filter.liminf f Filter.atTop := pos_iff_ne_zero.mpr hne0
  obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < Filter.liminf f Filter.atTop := by
    by_cases htop : Filter.liminf f Filter.atTop = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · have hr_pos : 0 < (Filter.liminf f Filter.atTop).toReal :=
        ENNReal.toReal_pos hne0 htop
      refine ⟨(Filter.liminf f Filter.atTop).toReal / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
  have hev : ∀ᶠ x : ℕ in Filter.atTop, ENNReal.ofReal c < f x :=
    Filter.eventually_lt_of_lt_liminf hc_lt (by isBoundedDefault)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let X1 : ℕ := max 4 X0
  have hX1_bound : ∀ x : ℕ, X1 ≤ x →
      c ≤ (((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) := by
    intro x hx
    have hlt := hX0 x (le_trans (le_max_right 4 X0) hx)
    have hlt' : c < (((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
        (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2) := by
      by_contra hge; push Not at hge
      have := ENNReal.ofReal_le_ofReal hge
      exact not_lt_of_ge this hlt
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; exact hlt'.le
  let B : Set ℕ := {1, 2} ∪ (fun a => 5 * a) '' (A \ {0})
  have hB_sidon := dilated_sidon hAsid
  let m : ℕ := max 1 (max (5 * X1) (Nat.ceil (6 / c ^ 2)))
  have hm1 : 1 ≤ m := le_max_left _ _
  obtain ⟨J, hJ1, hnoJ⟩ := hR m hm1
  apply hnoJ
  have hfinB : (B ∩ Set.Icc 1 (2 ^ J)).Finite := (Set.finite_Icc 1 (2 ^ J)).subset Set.inter_subset_right
  let S : Finset ℕ := hfinB.toFinset
  have h2J : 2 ≤ 2 ^ J := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ1
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hmem := (Set.Finite.mem_toFinset hfinB).mp hx
    exact Finset.mem_Icc.mpr hmem.2
  · exact (Set.Finite.mem_toFinset hfinB).mpr ⟨Or.inl (Or.inl rfl), by omega, by omega⟩
  · exact (Set.Finite.mem_toFinset hfinB).mpr ⟨Or.inl (Or.inr rfl), by omega, h2J⟩
  · intro a ha b hb c hc d hd hab hcd hdiff
    exact hB_sidon a ((Set.Finite.mem_toFinset hfinB).mp ha).1 b ((Set.Finite.mem_toFinset hfinB).mp hb).1
      c ((Set.Finite.mem_toFinset hfinB).mp hc).1 d ((Set.Finite.mem_toFinset hfinB).mp hd).1 hab hcd hdiff
  · intro j hj1 hjJ
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
    have h2j_le : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hjJ
    by_cases hsmall : 2 ^ j < 5 * X1
    · have h1m : 1 ∈ S.filter (fun x => x ≤ 2 ^ j) := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hfinB).mpr ⟨Or.inl (Or.inl rfl), by omega, by omega⟩, by omega⟩
      have hcard1 : 1 ≤ (S.filter (fun x => x ≤ 2 ^ j)).card :=
        Finset.card_pos.mpr ⟨1, h1m⟩
      have hm_ge : 5 * X1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
      have hm_sq : 5 * X1 ≤ m ^ 2 := by nlinarith
      calc 2 ^ j ≤ 5 * X1 := hsmall.le
        _ ≤ m ^ 2 := hm_sq
        _ = m ^ 2 * 1 * 1 ^ 2 := by ring
        _ ≤ m ^ 2 * j * (S.filter (fun x => x ≤ 2 ^ j)).card ^ 2 := by
            have h1 : m ^ 2 * 1 ≤ m ^ 2 * j := Nat.mul_le_mul_left _ hj1
            have h2 : 1 ^ 2 ≤ (S.filter (fun x => x ≤ 2 ^ j)).card ^ 2 := Nat.pow_le_pow_left hcard1 2
            exact Nat.mul_le_mul h1 h2
    · push Not at hsmall
      set x : ℕ := 2 ^ j / 5
      have hxX1 : X1 ≤ x := by omega
      have hx4 : 4 ≤ x := le_trans (le_max_left 4 X0) hxX1
      have hcard_le : (A ∩ Set.Icc 1 x).ncard ≤ (S.filter (fun y => y ≤ 2 ^ j)).card := by
        have hfinA : (A ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
        rw [Set.ncard_eq_toFinset_card _ hfinA]
        refine Finset.card_le_card_of_injOn (fun a => 5 * a) (fun a ha => ?_) (fun a₁ _ a₂ _ heq => by dsimp only at heq; omega)
        have hmem := (Set.Finite.mem_toFinset hfinA).mp ha
        have ha1 : 1 ≤ a := hmem.2.1
        have hax : a ≤ x := hmem.2.2
        have h5a_le : 5 * a ≤ 2 ^ j := by omega
        exact Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hfinB).mpr ⟨Or.inr ⟨a, ⟨hmem.1, Nat.ne_of_gt ha1⟩, rfl⟩, by dsimp only; omega, by dsimp only; exact le_trans h5a_le h2j_le⟩,
           by dsimp only; exact h5a_le⟩
      have hbd := hX1_bound x hxX1
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
      have hsq : c ^ 2 * (x : ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) := by
        have h1 : c ^ 2 ≤ ((((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hc_pos.le hbd 2
        rw [mul_pow, div_pow, Real.sq_sqrt hx_pos.le, Real.sq_sqrt hlogx_nn] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hx_pos.le
        have heq : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 / (x : ℝ) * Real.log (x : ℝ) * (x : ℝ) =
            ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) := by field_simp [hx_pos.ne']
        linarith
      have hlog_le : Real.log (x : ℝ) ≤ (j : ℝ) := by
        have h1 : Real.log (x : ℝ) ≤ Real.log ((2 ^ j : ℕ) : ℝ) :=
          Real.log_le_log hx_pos (by exact_mod_cast (by omega : x ≤ 2 ^ j))
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
        have h2 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
        linarith
      have h2j_le6x : ((2 ^ j : ℕ) : ℝ) ≤ 6 * (x : ℝ) := by
        have : 2 ^ j ≤ 6 * x := by omega
        exact_mod_cast this
      have hm_ge_c : 6 / c ^ 2 ≤ (m : ℝ) := by
        have h1 : Nat.ceil (6 / c ^ 2) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hm_sq_c : 6 / c ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      have hcardR : ((A ∩ Set.Icc 1 x).ncard : ℝ) ≤ ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hfinalR : ((2 ^ j : ℕ) : ℝ) ≤
          (m : ℝ) ^ 2 * (j : ℝ) * ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 := by
        have h1 : c ^ 2 * (x : ℝ) ≤ ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 * (j : ℝ) := by
          have ha : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) ≤
              ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 * (j : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardR 2) hlog_le hlogx_nn (sq_nonneg _)
          exact le_trans hsq ha
        have h2 : 6 ≤ (m : ℝ) ^ 2 * c ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc_pos)).mp hm_sq_c
        calc ((2 ^ j : ℕ) : ℝ) ≤ 6 * (x : ℝ) := h2j_le6x
          _ ≤ ((m : ℝ) ^ 2 * c ^ 2) * (x : ℝ) := mul_le_mul_of_nonneg_right h2 hx_pos.le
          _ = (m : ℝ) ^ 2 * (c ^ 2 * (x : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ 2 * (((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 * (j : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (m : ℝ) ^ 2 * (j : ℝ) * ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 := by ring
      have hcast_eq : ((m ^ 2 * j * (S.filter (fun y => y ≤ 2 ^ j)).card ^ 2 : ℕ) : ℝ) =
          (m : ℝ) ^ 2 * (j : ℝ) * ((S.filter (fun y => y ≤ 2 ^ j)).card : ℝ) ^ 2 := by
        push_cast; ring
      rw [← hcast_eq] at hfinalR
      exact Nat.cast_le.mp hfinalR

end E1191RootedFiniteAux


theorem Conjectures.Erdos.E1191RootedFiniteCriterion : (by
  classical
  exact
    ((∀ A : Set ℕ, A.Infinite →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      Filter.liminf (fun x : ℕ => ENNReal.ofReal
        ((((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)) *
          (Real.log (x : ℝ)) ^ ((1 : ℝ) / 2))) Filter.atTop = 0) ↔
     (∀ m : ℕ, 1 ≤ m → ∃ J : ℕ, 1 ≤ J ∧
       ¬ ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ J) ∧ 1 ∈ S ∧ 2 ∈ S ∧
         (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
           a < b → c < d → b - a = d - c → a = c ∧ b = d) ∧
         ∀ j : ℕ, 1 ≤ j → j ≤ J →
           2 ^ j ≤ m ^ 2 * j * (S.filter (fun x => x ≤ 2 ^ j)).card ^ 2))) := by
  exact ⟨E1191RootedFiniteAux.forward_dir, E1191RootedFiniteAux.backward_dir⟩
