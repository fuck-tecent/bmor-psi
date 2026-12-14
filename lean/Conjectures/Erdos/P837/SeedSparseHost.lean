import Mathlib

section
namespace ProofMesh.Node_p837_seed_sparse_host_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    (
    ∀ (V : Type) [Fintype V] [DecidableEq V]
        (H : Finset (Finset V)) (D : ℝ),
        3 ≤ Fintype.card V →
        Real.exp 1000 * Real.log (2 * (Fintype.card V : ℝ)) ≤ D →
        (∀ e ∈ H, e.card = 3) →
        (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) →
        (∀ v : V, (1 - Real.exp (-100)) * D ≤ ((H.filter (fun e => v ∈ e)).card : ℝ) ∧
           ((H.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 + Real.exp (-100)) * D) →
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
           ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤
             (1 / 100 : ℝ) * Fintype.card V
    ) → (
    ∀ (V : Type) [Fintype V] [DecidableEq V],
        (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
        ∃ Q : Finset (Finset V),
          (∀ e ∈ Q, e.card = 3) ∧
          (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
          Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
          (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
            (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
          (∀ S : Finset V, 200 < S.card →
            (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
              (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
            ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
    )
  )
section ProofMeshHelpers
/- Matching argument adapted from Juan Pablo Traverso Gianini.
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Full license accompanies the P837 source archive as LICENSE.
Upstream license at https://github.com/jtraverso/pseudorandom-hypergraph-matchings/blob/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f/LICENSE
-/

/- Proof module: P837ProbabilityBasics. -/
section PMCombined0


section PM837Matching0

namespace Pseudorandom

open Finset

section Basic

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

def IsPMF (P : ι → α → ℝ) : Prop := (∀ i a, 0 ≤ P i a) ∧ ∀ i, ∑ a, P i a = 1

def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)

def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω

open Classical in
 
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)

variable {P : ι → α → ℝ}

omit [DecidableEq ι] in
theorem pw_nonneg (hP : IsPMF P) (ω : ι → α) : 0 ≤ pw P ω :=
  prod_nonneg fun i _ => hP.1 i (ω i)

theorem sum_pw (hP : IsPMF P) : ∑ ω, pw P ω = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun i a => P i a)]
  simp [hP.2]

theorem pE_const (hP : IsPMF P) (c : ℝ) : pE P (fun _ => c) = c := by
  unfold pE
  rw [← sum_mul, sum_pw hP, one_mul]

theorem pE_add (f g : (ι → α) → ℝ) : pE P (fun ω => f ω + g ω) = pE P f + pE P g := by
  unfold pE
  rw [← sum_add_distrib]
  congr 1; funext ω; ring

theorem pE_sub (f g : (ι → α) → ℝ) : pE P (fun ω => f ω - g ω) = pE P f - pE P g := by
  unfold pE
  rw [← sum_sub_distrib]
  congr 1; funext ω; ring

theorem pE_const_mul (c : ℝ) (f : (ι → α) → ℝ) : pE P (fun ω => c * f ω) = c * pE P f := by
  unfold pE
  rw [mul_sum]
  congr 1; funext ω; ring

theorem pE_neg (f : (ι → α) → ℝ) : pE P (fun ω => -f ω) = -pE P f := by
  have := pE_const_mul (P := P) (-1) f
  simpa using this

theorem pE_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → α) → ℝ) :
    pE P (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, pE P (f k) := by
  unfold pE
  simp_rw [mul_sum]
  rw [sum_comm]

theorem pE_mono (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pE P f ≤ pE P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hP ω)

theorem pE_mono_supp (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, 0 < pw P ω → f ω ≤ g ω) :
    pE P f ≤ pE P g := by
  refine sum_le_sum fun ω _ => ?_
  rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left (h ω hpos) hpos.le
  · rw [← hzero]; simp

theorem pE_nonneg (hP : IsPMF P) {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE P f := by
  have := pE_mono hP (f := fun _ => (0 : ℝ)) h
  rwa [pE_const hP] at this

theorem pE_prod (g : ι → α → ℝ) :
    pE P (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P i a * g i a := by
  unfold pE pw
  rw [Fintype.prod_sum (fun i a => P i a * g i a)]
  congr 1; funext ω
  rw [prod_mul_distrib]

theorem pE_coord (hP : IsPMF P) (i : ι) (g : α → ℝ) :
    pE P (fun ω => g (ω i)) = ∑ a, P i a * g a := by
  have h := pE_prod (P := P) (fun j a => if j = i then g a else 1)
  have hl : (fun ω : ι → α => ∏ j, (if j = i then g (ω j) else 1)) = fun ω => g (ω i) := by
    funext ω
    rw [prod_ite_eq' univ i (fun j => g (ω j))]
    simp
  simp only [hl] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hP.2 j]
  · simp

theorem pProb_nonneg (hP : IsPMF P) (S : (ι → α) → Prop) : 0 ≤ pProb P S := by
  classical
  unfold pProb
  exact pE_nonneg hP fun ω => by split_ifs <;> norm_num

theorem pProb_le_one (hP : IsPMF P) (S : (ι → α) → Prop) : pProb P S ≤ 1 := by
  classical
  unfold pProb
  calc _ ≤ pE P (fun _ => (1 : ℝ)) := pE_mono hP fun ω => by split_ifs <;> norm_num
    _ = 1 := pE_const hP 1

theorem pProb_mono (hP : IsPMF P) {S T : (ι → α) → Prop} (h : ∀ ω, S ω → T ω) :
    pProb P S ≤ pProb P T := by
  classical
  unfold pProb
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω
  · simp [hs, h ω hs]
  · simp only [hs, if_false]; split_ifs <;> norm_num

theorem pProb_exists_le {κ : Type*} (hP : IsPMF P) (s : Finset κ) (S : κ → (ι → α) → Prop) :
    pProb P (fun ω => ∃ k ∈ s, S k ω) ≤ ∑ k ∈ s, pProb P (S k) := by
  classical
  unfold pProb
  rw [← pE_sum]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · obtain ⟨k, hk, hS⟩ := h
    calc (1 : ℝ) = if S k ω then 1 else 0 := by simp [hS]
      _ ≤ ∑ k ∈ s, if S k ω then (1 : ℝ) else 0 :=
          single_le_sum (f := fun k => if S k ω then (1 : ℝ) else 0)
            (fun k _ => by show (0:ℝ) ≤ if S k ω then 1 else 0; split_ifs <;> norm_num) hk
  · exact sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem pProb_or_le (hP : IsPMF P) (S T : (ι → α) → Prop) :
    pProb P (fun ω => S ω ∨ T ω) ≤ pProb P S + pProb P T := by
  classical
  unfold pProb
  rw [← pE_add]
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω <;> by_cases ht : T ω <;> simp [hs, ht]

theorem pProb_not (hP : IsPMF P) (S : (ι → α) → Prop) :
    pProb P (fun ω => ¬ S ω) = 1 - pProb P S := by
  classical
  unfold pProb
  have h := pE_sub (P := P) (fun _ => (1 : ℝ)) (fun ω => if S ω then 1 else 0)
  rw [pE_const hP] at h
  rw [← h]
  congr 1; funext ω
  by_cases hs : S ω <;> simp [hs]

theorem exists_of_pProb_lt_one (hP : IsPMF P) {S : (ι → α) → Prop} (h : pProb P S < 1) :
    ∃ ω, 0 < pw P ω ∧ ¬ S ω := by
  classical
  by_contra hcon
  push_neg at hcon
  have : pProb P S = 1 := by
    unfold pProb pE
    have : ∑ ω, pw P ω * (if S ω then (1 : ℝ) else 0) = ∑ ω, pw P ω := by
      refine sum_congr rfl fun ω _ => ?_
      rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
      · simp [hcon ω hpos]
      · rw [← hzero]; simp
    rw [this, sum_pw hP]
  linarith

theorem pProb_ge_le_markov (hP : IsPMF P) {f : (ι → α) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) : pProb P (fun ω => t ≤ f ω) ≤ pE P f / t := by
  classical
  rw [le_div_iff₀ ht]
  unfold pProb
  rw [mul_comm, ← pE_const_mul]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · linarith
  · linarith [hf ω]

theorem pProb_eq_pE (S : (ι → α) → Prop) (g : (ι → α) → ℝ) (h1 : ∀ ω, S ω → g ω = 1)
    (h0 : ∀ ω, ¬ S ω → g ω = 0) : pProb P S = pE P g := by
  classical
  unfold pProb
  congr 1; funext ω
  by_cases hs : S ω
  · rw [if_pos hs, h1 ω hs]
  · rw [if_neg hs, h0 ω hs]

theorem pProb_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ∀ i ∈ S, ω i = x i) = ∏ i ∈ S, P i (x i) := by
  classical
  rw [pProb_eq_pE _ (fun ω => ∏ i, (if i ∈ S then (if ω i = x i then (1 : ℝ) else 0) else 1))]
  · rw [pE_prod (fun i a => if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1)]
    have : ∀ i, ∑ a, P i a * (if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1) =
        if i ∈ S then P i (x i) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hP.2 i]
    simp_rw [this]
    rw [prod_ite_mem univ S, univ_inter]
  · intro ω h
    refine prod_eq_one fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · intro ω h
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi, hne])

theorem pProb_not_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ¬ ∀ i ∈ S, ω i = x i) = 1 - ∏ i ∈ S, P i (x i) := by
  rw [pProb_not hP, pProb_cylinder hP]

theorem pProb_congr {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by
  have : S = T := funext fun ω => propext (h ω)
  rw [this]

end Basic

section Transport

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem pE_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (f : (ι → α) → ℝ) :
    pE P f = pE (fun j => P (e.symm j)) (fun ω' => f (ω' ∘ e)) := by
  unfold pE pw
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α)) _ _ fun ω => ?_
  have h1 : (Equiv.arrowCongr e (Equiv.refl α) ω) ∘ e = ω := by
    funext i; simp [Equiv.arrowCongr_apply]
  dsimp only
  rw [h1]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

theorem pProb_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (S : (ι → α) → Prop) :
    pProb P S = pProb (fun j => P (e.symm j)) (fun ω' => S (ω' ∘ e)) := by
  classical
  unfold pProb
  rw [pE_equiv e]

end Transport

end Pseudorandom
end PM837Matching0

section PM837Matching1

namespace Pseudorandom

open Finset

open Nat in
 
theorem exp_le_one_add_add_sq_div (x r : ℝ) (hx : |x| ≤ r) (hr : r < 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - r)) := by
  have hE : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  set a := |x| with ha
  have ha0 : 0 ≤ a := abs_nonneg x
  have ha1 : a < 1 := lt_of_le_of_lt hx hr
  have hG : HasSum (fun n : ℕ => a ^ n) (1 - a)⁻¹ := hasSum_geometric_of_lt_one ha0 ha1
  have hG2 : HasSum (fun n : ℕ => a ^ (n + 2) / 2) (a ^ 2 * (1 - a)⁻¹ / 2) := by
    have := (hG.mul_left (a ^ 2)).div_const 2
    simpa [pow_add, mul_comm] using this
  have hE2 : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2) ! : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range 2, x ^ i / (i ! : ℝ)) :=
    (hasSum_nat_add_iff' 2).mpr hE
  have hle := hasSum_le (fun n => ?_) hE2 hG2
  · simp [Finset.sum_range_succ] at hle
    have h1 : a ^ 2 = x ^ 2 := by rw [ha, sq_abs]
    have h2 : a ^ 2 * (1 - a)⁻¹ / 2 ≤ x ^ 2 / (2 * (1 - r)) := by
      rw [h1, div_le_div_iff₀ (by norm_num) (by linarith), ← div_eq_mul_inv]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    linarith
  · have hf : (2 : ℝ) ≤ ((n + 2) ! : ℝ) := by
      have : 2 ≤ (n + 2) ! := by
        calc 2 = (2 : ℕ) ! := rfl
          _ ≤ (n + 2) ! := Nat.factorial_le (by omega)
      exact_mod_cast this
    have hxa : x ^ (n + 2) ≤ a ^ (n + 2) := by
      rw [ha, ← abs_pow]; exact le_abs_self _
    calc x ^ (n + 2) / ((n + 2) ! : ℝ) ≤ a ^ (n + 2) / ((n + 2) ! : ℝ) := by
          gcongr
      _ ≤ a ^ (n + 2) / 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hf

theorem coord_exp_bound {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (M : α → ℝ) (c L lam q : ℝ) (R : Finset α)
    (hgap : ∀ a b, |M a - M b| ≤ c) (hR : ∀ a b, a ∉ R → b ∉ R → M a = M b)
    (hq : ∑ a ∈ R, p a ≤ q) (hcL : c ≤ L) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    ∑ a, p a * Real.exp (lam * (M a - ∑ b, p b * M b)) ≤
      Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
  classical
  set m := ∑ b, p b * M b with hm
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hgap (Classical.arbitrary _) (Classical.arbitrary _))
  have hY : ∀ a, |M a - m| ≤ c := by
    intro a
    have : M a - m = ∑ b, p b * (M a - M b) := by
      rw [hm]; simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul]
    rw [this]
    calc |∑ b, p b * (M a - M b)| ≤ ∑ b, |p b * (M a - M b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, p b * c := sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (hp0 b)]
          exact mul_le_mul_of_nonneg_left (hgap a b) (hp0 b)
      _ = c := by rw [← sum_mul, hp1, one_mul]
  have hK : 0 < 1 - lam * L := by linarith
  
  have hvar : ∑ a, p a * (M a - m) ^ 2 ≤ q * c ^ 2 := by
    have hdecomp : ∀ x : ℝ, ∑ a, p a * (M a - x) ^ 2 =
        ∑ a, p a * (M a - m) ^ 2 + (m - x) ^ 2 := by
      intro x
      have h0 : ∑ a, p a * (M a - m) = 0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
      have : ∀ a, p a * (M a - x) ^ 2 =
          p a * (M a - m) ^ 2 + 2 * (m - x) * (p a * (M a - m)) + (m - x) ^ 2 * p a := by
        intro a; ring
      simp_rw [this]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, ← mul_sum, hp1]; ring
    by_cases hex : ∃ b0, b0 ∉ R
    · obtain ⟨b0, hb0⟩ := hex
      have := hdecomp (M b0)
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * (M a - M b0) ^ 2 := by
            rw [this]; nlinarith [sq_nonneg (m - M b0)]
        _ ≤ ∑ a, if a ∈ R then p a * c ^ 2 else 0 := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with ha
            · apply mul_le_mul_of_nonneg_left _ (hp0 a)
              have := hgap a b0
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
            · rw [hR a b0 ha hb0]; simp
        _ = (∑ a ∈ R, p a) * c ^ 2 := by
            rw [← sum_filter, sum_mul]; simp
        _ ≤ q * c ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg c)
    · push_neg at hex
      have hR1 : ∑ a ∈ R, p a = 1 := by
        rw [← hp1]; congr 1; ext a; simp [hex a]
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * c ^ 2 := sum_le_sum fun a _ => by
            apply mul_le_mul_of_nonneg_left _ (hp0 a)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY a) 2
        _ = c ^ 2 := by rw [← sum_mul, hp1, one_mul]
        _ ≤ q * c ^ 2 := by
            have : 1 ≤ q := hR1 ▸ hq
            nlinarith [sq_nonneg c]
  have hpt : ∀ a, Real.exp (lam * (M a - m)) ≤
      1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)) := by
    intro a
    apply exp_le_one_add_add_sq_div _ _ _ hlamL
    rw [abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left ((hY a).trans hcL) hlam
  calc ∑ a, p a * Real.exp (lam * (M a - m))
      ≤ ∑ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L))) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hp0 a)
    _ = 1 + lam * ∑ a, p a * (M a - m) +
          lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have : ∀ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)))
            = p a + lam * (p a * (M a - m)) +
              lam ^ 2 / (2 * (1 - lam * L)) * (p a * (M a - m) ^ 2) := by
          intro a; ring
        simp_rw [this]
        rw [sum_add_distrib, sum_add_distrib, hp1, ← mul_sum, ← mul_sum]
    _ = 1 + lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have h0 : ∑ a, p a * (M a - m) = 0 := by
          simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
        rw [h0]; ring
    _ ≤ 1 + lam ^ 2 / (2 * (1 - lam * L)) * (q * c ^ 2) := by
        gcongr
    _ ≤ Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
        have := Real.add_one_le_exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L)))
        rw [div_mul_eq_mul_div] at *
        linarith

section Coord

variable {α : Type*}

def CoordGap {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i ω a b, |f (Function.update ω i a) - f (Function.update ω i b)| ≤ c i

def CoordRare {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (R : ι → Finset α) : Prop :=
  ∀ i ω a b, a ∉ R i → b ∉ R i → f (Function.update ω i a) = f (Function.update ω i b)

theorem CoordGap.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {c : Fin (n + 1) → ℝ}
    (h : CoordGap f c) (b : α) :
    CoordGap (fun ω => f (Fin.cons b ω)) (fun i => c i.succ) := by
  intro i ω a a'
  have := h i.succ (Fin.cons b ω) a a'
  simpa [← Fin.cons_update] using this

theorem CoordRare.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {R : Fin (n + 1) → Finset α}
    (h : CoordRare f R) (b : α) :
    CoordRare (fun ω => f (Fin.cons b ω)) (fun i => R i.succ) := by
  intro i ω a a' ha ha'
  have := h i.succ (Fin.cons b ω) a a' ha ha'
  simpa [← Fin.cons_update] using this

theorem CoordGap.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {c : ι → ℝ}
    (h : CoordGap f c) : CoordGap (fun ω => -f ω) c := by
  intro i ω a b
  have := h i ω a b
  rw [← abs_neg]; convert this using 2; ring

theorem CoordRare.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {R : ι → Finset α}
    (h : CoordRare f R) : CoordRare (fun ω => -f ω) R := by
  intro i ω a b ha hb
  simp [h i ω a b ha hb]

end Coord

section Rec

variable {α : Type*} [Fintype α]

def rmean : {n : ℕ} → (Fin n → α → ℝ) → ((Fin n → α) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | _ + 1, P, f => ∑ a, P 0 a * rmean (fun i => P i.succ) (fun ω => f (Fin.cons a ω))

theorem rmean_eq_pE : ∀ {n : ℕ} (P : Fin n → α → ℝ) (f : (Fin n → α) → ℝ),
    rmean P f = pE P f
  | 0, P, f => by
    simp only [rmean, pE, pw, univ_eq_empty, prod_empty, one_mul]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1, P, f => by
    simp only [rmean]
    simp_rw [rmean_eq_pE]
    unfold pE
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => α) (fun x => pw P (Fin.cons x.1 x.2) *
      f (Fin.cons x.1 x.2)) _ (fun x => rfl)]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [pw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem IsPMF.tail {n : ℕ} {P : Fin (n + 1) → α → ℝ} (hP : IsPMF P) :
    IsPMF (fun i : Fin n => P i.succ) :=
  ⟨fun _ a => hP.1 _ a, fun _ => hP.2 _⟩

theorem rmean_mgf_le : ∀ {n : ℕ} (P : Fin n → α → ℝ) (_hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam : ℝ)
    (_hcL : ∀ i, c i ≤ L) (_hf : CoordGap f c) (_hfR : CoordRare f R)
    (_hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (_hlam : 0 ≤ lam) (_hlamL : lam * L < 1),
    rmean P (fun ω => Real.exp (lam * (f ω - rmean P f))) ≤
      Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L)))
  | 0, P, _, f, c, q, R, L, lam, _, _, _, _, _, _ => by
    simp [rmean]
  | n + 1, P, hP, f, c, q, R, L, lam, hcL, hf, hfR, hq, hlam, hlamL => by
    set P' : Fin n → α → ℝ := fun i => P i.succ
    set M : α → ℝ := fun b => rmean P' (fun ω => f (Fin.cons b ω)) with hM
    have hmean : rmean P f = ∑ a, P 0 a * M a := rfl
    set K := 2 * (1 - lam * L)
    set V' := ∑ i : Fin n, q i.succ * (c i.succ) ^ 2
    have hstep : ∀ b, rmean P' (fun ω => Real.exp (lam * (f (Fin.cons b ω) -
        rmean P f))) ≤ Real.exp (lam * (M b - rmean P f)) *
          Real.exp (lam ^ 2 * V' / K) := by
      intro b
      have hsplit : (fun ω => Real.exp (lam * (f (Fin.cons b ω) - rmean P f))) =
          fun ω => Real.exp (lam * (M b - rmean P f)) *
            Real.exp (lam * (f (Fin.cons b ω) - M b)) := by
        funext ω
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit, rmean_eq_pE, pE_const_mul, ← rmean_eq_pE]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact rmean_mgf_le P' hP.tail _ (fun i => c i.succ) (fun i => q i.succ)
        (fun i => R i.succ) L lam (fun i => hcL i.succ) (hf.tail b) (hfR.tail b)
        (fun i => hq i.succ) hlam hlamL
    have hgap : ∀ a b, |M a - M b| ≤ c 0 := by
      intro a b
      simp only [hM]
      rw [rmean_eq_pE, rmean_eq_pE, ← pE_sub]
      have hb : ∀ ω, |f (Fin.cons a ω) - f (Fin.cons b ω)| ≤ c 0 := by
        intro ω
        have := hf 0 (Fin.cons a ω) a b
        simpa [Fin.update_cons_zero] using this
      rw [abs_le]
      constructor
      · have := pE_mono hP.tail (f := fun _ => -c 0)
          (g := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).1)
        rwa [pE_const hP.tail] at this
      · have := pE_mono hP.tail (g := fun _ => c 0)
          (f := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).2)
        rwa [pE_const hP.tail] at this
    have hRM : ∀ a b, a ∉ R 0 → b ∉ R 0 → M a = M b := by
      intro a b ha hb
      simp only [hM]
      congr 1; funext ω
      have := hfR 0 (Fin.cons a ω) a b ha hb
      simpa [Fin.update_cons_zero] using this
    calc rmean P (fun ω => Real.exp (lam * (f ω - rmean P f)))
        = ∑ a, P 0 a * rmean P' (fun ω => Real.exp (lam *
            (f (Fin.cons a ω) - rmean P f))) := rfl
      _ ≤ ∑ a, P 0 a * (Real.exp (lam * (M a - rmean P f)) *
            Real.exp (lam ^ 2 * V' / K)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hP.1 0 a)
      _ = (∑ a, P 0 a * Real.exp (lam * (M a - ∑ b, P 0 b * M b))) *
            Real.exp (lam ^ 2 * V' / K) := by
          rw [sum_mul, hmean]; congr 1; funext a; ring
      _ ≤ Real.exp (lam ^ 2 * (q 0 * c 0 ^ 2) / K) * Real.exp (lam ^ 2 * V' / K) := by
          gcongr
          exact coord_exp_bound (P 0) (hP.1 0) (hP.2 0) M (c 0) L lam (q 0) (R 0) hgap hRM
            (hq 0) (hcL 0) hlam hlamL
      _ = _ := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          simp only [K, V']
          ring

end Rec

section Tail

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem pE_tail_le_of_lam_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam t : ℝ)
    (hcL : ∀ i, c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(lam * t) + lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
  classical
  have hind : ∀ ω, (if t ≤ f ω - pE P f then (1 : ℝ) else 0) ≤
      Real.exp (-(lam * t)) * Real.exp (lam * (f ω - pE P f)) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      nlinarith
    · exact (Real.exp_pos _).le
  unfold pProb
  calc _ ≤ pE P (fun ω => Real.exp (-(lam * t)) *
        Real.exp (lam * (f ω - pE P f))) := pE_mono hP hind
    _ = Real.exp (-(lam * t)) * pE P (fun ω => Real.exp (lam * (f ω - pE P f))) :=
        pE_const_mul _ _
    _ ≤ Real.exp (-(lam * t)) *
          Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
        gcongr
        have := rmean_mgf_le P hP f c q R L lam hcL hf hfR hq hlam hlamL
        simp only [rmean_eq_pE] at this
        exact this
    _ = _ := (Real.exp_add _ _).symm

theorem pE_upper_tail_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set V := ∑ i, q i * c i ^ 2 with hVdef
  have hq0 : ∀ i, 0 ≤ q i := fun i => (sum_nonneg fun a _ => hP.1 i a).trans (hq i)
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
  have hcL : ∀ i, c i ≤ L := fun i => (hc i).2
  rcases hV0.lt_or_eq with hV | hV
  · have hD : 0 < V + L * t := by positivity
    set lam := t / (V + L * t)
    have hlam : 0 ≤ lam := by positivity
    have hlamL : lam * L < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hD]; nlinarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L lam t hcL hf hfR hq hlam hlamL).trans
      (le_of_eq (congrArg Real.exp ?_))
    have h1 : 1 - lam * L = V / (V + L * t) := by
      simp only [lam]; field_simp; ring
    rw [h1]
    simp only [lam]
    field_simp
    ring
  · have hlamL : 1 / (2 * L) * L < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L (1 / (2 * L)) t hcL hf hfR hq
      (by positivity) hlamL).trans (le_of_eq (congrArg Real.exp ?_))
    rw [← hVdef, ← hV]
    field_simp
    ring

theorem pE_upper_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set e := Fintype.equivFin ι
  rw [pProb_equiv e, pE_equiv e]
  have hP' : IsPMF (fun j => P (e.symm j)) := ⟨fun j a => hP.1 _ a, fun j => hP.2 _⟩
  have hV : ∑ i, q i * c i ^ 2 = ∑ j, q (e.symm j) * c (e.symm j) ^ 2 :=
    (Fintype.sum_equiv e.symm _ _ (fun j => rfl)).symm
  rw [hV]
  apply pE_upper_tail_fin _ hP' (fun ω' => f (ω' ∘ e)) (fun j => c (e.symm j))
    (fun j => q (e.symm j)) (fun j => R (e.symm j)) L hL (fun j => hc _) _ _
    (fun j => hq _) t ht
  · intro j ω' a b
    have := hf (e.symm j) (ω' ∘ e) a b
    simpa [Function.update_comp_equiv] using this
  · intro j ω' a b ha hb
    have := hfR (e.symm j) (ω' ∘ e) a b ha hb
    simpa [Function.update_comp_equiv] using this

theorem pE_lower_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ pE P f - f ω) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  have h := pE_upper_tail P hP (fun ω => -f ω) c q R L hL hc hf.neg hfR.neg hq t ht
  rw [pE_neg] at h
  convert h using 3
  constructor <;> intro h' <;> linarith

end Tail

end Pseudorandom
end PM837Matching1

section PM837Matching2

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def degree (H : Finset (Finset V)) (v : V) : ℕ := (H.filter (fun e => v ∈ e)).card

def codegree (H : Finset (Finset V)) (u v : V) : ℕ :=
  (H.filter (fun e => u ∈ e ∧ v ∈ e)).card

def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def weight (ω : Finset V → ℝ) (X : Finset (Finset V)) : ℝ := ∑ e ∈ X, ω e

end Pseudorandom
end PM837Matching2
end PMCombined0

/- Proof module: P837MatchingContract. -/
section PMCombined1

namespace P837Contracts

def Matching : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (D : ℝ),
    3 ≤ Fintype.card V →
    Real.exp 1000 * Real.log (2 * (Fintype.card V : ℝ)) ≤ D →
    (∀ e ∈ H, e.card = 3) →
    (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) →
    (∀ v : V, (1 - Real.exp (-100)) * D ≤ ((H.filter (fun e => v ∈ e)).card : ℝ) ∧
       ((H.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 + Real.exp (-100)) * D) →
    ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
       ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤
         (1 / 100 : ℝ) * Fintype.card V

end P837Contracts
end PMCombined1

/- Proof module: PairCoreLite. -/
section PMCombined2

namespace P837Pair

abbrev VPair (V : Type*) := {p : Finset V // p.card = 2}

variable {V : Type*} [DecidableEq V]

private def pairEmbedding (t : Finset V) : ↥(t.powersetCard 2) ↪ VPair V :=
  ⟨fun x => ⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
    fun x y h => Subtype.ext (congrArg (fun p : VPair V => p.val) h)⟩

def pairEdge (t : Finset V) : Finset (VPair V) :=
  (t.powersetCard 2).attach.map (pairEmbedding t)

theorem mem_pairEdge (p : VPair V) (t : Finset V) :
    p ∈ pairEdge t ↔ p.val ⊆ t := by
  unfold pairEdge
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    have hx' : x.val = p.val := congrArg (fun p : VPair V => p.val) hx
    rw [← hx']
    exact (Finset.mem_powersetCard.mp x.property).1
  · intro h
    let x : ↥(t.powersetCard 2) := ⟨p.val, Finset.mem_powersetCard.mpr ⟨h,p.property⟩⟩
    exact Finset.mem_map.mpr ⟨x,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem card_pairEdge (t : Finset V) :
    (pairEdge t).card = t.card.choose 2 := by
  simp [pairEdge, Finset.card_powersetCard]

private theorem triple_eq_of_two_pairs {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3)
    {p q : VPair V} (hp : p.val ⊆ t) (hq : q.val ⊆ t)
    (hp' : p.val ⊆ u) (hq' : q.val ⊆ u) (hpq : p ≠ q) : t = u := by
  have hpu : p.val ⊆ p.val ∪ q.val := Finset.subset_union_left
  have hqu : q.val ⊆ p.val ∪ q.val := Finset.subset_union_right
  have hne : p.val ≠ p.val ∪ q.val := by
    intro he
    have hh : q.val ⊆ p.val := by rwa [← he] at hqu
    apply hpq
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le hh (by rw [p.property,q.property])).symm
  have hlt : p.val.card < (p.val ∪ q.val).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hpu,hne⟩)
  have hcard : 3 ≤ (p.val ∪ q.val).card := by rw [p.property] at hlt; omega
  have he₁ : p.val ∪ q.val = t :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hp hq) (by simpa only [ht] using hcard)
  have he₂ : p.val ∪ q.val = u :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hp' hq') (by simpa only [hu] using hcard)
  exact he₁.symm.trans he₂

theorem pairEdge_linear {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3) (hne : t ≠ u) :
    (pairEdge t ∩ pairEdge u).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  exact hne (triple_eq_of_two_pairs ht hu
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hp).1)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hq).1)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hp).2)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hq).2) hpq)

private theorem pairEdge_inj {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3)
    (h : pairEdge t = pairEdge u) : t = u := by
  by_contra hne
  have hlin := pairEdge_linear ht hu hne
  rw [←h,Finset.inter_self,card_pairEdge,ht] at hlin
  norm_num at hlin

def host (T : Finset (Finset V)) : Finset (Finset (VPair V)) := T.image pairEdge

theorem host_uniform (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) :
    ∀ e ∈ host T, e.card = 3 := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  rw [card_pairEdge,hT t ht]
  decide

theorem host_linear (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) :
    ∀ e ∈ host T, ∀ f ∈ host T, e ≠ f → (e∩f).card ≤ 1 := by
  intro e he f hf hne
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf
  exact pairEdge_linear (hT t ht) (hT u hu) (fun h => hne (congrArg pairEdge h))

def pairDegree (T : Finset (Finset V)) (p : VPair V) : ℕ :=
  (T.filter (fun t => p.val ⊆ t)).card

theorem degree_identity (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) (p : VPair V) :
    ((host T).filter (fun e => p ∈ e)).card = pairDegree T p := by
  have he : (host T).filter (fun e => p ∈ e) = (T.filter (fun t => p.val ⊆ t)).image pairEdge := by
    ext e
    simp only [host,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp⟩
      exact ⟨t,⟨ht,(mem_pairEdge _ _).mp hp⟩,rfl⟩
    · rintro ⟨t,⟨ht,hp⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,(mem_pairEdge _ _).mpr hp⟩
  rw [he]
  apply Finset.card_image_of_injOn
  intro t ht u hu hh
  have ht' : t ∈ T.filter (fun t => p.val ⊆ t) := ht
  have hu' : u ∈ T.filter (fun t => p.val ⊆ t) := hu
  exact pairEdge_inj (hT t (Finset.mem_filter.mp ht').1) (hT u (Finset.mem_filter.mp hu').1) hh

def decode (T : Finset (Finset V)) (M : Finset (Finset (VPair V))) : Finset (Finset V) :=
  T.filter (fun t => pairEdge t ∈ M)

theorem host_decode (T : Finset (Finset V)) (M : Finset (Finset (VPair V))) (hM : M ⊆ host T) :
    host (decode T M) = M := by
  ext e
  constructor
  · intro he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ht).2
  · intro he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hM he)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩,rfl⟩

theorem decode_card (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M : Finset (Finset (VPair V))) (hM : M ⊆ host T) :
    (decode T M).card = M.card := by
  have hcard : (host (decode T M)).card = (decode T M).card := by
    apply Finset.card_image_of_injOn
    intro t ht u hu hh
    have ht' : t ∈ decode T M := ht
    have hu' : u ∈ decode T M := hu
    exact pairEdge_inj (hT t (Finset.mem_filter.mp ht').1) (hT u (Finset.mem_filter.mp hu').1) hh
  simpa only [host_decode T M hM] using hcard.symm

def Matching (M : Finset (Finset (VPair V))) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem decode_degree_le_one (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M : Finset (Finset (VPair V))) (h : Matching M) (p : VPair V) :
    pairDegree (decode T M) p ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨htd,htp⟩ := Finset.mem_filter.mp ht
  obtain ⟨hud,hup⟩ := Finset.mem_filter.mp hu
  obtain ⟨htT,htM⟩ := Finset.mem_filter.mp htd
  obtain ⟨huT,huM⟩ := Finset.mem_filter.mp hud
  by_contra hne
  have he : pairEdge t ≠ pairEdge u := fun heq => hne (pairEdge_inj (hT t htT) (hT u huT) heq)
  exact (Finset.disjoint_left.mp (h _ htM _ huM he)) ((mem_pairEdge _ _).mpr htp) ((mem_pairEdge _ _).mpr hup)

theorem decoded_union (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M N : Finset (Finset (VPair V))) (hM : M ⊆ host T) (hN : N ⊆ host T)
    (hm : Matching M) (hn : Matching N) (hdis : Disjoint M N) :
    let U := decode T M ∪ decode T N
    U ⊆ T ∧ U.card = M.card + N.card ∧ ∀ p, pairDegree U p ≤ 2 := by
  have hd : Disjoint (decode T M) (decode T N) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact (Finset.disjoint_left.mp hdis) (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
  refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd,decode_card T hT M hM,decode_card T hT N hN]
  · intro p
    have h₁ := decode_degree_le_one T hT M hm p
    have h₂ := decode_degree_le_one T hT N hn p
    unfold pairDegree at h₁ h₂ ⊢
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    · omega
    · exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

end P837Pair


end PMCombined2

/- Proof module: PairCountVerified. -/
section PMCombined3

namespace P837Pair
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_vertices : Fintype.card (VPair V) = (Fintype.card V).choose 2 := by
  classical
  rw [Fintype.card_subtype]
  have he : Finset.univ.filter (fun p : Finset V => p.card = 2) =
      (Finset.univ : Finset V).powersetCard 2 := by
    ext p
    simp [Finset.mem_powersetCard]
  rw [he,Finset.card_powersetCard,Finset.card_univ]

noncomputable def uncovered (M : Finset (Finset (VPair V))) : Finset (VPair V) := by
  classical
  exact Finset.univ.filter (fun p => ∀ e ∈ M, p ∉ e)

theorem matching_count (M : Finset (Finset (VPair V))) (hm : Matching M)
    (hcard : ∀ e ∈ M, e.card = 3) :
    (uncovered M).card + 3*M.card = Fintype.card (VPair V) := by
  classical
  have hpair : (↑M : Set (Finset (VPair V))).PairwiseDisjoint id := by
    intro e he f hf hef
    exact hm e he f hf hef
  have hc : (M.biUnion id).card = 3*M.card := by
    rw [Finset.card_biUnion hpair]
    calc
      (∑ e ∈ M, (id e).card) = ∑ _e ∈ M, (3 : ℕ) :=
        Finset.sum_congr rfl (fun e he => hcard e he)
      _ = _ := by simp [mul_comm]
  have he : M.biUnion id = Finset.univ.filter (fun p => ¬ ∀ e ∈ M, p ∉ e) := by
    ext p
    simp [Finset.mem_biUnion]
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (VPair V))) (fun p => ∀ e ∈ M, p ∉ e)
  simpa only [uncovered,←he,hc,Finset.card_univ] using hs

theorem many_from_two_matchings (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M N : Finset (Finset (VPair V))) (hM : M ⊆ host T) (hN : N ⊆ host T)
    (hm : Matching M) (hn : Matching N) (hdis : Disjoint M N)
    (hcM : ((uncovered M).card:ℝ) ≤ (1/100:ℝ)*Fintype.card (VPair V))
    (hcN : ((uncovered N).card:ℝ) ≤ (1/100:ℝ)*Fintype.card (VPair V)) :
    ∃ U ⊆ T, (∀ p, pairDegree U p ≤ 2) ∧
      (33/100:ℝ)*(Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1) ≤ U.card := by
  obtain ⟨hsub,hcount,hdegree⟩ := decoded_union T hT M N hM hN hm hn hdis
  refine ⟨_,hsub,hdegree,?_⟩
  have c₁ := matching_count M hm (fun e he => host_uniform T hT e (hM he))
  have c₂ := matching_count N hn (fun e he => host_uniform T hT e (hN he))
  have c₁' : ((uncovered M).card:ℝ)+3*(M.card:ℝ) = Fintype.card (VPair V) := by exact_mod_cast c₁
  have c₂' : ((uncovered N).card:ℝ)+3*(N.card:ℝ) = Fintype.card (VPair V) := by exact_mod_cast c₂
  rw [hcount,Nat.cast_add]
  have hc : (66/100:ℝ)*Fintype.card (VPair V) ≤ (M.card:ℝ)+(N.card:ℝ) := by
    linarith only [hcM,hcN,c₁',c₂']
  rw [card_vertices (V := V),Nat.cast_choose_two] at hc
  calc
    _ = (66/100:ℝ)*((Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1)/2) := by ring
    _ ≤ _ := hc

theorem cardinal_after_small_deletion {U W : Finset (Finset V)} (hW : W ⊆ U)
    (B : ℝ) (hB : ((U \ W).card:ℝ) ≤ B) (L : ℝ) (hL : L ≤ U.card) :
    L - B ≤ W.card := by
  have hcount := Finset.card_sdiff_of_subset hW
  have hle := Finset.card_le_card hW
  have hcount' : ((U \ W).card:ℝ) = (U.card:ℝ) - (W.card:ℝ) := by
    rw [hcount,Nat.cast_sub hle]
  linarith only [hB,hL,hcount']

end P837Pair

end PMCombined3

/- Proof module: PairTwoRound. -/
section PMCombined4

namespace P837SparseHost
open Finset Pseudorandom P837Pair

variable {A : Type*} [DecidableEq A]

lemma matching_degree_le_one (M : Finset (Finset A)) (hm : Pseudorandom.IsMatching M) (v : A) :
    Pseudorandom.degree M v ≤ 1 := by
  unfold Pseudorandom.degree
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨he, hev⟩ := Finset.mem_filter.mp he
  obtain ⟨hf, hfv⟩ := Finset.mem_filter.mp hf
  by_contra hne
  exact (Finset.disjoint_left.mp (hm e he f hf hne)) hev hfv

lemma degree_sdiff_add (H M : Finset (Finset A)) (hM : M ⊆ H) (v : A) :
    Pseudorandom.degree (H \ M) v + Pseudorandom.degree M v = Pseudorandom.degree H v := by
  unfold Pseudorandom.degree
  have hsub : M.filter (fun e => v ∈ e) ⊆ H.filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hM he, hv⟩
  have hdf : (H \ M).filter (fun e => v ∈ e) =
      (H.filter (fun e => v ∈ e)) \ (M.filter (fun e => v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hdf]
  exact Finset.card_sdiff_add_card_eq_card hsub

variable {V : Type} [Fintype V] [DecidableEq V]

theorem two_matchings_of_near_pair_degrees (matchLaw : P837Contracts.Matching)
    (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) (D : ℝ)
    (hN : 3 ≤ Fintype.card (VPair V))
    (hD : Real.exp 1000 * Real.log (2 * (Fintype.card (VPair V) : ℝ)) ≤ D)
    (hbuffer : 2 ≤ Real.exp (-100) * D)
    (hdeg : ∀ p : VPair V,
      (1 - Real.exp (-100)/2) * D ≤ (pairDegree T p : ℝ) ∧
      (pairDegree T p : ℝ) ≤ (1 + Real.exp (-100)/2) * D) :
    ∃ U ⊆ T, (∀ p, pairDegree U p ≤ 2) ∧
      (33/100 : ℝ) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ)-1) ≤ U.card := by
  classical
  let H := host T
  let τ := Real.exp (-100)
  have hτ : 0 < τ := Real.exp_pos _
  have hD0 : 0 ≤ D := by
    by_contra hn
    have hh := mul_neg_of_pos_of_neg hτ (lt_of_not_ge hn)
    change 2 ≤ τ * D at hbuffer
    linarith only [hh, hbuffer]
  have hdH (p : VPair V) : Pseudorandom.degree H p = pairDegree T p := degree_identity T hT p
  have hu : Pseudorandom.IsUniform H 3 := host_uniform T hT
  have hl : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1 := host_linear T hT
  have hnear (p : VPair V) :
      (1 - Real.exp (-100)) * D ≤ (Pseudorandom.degree H p : ℝ) ∧
        (Pseudorandom.degree H p : ℝ) ≤ (1 + Real.exp (-100)) * D := by
    rw [hdH]
    have hp := hdeg p
    have hmul := mul_nonneg (Real.exp_pos (-100)).le hD0
    constructor <;> nlinarith only [hp.1, hp.2, hmul]
  obtain ⟨M, hM, hm, hcM⟩ := matchLaw (VPair V) H D hN hD hu hl hnear
  let H' := H \ M
  have hsub : H' ⊆ H := Finset.sdiff_subset
  have hu' : Pseudorandom.IsUniform H' 3 := fun e he => hu e (hsub he)
  have hl' : ∀ e ∈ H', ∀ f ∈ H', e ≠ f → (e ∩ f).card ≤ 1 :=
    fun e he f hf hne => hl e (hsub he) f (hsub hf) hne
  have hnear' (p : VPair V) :
      (1 - Real.exp (-100)) * D ≤ (Pseudorandom.degree H' p : ℝ) ∧
        (Pseudorandom.degree H' p : ℝ) ≤ (1 + Real.exp (-100)) * D := by
    have hsum : (Pseudorandom.degree H' p : ℝ) + (Pseudorandom.degree M p : ℝ) =
        (Pseudorandom.degree H p : ℝ) := by exact_mod_cast degree_sdiff_add H M hM p
    have hdM : (Pseudorandom.degree M p : ℝ) ≤ 1 := by
      exact_mod_cast matching_degree_le_one M hm p
    have hdM0 : (0 : ℝ) ≤ (Pseudorandom.degree M p : ℝ) := by positivity
    have hp := hdeg p
    rw [← hdH] at hp
    constructor
    · nlinarith only [hsum, hdM, hp.1, hbuffer]
    · linarith only [hsum, hdM0, (hnear p).2]
  obtain ⟨N, hN', hn, hcN⟩ := matchLaw (VPair V) H' D hN hD hu' hl' hnear'
  have hdis : Disjoint M N := by
    exact Finset.disjoint_left.mpr (fun e heM heN => (Finset.mem_sdiff.mp (hN' heN)).2 heM)
  have hcoveredM : ((uncovered M).card:ℝ) ≤ (1/100:ℝ)*Fintype.card (VPair V) := by
    simpa only [uncovered] using hcM
  have hcoveredN : ((uncovered N).card:ℝ) ≤ (1/100:ℝ)*Fintype.card (VPair V) := by
    simpa only [uncovered] using hcN
  exact many_from_two_matchings T hT M N hM (hN'.trans hsub) hm hn hdis hcoveredM hcoveredN
end P837SparseHost

end PMCombined4

/- Proof module: P837Moments2. -/
section PMCombined5

namespace P837Moments

open scoped BigOperators
open Pseudorandom

def bernoulli {E : Type*} (p : ℝ) (_ : E) (b : Bool) : ℝ :=
  if b then p else 1-p

theorem bernoulli_isPMF {E : Type*} [Fintype E] (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsPMF (bernoulli (E:=E) p) := by
  refine ⟨?_,?_⟩
  · intro i b
    cases b <;> simp [bernoulli, hp₀, sub_nonneg.mpr hp₁]
  · intro i
    simp [bernoulli,Fintype.univ_bool]

section Cylinder

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem present_probability (A : Finset E) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    pProb (bernoulli p) (fun ω => ∀ e ∈ A, ω e = true) = p^A.card := by
  rw [pProb_cylinder (bernoulli_isPMF p hp₀ hp₁) A (fun _ => true)]
  simp [bernoulli]

end Cylinder

section Induced

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Outcome (V : Type*) := Finset V → Bool

def inducedSample (S : Finset V) (ω : Outcome V) : Finset (Finset V) :=
  (S.powersetCard 3).filter (fun e => ω e = true)

def mark (S : Finset V) (t : ℕ) (ω : Outcome V) : Finset (Finset (Finset V)) :=
  ((S.powersetCard 3).powersetCard t).filter (fun A => ∀ e ∈ A, ω e = true)

def witnessCount (V : Type*) [Fintype V] [DecidableEq V] (s t : ℕ) (ω : Outcome V) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset V).powersetCard s, (mark S t ω).card

private theorem mark_indicator (S : Finset V) (t : ℕ) (ω : Outcome V) :
    ((mark S t ω).card:ℝ) =
      ∑ A ∈ (S.powersetCard 3).powersetCard t, (if ∀ e ∈ A, ω e = true then (1:ℝ) else 0) := by
  rw [←Finset.sum_filter]
  simp [mark]

theorem witness_count_expectation (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s t : ℕ) :
    pE (bernoulli (E:=Finset V) p) (fun ω => (witnessCount V s t ω:ℝ)) =
      ((Fintype.card V).choose s:ℝ) * ((s.choose 3).choose t:ℝ) * p^t := by
  classical
  simp only [witnessCount,Nat.cast_sum,mark_indicator]
  rw [pE_sum]
  calc
    _ = ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
         ((s.choose 3).choose t:ℝ) * p^t := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [pE_sum]
        have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
        calc
          _ = ∑ A ∈ (S.powersetCard 3).powersetCard t,p^t := by
            apply Finset.sum_congr rfl
            intro A hA
            have he : pE (bernoulli p)
                (fun ω => if ∀ e ∈ A, ω e = true then (1:ℝ) else 0) =
                pProb (bernoulli p) (fun ω => ∀ e ∈ A, ω e = true) := by
              unfold pProb
              congr 1
              funext ω
              by_cases hh : ∀ e ∈ A, ω e = true <;> simp [hh]
            rw [he,present_probability A p hp₀ hp₁,(Finset.mem_powersetCard.mp hA).2]
          _ = _ := by
            simp [Finset.card_powersetCard,hcard,nsmul_eq_mul]
    _ = _ := by simp [Finset.card_powersetCard,nsmul_eq_mul,mul_assoc]

theorem induced_bad_probability (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s t : ℕ) :
    pProb (bernoulli (E:=Finset V) p) (fun ω =>
      ∃ S : Finset V, S.card = s ∧ t ≤ (inducedSample S ω).card) ≤
    ((Fintype.card V).choose s:ℝ) * ((s.choose 3).choose t:ℝ) * p^t := by
  classical
  rw [← witness_count_expectation p hp₀ hp₁ s t]
  unfold pProb
  apply pE_mono (bernoulli_isPMF p hp₀ hp₁)
  intro ω
  by_cases h : ∃ S : Finset V, S.card = s ∧ t ≤ (inducedSample S ω).card
  · rw [if_pos h]
    obtain ⟨S,hS,hSt⟩ := h
    obtain ⟨A,hA,hAt⟩ := Finset.exists_subset_card_eq hSt
    have hmark : A ∈ mark S t ω := by
      unfold mark
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hAt⟩,?_⟩
      · exact hA.trans (Finset.filter_subset _ _)
      · intro e he
        exact (Finset.mem_filter.mp (hA he)).2
    have hsum : 1 ≤ witnessCount V s t ω := by
      have hsingle : (mark S t ω).card ≤ witnessCount V s t ω := by
        unfold witnessCount
        exact Finset.single_le_sum (f := fun S' : Finset V => (mark S' t ω).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩)
      exact (Finset.card_pos.mpr ⟨A,hmark⟩).trans_le hsingle
    exact_mod_cast hsum
  · rw [if_neg h]
    positivity

def obstructionCount (V : Type*) [Fintype V] [DecidableEq V] (sizes : Finset ℕ) (ω : Outcome V) : ℕ :=
  ∑ s ∈ sizes, witnessCount V s (s-1) ω

theorem obstruction_expectation (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (sizes : Finset ℕ) :
    pE (bernoulli (E:=Finset V) p) (fun ω => (obstructionCount V sizes ω:ℝ)) =
      ∑ s ∈ sizes, ((Fintype.card V).choose s:ℝ) * ((s.choose 3).choose (s-1):ℝ) * p^(s-1) := by
  simp only [obstructionCount,Nat.cast_sum]
  rw [pE_sum]
  exact Finset.sum_congr rfl (fun s _ => witness_count_expectation p hp₀ hp₁ s (s-1))

theorem obstruction_probability_bound (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (sizes : Finset ℕ) (z : ℝ) (hz : 0 < z) :
    pProb (bernoulli (E:=Finset V) p) (fun ω => z < (obstructionCount V sizes ω:ℝ)) ≤
      (∑ s ∈ sizes, ((Fintype.card V).choose s:ℝ) * ((s.choose 3).choose (s-1):ℝ) * p^(s-1))/z := by
  calc
    _ ≤ pProb (bernoulli p) (fun ω => z ≤ (obstructionCount V sizes ω:ℝ)) :=
      pProb_mono (bernoulli_isPMF p hp₀ hp₁) (fun _ h => h.le)
    _ ≤ pE (bernoulli p) (fun ω => (obstructionCount V sizes ω:ℝ))/z :=
      pProb_ge_le_markov (bernoulli_isPMF p hp₀ hp₁) (fun _ => Nat.cast_nonneg _) hz
    _ = _ := by rw [obstruction_expectation p hp₀ hp₁ sizes]

theorem inducedSample_eq (S : Finset V) (ω : Outcome V) :
    inducedSample S ω = (inducedSample Finset.univ ω).filter (fun e => e ⊆ S) := by
  ext e
  simp [inducedSample,Finset.mem_powersetCard]
  tauto

theorem exists_obstruction_deletion (ω : Outcome V) (sizes : Finset ℕ)
    (hsize : ∀ s ∈ sizes, 2 ≤ s) :
    ∃ D ⊆ inducedSample Finset.univ ω, D.card ≤ obstructionCount V sizes ω ∧
      ∀ U ⊆ inducedSample Finset.univ ω, ∀ S : Finset V, S.card ∈ sizes →
        ((U \ D).filter (fun e => e ⊆ S)).card ≤ S.card - 2 := by
  classical
  let W := sizes.sigma (fun s => ((Finset.univ : Finset V).powersetCard s).sigma
    (fun S => mark S (s-1) ω))
  have hwcard : W.card = obstructionCount V sizes ω := by
    simp only [W,Finset.card_sigma,witnessCount,obstructionCount]
  have marked (w : ↥W) : w.val.2.2 ∈ mark w.val.2.1 (w.val.1-1) ω := by
    exact (Finset.mem_sigma.mp ((Finset.mem_sigma.mp w.property).2)).2
  have pick (w : ↥W) : ∃ e, e ∈ w.val.2.2 := by
    have hs : 2 ≤ w.val.1 := hsize _ (Finset.mem_sigma.mp w.property).1
    have hA : w.val.2.2.card = w.val.1-1 :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (marked w)).1).2
    exact Finset.card_pos.mp (by omega)
  let chose := fun w : ↥W => Classical.choose (pick w)
  let D := W.attach.image chose
  refine ⟨D,?_,?_ ,?_⟩
  · intro e hD
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hD
    have he := Classical.choose_spec (pick w)
    obtain ⟨hsub,hbits⟩ := Finset.mem_filter.mp (marked w)
    have ht := (Finset.mem_powersetCard.mp hsub).1 he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp ht).2⟩,hbits _ he⟩
  · calc
      D.card ≤ W.attach.card := Finset.card_image_le
      _ = W.card := Finset.card_attach
      _ = _ := hwcard
  · intro U hU S hS
    by_contra! hbad
    have hs := hsize _ hS
    have hb : S.card-1 ≤ ((U \ D).filter (fun e => e ⊆ S)).card := by omega
    obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq hb
    have hm : A ∈ mark S (S.card-1) ω := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,hAc⟩,?_⟩
      · intro e he
        obtain ⟨hh,heS⟩ := Finset.mem_filter.mp (hA he)
        have heH := hU (Finset.mem_sdiff.mp hh).1
        exact Finset.mem_powersetCard.mpr ⟨heS,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heH).1).2⟩
      · intro e he
        have heH := hU (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA he)).1).1
        exact (Finset.mem_filter.mp heH).2
    let w : ↥W := ⟨⟨S.card,⟨S,A⟩⟩, by
      exact Finset.mem_sigma.mpr ⟨hS,Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,hm⟩⟩⟩
    have heA : chose w ∈ A := Classical.choose_spec (pick w)
    have heD : chose w ∈ D := Finset.mem_image.mpr ⟨w,Finset.mem_attach _ _,rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hA heA)).1).2 heD

end Induced
end P837Moments


end PMCombined5

/- Proof module: SampleParameterBoundsV2. -/
section PMCombined6

namespace P837SparseParameters

noncomputable def τ : ℝ := Real.exp (-100)
noncomputable def L (T : ℝ) : ℝ := Real.exp 2000 * T^2

private theorem two_pow_le_exp_nat (k : ℕ) : (2:ℝ)^k ≤ Real.exp (k:ℝ) := by
  rw [show (k:ℝ) = (k:ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _

private theorem exp_ten_lt_eighth : Real.exp (-10) < (1/8:ℝ) := by
  rw [Real.exp_neg, ← one_div]
  have h8 : (8:ℝ) < Real.exp 10 := by
    exact (by norm_num : (8:ℝ) < 2^10).trans_le (two_pow_le_exp_nat 10)
  exact one_div_lt_one_div_of_lt (by norm_num) h8

theorem logL_small {T : ℝ} (hT : (10:ℝ)^8 ≤ T) : Real.log (L T) ≤ T/1000 := by
  have hTpos : 0 < T := by linarith
  have hlog10 : Real.log 10 ≤ 4 := by
    rw [← Real.log_exp (4:ℝ)]
    apply Real.log_le_log (by norm_num)
    exact (by norm_num : (10:ℝ) ≤ 2^4).trans (two_pow_le_exp_nat 4)
  have hlogC : Real.log ((10:ℝ)^8) ≤ 32 := by
    rw [Real.log_pow]
    norm_num
    linarith only [hlog10]
  have hrel := Real.log_le_sub_one_of_pos (show 0 < T/((10:ℝ)^8) by positivity)
  rw [Real.log_div hTpos.ne' (by norm_num : (10:ℝ)^8 ≠ 0)] at hrel
  unfold L
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hTpos _).ne', Real.log_exp, Real.log_pow]
  norm_num at hT hrel hlogC ⊢
  linarith only [hT, hrel, hlogC]

theorem prob_parameters {n : ℝ} (hn : 0 < n) (hT : (10:ℝ)^8 ≤ Real.log n) :
    0 < L (Real.log n) / n ∧ L (Real.log n) / n < 1 ∧
    2 ≤ τ * L (Real.log n) ∧ 8 ≤ τ * n := by
  let T := Real.log n
  have hTpos : 0 < T := by dsimp [T]; linarith
  have hLn : L T < n := by
    have hLpos : 0 < L T := by unfold L; positivity
    rw [← Real.exp_log hLpos, ← Real.exp_log hn]
    apply Real.exp_lt_exp.mpr
    have hs := logL_small hT
    linarith only [hs, hTpos]
  have hLpos : 0 < L (Real.log n) := by unfold L; positivity
  refine ⟨div_pos hLpos hn, (div_lt_one hn).mpr hLn, ?_, ?_⟩
  · unfold τ L
    rw [← mul_assoc, ← Real.exp_add]
    have he : 1 ≤ Real.exp (-100 + 2000 : ℝ) := Real.one_le_exp_iff.mpr (by norm_num)
    have hT2 : (2:ℝ) ≤ (Real.log n)^2 := by nlinarith only [hT]
    exact hT2.trans (le_mul_of_one_le_left (sq_nonneg _) he)
  · rw [← Real.exp_log hn]
    unfold τ
    rw [← Real.exp_add]
    have h3 : (3:ℝ) ≤ -100 + Real.log n := by linarith only [hT]
    exact ((by norm_num : (8:ℝ) ≤ 2^3).trans (two_pow_le_exp_nat 3)).trans
      (Real.exp_le_exp.mpr h3)

theorem matching_parameter {n N : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hNn : 2*N ≤ n^2) (hT : (10:ℝ)^8 ≤ Real.log n) :
    Real.exp 1000 * Real.log (2*N) ≤ L (Real.log n) := by
  have hl : Real.log (2*N) ≤ 2*Real.log n := by
    calc
      _ ≤ Real.log (n^2) := Real.log_le_log (by positivity) hNn
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold L
  have he : Real.exp 1000 ≤ Real.exp 2000 := Real.exp_le_exp.mpr (by norm_num)
  have hs : 2*Real.log n ≤ (Real.log n)^2 := by nlinarith only [hT]
  calc
    _ ≤ Real.exp 1000 * (2*Real.log n) := mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)
    _ ≤ Real.exp 1000 * (Real.log n)^2 := mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem pair_failure_small {n : ℝ} (hn : 0 < n) (hT : (10:ℝ)^8 ≤ Real.log n) :
    n^2 * Real.exp (-(τ^2 * L (Real.log n))/64) < (1/8:ℝ) := by
  let T := Real.log n
  change n^2 * Real.exp (-(τ^2 * L T)/64) < (1/8:ℝ)
  have hbig : T^2 ≤ τ^2*L T := by
    unfold τ L
    rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by norm_num))
  have hx : 2*T - (τ^2*L T)/64 ≤ -10 := by
    change (10:ℝ)^8 ≤ T at hT
    nlinarith only [hT, hbig]
  have hnexp : n = Real.exp T := (Real.exp_log hn).symm
  rw [hnexp, ← Real.exp_nat_mul, ← Real.exp_add]
  apply lt_of_le_of_lt _ exp_ten_lt_eighth
  apply Real.exp_le_exp.mpr
  linarith only [hx]

theorem obstruction_failure_small {n : ℝ} (hn : 0 < n) (hT : (10:ℝ)^8 ≤ Real.log n) :
    ((200000:ℝ)*(8000000 * L (Real.log n))^199)/n < (1/8:ℝ) := by
  let T := Real.log n
  change (10:ℝ)^8 ≤ T at hT
  change ((200000:ℝ)*(8000000 * L T)^199)/n < (1/8:ℝ)
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < L T := by unfold L; positivity
  have hl : L T ≤ Real.exp (T/1000) := by
    rw [← Real.exp_log hLpos]
    exact Real.exp_le_exp.mpr (logL_small hT)
  have hq : (8000000:ℝ) ≤ Real.exp 32 :=
    (by norm_num : (8000000:ℝ) ≤ 2^32).trans (two_pow_le_exp_nat 32)
  have hp : (8000000:ℝ)*L T ≤ Real.exp (32 + T/1000) := by
    rw [Real.exp_add]
    exact mul_le_mul hq hl hLpos.le (Real.exp_nonneg _)
  have hc : (200000:ℝ) ≤ Real.exp 20 :=
    (by norm_num : (200000:ℝ) ≤ 2^20).trans (two_pow_le_exp_nat 20)
  have hb : (200000:ℝ)*(8000000 * L T)^199 ≤ Real.exp (T-10) := by
    calc
      _ ≤ Real.exp 20 * (Real.exp (32+T/1000))^199 := by
        exact mul_le_mul hc (pow_le_pow_left₀ (by positivity) hp _) (by positivity)
          (Real.exp_nonneg _)
      _ = Real.exp (20 + 199*(32+T/1000)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      _ ≤ _ := by apply Real.exp_le_exp.mpr; linarith only [hT]
  calc
    _ ≤ Real.exp (T-10)/n := div_le_div_of_nonneg_right hb hn.le
    _ = Real.exp (-10) := by rw [(Real.exp_log hn).symm, ← Real.exp_sub]; congr 1 <;> ring
    _ < _ := exp_ten_lt_eighth

end P837SparseParameters


end PMCombined6

/- Proof module: HostFromEvents. -/
section PMCombined7

namespace P837SparseHost
open Finset Pseudorandom P837Pair P837Moments

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def badPair (D : ℝ) (ω : Outcome V) : Prop :=
  ∃ q : VPair V,
      (pairDegree (inducedSample Finset.univ ω) q : ℝ) < (1 - Real.exp (-100)/2) * D ∨
      (1 + Real.exp (-100)/2) * D < (pairDegree (inducedSample Finset.univ ω) q : ℝ)

noncomputable def badSmall (ω : Outcome V) : Prop :=
  (Fintype.card V : ℝ)^2 / 1000 < (obstructionCount V (Finset.Icc 2 200) ω : ℝ)

noncomputable def badMiddle (D : ℝ) (ω : Outcome V) : Prop :=
  ∃ S : Finset V, 200 < S.card ∧ (S.card:ℝ) ≤ (Fintype.card V:ℝ)/(100*D) ∧
    (S.card:ℝ)^2/13 < ((inducedSample S ω).card : ℝ)

theorem host_from_event_bounds (matchLaw : P837Contracts.Matching) (D p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : (12:ℝ) ≤ (Fintype.card V:ℝ))
    (hpairN : 3 ≤ Fintype.card (VPair V))
    (hD : Real.exp 1000 * Real.log (2 * (Fintype.card (VPair V) : ℝ)) ≤ D)
    (hbuffer : 2 ≤ Real.exp (-100) * D)
    (hPairProb : pProb (bernoulli (E:=Finset V) p) (badPair D) ≤ 1/8)
    (hSmallProb : pProb (bernoulli (E:=Finset V) p) badSmall ≤ 1/8)
    (hMidProb : pProb (bernoulli (E:=Finset V) p) (badMiddle D) ≤ 1/8) :
    ∃ Q : Finset (Finset V),
      (∀ e ∈ Q, e.card = 3) ∧ (∀ q, pairDegree Q q ≤ 2) ∧
      Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
      (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
        (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
      (∀ S : Finset V, 200 < S.card → (S.card:ℝ) ≤ (Fintype.card V:ℝ)/(100*D) →
        ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13) := by
  classical
  let law := bernoulli (E := Finset V) p
  have hlaw : IsPMF law := bernoulli_isPMF p hp0 hp1
  let Bad : Outcome V → Prop := fun ω => badPair D ω ∨ (badSmall ω ∨ badMiddle D ω)
  have hbad : pProb law Bad ≤ 3/8 := by
    have h0 := pProb_or_le hlaw (badPair D) (fun ω => badSmall ω ∨ badMiddle D ω)
    have h1 := pProb_or_le hlaw (badSmall (V:=V)) (badMiddle D)
    change pProb law Bad ≤ _ at h0
    change pProb law (badPair D) ≤ 1/8 at hPairProb
    change pProb law (badSmall (V:=V)) ≤ 1/8 at hSmallProb
    change pProb law (badMiddle D) ≤ 1/8 at hMidProb
    linarith only [h0,h1,hPairProb,hSmallProb,hMidProb]
  obtain ⟨ω, hω⟩ : ∃ ω : Outcome V, ¬Bad ω := by
    by_contra! hall
    have hone : pProb law Bad = 1 := by
      rw [pProb_eq_pE Bad (fun _ => 1) (fun _ _ => rfl) (fun ω h => (h (hall ω)).elim)]
      exact pE_const hlaw 1
    linarith only [hone,hbad]
  let T := inducedSample Finset.univ ω
  have hT (e : Finset V) (he : e ∈ T) : e.card = 3 := by
    unfold T inducedSample at he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
  have hdeg (q : VPair V) :
      (1 - Real.exp (-100)/2) * D ≤ (pairDegree T q : ℝ) ∧
      (pairDegree T q : ℝ) ≤ (1 + Real.exp (-100)/2) * D := by
    constructor
    · apply le_of_not_gt
      intro h
      exact hω (Or.inl ⟨q,Or.inl h⟩)
    · apply le_of_not_gt
      intro h
      exact hω (Or.inl ⟨q,Or.inr h⟩)
  obtain ⟨U, hUT, hdegU, hcardU⟩ :=
    two_matchings_of_near_pair_degrees matchLaw T hT D hpairN hD hbuffer hdeg
  obtain ⟨E, _hET, hE, hEgood⟩ := exists_obstruction_deletion ω (Finset.Icc 2 200)
    (fun s hs => (Finset.mem_Icc.mp hs).1)
  let W := U \ E
  have hWU : W ⊆ U := Finset.sdiff_subset
  have hcount : (obstructionCount V (Finset.Icc 2 200) ω : ℝ) ≤
      (Fintype.card V:ℝ)^2/1000 := by
    apply le_of_not_gt
    intro h
    exact hω (Or.inr (Or.inl h))
  have hUE : ((U \ W).card:ℝ) ≤ (Fintype.card V:ℝ)^2/1000 := by
    have hsub : U \ W ⊆ E := by
      intro e he
      have hh := Finset.mem_sdiff.mp he
      by_contra hnE
      exact hh.2 (Finset.mem_sdiff.mpr ⟨hh.1,hnE⟩)
    have h₁ : ((U \ W).card:ℝ) ≤ (E.card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have h₂ : (E.card:ℝ) ≤ (obstructionCount V (Finset.Icc 2 200) ω : ℝ) := by exact_mod_cast hE
    exact h₁.trans (h₂.trans hcount)
  have hcardW := cardinal_after_small_deletion hWU _ hUE _ hcardU
  have hfinal : (3/10:ℝ)*(Fintype.card V:ℝ)^2 ≤ (W.card:ℝ) := by
    have hp : 0 ≤ (Fintype.card V:ℝ)*((29:ℝ)*(Fintype.card V:ℝ)-330) :=
      mul_nonneg (by positivity) (by linarith only [hn])
    nlinarith only [hcardW,hp]
  have hf : ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ≤ W.card := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ (3/10:ℝ)*(Fintype.card V:ℝ)^2 by positivity)).trans hfinal
  obtain ⟨Q,hQW,hQ⟩ := Finset.exists_subset_card_eq hf
  have hQU := hQW.trans hWU
  have hQT := hQU.trans hUT
  refine ⟨Q,fun e he => hT e (hQT he),?_ ,hQ,?_ ,?_⟩
  · intro q
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hQU)).trans (hdegU q)
  · intro S hSlo hShi
    have hs := hEgood U hUT S (Finset.mem_Icc.mpr ⟨hSlo,hShi⟩)
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hQW)).trans hs
  · intro S hSlo hShi
    have hs : ((inducedSample S ω).card:ℝ) ≤ (S.card:ℝ)^2/13 := by
      apply le_of_not_gt
      intro he
      exact hω (Or.inr (Or.inr ⟨S,hSlo,hShi,he⟩))
    rw [inducedSample_eq S ω] at hs
    have hs' : ((Q.filter fun e => e ⊆ S).card:ℝ) ≤ ((T.filter fun e => e ⊆ S).card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQT)
    exact hs'.trans hs

end P837SparseHost

end PMCombined7

/- Proof module: MiddleProbV4. -/
section PMCombined8

namespace P837SparseHost
open Finset Pseudorandom P837Moments
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

theorem middle_prob_of_size_bounds (D p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hSize : ∀ s : ℕ, 200 < s → (s:ℝ) ≤ (Fintype.card V:ℝ)/(100*D) →
      ((Fintype.card V).choose s:ℝ) * ((s.choose 3).choose (s*s/13+1):ℝ) * p^(s*s/13+1)
        ≤ (1/2:ℝ)^s) :
    pProb (bernoulli (E:=Finset V) p) (badMiddle D) ≤ 1/8 := by
  classical
  let law := bernoulli (E := Finset V) p
  have hlaw : IsPMF law := bernoulli_isPMF p hp0 hp1
  let B (i : ℕ) (ω : Outcome V) : Prop :=
    let s := 201+i
    (s:ℝ) ≤ (Fintype.card V:ℝ)/(100*D) ∧
      ∃ S : Finset V, S.card = s ∧ s*s/13+1 ≤ (inducedSample S ω).card
  have hdom : ∀ ω : Outcome V, badMiddle D ω → ∃ i ∈ Finset.range (Fintype.card V+1), B i ω := by
    intro ω h
    obtain ⟨S, hlo, hhi, hbad⟩ := h
    let s := S.card
    let i := s-201
    have hsi : 201+i=s := by dsimp [i,s]; omega
    have his : i ≤ s := Nat.sub_le _ _
    have hsn : s ≤ Fintype.card V := Finset.card_le_univ S
    have ht : s*s/13+1 ≤ (inducedSample S ω).card := by
      by_contra! hn
      have hle : 13*(inducedSample S ω).card ≤ s*s := by omega
      have hleR : (13:ℝ)*((inducedSample S ω).card:ℝ) ≤ (s:ℝ)^2 := by
        exact_mod_cast (show 13*(inducedSample S ω).card ≤ s^2 by simpa only [pow_two] using hle)
      change (s:ℝ)^2/13 < ((inducedSample S ω).card:ℝ) at hbad
      linarith only [hleR,hbad]
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    dsimp [B]
    rw [hsi]
    exact ⟨hhi,S,rfl,ht⟩
  have hB (i : ℕ) : pProb law (B i) ≤ (1/2:ℝ)^(201+i) := by
    let s := 201+i
    by_cases hh : (s:ℝ) ≤ (Fintype.card V:ℝ)/(100*D)
    · have he : pProb law (B i) ≤ pProb law (fun ω => ∃ S : Finset V,
          S.card = s ∧ s*s/13+1 ≤ (inducedSample S ω).card) :=
        pProb_mono hlaw (fun _ h => h.2)
      exact he.trans ((induced_bad_probability p hp0 hp1 s (s*s/13+1)).trans
        (hSize s (by dsimp [s]; omega) hh))
    · have hz : pProb law (B i) = 0 := by
        rw [pProb_eq_pE (B i) (fun _ => 0) (fun _ h => (hh h.1).elim) (fun _ _ => rfl)]
        exact pE_const hlaw 0
      rw [hz]
      positivity
  have hsum (m : ℕ) : (∑ i ∈ Finset.range m, (1/2:ℝ)^(201+i)) ≤ 1/8 := by
    have hgeom : (∑ i ∈ Finset.range m, (1/2:ℝ)^i) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
      have hpos : 0 ≤ (1/2:ℝ)^m := by positivity
      have he : (((1/2:ℝ)^m-1)/(1/2-1))=2-2*(1/2:ℝ)^m := by ring
      rw [he]
      linarith only [hpos]
    calc
      _ ≤ ∑ i ∈ Finset.range m, (1/2:ℝ)^(4+i) := by
        exact Finset.sum_le_sum (fun _ _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      _ = (1/2:ℝ)^4 * ∑ i ∈ Finset.range m, (1/2:ℝ)^i := by
        rw [Finset.mul_sum]
        simp only [pow_add]
      _ ≤ (1/2:ℝ)^4 * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 1/8 := by norm_num
  calc
    _ ≤ pProb law (fun ω => ∃ i ∈ Finset.range (Fintype.card V+1), B i ω) := pProb_mono hlaw hdom
    _ ≤ ∑ i ∈ Finset.range (Fintype.card V+1), pProb law (B i) := pProb_exists_le hlaw _ _
    _ ≤ ∑ i ∈ Finset.range (Fintype.card V+1), (1/2:ℝ)^(201+i) := Finset.sum_le_sum (fun i _ => hB i)
    _ ≤ 1/8 := hsum _

end P837SparseHost

end PMCombined8

/- Proof module: SampleSizeParameter. -/
section PMCombined9

namespace P837SparseParameters

theorem choose_binary_bound {n : ℝ} (hn : 0 < n) (hT : (10:ℝ)^8 ≤ Real.log n) :
    ∃ B : ℕ, 1 ≤ B ∧ n ≤ (2:ℝ)^B ∧ 637 * (L (Real.log n))^2 * ((B:ℝ)+1) ≤ n := by
  let T := Real.log n
  change (10:ℝ)^8 ≤ T at hT
  have hTpos : 0 < T := by linarith
  let B := ⌈2*T⌉₊
  have hbLo : 2*T ≤ (B:ℝ) := Nat.le_ceil _
  have hbHi : (B:ℝ) < 2*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hbOne : 1 ≤ B := by
    have hb : (1:ℝ) ≤ (B:ℝ) := by linarith only [hbLo,hT]
    exact_mod_cast hb
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have he : (Real.exp (1/2:ℝ))^2 = Real.exp 1 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    have hs : Real.exp (1/2:ℝ) ≤ 2 := by
      nlinarith only [he, Real.exp_one_lt_three, (Real.exp_pos (1/2:ℝ)).le]
    have hh := Real.log_le_log (Real.exp_pos (1/2:ℝ)) hs
    simpa only [Real.log_exp] using hh
  have hBin : n ≤ (2:ℝ)^B := by
    have hp : (2:ℝ)^B = Real.exp ((B:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    rw [hp,← Real.exp_log hn]
    apply Real.exp_le_exp.mpr
    change T ≤ _
    have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg B : (0:ℝ) ≤ (B:ℝ))
    linarith only [hbLo,hh]
  have hLT : L T ≤ Real.exp (T/1000) := by
    have hLpos : 0 < L T := by unfold L; positivity
    rw [← Real.exp_log hLpos]
    exact Real.exp_le_exp.mpr (logL_small hT)
  have hExpL : (L T)^2 ≤ Real.exp (T/500) := by
    have hnL : 0 ≤ L T := by unfold L; positivity
    have hexp2 : Real.exp (T/1000)^2 = Real.exp (T/500) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    rw [← hexp2]
    exact pow_le_pow_left₀ hnL hLT 2
  have hExpB : (637:ℝ)*((B:ℝ)+1) ≤ Real.exp (T/2) := by
    have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ T/2 by positivity)
    have hm : 0 ≤ T*(T-100000000) := mul_nonneg hTpos.le (by norm_num at hT; linarith)
    nlinarith only [hbHi,hT,he,hm]
  refine ⟨B,hbOne,hBin,?_⟩
  change 637*(L T)^2*((B:ℝ)+1) ≤ n
  calc
    _ = (L T)^2 * (637*((B:ℝ)+1)) := by ring
    _ ≤ Real.exp (T/500)*Real.exp (T/2) :=
      mul_le_mul hExpL hExpB (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (T/500+T/2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith only [hTpos])
    _ = n := Real.exp_log hn

end P837SparseParameters

end PMCombined9

/- Proof module: PairDegreeMGFV2. -/
section PMCombined10

namespace P837PairMGF
open Pseudorandom Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def bern (p : ℝ) (_ : ι) (b : Bool) : ℝ := if b then p else 1-p

def bit (b : Bool) : ℝ := if b then 1 else 0

def count (I : Finset ι) (ω : ι → Bool) : ℝ := ∑ i ∈ I, bit (ω i)

def mean (I : Finset ι) (p : ℝ) : ℝ := (I.card : ℝ)*p

theorem bern_pmf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPMF (bern (ι := ι) p) := by
  constructor
  · intro i b; cases b <;> simp [bern] <;> linarith
  · intro i; simp [bern, Fintype.sum_bool] <;> ring

private theorem coordinate_mgf (p θ : ℝ) (i : ι) (hp0 : 0 ≤ p)
    (hθ : |θ| ≤ 1/2) :
    (∑ b : Bool, bern p i b * Real.exp (θ*(bit b-p))) ≤ Real.exp (p*θ^2) := by
  have h₀ : 0 < Real.exp (θ*p) := Real.exp_pos _
  have he : (∑ b : Bool, bern p i b * Real.exp (θ*(bit b-p))) =
      (1+p*(Real.exp θ-1))/Real.exp (θ*p) := by
    simp [bern, bit, Fintype.sum_bool, mul_sub, Real.exp_sub]
    <;> ring
  have hq : Real.exp θ ≤ 1+θ+θ^2 := by
    convert exp_le_one_add_add_sq_div θ (1/2) hθ (by norm_num) using 1 <;> ring
  rw [he]
  calc
    _ ≤ Real.exp (p*(Real.exp θ-1))/Real.exp (θ*p) := by
      apply div_le_div_of_nonneg_right _ h₀.le
      linarith [Real.add_one_le_exp (p*(Real.exp θ-1))]
    _ = Real.exp (p*(Real.exp θ-1)-θ*p) := (Real.exp_sub _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hq hp0]

theorem centered_mgf (p θ : ℝ) (I : Finset ι)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : |θ| ≤ 1/2) :
    pE (bern p) (fun ω => Real.exp (θ*(count I ω-mean I p))) ≤
      Real.exp (mean I p * θ^2) := by
  classical
  let e : ι → Bool → ℝ := fun i b =>
    Real.exp (if i ∈ I then θ*(bit b-p) else 0)
  have he : (fun ω : ι → Bool => Real.exp (θ*(count I ω-mean I p))) =
      fun ω => ∏ i, e i (ω i) := by
    funext ω
    simp only [e, ← Real.exp_sum]
    congr 1
    simp [count, mean, Finset.sum_ite_mem, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_assoc, mul_left_comm, mul_comm]
  have hP : IsPMF (bern (ι := ι) p) := bern_pmf p hp0 hp1
  rw [he, pE_prod]
  calc
    _ ≤ ∏ i : ι, Real.exp (if i ∈ I then p*θ^2 else 0) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.sum_nonneg fun b hb => mul_nonneg (hP.1 i b) (Real.exp_pos _).le
      · intro i hi
        by_cases hiI : i ∈ I
        · simpa [e, hiI] using coordinate_mgf p θ i hp0 hθ
        · simpa [e, hiI] using (hP.2 i).le
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp [Finset.sum_ite_mem, mean, mul_assoc]

private theorem one_signed_tail (p L δ θ : ℝ) (I : Finset ι)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ : mean I p ≤ L)
    (hθ : |θ| ≤ 1/2) (hθsq : θ^2 = δ^2/64) :
    pProb (bern p) (fun ω => δ^2*L/32 ≤ θ*(count I ω-mean I p)) ≤
      Real.exp (-(δ^2*L/64)) := by
  let f : (ι → Bool) → ℝ := fun ω => Real.exp (θ*(count I ω-mean I p))
  have h : pProb (bern p) (fun ω => δ^2*L/32 ≤ θ*(count I ω-mean I p)) =
      pProb (bern p) (fun ω => Real.exp (δ^2*L/32) ≤ f ω) := by
    apply pProb_congr
    intro ω
    exact Real.exp_le_exp.symm
  rw [h]
  calc
    _ ≤ pE (bern p) f / Real.exp (δ^2*L/32) :=
      pProb_ge_le_markov (bern_pmf p hp0 hp1) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ Real.exp (mean I p*θ^2) / Real.exp (δ^2*L/32) :=
      div_le_div_of_nonneg_right (centered_mgf p θ I hp0 hp1 hθ) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hμ (sq_nonneg δ), hθsq, congrArg (fun x : ℝ => mean I p*x) hθsq]

def bad (L δ : ℝ) (I : Finset ι) (ω : ι → Bool) : Prop :=
  count I ω < (1-δ/2)*L ∨ (1+δ/2)*L < count I ω

theorem one_pair_bad_le (p L δ : ℝ) (I : Finset ι)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμlo : L-δ*L/4 ≤ mean I p) (hμhi : mean I p ≤ L) :
    pProb (bern p) (bad L δ I) ≤ 2*Real.exp (-(δ^2*L/64)) := by
  let S : (ι → Bool) → Prop := fun ω => δ^2*L/32 ≤ (δ/8)*(count I ω-mean I p)
  let T : (ι → Bool) → Prop := fun ω => δ^2*L/32 ≤ (-δ/8)*(count I ω-mean I p)
  have hθ : |δ/8| ≤ 1/2 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hθ' : |-δ/8| ≤ 1/2 := by rw [show -δ/8 = -(δ/8) by ring, abs_neg]; exact hθ
  have hS := one_signed_tail p L δ (δ/8) I hp0 hp1 hμhi hθ (by ring)
  have hT := one_signed_tail p L δ (-δ/8) I hp0 hp1 hμhi hθ' (by ring)
  have hP : IsPMF (bern (ι := ι) p) := bern_pmf p hp0 hp1
  calc
    _ ≤ pProb (bern p) (fun ω => S ω ∨ T ω) := by
      apply pProb_mono hP
      intro ω h
      rcases h with h | h
      · right
        dsimp [T]
        have hh : δ*L/4 ≤ mean I p-count I ω := by linarith only [hμlo,h]
        nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ δ/8)]
      · left
        dsimp [S]
        have hL : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg _) hp0).trans hμhi
        have hh : δ*L/4 ≤ count I ω-mean I p := by
          nlinarith only [hμhi,h,mul_nonneg hδ.le hL]
        nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ δ/8)]
    _ ≤ pProb (bern p) S + pProb (bern p) T := pProb_or_le hP S T
    _ ≤ _ := by linarith only [show pProb (bern p) S ≤ _ from hS, show pProb (bern p) T ≤ _ from hT]

theorem all_pairs_bad_le (A : Finset κ) (I : κ → Finset ι) (p L δ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : ∀ k ∈ A, L-δ*L/4 ≤ mean (I k) p ∧ mean (I k) p ≤ L) :
    pProb (bern p) (fun ω => ∃ k ∈ A, bad L δ (I k) ω) ≤
      (A.card:ℝ)*(2*Real.exp (-(δ^2*L/64))) := by
  calc
    _ ≤ ∑ k ∈ A, pProb (bern p) (bad L δ (I k)) :=
      pProb_exists_le (bern_pmf p hp0 hp1) A (fun k => bad L δ (I k))
    _ ≤ ∑ _k ∈ A, 2*Real.exp (-(δ^2*L/64)) := by
      exact Finset.sum_le_sum fun k hk => one_pair_bad_le p L δ (I k) hp0 hp1 hδ hδ1 (hμ k hk).1 (hμ k hk).2
    _ = _ := by simp

theorem count_eq_card_filter (I : Finset ι) (ω : ι → Bool) :
    count I ω = ((I.filter (fun i => ω i = true)).card : ℝ) := by
  simp [count, bit]

end P837PairMGF

end PMCombined10

/- Proof module: SparseHostSizeRealV2. -/
section PMCombined11

namespace P837SparseHostReal

theorem size_tail_bound
    (n L y a p : ℝ) (B s t : ℕ)
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hs : 201 ≤ s)
    (hn : n = y * (s : ℝ)) (hy : 100 * L ≤ y)
    (hnup : n ≤ (2 : ℝ)^B)
    (hnlo : 637 * L^2 * ((B : ℝ)+1) ≤ n)
    (ht : (s : ℝ)^2 / 13 < (t : ℝ))
    (ha : 0 ≤ a) (ha₁ : a ≤ (3*y)^s) (ha₂ : a ≤ n^s)
    (hp : p ≤ a * (7*L/y)^t) :
    p ≤ (1/2 : ℝ)^s := by
  have hL0 : 0 < L := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have h3y : 3 ≤ y := by linarith
  have hsR : (201 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let r : ℝ := 7*L/y
  have hr0 : 0 ≤ r := div_nonneg (by positivity) hy0.le
  have hr8 : r ≤ (1/8 : ℝ) := by
    change 7*L/y ≤ 1/8
    rw [div_le_iff₀ hy0]
    linarith
  have hr1 : r ≤ 1 := hr8.trans (by norm_num)
  by_cases hc : 49 * L^2 ≤ y
  · have ht14q : (14 : ℝ) * (s : ℝ) ≤ (t : ℝ) := by
      have hh := mul_nonneg (show 0 ≤ (s:ℝ) by positivity) (show 0 ≤ (s:ℝ)-182 by linarith)
      linarith [hh]
    have ht14 : 14*s ≤ t := by exact_mod_cast ht14q
    have hrr : r^2 ≤ 1/y := by
      change (7*L/y)^2 ≤ 1/y
      rw [div_pow, div_le_iff₀ (by positivity : 0 < y^2)]
      have he : (1/y)*y^2 = y := by field_simp [hy0.ne'] <;> ring
      rw [he]
      nlinarith only [hc]
    have hya : (3*y)^s ≤ (y^2)^s := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h3y hy0.le
    have hrt : r^t ≤ (1/y)^(7*s) := calc
      r^t ≤ r^(14*s) := pow_le_pow_of_le_one hr0 hr1 ht14
      _ = (r^2)^(7*s) := by rw [← pow_mul, show 2*(7*s)=14*s by omega]
      _ ≤ (1/y)^(7*s) := pow_le_pow_left₀ (by positivity) hrr _
    have h5 : (y^2)^s * (1/y)^(7*s) = ((1/y)^5)^s := by
      rw [pow_mul (1/y) 7 s, ← mul_pow]
      congr 1
      field_simp [hy0.ne'] <;> ring
    have hi : 1/y ≤ (1/2 : ℝ) := by
      rw [div_le_iff₀ hy0]
      linarith
    calc
      p ≤ a*r^t := hp
      _ ≤ (y^2)^s * (1/y)^(7*s) :=
        mul_le_mul (ha₁.trans hya) hrt (by positivity) (by positivity)
      _ = ((1/y)^5)^s := h5
      _ ≤ (1/2 : ℝ)^s := by
        apply pow_le_pow_left₀ (by positivity)
        exact (pow_le_pow_of_le_one (by positivity) (hi.trans (by norm_num))
          (by omega : (1:ℕ) ≤ 5)).trans (by simpa using hi)
  · have hLL : 0 < 49*L^2 := by positivity
    have hs0 : 0 < (s : ℝ) := by linarith
    have hs13 : 13*((B:ℝ)+1) < (s:ℝ) := by
      have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hc) hs0
      rw [← hn] at hh
      have hk : 49*L^2*(13*((B:ℝ)+1)) < 49*L^2*(s:ℝ) := by
        calc
          _ = 637*L^2*((B:ℝ)+1) := by ring
          _ ≤ n := hnlo
          _ < _ := hh
      exact (mul_lt_mul_iff_of_pos_left hLL).mp hk
    have htBq : (B:ℝ)*(s:ℝ) ≤ (t:ℝ) := by
      have hh := mul_nonneg hs0.le
        (show 0 ≤ (s:ℝ)-13*(B:ℝ) by linarith)
      linarith [hh]
    have htB : B*s ≤ t := by exact_mod_cast htBq
    have hn0 : 0 ≤ n := by rw [hn]; positivity
    have hrt : r^t ≤ (1/8 : ℝ)^(B*s) :=
      (pow_le_pow_of_le_one hr0 hr1 htB).trans
        (pow_le_pow_left₀ hr0 hr8 _)
    calc
      p ≤ a*r^t := hp
      _ ≤ n^s * (1/8 : ℝ)^(B*s) :=
        mul_le_mul ha₂ hrt (by positivity) (by positivity)
      _ ≤ ((2:ℝ)^B)^s * (1/8 : ℝ)^(B*s) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 hnup _) (by positivity)
      _ = ((1/4 : ℝ)^B)^s := by rw [pow_mul (1/8 : ℝ) B s, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ (1/2 : ℝ)^s := by
        apply pow_le_pow_left₀ (by positivity)
        exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num : (1:ℝ)/4 ≤ 1) hB).trans (by norm_num)

theorem size_union_geom (m : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ Finset.range m, f i ≤ (1/2 : ℝ)^(201+i)) :
    (∑ i ∈ Finset.range m, f i) ≤ (1/2 : ℝ)^200 := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, (1/2 : ℝ)^(201+i) := Finset.sum_le_sum hf
    _ = (1/2 : ℝ)^201 * ∑ i ∈ Finset.range m, (1/2 : ℝ)^i := by
      simp only [pow_add, Finset.mul_sum]
    _ ≤ (1/2 : ℝ)^200 := by
      have h : (∑ i ∈ Finset.range m, (1/2 : ℝ)^i) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
        have hh : 0 ≤ ((1/2:ℝ)^m) := by positivity
        have he : (((1/2:ℝ)^m - 1) / (1/2 - 1)) = 2 - 2*(1/2:ℝ)^m := by ring
        rw [he]
        linarith
      have hlast : (1/2:ℝ)^201 * 2 = (1/2:ℝ)^200 := by
        rw [show (201:ℕ) = 200+1 by rfl, pow_succ]
        ring
      rw [← hlast]
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem choose_le_three_div_pow (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (3*(n:ℝ)/(k:ℝ))^k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hkn : k ≤ n
  · have hn0 : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hkn
    let q : ℝ := (k:ℝ)/(n:ℝ)
    have hq0 : 0 < q := div_pos hk0 hn0
    have hterm : (n.choose k:ℝ)*q^k ≤ (q+1)^n := by
      rw [add_pow]
      calc
        _ = q^k * (1:ℝ)^(n-k) * (n.choose k:ℝ) := by simp [mul_comm]
        _ ≤ _ := Finset.single_le_sum (f := fun j => q^j * (1:ℝ)^(n-j) * (n.choose j:ℝ))
          (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg zero_le_one _))
            (Nat.cast_nonneg _)) (Finset.mem_range.mpr (by omega))
    have hright : (q+1)^n ≤ (3:ℝ)^k := calc
      _ ≤ Real.exp q ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp q) n
      _ = (Real.exp 1)^k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        dsimp [q]
        field_simp
        <;> ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    calc
      (n.choose k:ℝ) = ((n.choose k:ℝ)*q^k)/q^k := by
        exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hq0.ne')).symm
      _ ≤ (3:ℝ)^k/q^k := div_le_div_of_nonneg_right (hterm.trans hright) (by positivity)
      _ = (3*(n:ℝ)/(k:ℝ))^k := by
        rw [← div_pow]
        congr 1
        dsimp [q]
        field_simp
        <;> ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn)]
    push_cast
    positivity

theorem fixed_size_choose_product_bound
    (n s B : ℕ) (L : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B) (hs : 201 ≤ s)
    (hrange : 100*L*(s:ℝ) ≤ (n:ℝ))
    (hnup : (n:ℝ) ≤ (2:ℝ)^B)
    (hnlo : 637*L^2*((B:ℝ)+1) ≤ (n:ℝ)) :
    let t := s^2/13+1
    (n.choose s:ℝ)*((s.choose 3).choose t:ℝ)*(L/(n:ℝ))^t ≤ (1/2:ℝ)^s := by
  let t := s^2/13+1
  have hsN : 0 < s := by omega
  have hsR : 0 < (s:ℝ) := by exact_mod_cast hsN
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < 100*L*(s:ℝ)).trans_le hrange
  have htN : 0 < t := by dsimp [t]; omega
  have htR : 0 < (t:ℝ) := by exact_mod_cast htN
  have htn : s^2 < 13*t := by
    have hm := Nat.mod_add_div (s^2) 13
    have hml := Nat.mod_lt (s^2) (by decide : (0:ℕ) < 13)
    dsimp [t]
    omega
  have htr : (s:ℝ)^2 < 13*(t:ℝ) := by exact_mod_cast htn
  have ht : (s:ℝ)^2/13 < (t:ℝ) := (div_lt_iff₀ (by norm_num)).mpr (by linarith)
  let y := (n:ℝ)/(s:ℝ)
  have hy : 100*L ≤ y := (le_div_iff₀ hsR).mpr hrange
  have hy0 : 0 < y := div_pos hn0 hsR
  have hy_eq : (n:ℝ) = y*(s:ℝ) := (div_mul_cancel₀ _ hsR.ne').symm
  have ha₁ : (n.choose s:ℝ) ≤ (3*y)^s := by
    simpa only [y, mul_div_assoc] using choose_le_three_div_pow n s hsN
  have ha₂ : (n.choose s:ℝ) ≤ (n:ℝ)^s := by exact_mod_cast Nat.choose_le_pow n s
  have htri : (s.choose 3:ℝ) ≤ (s:ℝ)^3/6 := by
    simpa [Nat.factorial] using (Nat.choose_le_pow_div 3 s : (s.choose 3:ℝ) ≤ (s:ℝ)^3/(Nat.factorial 3:ℝ))
  have hscale : 3*(s.choose 3:ℝ)/(t:ℝ) ≤ 7*(s:ℝ) := by
    apply (div_le_iff₀ htR).mpr
    have h₁ := mul_lt_mul_of_pos_right htr hsR
    have h₂ : 0 ≤ (s:ℝ)*(t:ℝ) := by positivity
    nlinarith only [htri,h₁,h₂]
  have hbase : (3*(s.choose 3:ℝ)/(t:ℝ))*(L/(n:ℝ)) ≤ 7*L/y := calc
    _ ≤ (7*(s:ℝ))*(L/(n:ℝ)) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = 7*L/y := by
      dsimp [y]
      field_simp
      <;> ring
  have hsecond : ((s.choose 3).choose t:ℝ)*(L/(n:ℝ))^t ≤ (7*L/y)^t := calc
    _ ≤ (3*(s.choose 3:ℝ)/(t:ℝ))^t*(L/(n:ℝ))^t :=
      mul_le_mul_of_nonneg_right (choose_le_three_div_pow (s.choose 3) t htN) (by positivity)
    _ = ((3*(s.choose 3:ℝ)/(t:ℝ))*(L/(n:ℝ)))^t := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _
  have hp : (n.choose s:ℝ)*((s.choose 3).choose t:ℝ)*(L/(n:ℝ))^t ≤
      (n.choose s:ℝ)*(7*L/y)^t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsecond (by positivity)
  exact size_tail_bound (n:ℝ) L y (n.choose s:ℝ) _ B s t hL hB hs hy_eq hy hnup hnlo ht
    (by positivity) ha₁ ha₂ hp

end P837SparseHostReal

end PMCombined11

/- Proof module: P837HostCounts. -/
section PMCombined12

open scoped BigOperators

namespace P837Moments

private theorem small_obstruction_term_le (n s : ℕ) (L : ℝ) (hn : 0 < n) (hL : 1 ≤ L)
    (hs₂ : 2 ≤ s) (hs₂₀₀ : s ≤ 200) :
    (n.choose s:ℝ)*((s.choose 3).choose (s-1):ℝ)*(L/(n:ℝ))^(s-1) ≤
      (n:ℝ)*(8000000*L)^199 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL' : 0 ≤ L := by linarith only [hL]
  have hbase : (s.choose 3:ℝ) ≤ 8000000 := by
    have h₁ : s.choose 3 ≤ s^3 := Nat.choose_le_pow _ _
    have h₂ : s^3 ≤ (200:ℕ)^3 := Nat.pow_le_pow_left hs₂₀₀ _
    have h₃ : s.choose 3 ≤ 8000000 := h₁.trans h₂
    exact_mod_cast h₃
  have hchoose : (n.choose s:ℝ) ≤ (n:ℝ)^s := by
    exact_mod_cast Nat.choose_le_pow n s
  have hchoose' : ((s.choose 3).choose (s-1):ℝ) ≤ (8000000:ℝ)^(s-1) := by
    have hh : ((s.choose 3).choose (s-1):ℝ) ≤ (s.choose 3:ℝ)^(s-1) := by
      exact_mod_cast Nat.choose_le_pow (s.choose 3) (s-1)
    exact hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _)
  have hnPow : (n:ℝ)^s = (n:ℝ)^(s-1)*(n:ℝ) := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hpbase : ((n:ℝ)*8000000)*(L/(n:ℝ)) = 8000000*L := by
    field_simp [hn'.ne']
  calc
    _ ≤ (n:ℝ)^s*(8000000:ℝ)^(s-1)*(L/(n:ℝ))^(s-1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hchoose hchoose' (Nat.cast_nonneg _) (pow_nonneg hn'.le _))
        (pow_nonneg (div_nonneg hL' hn'.le) _)
    _ = (n:ℝ)*(((n:ℝ)*8000000)*(L/(n:ℝ)))^(s-1) := by
      rw [mul_pow,mul_pow,hnPow]
      ring
    _ = (n:ℝ)*(8000000*L)^(s-1) := by rw [hpbase]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith only [hL] : (1:ℝ) ≤ 8000000*L) (by omega)) hn'.le

theorem small_obstruction_sum_le (n : ℕ) (L : ℝ) (hn : 0 < n) (hL : 1 ≤ L) :
    (∑ s ∈ Finset.Icc (2:ℕ) 200,
      (n.choose s:ℝ)*((s.choose 3).choose (s-1):ℝ)*(L/(n:ℝ))^(s-1))
      ≤ 200*(n:ℝ)*(8000000*L)^199 := by
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hbase : 0 ≤ 8000000*L := by linarith only [hL]
  calc
    _ ≤ ∑ _s ∈ Finset.Icc (2:ℕ) 200,(n:ℝ)*(8000000*L)^199 := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hs₂,hs₂₀₀⟩ := Finset.mem_Icc.mp hs
      exact small_obstruction_term_le n s L hn hL hs₂ hs₂₀₀
    _ = ((Finset.Icc (2:ℕ) 200).card:ℝ)*((n:ℝ)*(8000000*L)^199) := by
      simp [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (200:ℝ)*((n:ℝ)*(8000000*L)^199) :=
      mul_le_mul_of_nonneg_right (by norm_num [Nat.card_Icc]) (mul_nonneg hn' (pow_nonneg hbase _))
    _ = _ := by ring

theorem small_obstruction_expectation_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : ℝ) (hn : 0 < Fintype.card V) (hL : 1 ≤ L) (hp₁ : L / (Fintype.card V:ℝ) ≤ 1) :
    Pseudorandom.pE (bernoulli (E:=Finset V) (L/(Fintype.card V:ℝ)))
      (fun ω => (obstructionCount V (Finset.Icc 2 200) ω:ℝ)) ≤
      200*(Fintype.card V:ℝ)*(8000000*L)^199 := by
  have hp₀ : 0 ≤ L / (Fintype.card V:ℝ) := div_nonneg (one_pos.le.trans hL) (Nat.cast_nonneg _)
  rw [obstruction_expectation _ hp₀ hp₁]
  exact small_obstruction_sum_le _ L hn hL

end P837Moments

namespace P837Pair

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem full_pool_pair_card (p : VPair V) :
    (((Finset.univ : Finset V).powersetCard 3).filter (fun t => p.val ⊆ t)).card =
      Fintype.card V-2 := by
  classical
  let C : Finset V := Finset.univ \ p.val
  let f := fun x : V => insert x p.val
  have hinj : Set.InjOn f (↑C : Set V) := by
    intro x hx y hy hh
    have hx' : x ∉ p.val := (Finset.mem_sdiff.mp (show x ∈ C from hx)).2
    have hmem : x ∈ f x := Finset.mem_insert_self _ _
    rw [hh] at hmem
    exact (Finset.mem_insert.mp hmem).resolve_right hx'
  have himage : C.image f = ((Finset.univ : Finset V).powersetCard 3).filter
      (fun t => p.val ⊆ t) := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      have hx' : x ∉ p.val := (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
      · rw [Finset.card_insert_of_notMem hx',p.property]
      · exact Finset.subset_insert _ _
    · intro ht
      obtain ⟨ht, hsub⟩ := Finset.mem_filter.mp ht
      have ht₃ := (Finset.mem_powersetCard.mp ht).2
      have hp₂ := p.property
      have hpos : 0 < (t \ p.val).card := by rw [Finset.card_sdiff_of_subset hsub,ht₃,hp₂]; decide
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hxt,hxp⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxp⟩,?_⟩
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hxt,hsub⟩)
      rw [Finset.card_insert_of_notMem hxp,ht₃,hp₂]
  rw [←himage,Finset.card_image_of_injOn hinj]
  dsimp [C]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,p.property]

end P837Pair

end PMCombined12

/- Proof module: P837SparseHostCompleteV3. -/
section PMCombined13

namespace P837SparseHost
open Finset Pseudorandom P837Pair P837Moments P837SparseParameters
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

private def pairInc (q : VPair V) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter (fun t => q.val ⊆ t)

private theorem pairSampleCount (q : VPair V) (ω : Outcome V) :
    P837PairMGF.count (pairInc q) ω = (pairDegree (inducedSample Finset.univ ω) q:ℝ) := by
  rw [P837PairMGF.count_eq_card_filter]
  have he : (pairInc q).filter (fun e => ω e = true) =
      (inducedSample Finset.univ ω).filter (fun e => q.val ⊆ e) := by
    ext e
    simp only [pairInc, inducedSample, Finset.mem_filter]
    tauto
  rw [he]
  rfl

set_option maxRecDepth 2500 in
theorem exists_sparse_host (matchLaw : P837Contracts.Matching) (hT : (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ)) :
    ∃ Q : Finset (Finset V),
      (∀ e ∈ Q, e.card = 3) ∧ (∀ q, pairDegree Q q ≤ 2) ∧
      Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
      (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
        (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
      (∀ S : Finset V, 200 < S.card →
        (S.card:ℝ) ≤ (Fintype.card V:ℝ)/(100*L (Real.log (Fintype.card V:ℝ))) →
        ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13) := by
  classical
  let N := Fintype.card V
  let n : ℝ := N
  let l := L (Real.log n)
  let p := l/n
  change (10:ℝ)^8 ≤ Real.log n at hT
  have hn : 0 < n := by
    by_contra! hn
    have hnn : 0 ≤ n := by dsimp [n]; positivity
    have hz := le_antisymm hn hnn
    rw [hz,Real.log_zero] at hT
    norm_num at hT
  have hnN : 0 < N := by exact_mod_cast (show (0:ℝ) < (N:ℝ) from hn)
  have hTpos : 0 ≤ Real.log n := by linarith only [hT]
  have hn12 : (12:ℝ) ≤ n := by
    have he := Real.quadratic_le_exp_of_nonneg hTpos
    rw [Real.exp_log hn] at he
    nlinarith only [hT,he,sq_nonneg (Real.log n)]
  have hnN2 : 2 ≤ N := by
    have hn2 : (2:ℝ) ≤ (N:ℝ) := (by norm_num : (2:ℝ) ≤ 12).trans hn12
    exact_mod_cast hn2
  have hl : (1:ℝ) ≤ l := by
    have h₁ : 1 ≤ Real.exp 2000 := Real.one_le_exp_iff.mpr (by norm_num)
    have h₂ : (1:ℝ) ≤ (Real.log n)^2 := by nlinarith only [hT]
    change 1 ≤ Real.exp 2000*(Real.log n)^2
    exact h₂.trans (le_mul_of_one_le_left (sq_nonneg _) h₁)
  have hl0 : 0 < l := lt_of_lt_of_le zero_lt_one hl
  obtain ⟨hp0,hp1,hBuf,hτn⟩ := prob_parameters hn hT
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  obtain ⟨B,hB,hBin,hLarge⟩ := choose_binary_bound hn hT
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := by
    unfold τ
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hpn : (Fintype.card (VPair V):ℝ) = n*(n-1)/2 := by
    rw [P837Pair.card_vertices, Nat.cast_choose_two]
  have hpair3 : 3 ≤ Fintype.card (VPair V) := by
    have hh : (3:ℝ) ≤ (Fintype.card (VPair V):ℝ) := by
      rw [hpn]
      nlinarith only [hn12, mul_nonneg hn.le (sub_nonneg.mpr hn12)]
    exact_mod_cast hh
  have hpair2 : 2*(Fintype.card (VPair V):ℝ) ≤ n^2 := by
    rw [hpn]
    nlinarith only [hn.le]
  have hpairPos : 0 < (Fintype.card (VPair V):ℝ) := by
    exact_mod_cast (show 0 < Fintype.card (VPair V) by omega)
  have hD := matching_parameter hn hpairPos hpair2 hT
  have hmean (q : VPair V) : l-τ*l/4 ≤ P837PairMGF.mean (pairInc q) p ∧
      P837PairMGF.mean (pairInc q) p ≤ l := by
    have he : P837PairMGF.mean (pairInc q) p = l-2*l/n := by
      unfold P837PairMGF.mean
      rw [show (pairInc q).card = N-2 by exact full_pool_pair_card q,Nat.cast_sub hnN2]
      change (n-2)*(l/n) = l-2*l/n
      field_simp [hn.ne']
    rw [he]
    have hz : 2*l/n ≤ τ*l/4 := by
      rw [div_le_iff₀ hn]
      have hk : (2:ℝ) ≤ τ*n/4 := by linarith only [hτn]
      nlinarith only [mul_le_mul_of_nonneg_right hk hl0.le]
    constructor
    · linarith only [hz]
    · have hh : 0 ≤ 2*l/n := by positivity
      linarith only [hh]
  have hPair : pProb (bernoulli (E:=Finset V) p) (badPair l) ≤ 1/8 := by
    have hb := P837PairMGF.all_pairs_bad_le (Finset.univ : Finset (VPair V)) pairInc p l τ
      hp0' hp1' hτ0 hτ1 (fun q _ => hmean q)
    have he : pProb (bernoulli (E:=Finset V) p) (badPair l) =
        pProb (P837PairMGF.bern p) (fun ω => ∃ q ∈ (Finset.univ : Finset (VPair V)),
          P837PairMGF.bad l τ (pairInc q) ω) := by
      apply pProb_congr
      intro ω
      simp only [badPair,P837PairMGF.bad,pairSampleCount,Finset.mem_univ,true_and,τ]
    rw [he]
    calc
      _ ≤ (Fintype.card (VPair V):ℝ)*(2*Real.exp (-(τ^2*l/64))) := by simpa only [Finset.card_univ] using hb
      _ ≤ n^2*Real.exp (-(τ^2*l/64)) := by
        rw [← mul_assoc, mul_comm (Fintype.card (VPair V):ℝ) 2]
        exact mul_le_mul_of_nonneg_right hpair2 (Real.exp_nonneg _)
      _ ≤ 1/8 := by simpa only [l, neg_div] using (pair_failure_small hn hT).le
  have hSmall : pProb (bernoulli (E:=Finset V) p) (badSmall (V:=V)) ≤ 1/8 := by
    have hz : 0 < n^2/1000 := by positivity
    have hs := obstruction_probability_bound (V:=V) p hp0' hp1' (Finset.Icc 2 200) (n^2/1000) hz
    change pProb (bernoulli (E:=Finset V) p) (badSmall (V:=V)) ≤ _ at hs
    have hc := small_obstruction_sum_le N l hnN hl
    calc
      _ ≤ _ := hs
      _ ≤ (200*n*(8000000*l)^199)/(n^2/1000) := div_le_div_of_nonneg_right hc hz.le
      _ = (200000*(8000000*l)^199)/n := by field_simp [hn.ne']; ring
      _ ≤ 1/8 := by simpa only [l] using (obstruction_failure_small hn hT).le
  have hMid : pProb (bernoulli (E:=Finset V) p) (badMiddle l) ≤ 1/8 := by
    apply middle_prob_of_size_bounds l p hp0' hp1'
    intro s hs hsr
    have hr : 100*l*(s:ℝ) ≤ n := by
      change (s:ℝ) ≤ n/(100*l) at hsr
      have hh := (le_div_iff₀ (show 0 < 100*l by positivity)).mp hsr
      linarith only [hh]
    have hu := P837SparseHostReal.fixed_size_choose_product_bound N s B l hl hB (by omega)
      hr hBin hLarge
    simpa only [pow_two] using hu
  exact host_from_event_bounds matchLaw l p hp0' hp1' hn12 hpair3 hD hBuf hPair hSmall hMid

end P837SparseHost

end PMCombined13

/- Proof module: P837SparseStatement. -/
section PMCombined14

namespace P837Contracts

def Sparse : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
    ∃ Q : Finset (Finset V),
      (∀ e ∈ Q, e.card = 3) ∧
      (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
      Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
      (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
        (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
      (∀ S : Finset V, 200 < S.card →
        (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
          (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
        ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)

end P837Contracts
end PMCombined14

/- Proof module: P837SparseContract. -/
section PMCombined15

namespace P837Contracts

theorem sparse_from_matching (m : Matching) : Sparse := by
  intro V _ _ hn
  obtain ⟨Q,h3,hd,hcard,hsmall,hmedium⟩ := P837SparseHost.exists_sparse_host (V := V) m hn
  exact ⟨Q,h3,fun q hq => hd ⟨q,hq⟩,hcard,hsmall,hmedium⟩

end P837Contracts
end PMCombined15

theorem goal : (
  (
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)) (D : ℝ),
      3 ≤ Fintype.card V →
      Real.exp 1000 * Real.log (2 * (Fintype.card V : ℝ)) ≤ D →
      (∀ e ∈ H, e.card = 3) →
      (∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1) →
      (∀ v : V, (1 - Real.exp (-100)) * D ≤ ((H.filter (fun e => v ∈ e)).card : ℝ) ∧
         ((H.filter (fun e => v ∈ e)).card : ℝ) ≤ (1 + Real.exp (-100)) * D) →
      ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
         ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤
           (1 / 100 : ℝ) * Fintype.card V
  ) → (
  ∀ (V : Type) [Fintype V] [DecidableEq V],
      (10:ℝ)^8 ≤ Real.log (Fintype.card V:ℝ) →
      ∃ Q : Finset (Finset V),
        (∀ e ∈ Q, e.card = 3) ∧
        (∀ q : Finset V, q.card = 2 → (Q.filter (fun e => q ⊆ e)).card ≤ 2) ∧
        Q.card = ⌊(3/10:ℝ)*(Fintype.card V:ℝ)^2⌋₊ ∧
        (∀ S : Finset V, 2 ≤ S.card → S.card ≤ 200 →
          (Q.filter (fun e => e ⊆ S)).card ≤ S.card - 2) ∧
        (∀ S : Finset V, 200 < S.card →
          (S.card:ℝ) ≤ (Fintype.card V:ℝ)/
            (100 * (Real.exp 2000 * (Real.log (Fintype.card V:ℝ))^2)) →
          ((Q.filter (fun e => e ⊆ S)).card:ℝ) ≤ (S.card:ℝ)^2/13)
  )
) :=
  by
    exact P837Contracts.sparse_from_matching

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_seed_sparse_host_v1
end
