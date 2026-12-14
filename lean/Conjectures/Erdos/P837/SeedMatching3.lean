import Mathlib

section
namespace ProofMesh.Node_p837_seed_matching3_v1
private abbrev proofMeshFrozenType : Prop :=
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
  )
section ProofMeshHelpers
/- Matching argument adapted from Juan Pablo Traverso Gianini.
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Full license accompanies the P837 source archive as LICENSE.
Upstream license at https://github.com/jtraverso/pseudorandom-hypergraph-matchings/blob/3957f3c0dbc34fd310cb5fecf7941fddc9ef6c8f/LICENSE
-/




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

section PM837Matching3

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

def meet (A : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  A.filter (fun f => ¬ Disjoint f T)

theorem mem_meet {A : Finset (Finset V)} {T : Finset V} {f : Finset V} :
    f ∈ meet A T ↔ f ∈ A ∧ ∃ u ∈ T, u ∈ f := by
  unfold meet
  rw [mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩

theorem degree_eq_sum (A : Finset (Finset V)) (u : V) :
    degree A u = ∑ f ∈ A, if u ∈ f then 1 else 0 := by
  unfold degree; rw [card_filter]

theorem codegree_eq_sum (A : Finset (Finset V)) (u w : V) :
    codegree A u w = ∑ f ∈ A, if u ∈ f ∧ w ∈ f then 1 else 0 := by
  unfold codegree; rw [card_filter]

theorem sum_degree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u = ∑ f ∈ A, (T.filter (· ∈ f)).card := by
  simp_rw [degree_eq_sum, card_filter]
  rw [sum_comm]

theorem card_meet_eq (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card = ∑ f ∈ A, if 0 < (T.filter (· ∈ f)).card then 1 else 0 := by
  unfold meet
  rw [card_filter]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  apply propext
  rw [Finset.not_disjoint_iff, card_pos, filter_nonempty_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩

theorem card_meet_le (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card ≤ ∑ u ∈ T, degree A u := by
  rw [card_meet_eq, sum_degree_eq]
  refine sum_le_sum fun f _ => ?_
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sum_codegree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w =
      ∑ f ∈ A, (T.filter (· ∈ f)).card * ((T.filter (· ∈ f)).card - 1) := by
  simp_rw [codegree_eq_sum]
  have h1 : ∀ u ∈ T, ∑ w ∈ T.erase u, ∑ f ∈ A, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      ∑ f ∈ A, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) := fun u _ => sum_comm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  set S := T.filter (· ∈ f)
  have h2 : ∀ u ∈ T, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      if u ∈ S then (S.erase u).card else 0 := by
    intro u hu
    by_cases huf : u ∈ f
    · have : u ∈ S := mem_filter.mpr ⟨hu, huf⟩
      rw [if_pos this]
      simp only [huf, true_and]
      rw [← card_filter]
      congr 1
      ext w
      simp [S, mem_filter, mem_erase]
      tauto
    · have : u ∉ S := fun h => huf (mem_filter.mp h).2
      rw [if_neg this]
      simp [huf]
  rw [sum_congr rfl h2, ← sum_filter]
  have h3 : T.filter (· ∈ S) = S := by
    ext u; simp only [mem_filter, S]; tauto
  rw [h3]
  have h4 : ∀ u ∈ S, (S.erase u).card = S.card - 1 := fun u hu => card_erase_of_mem hu
  rw [sum_congr rfl h4, sum_const, smul_eq_mul]

theorem sum_degree_le (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u ≤ (meet A T).card + ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w := by
  rw [sum_codegree_eq, card_meet_eq, sum_degree_eq, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  set k := (T.filter (· ∈ f)).card
  split_ifs with h
  · rcases k with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      nlinarith
  · omega

theorem abs_card_filter_sub_le {β : Type*} [DecidableEq β] (s : Finset β) (p q : β → Prop)
    [DecidablePred p] [DecidablePred q] (B : Finset β)
    (hB : ∀ x ∈ s, x ∉ B → (p x ↔ q x)) :
    |((s.filter p).card : ℝ) - (s.filter q).card| ≤ B.card := by
  have hp := card_filter_add_card_filter_not (s := s.filter p) (fun x => x ∈ B)
  have hq := card_filter_add_card_filter_not (s := s.filter q) (fun x => x ∈ B)
  have heq : (s.filter p).filter (fun x => ¬ x ∈ B) = (s.filter q).filter (fun x => ¬ x ∈ B) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mp h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mpr h2⟩, h3⟩
  have hpB : ((s.filter p).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  have hqB : ((s.filter q).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  rw [heq] at hp
  rw [abs_le]
  constructor
  · have : ((s.filter q).card : ℝ) ≤ (s.filter p).card + B.card := by
      have : (s.filter q).card ≤ (s.filter p).card + B.card := by omega
      exact_mod_cast this
    linarith
  · have : ((s.filter p).card : ℝ) ≤ (s.filter q).card + B.card := by
      have : (s.filter p).card ≤ (s.filter q).card + B.card := by omega
      exact_mod_cast this
    linarith

theorem codegree_le_degree (A : Finset (Finset V)) (u w : V) : codegree A u w ≤ degree A u :=
  card_le_card fun f hf => by
    simp only [mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.1⟩

theorem degree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) : degree A v ≤ degree B v :=
  card_le_card (filter_subset_filter _ h)

theorem codegree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (u w : V) :
    codegree A u w ≤ codegree B u w :=
  card_le_card (filter_subset_filter _ h)

theorem sum_codegree_erase [Fintype V] (A : Finset (Finset V)) (r : ℕ) (hA : IsUniform A r)
    (v : V) : ∑ w ∈ univ.erase v, codegree A v w = (r - 1) * degree A v := by
  simp_rw [codegree_eq_sum]
  rw [sum_comm, degree_eq_sum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  by_cases hv : v ∈ f
  · simp only [hv, true_and, if_true, mul_one]
    rw [← card_filter]
    have : (univ.erase v).filter (· ∈ f) = f.erase v := by
      ext w; simp [mem_erase]
    rw [this, card_erase_of_mem hv, hA f hf]
  · simp [hv]

end Pseudorandom
end PM837Matching3

section PM837Matching4

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Coin (V : Type*) := Finset V ⊕ V

noncomputable def qTrue (A : Finset (Finset V)) (a D : ℝ) : Coin V → ℝ
  | Sum.inl e => if e ∈ A then 1 - Real.exp (-a) else 0
  | Sum.inr v => 1 - Real.exp (-(a * max 0 (D - degree A v)))

noncomputable def roundP (A : Finset (Finset V)) (a D : ℝ) : Coin V → Bool → ℝ :=
  fun i b => if b then qTrue A a D i else 1 - qTrue A a D i

omit [Fintype V] in
theorem qTrue_mem (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) (i : Coin V) :
    0 ≤ qTrue A a D i ∧ qTrue A a D i ≤ 1 := by
  cases i with
  | inl e =>
    simp only [qTrue]
    split_ifs
    · constructor
      · have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · linarith [Real.exp_pos (-a)]
    · norm_num
  | inr v =>
    simp only [qTrue]
    constructor
    · have : Real.exp (-(a * max 0 (D - degree A v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (D - degree A v)])
      linarith
    · linarith [Real.exp_pos (-(a * max 0 (D - degree A v)))]

omit [Fintype V] in
theorem roundP_isPMF (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) :
    IsPMF (roundP A a D) := by
  refine ⟨fun i b => ?_, fun i => ?_⟩
  · have := qTrue_mem A ha D i
    cases b <;> simp [roundP] <;> linarith
  · simp [roundP]

def Dead (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : Prop :=
  (∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨ ω (Sum.inr v) = true

def deadDec (A : Finset (Finset V)) (ω : Coin V → Bool) : DecidablePred (Dead A ω) :=
  fun v => inferInstanceAs (Decidable ((∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨
    ω (Sum.inr v) = true))

local instance (A : Finset (Finset V)) (ω : Coin V → Bool) : DecidablePred (Dead A ω) :=
  deadDec A ω

def alive (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ∀ v ∈ e, ¬ Dead A ω v)

def acc (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ω (Sum.inl e) = true ∧
    ∀ f ∈ A, f ≠ e → ¬ Disjoint f e → ω (Sum.inl f) = false)

def degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : ℕ :=
  (A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u)).card

theorem alive_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : alive A ω ⊆ A :=
  filter_subset _ _

theorem acc_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : acc A ω ⊆ A :=
  filter_subset _ _

theorem acc_isMatching (A : Finset (Finset V)) (ω : Coin V → Bool) :
    IsMatching (acc A ω) := by
  intro e he f hf hef
  simp only [acc, mem_filter] at he hf
  by_contra hd
  have := he.2.2 f hf.1 (Ne.symm hef) (fun h => hd h.symm)
  rw [hf.2.1] at this
  exact Bool.noConfusion this

theorem disjoint_alive_acc (A : Finset (Finset V)) (ω : Coin V → Bool) :
    ∀ f ∈ alive A ω, ∀ g ∈ acc A ω, Disjoint f g := by
  intro f hf g hg
  simp only [alive, acc, mem_filter] at hf hg
  rw [Finset.disjoint_left]
  intro v hvf hvg
  exact hf.2 v hvf (Or.inl ⟨g, hg.1, hvg, hg.2.1⟩)

theorem degree_alive_le_degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) :
    degree (alive A ω) v ≤ degP A ω v := by
  unfold degree degP alive
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  exact ⟨he.1.1, he.2, fun u hu _ => he.1.2 u hu⟩

section Prob

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem roundP_inl_true {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) true = 1 - Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inl_false {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) false = Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inr_false (v : V) :
    roundP A a D (Sum.inr v) false = Real.exp (-(a * max 0 (D - degree A v))) := by
  simp [roundP, qTrue]

omit [Fintype V] in
theorem notDead_iff (T : Finset V) (ω : Coin V → Bool) :
    (∀ u ∈ T, ¬ Dead A ω u) ↔ ∀ i ∈ (meet A T).disjSum T, ω i = (fun _ => false) i := by
  constructor
  · intro h i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum, mem_meet] at hi
      obtain ⟨hfA, u, huT, huf⟩ := hi
      by_contra hc
      exact h u huT (Or.inl ⟨f, hfA, huf, by simpa using hc⟩)
    | inr u =>
      rw [inr_mem_disjSum] at hi
      by_contra hc
      exact h u hi (Or.inr (by simpa using hc))
  · intro h u huT hd
    rcases hd with ⟨f, hfA, huf, hω⟩ | hω
    · have := h (Sum.inl f) (inl_mem_disjSum.mpr (mem_meet.mpr ⟨hfA, u, huT, huf⟩))
      rw [hω] at this; exact Bool.noConfusion this
    · have := h (Sum.inr u) (inr_mem_disjSum.mpr huT)
      rw [hω] at this; exact Bool.noConfusion this

theorem prob_notDead (ha : 0 ≤ a) (T : Finset V) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-a) ^ (meet A T).card *
        ∏ u ∈ T, Real.exp (-(a * max 0 (D - degree A u))) := by
  rw [pProb_congr (notDead_iff A T), pProb_cylinder (roundP_isPMF A ha D), prod_disjSum]
  congr 1
  · rw [prod_congr rfl (fun f hf => roundP_inl_false A D (mem_meet.mp hf).1), prod_const]
  · exact prod_congr rfl (fun u _ => roundP_inr_false A D u)

theorem prob_notDead_eq_exp (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-(a * ((meet A T).card + ∑ u ∈ T, (D - degree A u)))) := by
  rw [prob_notDead A D ha, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have : ∀ u ∈ T, max 0 (D - degree A u) = D - degree A u := fun u hu =>
    max_eq_right (by linarith [hdeg u hu])
  rw [sum_congr rfl (fun u hu => by rw [this u hu])]
  rw [mul_add, mul_sum, sum_neg_distrib]
  ring

theorem prob_notDead_ge (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (T.card * D))) ≤ pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : ((meet A T).card : ℝ) ≤ ∑ u ∈ T, (degree A u : ℝ) := by
    exact_mod_cast card_meet_le A T
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

theorem prob_notDead_le (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D)
    (K : ℝ) (hK : 0 ≤ K) (hcod : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → (codegree A u w : ℝ) ≤ K) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) ≤
      Real.exp (-(a * (T.card * D - T.card ^ 2 * K))) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : (∑ u ∈ T, (degree A u : ℝ)) ≤ (meet A T).card +
      ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) := by
    exact_mod_cast sum_degree_le A T
  have h2 : ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) ≤ T.card ^ 2 * K := by
    calc ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ)
        ≤ ∑ u ∈ T, ∑ w ∈ T.erase u, K := sum_le_sum fun u hu => sum_le_sum fun w hw =>
          hcod u hu w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
      _ = T.card * ((T.card - 1 : ℕ) : ℝ) * K := by
          rw [sum_congr rfl (fun u hu => by rw [sum_const, card_erase_of_mem hu]), sum_const]
          simp only [nsmul_eq_mul]; ring
      _ ≤ T.card ^ 2 * K := by
          have : ((T.card - 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast Nat.sub_le _ _
          rw [sq]; gcongr
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

theorem alive_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) :
    e ∈ alive A ω ↔ ∀ u ∈ e, ¬ Dead A ω u := by
  simp [alive, he]

theorem prob_alive_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (r : ℕ) (her : e.card = r)
    (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (r * D))) ≤ pProb (roundP A a D) (fun ω => e ∈ alive A ω) := by
  rw [pProb_congr (fun ω => alive_iff A ω he), ← her]
  exact prob_notDead_ge A D ha e hdeg

theorem acc_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    e ∈ acc A ω ↔ ∀ i ∈ (meet A e).disjSum (∅ : Finset V),
      ω i = (fun j => decide (j = Sum.inl e)) i := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  simp only [acc, mem_filter, he, true_and]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum] at hi
      by_cases hfe : f = e
      · subst hfe; simpa using h1
      · have hfA := (mem_meet.mp hi).1
        have hnd : ¬ Disjoint f e := by
          obtain ⟨_, u, hu1, hu2⟩ := mem_meet.mp hi
          rw [Finset.not_disjoint_iff]; exact ⟨u, hu2, hu1⟩
        simp [h2 f hfA hfe hnd, hfe]
    | inr u => simp at hi
  · intro h
    refine ⟨by simpa using h (Sum.inl e) (inl_mem_disjSum.mpr hem), fun f hfA hfe hnd => ?_⟩
    have hfm : f ∈ meet A e := by
      obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
      exact mem_meet.mpr ⟨hfA, u, hu2, hu1⟩
    simpa [hfe] using h (Sum.inl f) (inl_mem_disjSum.mpr hfm)

theorem prob_acc (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    pProb (roundP A a D) (fun ω => e ∈ acc A ω) =
      (1 - Real.exp (-a)) * Real.exp (-a) ^ ((meet A e).card - 1) := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  rw [pProb_congr (fun ω => acc_iff A ω he hne), pProb_cylinder (roundP_isPMF A ha D),
    prod_disjSum]
  simp only [prod_empty, mul_one]
  rw [← mul_prod_erase _ _ hem]
  simp only [decide_true]
  rw [roundP_inl_true A D he]
  congr 1
  rw [prod_congr rfl (g := fun _ => Real.exp (-a)) (fun f hf => by
      have h1 : decide (Sum.inl f = (Sum.inl e : Coin V)) = false := by
        simpa using ne_of_mem_erase hf
      rw [h1]; exact roundP_inl_false A D (mem_meet.mp (mem_of_mem_erase hf)).1),
    prod_const, card_erase_of_mem hem]

theorem prob_acc_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) (r : ℕ)
    (her : e.card = r) (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    (1 - Real.exp (-a)) * Real.exp (-(a * (r * D))) ≤
      pProb (roundP A a D) (fun ω => e ∈ acc A ω) := by
  rw [prob_acc A D ha he hne]
  apply mul_le_mul_of_nonneg_left _ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)])
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ r * D := by
    have h2 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ (meet A e).card := by
      exact_mod_cast Nat.sub_le _ _
    have h3 : ((meet A e).card : ℝ) ≤ ∑ u ∈ e, (degree A u : ℝ) := by
      exact_mod_cast card_meet_le A e
    have h4 : ∑ u ∈ e, (degree A u : ℝ) ≤ ∑ u ∈ e, D := sum_le_sum hdeg
    rw [sum_const, her, nsmul_eq_mul] at h4
    linarith
  nlinarith

end Prob

end Pseudorandom.Nibble
end PM837Matching4

section PM837Matching5

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

local instance (A : Finset (Finset V)) (ω : Coin V → Bool) : DecidablePred (Dead A ω) :=
  deadDec A ω

section Expectation

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

theorem degP_eq_sum (ω : Coin V → Bool) (v : V) :
    (degP A ω v : ℝ) = ∑ e ∈ A.filter (v ∈ ·),
      (if ∀ u ∈ e.erase v, ¬ Dead A ω u then (1 : ℝ) else 0) := by
  unfold degP
  have : A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u) =
      (A.filter (v ∈ ·)).filter (fun e => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u ⟨hu1, hu2⟩ => h2 u hu2 hu1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu1 hu2 => h2 u ⟨hu2, hu1⟩⟩
  rw [this, card_filter]
  push_cast
  rfl

theorem pE_degP (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) =
      ∑ e ∈ A.filter (v ∈ ·), pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
  simp_rw [degP_eq_sum]
  rw [pE_sum]
  refine sum_congr rfl fun e _ => ?_
  exact (pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)).symm

theorem pE_degP_le (ha : 0 ≤ a) (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) ≤
      D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
  rw [pE_degP]
  have hterm : ∀ e ∈ A.filter (v ∈ ·),
      pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) ≤
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
    intro e he
    rw [mem_filter] at he
    have hc : (e.erase v).card = r - 1 := by rw [card_erase_of_mem he.2, huni e he.1]
    have := prob_notDead_le A D ha (e.erase v) (fun u _ => hdeg u) K hK
      (fun u _ w _ huw => hcod u w huw)
    rwa [hc] at this
  calc _ ≤ ∑ e ∈ A.filter (v ∈ ·),
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) :=
        sum_le_sum hterm
    _ = (degree A v : ℝ) *
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
        rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg v) (Real.exp_pos _).le

end Expectation

section Gap

omit [Fintype V] in
theorem dead_update_inl (A : Finset (Finset V)) (ω : Coin V → Bool) (g : Finset V) (b : Bool)
    (u : V) (h : g ∉ A ∨ u ∉ g) :
    Dead A (Function.update ω (Sum.inl g) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inl g) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simp) _ _
  rw [h2]
  constructor
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      rw [Function.update_of_ne (by simpa using hfg)] at hω
      exact Or.inl ⟨f, hf, huf, hω⟩
    · exact Or.inr h3
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      refine Or.inl ⟨f, hf, huf, ?_⟩
      rw [Function.update_of_ne (by simpa using hfg)]; exact hω
    · exact Or.inr h3

omit [Fintype V] in
theorem dead_update_inr (A : Finset (Finset V)) (ω : Coin V → Bool) (w : V) (b : Bool)
    (u : V) (h : u ≠ w) :
    Dead A (Function.update ω (Sum.inr w) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inr w) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simpa using h) _ _
  have h3 : ∀ f : Finset V, Function.update ω (Sum.inr w) b (Sum.inl f) = ω (Sum.inl f) :=
    fun f => Function.update_of_ne (by simp) _ _
  simp only [h2, h3]

omit [Fintype V] [DecidableEq V] in
theorem degP_pred_congr (A : Finset (Finset V)) (ω₁ ω₂ : Coin V → Bool) (v : V) (e : Finset V)
    (h : v ∈ e → ∀ u ∈ e, u ≠ v → (Dead A ω₁ u ↔ Dead A ω₂ u)) :
    (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₁ u) ↔ (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₂ u) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mpr hd)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mp hd)⟩

noncomputable def cDeg (A : Finset (Finset V)) (v : V) : Coin V → ℝ
  | Sum.inl g => if g ∈ A then
      ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) else 0
  | Sum.inr w => if w = v then 0 else (codegree A v w : ℝ)

theorem degP_coordGap (A : Finset (Finset V)) (v : V) :
    CoordGap (fun ω => (degP A ω v : ℝ)) (cDeg A v) := by
  intro i ω b b'
  unfold degP
  cases i with
  | inl g =>
    by_cases hg : g ∈ A
    · simp only [cDeg, hg, if_true]
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have hug : u ∉ g := fun hug => heB (mem_filter.mpr ⟨heA, hve, u, hu, huv, hug⟩)
      rw [dead_update_inl A ω g b u (Or.inr hug), dead_update_inl A ω g b' u (Or.inr hug)]
    · simp only [cDeg, hg, if_false]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inl g) b)
          (Function.update ω (Sum.inl g) b') v e (fun _ u _ _ => by
            rw [dead_update_inl A ω g b u (Or.inl hg), dead_update_inl A ω g b' u (Or.inl hg)]))
      simpa using this
  | inr w =>
    by_cases hw : w = v
    · subst hw
      simp only [cDeg, if_true]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inr w) b)
          (Function.update ω (Sum.inr w) b') w e (fun _ u _ huv => by
            rw [dead_update_inr A ω w b u huv, dead_update_inr A ω w b' u huv]))
      simpa using this
    · simp only [cDeg, hw, if_false]
      unfold codegree
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have huw : u ≠ w := by
        rintro rfl
        exact heB (mem_filter.mpr ⟨heA, hve, hu⟩)
      rw [dead_update_inr A ω w b u huw, dead_update_inr A ω w b' u huw]

end Gap

section Tail

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem cDeg_nonneg (v : V) (i : Coin V) : 0 ≤ cDeg A v i := by
  cases i <;> simp only [cDeg] <;> split_ifs <;> positivity

omit [Fintype V] in
theorem cDeg_le (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (i : Coin V) :
    cDeg A v i ≤ r * K := by
  cases i with
  | inl g =>
    simp only [cDeg]
    split_ifs with hg
    · have hsub : A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆
          (g.erase v).biUnion (fun u => A.filter (fun e => v ∈ e ∧ u ∈ e)) := by
        intro e he
        simp only [mem_filter] at he
        obtain ⟨heA, hve, u, hue, huv, hug⟩ := he
        exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hug⟩, mem_filter.mpr ⟨heA, hve, hue⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ g.erase v, (codegree A v u : ℝ) := by
        unfold codegree; exact_mod_cast h1
      have h3 : ∑ u ∈ g.erase v, (codegree A v u : ℝ) ≤ ∑ u ∈ g.erase v, K :=
        sum_le_sum fun u hu => hcod v u (ne_of_mem_erase hu).symm
      have h4 : ((g.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := g) (a := v)
        rw [huni g hg] at this
        exact_mod_cast this
      rw [sum_const, nsmul_eq_mul] at h3
      nlinarith
    · have : (0 : ℝ) ≤ r := by positivity
      positivity
  | inr w =>
    simp only [cDeg]
    split_ifs with hw
    · positivity
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have := hcod v w (Ne.symm hw)
      nlinarith

omit [Fintype V] in
theorem sum_card_filter_meet_le (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (v : V) :
    ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤ r * D * D := by
  have hswap : ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) =
      ∑ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
    simp_rw [card_filter]
    push_cast
    exact sum_comm
  rw [hswap]
  have hterm : ∀ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
      if v ∈ e then r * D else 0 := by
    intro e he
    split_ifs with hve
    · have hsub : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆ meet A (e.erase v) := by
        intro g hg
        simp only [mem_filter] at hg
        obtain ⟨hgA, _, u, hue, huv, hug⟩ := hg
        exact mem_meet.mpr ⟨hgA, u, mem_erase.mpr ⟨huv, hue⟩, hug⟩
      have h1 : ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ e.erase v, (degree A u : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_meet_le A _)
      have h2 : ∑ u ∈ e.erase v, (degree A u : ℝ) ≤ ∑ u ∈ e.erase v, D :=
        sum_le_sum fun u _ => hdeg u
      have h3 : ((e.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := e) (a := v)
        rw [huni e he] at this
        exact_mod_cast this
      have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
      rw [sum_const, nsmul_eq_mul] at h2
      nlinarith
    · have : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) = ∅ := by
        ext g; simp [hve]
      simp [this]
  calc _ ≤ ∑ e ∈ A, (if v ∈ e then r * D else 0) := sum_le_sum hterm
    _ = (degree A v : ℝ) * (r * D) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    _ ≤ D * (r * D) := by
        have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
        exact mul_le_mul_of_nonneg_right (hdeg v) (by positivity)
    _ = r * D * D := by ring

theorem sum_q_cDeg_sq_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    ∑ i, qTrue A a D i * cDeg A v i ^ 2 ≤ 2 * a * r ^ 2 * K * D ^ 2 := by
  have hcle := cDeg_le A r huni hr K hK hcod v
  have hc0 := cDeg_nonneg A v
  rw [Fintype.sum_sum_type]
  
  have h1 : ∑ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
      a * (r * K) * (r * D * D) := by
    have hpt : ∀ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
        a * (r * K) * cDeg A v (Sum.inl g) := by
      intro g
      have hq : qTrue A a D (Sum.inl g) ≤ a ∨ cDeg A v (Sum.inl g) = 0 := by
        by_cases hg : g ∈ A
        · left; simp only [qTrue, hg, if_true]; linarith [Real.one_sub_le_exp_neg a]
        · right; simp [cDeg, hg]
      have hq0 := (qTrue_mem A ha D (Sum.inl g)).1
      rcases hq with hq | hq
      · have := hcle (Sum.inl g)
        have := hc0 (Sum.inl g)
        calc _ = qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) * cDeg A v (Sum.inl g) := by
              ring
          _ ≤ a * cDeg A v (Sum.inl g) * (r * K) := by gcongr
          _ = _ := by ring
      · rw [hq]; simp
    have hsum : ∑ g : Finset V, cDeg A v (Sum.inl g) ≤ r * D * D := by
      have : ∑ g : Finset V, cDeg A v (Sum.inl g) =
          ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
        simp only [cDeg]
        rw [← sum_filter]
        simp
      rw [this]
      exact sum_card_filter_meet_le A D r huni hdeg v
    calc _ ≤ ∑ g : Finset V, a * (r * K) * cDeg A v (Sum.inl g) := sum_le_sum fun g _ => hpt g
      _ = a * (r * K) * ∑ g : Finset V, cDeg A v (Sum.inl g) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  
  have h2 : ∑ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
      (a * D) * (r * K) * (r * D) := by
    have hpt : ∀ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
        (a * D) * (r * K) * cDeg A v (Sum.inr w) := by
      intro w
      have hq : qTrue A a D (Sum.inr w) ≤ a * D := by
        simp only [qTrue]
        have h3 := Real.one_sub_le_exp_neg (a * max 0 (D - degree A w))
        have h4 : max 0 (D - degree A w) ≤ D := max_le hD (by linarith [Nat.cast_nonneg (α := ℝ) (degree A w)])
        have h5 : a * max 0 (D - degree A w) ≤ a * D := mul_le_mul_of_nonneg_left h4 ha
        linarith
      have hq0 := (qTrue_mem A ha D (Sum.inr w)).1
      have := hcle (Sum.inr w)
      have := hc0 (Sum.inr w)
      calc _ = qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) * cDeg A v (Sum.inr w) := by ring
        _ ≤ (a * D) * cDeg A v (Sum.inr w) * (r * K) := by gcongr
        _ = _ := by ring
    have hsum : ∑ w : V, cDeg A v (Sum.inr w) ≤ r * D := by
      have : ∑ w : V, cDeg A v (Sum.inr w) = ∑ w ∈ univ.erase v, (codegree A v w : ℝ) := by
        rw [← add_sum_erase _ _ (mem_univ v)]
        simp only [cDeg, if_true, zero_add]
        refine sum_congr rfl fun w hw => ?_
        rw [if_neg (ne_of_mem_erase hw)]
      rw [this]
      have h3 := sum_codegree_erase A r huni v
      have h4 : ∑ w ∈ univ.erase v, (codegree A v w : ℝ) = ((r - 1 : ℕ) : ℝ) * degree A v := by
        exact_mod_cast h3
      rw [h4]
      have h5 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      have := hdeg v
      have : (0 : ℝ) ≤ degree A v := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ ∑ w : V, (a * D) * (r * K) * cDeg A v (Sum.inr w) := sum_le_sum fun w _ => hpt w
      _ = (a * D) * (r * K) * ∑ w : V, cDeg A v (Sum.inr w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  calc _ ≤ a * (r * K) * (r * D * D) + (a * D) * (r * K) * (r * D) := add_le_add h1 h2
    _ = 2 * a * r ^ 2 * K * D ^ 2 := by ring

theorem degP_tail (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (lam : ℝ) (hlam : 0 < lam) :
    pProb (roundP A a D) (fun ω => lam ≤ (degP A ω v : ℝ) -
        pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h := pE_upper_tail (roundP A a D) (roundP_isPMF A ha D) (fun ω => (degP A ω v : ℝ))
    (cDeg A v) (qTrue A a D) (fun _ => {true}) (r * K) (by positivity)
    (fun i => ⟨cDeg_nonneg A v i, cDeg_le A r huni hr K hK.le hcod v i⟩) (degP_coordGap A v)
    (by
      intro i ω b b' hb hb'
      simp only [mem_singleton] at hb hb'
      rw [Bool.eq_false_iff.mpr hb, Bool.eq_false_iff.mpr hb'])
    (fun i => by simp [roundP]) lam hlam
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hV := sum_q_cDeg_sq_le A D ha hD r huni hr hdeg K hK.le hcod v
  have hV0 : 0 ≤ ∑ i, qTrue A a D i * cDeg A v i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (qTrue_mem A ha D i).1 (sq_nonneg _)
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith

end Tail

end Pseudorandom.Nibble
end PM837Matching5

section PM837Matching6

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev State (V : Type*) := Finset (Finset V) × Finset (Finset V)

def Good (D : ℝ) (A : Finset (Finset V)) : Prop := ∀ v, (degree A v : ℝ) ≤ D

def next (S : State V) (ω : Coin V → Bool) : State V := (alive S.1 ω, S.2 ∪ acc S.1 ω)

def Inv (H : Finset (Finset V)) (S : State V) : Prop :=
  S.1 ⊆ H ∧ S.2 ⊆ H ∧ IsMatching S.2 ∧ ∀ f ∈ S.1, ∀ g ∈ S.2, Disjoint f g

theorem inv_next {H : Finset (Finset V)} {S : State V} (hS : Inv H S) (ω : Coin V → Bool) :
    Inv H (next S ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨(alive_subset _ ω).trans h1, union_subset h2 ((acc_subset _ ω).trans h1), ?_, ?_⟩
  · intro e he f hf hef
    simp only [next] at he hf
    rw [mem_union] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h3 e he f hf hef
    · exact (h4 f (acc_subset _ ω hf) e he).symm
    · exact h4 e (acc_subset _ ω he) f hf
    · exact acc_isMatching _ ω e he f hf hef
  · intro f hf g hg
    simp only [next] at hf hg
    rw [mem_union] at hg
    rcases hg with hg | hg
    · exact h4 f (alive_subset _ ω hf) g hg
    · exact disjoint_alive_acc _ ω f hf g hg

end Pseudorandom.Nibble
end PM837Matching6

section PM837Matching7

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def trim (A : Finset (Finset V)) (D' : ℝ) : Finset (Finset V) :=
  A.filter (fun e => ∀ v ∈ e, (degree A v : ℝ) ≤ D')

theorem trim_subset (A : Finset (Finset V)) (D' : ℝ) : trim A D' ⊆ A := filter_subset _ _

theorem trim_good (A : Finset (Finset V)) {D' : ℝ} (hD' : 0 ≤ D') : Good D' (trim A D') := by
  intro v
  by_cases hv : (degree A v : ℝ) ≤ D'
  · exact le_trans (by exact_mod_cast degree_mono (trim_subset A D') v) hv
  · have : degree (trim A D') v = 0 := by
      unfold degree
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he hve
      exact hv ((mem_filter.mp he).2 v hve)
    rw [this]; simpa using hD'

section Round

variable (A : Finset (Finset V)) {a D : ℝ}

theorem round_vertex_bad_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform A r) (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (v : V) :
    pProb (roundP A a D) (fun ω => D' < degree (alive A ω) v) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hP := roundP_isPMF A ha D
  refine le_trans (pProb_mono hP (T := fun ω =>
    lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) ?_)
    (degP_tail A D ha hD r hr huni hdeg K hK hcod v lam hlam)
  intro ω hv
  have hEle := pE_degP_le A D ha r huni hdeg K hK.le hcod v
  have h1 : (degree (alive A ω) v : ℝ) ≤ degP A ω v := by
    exact_mod_cast degree_alive_le_degP A ω v
  linarith

theorem round_trim_ge (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform A r) (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (hD'0 : 0 ≤ D') {e : Finset V} (he : e ∈ A) :
    Real.exp (-(a * (r * D))) -
        r * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) ≤
      pProb (roundP A a D) (fun ω => e ∈ trim (alive A ω) D' ∧
        Good D' (trim (alive A ω) D')) := by
  classical
  have hP := roundP_isPMF A ha D
  have h1 := prob_alive_ge A D ha he r (huni e he) (fun u _ => hdeg u)
  have h2 : pProb (roundP A a D) (fun ω => ∃ v ∈ e, D' < degree (alive A ω) v) ≤
      r * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
    refine (pProb_exists_le hP e _).trans ?_
    refine (sum_le_sum fun v _ => round_vertex_bad_le A ha hD r hr huni hdeg K hK hcod lam D'
      hlam hD' v).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, huni e he]
  have h3 : pProb (roundP A a D) (fun ω => e ∈ alive A ω) ≤
      pProb (roundP A a D) (fun ω => e ∈ trim (alive A ω) D' ∧
        Good D' (trim (alive A ω) D')) +
      pProb (roundP A a D) (fun ω => ∃ v ∈ e, D' < degree (alive A ω) v) := by
    refine (pProb_mono hP (T := fun ω => (e ∈ trim (alive A ω) D' ∧
      Good D' (trim (alive A ω) D')) ∨ ∃ v ∈ e, D' < degree (alive A ω) v) ?_).trans
      (pProb_or_le hP _ _)
    intro ω h
    by_cases hg : ∀ v ∈ e, (degree (alive A ω) v : ℝ) ≤ D'
    · exact Or.inl ⟨mem_filter.mpr ⟨h, hg⟩, trim_good _ hD'0⟩
    · push_neg at hg; exact Or.inr hg
  linarith

end Round

noncomputable def nextT (D' : ℝ) (S : State V) (ω : Coin V → Bool) : State V :=
  (trim (alive S.1 ω) D', S.2 ∪ acc S.1 ω)

theorem inv_nextT {H : Finset (Finset V)} {S : State V} {D' : ℝ} (hS : Inv H S)
    (ω : Coin V → Bool) : Inv H (nextT D' S ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := inv_next hS ω
  refine ⟨(trim_subset _ _).trans h1, h2, h3, fun f hf g hg => h4 f (trim_subset _ _ hf) g hg⟩

open Classical in
 
noncomputable def stepT (a D D' : ℝ) (μ : State V → ℝ) : State V → ℝ := fun S' =>
  ∑ S, μ S * (if Good D S.1 then
    pE (roundP S.1 a D) (fun ω => if nextT D' S ω = S' then 1 else 0)
    else if S = S' then 1 else 0)

open Classical in
 
noncomputable def procT (H : Finset (Finset V)) (a D : ℕ → ℝ) : ℕ → State V → ℝ
  | 0 => fun S => if S = (H, ∅) then 1 else 0
  | t + 1 => stepT (a t) (D t) (D (t + 1)) (procT H a D t)

open Classical in
theorem stepT_sum (a D D' : ℝ) (μ : State V → ℝ) (g : State V → ℝ) :
    ∑ S', stepT a D D' μ S' * g S' =
      ∑ S, μ S * (if Good D S.1 then pE (roundP S.1 a D) (fun ω => g (nextT D' S ω)) else g S) := by
  unfold stepT
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  split_ifs with hg
  · have : ∀ S', pE (roundP S.1 a D) (fun ω => if nextT D' S ω = S' then (1 : ℝ) else 0) * g S' =
        pE (roundP S.1 a D) (fun ω => (if nextT D' S ω = S' then (1 : ℝ) else 0) * g S') := by
      intro S'
      rw [mul_comm, ← pE_const_mul]
      congr 1; funext ω; ring
    simp_rw [this]
    rw [← pE_sum]
    congr 1; funext ω
    simp
  · simp

theorem stepT_nonneg (a D D' : ℝ) (ha : 0 ≤ a) {μ : State V → ℝ} (hμ : ∀ S, 0 ≤ μ S) (S' : State V) :
    0 ≤ stepT a D D' μ S' := by
  classical
  unfold stepT
  refine sum_nonneg fun S _ => mul_nonneg (hμ S) ?_
  split_ifs
  · exact pE_nonneg (roundP_isPMF S.1 ha D) fun ω => by split_ifs <;> norm_num
  · norm_num
  · norm_num

structure ParamsT (H : Finset (Finset V)) (r : ℕ) (K : ℝ) (a D lam : ℕ → ℝ) : Prop where
  hr : 1 ≤ r
  huni : IsUniform H r
  hK : 0 < K
  hcod : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ K
  ha : ∀ t, 0 ≤ a t
  hD : ∀ t, 0 ≤ D t
  hlam : ∀ t, 0 < lam t
  hstep : ∀ t, D t * Real.exp (-(a t * (((r - 1 : ℕ) : ℝ) * D t - ((r - 1 : ℕ) : ℝ) ^ 2 * K)))
    + lam t ≤ D (t + 1)
  hdeg0 : ∀ v, (degree H v : ℝ) ≤ D 0

noncomputable def betaT (r : ℕ) (K : ℝ) (a D lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  r * Real.exp (-(lam t ^ 2 / (2 * (2 * a t * r ^ 2 * K * D t ^ 2 + r * K * lam t))))

noncomputable def LseqT (r : ℕ) (K : ℝ) (a D lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => LseqT r K a D lam t * Real.exp (-(a t * (r * D t))) - betaT r K a D lam t

variable {H : Finset (Finset V)} {r : ℕ} {K : ℝ} {a D lam : ℕ → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem betaT_nonneg (t : ℕ) : 0 ≤ betaT r K a D lam t := by
  unfold betaT; positivity

theorem procT_nonneg (P : ParamsT H r K a D lam) : ∀ t S, 0 ≤ procT H a D t S
  | 0, S => by simp only [procT]; split_ifs <;> norm_num
  | t + 1, S => stepT_nonneg _ _ _ (P.ha t) (procT_nonneg P t) S

theorem procT_sum (P : ParamsT H r K a D lam) : ∀ t, ∑ S, procT H a D t S = 1
  | 0 => by simp [procT]
  | t + 1 => by
    classical
    have h := stepT_sum (a t) (D t) (D (t + 1)) (procT H a D t) (fun _ => 1)
    simp only [mul_one] at h
    simp only [procT]
    rw [h]
    calc _ = ∑ S, procT H a D t S := by
          refine sum_congr rfl fun S _ => ?_
          split_ifs
          · rw [pE_const (roundP_isPMF _ (P.ha t) _), mul_one]
          · rw [mul_one]
      _ = 1 := procT_sum P t

theorem procT_inv (P : ParamsT H r K a D lam) : ∀ t S, procT H a D t S ≠ 0 → Inv H S
  | 0, S => by
    intro h
    simp only [procT] at h
    split_ifs at h with hS
    · subst hS
      refine ⟨subset_refl _, empty_subset _, ?_, ?_⟩
      · intro e he; simp at he
      · intro f _ g hg; simp at hg
    · exact absurd rfl h
  | t + 1, S' => by
    classical
    intro h
    by_contra hinv
    apply h
    simp only [procT, stepT]
    refine sum_eq_zero fun S _ => ?_
    by_cases hμ : procT H a D t S = 0
    · rw [hμ, zero_mul]
    · have hS := procT_inv P t S hμ
      split_ifs with hg hSS
      · have : (fun ω => if nextT (D (t + 1)) S ω = S' then (1 : ℝ) else 0) = fun _ => 0 := by
          funext ω
          rw [if_neg]
          intro heq
          exact hinv (heq ▸ inv_nextT hS ω)
        rw [this, pE_const (roundP_isPMF _ (P.ha t) _), mul_zero]
      · exact absurd (hSS ▸ hS) hinv
      · rw [mul_zero]

omit [Fintype V] in
theorem ParamsT.uni_of_sub (P : ParamsT H r K a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    IsUniform A r := fun e he => P.huni e (h he)

omit [Fintype V] in
theorem ParamsT.cod_of_sub (P : ParamsT H r K a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K := fun u w huw =>
  le_trans (by exact_mod_cast codegree_mono h u w) (P.hcod u w huw)

open Classical in
 
theorem alive_geT (P : ParamsT H r K a D lam) {e : Finset V} (he : e ∈ H) : ∀ t,
    LseqT r K a D lam t ≤
      ∑ S, procT H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)
  | 0 => by
    simp only [procT, LseqT]
    rw [sum_eq_single (H, ∅)]
    · simp only [if_true, one_mul]
      rw [if_pos ⟨he, P.hdeg0⟩]
    · intro S _ hS; rw [if_neg hS, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  | t + 1 => by
    have ih := alive_geT P he t
    simp only [procT]
    rw [stepT_sum]
    have hper : ∀ S, procT H a D t S *
        (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) * Real.exp (-(a t * (r * D t))) -
          procT H a D t S * betaT r K a D lam t ≤
        procT H a D t S * (if Good (D t) S.1 then pE (roundP S.1 (a t) (D t))
          (fun ω => if e ∈ (nextT (D (t + 1)) S ω).1 ∧ Good (D (t + 1)) (nextT (D (t + 1)) S ω).1 then 1 else 0)
          else if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0) := by
      intro S
      have hμ0 := procT_nonneg P t S
      have hb := betaT_nonneg (r := r) (K := K) (a := a) (D := D) (lam := lam) t
      by_cases hμ : procT H a D t S = 0
      · simp [hμ]
      have hS := procT_inv P t S hμ
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D t) S.1
      · rw [if_pos hg]
        by_cases heS : e ∈ S.1
        · rw [if_pos ⟨heS, hg⟩, one_mul]
          have hround := round_trim_ge S.1 (P.ha t) (P.hD t) r P.hr (P.uni_of_sub hS.1)
            hg K P.hK (P.cod_of_sub hS.1) (lam t) (D (t + 1)) (P.hlam t) (P.hstep t)
            (P.hD (t + 1)) heS
          rw [← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          exact hround
        · rw [if_neg (fun h => heS h.1), zero_mul, zero_sub]
          have := pE_nonneg (roundP_isPMF S.1 (P.ha t) (D t))
            (f := fun ω => if e ∈ (nextT (D (t + 1)) S ω).1 ∧ Good (D (t + 1)) (nextT (D (t + 1)) S ω).1 then (1 : ℝ) else 0)
            (fun ω => by split_ifs <;> norm_num)
          linarith
      · rw [if_neg hg, if_neg (show ¬(e ∈ S.1 ∧ Good (D t) S.1) from fun h => hg h.2), zero_mul,
          zero_sub]
        have : (0 : ℝ) ≤ if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    calc LseqT r K a D lam (t + 1)
        = LseqT r K a D lam t * Real.exp (-(a t * (r * D t))) - betaT r K a D lam t := rfl
      _ ≤ (∑ S, procT H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)) *
            Real.exp (-(a t * (r * D t))) - betaT r K a D lam t := by
          gcongr
      _ = ∑ S, (procT H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) *
            Real.exp (-(a t * (r * D t))) - procT H a D t S * betaT r K a D lam t) := by
          rw [sum_sub_distrib, ← sum_mul, ← sum_mul, procT_sum P t, one_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

open Classical in
 
theorem inM_geT (P : ParamsT H r K a D lam) {e : Finset V} (he : e ∈ H) : ∀ T,
    ∑ t ∈ range T, LseqT r K a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ S, procT H a D T S * (if e ∈ S.2 then 1 else 0)
  | 0 => by
    simp only [range_zero, sum_empty, procT]
    exact sum_nonneg fun S _ => by split_ifs <;> norm_num
  | T + 1 => by
    have ih := inM_geT P he T
    have hal := alive_geT P he T
    have hne : e.Nonempty := by
      rw [← card_pos, P.huni e he]; exact P.hr
    set acc0 := (1 - Real.exp (-a T)) * Real.exp (-(a T * (r * D T))) with hacc0
    have hacc_nonneg : 0 ≤ acc0 := by
      have : Real.exp (-a T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [P.ha T])
      have : 0 ≤ 1 - Real.exp (-a T) := by linarith
      positivity
    simp only [procT]
    rw [stepT_sum, sum_range_succ]
    have hper : ∀ S, procT H a D T S * (if e ∈ S.2 then 1 else 0) +
        procT H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0 ≤
        procT H a D T S * (if Good (D T) S.1 then pE (roundP S.1 (a T) (D T))
          (fun ω => if e ∈ (nextT (D (T + 1)) S ω).2 then 1 else 0)
          else if e ∈ S.2 then 1 else 0) := by
      intro S
      have hμ0 := procT_nonneg P T S
      by_cases hμ : procT H a D T S = 0
      · simp [hμ]
      have hS := procT_inv P T S hμ
      rw [mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D T) S.1
      · rw [if_pos hg]
        by_cases heM : e ∈ S.2
        · have heA : e ∉ S.1 := by
            intro heA
            have := hS.2.2.2 e heA e heM
            rw [disjoint_self_iff_empty] at this
            exact hne.ne_empty this
          rw [if_pos heM, if_neg (fun h => heA h.1), zero_mul, add_zero]
          have : (fun ω => if e ∈ (nextT (D (T + 1)) S ω).2 then (1 : ℝ) else 0) = fun _ => 1 := by
            funext ω; rw [if_pos]; simp [nextT, heM]
          rw [this, pE_const (roundP_isPMF _ (P.ha T) _)]
        · rw [if_neg heM, zero_add]
          have heq : (fun ω => if e ∈ (nextT (D (T + 1)) S ω).2 then (1 : ℝ) else 0) =
              fun ω => if e ∈ acc S.1 ω then 1 else 0 := by
            funext ω
            simp [nextT, heM]
          rw [heq, ← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          by_cases heA : e ∈ S.1
          · rw [if_pos ⟨heA, hg⟩, one_mul]
            exact prob_acc_ge S.1 (D T) (P.ha T) heA hne r (P.huni e he) (fun u _ => hg u)
          · rw [if_neg (fun h => heA h.1), zero_mul]
            exact pProb_nonneg (roundP_isPMF _ (P.ha T) _) _
      · have hno : ¬(e ∈ S.1 ∧ Good (D T) S.1) := fun h => hg h.2
        simp only [if_neg hg, if_neg hno, zero_mul, add_zero] <;> exact le_rfl
    calc _ ≤ (∑ S, procT H a D T S * (if e ∈ S.2 then 1 else 0)) +
          (∑ S, procT H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0)) * acc0 := by
          gcongr
      _ = ∑ S, (procT H a D T S * (if e ∈ S.2 then 1 else 0) +
          procT H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0) := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

noncomputable def outMT (H : Finset (Finset V)) (a D : ℕ → ℝ) (T : ℕ) :
    Finset (Finset V) → ℝ :=
  fun M => ∑ A : Finset (Finset V), procT H a D T (A, M)

theorem outMT_nonneg (P : ParamsT H r K a D lam) (T : ℕ) (M : Finset (Finset V)) :
    0 ≤ outMT H a D T M :=
  sum_nonneg fun _ _ => procT_nonneg P T _

theorem outMT_sum (P : ParamsT H r K a D lam) (T : ℕ) : ∑ M, outMT H a D T M = 1 := by
  unfold outMT
  rw [sum_comm, ← procT_sum P T, ← Fintype.sum_prod_type']

theorem outMT_support (P : ParamsT H r K a D lam) (T : ℕ) (M : Finset (Finset V))
    (h : outMT H a D T M ≠ 0) : IsMatching M ∧ M ⊆ H := by
  unfold outMT at h
  obtain ⟨_, _, hA⟩ := exists_ne_zero_of_sum_ne_zero h
  have := procT_inv P T _ hA
  exact ⟨this.2.2.1, this.2.1⟩

open Classical in
theorem outMT_marginal (P : ParamsT H r K a D lam) (T : ℕ) {e : Finset V} (he : e ∈ H) :
    ∑ t ∈ range T, LseqT r K a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ M, outMT H a D T M * (if e ∈ M then 1 else 0) := by
  refine (inM_geT P he T).trans (le_of_eq ?_)
  unfold outMT
  simp_rw [sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']

end Pseudorandom.Nibble
end PM837Matching7

namespace P837

noncomputable def innerTolerance (r : ℕ) (ε : ℝ) : ℝ :=
  let ε₁ := min ε 1
  let θ : ℝ := ε₁ / (8 * ((r:ℝ) + 3))
  let c := Real.exp (-(((r - 1 : ℕ) : ℝ) * θ))
  let T : ℕ := ⌈Real.log (4 / ε₁) / θ⌉₊
  let cT := c ^ T
  let Z := θ ^ 3 * cT * c ^ 2 / (6 * (r:ℝ) ^ 2)
  let w := ε₁ * cT / (4 * ((T:ℝ) ^ 2 + 1) * θ * (r:ℝ))
  min (θ * cT / (2 * (r:ℝ) ^ 2)) (Z * w)

noncomputable def outerTolerance (r : ℕ) (ε : ℝ) : ℝ :=
  min (innerTolerance r (ε/2)) (min (ε/2) (1/2))

theorem expNeg100_lt : Real.exp (-100) < 1 / (10:ℝ)^40 := by
  have he : (8/3:ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 : 100 < Real.exp (5:ℝ) := by
    have h := pow_lt_pow_left₀ he (by norm_num : (0:ℝ) ≤ 8/3) (by norm_num : (5:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at h
    exact (by norm_num : (100:ℝ) < (8/3)^5).trans (by simpa using h)
  have h := pow_lt_pow_left₀ h5 (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (20:ℕ)≠0)
  rw [← Real.exp_nat_mul] at h
  have h100 : (10:ℝ)^40 < Real.exp 100 := by norm_num at h ⊢; exact h
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) h100

theorem pippenger3_inner_bound : 1 / (10:ℝ)^38 < innerTolerance 3 (1/200) := by
  let θ : ℝ := 1/9600
  let c : ℝ := Real.exp (-(2*θ))
  let T : ℕ := ⌈Real.log 800 / θ⌉₊
  let cT : ℝ := c ^ T
  have hθ : 0 < θ := by norm_num [θ]
  have he : (8/3:ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he7 : 800 < Real.exp (7:ℝ) := by
    have h := pow_lt_pow_left₀ he (by norm_num : (0:ℝ) ≤ 8/3) (by norm_num : (7:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at h
    have h' : (8/3:ℝ)^7 < Real.exp 7 := by simpa using h
    exact (by norm_num : (800:ℝ) < (8/3)^7).trans h'
  have hlog : Real.log 800 < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).2 he7
  have hL0 : 0 ≤ Real.log 800 := Real.log_nonneg (by norm_num)
  have hT : (T:ℝ) < 70000 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hL0 hθ.le)
    change (T:ℝ) < Real.log 800 / θ + 1 at h
    dsimp [θ] at h
    linarith
  have hcT : 1/(10:ℝ)^7 < cT := by
    have he' : Real.exp 1 < (11/4:ℝ) :=
      Real.exp_one_lt_d9.trans (by norm_num)
    have h := pow_lt_pow_left₀ he' (Real.exp_pos 1).le (by norm_num : (15:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at h
    have h' : Real.exp 15 < (11/4:ℝ)^15 := by simpa using h
    have he15 : Real.exp 15 < (10:ℝ)^7 := h'.trans (by norm_num)
    have hrec : 1/(10:ℝ)^7 < Real.exp (-15) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) he15
    apply hrec.trans
    dsimp only [cT,c]
    rw [← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    dsimp [θ]
    linarith
  have hc₂ : (1/2:ℝ) ≤ c^2 := by
    dsimp only [c]
    rw [← Real.exp_nat_mul]
    have h := Real.add_one_le_exp ((2:ℝ) * -(2*θ))
    norm_num [θ] at h ⊢
    linarith
  have hT₀ : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hθ₂ : ((1:ℝ)/10000)^2 ≤ θ^2 := by norm_num [θ]
  have hcT₂ : ((1:ℝ)/10^7)^2 ≤ cT^2 :=
    pow_le_pow_left₀ (by positivity) hcT.le 2
  have hnum : 1/(4*(10:ℝ)^24) ≤ (1/200:ℝ)*θ^2*cT^2*c^2 := by
    calc
      _ = (1/200:ℝ)*((1:ℝ)/10000)^2*((1:ℝ)/10^7)^2*(1/2) := by norm_num
      _ ≤ (1/200:ℝ)*θ^2*((1:ℝ)/10^7)^2*(1/2) := by gcongr
      _ ≤ (1/200:ℝ)*θ^2*cT^2*(1/2) := by gcongr
      _ ≤ _ := by gcongr
  have hden : 648*((T:ℝ)^2+1) ≤ 4*(10:ℝ)^12 := by
    have h := pow_le_pow_left₀ hT₀ hT.le 2
    nlinarith only [h]
  have hl : 1/(10:ℝ)^38 < θ*cT/18 := by
    have hh := mul_lt_mul_of_pos_left hcT hθ
    dsimp [θ] at hh ⊢
    linarith
  have hr : 1/(10:ℝ)^38 < (1/200:ℝ)*θ^2*cT^2*c^2 / (648*((T:ℝ)^2+1)) := by
    apply (lt_div_iff₀ (by positivity)).2
    calc
      _ ≤ (1/(10:ℝ)^38)*(4*(10:ℝ)^12) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ < 1/(4*(10:ℝ)^24) := by norm_num
      _ ≤ _ := hnum
  have heq : innerTolerance 3 (1/200) =
      min (θ*cT/18) ((1/200:ℝ)*θ^2*cT^2*c^2 / (648*((T:ℝ)^2+1))) := by
    unfold innerTolerance
    simp only [min_eq_left (by norm_num : (1/200:ℝ) ≤ 1), Nat.reduceSub, Nat.cast_ofNat]
    have hA : (1/200:ℝ)/(8*(3+3))=θ := by norm_num [θ]
    have hL : (4:ℝ)/(1/200)=800 := by norm_num
    rw [hA,hL]
    change min (θ*cT/(2*3^2)) ((θ^3*cT*c^2/(6*3^2))*((1/200)*cT/(4*((T:ℝ)^2+1)*θ*3))) = _
    have hTd : (T:ℝ)^2+1 ≠ 0 := by positivity
    congr 1 <;> (field_simp [hθ.ne',hTd] <;> ring)
  rw [heq]
  exact lt_min hl hr

theorem pippenger3_outer_bound : 2*Real.exp (-100) < outerTolerance 3 (1/100) := by
  have he := expNeg100_lt
  have hbig : 2*Real.exp (-100) < (1:ℝ)/10^38 := by
    calc _ < 2*(1/(10:ℝ)^40) := by gcongr
         _ < _ := by norm_num
  unfold outerTolerance
  rw [show (1/100:ℝ)/2=1/200 by norm_num]
  exact lt_min (hbig.trans pippenger3_inner_bound)
    (lt_min (hbig.trans (by norm_num)) (hbig.trans (by norm_num)))

end P837

namespace Pseudorandom.Nibble

theorem exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := exp_le_one_add_add_sq_div y (1 / 2) (by rw [abs_of_nonneg hy0]; exact hy1)
    (by norm_num)
  have : y ^ 2 / (2 * (1 - 1 / 2)) = y ^ 2 := by ring
  rw [this] at h
  nlinarith

theorem one_sub_exp_neg_le {a : ℝ} : 1 - Real.exp (-a) ≤ a := by
  linarith [Real.one_sub_le_exp_neg a]

theorem one_sub_exp_neg_ge {a : ℝ} (ha : 0 ≤ a) : a - a ^ 2 / 2 ≤ 1 - Real.exp (-a) := by
  have h1 := Real.quadratic_le_exp_of_nonneg ha
  have hpos : 0 < 1 + a + a ^ 2 / 2 := by positivity
  have h2 : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + a + a ^ 2 / 2) ≤ 1 - a + a ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (a ^ 2)]
  linarith

end Pseudorandom.Nibble

namespace Pseudorandom.Nibble

open Finset

theorem LseqT_ge {r : ℕ} {K : ℝ} {a D lam : ℕ → ℝ}
    (q bb : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbb : 0 ≤ bb)
    (hq : ∀ t, Real.exp (-(a t * (r * D t))) = q) (hb : ∀ t, betaT r K a D lam t ≤ bb) :
    ∀ t : ℕ, q ^ t - t * bb ≤ LseqT r K a D lam t
  | 0 => by simp [LseqT]
  | t + 1 => by
    have ih := LseqT_ge q bb hq0 hq1 hbb hq hb t
    simp only [LseqT, hq t]
    have h1 : (q ^ t - t * bb) * q ≤ LseqT r K a D lam t * q :=
      mul_le_mul_of_nonneg_right ih hq0
    have h2 : t * bb * q ≤ t * bb := by
      have : (0 : ℝ) ≤ t * bb := by positivity
      nlinarith
    have h3 := hb t
    have h4 : (q ^ t - t * bb) * q = q ^ (t + 1) - t * bb * q := by ring
    push_cast
    linarith

theorem marginal_sum_bound_gen (T : ℕ) (r θ q y bb D ζ A : ℝ) (as L : ℕ → ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hD : 0 < D) (hbb : 0 ≤ bb)
    (hy1 : y < 1) (h1y : 1 - y ≤ θ * (1 + 2 * θ))
    (hyT : y ^ T ≤ ζ) (hζ : ζ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqr : 1 - r * θ ≤ q) (has0 : ∀ t, 0 ≤ as t) (hasA : ∀ t, as t ≤ A) (hAθ : A ≤ θ)
    (hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D)
    (hL : ∀ t, q ^ t - t * bb ≤ L t) :
    (1 - r * θ) * (1 - 5 / 2 * θ) * (1 - ζ) - D * (T ^ 2 * bb * A) ≤
      D * ∑ t ∈ range T, L t * ((1 - Real.exp (-as t)) * q) := by
  have hA0 : 0 ≤ A := (has0 0).trans (hasA 0)
  have hterm : ∀ t ∈ range T, θ * q * y ^ t / D * (1 - θ / 2) - t * bb * A ≤
      L t * ((1 - Real.exp (-as t)) * q) := by
    intro t ht
    have htT := mem_range.mp ht
    have ha0 := has0 t
    have ha1 := (hasA t).trans hAθ
    have hF0 : 0 ≤ (1 - Real.exp (-as t)) * q := by
      have : Real.exp (-as t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (by linarith) hq0
    have hFle : (1 - Real.exp (-as t)) * q ≤ as t * q :=
      mul_le_mul_of_nonneg_right one_sub_exp_neg_le hq0
    have hFge : (as t - as t ^ 2 / 2) * q ≤ (1 - Real.exp (-as t)) * q :=
      mul_le_mul_of_nonneg_right (one_sub_exp_neg_ge ha0) hq0
    have hqt0 : 0 ≤ q ^ t := pow_nonneg hq0 t
    have h1 : (q ^ t - t * bb) * ((1 - Real.exp (-as t)) * q) ≤
        L t * ((1 - Real.exp (-as t)) * q) := mul_le_mul_of_nonneg_right (hL t) hF0
    have h2 : q ^ t * ((as t - as t ^ 2 / 2) * q) ≤ q ^ t * ((1 - Real.exp (-as t)) * q) :=
      mul_le_mul_of_nonneg_left hFge hqt0
    have htb : (0 : ℝ) ≤ t * bb := by positivity
    have h3 : t * bb * ((1 - Real.exp (-as t)) * q) ≤ t * bb * A := by
      apply mul_le_mul_of_nonneg_left _ htb
      calc _ ≤ as t * q := hFle
        _ ≤ A * 1 := mul_le_mul (hasA t) hq1 hq0 hA0
        _ = A := mul_one A
    have h4 : q ^ t * ((as t - as t ^ 2 / 2) * q) =
        q ^ (t + 1) * as t * (1 - as t / 2) := by ring
    have h5 : θ * q * y ^ t / D * (1 - θ / 2) ≤ q ^ (t + 1) * as t * (1 - as t / 2) := by
      rw [← hmain t htT]
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at hsum
  have hs1 : ∑ i ∈ range T, θ * q * y ^ i / D = θ * q / D * ∑ i ∈ range T, y ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs1] at hsum
  have hgeom : ∑ t ∈ range T, y ^ t = (1 - y ^ T) / (1 - y) := by
    rw [geom_sum_eq hy1.ne, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hgeom2 : (1 - ζ) / (1 + 2 * θ) ≤ θ * ∑ t ∈ range T, y ^ t := by
    rw [hgeom, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith)]
    have : 0 ≤ 1 - ζ := by linarith
    have h1 : (1 - ζ) * (1 - y) ≤ (1 - ζ) * (θ * (1 + 2 * θ)) :=
      mul_le_mul_of_nonneg_left h1y this
    have h2 : (1 - ζ) ≤ 1 - y ^ T := by linarith
    have h3 : (1 - ζ) * (θ * (1 + 2 * θ)) ≤ (1 - y ^ T) * (θ * (1 + 2 * θ)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hcnt : ∑ t ∈ range T, (t : ℝ) ≤ T ^ 2 := by
    calc ∑ t ∈ range T, (t : ℝ) ≤ ∑ t ∈ range T, (T : ℝ) :=
          sum_le_sum fun t ht => by exact_mod_cast (mem_range.mp ht).le
      _ = (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hstep1 : D * (θ * q / D * (∑ t ∈ range T, y ^ t) * (1 - θ / 2)) =
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) := by
    field_simp
  have hstep2 : D * ((∑ t ∈ range T, (t : ℝ)) * bb * A) ≤ D * (T ^ 2 * bb * A) := by
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hsum hD.le
  rw [mul_sub, hstep1] at hmul
  have hB : q * (1 - θ / 2) * ((1 - ζ) / (1 + 2 * θ)) ≤
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) :=
    mul_le_mul_of_nonneg_left hgeom2 (by nlinarith)
  have hA : (1 - 5 / 2 * θ) * (1 - ζ) ≤ (1 - θ / 2) * ((1 - ζ) / (1 + 2 * θ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have : 0 ≤ 1 - ζ := by linarith
    have : (1 - 5 / 2 * θ) * (1 + 2 * θ) ≤ 1 - θ / 2 := by nlinarith
    nlinarith
  have hC : (1 - r * θ) * ((1 - 5 / 2 * θ) * (1 - ζ)) ≤
      q * ((1 - θ / 2) * ((1 - ζ) / (1 + 2 * θ))) := by
    apply mul_le_mul hqr hA (by nlinarith) hq0
  rw [← sum_mul] at hmul
  have e : q * (1 - θ / 2) * ((1 - ζ) / (1 + 2 * θ)) =
    q * ((1 - θ / 2) * ((1 - ζ) / (1 + 2 * θ))) := by ring
  have e2 : (1 - r * θ) * (1 - 5 / 2 * θ) * (1 - ζ) =
    (1 - r * θ) * ((1 - 5 / 2 * θ) * (1 - ζ)) := by ring
  linarith

theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le hu
  linarith [Real.add_one_le_exp u]

theorem one_le_codegree_of_mem {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {r : ℕ}
    (hr : 2 ≤ r) (huni : IsUniform H r) {e : Finset V} (he : e ∈ H) :
    ∃ u w, u ≠ w ∧ 1 ≤ codegree H u w := by
  have h1 : 1 < e.card := by rw [huni e he]; omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h1
  refine ⟨u, w, huw, ?_⟩
  unfold codegree
  exact Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hu, hw⟩⟩

private theorem pm837_budget_degree_step (r : ℕ) (θ η c x K Dmin : ℝ)
    (as Ds ls : ℕ → ℝ)
    (hr1 : ((r - 1 : ℕ) : ℝ) = r - 1) (hrR : (2:ℝ) ≤ r)
    (hθpos : 0 < θ) (hθ1 : θ ≤ 1/8) (hKpos : 0 < K)
    (hηdef : η = θ^2) (hcdef : c = Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)))
    (hc0 : 0 < c) (hxdef : x = c*(1+2*η))
    (hKDmin : 2*(r:ℝ)^2*K ≤ θ*Dmin)
    (has_eq : ∀ t, as t = θ / Ds t) (hls_eq : ∀ t,ls t = η * Ds t * c)
    (hDs : ∀ t,Dmin ≤ Ds t) (hDspos : ∀ t,0 < Ds t)
    (hxs : ∀ t, Ds t*x ≤ Ds (t+1)) :
    ∀ t, Ds t * Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t -
      ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + ls t ≤ Ds (t + 1) := by
  intro t
  have hp := hDspos t
  set y := θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K / Ds t with hydef
  have hy0 : 0 ≤ y := by positivity
  have hyη : y ≤ η / 2 := by
    rw [hydef, div_le_iff₀ hp, hηdef]
    have hr1' : (((r - 1 : ℕ) : ℝ)) ^ 2 ≤ r ^ 2 := by rw [hr1]; nlinarith
    have h1 : θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K ≤ θ * (r ^ 2 * K) := by
      rw [mul_assoc]; gcongr
    have h2 : θ * (r ^ 2 * K) ≤ θ * (θ * Dmin / 2) := by
      gcongr; linarith
    have h3 : θ * (θ * Dmin / 2) ≤ θ ^ 2 / 2 * Ds t := by
      have := hDs t
      have : θ * θ * Dmin ≤ θ * θ * Ds t := by gcongr
      nlinarith
    linarith
  have hey : Real.exp y ≤ 1 + η := by
    have hη64 : η ≤ 1 / 64 := by rw [hηdef]; nlinarith
    have := exp_le_one_add_two_mul hy0 (by linarith); linarith
  have heq : Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) =
      c * Real.exp y := by
    rw [hcdef, ← Real.exp_add, has_eq, hydef]; congr 1; field_simp; ring
  rw [heq, hls_eq]
  calc Ds t * (c * Real.exp y) + η * Ds t * c ≤ Ds t * (c * (1 + η)) + η * Ds t * c := by
        gcongr
    _ = Ds t * x := by rw [hxdef]; ring
    _ ≤ _ := hxs t

private theorem pm837_budget_beta_bound (r : ℕ) (θ η c K Dmin D cT Z μ bb : ℝ)
    (as Ds ls : ℕ → ℝ)
    (hrR : (2:ℝ) ≤ r) (hθpos : 0 < θ) (hθ1 : θ ≤ 1/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hKpos : 0 < K) (hμ0 : 0 < μ) (hZ0 : 0 < Z)
    (hηdef : η=θ^2) (hZdef : Z=θ^3*cT*c^2/(6*(r:ℝ)^2))
    (hKdef : K=μ*D) (hDmin : Dmin=D*cT)
    (hbbdef : bb=(r:ℝ)*Real.exp (-(Z/μ)))
    (has_eq : ∀ t,as t=θ/Ds t) (hls_eq : ∀ t,ls t=η*Ds t*c)
    (hDs : ∀ t,Dmin ≤ Ds t) (hDspos : ∀ t,0 < Ds t)
    (ha : ∀ t,0 ≤ as t) (hlam : ∀ t,0 < ls t) :
    ∀ t, betaT r K as Ds ls t ≤ bb := by
  intro t
  have hp := hDspos t
  unfold betaT
  rw [hbbdef]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hden : 0 < 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) := by
    have := hlam t; have := ha t; positivity
  rw [div_le_div_iff₀ hμ0 hden]
  have hden2 : 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) ≤
      6 * θ * r ^ 2 * K * Ds t := by
    rw [has_eq, hls_eq]
    have hrr : (r : ℝ) ≤ r ^ 2 := by nlinarith
    have hηθ : η * c ≤ θ := by rw [hηdef]; nlinarith
    have h1 : r * K * (η * Ds t * c) ≤ r ^ 2 * K * (θ * Ds t) := by
      have : r * K * (η * Ds t * c) = r * K * Ds t * (η * c) := by ring
      rw [this]
      have : r * K * Ds t * (η * c) ≤ r * K * Ds t * θ := by gcongr
      have : r * K * Ds t * θ ≤ r ^ 2 * K * Ds t * θ := by gcongr
      nlinarith
    have h2 : 2 * (θ / Ds t) * r ^ 2 * K * Ds t ^ 2 = 2 * θ * r ^ 2 * K * Ds t := by
      field_simp
    nlinarith
  have hZ0' : 0 ≤ Z := hZ0.le
  calc Z * (2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t))
      ≤ Z * (6 * θ * r ^ 2 * K * Ds t) := mul_le_mul_of_nonneg_left hden2 hZ0'
    _ = θ ^ 4 * c ^ 2 * Dmin * Ds t * μ := by
        rw [hZdef, hKdef, hDmin]; field_simp
    _ ≤ θ ^ 4 * c ^ 2 * Ds t * Ds t * μ := by
        gcongr; exact hDs t
    _ = ls t ^ 2 * μ := by rw [hls_eq, hηdef]; ring

private theorem pm837_budget_ratio_floor (θ η y : ℝ)
    (hθpos : 0 < θ) (hηdef : η=θ^2)
    (hy_eq : y=Real.exp (-θ)/(1+2*η)) :
    1-y ≤ θ*(1+2*θ) := by
  have he := Real.add_one_le_exp (-θ)
  have hpos : 0 < 1 + 2 * η := by rw [hηdef]; positivity
  have : (1 - θ - 2 * θ ^ 2) * (1 + 2 * η) ≤ Real.exp (-θ) := by
    rw [hηdef]; nlinarith [pow_pos hθpos 3, pow_pos hθpos 4]
  have : 1 - θ * (1 + 2 * θ) ≤ y := by
    rw [hy_eq, le_div_iff₀ hpos]; linarith
  linarith

private theorem pm837_budget_round_error (r T : ℕ)
    (θ D Dmin cT bb w Z μ ε₁ : ℝ)
    (hθpos : 0 < θ) (hD0 : 0 < D) (hcT0 : 0 < cT) (hDminpos : 0 < Dmin)
    (hw0 : 0 < w) (hμ0 : 0 < μ) (hε₁0 : 0 < ε₁) (hrR : (2:ℝ) ≤ r)
    (hμ2 : μ ≤ Z*w)
    (hbbdef : bb=(r:ℝ)*Real.exp (-(Z/μ)))
    (A : ℝ) (hAdef : A = θ / Dmin) (hDmin : Dmin=D*cT)
    (hwdef : w=ε₁*cT/(4*((T:ℝ)^2+1)*θ*(r:ℝ))) :
    D*((T:ℝ)^2*bb*A) ≤ ε₁/4 := by
  have hbbw : bb ≤ r * w := by
    rw [hbbdef]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 1 / w ≤ Z / μ := by
      rw [div_le_div_iff₀ hw0 hμ0]; linarith
    calc Real.exp (-(Z / μ)) ≤ Real.exp (-(1 / w)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / (1 / w) := exp_neg_le_inv (by positivity)
      _ = w := by field_simp

  have e1 : D * ((T : ℝ) ^ 2 * bb * A) = (T : ℝ) ^ 2 * θ / cT * bb := by
    rw [hAdef, hDmin]; field_simp
  have e2 : (T : ℝ) ^ 2 * θ / cT * (r * w) = ε₁ / 4 * ((T : ℝ) ^ 2 / ((T : ℝ) ^ 2 + 1)) := by
    rw [hwdef]; field_simp
  have e3 : (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [e1]
  calc (T : ℝ) ^ 2 * θ / cT * bb ≤ (T : ℝ) ^ 2 * θ / cT * (r * w) :=
        mul_le_mul_of_nonneg_left hbbw (by positivity)
    _ = _ := e2
    _ ≤ ε₁ / 4 * 1 := mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = ε₁ / 4 := mul_one _

private theorem pm837_budget_survival_product (r : ℕ) (θ ε₁ ζ : ℝ)
    (hθpos : 0 < θ) (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ ε₁/4)
    (hrR : (2:ℝ) ≤ r) (hθr : ((r:ℝ)+3)*θ=ε₁/8) :
    1-ε₁/8-ζ ≤ (1-(r:ℝ)*θ)*(1-5/2*θ)*(1-ζ) := by
  have h1 : 1 - ((r : ℝ) + 5 / 2) * θ ≤ (1 - r * θ) * (1 - 5 / 2 * θ) := by
    have : 0 ≤ (r : ℝ) * θ * (5 / 2 * θ) := by positivity
    nlinarith
  have h2 : ((r : ℝ) + 5 / 2) * θ ≤ ε₁ / 8 := by nlinarith
  have h3 : 0 ≤ 1 - ζ := by linarith
  have h4 : (1 - ε₁ / 8) * (1 - ζ) ≤ (1 - r * θ) * (1 - 5 / 2 * θ) * (1 - ζ) :=
    mul_le_mul_of_nonneg_right (by linarith) h3
  have : 0 ≤ ε₁ / 8 * ζ := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
private theorem pm837_budget_graph (r : ℕ) (hr : 2 ≤ r) (ε ε₁ θ η c x ζ cT Z w μ : ℝ) (T : ℕ)
    (hrR : (2:ℝ) ≤ r) (hr1 : ((r-1:ℕ):ℝ)=r-1)
    (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₁ε : ε₁ ≤ ε)
    (hθpos : 0 < θ) (hθ1 : θ ≤ 1/8) (hθr : ((r:ℝ)+3)*θ=ε₁/8)
    (hηdef : η=θ^2) (hcdef : c=Real.exp (-(((r-1:ℕ):ℝ)*θ))) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hxdef : x=c*(1+2*η)) (hx0 : 0 < x) (hcx : c ≤ x) (hx1 : x ≤ 1)
    (hζdef : ζ=Real.exp (-(θ*(T:ℝ)))) (hζ : ζ ≤ ε₁/4) (hζ0 : 0 ≤ ζ)
    (hcTdef : cT=c^T) (hcT0 : 0 < cT) (hZdef : Z=θ^3*cT*c^2/(6*(r:ℝ)^2)) (hZ0 : 0 < Z)
    (hwdef : w=ε₁*cT/(4*((T:ℝ)^2+1)*θ*(r:ℝ))) (hw0 : 0 < w) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ θ*cT/(2*(r:ℝ)^2)) (hμ2 : μ ≤ Z*w) :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (D : ℝ),
      IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ μ * D) →
      ∃ ν : Finset (Finset V) → ℝ, (∀ M, 0 ≤ ν M) ∧ ∑ M, ν M = 1 ∧
        (∀ M, ν M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - ε) / D ≤ ∑ M, ν M * (if e ∈ M then 1 else 0) := by
  intro V _ _ H D huni hdeg hcod
  have hη0 : 0 < η := by rw [hηdef]; positivity
  classical
  by_cases hH : H = ∅
  · refine ⟨fun M => if M = ∅ then 1 else 0, fun M => by dsimp only; split_ifs <;> norm_num,
      by simp, fun M hM => ?_, fun e he => by simp [hH] at he⟩
    have : M = ∅ := by by_contra h; exact hM (if_neg h)
    subst this
    exact ⟨fun e he => by simp at he, empty_subset _⟩
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hH
  obtain ⟨u₀, w₀, huw₀, hcod₀⟩ := one_le_codegree_of_mem hr huni he₀
  have hμD : 1 ≤ μ * D := le_trans (by exact_mod_cast hcod₀) (hcod u₀ w₀ huw₀)
  have hD0 : 0 < D := by
    by_contra h; push_neg at h; nlinarith
  set K : ℝ := μ * D with hKdef
  have hKpos : 0 < K := by positivity
  
  obtain ⟨Ds, hDs_eq⟩ : ∃ Ds : ℕ → ℝ, ∀ t, Ds t = D * x ^ (min t T) := ⟨_, fun t => rfl⟩
  obtain ⟨as, has_eq⟩ : ∃ as : ℕ → ℝ, ∀ t, as t = θ / Ds t := ⟨_, fun t => rfl⟩
  obtain ⟨ls, hls_eq⟩ : ∃ ls : ℕ → ℝ, ∀ t, ls t = η * Ds t * c := ⟨_, fun t => rfl⟩
  set Dmin : ℝ := D * cT with hDmin
  have hDminpos : 0 < Dmin := by positivity
  have hKDmin : 2 * r ^ 2 * K ≤ θ * Dmin := by
    rw [hKdef, hDmin]
    have := mul_le_mul_of_nonneg_right hμ1 hD0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  have hDmin1 : 1 ≤ Dmin := by
    have : 2 * (r : ℝ) ^ 2 * 1 ≤ 2 * r ^ 2 * K := by gcongr
    nlinarith
  have hDs : ∀ t, Dmin ≤ Ds t := by
    intro t
    rw [hDs_eq,hDmin,hcTdef]
    refine mul_le_mul_of_nonneg_left ?_ hD0.le
    exact (pow_le_pow_left₀ hc0.le hcx T).trans
      (pow_le_pow_of_le_one hx0.le hx1 (min_le_right _ _))
  have hDs1 : ∀ t, 1 ≤ Ds t := fun t => hDmin1.trans (hDs t)
  have hDspos : ∀ t, 0 < Ds t := fun t => lt_of_lt_of_le one_pos (hDs1 t)
  
  have hxs : ∀ t, Ds t * x ≤ Ds (t + 1) := by
    intro t
    rw [hDs_eq, hDs_eq, mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ hD0.le
    apply pow_le_pow_of_le_one hx0.le hx1
    omega
  have hstep := pm837_budget_degree_step r θ η c x K Dmin as Ds ls hr1 hrR hθpos hθ1 hKpos
    hηdef hcdef hc0 hxdef hKDmin has_eq hls_eq hDs hDspos hxs
  have P : ParamsT H r K as Ds ls :=
    { hr := by omega
      huni := huni
      hK := hKpos
      hcod := hcod
      ha := fun t => by rw [has_eq]; exact div_nonneg hθpos.le (hDspos t).le
      hD := fun t => (hDspos t).le
      hlam := fun t => by rw [hls_eq]; have := hDspos t; positivity
      hstep := hstep
      hdeg0 := fun v => by rw [hDs_eq]; simpa using hdeg v }
  
  set q : ℝ := Real.exp (-(r * θ)) with hqdef
  have hq : ∀ t, Real.exp (-(as t * (r * Ds t))) = q := by
    intro t
    rw [hqdef, has_eq]; congr 2; field_simp [(hDspos t).ne']
  set bb : ℝ := r * Real.exp (-(Z / μ)) with hbbdef
  have hbb0 : 0 ≤ bb := by positivity
  have hb := pm837_budget_beta_bound r θ η c K Dmin D cT Z μ bb as Ds ls hrR hθpos hθ1
    hc0 hc1 hKpos hμ0 hZ0 hηdef hZdef hKdef hDmin hbbdef has_eq hls_eq hDs hDspos P.ha P.hlam
  
  have hqc : q = c * Real.exp (-θ) := by
    rw [hqdef, hcdef, ← Real.exp_add, hr1]; congr 1; ring
  set y : ℝ := q / x with hydef
  have hy_eq : y = Real.exp (-θ) / (1 + 2 * η) := by
    rw [hydef, hqc, hxdef]; field_simp
  have hyle : y ≤ Real.exp (-θ) := by
    rw [hy_eq]; exact div_le_self (Real.exp_pos _).le (by nlinarith)
  have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
  have hy1 : y < 1 := hyle.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have h1y := pm837_budget_ratio_floor θ η y hθpos hηdef hy_eq
  have hyT : y ^ T ≤ ζ := by
    calc y ^ T ≤ Real.exp (-θ) ^ T := pow_le_pow_left₀ hy0 hyle T
      _ = ζ := by rw [hζdef, ← Real.exp_nat_mul]; ring_nf
  have hqr : 1 - r * θ ≤ q := by
    have := Real.add_one_le_exp (-(r * θ)); rw [hqdef]; linarith
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set A : ℝ := θ / Dmin with hAdef
  have hasA : ∀ t, as t ≤ A := fun t => by
    rw [has_eq, hAdef]; exact div_le_div_of_nonneg_left hθpos.le hDminpos (hDs t)
  have hAθ : A ≤ θ := div_le_self hθpos.le hDmin1
  have hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D := by
    intro t ht
    rw [has_eq, hDs_eq, min_eq_left ht.le, hydef, div_pow]
    field_simp
    ring
  have hL := LseqT_ge (r := r) (K := K) (a := as) (D := Ds) (lam := ls) q bb
    (Real.exp_pos _).le hq1 hbb0 hq hb
  have hfinal := marginal_sum_bound_gen T r θ q y bb D ζ A as (LseqT r K as Ds ls) hθpos hθ1
    hD0 hbb0 hy1 h1y hyT (by linarith only [hζ,hε₁1]) (Real.exp_pos _).le hq1 hqr P.ha hasA hAθ hmain hL
  
  have herr := pm837_budget_round_error r T θ D Dmin cT bb w Z μ ε₁ hθpos hD0 hcT0 hDminpos
    hw0 hμ0 hε₁0 hrR hμ2 hbbdef A hAdef hDmin hwdef
  have hprod := pm837_budget_survival_product r θ ε₁ ζ hθpos hε₁0 hε₁1 hζ0 hζ hrR hθr
  refine ⟨outMT H as Ds T, outMT_nonneg P T, outMT_sum P T,
    fun M hM => outMT_support P T M hM, fun e he => ?_⟩
  have hm := outMT_marginal P T he
  simp_rw [hq] at hm
  rw [div_le_iff₀ hD0]
  have hmm := mul_le_mul_of_nonneg_left hm hD0.le
  have hgoal : 1 - ε ≤ D * ∑ M, outMT H as Ds T M * (if e ∈ M then 1 else 0) := by
    linarith only [hfinal,herr,hprod,hζ,hε₁ε,hε₁0,hmm]
  simpa only [mul_comm D] using hgoal

theorem pippenger_marginal_at_tolerance (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    0 < P837.innerTolerance r ε ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (D : ℝ),
      IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ P837.innerTolerance r ε * D) →
      ∃ ν : Finset (Finset V) → ℝ, (∀ M, 0 ≤ ν M) ∧ ∑ M, ν M = 1 ∧
        (∀ M, ν M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - ε) / D ≤ ∑ M, ν M * (if e ∈ M then 1 else 0) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  
  set ε₁ : ℝ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set θ : ℝ := ε₁ / (8 * (r + 3)) with hθdef
  have hθpos : 0 < θ := by positivity
  have hθr : ((r : ℝ) + 3) * θ = ε₁ / 8 := by rw [hθdef]; field_simp
  have hθ1 : θ ≤ 1 / 8 := by
    have : (1 : ℝ) ≤ r + 3 := by linarith
    nlinarith
  have hrθ : (r : ℝ) * θ ≤ 1 / 8 := by nlinarith
  set η : ℝ := θ ^ 2 with hηdef
  set c : ℝ := Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hr1]; nlinarith)
  set x : ℝ := c * (1 + 2 * η) with hxdef
  have hx0 : 0 < x := by positivity
  have hcx : c ≤ x := by nlinarith [sq_nonneg θ]
  have hx1 : x ≤ 1 := by
    have h1 : 1 + 2 * η ≤ Real.exp (((r - 1 : ℕ) : ℝ) * θ) := by
      have := Real.add_one_le_exp (((r - 1 : ℕ) : ℝ) * θ)
      rw [hr1] at this ⊢
      have : 2 * η ≤ (r - 1) * θ := by
        rw [hηdef]; nlinarith
      linarith
    calc x = c * (1 + 2 * η) := rfl
      _ ≤ c * Real.exp (((r - 1 : ℕ) : ℝ) * θ) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = 1 := by rw [hcdef, ← Real.exp_add]; simp
  set T : ℕ := ⌈Real.log (4 / ε₁) / θ⌉₊ with hTdef
  have hθT : Real.log (4 / ε₁) ≤ θ * T := by
    have := Nat.le_ceil (Real.log (4 / ε₁) / θ)
    rw [← hTdef, div_le_iff₀ hθpos] at this
    linarith
  set ζ : ℝ := Real.exp (-(θ * T)) with hζdef
  have hζ : ζ ≤ ε₁ / 4 := by
    rw [hζdef]
    calc Real.exp (-(θ * T)) ≤ Real.exp (-Real.log (4 / ε₁)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε₁ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  have hζ0 : 0 ≤ ζ := (Real.exp_pos _).le
  set cT : ℝ := c ^ T with hcTdef
  have hcT0 : 0 < cT := pow_pos hc0 T
  have hcT1 : cT ≤ 1 := pow_le_one₀ hc0.le hc1
  set Z : ℝ := θ ^ 3 * cT * c ^ 2 / (6 * r ^ 2) with hZdef
  have hZ0 : 0 < Z := by positivity
  set w : ℝ := ε₁ * cT / (4 * ((T : ℝ) ^ 2 + 1) * θ * r) with hwdef
  have hw0 : 0 < w := by positivity
  set μ : ℝ := min (θ * cT / (2 * r ^ 2)) (Z * w) with hμdef
  have hμ0 : 0 < μ := lt_min (by positivity) (by positivity)
  have hμ1 : μ ≤ θ * cT / (2 * r ^ 2) := min_le_left _ _
  have hμ2 : μ ≤ Z * w := min_le_right _ _
  have hTolerance : P837.innerTolerance r ε = μ := rfl
  rw [hTolerance]
  exact ⟨hμ0,pm837_budget_graph r hr ε ε₁ θ η c x ζ cT Z w μ T hrR hr1
    hε₁0 hε₁1 hε₁ε hθpos hθ1 hθr hηdef hcdef hc0 hc1 hxdef hx0 hcx hx1
    hζdef hζ hζ0 hcTdef hcT0 hZdef hZ0 hwdef hw0 hμ0 hμ1 hμ2⟩

end Pseudorandom.Nibble

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def maxDegree (H : Finset (Finset V)) : ℕ := univ.sup (degree H)

theorem degree_le_maxDegree (H : Finset (Finset V)) (v : V) : degree H v ≤ maxDegree H :=
  le_sup (f := degree H) (mem_univ v)

omit [Fintype V] in
 
theorem card_biUnion_matching {M : Finset (Finset V)} (hM : IsMatching M) {r : ℕ}
    (huni : IsUniform M r) : (M.biUnion id).card = r * M.card := by
  rw [card_biUnion (s := M) (t := id) (fun e he f hf hef => hM e he f hf hef)]
  simp only [id]
  rw [sum_const_nat (fun e he => huni e he), mul_comm]

theorem sum_degree_univ {H : Finset (Finset V)} {r : ℕ} (huni : IsUniform H r) :
    ∑ v, degree H v = r * H.card := by
  rw [sum_degree_eq]
  have : ∀ f ∈ H, (univ.filter (· ∈ f)).card = r := by
    intro f hf
    rw [show univ.filter (· ∈ f) = f by ext; simp]
    exact huni f hf
  rw [sum_const_nat this, mul_comm]

theorem exists_ge_of_le_expect {ι : Type*} [Fintype ι] (ν f : ι → ℝ) (hν0 : ∀ i, 0 ≤ ν i)
    (hν1 : ∑ i, ν i = 1) (c : ℝ) (h : c ≤ ∑ i, ν i * f i) : ∃ i, ν i ≠ 0 ∧ c ≤ f i := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ (univ : Finset ι), ν i ≠ 0 := by
    by_contra h'
    push_neg at h'
    rw [sum_eq_zero h'] at hν1
    exact zero_ne_one hν1
  have hlt : ∑ i, ν i * f i < ∑ i, ν i * c := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : ν i = 0
      · rw [hi, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcon i hi).le (hν0 i)
    · exact ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (hcon i₀ hi₀)
        (lt_of_le_of_ne (hν0 i₀) (Ne.symm hi₀))⟩
  rw [← sum_mul, hν1, one_mul] at hlt
  linarith

theorem theorem_1_1_at_tolerance (r : ℕ) (hr2 : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      IsUniform H r → H.Nonempty →
      (∀ v, (1 - P837.outerTolerance r ε) * (maxDegree H : ℝ) ≤ degree H v) →
      (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ P837.outerTolerance r ε * maxDegree H) →
      ∃ M ⊆ H, IsMatching M ∧
        ((univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨_, hP⟩ := Nibble.pippenger_marginal_at_tolerance r hr2 (ε := ε / 2) (by positivity)
  let μ₀ := P837.innerTolerance r (ε/2)
  set μ : ℝ := min μ₀ (min (ε / 2) (1 / 2)) with hμdef
  have hμ1 : μ ≤ μ₀ := min_le_left _ _
  have hμ2 : μ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hTol : P837.outerTolerance r ε = μ := rfl
  rw [hTol]
  intro V _ _ H huni hne hmin hcod
  classical
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, empty_subset _, fun e he => by simp at he, ?_⟩
    have h1 : ((univ.filter (fun v => ∀ e ∈ (∅ : Finset (Finset V)), v ∉ e)).card : ℝ) ≤
        Fintype.card V := by exact_mod_cast card_le_univ _
    have h2 : (Fintype.card V : ℝ) ≤ ε * Fintype.card V := by
      have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      nlinarith
    linarith
  push_neg at hε1
  set Δ : ℝ := (maxDegree H : ℝ) with hΔdef
  obtain ⟨ν, hν0, hν1, hsupp, hmarg⟩ := hP V H Δ huni
    (fun v => by
      show (degree H v : ℝ) ≤ (maxDegree H : ℝ); exact_mod_cast degree_le_maxDegree H v)
    (fun u w h => (hcod u w h).trans (mul_le_mul_of_nonneg_right hμ1 (Nat.cast_nonneg _)))
  have hΔpos : 0 < Δ := by
    obtain ⟨e, he⟩ := hne
    have : e.Nonempty := by rw [← card_pos, huni e he]; omega
    obtain ⟨a, ha⟩ := this
    have hdeg_a : 1 ≤ degree H a := by
      unfold degree
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, ha⟩⟩
    have : (1 : ℝ) ≤ maxDegree H := by
      exact_mod_cast hdeg_a.trans (degree_le_maxDegree H a)
    linarith
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  
  set cov : Finset (Finset V) → ℝ :=
    fun M => ((univ.filter (fun v => ∃ e ∈ M, v ∈ e)).card : ℝ) with hcovdef
  set f : Finset (Finset V) → ℝ :=
    fun M => r * ∑ e ∈ H, (if e ∈ M then (1 : ℝ) else 0) with hfdef
  have hcovf : ∀ M, ν M ≠ 0 → cov M = f M := by
    intro M hM
    obtain ⟨hMm, hMH⟩ := hsupp M hM
    have e1 : univ.filter (fun v => ∃ e ∈ M, v ∈ e) = M.biUnion id := by
      ext v; simp
    have e2 : ∑ e ∈ H, (if e ∈ M then (1 : ℝ) else 0) = M.card := by
      rw [sum_boole]
      congr 2
      ext e; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hMH h, h⟩⟩
    simp only [hcovdef, hfdef]
    rw [e1, e2, card_biUnion_matching hMm (fun e he => huni e (hMH he))]
    push_cast; ring
  have hexp : r * H.card * (1 - ε / 2) / Δ ≤ ∑ M, ν M * f M := by
    have : ∑ M, ν M * f M = r * ∑ e ∈ H, ∑ M, ν M * (if e ∈ M then 1 else 0) := by
      simp only [hfdef]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => sum_congr rfl fun M _ => by ring
    rw [this]
    have h2 : ∑ e ∈ H, (1 - ε / 2) / Δ ≤ ∑ e ∈ H, ∑ M, ν M * (if e ∈ M then 1 else 0) :=
      sum_le_sum fun e he => hmarg e he
    rw [sum_const, nsmul_eq_mul] at h2
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    calc r * H.card * (1 - ε / 2) / Δ = r * (H.card * ((1 - ε / 2) / Δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hr0
  have hsumdeg : n * ((1 - μ) * Δ) ≤ r * H.card := by
    have h1 : ∑ v : V, (1 - μ) * Δ ≤ ∑ v : V, (degree H v : ℝ) :=
      sum_le_sum fun v _ => hmin v
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : (∑ v : V, (degree H v : ℝ)) = r * H.card := by
      exact_mod_cast sum_degree_univ huni
    rw [h2] at h1
    exact h1
  have hlow : n * (1 - ε) ≤ ∑ M, ν M * cov M := by
    have e : ∑ M, ν M * cov M = ∑ M, ν M * f M := by
      refine sum_congr rfl fun M _ => ?_
      by_cases hM : ν M = 0
      · rw [hM, zero_mul, zero_mul]
      · rw [hcovf M hM]
    rw [e]
    refine le_trans ?_ hexp
    rw [le_div_iff₀ hΔpos]
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hε2 : 0 ≤ 1 - ε / 2 := by linarith
    have h3 : n * ((1 - μ) * Δ) * (1 - ε / 2) ≤ r * H.card * (1 - ε / 2) :=
      mul_le_mul_of_nonneg_right hsumdeg hε2
    have h4 : n * (1 - ε) * Δ ≤ n * ((1 - μ) * Δ) * (1 - ε / 2) := by
      have : (1 - ε) ≤ (1 - μ) * (1 - ε / 2) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hn0 hΔpos.le)
      nlinarith
    linarith
  obtain ⟨M, hM, hcovM⟩ := exists_ge_of_le_expect ν cov hν0 hν1 _ hlow
  obtain ⟨hMm, hMH⟩ := hsupp M hM
  refine ⟨M, hMH, hMm, ?_⟩
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset V)) (fun v => ∃ e ∈ M, v ∈ e)
  have heq : univ.filter (fun v => ¬ ∃ e ∈ M, v ∈ e) =
      univ.filter (fun v => ∀ e ∈ M, v ∉ e) := by
    ext v; simp
  rw [heq, card_univ] at hsplit
  have hsplitR : cov M + ((univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card : ℝ) = n := by
    simp only [hcovdef, hndef]; exact_mod_cast hsplit
  linarith

end Pseudorandom



/- Proof module: P837LiLiuPort. -/
section PMCombined39

namespace P837

open Finset Pseudorandom

theorem codegree_le_one_of_linear {V : Type*} [DecidableEq V]
    (H : Finset (Finset V))
    (hlinear : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    {u v : V} (huv : u ≠ v) : codegree H u v ≤ 1 := by
  unfold codegree
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨heH,heu,hev⟩ := Finset.mem_filter.mp he
  obtain ⟨hfH,hfu,hfv⟩ := Finset.mem_filter.mp hf
  by_contra hef
  exact (not_lt_of_ge (hlinear e heH f hfH hef))
    (Finset.one_lt_card.mpr ⟨u,Finset.mem_inter.mpr ⟨heu,hfu⟩,
      v,Finset.mem_inter.mpr ⟨hev,hfv⟩,huv⟩)

theorem li_liu_matching {V : Type*} [Fintype V] [DecidableEq V]
    (H : Finset (Finset V)) (D : ℝ) (hN : 3 ≤ Fintype.card V)
    (hD : Real.exp 1000 * Real.log (2 * (Fintype.card V:ℝ)) ≤ D)
    (hrank : IsUniform H 3)
    (hlinear : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1)
    (hdeg : ∀ v, (1-Real.exp (-100))*D ≤ (degree H v:ℝ) ∧
      (degree H v:ℝ) ≤ (1+Real.exp (-100))*D) :
    ∃ M ⊆ H, IsMatching M ∧
      ((Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e)).card:ℝ)
        ≤ (1/100:ℝ)*Fintype.card V := by
  classical
  let τ : ℝ := Real.exp (-100)
  let μ : ℝ := outerTolerance 3 (1/100)
  let Δ : ℝ := (maxDegree H : ℝ)
  have hμ : 2*τ < μ := pippenger3_outer_bound
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hτ1 : τ < 1/2 := expNeg100_lt.trans (by norm_num)
  have hNC : (3:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast hN
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hlog : 1 ≤ Real.log (2*(Fintype.card V:ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hbig : Real.exp 1000 ≤ D := (le_mul_of_one_le_right (Real.exp_nonneg _) hlog).trans hD
  have hD0 : 0 < D := (Real.exp_pos _).trans_le hbig
  have hΔlow : (1-τ)*D ≤ Δ := by
    refine (hdeg v₀).1.trans ?_
    change (degree H v₀ : ℝ) ≤ (maxDegree H : ℝ)
    exact_mod_cast Pseudorandom.degree_le_maxDegree H v₀
  have hΔup : Δ ≤ (1+τ)*D := by
    obtain ⟨vs,_,hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V)
      ⟨v₀,Finset.mem_univ _⟩ (degree H)
    change maxDegree H = degree H vs at hs
    simpa only [Δ, hs] using (hdeg vs).2
  have hH : H.Nonempty := by
    have hp : 0 < (degree H v₀ : ℝ) := (mul_pos (by linarith) hD0).trans_le (hdeg v₀).1
    have hp' : 0 < degree H v₀ := by exact_mod_cast hp
    obtain ⟨e,he⟩ := Finset.card_pos.mp hp'
    exact ⟨e,(Finset.mem_filter.mp he).1⟩
  have hExp : Real.exp 100 < (1/2:ℝ)*Real.exp 1000 := by
    have he : 2 < Real.exp 900 := Real.exp_one_gt_two.trans
      (Real.exp_strictMono (by norm_num))
    have heq : Real.exp (1000:ℝ) = Real.exp 100 * Real.exp 900 := by
      rw [← Real.exp_add]; norm_num
    nlinarith only [heq, mul_lt_mul_of_pos_left he (Real.exp_pos (100:ℝ))]
  have hΔ : Real.exp 100 ≤ Δ := by
    calc
      _ ≤ (1/2:ℝ)*Real.exp 1000 := hExp.le
      _ ≤ (1/2:ℝ)*D := mul_le_mul_of_nonneg_left hbig (by norm_num)
      _ ≤ (1-τ)*D := mul_le_mul_of_nonneg_right (by linarith) hD0.le
      _ ≤ _ := hΔlow
  have hΔ0 : 0 ≤ Δ := (Real.exp_pos _).le.trans hΔ
  have hNear (v : V) : (1-μ)*Δ ≤ (degree H v:ℝ) := by
    calc
      _ ≤ (1-2*τ)*Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ0
      _ ≤ (1-2*τ)*((1+τ)*D) := mul_le_mul_of_nonneg_left hΔup (by linarith)
      _ = (1-τ)*D - 2*τ^2*D := by ring
      _ ≤ _ := (sub_le_self _ (by positivity)).trans (hdeg v).1
  have hInv : τ * Real.exp 100 = 1 := by
    unfold τ
    rw [← Real.exp_add]; norm_num
  have hC (u v : V) (huv : u ≠ v) : (codegree H u v:ℝ) ≤ μ*Δ := by
    have h1 : (codegree H u v:ℝ) ≤ 1 := by
      exact_mod_cast codegree_le_one_of_linear H hlinear huv
    calc
      _ ≤ 1 := h1
      _ = τ*Real.exp 100 := hInv.symm
      _ ≤ τ*Δ := mul_le_mul_of_nonneg_left hΔ hτ
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hΔ0
  exact Pseudorandom.theorem_1_1_at_tolerance 3 (by decide) (ε := 1/100)
    (by norm_num) V H hrank hH hNear hC

end P837

end PMCombined39

/- Proof module: PairCountVerified. -/
theorem goal : (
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
) :=
  by
    intro V _ _ H D hN hD hrank hlinear hdeg
    exact P837.li_liu_matching H D hN hD hrank hlinear hdeg

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p837_seed_matching3_v1
end
