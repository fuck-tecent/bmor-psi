import Mathlib
import Conjectures.Erdos.P1011.VendorShearer

namespace ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
section ProofMeshHelpers
section PM1011VendorMolloy0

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
end PM1011VendorMolloy0

section PM1011VendorMolloy1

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
end PM1011VendorMolloy1

section PM1011VendorMolloy2

namespace MolloyJohansson

open Finset

noncomputable def cnt {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) : ℝ := by
  classical exact ((Ω₀.filter P).card : ℝ)

theorem cnt_eq {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    cnt Ω₀ P = ((Ω₀.filter P).card : ℝ) := by
  unfold cnt
  congr 2
  exact Finset.filter_congr_decidable _ _ _

theorem cnt_nonneg {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) : 0 ≤ cnt Ω₀ P := by
  unfold cnt; positivity

theorem cnt_mono {Ω : Type*} (Ω₀ : Finset Ω) {P Q : Ω → Prop} (h : ∀ ω ∈ Ω₀, P ω → Q ω) :
    cnt Ω₀ P ≤ cnt Ω₀ Q := by
  classical
  rw [cnt_eq, cnt_eq]
  exact_mod_cast card_le_card fun ω hω => by
    simp only [mem_filter] at hω ⊢
    exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem cnt_congr {Ω : Type*} (Ω₀ : Finset Ω) {P Q : Ω → Prop} (h : ∀ ω ∈ Ω₀, P ω ↔ Q ω) :
    cnt Ω₀ P = cnt Ω₀ Q :=
  le_antisymm (cnt_mono Ω₀ fun ω hω => (h ω hω).1) (cnt_mono Ω₀ fun ω hω => (h ω hω).2)

theorem cnt_split {Ω : Type*} (Ω₀ : Finset Ω) (P Q : Ω → Prop) :
    cnt Ω₀ P = cnt Ω₀ (fun ω => P ω ∧ Q ω) + cnt Ω₀ (fun ω => P ω ∧ ¬ Q ω) := by
  classical
  rw [cnt_eq, cnt_eq, cnt_eq]
  have h := card_filter_add_card_filter_not (s := Ω₀.filter P) Q
  rw [filter_filter, filter_filter] at h
  exact_mod_cast h.symm

theorem cnt_pos_iff {Ω : Type*} (Ω₀ : Finset Ω) (P : Ω → Prop) :
    0 < cnt Ω₀ P ↔ ∃ ω ∈ Ω₀, P ω := by
  classical
  rw [cnt_eq]
  constructor
  · intro h
    have : 0 < (Ω₀.filter P).card := by exact_mod_cast h
    obtain ⟨ω, hω⟩ := card_pos.1 this
    exact ⟨ω, (mem_filter.1 hω).1, (mem_filter.1 hω).2⟩
  · rintro ⟨ω, hω, hP⟩
    have : 0 < (Ω₀.filter P).card := card_pos.2 ⟨ω, mem_filter.2 ⟨hω, hP⟩⟩
    exact_mod_cast this

section LLL

variable {Ω ι : Type*} [DecidableEq ι]

theorem one_sub_inv_pow_ge (d : ℕ) (hd : 1 ≤ d) :
    Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp; ring
  rw [h1, inv_pow]
  have h2 : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    calc (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / d)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have := Real.add_one_le_exp (1 / (d : ℝ)); linarith
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) h2

theorem lll_claim (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty) (A : ι → Ω → Prop) (Γ : ι → Finset ι)
    (d : ℕ) (p : ℝ) (hd : 1 ≤ d) (hΓ : ∀ i, (Γ i).card ≤ d)
    (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (hA : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤ p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω)) :
    ∀ n (S : Finset ι), S.card = n → 0 < cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) ∧
      ∀ i, i ∉ S → cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤
        1 / ((d : ℝ) + 1) * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
  set x : ℝ := 1 / ((d : ℝ) + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hx1' : x < 1 := by
    rw [hx, div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith

  have hins : ∀ (S : Finset ι) (j : ι), j ∉ S →
      cnt Ω₀ (fun ω => ∀ k ∈ insert j S, ¬ A k ω) =
        cnt Ω₀ (fun ω => ∀ k ∈ S, ¬ A k ω) - cnt Ω₀ (fun ω => A j ω ∧ ∀ k ∈ S, ¬ A k ω) := by
    intro S j _
    rw [cnt_split Ω₀ (fun ω => ∀ k ∈ S, ¬ A k ω) (A j)]
    have e1 : cnt Ω₀ (fun ω => ∀ k ∈ insert j S, ¬ A k ω) =
        cnt Ω₀ (fun ω => (∀ k ∈ S, ¬ A k ω) ∧ ¬ A j ω) :=
      cnt_congr Ω₀ fun ω _ => by simp only [mem_insert, forall_eq_or_imp]; tauto
    have e2 : cnt Ω₀ (fun ω => A j ω ∧ ∀ k ∈ S, ¬ A k ω) =
        cnt Ω₀ (fun ω => (∀ k ∈ S, ¬ A k ω) ∧ A j ω) :=
      cnt_congr Ω₀ fun ω _ => by tauto
    rw [e1, e2]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS

  have hpos : 0 < cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
    rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · subst h
      rw [cnt_pos_iff]
      obtain ⟨ω, hω⟩ := hΩ
      exact ⟨ω, hω, by simp⟩
    · have hT : (S.erase j).card < n := by
        rw [← hS]; exact card_erase_lt_of_mem hj
      obtain ⟨hTpos, hTb⟩ := ih _ hT (S.erase j) rfl
      have hjT : j ∉ S.erase j := notMem_erase j S
      have := hins (S.erase j) j hjT
      rw [insert_erase hj] at this
      rw [this]
      have hb := hTb j hjT
      nlinarith
  refine ⟨hpos, fun i hi => ?_⟩
  set S2 := S.filter (fun j => j ∉ Γ i) with hS2
  set S1 := S.filter (fun j => j ∈ Γ i) with hS1

  have hchain : ∀ T ⊆ S1, (1 - x) ^ T.card * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
      cnt Ω₀ (fun ω => ∀ j ∈ S2 ∪ T, ¬ A j ω) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert j T hjT ihT =>
      intro hsub
      have hjS1 : j ∈ S1 := hsub (mem_insert_self j T)
      have hTS1 : T ⊆ S1 := fun k hk => hsub (mem_insert_of_mem hk)
      have hjS : j ∈ S := (mem_filter.1 hjS1).1
      have hjΓ : j ∈ Γ i := (mem_filter.1 hjS1).2
      have hjU : j ∉ S2 ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨fun h => (mem_filter.1 h).2 hjΓ, hjT⟩
      have hsubS : S2 ∪ T ⊆ S.erase j := by
        intro k hk
        rcases mem_union.1 hk with hk | hk
        · exact mem_erase.2 ⟨fun h => hjU (h ▸ mem_union_left _ hk), (mem_filter.1 hk).1⟩
        · exact mem_erase.2 ⟨fun h => hjT (h ▸ hk), (mem_filter.1 (hTS1 hk)).1⟩
      have hcard : (S2 ∪ T).card < n := by
        rw [← hS]
        exact lt_of_le_of_lt (card_le_card hsubS) (card_erase_lt_of_mem hjS)
      obtain ⟨_, hUb⟩ := ih _ hcard (S2 ∪ T) rfl
      have hb := hUb j hjU
      have heq : S2 ∪ insert j T = insert j (S2 ∪ T) := by
        ext k; simp only [mem_union, mem_insert]; tauto
      rw [heq, hins _ j hjU, card_insert_of_notMem hjT, pow_succ]
      have := ihT hTS1
      have hc0 := cnt_nonneg Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
      have hpow0 : 0 ≤ (1 - x) ^ T.card := pow_nonneg (by linarith) _
      nlinarith
  have hS21 : S2 ∪ S1 = S := by
    ext k; simp only [hS2, hS1, mem_union, mem_filter]; tauto
  have hmain := hchain S1 (subset_refl _)
  rw [hS21] at hmain
  have hS1card : S1.card ≤ d :=
    le_trans (card_le_card fun k hk => (mem_filter.1 hk).2) (hΓ i)
  have hpow : Real.exp (-1) ≤ (1 - x) ^ S1.card :=
    le_trans (one_sub_inv_pow_ge d hd) (pow_le_pow_of_le_one (by linarith) (by linarith) hS1card)
  have hi2 : i ∉ S2 := fun h => hi (mem_filter.1 h).1
  have hdisj : Disjoint S2 (Γ i) := by
    rw [disjoint_left]; intro k hk; exact (mem_filter.1 hk).2
  have hAS2 := hA i S2 hi2 hdisj
  have hmono : cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S2, ¬ A j ω) :=
    cnt_mono Ω₀ fun ω _ h => ⟨h.1, fun j hj => h.2 j (mem_filter.1 hj).1⟩
  have hB2 := cnt_nonneg Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
  have hp0 : 0 ≤ p ∨ p < 0 := le_or_gt 0 p

  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hepos := Real.exp_pos 1
  have hxe : Real.exp 1 * p ≤ x := by
    rw [hx, le_div_iff₀ (by positivity)]; linarith
  rcases hp0 with hp0 | hp0
  · have h1 : Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
        cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) :=
      le_trans (mul_le_mul_of_nonneg_right hpow hB2) hmain
    have h2 : p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω) ≤
        Real.exp 1 * p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hepos.le hp0)
      calc p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)
          = Real.exp 1 * p * (Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) := by
            rw [show Real.exp 1 * p * (Real.exp (-1) * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) =
              (Real.exp 1 * Real.exp (-1)) * (p * cnt Ω₀ (fun ω => ∀ j ∈ S2, ¬ A j ω)) by ring,
              he, one_mul]
        _ ≤ _ := this
    have h3 := mul_le_mul_of_nonneg_right hxe hpos.le
    linarith
  · have : cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S2, ¬ A j ω) ≤ 0 := by nlinarith
    have := cnt_nonneg Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω)
    nlinarith

theorem lopsided_lll [Fintype ι] (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty) (A : ι → Ω → Prop)
    (Γ : ι → Finset ι) (d : ℕ) (p : ℝ) (hd : 1 ≤ d) (hΓ : ∀ i, (Γ i).card ≤ d)
    (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (hA : ∀ i (S : Finset ι), i ∉ S → Disjoint S (Γ i) →
      cnt Ω₀ (fun ω => A i ω ∧ ∀ j ∈ S, ¬ A j ω) ≤ p * cnt Ω₀ (fun ω => ∀ j ∈ S, ¬ A j ω)) :
    ∃ ω ∈ Ω₀, ∀ i, ¬ A i ω := by
  obtain ⟨h, _⟩ := lll_claim Ω₀ hΩ A Γ d p hd hΓ hp hA _ univ rfl
  obtain ⟨ω, hω, hA'⟩ := (cnt_pos_iff _ _).1 h
  exact ⟨ω, hω, fun i => hA' i (mem_univ i)⟩

theorem cnt_le_of_fibres {Ω' : Type*} (Ω₀ : Finset Ω) (r : Ω → Ω') (P B : Ω → Prop) (p : ℝ)
    (hp : 0 ≤ p) (hB : ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, r ω = r ω' → (B ω ↔ B ω'))
    (hfib : ∀ ψ, cnt Ω₀ (fun ω => r ω = ψ ∧ P ω) ≤ p * cnt Ω₀ (fun ω => r ω = ψ)) :
    cnt Ω₀ (fun ω => P ω ∧ B ω) ≤ p * cnt Ω₀ B := by
  classical
  set t := Ω₀.image r
  have key : ∀ (Q : Ω → Prop), cnt Ω₀ Q =
      ∑ ψ ∈ t, cnt Ω₀ (fun ω => r ω = ψ ∧ Q ω) := by
    intro Q
    rw [cnt_eq]
    rw [card_eq_sum_card_fiberwise (f := r) (t := t)
      (fun ω hω => mem_image_of_mem r (mem_filter.1 hω).1)]
    push_cast
    refine sum_congr rfl fun ψ _ => ?_
    rw [cnt_eq, filter_filter]
    congr 2
    ext ω; simp only [mem_filter]; tauto
  rw [key (fun ω => P ω ∧ B ω), key B, mul_sum]
  refine sum_le_sum fun ψ _ => ?_
  by_cases h : ∃ ω₀ ∈ Ω₀, r ω₀ = ψ ∧ B ω₀
  · obtain ⟨ω₀, hω₀, hr, hB0⟩ := h
    have e1 : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) = cnt Ω₀ (fun ω => r ω = ψ ∧ P ω) :=
      cnt_congr Ω₀ fun ω hω => by
        constructor
        · exact fun h => ⟨h.1, h.2.1⟩
        · exact fun h => ⟨h.1, h.2, (hB ω hω ω₀ hω₀ (h.1.trans hr.symm)).2 hB0⟩
    have e2 : cnt Ω₀ (fun ω => r ω = ψ ∧ B ω) = cnt Ω₀ (fun ω => r ω = ψ) :=
      cnt_congr Ω₀ fun ω hω => by
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, (hB ω hω ω₀ hω₀ (h.trans hr.symm)).2 hB0⟩
    rw [e1, e2]; exact hfib ψ
  · push Not at h
    have e1 : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) = 0 := by
      have : cnt Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω) ≤ cnt Ω₀ (fun _ => False) :=
        cnt_mono Ω₀ fun ω hω hh => h ω hω hh.1 hh.2.2
      have h0 : cnt Ω₀ (fun _ => False) = 0 := by simp [cnt]
      linarith [cnt_nonneg Ω₀ (fun ω => r ω = ψ ∧ P ω ∧ B ω)]
    rw [e1]
    exact mul_nonneg hp (cnt_nonneg _ _)

theorem lll_fibres [Fintype ι] {Ω' : Type*} (Ω₀ : Finset Ω) (hΩ : Ω₀.Nonempty)
    (A : ι → Ω → Prop) (Γ : ι → Finset ι) (d : ℕ) (p : ℝ) (hd : 1 ≤ d)
    (hΓ : ∀ i, (Γ i).card ≤ d) (hp0 : 0 ≤ p) (hp : Real.exp 1 * p * (d + 1) ≤ 1)
    (r : ι → Ω → Ω')
    (hdet : ∀ i j, j ∉ Γ i → j ≠ i → ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, r i ω = r i ω' → (A j ω ↔ A j ω'))
    (hfib : ∀ i ψ, cnt Ω₀ (fun ω => r i ω = ψ ∧ A i ω) ≤ p * cnt Ω₀ (fun ω => r i ω = ψ)) :
    ∃ ω ∈ Ω₀, ∀ i, ¬ A i ω := by
  refine lopsided_lll Ω₀ hΩ A Γ d p hd hΓ hp fun i S hiS hdisj => ?_
  refine cnt_le_of_fibres Ω₀ (r i) (A i) _ p hp0 (fun ω hω ω' hω' hr => ?_) (hfib i)
  have : ∀ j ∈ S, (A j ω ↔ A j ω') := fun j hj =>
    hdet i j (disjoint_left.1 hdisj hj) (fun h => hiS (h ▸ hj)) ω hω ω' hω' hr
  constructor
  · intro h j hj; rw [← this j hj]; exact h j hj
  · intro h j hj; rw [this j hj]; exact h j hj

end LLL

end MolloyJohansson
end PM1011VendorMolloy2

section PM1011VendorMolloy3

namespace MolloyJohansson

open Real

theorem poly_ineq1 (a y : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hy : 1000 / a ^ 2 ≤ y) :
    y ^ 2 + 3 * y / a + 4 ≤ a * y ^ 3 / 2 := by
  have hY : 1000 ≤ 1000 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy0 : 1000 ≤ y := le_trans hY hy
  have hay : 1000 / a ≤ a * y := by
    rw [div_le_iff₀ ha0]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < a ^ 2)).1 hy
    nlinarith
  have h1000a : 1000 ≤ 1000 / a := by rw [le_div_iff₀ ha0]; nlinarith
  have h3 : 3 * y / a ≤ y ^ 2 := by
    rw [div_le_iff₀ ha0]
    nlinarith
  have h4 : a * y ^ 3 / 2 = (a * y) * y ^ 2 / 2 := by ring
  rw [h4]
  nlinarith

theorem poly_ineq2 (a y : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hy : 1000 / a ^ 2 ≤ y) :
    128 * y / a + 129 ≤ y ^ 2 := by
  have hY : 1000 ≤ 1000 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hy0 : 1000 ≤ y := le_trans hY hy
  have hya : 1000 / a ≤ y := by
    refine le_trans ?_ hy
    rw [div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have : 128 * y / a ≤ 128 / 1000 * y ^ 2 := by
    rw [div_le_iff₀ ha0]
    have := (div_le_iff₀ ha0).1 hya
    nlinarith
  nlinarith

theorem eight_e_le : 8 * exp 1 ≤ exp 4 := by
  have h4 : exp 4 = exp 1 * exp 1 ^ 3 := by rw [← pow_succ', ← Real.exp_nat_mul]; norm_num
  have h1 : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (8 : ℝ) ≤ exp 1 ^ 3 :=
    calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [h4]
  calc 8 * exp 1 ≤ exp 1 ^ 3 * exp 1 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    _ = exp 1 * exp 1 ^ 3 := mul_comm _ _

theorem half_pow_le (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ exp (-(n : ℝ) / 2) := by
  have h : (1 / 2 : ℝ) ≤ exp (-1 / 2) := by
    have h2 : exp (1 / 2) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc exp (1 / 2) ≤ exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have e : exp (-1 / 2) = (exp (1 / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [e]
    calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
      _ ≤ (exp (1 / 2))⁻¹ := inv_anti₀ (Real.exp_pos _) h2
  calc (1 / 2 : ℝ) ^ n ≤ exp (-1 / 2) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = exp (-(n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem half_B (K Δ m : ℕ) (Lg y a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hyY : 1000 / a ^ 2 ≤ y)
    (hL4 : 4 ≤ Lg) (hLy : Lg ≤ y / a) (hΔexp : (Δ : ℝ) = exp Lg) (hKΔ : (K : ℝ) ≤ Δ)
    (hm : y ^ 2 - 1 < 16 * ((m : ℝ) + 1)) :
    exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by rw [hΔexp]; exact Real.one_le_exp (by linarith)
  have hD : (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 4 * (Δ : ℝ) ^ 3 := by
    push_cast; nlinarith
  have hhalf := half_pow_le (m + 1)
  have hpoly := poly_ineq2 a y ha0 ha1 hyY
  have h4L : 4 * Lg ≤ 4 * y / a := by
    have := mul_le_mul_of_nonneg_left hLy (by norm_num : (0 : ℝ) ≤ 4)
    linarith [show 4 * (y / a) = 4 * y / a by ring]
  have hexp : exp (4 * Lg) * exp (-((m + 1 : ℕ) : ℝ) / 2) ≤ exp (-4) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    push_cast
    have : 128 * y / a = 32 * (4 * y / a) := by ring
    linarith
  have hΔ4 : (Δ : ℝ) ^ 4 = exp (4 * Lg) := by rw [hΔexp, ← Real.exp_nat_mul]; norm_num
  have he : exp 1 * exp (-4) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]; linarith [eight_e_le]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
      ≤ exp 1 * ((Δ : ℝ) * exp (-((m + 1 : ℕ) : ℝ) / 2)) * (4 * (Δ : ℝ) ^ 3) := by
        gcongr
    _ = 4 * exp 1 * ((Δ : ℝ) ^ 4 * exp (-((m + 1 : ℕ) : ℝ) / 2)) := by ring
    _ ≤ 4 * exp 1 * exp (-4) := by rw [hΔ4]; gcongr
    _ ≤ 1 / 2 := by nlinarith [Real.exp_pos 1, Real.exp_pos (-4)]

theorem numerics (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ)) :
    ∃ K ℓ m : ℕ, ∃ μ₀ : ℝ, (∀ n : ℕ, (1 + ε) * Δ / Real.log Δ ≤ n → K ≤ n) ∧ 1 ≤ K ∧ 1 ≤ Δ ∧
      6 ≤ ℓ ∧ 16 * m ≤ ℓ ∧ μ₀ ≤ (K : ℝ) * exp (-(Δ : ℝ) / K) ∧
      exp 1 * (2 ^ ℓ * exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
        ((Δ * (1 + Δ + Δ * Δ) : ℕ) + 1) ≤ 1 := by
  set a := ε / (4 * (1 + ε)) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 8 := by
    rw [ha, div_le_iff₀ (by positivity)]; linarith
  have ha1' : a ≤ 1 := by linarith
  set Y := 1000 / a ^ 2 with hYdef
  have hY : 64000 ≤ Y := by
    rw [hYdef, le_div_iff₀ (by positivity)]
    nlinarith

  have hΔpos : (0 : ℝ) < Δ := by
    have : 0 < Y ^ (1 / a) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  set Lg := Real.log Δ with hLg
  set y := exp (Lg * a) with hy
  have hyΔ : (Δ : ℝ) ^ a = y := Real.rpow_def_of_pos hΔpos a
  have hYy : Y ≤ y := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hΔ ha0.le
    rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ ha0.ne', Real.rpow_one] at h1
    rw [← hyΔ]; exact h1
  have hy0 : 64000 ≤ y := le_trans hY hYy
  have hyY : 1000 / a ^ 2 ≤ y := hYy

  have ht : Lg * a = Real.log y := by rw [hy, Real.log_exp]
  have hlogy : 4 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : exp 4 ≤ 64000 := by
      have h := Real.exp_one_lt_d9
      have h4 : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc exp 1 ^ 4 ≤ 2.7182818286 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 4
        _ ≤ 64000 := by norm_num
    linarith
  have hLa : 4 ≤ Lg * a := by rw [ht]; exact hlogy
  have hL4 : 4 ≤ Lg := by nlinarith
  have hLy : Lg ≤ y / a := by
    rw [le_div_iff₀ ha0, ht]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < y)
    linarith
  have hΔexp : (Δ : ℝ) = exp Lg := (Real.exp_log hΔpos).symm
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) ≤ Δ := by rw [hΔexp]; exact Real.one_le_exp (by linarith)
    exact_mod_cast this

  set x := (1 + ε) * Δ / Lg with hx
  have hxpos : 0 < x := by positivity
  set K := ⌈x⌉₊ with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by rw [hK]; positivity)
  have hKx : (K : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
  have hxK : x ≤ K := Nat.le_ceil x
  set ℓ := ⌊y ^ 2⌋₊ with hℓ
  have hℓy : (ℓ : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
  have hyℓ : y ^ 2 - 1 < ℓ := by
    have := Nat.lt_floor_add_one (y ^ 2); rw [← hℓ] at this; linarith
  set m := ℓ / 16 with hm
  have hm16 : 16 * m ≤ ℓ := Nat.mul_div_le ℓ 16
  have hm1 : (ℓ : ℝ) < 16 * ((m : ℝ) + 1) := by
    have : ℓ < 16 * (m + 1) := by omega
    exact_mod_cast this
  set μ₀ := x * exp (-(Δ : ℝ) / x) with hμ₀
  refine ⟨K, ℓ, m, μ₀, fun n hn => Nat.ceil_le.2 hn, hK1, hΔ1, ?_, hm16, ?_, ?_⟩
  ·
    have : (6 : ℝ) < ℓ := by nlinarith
    exact_mod_cast this.le
  ·
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le hxpos hxK
    refine mul_le_mul hxK (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hKpos.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hΔpos.le hxpos hxK
  ·

    have hμ : a * y ^ 3 ≤ μ₀ := by
      have e1 : (Δ : ℝ) / x = Lg / (1 + ε) := by
        rw [hx]; field_simp
      have e2 : μ₀ = (1 + ε) / Lg * exp (4 * a * Lg) := by
        calc μ₀ = x * exp (-(Lg / (1 + ε))) := by rw [hμ₀, neg_div, e1]
          _ = (1 + ε) / Lg * (exp Lg * exp (-(Lg / (1 + ε)))) := by
              rw [hx, hΔexp]; ring
          _ = (1 + ε) / Lg * exp (4 * a * Lg) := by
              rw [← Real.exp_add]
              congr 2
              rw [ha]; field_simp; ring
      have e3 : exp (4 * a * Lg) = y ^ 4 := by
        rw [hy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e2, e3]
      have hLpos : 0 < Lg := by linarith
      have : y ^ 4 / Lg ≥ a * y ^ 3 := by
        rw [ge_iff_le, le_div_iff₀ hLpos]
        have := mul_le_mul_of_nonneg_left hLy (by positivity : (0 : ℝ) ≤ a * y ^ 3)
        have e : a * y ^ 3 * (y / a) = y ^ 4 := by field_simp
        linarith
      calc a * y ^ 3 ≤ y ^ 4 / Lg := this
        _ ≤ (1 + ε) * (y ^ 4 / Lg) := le_mul_of_one_le_left (by positivity) (by linarith)
        _ = (1 + ε) / Lg * y ^ 4 := by ring

    have hD : (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 4 * exp (3 * Lg) := by
      have h3 : exp (3 * Lg) = (Δ : ℝ) ^ 3 := by
        rw [hΔexp, ← Real.exp_nat_mul]; norm_num
      rw [h3]; push_cast
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith
    have hD0 : (0 : ℝ) ≤ ((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1 := by positivity
    have he4 := eight_e_le

    have hA : exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ^ ℓ ≤ exp (y ^ 2) := by
        calc (2 : ℝ) ^ ℓ ≤ exp 1 ^ ℓ := pow_le_pow_left₀ (by norm_num)
              (by linarith [Real.exp_one_gt_d9]) ℓ
          _ = exp ℓ := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ exp (y ^ 2) := Real.exp_le_exp.2 hℓy
      have hpoly := poly_ineq1 a y ha0 ha1' hyY
      have hexp : exp (y ^ 2) * exp (-μ₀ / 2) * exp (3 * Lg) ≤ exp (-4) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have : 3 * Lg ≤ 3 * y / a := by
          have := mul_le_mul_of_nonneg_left hLy (by norm_num : (0 : ℝ) ≤ 3)
          linarith [show 3 * (y / a) = 3 * y / a by ring]
        linarith
      have he : exp 1 * exp (-4) ≤ 1 / 8 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]; linarith
      calc exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1)
          ≤ exp 1 * (exp (y ^ 2) * exp (-μ₀ / 2)) * (4 * exp (3 * Lg)) := by
            gcongr
        _ = 4 * exp 1 * (exp (y ^ 2) * exp (-μ₀ / 2) * exp (3 * Lg)) := by ring
        _ ≤ 4 * exp 1 * exp (-4) := by gcongr
        _ ≤ 1 / 2 := by nlinarith [Real.exp_pos 1, Real.exp_pos (-4)]

    have hKΔ : (K : ℝ) ≤ Δ := by
      have hLpos : (0 : ℝ) < Lg := by linarith
      have h1 : x ≤ (Δ : ℝ) / 2 := by
        rw [hx, div_le_iff₀ hLpos]
        have e1 : (1 + ε) * (Δ : ℝ) ≤ 2 * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔpos.le
        have e2 := mul_le_mul_of_nonneg_left hL4 (by positivity : (0 : ℝ) ≤ (Δ : ℝ) / 2)
        linarith
      have h2 : (2 : ℝ) ≤ Δ := by
        rw [hΔexp]; linarith [Real.add_one_le_exp Lg]
      linarith
    have hm' : y ^ 2 - 1 < 16 * ((m : ℝ) + 1) := lt_trans hyℓ hm1
    have hB := half_B K Δ m Lg y a ha0 ha1' hyY hL4 hLy hΔexp hKΔ hm'
    have : exp 1 * (2 ^ ℓ * exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
        (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) =
        exp 1 * (2 ^ ℓ * exp (-μ₀ / 2)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) +
        exp 1 * (K * (1 / 2 : ℝ) ^ (m + 1)) * (((Δ * (1 + Δ + Δ * Δ) : ℕ) : ℝ) + 1) := by ring
    rw [this]; linarith

end MolloyJohansson
end PM1011VendorMolloy3

section PM1011VendorMolloy4

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]

theorem card_star_le (G : SimpleGraph V) [DecidableRel G.Adj] (M : V → Finset α) (ℓ m : ℕ)
    (hM : ∀ v, (M v).card = ℓ)
    (hdeg : ∀ v, ∀ c ∈ M v, (univ.filter (fun w => G.Adj v w ∧ c ∈ M w)).card ≤ m) (x : V) :
    (univ.filter (fun j : V × V × α => j.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1)).card ≤ ℓ * m ∧
    (univ.filter (fun j : V × V × α => j.2.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1)).card ≤ ℓ * m := by
  constructor
  · have hsub : univ.filter (fun j : V × V × α => j.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1) ⊆ (M x).biUnion (fun c =>
          (univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image (fun w => (x, w, c))) := by
      rintro ⟨a, w, c⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨rfl, hadj, hc1, hc2⟩ := h
      simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨c, hc1, w, ⟨hadj, hc2⟩, rfl⟩
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    calc ∑ c ∈ M x, ((univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image
          (fun w => (x, w, c))).card ≤ ∑ _c ∈ M x, m :=
          sum_le_sum fun c hc => le_trans card_image_le (hdeg x c hc)
      _ = ℓ * m := by rw [sum_const, hM, smul_eq_mul]
  · have hsub : univ.filter (fun j : V × V × α => j.2.1 = x ∧ G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧
        j.2.2 ∈ M j.2.1) ⊆ (M x).biUnion (fun c =>
          (univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image (fun w => (w, x, c))) := by
      rintro ⟨w, a, c⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨rfl, hadj, hc1, hc2⟩ := h
      simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨c, hc2, w, ⟨hadj.symm, hc1⟩, rfl⟩
    refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
    calc ∑ c ∈ M x, ((univ.filter (fun w => G.Adj x w ∧ c ∈ M w)).image
          (fun w => (w, x, c))).card ≤ ∑ _c ∈ M x, m :=
          sum_le_sum fun c hc => le_trans card_image_le (hdeg x c hc)
      _ = ℓ * m := by rw [sum_const, hM, smul_eq_mul]

theorem final_numeric (ℓ m : ℕ) (hℓ : 6 ≤ ℓ) (hm : 16 * m ≤ ℓ) :
    Real.exp 1 * (1 / ((ℓ : ℝ) * ℓ)) * ((4 * ℓ * m + 1 : ℕ) + 1) ≤ 1 := by
  have hℓ' : (6 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hm' : (16 : ℝ) * m ≤ ℓ := by exact_mod_cast hm
  have he := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (ℓ : ℝ) * ℓ := by positivity
  rw [mul_one_div, div_mul_eq_mul_div, div_le_one hpos]
  push_cast
  have h4 : (4 : ℝ) * ℓ * m ≤ ℓ * ℓ / 4 := by nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [Real.exp_pos 1]

theorem final_colouring (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α) (ℓ m : ℕ)
    (hℓ : 6 ≤ ℓ) (hm : 16 * m ≤ ℓ) (hL : ∀ v, ℓ ≤ (L v).card)
    (hdeg : ∀ v, ∀ c ∈ L v, (univ.filter (fun w => G.Adj v w ∧ c ∈ L w)).card ≤ m) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  choose M hML hMc using fun v => exists_subset_card_eq (hL v)
  have hdegM : ∀ v, ∀ c ∈ M v, (univ.filter (fun w => G.Adj v w ∧ c ∈ M w)).card ≤ m :=
    fun v c hc => le_trans (card_le_card fun w hw => by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hML w hw.2⟩) (hdeg v c (hML v hc))
  set Ω₀ : Finset (V → α) := Fintype.piFinset M
  have hΩ : Ω₀.Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro v; rw [← card_pos, hMc v]; omega
  set A : V × V × α → (V → α) → Prop := fun i f => G.Adj i.1 i.2.1 ∧ f i.1 = i.2.2 ∧ f i.2.1 = i.2.2
  set Γ : V × V × α → Finset (V × V × α) := fun i => univ.filter (fun j : V × V × α =>
    (j.1 = i.1 ∨ j.1 = i.2.1 ∨ j.2.1 = i.1 ∨ j.2.1 = i.2.1) ∧ G.Adj j.1 j.2.1 ∧
      j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)
  have hΓ : ∀ i, (Γ i).card ≤ 4 * ℓ * m + 1 := by
    intro i
    have h1 := card_star_le G M ℓ m hMc hdegM i.1
    have h2 := card_star_le G M ℓ m hMc hdegM i.2.1
    have hsub : Γ i ⊆ ((univ.filter (fun j : V × V × α => j.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) ∪ (univ.filter (fun j : V × V × α => j.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))) ∪
        ((univ.filter (fun j : V × V × α => j.2.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) ∪ (univ.filter (fun j : V × V × α => j.2.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))) := by
      intro j hj
      simp only [Γ, mem_filter, mem_univ, true_and] at hj
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases hj.1 with h | h | h | h
      · exact Or.inl (Or.inl ⟨h, hj.2⟩)
      · exact Or.inl (Or.inr ⟨h, hj.2⟩)
      · exact Or.inr (Or.inl ⟨h, hj.2⟩)
      · exact Or.inr (Or.inr ⟨h, hj.2⟩)
    refine le_trans (card_le_card hsub) ?_
    refine le_trans (card_union_le _ _) ?_
    have := card_union_le (univ.filter (fun j : V × V × α => j.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) (univ.filter (fun j : V × V × α => j.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))
    have := card_union_le (univ.filter (fun j : V × V × α => j.2.1 = i.1 ∧ G.Adj j.1 j.2.1 ∧
        j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1)) (univ.filter (fun j : V × V × α => j.2.1 = i.2.1 ∧
        G.Adj j.1 j.2.1 ∧ j.2.2 ∈ M j.1 ∧ j.2.2 ∈ M j.2.1))
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  set r : V × V × α → (V → α) → (V → Option α) :=
    fun i f w => if w = i.1 ∨ w = i.2.1 then none else some (f w)
  have hmem : ∀ f ∈ Ω₀, ∀ v, f v ∈ M v := fun f hf v => Fintype.mem_piFinset.1 hf v
  obtain ⟨f, hf, hfA⟩ : ∃ f ∈ Ω₀, ∀ i, ¬ A i f := by
    refine lll_fibres Ω₀ hΩ A Γ (4 * ℓ * m + 1) (1 / ((ℓ : ℝ) * ℓ)) (by omega) hΓ
      (by positivity) (final_numeric ℓ m hℓ hm) r ?_ ?_
    ·
      rintro ⟨u, v, c⟩ ⟨u', v', c'⟩ hj _ f hf f' hf' hr
      simp only [Γ, mem_filter, mem_univ, true_and, not_and] at hj
      by_cases hx : u' = u ∨ u' = v ∨ v' = u ∨ v' = v
      · have hno := hj hx
        have : ∀ g ∈ Ω₀, ¬ A (u', v', c') g := by
          rintro g hg ⟨hadj, h1, h2⟩
          have e1 : g u' = c' := h1
          have e2 : g v' = c' := h2
          exact hno hadj (e1 ▸ hmem g hg u') (e2 ▸ hmem g hg v')
        exact ⟨fun h => absurd h (this f hf), fun h => absurd h (this f' hf')⟩
      · push Not at hx
        have e1 : f u' = f' u' := by
          have := congrFun hr u'
          simp only [r, hx.1, hx.2.1, or_self, if_false, Option.some.injEq] at this
          exact this
        have e2 : f v' = f' v' := by
          have := congrFun hr v'
          simp only [r, hx.2.2.1, hx.2.2.2, or_self, if_false, Option.some.injEq] at this
          exact this
        simp only [A, e1, e2]
    ·
      rintro ⟨u, v, c⟩ ψ
      classical
      by_cases hA : ∃ f₀ ∈ Ω₀, r (u, v, c) f₀ = ψ ∧ A (u, v, c) f₀
      · obtain ⟨f₀, hf₀, hr₀, hadj, hu₀, hv₀⟩ := hA
        have huv : u ≠ v := hadj.ne

        have h1 : cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 1 := by
          rw [cnt_eq]
          have : (Ω₀.filter (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f)).card ≤ 1 := by
            rw [card_le_one]
            intro f hf g hg
            simp only [mem_filter] at hf hg
            funext w
            by_cases hw : w = u ∨ w = v
            · rcases hw with rfl | rfl
              · rw [hf.2.2.2.1, hg.2.2.2.1]
              · rw [hf.2.2.2.2, hg.2.2.2.2]
            · have := congrFun (hf.2.1.trans hg.2.1.symm) w
              simp only [r, hw, if_false, Option.some.injEq] at this
              exact this
          exact_mod_cast this

        have h2 : (ℓ : ℝ) * ℓ ≤ cnt Ω₀ (fun f => r (u, v, c) f = ψ) := by
          rw [cnt_eq]
          have hinj : Set.InjOn (fun ab : α × α => Function.update (Function.update f₀ u ab.1) v ab.2)
              ↑(M u ×ˢ M v) := by
            rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
            have hu := congrFun h u
            have hv := congrFun h v
            simp only [Function.update_self, Function.update_of_ne huv] at hu hv
            simp only [hu, hv]
          have hmaps : ∀ ab ∈ M u ×ˢ M v, Function.update (Function.update f₀ u ab.1) v ab.2 ∈
              Ω₀.filter (fun f => r (u, v, c) f = ψ) := by
            rintro ⟨a, b⟩ hab
            rw [mem_product] at hab
            simp only [mem_filter, Ω₀, Fintype.mem_piFinset]
            refine ⟨fun w => ?_, ?_⟩
            · by_cases hwv : w = v
              · subst hwv; simpa using hab.2
              · by_cases hwu : w = u
                · subst hwu; simp [Function.update_of_ne hwv, hab.1]
                · simp [Function.update_of_ne hwv, Function.update_of_ne hwu, hmem f₀ hf₀ w]
            · rw [← hr₀]; funext w
              by_cases hw : w = u ∨ w = v
              · simp only [r, hw, if_true]
              · push Not at hw
                simp only [r, hw.1, hw.2, or_self, if_false, Function.update_of_ne hw.1,
                  Function.update_of_ne hw.2]
          have := card_le_card_of_injOn _ hmaps hinj
          rw [card_product, hMc, hMc] at this
          exact_mod_cast this
        have hpos : (0 : ℝ) < (ℓ : ℝ) * ℓ := by
          have : (6 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
          positivity
        calc cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 1 := h1
          _ = 1 / ((ℓ : ℝ) * ℓ) * ((ℓ : ℝ) * ℓ) := by field_simp
          _ ≤ 1 / ((ℓ : ℝ) * ℓ) * cnt Ω₀ (fun f => r (u, v, c) f = ψ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      · push Not at hA
        have : cnt Ω₀ (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) ≤ 0 := by
          rw [cnt_eq]
          have : Ω₀.filter (fun f => r (u, v, c) f = ψ ∧ A (u, v, c) f) = ∅ :=
            filter_false_of_mem fun f hf h => hA f hf h.1 h.2
          rw [this]; simp
        exact le_trans this (mul_nonneg (by positivity) (cnt_nonneg _ _))

  refine ⟨f, fun v => hML v (hmem f hf v), fun u v huv hfe => hfA (u, v, f u) ⟨huv, rfl, ?_⟩⟩
  exact hfe.symm

end MolloyJohansson
end PM1011VendorMolloy4

section PM1011VendorMolloy5

namespace MolloyJohansson

open Finset Pseudorandom

section Survival

variable {β γ : Type*} [Fintype β] [DecidableEq γ] (h : β → Option γ)

noncomputable def hitP {ι : Type*} (P : ι → β → ℝ) (i : ι) (c : γ) : ℝ :=
  ∑ a ∈ univ.filter (fun a => h a = some c), P i a

def survSet {ι : Type*} [Fintype ι] (T : Finset γ) (ω : ι → β) : Finset γ :=
  T.filter (fun c => ∀ i, h (ω i) ≠ some c)

theorem hitP_nonneg {ι : Type*} {P : ι → β → ℝ} (hP : ∀ i a, 0 ≤ P i a) (i : ι) (c : γ) :
    0 ≤ hitP h P i c :=
  sum_nonneg fun a _ => hP i a

theorem hitP_le_one {ι : Type*} {P : ι → β → ℝ} (hP : IsPMF P) (i : ι) (c : γ) :
    hitP h P i c ≤ 1 := by
  unfold hitP
  calc ∑ a ∈ univ.filter (fun a => h a = some c), P i a ≤ ∑ a, P i a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => hP.1 i a
    _ = 1 := hP.2 i

theorem prod_add_ge_first_order (T : Finset γ) (b y : γ → ℝ) (hb : ∀ c, 0 ≤ b c)
    (hy : ∀ c, 0 ≤ y c) :
    ∏ c ∈ T, b c + ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' ≤ ∏ c ∈ T, (b c + y c) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert c₀ T hc₀ ih =>
    rw [prod_insert hc₀, prod_insert hc₀, sum_insert hc₀, erase_insert hc₀]
    have hsum : ∑ c ∈ T, y c * ∏ c' ∈ (insert c₀ T).erase c, b c' =
        b c₀ * ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' := by
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      have hne : c ≠ c₀ := fun h => hc₀ (h ▸ hc)
      rw [erase_insert_of_ne (Ne.symm hne), prod_insert (fun h => hc₀ (mem_of_mem_erase h))]
      ring
    rw [hsum]
    have hP0 : 0 ≤ ∏ c ∈ T, b c := prod_nonneg fun c _ => hb c
    have hS0 : 0 ≤ ∑ c ∈ T, y c * ∏ c' ∈ T.erase c, b c' :=
      sum_nonneg fun c _ => mul_nonneg (hy c) (prod_nonneg fun c' _ => hb c')
    have := mul_le_mul_of_nonneg_left ih (add_nonneg (hb c₀) (hy c₀))
    nlinarith [hb c₀, hy c₀]

theorem rmean_theta_surv_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (n : ℕ) (P : Fin n → β → ℝ), IsPMF P → ∀ T : Finset γ,
      rmean P (fun ω => θ ^ (survSet h T ω).card) ≤
        ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
  intro n
  induction n with
  | zero =>
    intro P _ T
    simp [rmean, survSet]
  | succ n ih =>
    intro P hP T
    set P' : Fin n → β → ℝ := fun i => P i.succ
    have hP' : IsPMF P' := hP.tail
    set s : γ → ℝ := fun c => ∏ i, (1 - hitP h P' i c)
    set b : γ → ℝ := fun c => 1 - (1 - θ) * s c
    have hs0 : ∀ c, 0 ≤ s c := fun c => prod_nonneg fun i _ => by
      linarith [hitP_le_one h hP' i c]
    have hs1 : ∀ c, s c ≤ 1 := fun c => prod_le_one₀ (fun i _ => by
      linarith [hitP_le_one h hP' i c]) fun i _ => by linarith [hitP_nonneg h hP'.1 i c]
    have hb0 : ∀ c, 0 ≤ b c := fun c => by
      have := hs1 c
      have : (1 - θ) * s c ≤ 1 := by nlinarith
      simp only [b]; linarith
    set G : Finset γ → ℝ := fun T => ∏ c ∈ T, b c

    have hstep : ∀ a : β, rmean P' (fun ω => θ ^ (survSet h T (Fin.cons a ω : Fin (n + 1) → β)).card)
        ≤ G (T.filter (fun c => h a ≠ some c)) := by
      intro a
      have heq : ∀ ω : Fin n → β, survSet h T (Fin.cons a ω : Fin (n + 1) → β) =
          survSet h (T.filter (fun c => h a ≠ some c)) ω := by
        intro ω
        ext c
        simp only [survSet, mem_filter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        tauto
      simp_rw [heq]
      exact ih P' hP' _

    have hG : ∀ a : β, G (T.filter (fun c => h a ≠ some c)) =
        G T + ∑ c ∈ T, (if h a = some c then 1 else 0) * ((1 - b c) * G (T.erase c)) := by
      intro a
      rcases hc : h a with _ | c₀
      · simp only [reduceCtorEq, ne_eq, not_false_eq_true, filter_true_of_mem, ite_false,
          zero_mul, sum_const_zero, add_zero, implies_true]
      · by_cases hc₀ : c₀ ∈ T
        · have hf : T.filter (fun c => some c₀ ≠ some c) = T.erase c₀ := by
            ext c; simp only [mem_filter, mem_erase, ne_eq, Option.some.injEq]; tauto
          rw [hf]
          rw [sum_eq_single c₀]
          · simp only [ite_true, one_mul]
            have : G T = b c₀ * G (T.erase c₀) := by
              simp only [G]; rw [mul_prod_erase T b hc₀]
            rw [this]; ring
          · intro c _ hne
            simp only [Option.some.injEq]
            rw [if_neg (Ne.symm hne)]; ring
          · intro h; exact absurd hc₀ h
        · have hf : T.filter (fun c => some c₀ ≠ some c) = T := by
            refine filter_true_of_mem fun c hc h => ?_
            exact hc₀ (by rw [Option.some.inj h]; exact hc)
          rw [hf]
          have : ∑ c ∈ T, (if some c₀ = some c then (1 : ℝ) else 0) * ((1 - b c) * G (T.erase c)) = 0 :=
            sum_eq_zero fun c hc => by
              rw [if_neg fun h => hc₀ (by rw [Option.some.inj h]; exact hc)]; ring
          rw [this, add_zero]
    have hG0 : ∀ T', 0 ≤ G T' := fun T' => prod_nonneg fun c _ => hb0 c
    calc rmean P (fun ω => θ ^ (survSet h T ω).card)
        = ∑ a, P 0 a * rmean P' (fun ω => θ ^ (survSet h T (Fin.cons a ω : Fin (n + 1) → β)).card) := by
          rfl
      _ ≤ ∑ a, P 0 a * G (T.filter (fun c => h a ≠ some c)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hP.1 0 a)
      _ = G T + ∑ c ∈ T, hitP h P 0 c * ((1 - b c) * G (T.erase c)) := by
          simp_rw [hG, mul_add, sum_add_distrib, ← sum_mul, hP.2 0, one_mul, mul_sum]
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun c _ => ?_
          unfold hitP
          rw [sum_mul, sum_filter]
          refine sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
      _ ≤ ∏ c ∈ T, (b c + (1 - θ) * hitP h P 0 c * s c) := by
          have := prod_add_ge_first_order T b (fun c => (1 - θ) * hitP h P 0 c * s c) hb0
            (fun c => mul_nonneg (mul_nonneg (by linarith) (hitP_nonneg h hP.1 0 c)) (hs0 c))
          refine le_trans (le_of_eq ?_) this
          congr 1
          refine sum_congr rfl fun c _ => ?_
          simp only [b, G]; ring
      _ = ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
          refine prod_congr rfl fun c _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [b, s, P', hitP]
          ring

theorem pE_theta_surv_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → β → ℝ) (hP : IsPMF P)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (T : Finset γ) :
    pE P (fun ω => θ ^ (survSet h T ω).card) ≤
      ∏ c ∈ T, (1 - (1 - θ) * ∏ i, (1 - hitP h P i c)) := by
  set e := Fintype.equivFin ι
  rw [pE_equiv e]
  have hP' : IsPMF (fun j => P (e.symm j)) := ⟨fun j a => hP.1 _ a, fun j => hP.2 _⟩
  have := rmean_theta_surv_le h θ hθ0 hθ1 _ (fun j => P (e.symm j)) hP' T
  rw [rmean_eq_pE] at this
  have hs : ∀ ω' : Fin (Fintype.card ι) → β, survSet h T (ω' ∘ e) = survSet h T ω' := by
    intro ω'; ext c
    simp only [survSet, mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun j => by simpa using hh (e.symm j)⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun i => hh (e i)⟩
  simp_rw [hs]
  refine le_trans this (le_of_eq (prod_congr rfl fun c _ => ?_))
  congr 2
  exact Fintype.prod_equiv e.symm _ _ (fun j => by simp [hitP])

theorem pE_surv_lt_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → β → ℝ) (hP : IsPMF P)
    (T : Finset γ) (ℓ : ℕ) :
    pE P (fun ω => if (survSet h T ω).card < ℓ then 1 else 0) ≤
      2 ^ ℓ * Real.exp (-(∑ c ∈ T, ∏ i, (1 - hitP h P i c)) / 2) := by
  have h1 : pE P (fun ω => if (survSet h T ω).card < ℓ then 1 else 0) ≤
      pE P (fun ω => 2 ^ ℓ * (1 / 2 : ℝ) ^ (survSet h T ω).card) := by
    refine pE_mono hP fun ω => ?_
    split_ifs with hlt
    · rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hlt.le
    · positivity
  rw [pE_const_mul] at h1
  have h2 := pE_theta_surv_le h P hP (1 / 2) (by norm_num) (by norm_num) T
  refine le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 ?_) (by positivity))
  have hs1 : ∀ c, ∏ i, (1 - hitP h P i c) ≤ 1 := fun c => prod_le_one₀ (fun i _ => by
    linarith [hitP_le_one h hP i c]) fun i _ => by linarith [hitP_nonneg h hP.1 i c]
  calc ∏ c ∈ T, (1 - (1 - 1 / 2) * ∏ i, (1 - hitP h P i c))
      ≤ ∏ c ∈ T, Real.exp (-(∏ i, (1 - hitP h P i c)) / 2) := by
        refine prod_le_prod₀ (fun c _ => by linarith [hs1 c]) fun c _ => ?_
        have := Real.add_one_le_exp (-(∏ i, (1 - hitP h P i c)) / 2)
        linarith
    _ = Real.exp (-(∑ c ∈ T, ∏ i, (1 - hitP h P i c)) / 2) := by
        rw [← Real.exp_sum]; congr 1
        simp only [neg_div, sum_neg_distrib, sum_div]

end Survival

end MolloyJohansson
end PM1011VendorMolloy5

section PM1011VendorMolloy6

namespace MolloyJohansson

open Finset Pseudorandom

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

noncomputable def unifP (s : ι → Finset α) : ι → Option α → ℝ :=
  fun i a => if a ∈ insertNone (s i) then 1 / ((s i).card + 1 : ℝ) else 0

theorem sum_unifP_mul (s : ι → Finset α) (i : ι) (g : Option α → ℝ) :
    ∑ a, unifP s i a * g a = (g none + ∑ c ∈ s i, g (some c)) / ((s i).card + 1 : ℝ) := by
  unfold unifP
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, sum_insertNone, ← mul_sum, ← mul_add]
  field_simp

theorem unifP_isPMF (s : ι → Finset α) : IsPMF (unifP s) := by
  refine ⟨fun i a => by unfold unifP; split_ifs <;> positivity, fun i => ?_⟩
  have := sum_unifP_mul s i (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at this
  rw [this, add_comm]
  exact div_self (by positivity)

def choiceSpace (s : ι → Finset α) : Finset (ι → Option α) :=
  Fintype.piFinset fun i => insertNone (s i)

theorem card_choiceSpace (s : ι → Finset α) :
    ((choiceSpace s).card : ℝ) = ∏ i, ((s i).card + 1 : ℝ) := by
  unfold choiceSpace
  rw [Fintype.card_piFinset]
  push_cast
  simp [card_insertNone]

theorem pE_unifP (s : ι → Finset α) (f : (ι → Option α) → ℝ) :
    pE (unifP s) f = (∑ x ∈ choiceSpace s, f x) / ∏ i, ((s i).card + 1 : ℝ) := by
  unfold pE pw unifP
  simp_rw [prod_ite_zero]
  rw [eq_div_iff (prod_ne_zero_iff.2 fun i _ => by positivity)]
  simp_rw [ite_mul, zero_mul, mem_univ, true_imp_iff]
  rw [← sum_filter, sum_mul]
  have hX : univ.filter (fun x : ι → Option α => ∀ i, x i ∈ insertNone (s i)) = choiceSpace s := by
    ext x; simp [choiceSpace, Fintype.mem_piFinset]
  rw [hX]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_div_distrib, prod_const_one]
  field_simp

theorem cnt_choiceSpace (s : ι → Finset α) (P : (ι → Option α) → Prop) [DecidablePred P] :
    cnt (choiceSpace s) P =
      ((choiceSpace s).card : ℝ) * pE (unifP s) (fun x => if P x then 1 else 0) := by
  rw [pE_unifP, card_choiceSpace, cnt_eq, sum_boole]
  have hN : (∏ i, ((s i).card + 1 : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  field_simp

theorem hitP_unifP (s : ι → Finset α) (i : ι) (c : α) :
    hitP id (unifP s) i c = if c ∈ s i then 1 / ((s i).card + 1 : ℝ) else 0 := by
  unfold hitP
  have : univ.filter (fun a : Option α => id a = some c) = {some c} := by
    ext a; simp
  rw [this, sum_singleton]
  unfold unifP
  simp

theorem deg_tail (s : ι → Finset α) (c : α) (m : ℕ) :
    pE (unifP s) (fun x => if (∀ i, x i ≠ some c) ∧
      m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then 1 else 0) ≤
        (1 / 2 : ℝ) ^ (m + 1) := by
  set w : ι → Option α → ℝ := fun i a =>
    if a = some c then 0 else if a = none ∧ c ∈ s i then 2 else 1
  have hw0 : ∀ i a, 0 ≤ w i a := fun i a => by simp only [w]; split_ifs <;> norm_num
  have hpt : ∀ x : ι → Option α,
      (if (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
        then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (m + 1) * ∏ i, w i (x i) := by
    intro x
    split_ifs with hx
    · obtain ⟨hs, hD⟩ := hx
      have : ∏ i, w i (x i) = ∏ i, (if x i = none ∧ c ∈ s i then (2 : ℝ) else 1) :=
        prod_congr rfl fun i _ => by simp only [w, if_neg (hs i)]
      rw [this, prod_ite, prod_const, prod_const_one, mul_one]
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) hD
    · exact mul_nonneg (by positivity) (prod_nonneg fun i _ => hw0 i (x i))
  refine le_trans (pE_mono (unifP_isPMF s) hpt) ?_
  rw [pE_const_mul, pE_prod]
  have h1 : ∀ i, ∑ a, unifP s i a * w i a = 1 := by
    intro i
    rw [sum_unifP_mul, div_eq_one_iff_eq (by positivity)]
    have hs : ∑ c' ∈ s i, w i (some c') = (s i).card - (if c ∈ s i then 1 else 0) := by
      have : ∀ c' ∈ s i, w i (some c') = 1 - (if c' = c then 1 else 0) := by
        intro c' _; simp only [w]; by_cases h : c' = c <;> simp [h]
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite_eq']
    have hn : w i none = if c ∈ s i then 2 else 1 := by simp [w]
    rw [hs, hn]; split_ifs <;> ring
  simp [h1]

theorem surv_mass_ge (s : ι → Finset α) (T : Finset α) (hT : T.Nonempty) :
    (T.card : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / T.card) ≤
      ∑ c ∈ T, ∏ i, (1 - hitP id (unifP s) i c) := by
  set t : α → ℝ := fun c => ∑ i, (if c ∈ s i then 1 / ((s i).card : ℝ) else 0)

  have ha : ∀ c, Real.exp (-t c) ≤ ∏ i, (1 - hitP id (unifP s) i c) := by
    intro c
    simp only [t, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    rw [hitP_unifP]
    split_ifs with hc
    · have hn : (1 : ℝ) ≤ (s i).card := by exact_mod_cast card_pos.2 ⟨c, hc⟩
      have hn0 : (0 : ℝ) < (s i).card := by linarith
      have h1 : 1 + 1 / ((s i).card : ℝ) ≤ Real.exp (1 / (s i).card) := by
        have := Real.add_one_le_exp (1 / ((s i).card : ℝ)); linarith
      rw [Real.exp_neg]
      have h2 : 1 - 1 / (((s i).card : ℝ) + 1) = (1 + 1 / ((s i).card : ℝ))⁻¹ := by
        field_simp; ring
      rw [h2]
      exact inv_anti₀ (by positivity) h1
    · simp

  have hb : ∑ c ∈ T, t c ≤ Fintype.card ι := by
    simp only [t]
    rw [sum_comm]
    calc ∑ i, ∑ c ∈ T, (if c ∈ s i then 1 / ((s i).card : ℝ) else 0) ≤ ∑ _i : ι, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          rcases (s i).eq_empty_or_nonempty with he | hne
          · simp [he]
          · have hpos : (0 : ℝ) < (s i).card := by exact_mod_cast card_pos.2 hne
            rw [mul_one_div, div_le_one hpos]
            exact_mod_cast card_le_card fun c hc => (mem_filter.1 hc).2
      _ = Fintype.card ι := by simp

  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  have hc := (convexOn_exp).map_sum_le (t := T) (w := fun _ => 1 / (T.card : ℝ))
    (p := fun c => -t c) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hc
  rw [← mul_sum, ← mul_sum] at hc
  have hc' : (T.card : ℝ) * Real.exp (1 / T.card * ∑ c ∈ T, -t c) ≤ ∑ c ∈ T, Real.exp (-t c) := by
    have := mul_le_mul_of_nonneg_left hc hTpos.le
    rwa [← mul_assoc, mul_one_div_cancel hTpos.ne', one_mul] at this
  calc (T.card : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / T.card)
      ≤ (T.card : ℝ) * Real.exp (1 / T.card * ∑ c ∈ T, -t c) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hTpos.le
        rw [sum_neg_distrib, neg_div, mul_neg, one_div_mul_eq_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hb hTpos.le)
    _ ≤ ∑ c ∈ T, Real.exp (-t c) := hc'
    _ ≤ ∑ c ∈ T, ∏ i, (1 - hitP id (unifP s) i c) := sum_le_sum fun c _ => ha c

theorem local_estimate (s : ι → Finset α) (T : Finset α) (hT : T.Nonempty) (ℓ m : ℕ) (Δ μ₀ : ℝ)
    (hΔ : (Fintype.card ι : ℝ) ≤ Δ) (hμ : μ₀ ≤ (T.card : ℝ) * Real.exp (-Δ / T.card)) :
    cnt (choiceSpace s) (fun x => (survSet id T x).card < ℓ ∨
        ∃ c ∈ T, (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card) ≤
      (2 ^ ℓ * Real.exp (-μ₀ / 2) + T.card * (1 / 2 : ℝ) ^ (m + 1)) * (choiceSpace s).card := by
  rw [cnt_choiceSpace, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hP := unifP_isPMF s
  have hpt : ∀ x : ι → Option α,
      (if (survSet id T x).card < ℓ ∨
        ∃ c ∈ T, (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
        then (1 : ℝ) else 0) ≤
      (if (survSet id T x).card < ℓ then 1 else 0) + ∑ c ∈ T,
        (if (∀ i, x i ≠ some c) ∧ m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card
          then 1 else 0) := by
    intro x
    have hs : ∀ c, (0 : ℝ) ≤ (if (∀ i, x i ≠ some c) ∧
        m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then 1 else 0) := fun c => by
      split_ifs <;> norm_num
    split_ifs with h1 h2
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
    · obtain ⟨c, hc, hcb⟩ := h1.resolve_left h2
      have := single_le_sum (f := fun c => (if (∀ i, x i ≠ some c) ∧
        m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then (1 : ℝ) else 0))
        (fun c _ => hs c) hc
      simp only [if_pos hcb] at this
      linarith
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
    · linarith [sum_nonneg fun c (_ : c ∈ T) => hs c]
  refine le_trans (pE_mono hP hpt) ?_
  rw [pE_add, pE_sum]
  refine add_le_add ?_ ?_
  · refine le_trans (pE_surv_lt_le id (unifP s) hP T ℓ) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num))
    refine le_trans hμ (le_trans ?_ (surv_mass_ge s T hT))
    have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hTpos.le
    exact div_le_div_of_nonneg_right (neg_le_neg hΔ) hTpos.le
  · calc ∑ c ∈ T, pE (unifP s) (fun x => if (∀ i, x i ≠ some c) ∧
          m < (univ.filter (fun i => x i = none ∧ c ∈ s i)).card then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ T, (1 / 2 : ℝ) ^ (m + 1) := sum_le_sum fun c _ => deg_tail s c m
      _ = T.card * (1 / 2 : ℝ) ^ (m + 1) := by rw [sum_const, nsmul_eq_mul]

end MolloyJohansson
end PM1011VendorMolloy6

section PM1011VendorMolloy7

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α)

def IsPPC (φ : V → Option α) : Prop :=
  (∀ v c, φ v = some c → c ∈ L v) ∧ ∀ u v, G.Adj u v → ∀ c, φ u = some c → φ v ≠ some c

noncomputable def ppcSet : Finset (V → Option α) := by
  classical exact univ.filter (IsPPC G L)

theorem mem_ppcSet {φ : V → Option α} : φ ∈ ppcSet G L ↔ IsPPC G L φ := by
  unfold ppcSet; simp

def avail (φ : V → Option α) (v : V) : Finset α :=
  (L v).filter (fun c => ∀ w, G.Adj v w → φ w ≠ some c)

def cdeg (φ : V → Option α) (v : V) (c : α) : ℕ :=
  (univ.filter (fun w => G.Adj v w ∧ φ w = none ∧ c ∈ avail G L φ w)).card

def BadAt (ℓ m : ℕ) (φ : V → Option α) (v : V) : Prop :=
  φ v = none ∧ ((avail G L φ v).card < ℓ ∨ ∃ c ∈ avail G L φ v, m < cdeg G L φ v c)

def ball2 (v : V) : Finset V :=
  insert v (G.neighborFinset v ∪ (G.neighborFinset v).biUnion (fun w => G.neighborFinset w))

theorem mem_ball2 {v x : V} : x ∈ ball2 G v ↔ x = v ∨ G.Adj v x ∨ ∃ w, G.Adj v w ∧ G.Adj w x := by
  simp [ball2]

theorem mem_ball2_comm {v x : V} : x ∈ ball2 G v ↔ v ∈ ball2 G x := by
  simp only [mem_ball2]
  constructor
  · rintro (h | h | ⟨w, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)
  · rintro (h | h | ⟨w, h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)

theorem card_ball2_le (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (v : V) :
    (ball2 G v).card ≤ 1 + Δ + Δ * Δ := by
  unfold ball2
  refine le_trans (card_insert_le _ _) ?_
  have h1 := card_union_le (G.neighborFinset v) ((G.neighborFinset v).biUnion (fun w => G.neighborFinset w))
  have h2 : ((G.neighborFinset v).biUnion (fun w => G.neighborFinset w)).card ≤ Δ * Δ := by
    refine le_trans card_biUnion_le ?_
    calc ∑ w ∈ G.neighborFinset v, (G.neighborFinset w).card ≤ ∑ _w ∈ G.neighborFinset v, Δ :=
          sum_le_sum fun w _ => by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ w
      _ ≤ Δ * Δ := by
          rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (hΔ v)
  have h3 : (G.neighborFinset v).card ≤ Δ := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ v
  omega

theorem badAt_congr (ℓ m : ℕ) {φ φ' : V → Option α} (v : V)
    (h : ∀ x ∈ ball2 G v, φ x = φ' x) : BadAt G L ℓ m φ v ↔ BadAt G L ℓ m φ' v := by
  have hv : φ v = φ' v := h v ((mem_ball2 G).2 (Or.inl rfl))
  have hN : ∀ w, G.Adj v w → φ w = φ' w := fun w hw => h w ((mem_ball2 G).2 (Or.inr (Or.inl hw)))
  have hNN : ∀ w x, G.Adj v w → G.Adj w x → φ x = φ' x :=
    fun w x hw hx => h x ((mem_ball2 G).2 (Or.inr (Or.inr ⟨w, hw, hx⟩)))
  have hav : avail G L φ v = avail G L φ' v := by
    ext c; simp only [avail, mem_filter]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun w hw => hN w hw ▸ hh w hw⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun w hw => (hN w hw).symm ▸ hh w hw⟩
  have hav' : ∀ w, G.Adj v w → avail G L φ w = avail G L φ' w := by
    intro w hw; ext c; simp only [avail, mem_filter]
    constructor
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => hNN w x hw hx ▸ hh x hx⟩
    · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => (hNN w x hw hx).symm ▸ hh x hx⟩
  have hcd : ∀ c, cdeg G L φ v c = cdeg G L φ' v c := by
    intro c; unfold cdeg
    congr 1
    refine filter_congr fun w _ => ?_
    constructor
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, hN w hw ▸ h1, hav' w hw ▸ h2⟩
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, (hN w hw).symm ▸ h1, (hav' w hw).symm ▸ h2⟩
  unfold BadAt
  rw [hv, hav]
  simp_rw [hcd]

end MolloyJohansson
end PM1011VendorMolloy7

section PM1011VendorMolloy8

namespace MolloyJohansson

open Finset

variable {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset α)

def offN (v : V) (φ : V → Option α) : V → Option α :=
  fun w => if G.Adj v w then none else φ w

def extN (v : V) (ψ : V → Option α) (y : {w // G.Adj v w} → Option α) : V → Option α :=
  fun w => if h : G.Adj v w then y ⟨w, h⟩ else ψ w

theorem cnt_eq_zero_of {Ω : Type*} (Ω₀ : Finset Ω) {P : Ω → Prop} (h : ∀ ω ∈ Ω₀, ¬ P ω) :
    cnt Ω₀ P = 0 := by
  classical
  rw [cnt_eq, filter_false_of_mem h, card_empty, Nat.cast_zero]

theorem no_tri (hG : G.CliqueFree 3) {v w x : V} (hw : G.Adj v w) (hx : G.Adj w x) :
    ¬ G.Adj v x := by
  intro hvx
  exact hG {v, w, x} (SimpleGraph.is3Clique_triple_iff.2 ⟨hw, hvx, hx⟩)

section Fibre

variable {G L} (hG : G.CliqueFree 3) (v : V) {φ₀ : V → Option α} (hφ₀ : IsPPC G L φ₀)
include hG hφ₀

theorem avail_extN (y : {w // G.Adj v w} → Option α) {w : V} (hw : G.Adj v w) :
    avail G L (extN G v (offN G v φ₀) y) w = avail G L (offN G v φ₀) w := by
  ext c; simp only [avail, mem_filter]
  have : ∀ x, G.Adj w x → extN G v (offN G v φ₀) y x = offN G v φ₀ x := by
    intro x hx
    simp [extN, no_tri G hG hw hx]
  constructor
  · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => this x hx ▸ hh x hx⟩
  · rintro ⟨hc, hh⟩; exact ⟨hc, fun x hx => (this x hx).symm ▸ hh x hx⟩

theorem extN_mem (y : {w // G.Adj v w} → Option α)
    (hy : y ∈ choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1)) :
    IsPPC G L (extN G v (offN G v φ₀) y) ∧ offN G v (extN G v (offN G v φ₀) y) = offN G v φ₀ := by
  have hy' : ∀ i : {w // G.Adj v w}, ∀ c, y i = some c → c ∈ avail G L (offN G v φ₀) i.1 := by
    intro i c hc
    have := Fintype.mem_piFinset.1 hy i
    rw [hc] at this
    exact Finset.some_mem_insertNone.1 this
  refine ⟨⟨fun w c hc => ?_, fun a b hab c ha hb => ?_⟩, ?_⟩
  · by_cases hw : G.Adj v w
    · simp only [extN, hw, dif_pos] at hc
      exact (mem_filter.1 (hy' _ c hc)).1
    · simp only [extN, hw, dif_neg, not_false_eq_true, offN, if_false] at hc
      exact hφ₀.1 w c hc
  · by_cases ha' : G.Adj v a <;> by_cases hb' : G.Adj v b
    · exact no_tri G hG ha' hab hb'
    · simp only [extN, ha', hb', dif_pos, dif_neg, not_false_eq_true] at ha hb
      exact (mem_filter.1 (hy' _ c ha)).2 b hab hb
    · simp only [extN, ha', hb', dif_pos, dif_neg, not_false_eq_true] at ha hb
      exact (mem_filter.1 (hy' _ c hb)).2 a hab.symm ha
    · simp only [extN, ha', hb', dif_neg, not_false_eq_true, offN, if_false] at ha hb
      exact hφ₀.2 a b hab c ha hb
  · funext w
    by_cases hw : G.Adj v w
    · simp [offN, hw]
    · simp [offN, extN, hw]

theorem fibre_extN {φ : V → Option α} (hφ : IsPPC G L φ) (hr : offN G v φ = offN G v φ₀) :
    extN G v (offN G v φ₀) (fun i => φ i.1) = φ ∧
      (fun i : {w // G.Adj v w} => φ i.1) ∈
        choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1) := by
  constructor
  · funext w
    by_cases hw : G.Adj v w
    · simp [extN, hw]
    · have := congrFun hr w
      simp only [offN, hw, if_false] at this
      simp [extN, hw, offN, this]
  · rw [choiceSpace, Fintype.mem_piFinset]
    intro i
    rcases hc : φ i.1 with _ | c
    · exact Finset.none_mem_insertNone
    · rw [Finset.some_mem_insertNone]
      simp only [avail, mem_filter]
      refine ⟨hφ.1 _ c hc, fun x hx => ?_⟩
      have hvx := no_tri G hG i.2 hx
      have := congrFun hr x
      simp only [offN, hvx, if_false] at this
      simp only [offN, hvx, if_false]
      rw [← this]
      exact hφ.2 _ x hx c hc

theorem cnt_fibre (Q : (V → Option α) → Prop) :
    cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀ ∧ Q φ) =
      cnt (choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1))
        (fun y => Q (extN G v (offN G v φ₀) y)) := by
  classical
  rw [cnt_eq, cnt_eq]
  congr 1
  refine card_bij' (fun φ _ => fun i => φ i.1) (fun y _ => extN G v (offN G v φ₀) y) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [mem_filter, mem_ppcSet] at hφ
    obtain ⟨h1, h2⟩ := fibre_extN hG v hφ₀ hφ.1 hφ.2.1
    refine mem_filter.2 ⟨h2, ?_⟩
    rw [h1]; exact hφ.2.2
  · intro y hy
    simp only [mem_filter] at hy
    obtain ⟨h1, h2⟩ := extN_mem hG v hφ₀ y hy.1
    exact mem_filter.2 ⟨(mem_ppcSet G L).2 h1, h2, hy.2⟩
  · intro φ hφ
    simp only [mem_filter, mem_ppcSet] at hφ
    exact (fibre_extN hG v hφ₀ hφ.1 hφ.2.1).1
  · intro y _
    funext i
    simp [extN, i.2]

theorem badAt_extN (ℓ m : ℕ) (hv : φ₀ v = none) (y : {w // G.Adj v w} → Option α) :
    BadAt G L ℓ m (extN G v (offN G v φ₀) y) v ↔
      ((survSet id (L v) y).card < ℓ ∨ ∃ c ∈ L v, (∀ i, y i ≠ some c) ∧
        m < (univ.filter (fun i : {w // G.Adj v w} =>
          y i = none ∧ c ∈ avail G L (offN G v φ₀) i.1)).card) := by
  have hvv : extN G v (offN G v φ₀) y v = none := by
    simp [extN, offN, SimpleGraph.irrefl, hv]
  have hav : avail G L (extN G v (offN G v φ₀) y) v = survSet id (L v) y := by
    ext c
    simp only [avail, survSet, mem_filter, id]
    constructor
    · rintro ⟨hc, hh⟩
      exact ⟨hc, fun i => by have := hh i.1 i.2; simpa [extN, i.2] using this⟩
    · rintro ⟨hc, hh⟩
      refine ⟨hc, fun w hw => ?_⟩
      have := hh ⟨w, hw⟩
      simpa [extN, hw] using this
  have hcd : ∀ c, cdeg G L (extN G v (offN G v φ₀) y) v c =
      (univ.filter (fun i : {w // G.Adj v w} =>
        y i = none ∧ c ∈ avail G L (offN G v φ₀) i.1)).card := by
    intro c
    unfold cdeg
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hw, h1, h2⟩
      refine ⟨⟨w, hw⟩, ⟨by simpa [extN, hw] using h1, ?_⟩, rfl⟩
      rwa [avail_extN hG v hφ₀ y hw] at h2
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨i.2, by simpa [extN, i.2] using h1, ?_⟩
      rwa [avail_extN hG v hφ₀ y i.2]
  unfold BadAt
  rw [hav]
  simp only [hvv, true_and, hcd]
  constructor
  · rintro (h | ⟨c, hc, hm⟩)
    · exact Or.inl h
    · simp only [survSet, mem_filter, id] at hc
      exact Or.inr ⟨c, hc.1, hc.2, hm⟩
  · rintro (h | ⟨c, hc, hs, hm⟩)
    · exact Or.inl h
    · refine Or.inr ⟨c, ?_, hm⟩
      simp only [survSet, mem_filter, id]
      exact ⟨hc, hs⟩

end Fibre

theorem exists_good_partial (hG : G.CliqueFree 3) (Δ K ℓ m : ℕ) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hL : ∀ v, (L v).card = K) (hK : 1 ≤ K) (μ₀ : ℝ)
    (hμ : μ₀ ≤ (K : ℝ) * Real.exp (-(Δ : ℝ) / K))
    (hp : Real.exp 1 * (2 ^ ℓ * Real.exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)) *
      ((Δ * (1 + Δ + Δ * Δ) : ℕ) + 1) ≤ 1) :
    ∃ φ, IsPPC G L φ ∧ ∀ v, ¬ BadAt G L ℓ m φ v := by
  classical
  set p : ℝ := 2 ^ ℓ * Real.exp (-μ₀ / 2) + K * (1 / 2 : ℝ) ^ (m + 1)
  set Γ : V → Finset V := fun v => (G.neighborFinset v).biUnion (ball2 G)
  have hΓ : ∀ v, (Γ v).card ≤ Δ * (1 + Δ + Δ * Δ) := by
    intro v
    refine le_trans card_biUnion_le ?_
    calc ∑ w ∈ G.neighborFinset v, (ball2 G w).card ≤ ∑ _w ∈ G.neighborFinset v, (1 + Δ + Δ * Δ) :=
          sum_le_sum fun w _ => card_ball2_le G Δ hΔ w
      _ ≤ Δ * (1 + Δ + Δ * Δ) := by
          rw [sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
          exact Nat.mul_le_mul_right _ (hΔ v)
  have hΩ : (ppcSet G L).Nonempty :=
    ⟨fun _ => none, (mem_ppcSet G L).2 ⟨fun v c h => by simp at h, fun u v _ c h => by simp at h⟩⟩
  have hd : 1 ≤ Δ * (1 + Δ + Δ * Δ) := by nlinarith
  obtain ⟨φ, hφ, hgood⟩ : ∃ φ ∈ ppcSet G L, ∀ v, ¬ BadAt G L ℓ m φ v := by
    refine lll_fibres (ppcSet G L) hΩ (fun v φ => BadAt G L ℓ m φ v) Γ _ p hd hΓ
      (by positivity) hp (fun v => offN G v) ?_ ?_
    ·
      intro v u hu _ φ _ φ' _ hr
      refine badAt_congr G L ℓ m u fun x hx => ?_
      have hxv : ¬ G.Adj v x := by
        intro hvx
        apply hu
        simp only [Γ, mem_biUnion, SimpleGraph.mem_neighborFinset]
        exact ⟨x, hvx, (mem_ball2_comm G).1 hx⟩
      have := congrFun hr x
      simpa [offN, hxv] using this
    ·
      intro v ψ
      beta_reduce
      by_cases hex : ∃ φ₀ ∈ ppcSet G L, offN G v φ₀ = ψ
      · obtain ⟨φ₀, hφ₀m, rfl⟩ := hex
        have hφ₀ := (mem_ppcSet G L).1 hφ₀m
        have hfib : cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀) =
            ((choiceSpace (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1)).card : ℝ) := by
          have := cnt_fibre hG v hφ₀ (fun _ => True)
          simp only [and_true] at this
          rw [this, cnt_eq, filter_true_of_mem fun _ _ => trivial]
        rw [hfib]
        by_cases hv : φ₀ v = none
        · rw [cnt_fibre hG v hφ₀ (fun φ => BadAt G L ℓ m φ v)]
          rw [cnt_congr _ fun y _ => badAt_extN hG v hφ₀ ℓ m hv y]
          have hT : (L v).Nonempty := by rw [← card_pos, hL v]; omega
          have hdeg : (Fintype.card {w // G.Adj v w} : ℝ) ≤ Δ := by
            have : Fintype.card {w // G.Adj v w} = G.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => by simp)
            rw [this]; exact_mod_cast hΔ v
          have := local_estimate (fun i : {w // G.Adj v w} => avail G L (offN G v φ₀) i.1) (L v) hT
            ℓ m Δ μ₀ hdeg (by rw [hL v]; exact hμ)
          rw [hL v] at this
          exact this
        · have h0 : cnt (ppcSet G L) (fun φ => offN G v φ = offN G v φ₀ ∧ BadAt G L ℓ m φ v) = 0 :=
            cnt_eq_zero_of _ fun φ _ h => by
              obtain ⟨hr, hb, _⟩ := h
              have := congrFun hr v
              simp only [offN, SimpleGraph.irrefl, if_false] at this
              exact hv (this ▸ hb)
          rw [h0]
          exact mul_nonneg (by positivity) (Nat.cast_nonneg _)
      · push Not at hex
        have h0 : cnt (ppcSet G L) (fun φ => offN G v φ = ψ ∧ BadAt G L ℓ m φ v) = 0 :=
          cnt_eq_zero_of _ fun φ hφ h => hex φ hφ h.1
        rw [h0]
        exact mul_nonneg (by positivity) (cnt_nonneg _ _)

  exact ⟨φ, (mem_ppcSet G L).1 hφ, hgood⟩

end MolloyJohansson
end PM1011VendorMolloy8

section PM1011VendorMolloy9

namespace MolloyJohansson

open Finset

universe u w

theorem list_colouring_core {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  obtain ⟨K, ℓ, m, μ₀, hKn, hK1, hΔ1, hℓ6, hm16, hμ, hp⟩ := numerics ε hε0 hε1 Δ hΔ
  have hKL : ∀ v, K ≤ (L v).card := fun v => hKn _ (hL v)
  choose L' hL'L hL'c using fun v => exists_subset_card_eq (hKL v)
  obtain ⟨φ, hφ, hgood⟩ := exists_good_partial G L' hG Δ K ℓ m hΔ1 hdeg hL'c hK1 μ₀ hμ hp
  have hgood' : ∀ v, φ v = none → ℓ ≤ (avail G L' φ v).card ∧
      ∀ c ∈ avail G L' φ v, cdeg G L' φ v c ≤ m := by
    intro v hv
    have := hgood v
    simp only [BadAt, hv, eq_self_iff_true, true_and, not_or, not_lt, not_exists, not_and] at this
    exact ⟨this.1, this.2⟩
  let U := {v // φ v = none}
  let G' : SimpleGraph U := SimpleGraph.comap (fun u : U => u.1) G
  let L'' : U → Finset α := fun u => avail G L' φ u.1
  have hℓL : ∀ u : U, ℓ ≤ (L'' u).card := fun u => (hgood' u.1 u.2).1
  have hdegU : ∀ u : U, ∀ c ∈ L'' u,
      (univ.filter (fun w : U => G'.Adj u w ∧ c ∈ L'' w)).card ≤ m := by
    intro u c hc
    refine le_trans (le_of_eq ?_) ((hgood' u.1 u.2).2 c hc)
    unfold cdeg
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext w
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, G',
      SimpleGraph.comap_adj, L'']
    constructor
    · rintro ⟨w', ⟨h1, h2⟩, rfl⟩; exact ⟨h1, w'.2, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨w, h2⟩, ⟨h1, h3⟩, rfl⟩
  obtain ⟨g, hgL, hgP⟩ := final_colouring G' L'' ℓ m hℓ6 hm16 hℓL hdegU
  have hsome : ∀ v, φ v ≠ none → ∃ c, φ v = some c := fun v h => Option.ne_none_iff_exists'.1 h
  let col : V → α := fun v =>
    if h : φ v = none then g ⟨v, h⟩ else (φ v).get (Option.ne_none_iff_isSome.1 h)
  have col_none : ∀ v (h : φ v = none), col v = g ⟨v, h⟩ := fun v h => by
    simp only [col]; rw [dif_pos h]
  have col_some : ∀ v c, φ v = some c → col v = c := fun v c hc => by
    have h : φ v ≠ none := by rw [hc]; exact Option.some_ne_none c
    simp only [col]; rw [dif_neg h]; exact Option.get_of_mem _ hc
  refine ⟨col, fun v => ?_, fun a b hab => ?_⟩
  · by_cases h : φ v = none
    · rw [col_none v h]
      exact hL'L v (mem_filter.1 (hgL ⟨v, h⟩)).1
    · obtain ⟨c, hc⟩ := hsome v h
      rw [col_some v c hc]
      exact hL'L v (hφ.1 v c hc)
  · by_cases ha : φ a = none <;> by_cases hb : φ b = none
    · rw [col_none a ha, col_none b hb]
      exact hgP ⟨a, ha⟩ ⟨b, hb⟩ (by simpa [G'] using hab)
    · obtain ⟨c, hc⟩ := hsome b hb
      rw [col_none a ha, col_some b c hc]
      have := (mem_filter.1 (hgL ⟨a, ha⟩)).2 b hab
      intro h; exact this (h ▸ hc)
    · obtain ⟨c, hc⟩ := hsome a ha
      rw [col_some a c hc, col_none b hb]
      have := (mem_filter.1 (hgL ⟨b, hb⟩)).2 a hab.symm
      intro h; exact this (h.symm ▸ hc)
    · obtain ⟨c, hc⟩ := hsome a ha
      obtain ⟨c', hc'⟩ := hsome b hb
      rw [col_some a c hc, col_some b c' hc']
      intro h; subst h
      exact hφ.2 a b hab c hc hc'

theorem jm_list_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  classical
  set C : Finset α := univ.biUnion L
  let L₁ : V → Finset {c // c ∈ C} := fun v => (L v).subtype (· ∈ C)
  have hL₁ : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L₁ v).card := by
    intro v
    have : (L₁ v).card = (L v).card := by
      simp only [L₁, card_subtype]
      congr 1
      exact filter_true_of_mem fun c hc => mem_biUnion.2 ⟨v, mem_univ v, hc⟩
    rw [this]; exact hL v
  obtain ⟨f, hfL, hfP⟩ := list_colouring_core G hG ε hε0 hε1 Δ hΔ hdeg L₁ hL₁
  refine ⟨fun v => (f v).1, fun v => (mem_subtype.1 (hfL v)), fun a b hab h => hfP a b hab ?_⟩
  exact Subtype.ext h

noncomputable def threshold (ε : ℝ) : ℕ :=
  ⌈(1000 / (min ε 1 / (4 * (1 + min ε 1))) ^ 2) ^ (1 / (min ε 1 / (4 * (1 + min ε 1))))⌉₊ + 2

theorem jm_list (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  refine ⟨threshold ε, fun {V} _ G _ Δ hΔ hG hdeg α L hL => ?_⟩
  set ε' := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hΔ' : (1000 / (ε' / (4 * (1 + ε'))) ^ 2) ^ (1 / (ε' / (4 * (1 + ε')))) ≤ (Δ : ℝ) := by
    have h1 := Nat.le_ceil ((1000 / (ε' / (4 * (1 + ε'))) ^ 2) ^ (1 / (ε' / (4 * (1 + ε')))))
    have h2 : (threshold ε : ℝ) ≤ Δ := by exact_mod_cast hΔ
    unfold threshold at h2
    push_cast at h2
    linarith
  have hΔ2 : (2 : ℝ) ≤ Δ := by
    have : 2 ≤ Δ := le_trans (Nat.le_add_left 2 _) hΔ
    exact_mod_cast this
  have hlog : 0 < Real.log Δ := Real.log_pos (by linarith)
  refine jm_list_explicit G hG ε' hε'0 hε'1 Δ hΔ' hdeg L fun v => le_trans ?_ (hL v)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hlog.le
  linarith [min_le_left ε 1]

theorem jm_colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊ := by
  obtain ⟨Δ₀, h⟩ := jm_list.{u, 0} ε hε
  refine ⟨Δ₀, fun {V} _ G _ Δ hΔ hG hdeg => ?_⟩
  obtain ⟨f, _, hf⟩ := h G Δ hΔ hG hdeg (fun _ => (univ : Finset (Fin ⌈(1 + ε) * Δ / Real.log Δ⌉₊)))
    fun v => by rw [card_univ, Fintype.card_fin]; exact Nat.le_ceil _
  exact ⟨SimpleGraph.Coloring.mk f fun {a b} hab => hf a b hab⟩

theorem jm_chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊ := by
  obtain ⟨Δ₀, h⟩ := jm_colorable.{u} ε hε
  exact ⟨Δ₀, fun {V} _ G _ hΔ hG =>
    (h G G.maxDegree hΔ hG fun v => G.degree_le_maxDegree v).chromaticNumber_le⟩

end MolloyJohansson
end PM1011VendorMolloy9

section PM1011VendorMolloy10

namespace MolloyJohansson

universe u w

theorem list_colouring (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
      ∀ {α : Type w} (L : V → Finset α), (∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) →
        ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  jm_list ε hε

theorem list_colouring_explicit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Δ : ℕ)
    (hΔ : (1000 / (ε / (4 * (1 + ε))) ^ 2) ^ (1 / (ε / (4 * (1 + ε)))) ≤ (Δ : ℝ))
    (hdeg : ∀ v, G.degree v ≤ Δ) {α : Type w} (L : V → Finset α)
    (hL : ∀ v, (1 + ε) * Δ / Real.log Δ ≤ (L v).card) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  jm_list_explicit G hG ε hε0 hε1 Δ hΔ hdeg L hL

theorem colorable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → G.CliqueFree 3 → (∀ v, G.degree v ≤ Δ) →
        G.Colorable ⌈(1 + ε) * Δ / Real.log Δ⌉₊ :=
  jm_colorable ε hε

theorem chromaticNumber_le (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree → G.CliqueFree 3 →
        G.chromaticNumber ≤ ⌈(1 + ε) * G.maxDegree / Real.log G.maxDegree⌉₊ :=
  jm_chromaticNumber_le ε hε

end MolloyJohansson
end PM1011VendorMolloy10

end ProofMeshHelpers
end ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
