import Mathlib

namespace LinnikShort
open Finset Filter
noncomputable section

def half (n : ℕ) := Nat.log 2 n / 2
def cut (r : ℕ) : ℝ := ((2*r-1 : ℕ) : ℝ) / ((4*r : ℕ) : ℝ)
def Represents (n : ℕ) (ε : ℝ) :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
    n = p + q + ∑ i, 2^(a i+1) ∧ ((∑ i, (2:ℕ)^(a i+1) : ℕ):ℝ) ≤ (n:ℝ)^ε
def Tail (ε : ℝ) := ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n → Represents n ε

lemma cut_range {r : ℕ} (hr : 1 ≤ r) : 0 < cut r ∧ cut r < 1/2 := by
  have h : 0 < 2*r - 1 := by omega
  unfold cut
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
  push_cast
  linarith

lemma tail_mono {ε γ : ℝ} (h : Tail ε) (he : ε ≤ γ) : Tail γ := by
  obtain ⟨T,ht⟩ := h
  refine ⟨max T 1,fun n hn hn' => ?_⟩
  obtain ⟨p,q,hp,hq,a,h,hb⟩ := ht n ((le_max_left ..).trans hn) hn'
  exact ⟨p,q,hp,hq,a,h,hb.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (le_max_right T 1).trans hn) he)⟩

lemma budget {r l : ℕ} (hr : 1 ≤ r) (hl : 8*r ≤ l) :
    (l - l/r + 3) * (4*r) ≤ (2*l) * (2*r-1) := by
  have h₁ := Nat.div_add_mod l r
  have h₂ := Nat.mod_lt l hr
  have h₃ := congrArg (fun t : ℕ => r*t) (Nat.sub_add_cancel (Nat.div_le_self l r))
  have h₄ := congrArg (fun t : ℕ => l*t) (Nat.sub_add_cancel (show 1 ≤ 2*r by omega))
  nlinarith only [h₁,h₂,h₃,h₄,hl]

lemma binary_bound {n k : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hk : ((k:ℝ) + 3) ≤ (Nat.log 2 n:ℝ)*ε) {a : Fin 6 → ℕ}
    (ha : ∀ i, a i+1 ≤ k) :
    ((∑ i, (2:ℕ)^(a i+1) : ℕ):ℝ) ≤ (n:ℝ)^ε := by
  have hu : (∑ i, (2:ℕ)^(a i+1)) ≤ 2^(k+3) := by
    calc
      _ ≤ ∑ _ : Fin 6, (2:ℕ)^k := sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (ha i)
      _ = 6*2^k := by simp
      _ ≤ _ := by rw [pow_add]; norm_num; omega
  calc
    _ ≤ ((2:ℝ)^(k+3:ℕ)) := by exact_mod_cast hu
    _ = (2:ℝ)^((k:ℝ)+3) := by
      rw [show (k:ℝ)+3 = ((k+3:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast]
    _ ≤ (2:ℝ)^((Nat.log 2 n:ℝ)*ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ ≤ _ := by
      rw [Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne') hε

lemma cutoff {n r : ℕ} (hr : 1 ≤ r) (h : 8*r ≤ half n) :
    ((half n - half n/r : ℕ):ℝ) + 3 ≤ (Nat.log 2 n:ℝ)*cut r := by
  unfold cut
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : 2*half n ≤ Nat.log 2 n := Nat.mul_div_le _ _
  exact_mod_cast (budget hr h).trans (Nat.mul_le_mul_right (2*r-1) hh)

def Avoid (r : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n →
    ∀ F : Finset ℕ, F ⊆ Icc 1 (half n) → r*F.card ≤ half n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ a : Fin 6 → ℕ,
      n = p + q + ∑ i, 2^(a i+1) ∧ ∀ i, a i + 1 ∈ Icc 1 (half n) \ F

lemma shorter {r : ℕ} (hr : 1 ≤ r) (ha : Avoid r) : Tail (cut r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  refine ⟨max N (2^(16*r)),fun n hn he => ?_⟩
  have hn₂ := (le_max_right _ _).trans hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn₂
  have hl : 8*r ≤ half n := by
    have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0.ne').mpr hn₂
    unfold half; omega
  let F := Ioc (half n - half n/r) (half n)
  have hF : F ⊆ Icc 1 (half n) :=
    fun i hi => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hi).1;omega,(mem_Ioc.mp hi).2⟩
  have hs : r*F.card ≤ half n := by
    rw [show F.card = half n/r by
      unfold F; rw [Nat.card_Ioc,Nat.sub_sub_self (Nat.div_le_self _ _)]]
    exact Nat.mul_div_le _ _
  obtain ⟨p,q,hp,hq,a,heq,hout⟩ := hN n ((le_max_left ..).trans hn) he F hF hs
  refine ⟨p,q,hp,hq,a,heq,binary_bound hn0 (cut_range hr).1.le (cutoff hr hl) ?_⟩
  intro i
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp (hout i)
  exact le_of_not_gt fun h => hi' (mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩)
end
end LinnikShort
