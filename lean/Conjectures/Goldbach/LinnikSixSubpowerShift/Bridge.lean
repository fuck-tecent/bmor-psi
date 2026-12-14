import Conjectures.Goldbach.LinnikSixSubpowerShift.Reflect

namespace LinnikShort
open Finset Filter
noncomputable section

def Full := ∀ ε : ℝ, 0 < ε → Tail ε

def Slice : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop, Even n →
      let L := Nat.log 2 n / k
      energy n L ≤ (1-δ)*2*(n:ℝ)*(L:ℝ)^6

def Variance := ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
  ∀ n ≥ N₀, Even n → ∀ L : ℕ, (Nat.log 2 n)^3 ≤ L^4 → L ≤ Nat.log 2 n →
    energy n L ≤ (1-δ)*2*(n:ℝ)*(L:ℝ)^6

lemma length_grows {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, M ≤ Nat.log 2 n / k := by
  filter_upwards [eventually_ge_atTop (2^(M*k))] with n h
  exact (Nat.le_div_iff_mul_le hk).mpr (Nat.le_log_of_pow_le (by decide) h)

lemma cube_le {k l : ℕ} (hk : 1 ≤ k) (hl : (2*k)^3 ≤ l/k) :
    l^3 ≤ (l/k)^4 := by
  have hh : 1 ≤ l/k := (one_le_pow₀ (by omega : 1 ≤ 2*k)).trans hl
  have h : l ≤ (2*k)*(l/k) := by
    have hm := Nat.div_add_mod l k
    have hr := Nat.mod_lt l hk
    nlinarith [Nat.mul_le_mul_left k hh]
  calc
    _ ≤ ((2*k)*(l/k))^3 := Nat.pow_le_pow_left h _
    _ = (2*k)^3*(l/k)^3 := mul_pow _ _ _
    _ ≤ (l/k)*(l/k)^3 := Nat.mul_le_mul_right _ hl
    _ = _ := by ring

lemma slice_of_variance (H : Variance) : Slice := by
  obtain ⟨δ,hd,_,N,_,h⟩ := H
  intro k hk
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop N,length_grows hk ((2*k)^3)] with n hn hl
  intro he
  exact h n hn he _ (cube_le hk hl) (Nat.div_le_self ..)

lemma fits {k n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : 2 ≤ (k:ℝ)*ε) (hl : 3 ≤ Nat.log 2 n / k) :
    ((Nat.log 2 n / k : ℕ):ℝ)+3 ≤ (Nat.log 2 n:ℝ)*ε := by
  let L := Nat.log 2 n / k
  have hL : 3 ≤ (L:ℝ) := by exact_mod_cast hl
  have hm : (k:ℝ)*L ≤ (Nat.log 2 n:ℝ) := by exact_mod_cast Nat.mul_div_le (Nat.log 2 n) k
  calc
    _ ≤ 2*(L:ℝ) := by change (L:ℝ)+3 ≤ _; linarith
    _ ≤ ((k:ℝ)*ε)*L := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((k:ℝ)*L)*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hε.le

lemma full_of_slice (H : Slice) : Full := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk0 : 1 ≤ k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/ε) hk)
  obtain ⟨δ,hd,hvar⟩ := H k hk0
  obtain ⟨N,L₀,hm⟩ := first_moment_lower (δ/4) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [hvar,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ),
    length_grows hk0 (max 3 L₀)] with n hv hn hn1 hl
  intro he
  let L := Nat.log 2 n / k
  have hl3 : 3 ≤ L := (le_max_left _ _).trans hl
  have hl0 : 0 < L := by omega
  have hmass := hm n L hn ((le_max_right _ _).trans hl) (Nat.div_le_self ..)
  have hb := reflected_mass (δ := δ) he hmass (hv he)
  have hpos : 0 < δ*n*(L:ℝ)^6 := by positivity
  exact pair hn1 hε.le (fits (k := k) hε (div_lt_iff₀ hε |>.mp hk).le hl3)
    (hpos.trans_le hb).ne'

theorem full_of_variance (H : Variance) : Full :=
  full_of_slice (slice_of_variance H)

end
end LinnikShort
