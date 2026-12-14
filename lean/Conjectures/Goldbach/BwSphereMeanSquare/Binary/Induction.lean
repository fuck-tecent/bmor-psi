import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Binary.Weights

namespace SpBW
open Finset
open scoped Classical
noncomputable section

lemma exp_combo {H c q m K L A B C T : ℝ}
    (hH : 0 < H) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hcap : 16*c*H^2 ≤ 1-q) (hm : 0 ≤ m) (hmH : m ≤ H)
    (hk : 1 ≤ K) (hl : 0 ≤ L) (hn : K+L ≤ H)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : A+2*B+C=T)
    (h₀ : A*K = B*(L-1)) (h₂ : C*L = B*(K-1))
    (h₁ : B*(K+L)*(K+L-1) = T*K*L) :
    A*Real.exp (-c*m*K*(L-2)) + 2*q*(B*Real.exp (-c*m*(K-1)*(L-1))) +
    C*Real.exp (-c*m*(K-2)*L) ≤ T*Real.exp (-c*(m+1)*K*L) := by
  have hx (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 2*H) :=
    cost (K:=K) (L:=L) hH hc hq hcap hm hmH (by linarith) (by linarith) hl (by linarith) hr hr'
  have e₀ := hx (2*K) (by linarith) (by linarith)
  have e₁ := hx (K+L-1) (by linarith) (by linarith)
  have e₂ := hx (2*L) (by linarith) (by linarith)
  rw [show -c*m*K*(L-2) = -c*m*(K*L-2*K) by ring,
    show -c*m*(K-1)*(L-1) = -c*m*(K*L-(K+L-1)) by ring,
    show -c*m*(K-2)*L = -c*m*(K*L-2*L) by ring]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e₀ hA)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁ hB) (by positivity)))
    (mul_le_mul_of_nonneg_left e₂ hC)).trans ?_
  have hx' := mass_estimate hH hc hq hq' hcap hm hmH hk hl hn hB ht h₀ h₂ h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right hx' (Real.exp_pos _).le)
  exact le_of_eq (by ring)

def price (c : ℝ) (m n k : ℕ) :=
  (Nat.choose n k : ℝ) * Real.exp (-c*m*k*((n : ℝ)-k))

lemma price_step {H c q : ℝ} {m n k : ℕ} (hH : 0 < H) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hcap : 16*c*H^2 ≤ 1-q)
    (hm : (m:ℝ) ≤ H) (hn : (n:ℝ) + 2 ≤ H) (hk : k+1 ≤ n+2) :
    price c m n (k+1) + 2*q*(price c m n k) +
    (if k = 0 then 0 else price c m n (k-1)) ≤ price c (m+1) (n+2) (k+1) := by
  let A := (Nat.choose n (k+1) : ℝ)
  let B := (Nat.choose n k : ℝ)
  let C := if k = 0 then 0 else (Nat.choose n (k-1) : ℝ)
  let T := (Nat.choose (n+2) (k+1) : ℝ)
  let K := (k:ℝ)+1
  let L := (n:ℝ)+1-k
  have he : K+L = (n:ℝ)+2 := by dsimp [K,L];ring
  have hd : 0 < ((n:ℝ)+2)*((n:ℝ)+1) := by positivity
  have hb : B*((n:ℝ)+2)*((n:ℝ)+1) = T*K*L := single_weight n k hk
  have ha : A*((n:ℝ)+2)*((n:ℝ)+1) = T*L*(L-1) := by
    dsimp [L]; rw [show (n:ℝ)+1-k-1 = n-k by ring];exact zero_weight n k hk
  have hd' : C*((n:ℝ)+2)*((n:ℝ)+1) = T*K*(K-1) := by
    dsimp [K];rw [add_sub_cancel_right];exact double_weight n k hk
  have h₀ : A*K = B*(L-1) := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination K*ha - (L-1)*hb
  have h₂ : C*L = B*(K-1) := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination L*hd' - (K-1)*hb
  have h₁ : B*(K+L)*(K+L-1) = T*K*L := by
    rw [he,show (n:ℝ)+2-1 = n+1 by ring];exact hb
  have he' := exp_combo hH hc hq hq' hcap (Nat.cast_nonneg m) hm
    (show 1 ≤ K by dsimp [K];simp) (show 0 ≤ L by
      apply sub_nonneg.mpr;exact_mod_cast (show k ≤ n+1 by omega)) (he.le.trans hn)
    (show 0 ≤ A by unfold A; positivity) (show 0 ≤ B by unfold B; positivity)
    (show 0 ≤ C by unfold C;split <;> positivity) (weight n k hk) h₀ h₂ h₁
  have hlast : (if k = 0 then 0 else price c m n (k-1)) = C*Real.exp (-c*m*(K-2)*L) := by
    by_cases e : k = 0
    · simp [C,e]
    simp only [C,K,L,price,ite_eq_right e,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    ring_nf
  rw [hlast]
  unfold price
  push_cast
  dsimp [A,B,K,L,T] at he' ⊢
  convert he' using 1 <;> ring_nf

end
end SpBW

namespace SpBW
open Finset
open scoped Classical
noncomputable section

lemma sym_plain {z : ℕ → ℂ} (hz : ∀ i, ‖z i‖ = 1) (S : Finset ℕ) (k : ℕ) :
    ‖sym z S k‖ ≤ (Nat.choose S.card k : ℝ) := by
  unfold sym
  refine (norm_sum_le _ _).trans ?_
  simp [norm_prod,hz,card_powersetCard]

lemma add_pair {z : ℕ → ℂ} {q c H : ℝ} {m i j : ℕ} {S : Finset ℕ}
    (hz : ∀ i, ‖z i‖ = 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hH : 0 < H) (hc : 0 ≤ c) (hcap : 16*c*H^2 ≤ 1-q)
    (hm : (m:ℝ) ≤ H) (hi : i ∉ S) (hj : j ∉ S) (hne : i ≠ j)
    (hij : ‖z i + z j‖ ≤ 2*q) (hn : (S.card:ℝ)+2 ≤ H)
    (ih : ∀ k, ‖sym z S k‖ ≤ price c m S.card k) (k : ℕ) :
    ‖sym z (insert i (insert j S)) k‖ ≤ price c (m+1) (S.card+2) k := by
  have hcard : (insert i (insert j S)).card = S.card+2 := by
    rw [card_insert_of_notMem (by simp [hi,hne]),card_insert_of_notMem hj]
  by_cases hk : k ≤ S.card+2
  · cases k with
    | zero => simp [sym,price]
    | succ k =>
      rw [sym_rec z S i j k hi hj hne]
      refine (norm_add_le _ _).trans (le_trans ?_ (price_step hH hc hq hq' hcap hm hn hk))
      apply add_le_add
      · refine (norm_add_le _ _).trans (add_le_add (ih _) ?_)
        rw [norm_mul]
        exact mul_le_mul hij (ih _) (norm_nonneg _) (by positivity)
      · split
        · simp
        · simpa only [norm_mul,hz,one_mul] using ih (k-1)
  · have ht := sym_plain hz (insert i (insert j S)) k
    rw [hcard,Nat.choose_eq_zero_of_lt (by omega : S.card+2 < k)] at ht
    simpa [price,Nat.choose_eq_zero_of_lt (by omega : S.card+2 < k)] using ht

lemma extract {H D m : ℕ} {q c : ℝ} {z : ℕ → ℂ} (hq : 0 < q) (hq' : q < 1)
    (hz : ∀ i, ‖z i‖ = 1) (hH : 0 < H) (hD : 0 < D)
    (hc : 0 ≤ c) (hcap : 16*c*(H:ℝ)^2 ≤ 1-q)
    (hs : ∀ s : ℕ, s+D ≤ H → ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+D ∧ ‖z j + z (j+1)‖ ≤ 2*q)
    (hm : m*D ≤ H) (S : Finset ℕ) (hS : Icc 1 (m*D) ⊆ S) (hcard : S.card ≤ H) (k : ℕ) :
    ‖sym z S k‖ ≤ price c m S.card k := by
  induction m generalizing S k with
  | zero => simpa [price] using sym_plain hz S k
  | succ m ih =>
    rw [Nat.succ_mul] at hm hS
    obtain ⟨i,hlo,hhi,he⟩ := hs (m*D) hm
    have hi : i ∈ S := hS (mem_Icc.mpr (by omega))
    have hj : i+1 ∈ S := hS (mem_Icc.mpr (by omega))
    let T := (S.erase i).erase (i+1)
    have ha : i ∉ T := by simp [T]
    have hb : i+1 ∉ T := by simp [T]
    have eq : insert i (insert (i+1) T) = S := by
      unfold T
      rw [insert_erase (mem_erase.mpr ⟨by omega,hj⟩),insert_erase hi]
    have ht : T.card + 2 = S.card := by
      calc
        _ = (insert i (insert (i+1) T)).card := by
          rw [card_insert_of_notMem (by simp [ha]),card_insert_of_notMem hb]
        _ = _ := congrArg Finset.card eq
    have hsub : Icc 1 (m*D) ⊆ T := by
      intro a h
      rw [mem_Icc] at h
      exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hS (mem_Icc.mpr (by omega))⟩⟩
    have hm' : m ≤ H := le_trans (Nat.le_mul_of_pos_right m hD) (by omega)
    have res := add_pair hz hq.le hq'.le (by exact_mod_cast hH) hc hcap
      (by exact_mod_cast hm' : (m:ℝ) ≤ H) ha hb (by omega) he
      (by exact_mod_cast (show T.card+2 ≤ H by omega))
      (ih (by omega) T hsub (by omega)) k
    rwa [eq,ht] at res

theorem pair_bound (q : ℝ) (hq : 0 < q) (hq' : q < 1) (z : ℕ → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (H D m : ℕ) (hH : 0 < H) (hD : 0 < D)
    (hm : m*D ≤ H)
    (hs : ∀ s : ℕ, s+D ≤ H → ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+D ∧ ‖z j + z (j+1)‖ ≤ 2*q)
    (k : ℕ) : ‖sym z (Icc 1 H) k‖ ≤ (Nat.choose H k : ℝ) *
    Real.exp (-((1-q)/(16*(H:ℝ)^2)) * m * k * ((H:ℝ)-k)) := by
  let c := (1-q)/(16*(H:ℝ)^2)
  have hc : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hcap : 16*c*(H:ℝ)^2 ≤ 1-q := by unfold c;field_simp;exact le_rfl
  have he : (Icc 1 H).card = H := by rw [Nat.card_Icc];omega
  have hsub : Icc 1 (m*D) ⊆ Icc 1 H := Icc_subset_Icc le_rfl hm
  have res := extract hq hq' hz hH hD hc hcap hs hm _ hsub he.le k
  rw [he] at res
  exact res

end
end SpBW

namespace SpBW
open Finset

private lemma block_exponent (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (h k D m : ℕ) (hk : k ≤ h) (hh : 0 < h) (hD : 0 < D) (hm : h ≤ (m+1)*D) :
    -((1-q)/(16*(h:ℝ)^2)) * m * k * ((h:ℝ)-k) ≤
      1 + -(1-q) * (min k (h-k) : ℝ) / (32 * (D:ℝ)) := by
  let M : ℝ := (min k (h-k) : ℝ)
  have hH : 0 < (h:ℝ) := by exact_mod_cast hh
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hk' : (k:ℝ) ≤ h := by exact_mod_cast hk
  have hm' : (h:ℝ) ≤ ((m:ℝ)+1)*D := by exact_mod_cast hm
  have hM₁ : M ≤ (k:ℝ) := by
    simpa [M, Nat.cast_sub hk] using min_le_left (k:ℝ) ((h:ℝ)-k)
  have hM₂ : M ≤ (h:ℝ)-k := by
    simpa [M, Nat.cast_sub hk] using min_le_right (k:ℝ) ((h:ℝ)-k)
  have h0 : 0 ≤ (h:ℝ)-k := sub_nonneg.mpr hk'
  have hq0 : 0 ≤ 1-q := sub_nonneg.mpr hq'.le
  have hmin : (h:ℝ)*M ≤ 2*(k:ℝ)*((h:ℝ)-k) := by
    linarith only [mul_le_mul_of_nonneg_right hM₁ h0,
      mul_le_mul_of_nonneg_left hM₂ (Nat.cast_nonneg (α:=ℝ) k)]
  have hcap : (1-q)*(k:ℝ)*((h:ℝ)-k) ≤ (h:ℝ)^2 := by
    rw [sq]
    have hc : (1-q)*(k:ℝ) ≤ h :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)).trans hk'
    exact mul_le_mul hc (by simp) h0 hH.le
  have hmul : (1-q)*M*(h:ℝ)^2 ≤
      2*(1-q)*(k:ℝ)*((h:ℝ)-k)*m*D + 32*(D:ℝ)*(h:ℝ)^2 := by
    calc
      _ = (1-q)*h*((h:ℝ)*M) := by ring
      _ ≤ (1-q)*h*(2*(k:ℝ)*((h:ℝ)-k)) :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg hq0 hH.le)
      _ ≤ (1-q)*(((m:ℝ)+1)*D)*(2*(k:ℝ)*((h:ℝ)-k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hq0) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hcap hD'.le,
          mul_nonneg hD'.le (sq_nonneg (h:ℝ))]
  change _ ≤ 1 + -(1-q) * M / (32 * (D:ℝ))
  field_simp
  linarith only [hmul]

theorem block_bound (q : ℝ) (hq : 0 < q) (hq' : q < 1) (z : ℕ → ℂ) (h k D : ℕ)
    (hk : k ≤ h) (hp : 1 ≤ min k (h-k)) (hD : 0 < D) (hz : ∀ i, ‖z i‖ = 1)
    (hs : ∀ s : ℕ, s+D ≤ h → ∃ j : ℕ, s+1 ≤ j ∧ j+1 ≤ s+D ∧ ‖z j + z (j+1)‖ ≤ 2*q) :
    ‖sym z (Icc 1 h) k‖ ≤ (Nat.choose h k : ℝ) *
      (Real.exp 1 * Real.exp (-(1-q) * (min k (h-k) : ℝ) / (32 * (D : ℝ)))) := by
  have hh : 0 < h := by omega
  have hm : h ≤ (h/D+1)*D := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (h/D)]
    have := Nat.mod_lt h hD
    have := Nat.mod_add_div h D
    omega
  refine (pair_bound q hq hq' z hz h D (h/D) hh hD (Nat.div_mul_le_self h D) hs k).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (block_exponent q hq hq' h k D (h/D) hk hh hD hm)

end SpBW
