import Conjectures.Cuts.Refute20a9f61063251284452456cd.Scale

noncomputable section
namespace Shift20.Dir
open Finset

variable {m K P j : ℕ} {u C s : ℝ}

theorem harm_pos (A : Finset ℕ) : 0 ≤ harm A := by unfold harm; positivity

theorem cos_abs (A : Finset ℕ) (s : ℝ) : |cosSum A s| ≤ harm A := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
  gcongr
  exact Real.abs_cos_le_one _

theorem harm_diff {A B : Finset ℕ} (h : A ⊆ B) : harm (B \ A) = harm B - harm A := by
  unfold harm
  exact eq_sub_of_add_eq (sum_sdiff h)

theorem cos_diff {A B : Finset ℕ} (h : A ⊆ B) (s : ℝ) :
    cosSum (B \ A) s = cosSum B s - cosSum A s := by
  unfold cosSum
  exact eq_sub_of_add_eq (sum_sdiff h)

theorem high_cos (hp : PrimeData C) (hu : 1 ≤ u)
    (hs : shell m u j s) (ht : |s| ≤ 14) (P : ℕ) :
    cosSum (high m P u j) s ≤ (m:ℝ)*Real.log u + 2*C + 1 + harm (primes P) := by
  have hlo : 0 ≤ Real.log u := Real.log_nonneg hu
  have hmn : 0 ≤ (m:ℝ)*Real.log u := mul_nonneg (by positivity) hlo
  have hm := hp.pos
  have hj := hs.1
  have htail : (band m u (m-1) \ band m u j) \ primes P = high m P u j := by
    unfold high mid
    ext p; simp only [mem_sdiff]; tauto
  rw [← htail]
  set B := band m u (m-1) \ band m u j
  have hsub : B ∩ primes P ⊆ B := inter_subset_left
  have hm' : B \ primes P = B \ (B ∩ primes P) := by ext p; simp
  rw [hm',cos_diff hsub]
  have hpc := (abs_le.mp ((cos_abs (B ∩ primes P) s).trans (harm_mono inter_subset_right))).1
  apply le_trans (b := ((m:ℝ)*Real.log u + 2*C + 1) - cosSum (B∩primes P) s) _ (by linarith)
  refine sub_le_sub_right ?_ _
  by_cases hl : j = m-1
  · subst j; simp [B,cosSum]; linarith
  have hband : band m u j ⊆ band m u (m-1) := band_mono hu (by omega)
  rw [cos_diff hband]
  have hr := hs.2.2.resolve_left hl
  have hz : 0 < |s| := by
    rcases (abs_nonneg s).eq_or_lt with hz|hz
    · rw [← hz, zero_mul] at hr; linarith
    exact hz
  have h1 : 1 + 1/|s| ≤ 2 * level m u (j+1) := by
    have h' : 1 / |s| ≤ level m u (j+1) := (div_le_iff₀ hz).mpr (by rw [mul_comm]; exact hr)
    linarith only [h',level_ge hu m (j+1)]
  have h2 : Real.log (1 + 1/|s|) ≤ 1 + ((j:ℝ)+1)*m*Real.log u := by
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith [level_ge hu m (j+1)] :
          level m u (j+1) ≠ 0),level, Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : cosSum (band m u (m-1)) s ≤ 1 + ((j:ℝ)+1)*m*Real.log u+C :=
    (hp.upper _ (level_exp_ge hu m (m-1)) s hz ht).trans (by linarith)
  have h4 : (j:ℝ)*m*Real.log u - C ≤ cosSum (band m u j) s := by
    rcases hs.2.1 with h|h
    · subst j
      have h' := (abs_le.mp (cos_abs (band m u 0) s)).1
      have h'' := (abs_le.mp (harm_split hp hu m 0)).2
      push_cast at *
      linarith
    have h' := hp.low _ (level_exp_ge hu m j) s (by rw [Real.log_exp]; exact h)
    rw [Real.log_exp,level,Real.log_pow,Nat.cast_mul] at h'
    exact h'
  linarith

def overhead (C : ℝ) (P : ℕ) := 20*C + 4 * harm (primes P) + eulerLoss + 20

theorem overhead_nonneg (hp : PrimeData C) (P : ℕ) : 0 ≤ overhead C P := by
  unfold overhead
  linarith [loss_nonneg,harm_pos (primes P),hp.pos]

theorem priceR_log (hp : PrimeData C) (hu : 1 ≤ u) (hK : 2 ≤ K) (he : u^(m*m) = Real.log K)
    (hm : 0 < m) (P : ℕ) :
    4 * harm (primes K) - 3 * harm (mid m P u) + eulerLoss ≤
      overhead C P + ((m:ℝ)*m + 5*m-1)*Real.log u := by
  have hl := Real.log_nonneg hu
  have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold overhead
  linarith only [mul_le_mul_of_nonneg_right hmm hl,harm_base hp hK he,harm_mid hp hu hm P,
    harm_pos (primes P),hp.pos,hl]

theorem priceL_log (hp : PrimeData C) (hu : 1 ≤ u) (hK : 2 ≤ K) (he : u^(m*m) = Real.log K)
    (hj : j < m) (P : ℕ) :
    harm (primes K) + premium m * harm (low m P u j) + eulerLoss ≤
      overhead C P + ((m:ℝ)*m + 2*j+1)*Real.log u := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm' : (0:ℝ) < m := by linarith
  have h₁ : 0 ≤ premium m := by
    unfold premium
    nlinarith [inv_pos.mpr hm']
  have h₂ : premium m ≤ 3 := by
    unfold premium
    nlinarith [inv_pos.mpr hm', inv_le_one_of_one_le₀ hm]
  have h₃ : premium m * ((j:ℝ)*m) ≤ 2*j+1 := by
    rw [show premium m * ((j:ℝ)*m) = 2*j+(j:ℝ)/m by unfold premium; field_simp; ring]
    linarith [(div_le_one hm').mpr (show (j:ℝ) ≤ m by exact_mod_cast hj.le)]
  have h₄ := (harm_mono (low_subset m P j u)).trans
    (sub_le_iff_le_add.mp (abs_le.mp (harm_split hp hu m j)).2)
  unfold overhead
  linarith only [harm_base hp hK he,mul_le_mul_of_nonneg_right h₃ (Real.log_nonneg hu),
    mul_le_mul_of_nonneg_left h₄ h₁,mul_le_mul_of_nonneg_right h₂ hp.pos.le,
    hp.pos,harm_pos (primes P)]

theorem pair_log (hp : PrimeData C) (hu : 1 ≤ u) (hs : shell m u j s)
    (ht : |s| ≤ 14) (P : ℕ) :
    harm (low m P u j) + (2*harm (high m P u j) + 2*cosSum (high m P u j) s) +
      eulerLoss ≤ overhead C P + (2*(m:ℝ)*m-j*m)*Real.log u := by
  have hj := hs.1
  have hm : 0 < m := by omega
  have h₁ := harm_mono (low_subset m P j u)
  have h₂ := harm_mono (high_subset m P j u)
  rw [harm_diff (band_mono hu (by omega : j ≤ m-1))] at h₂
  have h₃ := (abs_le.mp (harm_split hp hu m (m-1))).2
  rw [Nat.cast_sub hm,Nat.cast_one] at h₃
  unfold overhead
  linarith only [h₁,h₂,h₃,(abs_le.mp (harm_split hp hu m j)).1,
    high_cos hp hu hs ht P,hp.pos,harm_pos (primes P)]

end Shift20.Dir
