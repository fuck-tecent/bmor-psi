import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FareyMoment

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

variable {D N W : ℕ} {a : ℕ → ℂ}

theorem localEnergy_sum (T : ℕ) (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 10^40 ≤ Real.log N)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hw : 0 < W) (hN : 10000 * W ≤ N)
    (hsize : ((N:ℝ) + ((D^4:ℕ):ℝ)) * Real.log N ^ (T+17) ≤ (N:ℝ) * W) :
    ∑ x ∈ Icc (N/5) (4*N/5), localEnergy D W a (x+1) ≤
      1101 * (W:ℝ) * (N * (W:ℝ)^4 / Real.log N ^ T) := by
  have hl' : 0 < Real.log N := by linarith
  unfold localEnergy
  rw [sum_comm]
  have ht (m : ℕ) (hm : m ∈ range (1100*W+1)) :
      (∑ x ∈ Icc (N/5) (4*N/5), ∑ α ∈ grid W, ‖residual D a m α (x+1)‖^2) ≤
        N * (W:ℝ)^4 / Real.log N ^ T := by
    refine le_trans ?_ (energy_rate T hn hd hD hl ha (Nat.le_of_lt_succ (mem_range.mp hm))
      hw hsize)
    simpa only [Nat.add_zero] using
      shifted_start_sum (fun n => ∑ α ∈ grid W, ‖residual D a m α n‖^2)
        (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hw hN (Nat.zero_le _)
  refine (sum_le_sum ht).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1100*W+1 ≤ 1101*W by omega))
    (by positivity)

theorem bad_card (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) {B c : ℝ}
    (hc : 0 < c) (hs : ∑ x ∈ S, f x ≤ B * c) :
    ((S.filter fun x => c ≤ f x).card : ℝ) ≤ B := by
  let T := S.filter fun x => c ≤ f x
  have h : (∑ _x ∈ T, c) ≤ ∑ x ∈ S, f x :=
    (sum_le_sum fun _ hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hf x))
  rw [sum_const, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_right (h.trans hs) hc

theorem bad_divisors (R : ℕ) (hl : 10^40 ≤ Real.log N) (hw : 0 < W)
    (hN : 10000 * W ≤ N) :
    (((Icc (N/5) (4*N/5)).filter fun x =>
      (W:ℝ) * Real.log N^(R+5) ≤ localDivisors W (x+1)).card : ℝ) ≤
      (N:ℝ)/Real.log N^R/2 := by
  have hl' : 0 < Real.log N := by linarith
  refine bad_card _ _ (fun _ => localDivisors_nonneg _ _) (by positivity)
    ((localDivisors_sum hw hN).trans ?_)
  have ht := pow_le_pow_left₀ (show 0 ≤ 1 + Real.log N by positivity)
    (show 1+Real.log N ≤ 2 * Real.log N by linarith) 4
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
    (by positivity)).trans ?_
  rw [pow_add]
  have hN' : 0 < N := by omega
  field_simp
  linarith

theorem bad_energy (A R K : ℕ) (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 10^40 ≤ Real.log N)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hw : 0 < W) (hN : 10000 * W ≤ N)
    (hsize : ((N:ℝ) + ((D^4:ℕ):ℝ)) * Real.log N ^ (R+K+A*4+1+17) ≤ (N:ℝ) * W) :
    (((Icc (N/5) (4*N/5)).filter fun x =>
      ((W:ℝ)/Real.log N^K)*((W:ℝ)/Real.log N^A/8)^4 ≤ localEnergy D W a (x+1)).card : ℝ)
        ≤ (N:ℝ)/Real.log N^R/2 := by
  have hl' : 0 < Real.log N := by linarith
  refine bad_card _ _ (fun _ => localEnergy_nonneg _ _ _ _) (by positivity)
    ((localEnergy_sum (R+K+A*4+1) hn hd hD hl ha hw hN hsize).trans ?_)
  rw [pow_succ _ (R+K+A*4), pow_add _ (R+K) (A*4), pow_add _ R K, pow_mul]
  field_simp
  linarith

end BilateralAnchor.Farey

open Finset
open scoped Classical

namespace BilateralAnchor.Farey

variable {A R D N W m n x : ℕ} {a : ℕ → ℂ} {α : Arc}

def depth (A R : ℕ) : ℕ := A*2+(R+5)+1

theorem variation_small (A R : ℕ) (hl : 10^40 ≤ Real.log N) (hw : 0 < W)
    (hK : Real.log N ^ depth A R ≤ (W:ℝ))
    (hv : localDivisors W n < W * Real.log N ^ (R+5)) :
    (⌈(W:ℝ) / Real.log N ^ depth A R⌉₊:ℝ) * localDivisors W n ≤
      ((W:ℝ)/Real.log N^A/8)^2 := by
  have hl' : 0 < Real.log N := by linarith
  have hk : 1 ≤ (W:ℝ) / Real.log N ^ depth A R :=
    (one_le_div (by positivity)).mpr hK
  have ht := Nat.ceil_lt_add_one (show 0 ≤ (W:ℝ) / Real.log N ^ depth A R by positivity)
  have hc : (⌈(W:ℝ) / Real.log N ^ depth A R⌉₊:ℝ) ≤ 2 * ((W:ℝ) / Real.log N ^ depth A R) :=
    by linarith
  refine (mul_le_mul hc hv.le (localDivisors_nonneg W n) (by positivity)).trans ?_
  rw [depth, pow_succ, pow_add, pow_mul]
  field_simp
  linarith

theorem good_prefix (A R : ℕ) (hn : 1 ≤ N) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ)) (hl : 10^40 ≤ Real.log N)
    (ha : ∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) (hw : 0 < W)
    (hK : Real.log N ^ depth A R ≤ (W:ℝ))
    (hα : α ∈ grid W) (hf : far N W (2*(2*A+5)) α)
    (he : localEnergy D W a (x+1) <
      ((W:ℝ)/Real.log N^depth A R)*((W:ℝ)/Real.log N^A/8)^4)
    (hv : localDivisors W (x+1) < W * Real.log N ^ (R+5))
    (hm : m ≤ 1100*W) : ‖window D a α (x+1) m‖ ≤ (W:ℝ) / Real.log N ^ A / 2 := by
  have hl' : 1 ≤ Real.log N := by linarith
  have hl₀ : 0 < Real.log N := zero_lt_one.trans_le hl'
  have hY : Real.log N ^ (2*A+5) ≤ (W:ℝ) :=
    (pow_le_pow_right₀ hl' (show 2*A+5 ≤ depth A R by unfold depth; omega)).trans hK
  have ht := he.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact (window_bound hd ha hα hm (Nat.succ_pos x) (by positivity) ht
    (fun k hk => diagonal_rate A hn hd hD hl ha hk hw hf hY)
    (variation_small A R hl hw hK hv)).trans_eq (by ring)

theorem interval_window (D : ℕ) (a : ℕ → ℂ) (α : Arc) {l u : ℕ}
    (hl : x ≤ l) (hu : l ≤ u) :
    (∑ n ∈ Ioc l u, divisorSum D a n * phase n α) =
      window D a α (x+1) (u-x) - window D a α (x+1) (l-x) := by
  unfold window
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range,
    ← sum_Ico_eq_sub _ (Nat.sub_le_sub_right hu x), sum_Ico_eq_sum_range,
    show u-x-(l-x) = u+1-(l+1) by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [show x+1+(l-x+i) = l+1+i by omega]

end BilateralAnchor.Farey

open Finset Filter
open scoped Classical

namespace BilateralAnchor.Farey

theorem grid_minor (A R : ℕ) : ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ (D : ℕ) (a : ℕ → ℂ), (D:ℝ) ≤ (N:ℝ)^(549/2000:ℝ) →
      (∀ d ∈ Icc 1 D, ‖a d‖ ≤ 1) → ∃ S : Finset ℕ, (S.card:ℝ) ≤ (N:ℝ)/(Real.log N)^R ∧
      ∀ x ∈ Icc (N/5) (4*N/5), x ∉ S → ∀ α ∈ grid (H N), far N (H N) B α →
      ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x + 1100*H N →
      ‖∑ n ∈ Ioc l u, divisorSum D a n * phase n α‖ ≤ (H N:ℝ)/(Real.log N)^A := by
  let K := depth A R
  refine ⟨2*(2*A+5), ?_⟩
  filter_upwards [large_scale (R+K+A*4+1+17)] with N h
  obtain ⟨hn,hl,hw,hN,hy,hsize⟩ := h
  have hl' : 1 ≤ Real.log N := by linarith
  have hl₀ : 0 < Real.log N := zero_lt_one.trans_le hl'
  have hK : Real.log N ^ K ≤ (H N:ℝ) :=
    (pow_le_pow_right₀ hl' (show K ≤ R+K+A*4+1+17 by omega)).trans (by linarith)
  intro D a hD ha
  by_cases hd : 1 ≤ D
  · let U := (Icc (N/5) (4*N/5)).filter fun x =>
      (H N:ℝ) * Real.log N^(R+5) ≤ localDivisors (H N) (x+1)
    let V := (Icc (N/5) (4*N/5)).filter fun x =>
      ((H N:ℝ)/Real.log N^K)*((H N:ℝ)/Real.log N^A/8)^4 ≤ localEnergy D (H N) a (x+1)
    refine ⟨U ∪ V, ?_, ?_⟩
    · refine (Nat.cast_le.mpr (card_union_le U V)).trans ?_
      rw [Nat.cast_add]
      exact (add_le_add (bad_divisors R hl hw hN)
        (bad_energy A R K hn hd hD hl ha hw hN (hsize D hD))).trans_eq (by ring)
    · intro x hx hx' α hα hf l u hxl hlu hux
      have hv : localDivisors (H N) (x+1) < (H N:ℝ) * Real.log N^(R+5) :=
        lt_of_not_ge fun hh => hx' (mem_union_left V (mem_filter.mpr ⟨hx,hh⟩))
      have he : localEnergy D (H N) a (x+1) <
          ((H N:ℝ)/Real.log N^K)*((H N:ℝ)/Real.log N^A/8)^4 :=
        lt_of_not_ge fun hh => hx' (mem_union_right U (mem_filter.mpr ⟨hx,hh⟩))
      have hp (m : ℕ) (hm : m ≤ 1100 * H N) :=
        good_prefix A R hn hd hD hl ha hw hK hα hf he hv hm
      rw [interval_window D a α hxl hlu]
      exact (norm_sub_le _ _).trans ((add_le_add (hp (u-x) (by omega))
        (hp (l-x) (by omega))).trans_eq (by ring))
  · refine ⟨∅, by simp; positivity, ?_⟩
    intro x _ _ α _ _ l u _ _ _
    have he : Icc 1 D = ∅ := Icc_eq_empty_of_lt (by omega)
    simp only [divisorSum, he, sum_empty, zero_mul, sum_const_zero, norm_zero]
    positivity

end BilateralAnchor.Farey
