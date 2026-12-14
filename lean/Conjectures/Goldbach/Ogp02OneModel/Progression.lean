import Conjectures.Goldbach.Ogp02OneModel.Periodic
import Conjectures.Goldbach.Ogp02OneModel.Difference

noncomputable section
namespace SingleApprox
open Finset OGPWindow Conjectures.Goldbach.Ogp07.Common Conjectures.Goldbach.Ogp07.L4
open scoped Classical

def AP (X : ℕ) (f : ℕ → ℂ) (K : ℝ) :=
  ∀ u d k : ℕ, 1 ≤ u → 0 < d → 0 < k → u+(k-1)*d ≤ X →
    ‖∑ i ∈ range k, f (u+i*d)‖ ≤ K*X/calY X

def mask (u d n : ℕ) : ℂ := if u ≡ n [MOD d] then 1 else 0

theorem mask_period (u d n m : ℕ) (h : d ∣ m) : mask u d (n+m) = mask u d n := by
  have he : n ≡ n + m [MOD d] := (Nat.modEq_iff_exists_eq_add (by omega)).mpr (by
    obtain ⟨t,rfl⟩ := h
    exact ⟨t,rfl⟩)
  unfold mask
  simp only [show (u ≡ n + m [MOD d]) ↔ (u ≡ n [MOD d]) from
    ⟨fun a => a.trans he.symm, fun a => a.trans he⟩]

theorem mask_one (u d n : ℕ) : ‖mask u d n‖ ≤ 1 := by
  unfold mask
  split <;> simp

theorem ap_split (u d k : ℕ) (hu : 1 ≤ u) (hd : 0 < d) (hk : 0 < k) (f : ℕ → ℂ) :
    ∑ i ∈ range k, f (u+i*d) =
      (∑ n ∈ Icc 1 (u+(k-1)*d), f n * mask u d n) -
      ∑ n ∈ Icc 1 (u-1), f n * mask u d n := by
  have he : Icc 1 (u+(k-1)*d) = Icc u (u+(k-1)*d) ∪ Icc 1 (u-1) := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  rw [he, sum_union (by
    apply disjoint_left.mpr
    intro x h1 h2
    have := (mem_Icc.mp h1).1
    have := (mem_Icc.mp h2).2
    omega), add_sub_cancel_right]
  simp only [mask, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_bij (fun i _ => u+i*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hil : i ≤ k-1 := by have := mem_range.mp hi; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,Nat.add_le_add_left (Nat.mul_le_mul_right d hil) u⟩,
      (Nat.modEq_iff_exists_eq_add (by omega)).mpr ⟨i, by rw [mul_comm i]⟩⟩
  · intro i _ j _ heq
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
  · intro n hn
    obtain ⟨hn,heq⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add hlo).mp heq
    rw [mul_comm d i] at hi
    rw [hi] at hhi
    have := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hhi) hd
    exact ⟨i,mem_range.mpr (by omega),hi.symm⟩

theorem y_bounds {X : ℕ} (hx : 16 ≤ X) : 1 ≤ calY X ∧ calY X ≤ X := by
  have hxr : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hl := log_one hxr
  unfold calY
  refine ⟨Real.one_le_rpow hl (by norm_num), ?_⟩
  apply (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/1000000:ℝ) ≤ 1)).trans
  rw [Real.rpow_one]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < X by linarith)]

theorem ap_trivial {X : ℕ} {K : ℝ} (hx : 16 ≤ X) (hK : calY X ≤ K)
    {f : ℕ → ℂ} (hf : B f) : AP X f K := by
  intro u d k hu hd hk hend
  have h := Nat.le_mul_of_pos_right (k-1) hd
  have hy := (y_bounds hx).1
  calc
    _ ≤ ∑ _i ∈ range k, (1:ℝ) := (norm_sum_le _ _).trans
      (sum_le_sum fun _ _ => hf.1 _ (by omega))
    _ = (k:ℝ) := by simp
    _ ≤ (X:ℝ) := by exact_mod_cast (show k ≤ X by omega)
    _ ≤ _ := (le_div_iff₀ (by linarith : 0 < calY X)).mpr (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hK (by positivity))

theorem ap_of_periodic {X : ℕ} {K : ℝ} (hx : 16 ≤ X) (hK : 2 ≤ K)
    (hkE : errorK ≤ K) {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 2)
    (h : ∀ {M d : ℕ}, M ≤ X → (X:ℝ)/calY X ≤ M → 0 < d → (d:ℝ) ≤ calY X →
      ∀ u, ‖∑ n ∈ Icc 1 M, f n * mask u d n‖ ≤
        (M:ℝ)*errorK*(Real.log (X:ℝ)) ^ (-(5 / 1000000 : ℝ))) : AP X f (2*K) := by
  intro u d k hu hd hk hend
  obtain ⟨hy,hyx⟩ := y_bounds hx
  have hyp : 0 < calY X := by linarith
  have hxp : (0:ℝ) < X := by linarith
  by_cases hdy : (d:ℝ) ≤ calY X
  · have pre : ∀ M : ℕ, M ≤ X → ‖∑ n ∈ Icc 1 M, f n * mask u d n‖ ≤ K * X / calY X := by
      intro M hM
      rcases le_total ((X:ℝ)/calY X) (M:ℝ) with hl|hl
      · refine (h hM hl hd hdy u).trans ?_
        have hlog := log_one (show (16:ℝ) ≤ X by exact_mod_cast hx)
        rw [div_eq_mul_inv (K * (X:ℝ)) (calY X), calY, ← Real.rpow_neg (by linarith : 0 ≤ Real.log X),mul_comm K]
        have he : 0 ≤ errorK := by unfold errorK; positivity
        exact mul_le_mul (mul_le_mul (by exact_mod_cast hM) hkE he (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)) (by positivity) (by positivity)
      · calc
          _ ≤ ∑ _n ∈ Icc 1 M, (2:ℝ) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (mask_one _ _ _)).trans
              (hf n (mem_Icc.mp hn).1)
          _ = (M:ℝ)*2 := by simp
          _ ≤ (X:ℝ)/calY X * K := mul_le_mul hl hK (by norm_num) (by positivity)
          _ = _ := by ring
    rw [ap_split u d k hu hd hk]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (pre _ hend) (pre (u-1) (by omega))).trans_eq (by ring)
  · have hdk : (k:ℝ)-1 ≤ (X:ℝ)/calY X := by
      have hd' : (0:ℝ) < d := by positivity
      apply le_trans _ (div_le_div_of_nonneg_left hxp.le hyp (le_of_not_ge hdy))
      rw [le_div_iff₀ hd', sub_mul, one_mul, sub_le_iff_le_add]
      exact_mod_cast (show k*d ≤ X+d by
        have h1 : k*d = (k-1)*d+d := by rw [← Nat.succ_mul, show (k-1).succ = k by omega]
        omega)
    have h1 : 1 ≤ (X:ℝ)/calY X := (one_le_div hyp).mpr hyx
    calc
      _ ≤ ∑ _i ∈ range k, (2:ℝ) := (norm_sum_le _ _).trans
        (sum_le_sum fun _ _ => hf _ (by omega))
      _ = (k:ℝ)*2 := by simp
      _ ≤ 2*K*((X:ℝ)/calY X) := by nlinarith
      _ = _ := by ring

end SingleApprox
