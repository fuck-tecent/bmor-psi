import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenDyadicLogBudget
open Finset
namespace ChenMoving

theorem large_conductors {X M K τ : ℝ} (Q R₀ : ℕ) (F : ℕ → ℝ) (hn : ∀r,0 ≤ F r)
    (hx : 0 ≤ X) (hm : 0 ≤ M) (hk : 0 ≤ K) (ht : 0 < τ)
    (hvol : M*K ≤ X) (hsmall : 2 ≤ τ*R₀)
    (hmlo : 1 ≤ τ*Real.sqrt M) (hklo : 1 ≤ τ*Real.sqrt K)
    (hlarge : (Q:ℝ) ≤ τ*Real.sqrt X)
    (sieve : ∀ top : ℕ, ∑ r ∈ Icc 1 top, F r ≤
        4*M*K + 2*(top:ℝ)*M*Real.sqrt K + 2*(top:ℝ)*Real.sqrt M*K +
        (top:ℝ)^2*Real.sqrt (M*K)) :
    ∑ r ∈ Ioc R₀ Q, F r / (r:ℝ) ≤ (Nat.log 2 Q+1:ℕ)*(16*τ*X) := by
  classical
  let S := Ioc R₀ Q
  let Kdyad := range (Nat.log 2 Q+1)
  have maps : ∀r∈S,Nat.log 2 r ∈ Kdyad := fun r hr =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hr).2))
  change (∑r∈S, _) ≤ _
  rw [←sum_fiberwise_of_maps_to maps]
  have block (k:ℕ) (hk':k∈Kdyad) : ∑ r ∈ S.filter (fun r=>Nat.log 2 r=k),F r/(r:ℝ) ≤ 16*τ*X := by
    let blk := S.filter (fun r=>Nat.log 2 r=k)
    change (∑r∈blk,_) ≤ _
    by_cases he : blk.Nonempty
    · obtain ⟨r₁,hr₁⟩ := he
      let R := 2^k
      have hp : 0 < R := Nat.pow_pos (by decide)
      have hRp : (0:ℝ) < R := by exact_mod_cast hp
      have bounds (r:ℕ) (hr:r∈blk) : R ≤ r ∧ r < 2*R := by
        obtain ⟨mem,eq⟩ := mem_filter.mp hr
        have h0 := (mem_Ioc.mp mem).1
        change 2^k ≤ r ∧ r < 2*2^k
        rw [←eq]
        exact ⟨Nat.pow_log_le_self _ (by omega),by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) r⟩
      have hi : R ≤ Q := (bounds r₁ hr₁).1.trans (mem_Ioc.mp (mem_filter.mp hr₁).1).2
      have low : R₀ ≤ 2*R := (mem_Ioc.mp (mem_filter.mp hr₁).1).1.le.trans (bounds r₁ hr₁).2.le
      have hl : 1 ≤ τ*(R:ℝ) := by
        have L : (R₀:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast low
        linarith [mul_le_mul_of_nonneg_left L ht.le]
      have hu : (R:ℝ) ≤ τ*Real.sqrt X := (show (R:ℝ) ≤ Q by exact_mod_cast hi).trans hlarge
      have sub : blk ⊆ Icc 1 (2*R) := fun r hr => mem_Icc.mpr
        ⟨hp.trans_le (bounds r hr).1,(bounds r hr).2.le⟩
      have hs := sieve (2*R)
      push_cast at hs
      calc
        _ ≤ ∑r∈blk,F r/(R:ℝ) := by
          apply sum_le_sum
          intro r hr
          exact div_le_div_of_nonneg_left (hn _) hRp (by exact_mod_cast (bounds r hr).1)
        _ = (∑r∈blk,F r)/(R:ℝ) := by rw [sum_div]
        _ ≤ (4*M*K + 2*(2*(R:ℝ))*M*Real.sqrt K + 2*(2*(R:ℝ))*Real.sqrt M*K +
                (2*(R:ℝ))^2*Real.sqrt (M*K))/(R:ℝ) :=
          div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => hn r)).trans hs) hRp.le
        _ ≤ _ := large_conductor_log_budget hx hm hk hRp ht hvol hl hmlo hklo hu
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
      positivity
  calc
    _ ≤ ∑_k∈Kdyad,16*τ*X := sum_le_sum block
    _ = _ := by simp [Kdyad,nsmul_eq_mul]

end ChenMoving
