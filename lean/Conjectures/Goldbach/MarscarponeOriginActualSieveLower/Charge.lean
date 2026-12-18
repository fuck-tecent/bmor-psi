import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Slice

namespace OriginSieve
open Filter Finset ChenCore SieveDirect ChenMertens
noncomputable section

def piece (N T a b : ℕ) := if a*b*b ≤ N then lastPrimes N T (a*b) else ∅

lemma charge {N T a b : ℕ} (hN : 2 ≤ N) (ha : a ∈ outerBand N) (hb : b ∈ middle N)
    (h : a*b*b ≤ N)
    (hp : ((a*b:ℕ):ℝ) * (lastPrimes N T (a*b)).card * (Real.log N - Real.log (a*b : ℕ)) ≤
        10003/10000 * (lengthI T : ℝ)) :
    ((lastPrimes N T (a*b)).card:ℝ) ≤ wt N a b * (10003/10000 * (lengthI T : ℝ) / Real.log N) := by
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_pos h1
  have ha1 : (1:ℝ) < a := by exact_mod_cast (mem_primeBin_iff.mp ha).1.one_lt
  have hb1 : (1:ℝ) < b := by exact_mod_cast (mem_primeBin_iff.mp hb).1.one_lt
  have hpa : (0:ℝ) < a := by linarith
  have hpb : (0:ℝ) < b := by linarith
  have hla := (log_div_log_mem_Ico_of_mem_primeBin hN ha).2
  have hlb := (log_div_log_mem_Ico_of_mem_primeBin hN hb).2
  have hden : 0 < 1-frac N a-frac N b := by unfold frac; linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < (a:ℝ)*b*b)
    (show (a:ℝ)*b*b ≤ N by exact_mod_cast h)
  rw [Real.log_mul (by positivity) hpb.ne',Real.log_mul hpa.ne' hpb.ne'] at hlog
  have hu : 0 ≤ 1-frac N a-2*frac N b := by
    unfold frac
    field_simp
    linarith
  have hr : ramp (frac N a) (frac N b) = 1/(1-frac N a-frac N b) := by
    unfold ramp
    rw [min_eq_left (le_max_of_le_right (by linarith))]
  have hpa' : 0 < (a:ℝ)-1 := by linarith
  have hpb' : 0 < (b:ℝ)-1 := by linarith
  have hid : (1-frac N a-frac N b)*Real.log N = Real.log N - Real.log (a*b : ℕ) := by
    unfold frac
    rw [Nat.cast_mul,Real.log_mul hpa.ne' hpb.ne']
    field_simp
    ring
  rw [← hid,Nat.cast_mul] at hp
  have hprod : ((a:ℝ)-1)*(b-1:ℝ) ≤ (a:ℝ)*b := by gcongr <;> linarith
  have hle := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod
    (Nat.cast_nonneg (α := ℝ) (lastPrimes N T (a*b)).card)) (mul_pos hden hl).le).trans hp
  unfold wt
  rw [hr]
  field_simp
  linarith only [hle]

lemma all_charges : ∀ᶠ N : ℕ in atTop, ∀ T, eligible N T → 20 ≤ T →
    ∀ a ∈ outerBand N, ∀ b ∈ middle N,
      ((piece N T a b).card:ℝ) ≤ wt N a b * (10003/10000 * (lengthI T : ℝ) / Real.log N) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [slices,hg.eventually_ge_atTop 32,eventually_ge_atTop 2] with N hs h32 hN
  intro T hT ht a ha b hb
  have hab : a ≤ b := by
    exact ((mem_Ico.mp (mem_filter.mp ha).1).2.trans_le (mem_Ico.mp (mem_filter.mp hb).1).1).le
  have hb32 : 32 ≤ b := by
    exact_mod_cast (show (32:ℝ) ≤ b from le_trans h32 (mem_primeBin_iff.mp hb).2.1)
  unfold piece
  split_ifs with h
  · apply charge hN ha hb h
    apply hs T (a*b) hT ht (Nat.mul_pos (mem_primeBin_iff.mp ha).1.pos (mem_primeBin_iff.mp hb).1.pos)
    · rw [mul_comm]; exact (Nat.mul_le_mul_left _ hb32).trans h
    · calc
        _ = a*b * (a*b)^2 := by ring
        _ ≤ b*b * (a*b)^2 := by gcongr
        _ = (a*b*b)^2 := by ring
        _ ≤ _ := by gcongr
  · rw [card_empty,Nat.cast_zero]
    have hla := (log_div_log_mem_Ico_of_mem_primeBin hN ha).2
    have hlb := (log_div_log_mem_Ico_of_mem_primeBin hN hb).2
    have hden : 0 < 1-frac N a-frac N b := by unfold frac; linarith
    have ha1 : (1:ℝ) < a := by exact_mod_cast (mem_primeBin_iff.mp ha).1.one_lt
    have hb1 : (1:ℝ) < b := by exact_mod_cast (mem_primeBin_iff.mp hb).1.one_lt
    have hpa' : 0 < (a:ℝ)-1 := by linarith
    have hpb' : 0 < (b:ℝ)-1 := by linarith
    have hl := Real.log_natCast_nonneg N
    unfold wt ramp
    positivity
end
end OriginSieve
