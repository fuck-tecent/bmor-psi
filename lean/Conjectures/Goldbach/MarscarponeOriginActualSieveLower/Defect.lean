import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.Characters
import Conjectures.Goldbach.MarscarponeOriginActualSieveLower.BaseScale

namespace OriginSieve
open Finset Filter SieveDirect
open scoped Classical
noncomputable section
lemma all_divcount (N T d : ℕ) (hd : 0 < d) :
    ((((win T).image (fun p => N-p)).filter (fun n => d ∣ n)).card : ℝ) ≤ 2*T/(d : ℝ) + 2 := by
  let A := N-2*T
  let S := ((win T).image (fun p => N-p)).filter (fun n => d ∣ n)
  have hcard : S.card ≤ (Icc (A/d) (N/d)).card := by
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hn).1
      have := mem_Ioc.mp hp
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (by dsimp [A]; omega), Nat.div_le_div_right (by omega)⟩
    · intro n hn k hk h
      change n/d = k/d at h
      exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
        ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hk).2))
  have hle : A/d ≤ N/d := Nat.div_le_div_right (Nat.sub_le ..)
  rw [Nat.card_Icc] at hcard
  have hmul := Nat.mul_le_mul_left d (show S.card + A/d ≤ N/d + 1 by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
  have hfin : S.card*d ≤ 2*T+2*d := by
    have := Nat.mod_add_div A d
    have hm := Nat.mod_lt A hd
    have hu := Nat.mul_div_le N d
    rw [Nat.mul_comm S.card]
    dsimp [A] at *
    omega
  change (S.card : ℝ) ≤ _
  have hcast : (S.card : ℝ)*d ≤ 2*T+2*(d : ℝ) := by exact_mod_cast hfin
  rw [div_add' _ _ _ (by positivity : (d : ℝ) ≠ 0), le_div_iff₀ (by positivity)]
  linarith

lemma large_factor {N n r : ℕ} (h : triples N n) (hr : r.Prime) (hd : r ∣ n) :
    z N ≤ r := by
  obtain ⟨a,b,c,ha,hb,hc,hz,hay,hy,hbc,rfl⟩ := h
  rcases hr.dvd_mul.mp hd with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq hr ha).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hr hb).mp h]; omega
  · rw [(Nat.prime_dvd_prime_iff_eq hr hc).mp h]; omega

lemma defect_bound {N T q : ℕ} (hn : 2*T ≤ N) (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N) :
    ((bad N T q).card : ℝ) ≤ 2*Real.log N * (2*T/((N : ℝ)^αg) + 2) := by
  let A := q.primeFactors.filter fun r => z N ≤ r
  let M := fun r : ℕ => ((win T).image (fun p => N-p)).filter fun n => r ∣ n
  have hcard : (bad N T q).card ≤ (A.biUnion M).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hp,hnc⟩ := mem_filter.mp hp
      obtain ⟨hw,htr⟩ := mem_filter.mp hp
      obtain ⟨r,hr,hd,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr.mem_primeFactors hq' (by omega),
        large_factor htr hr hd⟩,mem_filter.mpr ⟨mem_image.mpr ⟨p,hw,rfl⟩,hd⟩⟩
    · intro p hp u hu h
      have hh := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have hh' := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1
      change N-p = N-u at h
      omega
  have hc : (A.card : ℝ) ≤ 2*Real.log N := by
    have h1 : (q.primeFactors.card : ℝ) ≤ 2*Real.log N := by
      by_cases h : q = 1
      · simp [h, Real.log_natCast_nonneg N]
      have hq2 : 2 ≤ q := by omega
      refine (Nat.cast_le.mpr (primeFactors_card_le_log2 hq2)).trans ?_
      refine (nat_log2_le_real_log_div hq2).trans ?_
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hh := Real.log_le_log (by positivity : (0:ℝ) < q) (Nat.cast_le.mpr hqN)
      nlinarith [Real.log_two_gt_d9,Real.log_natCast_nonneg N]
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans h1
  calc
    _ ≤ ((∑ r ∈ A, (M r).card : ℕ) : ℝ) := Nat.cast_le.mpr (hcard.trans card_biUnion_le)
    _ ≤ ∑ _r ∈ A, (2*(T:ℝ)/((N:ℝ)^αg) + 2) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun r hr => ?_
      have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
      refine (all_divcount N T r hp.pos).trans ?_
      have h := (Nat.le_ceil ((N:ℝ)^αg)).trans (Nat.cast_le.mpr (mem_filter.mp hr).2)
      gcongr
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
end
end OriginSieve
