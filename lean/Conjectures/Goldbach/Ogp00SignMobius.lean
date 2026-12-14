import Mathlib
import Main
import Conjectures.Goldbach.Ogp00Additive

-- The square divisor sum detects squarefree numbers; the reciprocal square tail telescopes.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

def mu (n : ℕ) : ℝ := (moebius n : ℤ)
def sf (n : ℕ) : ℝ := by classical exact if Squarefree n then 1 else 0
def W (n : ℕ) : ℝ := 1 / (n:ℝ)^2
def tail (K n : ℕ) : ℝ := if K < n then W n else 0
def term (d n : ℕ) : ℝ := if d^2 ∣ n then mu d else 0
def D (K n : ℕ) : ℝ := ∑ d ∈ Icc 1 K, term d n

theorem mu_bound (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n:=n))

theorem sf_bound (n : ℕ) : |sf n| ≤ 1 := by
  classical
  unfold sf
  split <;> simp

theorem term_bound (d n : ℕ) : |term d n| ≤ (if d^2 ∣ n then 1 else (0 : ℝ)) := by
  unfold term
  split
  · exact mu_bound d
  · simp

theorem D_bound (K n : ℕ) : |D K n| ≤ K := by
  unfold D
  calc
    _ ≤ ∑ d ∈ Icc 1 K, |term d n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Icc 1 K, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      refine (term_bound d n).trans ?_
      split <;> simp
    _ = _ := by simp [Nat.card_Icc]

theorem D_full (n M : ℕ) (hn : 0 < n) (hm : n ≤ M) : D M n = sf n := by
  classical
  obtain ⟨a,b,ha,hb,hba,hsa⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hbn : b^2 ∣ n := ⟨a,hba.symm⟩
  have hbm := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) b).trans ((Nat.le_of_dvd hn hbn).trans hm)
  have hiff (d : ℕ) (hd : 0 < d) : d^2 ∣ n ↔ d ∣ b := by
    refine ⟨?_, fun h => dvd_trans (pow_dvd_pow_of_dvd h 2) hbn⟩
    intro hh
    rw [← Nat.factorization_le_iff_dvd hd.ne' hb.ne']
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd.ne') hn.ne', ← hba,
      Nat.factorization_mul (pow_ne_zero _ hb.ne') ha.ne', Nat.factorization_pow,
      Nat.factorization_pow] at hh
    intro p
    have h1 := hh p
    have h2 := hsa.natFactorization_le_one p
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h1
    omega
  have hf : ((Icc 1 M).filter fun d => d^2 ∣ n) = b.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,he⟩
      exact ⟨(hiff d hd).mp he,hb.ne'⟩
    · rintro ⟨hd,_⟩
      have hd' := Nat.pos_of_dvd_of_pos hd hb
      exact ⟨⟨hd', (Nat.le_of_dvd hb hd).trans hbm⟩,(hiff d hd').mpr hd⟩
  have he : Squarefree n ↔ b = 1 := by
    constructor
    · intro hs
      apply Nat.isUnit_iff.mp
      apply hs b
      simpa [sq] using hbn
    · intro h
      simpa [← hba, h] using hsa
  unfold D term
  rw [← sum_filter, hf]
  have hz : ∑ i ∈ b.divisors, moebius i = if b=1 then 1 else (0 : ℤ) := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  unfold mu sf
  rw [← Int.cast_sum,hz]
  simp [he]

theorem W_nonneg (n : ℕ) : 0 ≤ W n := by unfold W; positivity
theorem tail_nonneg (K n : ℕ) : 0 ≤ tail K n := by
  unfold tail
  split
  · exact W_nonneg n
  · exact le_rfl

theorem W_interval {K : ℕ} (hk : 0 < K) (M : ℕ) :
    (∑ d ∈ Icc (K+1) M, W d) ≤ 1 / (K:ℝ) := by
  by_cases h : K+1 ≤ M
  · let f := fun i : ℕ => -(1 / ((i-1:ℕ):ℝ))
    calc
      _ ≤ ∑ d ∈ Icc (K+1) M, (f (d+1) - f d) := by
        apply sum_le_sum
        intro d hd
        have h1 : 1 < d := by have := (mem_Icc.mp hd).1; omega
        have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hd1 : (0:ℝ) < (d:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast h1)
        simp only [f, Nat.add_sub_cancel, Nat.cast_sub h1.le, Nat.cast_one, W]
        field_simp
        nlinarith
      _ = 1/(K:ℝ) - 1/(M:ℝ) := by
        rw [sum_Icc_sub h f]
        simp only [f,Nat.add_sub_cancel]
        ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    positivity

theorem tail_finite {K : ℕ} (hk : 0 < K) (s : Finset ℕ) :
    ∑ n ∈ s, tail K n ≤ 1/(K:ℝ) := by
  unfold tail
  rw [← sum_filter]
  refine le_trans ?_ (W_interval hk (s.sup id))
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hs,hl⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hl,Finset.le_sup (f:=id) hs⟩
  · exact fun n _ _ => W_nonneg n

theorem W_finite (s : Finset ℕ) : ∑ n ∈ s, W n ≤ 2 := by
  calc
    _ ≤ ∑ n ∈ s, (tail 1 n + if n=1 then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro n _
      by_cases hn : 1 < n
      · simp [tail,hn,show n ≠ 1 by omega]
      interval_cases n <;> norm_num [tail,W]
    _ ≤ 2 := by
      rw [sum_add_distrib]
      have h := tail_finite (by decide : 0 < (1:ℕ)) s
      by_cases hs : 1 ∈ s <;> simp [hs] at * <;> linarith

theorem tail_sum {K : ℕ} (hk : 0 < K) : Summable (tail K) :=
  summable_of_sum_le (fun n => tail_nonneg K n) (tail_finite hk)
theorem W_sum : Summable W := summable_of_sum_le W_nonneg W_finite

end
end OSM26

-- Count only positive multiples. Truncate the two squarefree indicators at R and R squared.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

theorem abs_err (K M n : ℕ) (hn : 0 < n) (hm : n ≤ M) :
    |sf n - D K n| ≤ ∑ d ∈ Icc (K+1) (max K M), if d^2 ∣ n then (1:ℝ) else 0 := by
  have h := sum_sdiff (s₁ := Icc 1 K) (s₂ := Icc 1 (max K M)) (f := fun d => term d n)
    (Icc_subset_Icc le_rfl (le_max_left _ _))
  have heq : Icc 1 (max K M) \ Icc 1 K = Icc (K+1) (max K M) := by
    ext d
    simp only [mem_sdiff,mem_Icc]
    omega
  rw [heq] at h
  rw [← D_full n (max K M) hn (by omega), D, D, ← h, add_sub_cancel_right]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => term_bound d n)

theorem count_sq (S : Finset ℕ) (M j d : ℕ) (hd : 0 < d)
    (hm : ∀ n ∈ S, 0 < n+j ∧ n+j ≤ M) :
    (∑ n ∈ S, if d^2 ∣ n+j then (1:ℝ) else 0) ≤ (M:ℝ) * W d := by
  let V := S.filter (fun n => d^2 ∣ n+j)
  have hcard : V.card ≤ M / (d^2) := by
    rw [← Nat.card_multiples']
    apply card_le_card_of_injOn (fun n => n+j)
    · intro n hn
      obtain ⟨hn,hdn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hm n hn).2), (hm n hn).1.ne', hdn⟩
    · intro n _ m _ he
      exact Nat.add_right_cancel he
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold W
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^2)]
  exact_mod_cast Nat.mul_le_of_le_div _ _ _ hcard

theorem total_err (S : Finset ℕ) (K M j : ℕ) (hk : 0 < K)
    (hm : ∀ n ∈ S, 0 < n+j ∧ n+j ≤ M) :
    (∑ n ∈ S, |sf (n+j) - D K (n+j)|) ≤ (M:ℝ) / K := by
  calc
    _ ≤ ∑ n ∈ S, ∑ d ∈ Icc (K+1) (max K M), if d^2 ∣ n+j then (1:ℝ) else 0 :=
      sum_le_sum fun n hn => abs_err K M _ (hm n hn).1 (hm n hn).2
    _ = ∑ d ∈ Icc (K+1) (max K M), ∑ n ∈ S, if d^2 ∣ n+j then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ d ∈ Icc (K+1) (max K M), (M:ℝ) * W d := by
      refine sum_le_sum fun d hd => count_sq S M j d ?_ hm
      exact (Nat.succ_pos _).trans_le (mem_Icc.mp hd).1
    _ ≤ _ := by
      rw [← mul_sum]
      simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left
        (W_interval hk (max K M)) (Nat.cast_nonneg (α := ℝ) M)

theorem square_err (S : Finset ℕ) (R M h : ℕ) (hr : 0 < R)
    (hm : ∀ n ∈ S, 0 < n ∧ n+h ≤ M) :
    |(∑ n ∈ S, sf n * sf (n+h)) - (∑ n ∈ S, D R n * D (R^2) (n+h))| ≤
      2*(M:ℝ) / R := by
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have h1 : (∑ n ∈ S, |sf n - D R n|) ≤ (M:ℝ) / R := by
    simpa using total_err S R M 0 hr (by intro n hn; have := hm n hn; omega)
  have h2 := total_err S (R^2) M h (pow_pos hr 2) (by intro n hn; have := hm n hn; omega)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, (|sf n - D R n| + (R:ℝ) * |sf (n+h) - D (R^2) (n+h)|) := by
      apply sum_le_sum
      intro n _
      rw [show sf n * sf (n+h) - D R n * D (R^2) (n+h) =
          (sf n-D R n)*sf (n+h) + D R n*(sf (n+h)-D (R^2) (n+h)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (sf_bound _))
        (mul_le_mul_of_nonneg_right (D_bound _ _) (abs_nonneg _))
    _ ≤ (M:ℝ)/R + (R:ℝ)*((M:ℝ)/((R^2:ℕ):ℝ)) := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hr'.le)
    _ = _ := by push_cast; field_simp; ring

end
end OSM26

-- Control the complement of a finite rectangle by two summable strips.
open Finset
namespace OSM26
noncomputable section

def box (R : ℕ) := (Icc 1 R) ×ˢ (Icc 1 (R^2))

theorem box_tail (R : ℕ) (hR : 0 < R) (f : ℕ × ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ p : ℕ × ℕ, |f p| ≤ C * (W p.1 * W p.2)) :
    |(∑' p, f p) - ∑ p ∈ box R, f p| ≤ 4*C/R := by
  let g := fun p => if p ∈ box R then f p else 0
  let v := fun p : ℕ × ℕ => C * (tail R p.1 * W p.2 + W p.1 * tail R p.2)
  have hw : 0 ≤ W := W_nonneg
  have ht : 0 ≤ tail R := tail_nonneg R
  have htw := (tail_sum hR).mul_of_nonneg W_sum ht hw
  have hwt := W_sum.mul_of_nonneg (tail_sum hR) hw ht
  have hsv : Summable v := (htw.add hwt).mul_left C
  have hsg : Summable g := summable_of_ne_finset_zero (s:=box R) (by
    intro p hp
    simp [g,hp])
  have hsf : Summable f := (W_sum.mul_of_nonneg W_sum hw hw).mul_left C |>.of_norm_bounded
    (fun p => by rw [Real.norm_eq_abs]; exact hf p)
  have hbound (p : ℕ × ℕ) : ‖f p - g p‖ ≤ v p := by
    have h1 := W_nonneg p.1
    have h2 := W_nonneg p.2
    have t1 := tail_nonneg R p.1
    have t2 := tail_nonneg R p.2
    by_cases hp : p ∈ box R
    · simp only [g,ite_eq_left hp,sub_self,norm_zero,v]
      positivity
    simp only [g,ite_eq_right hp,sub_zero,Real.norm_eq_abs,v]
    refine (hf p).trans (mul_le_mul_of_nonneg_left ?_ hC)
    simp only [box,mem_product,mem_Icc] at hp
    have hRR : R ≤ R^2 := Nat.le_self_pow (by decide) _
    by_cases h3 : R < p.1
    · have h5 : tail R p.1 = W p.1 := ite_eq_left h3
      rw [h5]
      exact le_add_of_nonneg_right (mul_nonneg h1 t2)
    by_cases h4 : R < p.2
    · have h5 : tail R p.2 = W p.2 := ite_eq_left h4
      rw [h5]
      exact le_add_of_nonneg_left (mul_nonneg t1 h2)
    have hz : p.1 = 0 ∨ p.2 = 0 := by omega
    rcases hz with hz|hz <;> simp [hz, W,tail] <;> positivity
  have hb : (∑' p, v p) ≤ 4*C/R := by
    have hwt' : (∑' n, W n) ≤ 2 := W_sum.tsum_le_of_sum_le W_finite
    have htt : (∑' n, tail R n) ≤ 1/(R:ℝ) := (tail_sum hR).tsum_le_of_sum_le (tail_finite hR)
    have h0 : 0 ≤ ∑' n, W n := tsum_nonneg W_nonneg
    have ht0 : 0 ≤ ∑' n, tail R n := tsum_nonneg (tail_nonneg R)
    unfold v
    rw [tsum_mul_left, htw.tsum_add hwt, ← (tail_sum hR).tsum_mul_tsum W_sum htw,
      ← W_sum.tsum_mul_tsum (tail_sum hR) hwt]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul htt hwt' h0 (by positivity)) (mul_le_mul hwt' htt ht0 (by norm_num))) hC).trans ?_
    exact le_of_eq (by ring)
  have hg : ∑' p, g p = ∑ p ∈ box R, f p := by
    rw [tsum_eq_sum (s:=box R) (fun p hp => by simp [g,hp])]
    exact sum_congr rfl fun p hp => ite_eq_left hp
  rw [← hg, ← hsf.tsum_sub hsg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (hsf.sub hsg).norm).trans
    ((hsf.sub hsg).norm.tsum_le_tsum hbound hsv |>.trans hb)

end
end OSM26

-- Compatibility provides a residue representative and forces the common square divisor to divide h.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

def Q (l d e : ℕ) := Nat.lcm l (Nat.lcm (d^2) (e^2))
def fits (h l : ℕ) (b : ℤ) (d e : ℕ) : Prop :=
  ∃ r : ℤ, Int.ModEq (l:ℤ) r b ∧ (d:ℤ)^2 ∣ r ∧ (e:ℤ)^2 ∣ r+h
def coef (h l : ℕ) (b : ℤ) (p : ℕ × ℕ) : ℝ := by
  classical
  exact if 0 < p.1 ∧ 0 < p.2 ∧ fits h l b p.1 p.2 then
    mu p.1 * mu p.2 * l / Q l p.1 p.2 else 0

theorem Qpos {l d e : ℕ} (hl : 0 < l) (hd : 0 < d) (he : 0 < e) :
    0 < Q l d e := Nat.lcm_pos hl (Nat.lcm_pos (pow_pos hd 2) (pow_pos he 2))

theorem Qle {l d e : ℕ} (hl : 0 < l) (hd : 0 < d) (he : 0 < e) :
    Q l d e ≤ l * (d^2 * e^2) :=
  (Nat.lcm_le_mul hl (Nat.lcm_pos (pow_pos hd 2) (pow_pos he 2))).trans
    (Nat.mul_le_mul_left l (Nat.lcm_le_mul (pow_pos hd 2) (pow_pos he 2)))

theorem Qlarge {h l d e : ℕ} {b : ℤ} (hh : 0 < h) (hl : 0 < l) (hd : 0 < d)
    (he : 0 < e) (hf : fits h l b d e) : d^2 * e^2 ≤ h * Q l d e := by
  obtain ⟨r,_,hrd,hre⟩ := hf
  let g := Nat.gcd (d^2) (e^2)
  have hgr : (g:ℤ) ∣ r :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (by push_cast; exact hrd)
  have hgs : (g:ℤ) ∣ r+h :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (by push_cast; exact hre)
  have hgh : g ∣ h := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hgs hgr)
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hh hgh)
    (Nat.le_of_dvd (Qpos hl hd he) (Nat.dvd_lcm_right _ _))

theorem coef_bound {h l : ℕ} (b : ℤ) (hh : 0 < h) (hl : 0 < l) (p : ℕ × ℕ) :
    |coef h l b p| ≤ (l:ℝ)*h * (W p.1 * W p.2) := by
  classical
  rcases p with ⟨d,e⟩
  simp only [coef,W]
  split
  · next hf =>
      obtain ⟨hd,he,hf⟩ := hf
      have hq : (0:ℝ) < Q l d e := by exact_mod_cast Qpos hl hd he
      have hb : (d:ℝ)^2 * (e:ℝ)^2 ≤ (h:ℝ) * Q l d e := by
        exact_mod_cast Qlarge hh hl hd he hf
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
      have hm : |mu d| * |mu e| ≤ 1 := mul_le_one₀ (mu_bound d) (abs_nonneg _) (mu_bound e)
      refine le_trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) l) hm) hq.le) ?_
      have hd' : (0:ℝ) < d := by exact_mod_cast hd
      have he' : (0:ℝ) < e := by exact_mod_cast he
      have hl' : (0:ℝ) < l := by exact_mod_cast hl
      field_simp
      nlinarith only [hb]
  · rw [abs_zero]
    positivity

theorem modQ_iff {h l d e : ℕ} {b r : ℤ} (hr : Int.ModEq (l:ℤ) r b)
    (hd : (d:ℤ)^2 ∣ r) (he : (e:ℤ)^2 ∣ r+h) (n : ℕ) :
    Int.ModEq (Q l d e : ℤ) n r ↔ Int.ModEq (l:ℤ) n b ∧ d^2 ∣ n ∧ e^2 ∣ n+h := by
  have h1 : (d:ℤ)^2 ∣ r - n ↔ d^2 ∣ n := by
    rw [dvd_sub_right hd, ← Int.natCast_dvd_natCast, Nat.cast_pow]
  have h2 : (e:ℤ)^2 ∣ r - n ↔ e^2 ∣ n+h := by
    rw [show r-(n:ℤ) = (r+h) - ((n+h:ℕ):ℤ) by push_cast; ring, dvd_sub_right he,
      ← Int.natCast_dvd_natCast, Nat.cast_pow]
  have h3 : (l:ℤ) ∣ r - n ↔ Int.ModEq (l:ℤ) n b :=
    Int.modEq_iff_dvd.symm.trans ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
  rw [Int.modEq_iff_dvd, ← h3, ← h1, ← h2]
  simp only [Q, ← Nat.cast_pow, Int.natCast_dvd, Nat.lcm_dvd_iff]

end
end OSM26

-- The sign is a parity class of the number of prime factors on the squarefree support.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

def om (n : ℕ) : ℤ := cardFactors n
def phase (h : ℕ) (i j : ℤ) (n : ℕ) :=
  Int.ModEq 2 (om n) i ∧ Int.ModEq 2 (om (n+h)) j
def phaseSet (U : Finset ℕ) (h l : ℕ) (b i j : ℤ) : Finset ℕ := by
  classical
  exact (U.filter fun n : ℕ => Int.ModEq (l:ℤ) n b).filter (phase h i j)
def cell (S : Finset ℕ) (h d e : ℕ) :=
  S.filter (fun n => d^2 ∣ n ∧ e^2 ∣ n+h)
def weight (S : Finset ℕ) (h : ℕ) (p : ℕ × ℕ) : ℝ :=
  mu p.1 * mu p.2 * (cell S h p.1 p.2).card

theorem chooseSign (v : ℤ) (hv : v^2 = 1) :
    ∃ i : ℤ, ∀ n : ℕ, moebius n = v ↔ Squarefree n ∧ Int.ModEq 2 (om n) i := by
  have he : v = 1 ∨ v = -1 := by
    have h1 : (v-1)*(v+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h|h <;> omega
  refine ⟨if v=1 then 0 else 1, ?_⟩
  intro n
  by_cases hn : Squarefree n
  · rw [moebius_apply_of_squarefree hn, and_iff_right hn]
    unfold om Int.ModEq
    rcases Nat.even_or_odd (cardFactors n) with h|h
    · rw [h.neg_one_pow]
      have ht := Nat.even_iff.mp h
      rcases he with rfl|rfl <;> norm_num <;> omega
    · rw [h.neg_one_pow]
      have ht := Nat.odd_iff.mp h
      rcases he with rfl|rfl <;> norm_num <;> omega
  · rw [moebius_eq_zero_of_not_squarefree hn]
    simp [hn,show (0:ℤ) ≠ v by omega]

theorem card_exact (U : Finset ℕ) (h l : ℕ) (b v w i j : ℤ)
    (hi : ∀ n : ℕ, moebius n = v ↔ Squarefree n ∧ Int.ModEq 2 (om n) i)
    (hj : ∀ n : ℕ, moebius n = w ↔ Squarefree n ∧ Int.ModEq 2 (om n) j) :
    ((((U.filter (fun n : ℕ => Int.ModEq (l:ℤ) n b)).filter
      (fun n => moebius n = v ∧ moebius (n+h) = w)).card : ℕ) : ℝ) =
    ∑ n ∈ phaseSet U h l b i j, sf n * sf (n+h) := by
  classical
  let S := U.filter (fun n : ℕ => Int.ModEq (l:ℤ) n b)
  have hcard : (S.filter (fun n => moebius n = v ∧ moebius (n+h) = w)) =
      (phaseSet U h l b i j).filter (fun n => Squarefree n ∧ Squarefree (n+h)) := by
    ext n
    simp only [S, phaseSet, phase, mem_filter, hi n, hj (n+h)]
    tauto
  change ((S.filter (fun n => moebius n = v ∧ moebius (n+h)=w)).card : ℝ) = _
  rw [hcard, ← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases h1 : Squarefree n <;> by_cases h2 : Squarefree (n+h) <;> simp [sf,h1,h2]

theorem sum_box (S : Finset ℕ) (R h : ℕ) :
    (∑ n ∈ S, D R n * D (R^2) (n+h)) = ∑ p ∈ box R, weight S h p := by
  have h1 (n : ℕ) : D R n * D (R^2) (n+h) =
      ∑ p ∈ box R, term p.1 n * term p.2 (n+h) := by
    rw [box, sum_product]
    simp only [D, sum_mul, mul_sum]
    exact sum_comm
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨d,e⟩ _
  have heq : (∑ n ∈ S, term d n * term e (n+h)) =
      ∑ _n ∈ cell S h d e, mu d * mu e := by
    rw [cell, sum_filter]
    apply sum_congr rfl
    intro n _
    unfold term
    split_ifs <;> simp_all
  rw [weight]
  dsimp only
  rw [heq,sum_const,nsmul_eq_mul,mul_comm]

end
end OSM26

-- On each compatible pair of square divisors the window becomes one progression.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

theorem cell_of_fits (U : Finset ℕ) (h l d e : ℕ) (b i j r : ℤ)
    (hr : Int.ModEq (l:ℤ) r b) (hd : (d:ℤ)^2 ∣ r) (he : (e:ℤ)^2 ∣ r+h) :
    cell (phaseSet U h l b i j) h d e = phaseSet U h (Q l d e) r i j := by
  classical
  ext n
  simp only [cell,phaseSet,mem_filter,modQ_iff hr hd he n]
  tauto

theorem cell_empty (U : Finset ℕ) (h l d e : ℕ) (b i j : ℤ)
    (hf : ¬ fits h l b d e) :
    cell (phaseSet U h l b i j) h d e = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  simp only [cell,phaseSet,mem_filter] at hn
  refine hf ⟨n,hn.1.1.2,?_,?_⟩
  · exact_mod_cast hn.2.1
  · exact_mod_cast hn.2.2

theorem cell_est (U : Finset ℕ) {h l d e : ℕ} (b i j : ℤ) {Y E : ℝ}
    (hl : 0 < l) (hd : 0 < d) (he : 0 < e) (hy : 0 < Y) (hE : 0 ≤ E)
    (hb : ∀ r : ℤ, |(Q l d e:ℝ) * (phaseSet U h (Q l d e) r i j).card / Y - 1/4| ≤ E) :
    |(l:ℝ) * weight (phaseSet U h l b i j) h (d,e) / Y - coef h l b (d,e) / 4| ≤ E := by
  classical
  by_cases hf : fits h l b d e
  · have hq : (0:ℝ) < Q l d e := by exact_mod_cast Qpos hl hd he
    have hq' : (l:ℝ) ≤ Q l d e := by
      exact_mod_cast Nat.le_of_dvd (Qpos hl hd he) (Nat.dvd_lcm_left _ _)
    have hm : |mu d * mu e * (l:ℝ) / Q l d e| ≤ 1 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),
        div_le_iff₀ hq,one_mul]
      exact (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) l)
        (mul_le_one₀ (mu_bound d) (abs_nonneg _) (mu_bound e))).trans hq'
    simp only [coef,weight,hd,he,hf,and_self,ite_true]
    obtain ⟨r,hr,hrd,hre⟩ := hf
    rw [cell_of_fits U h l d e b i j r hr hrd hre]
    let T := (phaseSet U h (Q l d e) r i j).card
    have hh : (l:ℝ) * (mu d * mu e * T) / Y - mu d * mu e * l / Q l d e / 4 =
        (mu d * mu e * l / Q l d e) * ((Q l d e:ℝ)*T/Y - 1/4) := by field_simp
    rw [hh, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (hb r)
  · simp [weight, cell_empty U h l d e b i j hf, coef, hf, hE]

theorem box_est (U : Finset ℕ) {h l R : ℕ} (b i j : ℤ) {Y E : ℝ}
    (hl : 0 < l) (hy : 0 < Y) (hE : 0 ≤ E)
    (hb : ∀ (m : ℕ) (r : ℤ), 1 ≤ m → m ≤ l*R^6 →
      |(m:ℝ) * (phaseSet U h m r i j).card / Y - 1/4| ≤ E) :
    |(l:ℝ) * (∑ p ∈ box R, weight (phaseSet U h l b i j) h p) / Y -
      (∑ p ∈ box R, coef h l b p) / 4| ≤ (R:ℝ)^3 * E := by
  rw [mul_sum, sum_div, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ box R, E := by
      apply sum_le_sum
      rintro ⟨d,e⟩ hp
      simp only [box,mem_product,mem_Icc] at hp
      refine cell_est U b i j hl hp.1.1 hp.2.1 hy hE fun r =>
        hb _ r (Qpos hl hp.1.1 hp.2.1) ?_
      refine (Qle hl hp.1.1 hp.2.1).trans (Nat.mul_le_mul_left _ ?_)
      calc
        _ ≤ R^2 * (R^2)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hp.1.2 _) (Nat.pow_le_pow_left hp.2.2 _)
        _ = R^6 := by ring
    _ = _ := by
      have hx : (box R).card = R^3 := by simp [box,Nat.card_Icc]; ring
      rw [sum_const,nsmul_eq_mul,hx,Nat.cast_pow]

end
end OSM26

-- Combine the counting error, progression error and the density tail.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

theorem analytic_est (U : Finset ℕ) {h l R M : ℕ} (b : ℤ) {Y E : ℝ}
    (hh : 0 < h) (hl : 0 < l) (hr : 0 < R) (hy : 0 < Y) (hE : 0 ≤ E)
    (hm : ∀ n ∈ U, 0 < n ∧ n+h ≤ M)
    (hb : ∀ (m : ℕ) (r i j : ℤ), 1 ≤ m → m ≤ l*R^6 →
      |(m:ℝ) * (phaseSet U h m r i j).card / Y - 1/4| ≤ E)
    (v w : ℤ) (hv : v^2 = 1) (hw : w^2 = 1) :
    let T := (U.filter (fun n : ℕ => Int.ModEq (l:ℤ) n b)).filter
      (fun n => moebius n = v ∧ moebius (n+h) = w)
    |(l:ℝ) * T.card / Y - (∑' p, coef h l b p) / 4| ≤
      (l:ℝ) * (2*(M:ℝ)/R) / Y + (R:ℝ)^3 * E + (l:ℝ)*h/R := by
  classical
  intro T
  obtain ⟨i,hi⟩ := chooseSign v hv
  obtain ⟨j,hj⟩ := chooseSign w hw
  let S := phaseSet U h l b i j
  let U₁ := ∑ p ∈ box R, weight S h p
  let U₂ := ∑ p ∈ box R, coef h l b p
  have hm' (n : ℕ) (hn : n ∈ S) : 0 < n ∧ n+h ≤ M := by
    exact hm n (mem_filter.mp (mem_filter.mp hn).1).1
  have h1 : |(l:ℝ)*T.card/Y - l*U₁/Y| ≤ (l:ℝ)*(2*(M:ℝ)/R)/Y := by
    have h3 := square_err S R M h hr hm'
    rw [sum_box] at h3
    have ht : (T.card:ℝ) = ∑ n ∈ S, sf n * sf (n+h) := card_exact U h l b v w i j hi hj
    rw [ht,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hy,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hy.le
  have h2 : |(l:ℝ)*U₁/Y - U₂/4| ≤ (R:ℝ)^3 * E :=
    box_est U b i j hl hy hE (fun m r => hb m r i j)
  have h3 : |U₂/4 - (∑' p, coef h l b p)/4| ≤ (l:ℝ)*h/R := by
    have hd := box_tail R hr (coef h l b) ((l:ℝ)*h) (by positivity) (coef_bound b hh hl)
    rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact (div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ)≤4)).trans (le_of_eq (by ring))
  exact (abs_sub_le _ (U₂ / 4) _).trans (add_le_add
    ((abs_sub_le _ ((l:ℝ)*U₁/Y) _).trans (add_le_add h1 h2)) h3)

end
end OSM26

-- Balance the three errors by choosing R at the cubic scale of the new logarithmic power.
open Finset ArithmeticFunction
namespace OSM26
noncomputable section

theorem scale_est {X Y L t c B : ℝ} {M R l h : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ L) (ht : 0 < t)
    (hc : 10*t ≤ c) (hB : 0 < B)
    (hm : (M:ℝ) ≤ 3*X) (hxy : X ≤ Y*L^t)
    (hl : (l:ℝ) ≤ L^t) (hh : (h:ℝ) ≤ L^t)
    (hr : 0 < R) (hrl : (L^t)^3 ≤ 2*(R:ℝ)) (hru : (R:ℝ) ≤ (L^t)^3) :
    (l:ℝ) * (2*(M:ℝ)/R) / Y + (R:ℝ)^3 * (B*L^(-c)) + (l:ℝ)*h/R ≤
      (B+14)*L^(-t) := by
  let x := L^t
  have hL0 : 0 < L := by linarith
  have hx : 0 < x := Real.rpow_pos_of_pos hL0 _
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hlx : (l:ℝ) ≤ x := hl
  have hhx : (h:ℝ) ≤ x := hh
  have hxR : x^3 ≤ 2*(R:ℝ) := hrl
  have hrx : (R:ℝ) ≤ x^3 := hru
  have hM : (M:ℝ) ≤ 3*(Y*x) := hm.trans (mul_le_mul_of_nonneg_left hxy (by norm_num))
  have hb1 : (l:ℝ)*(2*(M:ℝ)/R)/Y ≤ 12/x := by
    calc
      _ ≤ x*(2*(3*(Y*x))/R)/Y := by gcongr
      _ = 6*x^2/R := by field_simp; ring
      _ ≤ 12/x := by rw [div_le_div_iff₀ hr' hx]; nlinarith only [hxR]
  have hb2 : (l:ℝ)*h/R ≤ 2/x := by
    calc
      _ ≤ x*x/R := by gcongr
      _ ≤ 2/x := by rw [div_le_div_iff₀ hr' hx]; nlinarith only [hxR]
  have hx10 : x^10 ≤ L^c := by
    unfold x
    rw [← Real.rpow_mul_natCast hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
    linarith
  have hhR : (R:ℝ)^3*x ≤ L^c := by
    calc
      _ ≤ (x^3)^3*x := by gcongr
      _ = x^10 := by ring
      _ ≤ _ := hx10
  have hb3 : (R:ℝ)^3 * (B*L^(-c)) ≤ B/x := by
    rw [Real.rpow_neg hL0.le]
    calc
      _ = B*(R:ℝ)^3/L^c := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL0 _) hx, mul_assoc]
        exact mul_le_mul_of_nonneg_left hhR hB.le
  refine (add_le_add (add_le_add hb1 hb3) hb2).trans (le_of_eq ?_)
  rw [Real.rpow_neg hL0.le]
  change 12/x+B/x+2/x=(B+14)*x⁻¹
  ring

theorem modulus_bound {L t d : ℝ} {l R : ℕ} (hL : 1 ≤ L) (ht : 0 < t)
    (hd : 19*t ≤ d) (hl : (l:ℝ) ≤ L^t) (hr : (R:ℝ) ≤ (L^t)^3) :
    ((l * R^6 : ℕ):ℝ) ≤ L^d := by
  have hL0 : 0 < L := by linarith
  have hx := Real.rpow_pos_of_pos hL0 t
  push_cast
  calc
    _ ≤ L^t * ((L^t)^3)^6 := by gcongr
    _ = (L^t)^19 := by ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hL0.le]
      apply Real.rpow_le_rpow_of_exponent_le hL
      norm_num
      linarith

end
end OSM26

open OSM26
set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Ogp00SignMobius : (by
  classical
  exact
    let δ := fun (h l : ℕ) (b : ℤ) => ∑' d : ℕ × ℕ,
      if 0 < d.1 ∧ 0 < d.2 ∧ ∃ r : ℤ, Int.ModEq (l : ℤ) r b ∧ (d.1 : ℤ)^2 ∣ r ∧ (d.2 : ℤ)^2 ∣ r+h then
        (ArithmeticFunction.moebius d.1 : ℝ)*ArithmeticFunction.moebius d.2*l/Nat.lcm l (Nat.lcm (d.1^2) (d.2^2)) else (0 : ℝ)
    ∃ a d u c B N : ℝ, 0 < a ∧ 0 < d ∧ 0 < u ∧ 0 < c ∧ 0 < B ∧ ∀ X : ℝ, N ≤ X →
    let L := Real.log X
    ∀ (h l : ℕ) (b : ℤ), 1 ≤ h → (h : ℝ) ≤ L^a → 1 ≤ l → (l : ℝ) ≤ L^d →
    ∀ A Y : ℝ, ((A = 1 ∧ Y = X) ∨ (A = X ∧ X*L^(-u) ≤ Y ∧ Y ≤ X)) →
    let S := (Finset.Icc ⌈A⌉₊ ⌊if A = 1 then X else X+Y⌋₊).filter (fun n : ℕ => Int.ModEq (l : ℤ) n b)
    let F := fun n : ℕ => (ArithmeticFunction.moebius n : ℤ)
    ∀ v w : ℤ, v^2 = 1 → w^2 = 1 →
    let T := S.filter (fun n => F n = v ∧ F (n+h) = w)
    |(l : ℝ)*T.card/Y - δ h l b/4| ≤ B*L^(-c)) := by
  classical
  intro δ
  obtain ⟨a,d,u,c,B,N,ha,hd,hu,hc,hB,H⟩ := Conjectures.Goldbach.Ogp00Additive 2 2 1 1 0 (by decide) (by decide) (by decide) (by decide)
  let t := min 1 (min a (min (d/19) (min u (c/10))))
  have ht : 0 < t := by unfold t; positivity
  have hb : t ≤ 1 ∧ t ≤ a ∧ t ≤ d/19 ∧ t ≤ u ∧ t ≤ c/10 := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨ht1,hta,htd,htu,htc⟩ := hb
  refine ⟨t,t,t,t,B+14,max N (Real.exp 1),ht,ht,ht,ht,by positivity,?_⟩
  intro X hX L h l b hh hha hl hld A Y hI S F v w hv hw T
  have hx := (le_max_right N (Real.exp 1)).trans hX
  have hx0 := (Real.exp_pos _).trans_le hx
  have hL : 1 ≤ L := by
    unfold L
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hY : 0 < Y ∧ Y ≤ X ∧ X ≤ Y*L^t := by
    rcases hI with ⟨_,hY⟩|⟨_,hY1,hY2⟩
    · rw [hY]
      exact ⟨hx0,le_rfl,le_mul_of_one_le_right hx0.le (Real.one_le_rpow hL ht.le)⟩
    · have hy : 0 < X*L^(-t) := mul_pos hx0 (Real.rpow_pos_of_pos hL0 _)
      refine ⟨hy.trans_le hY1,hY2,(div_le_iff₀ (Real.rpow_pos_of_pos hL0 t)).mp ?_⟩
      simpa only [Real.rpow_neg hL0.le, div_eq_mul_inv] using hY1
  have hI' : (A=1 ∧ Y=X) ∨ (A=X ∧ X*L^(-u) ≤ Y ∧ Y ≤ X) := by
    rcases hI with hI|⟨hA,hY1,hY2⟩
    · exact Or.inl hI
    · exact Or.inr ⟨hA,(mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg htu)) hx0.le).trans hY1,hY2⟩
  let U := Finset.Icc ⌈A⌉₊ ⌊if A = 1 then X else X+Y⌋₊
  let M := ⌊3*X⌋₊
  let R := ⌊(L^t)^3⌋₊
  have hR : 0 < R := Nat.floor_pos.mpr (one_le_pow₀ (Real.one_le_rpow hL ht.le))
  have hru : (R:ℝ) ≤ (L^t)^3 := Nat.floor_le (by positivity)
  have hrl : (L^t)^3 ≤ 2*(R:ℝ) := by
    have h1 : (1:ℝ) ≤ R := by exact_mod_cast hR
    have h2 : (L^t)^3 < (R:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hhm : (h:ℝ) ≤ X := hha.trans <| calc
    _ ≤ L^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL ht1
    _ = L := Real.rpow_one _
    _ ≤ X := Real.log_le_self hx0.le
  have hm (n : ℕ) (hn : n ∈ U) : 0 < n ∧ n+h ≤ M := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
    have hA0 : 0 < A := by rcases hI with h|h <;> rw [h.1] <;> linarith
    have hhi' : (n:ℝ) ≤ if A = 1 then X else X+Y :=
      (Nat.le_floor_iff (by split <;> linarith [hY.1])).mp hhi
    refine ⟨(Nat.ceil_pos.mpr hA0).trans_le hlo, Nat.le_floor ?_⟩
    push_cast
    split at hhi' <;> linarith [hY.2.1]
  have hOm : (∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y → om (x*y) = om x + om y) ∧
      ∀ p : ℕ, Nat.Prime p → (0:ℝ) < p → Int.ModEq (2:ℤ) (om p) 1 := by
    constructor
    · intro x y hx hy _
      simp only [om, ArithmeticFunction.cardFactors_mul hx.ne' hy.ne', Nat.cast_add]
    · intro p hp _
      simp [om,ArithmeticFunction.cardFactors_apply_prime hp]
  have hbase (m : ℕ) (r i j : ℤ) (hm1 : 1 ≤ m) (hm2 : m ≤ l*R^6) :
      |(m:ℝ) * (phaseSet U h m r i j).card / Y - 1 / 4| ≤ B*L^(-c) := by
    have hmd := (Nat.cast_le.mpr hm2 : (m:ℝ) ≤ ((l*R^6:ℕ):ℝ)).trans
      (modulus_bound hL ht (by linarith only [htd] : 19*t ≤ d) hld hru)
    have h1 := H X ((le_max_left _ _).trans hX) h m r hh
      (hha.trans (Real.rpow_le_rpow_of_exponent_le hL hta)) hm1 hmd A Y hI' om om i j hOm hOm
    have he : phaseSet U h m r i j =
        (U.filter (fun n : ℕ => Int.ModEq (m:ℤ) n r)).filter
          (fun n => Int.ModEq ((2:ℕ):ℤ) (om n) i ∧ Int.ModEq ((2:ℕ):ℤ) (om (n+h)) j) := by
      ext n
      simp [phaseSet,phase]
    rw [he]
    simpa only [Nat.cast_ofNat,show (2:ℝ)*2 = 4 by norm_num] using h1
  exact (analytic_est U b hh hl hR hY.1 (show 0 ≤ B*L^(-c) by positivity)
    hm hbase v w hv hw).trans
    (scale_est hx0 hY.1 hL ht (by linarith only [htc] : 10*t ≤ c) hB
      (Nat.floor_le (by positivity)) hY.2.2 hld hha hR hrl hru)

