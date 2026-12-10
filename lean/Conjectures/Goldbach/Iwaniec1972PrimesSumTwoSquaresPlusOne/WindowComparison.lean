import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.RowBounds
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.PrimeKernel

open Finset Real MeasureTheory
namespace IwaniecShift

theorem live_prime_size {d : ℕ} {y : ℝ} {p : ℕ} {b : Bool} (hp : 2 ≤ p)
    (h : 0 < terminalRow d b (y/p) p) : y ≤ (p:ℝ)^(d+3) := by
  by_contra! hn
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hh : (p:ℝ)^((d+1)+1) < y/p := (lt_div_iff₀ hp0).mpr (by simpa only [pow_succ _ (d+2)] using hn)
  have hT := terminal_support (d+1) p b hh
  unfold terminalRow at h
  rw [hT] at h
  linarith only [h,terminal_nonneg d b (y/p) p]

theorem prime_window_scaled : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset ℕ) (m n : ℕ) (L K : ℝ) (g : ℝ → ℝ),
    2 ≤ m → m ≤ n → S ⊆ Ioc m n → (∀ p ∈ S, p.Prime ∧ p % 4 = 3) →
    1+log n ≤ L → L ≤ K*log m →
    Continuous g → Antitone g → (∀ v, 0 ≤ g v) →
    let W (p : ℕ) := g (sieveCoordinate L p)/sqrt (L-log p)
    (∑ p ∈ S, W p / ((p:ℝ)-1))*sqrt L ≤
      (∫ v in sieveCoordinate L n..sieveCoordinate L m, g v/sqrt (1+v^2)) +
      (C*K*g 0)/sqrt L := by
  obtain ⟨C,hC,H⟩ := prime_kernel_upper
  refine ⟨C,hC,?_⟩
  intro S m n L K g hm hmn hS hpr hgap hK hc hanti hpos
  have hml := log_pos (show (1:ℝ)< m by exact_mod_cast (show 1< m by omega))
  have hmn' := log_le_log (by exact_mod_cast (show 0< m by omega) : 0<(m:ℝ)) (show (m:ℝ)≤n by exact_mod_cast hmn)
  have hL : 0<L := by linarith
  have hs := sqrt_pos.mpr hL
  let W (p : ℕ) := g (sieveCoordinate L p)/sqrt (L-log p)
  have h0 (p : ℕ) : 0 ≤ W p := div_nonneg (hpos _) (sqrt_nonneg _)
  have hQ := H m n L g hm hmn (by linarith) hc.continuousOn (hanti.antitoneOn _) (fun v _ => hpos v)
  have hsum : (∑ p ∈ S, W p/((p:ℝ)-1)) ≤ ∑ p ∈ Ioc m n, primeDensity p*W p := by
    calc
      _ = ∑ p ∈ S, primeDensity p*W p := sum_congr rfl (fun p hp => by
        simp [primeDensity,hpr p hp,div_eq_mul_inv,mul_comm])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => by
        apply mul_nonneg _ (h0 _)
        unfold primeDensity; split_ifs with h
        · have h1 : (1:ℝ)<p := by exact_mod_cast h.1.one_lt
          positivity
        · rfl)
  have hW : W n ≤ g 0 := by
    apply (div_le_self (hpos _) (Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2 ≤ L-log n))).trans
    exact hanti (sqrt_nonneg _)
  have herr : C/log m ≤ (C*K)/L := by
    apply (div_le_div_iff₀ hml hL).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hK hC.le]
  have herr' : (C/log m)*W n ≤ (C*K/L)*g 0 :=
    mul_le_mul herr hW (h0 n) ((div_nonneg hC.le hml.le).trans herr)
  have he := mul_le_mul_of_nonneg_right (hsum.trans hQ) hs.le
  dsimp only at he ⊢
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at he
  have he' := mul_le_mul_of_nonneg_right herr' hs.le
  have hh : (C*K/L*g 0)*sqrt L = C*K*g 0/sqrt L := by
    apply (eq_div_iff hs.ne').mpr
    rw [mul_assoc _ (sqrt L),←sq,Real.sq_sqrt hL.le]; field_simp
  exact he.trans (add_le_add le_rfl (he'.trans_eq hh))

structure LiveWindow (S : Finset ℕ) (L K : ℝ) where
  m : ℕ
  n : ℕ
  hm : 2 ≤ m
  hmn : m ≤ n
  sub : S ⊆ Ioc m n
  first_mem : m+1 ∈ S
  last_mem : n ∈ S
  scale : L ≤ K*log m

theorem live_window {d : ℕ} {b : Bool} {y : ℝ} {z : ℕ} {S : Finset ℕ}
    (hy : 1 ≤ y) (hn : S.Nonempty) (hS : S ⊆ nextPrimes b y z)
    (hpos : ∀ p ∈ S, 0 < terminalRow d (!b) (y/p) p) :
    Nonempty (LiveWindow S (1+log y) (2*(d+3:ℝ)+2)) := by
  let a := S.min' hn
  let n := S.max' hn
  let m := a-1
  have ha := S.min'_mem hn
  have ha' := (mem_filter.mp (mem_filter.mp (hS ha)).1).2.2
  change a % 4 = 3 at ha'
  have hm : 2 ≤ m := by dsimp [m]; omega
  have he : m+1 = a := by dsimp [m]; omega
  have hap := live_prime_size (show 2≤a by omega) (hpos a ha)
  have ha0 : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have hy0 : 0<y := by linarith
  have hl := log_le_log hy0 hap
  rw [log_pow] at hl
  push_cast at hl
  have hm0 : (2:ℝ)≤ m := by exact_mod_cast hm
  have ha2 : (a:ℝ) ≤ (m:ℝ)^2 := by
    have he' : (m:ℝ)+1=a := by exact_mod_cast he
    nlinarith
  have hlog := log_le_log ha0 ha2
  rw [log_pow] at hlog
  norm_num1 at hlog
  have hml : 1/2 ≤ log m := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hm0,Real.log_two_gt_d9]
  have han := S.min'_le n (S.max'_mem hn)
  refine ⟨⟨m,n,hm,by change a≤n at han; omega,?_,he ▸ ha,S.max'_mem hn,?_⟩⟩
  · intro p hp
    exact mem_Ioc.mpr ⟨by have := S.min'_le p hp; change a≤p at this; omega,S.le_max' p hp⟩
  · nlinarith only [hl,mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ)≤(d:ℝ)+3),hml]

end IwaniecShift
