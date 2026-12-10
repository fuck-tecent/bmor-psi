import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.LogScales
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SmallTwists

open Filter Finset KcThm26 Complex
noncomputable section
namespace GoldbachPowers113

def sharpCut (N : ℕ) := Real.exp ((Real.log (N:ℝ))^(99/100:ℝ))
def supported (N a b n : ℕ) : Prop :=
  a<n ∧ n≤b ∧ n.Coprime N ∧ ∀ p ∈ n.primeFactors, sharpCut N < p
def clipped (N a b : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact if supported N a b n then g n else 0
def muC (m : ℕ) : ℂ := ((ArithmeticFunction.moebius m:ℤ):ℂ)
def phase (t : ℝ) (n : ℕ) : ℂ := (n:ℂ)^(I*(t:ℂ))

theorem phase_norm {n : ℕ} (hn : 0<n) (t : ℝ) : ‖phase t n‖=1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [phase,←ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn']
  simp

theorem muC_norm (n : ℕ) : ‖muC n‖ ≤ 1 := by
  rw [muC,Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)

theorem rough_alpha (N M a b : ℕ) (t : ℝ) (m : ℕ) :
    roughMobiusCoeff N M a b (sharpCut N) 0 t m = clipped N a b muC m * phase t m := by
  classical
  by_cases hh : supported N a b m
  · rw [clipped,if_pos hh,roughMobiusCoeff]
    change a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, sharpCut N < p at hh
    rw [if_pos hh]; simp [muC,phase,mul_comm I]
  · rw [clipped,if_neg hh,roughMobiusCoeff]
    change ¬(a < m ∧ m ≤ b ∧ m.Coprime N ∧ ∀ p ∈ m.primeFactors, sharpCut N < p) at hh
    rw [if_neg hh,zero_mul]

def normalizedBeta (N u v : ℕ) (t : ℝ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  (((Real.log (N:ℝ))^(-(99/100):ℝ):ℝ):ℂ)*clipped N u v g n*phase t n

theorem mode_coeffs {N M a b u v : ℕ} (hL : 1 ≤ Real.log (N:ℝ))
    (g : ℕ → ℂ) (hg : ∀ n ∈ Ioc u v, ‖g n‖ ≤ Real.log N) (t : ℝ) :
    let α := roughMobiusCoeff N M a b (sharpCut N) 0 t
    let β := normalizedBeta N u v t g
    Coeffs N (1/100) (99/100) a b u v α β ∧
    (∀ n ∈ Ioc u v, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → sharpCut N < p) := by
  classical
  let L := Real.log (N:ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  have hlc : 1 ≤ L^(1/100:ℝ) := Real.one_le_rpow hL (by norm_num)
  have zeroA (m : ℕ) (hm : ¬supported N a b m) :
      roughMobiusCoeff N M a b (sharpCut N) 0 t m=0 := by simp [rough_alpha,clipped,hm]
  have zeroB (n : ℕ) (hn : ¬supported N u v n) : normalizedBeta N u v t g n=0 := by
    simp [normalizedBeta,clipped,hn]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro m
    by_cases hm : supported N a b m
    · rw [rough_alpha,clipped,if_pos hm,norm_mul,phase_norm (by have := hm.1; omega),mul_one]
      exact (muC_norm m).trans hlc
    · rw [zeroA _ hm,norm_zero]; exact (zero_le_one : (0:ℝ)≤1).trans hlc
  · intro n
    by_cases hn : supported N u v n
    · rw [normalizedBeta,clipped,if_pos hn,norm_mul,norm_mul,phase_norm (by have := hn.1; omega),mul_one,
        Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      change L^(-(99/100):ℝ)*‖g n‖ ≤ L^(1/100:ℝ)
      apply (mul_le_mul_of_nonneg_left (hg n (mem_Ioc.mpr ⟨hn.1,hn.2.1⟩)) (Real.rpow_nonneg hp.le _)).trans
      change L^(_ : ℝ)*L ≤ _
      nth_rw 2 [←Real.rpow_one L]
      rw [←Real.rpow_add hp]; norm_num
    · rw [zeroB _ hn,norm_zero]; exact (zero_le_one : (0:ℝ)≤1).trans hlc
  · intro m hm
    apply zeroA; intro hs
    apply hm
    refine ⟨hs.1,hs.2.1,?_,hs.2.2.1⟩
    by_cases he : m=1
    · exact Or.inl he
    · exact Or.inr (hs.2.2.2 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd _,by have := hs.1; omega⟩))
  · intro n hn; exact zeroB n (fun h => hn ⟨h.1,h.2.1,h.2.2.1⟩)
  · intro n hn hb p hpp hd
    by_contra! hc
    exact hb (zeroB _ (fun h => hc.not_gt (h.2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpp,hd,by have := (mem_Ioc.mp hn).1; omega⟩))))

def boxTerm (N a b u v : ℕ) (g c : ℕ → ℂ) (m n : ℕ) : ℂ :=
  clipped N a b muC m * clipped N u v g n * ∑ A ∈ divisorMarks N 7 (markLam N) (N-m*n), c ((N-m*n)/A)

theorem mode_identity {N M a b u v : ℕ} (hL : 0 < Real.log (N:ℝ)) (g c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Ioc a b, ∑ n ∈ Ioc u v, boxTerm N a b u v g c m n*(phase t m*phase t n) =
    (((Real.log (N:ℝ))^(99/100:ℝ):ℝ):ℂ) *
      bilinearSum N 7 (markLam N) (Ioc a b) (Ioc u v)
        (roughMobiusCoeff N M a b (sharpCut N) 0 t) (normalizedBeta N u v t g) c := by
  let w := (Real.log (N:ℝ))^(99/100:ℝ)
  have hw : (w:ℂ)*(((Real.log (N:ℝ))^(-(99/100):ℝ):ℝ):ℂ)=1 := by
    rw [←ofReal_mul,←Real.rpow_add hL]; norm_num
  unfold bilinearSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [rough_alpha]
  unfold boxTerm normalizedBeta
  change _ = (w:ℂ)*_
  linear_combination -(clipped N a b muC m * clipped N u v g n * (∑ A ∈ divisorMarks N 7 (markLam N) (N-m*n), c ((N-m*n)/A)) * (phase t m*phase t n))*hw

end GoldbachPowers113
