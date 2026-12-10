import Conjectures.Goldbach.KcTargetThm113Powers.VaughanClosure
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIRanges
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIISpectralSum

open Finset Filter ArithmeticFunction
open GoldbachPreparation GoldbachPreparation.TypeICombined GoldbachPreparation.TypeICenter GoldbachPreparation.TypeIBrun
open GoldbachPreparation.VaughanClosure GoldbachPowers113 KcThm26
open scoped Classical
noncomputable section
namespace GoldbachPreparation.VaughanEndpoint

def betaTail (N n : ℕ) : ℂ := (tail (Vcut N) n:ℝ)
theorem betaTail_bound {N n : ℕ} (hn : n≤N) (hp : 0<n) : ‖betaTail N n‖ ≤ Real.log N := by
  have h0 : 0 ≤ tail (Vcut N) n := Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  rw [betaTail,Complex.norm_real,Real.norm_of_nonneg h0]
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => vonMangoldt_nonneg)).trans
  rw [vonMangoldt_sum]
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hn)

lemma rough_iff {N n : ℕ} (hn : 0<n) :
    Rough ⌊sharpCut N⌋₊ n ↔ ∀ p ∈ n.primeFactors, sharpCut N < (p:ℝ) := by
  constructor
  · intro h p hp
    by_contra! e
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.le_floor e) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p pq pl pd
    exact (not_lt_of_ge ((Nat.le_floor_iff (Real.exp_pos _).le).mp pl))
      (h p (Nat.mem_primeFactors.mpr ⟨pq,pd,hn.ne'⟩))

lemma center_marks {N : ℕ} (fam : Finset ℕ)
    (hm : ∀ a : ℕ, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a) (w : ℕ) :
    (primeCenterF N fam w : ℂ) = if N≤4*w ∧ 4*w≤3*N then
      ∑ A ∈ divisorMarks N 7 (markLam N) (N-w), primeLog ((N-w)/A) else 0 := by
  have eq : divisorMarks N 7 (markLam N) (N-w) = fam.filter (·∣N-w) := by
    ext a; simp only [divisorMarks,Finset.mem_filter,Finset.mem_Icc,hm]; tauto
  rw [primeCenterF]
  by_cases win : N≤4*w ∧ 4*w≤3*N
  · rw [ite_eq_left win,ite_eq_left win,eq,Finset.sum_filter,Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro a ha
    by_cases d : a∣N-w <;> by_cases p : ((N-w)/a).Prime <;> simp [primeLog,d,p]
  · simp [win]

/-- Exact entry to the finite Perron argument on a single box. The
coprimality masks vanish whenever the genuine central weight is nonzero. -/
theorem tailTerm_eq_boxTerm {N a b u v m n : ℕ} (fam : Finset ℕ)
    (hmem : ∀ A : ℕ, A ∈ fam ↔ (1≤A ∧ A≤N) ∧ InA N 7 (markLam N) A)
    (hc : ∀ w : ℕ, primeCenterF N fam w≠0 → w.Coprime N)
    (hm : m ∈ Ioc a b) (hn : n ∈ Ioc u v) :
    (tailTerm N ⌊sharpCut N⌋₊ (Ucut N) (Vcut N) fam m n : ℂ) =
    if N≤4*(m*n) ∧ 4*(m*n)≤3*N then boxTerm N a b u v (betaTail N) primeLog m n else 0 := by
  have mp : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
  have np : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1
  have cf := center_marks fam hmem (m*n)
  by_cases win : N≤4*(m*n) ∧ 4*(m*n)≤3*N
  · rw [ite_eq_left win] at cf ⊢
    unfold boxTerm
    rw [← cf]
    by_cases hF : primeCenterF N fam (m*n)=0
    · simp [tailTerm,hF]
    have hh := hc (m*n) hF
    have cm := hh.of_dvd_left (dvd_mul_right m n)
    have cn := hh.of_dvd_left (dvd_mul_left n m)
    have eq₁ : clipped N a b muC m = muC m*(roughInd ⌊sharpCut N⌋₊ m:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ m
      · have s : supported N a b m := ⟨(Finset.mem_Ioc.mp hm).1,(Finset.mem_Ioc.mp hm).2,cm,(rough_iff mp).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N a b m := fun h => r ((rough_iff mp).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    have eq₂ : clipped N u v (betaTail N) n = betaTail N n*(roughInd ⌊sharpCut N⌋₊ n:ℝ) := by
      by_cases r : Rough ⌊sharpCut N⌋₊ n
      · have s : supported N u v n := ⟨(Finset.mem_Ioc.mp hn).1,(Finset.mem_Ioc.mp hn).2,cn,(rough_iff np).mp r⟩
        simp [clipped,s,roughInd,r]
      · have s : ¬supported N u v n := fun h => r ((rough_iff np).mpr h.2.2.2)
        simp [clipped,s,roughInd,r]
    rw [eq₁,eq₂,tailTerm,rough_mul]
    unfold muC betaTail
    push_cast
    ring
  · simp [tailTerm,primeCenterF,win]

theorem remainder_small (hmo : sevenMoment) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ fam : Finset ℕ,
    (∀ a, a ∈ fam ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a) →
    (∀ a ∈ fam, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ)) →
    ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
    |remaining N ⌊sharpCut N⌋₊ fam| ≤ ε*N := by
  obtain ⟨C,hC,global⟩ := TypeIIBoxes.center_sum_of_moment hmo
  have gr := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/100)).comp gr
  filter_upwards [global,F_coprime 6300000000,pow.eventually_ge_atTop (C/ε),gr.eventually_gt_atTop 0,
    eventually_ge_atTop (1:ℕ)] with N bound cop hheight hl hN
  intro fam hf hs hrad
  have hg (n : ℕ) (hn : n≤N) : ‖betaTail N n‖ ≤ Real.log N := by
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp [betaTail,tail,Real.log_natCast_nonneg]
    · exact betaTail_bound hn hn'
  have h := bound (betaTail N) hg
  have re : (remaining N ⌊sharpCut N⌋₊ fam:ℂ) =
      ∑ d ∈ Ioc (Ucut N) N, ∑ r ∈ Ioc (Vcut N) N,
        TypeIIBoxes.centerBoxTerm N (Ucut N) N (Vcut N) N (betaTail N) primeLog d r := by
    unfold remaining
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    exact tailTerm_eq_boxTerm fam hf (cop fam hrad hs) hd hr
  rw [← re,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  let L := Real.log (N:ℝ)
  change 0<L at hl
  change C/ε ≤ L^(9/100:ℝ) at hheight
  have coef : C/L^(9/100:ℝ) ≤ ε :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).mpr (((div_le_iff₀ hε).mp hheight).trans_eq (mul_comm ..))
  change C*N*L^(-(9/100):ℝ) ≤ _
  rw [Real.rpow_neg hl.le]
  calc _ = (C/L^(9/100:ℝ))*N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg _)

/-- Complete comparison under the seven-band moment on the exact project
family. The mass lower bound is the already verified seven-band Euler product. -/
theorem seven_comparison (hmo : sevenMoment) (fam : ℕ → Finset ℕ)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ a, a∈fam N ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ a∈fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ))
    (mass : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N → ((N.primeFactors.prod id:ℕ):ℝ) ≤ Real.log N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  obtain ⟨c,hc,hm⟩ := mass
  apply comparison_of_remainder fam hs
  filter_upwards [hf,hs,hm,remainder_small hmo (c/16) (by positivity)] with N hF hS hM hr
  intro he rad
  have e := hr (fam N) hF hS rad
  exact e.trans (by have := mul_le_mul_of_nonneg_left (hM he) (show 0≤(N:ℝ)/16 by positivity); linarith)

end GoldbachPreparation.VaughanEndpoint
