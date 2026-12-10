import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankTypeICompletion
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.LongTypeIWeights

/-! Simultaneous truncation of the free integer and its logarithm by the
same family of linearly twisted long Type I sums. -/
namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add)
noncomputable section

def hbTwistNorm (g : ℝ) (X r H M : ℕ) (β : ℝ) (a : ℕ → ℂ) :=
  ∑ h ∈ Ico H (2*H), ‖∑ m ∈ hbOuterInterval M, a m *
    ∑ n ∈ Ioc ⌊((X:ℝ)/2)/(m:ℝ)⌋₊ ⌊(r:ℝ)/(m:ℝ)⌋₊,
      eK (β*(n:ℝ)+(h:ℝ)*((m:ℝ)*(n:ℝ))^g)‖

private theorem hb_free_bin {e n : ℕ} (hn : 1≤n) : Nat.log 2 n=e ↔ 2^e≤n ∧ n<2*2^e := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 (by omega),by simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1<2) n⟩
  · rintro ⟨hl,hu⟩
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (by rwa [pow_succ'])))
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hl)

private theorem hb_free_hyperbola {X r m : ℕ} (hr : r≤X) (hm : 1≤ m) :
    (Icc 1 X).filter (fun n => m*n ∈ Ioc (X/2) r) =
      Ioc ⌊((X:ℝ)/2)/(m:ℝ)⌋₊ ⌊(r:ℝ)/(m:ℝ)⌋₊ := by
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  ext n
  simp only [mem_filter,mem_Icc,mem_Ioc,Nat.floor_lt (by positivity : 0≤((X:ℝ)/2)/(m:ℝ)),
    Nat.le_floor_iff (by positivity : 0≤(r:ℝ)/(m:ℝ)),div_lt_iff₀ hmp,le_div_iff₀ hmp,
    div_lt_iff₀ (by norm_num : 0<(2:ℝ))]
  constructor
  · rintro ⟨_,h₁,h₂⟩
    have h : X < 2*(m*n) := by omega
    constructor
    · exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h : X<n*m*2)
    · exact_mod_cast (by simpa only [Nat.mul_comm n m] using h₂ : n*m≤r)
  · rintro ⟨h₁,h₂⟩
    have h₁' : X<n*m*2 := by exact_mod_cast h₁
    have h₂' : n*m≤r := by exact_mod_cast h₂
    have hpos : 1≤n := by
      by_contra! h
      obtain rfl : n=0 := by omega
      simp at h₁'
    have hnx := (Nat.le_mul_of_pos_right n hm).trans (h₂'.trans hr)
    rw [Nat.mul_comm m n]
    omega

private theorem hb_circle_eK (t : ℝ) : circlePhase t=eK t := by unfold circlePhase eK; rw [mul_comm Complex.I]

theorem hb_free_from_twists {X r H M : ℕ} (hX : 1≤X) (hr : r≤X) (g : ℝ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0≤T) (ht : ∀ β : ℝ, hbTwistNorm g X r H M β a ≤ T)
    (e : ℕ) (logarithmic : Bool) :
    hbCellNorm g X r H M a (hbFreeWeight e logarithmic) ≤
      (1+Real.log X)*(2+Real.log ((X:ℝ)+1))*T := by
  let J := Icc 1 X
  let I := Ico H (2*H)
  let U := hbOuterInterval M
  let F := fun (h n : ℕ) => ∑ m ∈ U, if m*n ∈ Ioc (X/2) r then
    a m*circlePhase ((h:ℝ)*((m*n:ℕ):ℝ)^g) else 0
  let B := J.filter (fun n => Nat.log 2 n=e)
  have hpos {m : ℕ} (hm : m ∈ U) : 1≤ m := by
    by_cases hz : M=0
    · have h : m=1 := by simpa [U,hbOuterInterval,hz] using hm
      omega
    · have h : m ∈ Ioc M (2*M) := by simpa [U,hbOuterInterval,hz] using hm
      have := (mem_Ioc.mp h).1; omega
  have hrep (β : ℝ) (h : ℕ) :
      (∑ n ∈ J,eK (β*(n:ℝ))*F h n) =
      ∑ m ∈ U,a m* ∑ n ∈ Ioc ⌊((X:ℝ)/2)/(m:ℝ)⌋₊ ⌊(r:ℝ)/(m:ℝ)⌋₊,
        eK (β*(n:ℝ)+(h:ℝ)*((m:ℝ)*(n:ℝ))^g) := by
    dsimp only [F]; simp only [mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl; intro m hm
    rw [←hb_free_hyperbola hr (hpos hm),sum_filter]
    apply sum_congr rfl; intro n _
    split_ifs
    · rw [hb_circle_eK,eK_add,Nat.cast_mul]; ring
    · rfl
  have hmodes (β : ℝ) : (∑ h ∈ I,‖∑ n ∈ J,eK (β*(n:ℝ))*F h n‖) ≤ T := by
    simpa only [hrep,hbTwistNorm,I,U] using ht β
  let C := (2+Real.log ((X:ℝ)+1))*T
  have hp (j : ℕ) : (∑ h ∈ I,‖∑ n ∈ B.filter (fun n => j<n),F h n‖) ≤ C := by
    let D := 2^e
    let L := max (D-1) j
    let E := min X (2*D-1)
    have hseg : J.filter (fun n => L<n ∧ n≤E) = B.filter (fun n => j<n) := by
      ext n
      simp only [B,mem_filter,J,mem_Icc]
      by_cases hn : 1≤n
      · rw [hb_free_bin hn]; dsimp [L,E,D]
        have pos : 0<2^e := by positivity
        omega
      · simp [hn]
    have hs (n) (hn : n∈J) : n<X+1 := by have := (mem_Icc.mp hn).2; omega
    have hh := PSScratch.FiniteFourierCutoff.indicator_Ioc_fourier_sum I (A := L) (B := E)
      (by omega : 1≤X+1) hs (by dsimp [E]; omega) F hT hmodes
    simpa only [hseg,Nat.cast_add,Nat.cast_one,C] using hh
  have hXlog := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hZlog := Real.log_nonneg (show 1≤(X:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) X])
  have hC : 0≤C := by dsimp [C]; positivity
  have hcell (h) : hbCellSum g X r M h a (hbFreeWeight e logarithmic)=
      ∑ n ∈ B, (if logarithmic then (Real.log n:ℂ) else 1)*F h n := by
    unfold hbCellSum
    rw [sum_comm]
    simp only [B,sum_filter]
    apply sum_congr rfl; intro n _
    dsimp only [F,hbFreeWeight]
    split_ifs <;> simp only [mul_one,mul_zero,zero_mul,ite_self,sum_const_zero,mul_sum,mul_ite] <;>
      exact sum_congr rfl (fun m _ => by split_ifs <;> ring)
  change (∑ h ∈ I, ‖hbCellSum g X r M h a (hbFreeWeight e logarithmic)‖) ≤ _
  simp only [hcell]
  cases logarithmic with
  | false =>
    have hB : B.filter (fun n => 0<n)=B := filter_true_of_mem (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).1)
    have hh := hp 0
    rw [hB] at hh
    simp only [Bool.false_eq_true,ite_false,one_mul]
    exact hh.trans (by change C ≤ (1+Real.log X)*(2+Real.log ((X:ℝ)+1))*T; dsimp [C]; nlinarith only [mul_nonneg hXlog hC])
  | true =>
    simp only [ite_true]
    have hh := hb_logarithmic_modes I B X (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) F (fun j _ => hp j)
    exact hh.trans (by dsimp [C]; nlinarith only [hC])

end
end RivatSargos2001
