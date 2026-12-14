import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.AllScales
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Twist
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Complex Classical
open KcShiftTII.F KcSec10.Cells KcSec10.Bil
noncomputable section

def intervalGate (u v : ℕ → ℝ) (a n : ℕ) : ℂ :=
  if u a ≤ (n:ℝ) ∧ (n:ℝ) ≤ v a then 1 else 0

lemma cofactor_norm (N : ℤ) (c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ 1) (n a : ℕ) :
    ‖cofactor N c n a‖ ≤ 1 := by unfold cofactor; split_ifs <;> simp_all
lemma cellWeight_norm (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1) (T : ℕ → ℝ × ℝ) (a n : ℕ) :
    ‖cellWeight h T a n‖ ≤ 1 := by
  unfold cellWeight KcSec10.W.cellInd
  split_ifs <;> simp_all

lemma product_cpow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    (m:ℂ)^(I*(t:ℂ))*(n:ℂ)^(I*(t:ℂ)) = ((m*n:ℕ):ℂ)^(I*(t:ℂ)) := by
  simpa only [Nat.cast_one,div_one,mul_one,one_cpow] using
    natDiv_cpow_mul hm hn (by decide : 1 ≤ (1:ℕ)) (by decide : 1 ≤ (1:ℕ)) t


def cutCellBilinear (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β h c : ℕ → ℂ) (Tcell : ℕ → ℝ × ℝ) (u v : ℕ → ℝ) : ℂ :=
  ∑ a ∈ KcThm114.Aset H k lam, ∑ m ∈ I₁, ∑ n ∈ I₂,
    if u a ≤ ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ v a then
      cellWeight h Tcell a (m*n)*α m*β n*cofactor N c (m*n) a else 0

set_option maxHeartbeats 5000000 in
theorem cellPerron (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (M₁ M₂ a b : ℕ) (hM₁ : 1 ≤ M₁) (ha : M₁ ≤ a) (hb : b ≤ 2*M₁)
    (u v : ℕ → ℝ) (huv : ∀ a, 0 < u a ∧ u a ≤ v a)
    (ν β h c : ℕ → ℂ) (Tcell : ℕ → ℝ × ℝ) (V : ℂ)
    (hν : ∀ m, ‖ν m‖ ≤ 1) (W : ℝ) (hW : 0 ≤ W) (hβ : ∀ n, ‖β n‖ ≤ W)
    (hh : ∀ a, ‖h a‖ ≤ 1) (hc : ∀ q, ‖c q‖ ≤ 1)
    (hcop : ∀ a' ∈ KcThm114.Aset H k lam, ∀ m, ν m ≠ 0 → Nat.Coprime m a')
    (T ℓ B : ℝ) (hT : 4 ≤ T) (hℓ : 0 < ℓ)
    (hlogs : ∀ a, Real.log ((⌊v a⌋₊:ℝ)+1/2) - Real.log ((⌈u a⌉₊:ℝ)-1/2) ≤ ℓ)
    (hB : ∀ t : ℝ, |t| ≤ T → ∀ g : ℕ → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ‖V*cellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂)) (tw ν t) (tw β t) g c Tcell‖ ≤ B) :
    let Λ := 2+Real.log (max 1 (T*ℓ))
    ‖V*cutCellBilinear H N k lam (Ioc a b) (Ioc M₂ (2*M₂)) ν β h c Tcell u v‖ ≤
      (1+Real.log (max 1 (T*ℓ)))*B + (‖V‖*W) *
      (∑ a' ∈ KcThm114.Aset H k lam, (((M₁:ℝ)*M₂)*(1/Real.sqrt T+48*Λ*(1/Real.sqrt T))/a' +
        M₁*(1/Real.sqrt T+2*Λ))) := by
  dsimp only
  let A := KcThm114.Aset H k lam
  let Im := Ioc a b
  let In := Ioc M₂ (2*M₂)
  let S := (Im ×ˢ In) ×ˢ A
  let F := fun i : (ℕ×ℕ)×ℕ => V*cellWeight h Tcell i.2 (i.1.1*i.1.2)*
    ν i.1.1*β i.1.2*cofactor N c (i.1.1*i.1.2) i.2
  let Vn := fun i : (ℕ×ℕ)×ℕ => i.1.1*i.1.2
  let P := fun a => (⌈u a⌉₊:ℝ)-1/2
  let Q := fun a => (⌊v a⌋₊:ℝ)+1/2
  have hP : ∀ a, 0 < P a := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1:ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    unfold P
    linarith
  have hQ : ∀ a, 0 < Q a := by intro y; unfold Q; positivity
  have hPQ : ∀ a, P a ≤ Q a := by
    intro y
    have h1 := (Nat.ceil_mono (huv y).2).trans (Nat.ceil_le_floor_add_one (v y))
    have h2 : (⌈u y⌉₊:ℝ) ≤ (⌊v y⌋₊:ℝ)+1 := by exact_mod_cast h1
    unfold P Q
    linarith
  have hPerr : ∀ t : ℝ, |t| ≤ T → ∀ g : ℕ → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ‖∑ i ∈ S, g i.2 * F i * (Vn i:ℂ)^(I*(t:ℂ))‖ ≤ B := by
    intro t ht g hg
    have hgh : ∀ a, ‖g a*h a‖ ≤ 1 := fun i => by
      rw [norm_mul]
      exact (mul_le_mul (hg i) (hh i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (le_of_eq (congrArg norm ?_)).trans (hB t ht (fun a => g a*h a) hgh)
    unfold S cellBilinear
    rw [Finset.sum_product,Finset.sum_comm,Finset.mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_product,Finset.mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hm0 : 0 < m := (Nat.zero_le a).trans_lt (mem_Ioc.mp hm).1
    have hn0 : 0 < n := (Nat.zero_le M₂).trans_lt (mem_Ioc.mp hn).1
    simp only [F,Vn,cellWeight,tw]
    rw [← product_cpow m n hm0 hn0 t]
    ring
  have hVn : ∀ i ∈ S, 0 < Vn i := by
    rintro ⟨⟨m,n⟩,a'⟩ hi
    have hm := mem_Ioc.mp (mem_product.mp (mem_product.mp hi).1).1
    have hn := mem_Ioc.mp (mem_product.mp (mem_product.mp hi).1).2
    exact Nat.mul_pos (by omega) (by omega)
  have hLHS : V*cutCellBilinear H N k lam Im In ν β h c Tcell u v =
      ∑ i ∈ S, if P i.2 < (Vn i:ℝ) ∧ (Vn i:ℝ) < Q i.2 then F i else 0 := by
    unfold cutCellBilinear S
    rw [Finset.sum_product]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_product,Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hv0 := (huv a').1.le.trans (huv a').2
    have he := KcShiftTII.F.interval_iff (u a') (v a') hv0 (m*n)
    dsimp only [P,Q,Vn]
    by_cases h : u a' ≤ ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) ≤ v a'
    · rw [if_pos h,if_pos (he.mpr h)]
      unfold F
      ring
    · rw [if_neg h,if_neg (fun h' => h (he.mp h')),mul_zero]
  have hF : ∀ i ∈ S, ‖F i‖ ≤
      if Nat.Coprime i.1.1 i.2 ∧ (i.2:ℤ) ∣ ((i.1.1*i.1.2:ℕ):ℤ)-N then ‖V‖*W else 0 := by
    rintro ⟨⟨m,n⟩,a'⟩ hi
    have ha' : a' ∈ A := (mem_product.mp hi).2
    dsimp only [F]
    by_cases hn : ν m=0
    · simp only [hn,mul_zero,zero_mul,norm_zero]
      split_ifs <;> positivity
    · have hcop' := hcop a' ha' m hn
      by_cases hd : 0 < ((m*n:ℕ):ℤ)-N ∧ a' ∣ (((m*n:ℕ):ℤ)-N).toNat
      · have hd' : (a':ℤ) ∣ ((m*n:ℕ):ℤ)-N := by
          rw [← Int.toNat_of_nonneg hd.1.le]
          exact Int.natCast_dvd_natCast.mpr hd.2
        rw [if_pos ⟨hcop',hd'⟩]
        simp only [norm_mul]
        have hgc := cofactor_norm N c hc (m*n) a'
        have hgw := cellWeight_norm h hh Tcell a' (m*n)
        calc ‖V‖*‖cellWeight h Tcell a' (m*n)‖*‖ν m‖*‖β n‖*‖cofactor N c (m*n) a'‖ ≤
             ‖V‖*1*1*W*1 := by gcongr <;> first | exact hν m | exact hβ n
          _ = _ := by ring
      · unfold cofactor
        rw [if_neg hd,mul_zero,norm_zero]
        split_ifs <;> positivity
  have hApos : ∀ a' ∈ A, 0 < a' := fun a' ha' => by
    have := (mem_Icc.mp (mem_filter.mp ha').1).1
    omega
  let Λ := 2+Real.log (max 1 (T*ℓ))
  have hΛ : 0 ≤ Λ := by
    have h := Real.log_nonneg (le_max_left 1 (T*ℓ))
    unfold Λ
    linarith
  rw [hLHS]
  refine (KcShiftTII.F.perron_weighted S Vn Prod.snd F P Q hP hPQ ℓ hℓ hlogs
    hVn (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B (by linarith) hPerr).trans ?_
  exact add_le_add_right (KcShiftTII.F.err_total M₁ M₂ a b hM₁ ha hb N In A
    (Subset.refl _) hApos F (‖V‖*W) (by positivity) hF T Λ hT hΛ P Q hP hQ) _

end
end KcShift95.Bilinear

