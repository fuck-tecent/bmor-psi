import Conjectures.Goldbach.BwSphereMeanSquare.Scale
import Conjectures.Goldbach.BwSphereMeanSquare.Shift
namespace Sphere
open Finset Real
noncomputable section

lemma moment_small (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X H : ℝ, Scale b C X H → ∀ h k : ℕ,
      H/C ≤ (b:ℝ)^h → (b:ℝ)^h ≤ X → 1 ≤ k → 2*k ≤ h →
      ∀ m : ℤ, ∀ u : ℕ → ℤ, digits b h u → (∀ A ∈ layer h k, Valid C X (target b m u A)) →
      ∑ A ∈ layer h k, D (target b m u A).natAbs ^ 4 ≤ ((layer h k).card:ℝ)*K := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hcl : 1 ≤ C := by nlinarith
  have hbl := log_pos (show 1 < (b:ℝ) by linarith)
  obtain ⟨K,hK,hm⟩ := SpShift.moments.1 b hb (1/2) 4 C (1/(4*log b))
    (by norm_num) (by norm_num) (by norm_num) hcl (by positivity)
  refine ⟨K,hK,?_⟩
  intro X H v h k hl hu hk hh m u hd hv
  cases k with
  | zero => omega
  | succ k =>
    refine draw_le (spots h) k (fun A => D (target b m u A).natAbs ^ 4) K ?_
    intro A ha
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    let T := spots h \ A
    let z := target b m u A
    have ht : T.card = h-k := by rw [show T = spots h \ A by rfl,card_sdiff_of_subset hs,he,spots_card]
    have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hh' : 1/2*(h:ℝ) ≤ T.card := by
      have hq : (h:ℝ) ≤ 2*T.card := by exact_mod_cast (show h ≤ 2*T.card by omega)
      linarith
    have heq (j) (hj : j ∈ T) : target b m u (insert j A) = z + u j * (b:ℤ)^j := by
      unfold z target
      rw [sum_insert (mem_sdiff.mp hj).2]
      ring
    have hjv (j) (hj : j ∈ T) : Valid C X (z + u j * (b:ℤ)^j) := by
      obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
      rw [← heq j hj]
      exact hv _ (mem_powersetCard.mpr ⟨insert_subset hj1 hs,by rw [card_insert_of_notMem hj2,he]⟩)
    obtain ⟨hlo,hhi,_⟩ := v.bound hl hu
    have hv0 : 1/(4*log b)*log X ≤ h := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hv1 : (h:ℝ) ≤ C*log X := hhi.trans (mul_le_mul_of_nonneg_right v.c4 v.lp.le)
    have hhx := hm h X T z u (by omega) (by linarith [v.hx]) hv0 hv1 sdiff_subset hh'
      (fun j hj => hd j (mem_sdiff.mp hj).1) (by
        intro j hj
        have ht' := hjv j hj
        have : |((z + u j * (b:ℤ)^j : ℤ):ℝ)| ≤ C*X :=
          (abs_of_pos (v.xp.trans_le ht'.1)).le.trans ht'.2.1
        push_cast at this
        exact this)
    apply le_trans _ ((inv_mul_le_iff₀ ht0).mp hhx)
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    have hn := (hjv j hj).pos v.xp
    dsimp only
    rw [heq j hj,ite_eq_right hn.ne',show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rfl

theorem moment (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X H : ℝ, Scale b C X H → ∀ h k : ℕ,
      H/C ≤ (b:ℝ)^h → (b:ℝ)^h ≤ X → 1 ≤ radius h k →
      ∀ m : ℤ, ∀ u : ℕ → ℤ, digits b h u → (∀ A ∈ layer h k, Valid C X (target b m u A)) →
      ∑ A ∈ layer h k, D (target b m u A).natAbs ^ 4 ≤ ((layer h k).card:ℝ)*K := by
  obtain ⟨K,hK,h⟩ := moment_small b hb C hc
  refine ⟨K,hK,?_⟩
  intro X H v n k hl hu hk m u hd hv
  unfold radius at hk
  by_cases hh : 2*k ≤ n
  · exact h X H v n k hl hu (by omega) hh m u hd hv
  let T := spots n
  let m' := target b m u T
  let u' := fun j => -u j
  have hn : k ≤ T.card := by rw [spots_card]; omega
  have heq (A : F) (ha : A ⊆ T) : target b m' u' A = target b m u (T \ A) := by
    unfold m' u' target
    rw [sum_sdiff_eq_sub ha]
    simp only [neg_mul,sum_neg_distrib]
    ring
  have hv' (A) (ha : A ∈ layer n (n-k)) : Valid C X (target b m' u' A) := by
    rw [heq _ (mem_powersetCard.mp ha).1]
    exact hv _ (by simpa only [spots_card,Nat.sub_sub_self (show k ≤ n by omega)] using comp_mem ha)
  have he := h X H v n (n-k) hl hu (by omega) (by omega) m' u'
    (by intro j hj; simpa [u'] using hd j hj) hv'
  have he' := sum_compl T k hn (fun A => D (target b m' u' A).natAbs ^ 4)
  rw [show T.card = n from spots_card n] at he'
  rw [← he'] at he
  rw [layer_card,Nat.choose_symm (show k ≤ n by omega)] at he
  rw [layer_card]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro A ha
  rw [heq _ sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1]
end
end Sphere
