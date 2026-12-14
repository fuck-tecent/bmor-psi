import Conjectures.Goldbach.Ogp07CancellationFull.VPCombine
import Conjectures.Goldbach.Ogp07CancellationFull.VPSizes

noncomputable section
open Finset OGPWindow
open scoped Classical
namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

variable {k : ℕ}

def Estimate (P : Family k) (j : Fin (k+1)) (C c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → ∀ (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = degreeMax P) →
    B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    let Y := rootY (degreeMax P) N
    let X := scaleK P (degreeMax P) * N
    ‖amount P N Y f w‖ ≤ ((N:ℝ)*Y)*C*Real.exp (-c*m₀ X (f j))

lemma single_estimate (hg : Uniform) (hk : 1 ≤ k) (P : Family k) (hp : P 0 = 0)
    (hi : Function.Injective P) (he : ∀ i, (P i).eval 0 = 0) (j : Fin (k+1)) :
    ∃ (C c : ℝ) (A : ℕ), 0 < C ∧ 0 < c ∧ 16 ≤ A ∧ Estimate P j C c A := by
  by_cases hj : ∀ i, i ≠ j → (P j - P i).natDegree = degreeMax P
  case neg =>
    refine ⟨1,1,16,one_pos,one_pos,le_rfl,?_⟩
    intro N hN f w hd
    exact (hj hd).elim
  let d := degreeMax P
  let K := scaleK P d
  let R := K*2^d
  let σ := Equiv.swap (Fin.last k) j
  let Q := shifted P σ
  have hσ : σ (Fin.last k) = j := Equiv.swap_apply_left _ _
  have hd : 1 ≤ d := distinguished hk hp hi he
  have hK : 1 ≤ K := by unfold K scaleK; omega
  have hKR : K ≤ R := Nat.le_mul_of_pos_right K (by positivity)
  have hq : Q 0 = 0 := sub_self _
  have hqi : Function.Injective Q := fun _ _ h => σ.injective (hi (sub_left_inj.mp h))
  have hqe : ∀ i, (Q i).eval 0 = 0 := by simp [Q,shifted,he]
  have hqd : ∀ i, (Q i).natDegree ≤ d := by
    intro i
    exact Polynomial.natDegree_sub_le _ _ |>.trans
      (max_le (le_sup (f := fun i => (P i).natDegree) (mem_univ (σ i)))
        (le_sup (f := fun i => (P i).natDegree) (mem_univ (σ 0))))
  have hdiff : ∀ i, i ≠ Fin.last k → (Q (Fin.last k) - Q i).natDegree = d := by
    intro i hn
    have hne : σ i ≠ j := hσ ▸ σ.injective.ne hn
    unfold Q shifted
    rw [sub_sub_sub_cancel_right,hσ]
    exact hj _ hne
  have ht : (Q (Fin.last k)).natDegree = d := by
    have hn : (0:Fin (k+1)) ≠ Fin.last k := by
      intro h
      have := congrArg Fin.val h
      simp [Fin.last] at this
      omega
    simpa only [hq,sub_zero] using hdiff 0 hn
  obtain ⟨C,c,hC,hc,A,hA,hbound⟩ := combine hg hk hd Q hq hqi hqe hqd ht hdiff R (hK.trans hKR)
  refine ⟨(K:ℝ)*C,c,max 16 (A^d),by positivity,hc,le_max_left _ _,?_⟩
  intro N hn f w _ hf hf1 hfn hw Y X
  have hN : 16 ≤ N := (le_max_left _ _).trans hn
  have hroot := root_spec hd hA ((le_max_right _ _).trans hn)
  have hY : A ≤ Y := hroot.1
  have hYp := hA.trans hY
  have hnx : N ≤ X := Nat.le_mul_of_pos_left N hK
  have hXp : 16 ≤ X := hN.trans hnx
  have hx : X ≤ R*Y^d := by
    change K*N ≤ K*2^d*Y^d
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hroot.2.2
  let M := fun i => lengthAt N X (σ i)
  have hm (i) : M i ≤ X := by unfold M lengthAt; split <;> omega
  have hm' (i) : N ≤ M i := by unfold M lengthAt; split <;> omega
  have hmx : X ≤ R * M (Fin.last k) := Nat.mul_le_mul hKR (hm' _)
  let S := ‖amount P N Y f w‖
  by_cases h0 : S = 0
  · change S ≤ _
    rw [h0]; positivity
  have hs : 0 < S := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let ρ := S / ((X:ℝ)*Y)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < (X:ℝ)*Y)).mpr
    exact (amount_norm hfn hw).trans (by gcongr)
  have heq : ρ*((X:ℝ)*Y) = S := div_mul_cancel₀ _ (by positivity)
  have hh := hbound X Y M (fun i => f (σ i)) (fun y => w y.toNat) ρ hY
    (hroot.2.1.trans hnx) hx hm (hN.trans (hm' _)) hmx
    (by simpa only [hσ] using hf) (by simpa only [hσ] using hf1)
    (fun i => hfn (σ i)) (fun y => hw _) hρ hρ1 (by
      rw [heq]
      exact le_of_eq (congrArg norm (amounts_eq hp rfl hroot.2.1 σ f w)))
  rw [hσ] at hh
  change S ≤ _
  rw [← heq]
  apply (mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (X:ℝ)*Y by positivity)).trans
  apply le_of_eq
  change _ = (N:ℝ)*Y*((K:ℝ)*C)*Real.exp (-c*m₀ X (f j))
  have heX : (X:ℝ) = (K:ℝ)*N := Nat.cast_mul K N
  rw [heX]
  ring

end Conjectures.Goldbach.Ogp07.Peluse.Varied
