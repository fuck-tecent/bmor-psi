import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankGeometry
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankBilinear

/-! Reduction of the physical exponential sums on individual active boxes to
uniform estimates for bilinear sums with bounded coefficients. -/
namespace RivatSargos2001
open Finset
noncomputable section

def hbModeNorm (γ : ℝ) (X r H : ℕ) (a b : ℕ → ℂ) : ℝ :=
  ∑ h ∈ Ico H (2*H), ‖hbBilinear X (Ioc (X/2) r) a b (fun k => circlePhase ((h:ℝ)*(k:ℝ)^γ))‖

def hbUnit (X : ℕ) (a : ℕ → ℂ) := ∀ n ∈ Icc 1 X, ‖a n‖ ≤ 1

def hbFreeWeight (e : ℕ) (logarithmic : Bool) (n : ℕ) : ℂ :=
  if Nat.log 2 n=e then (if logarithmic then (Real.log n:ℂ) else 1) else 0

def hbTypeIInput (γ α : ℝ) (X r H : ℕ) (T : ℝ) : Prop :=
  ∀ (e : ℕ), (((X:ℝ)^(2*α) ≤ 65536*(2:ℝ)^e ∧ (2:ℝ)^e ≤ 32*(X:ℝ)^(1/3:ℝ)) ∨
      (X:ℝ)^((1-α)/2) ≤ 65536*(2:ℝ)^e) →
    ∀ (a : ℕ → ℂ), hbUnit X a → ∀ logarithmic : Bool, hbModeNorm γ X r H a (hbFreeWeight e logarithmic) ≤ T

def hbTypeIIInput (γ α : ℝ) (X r H : ℕ) (T : ℝ) : Prop :=
  ∀ (D : ℕ), 1 ≤ D → (X:ℝ)^α ≤ 65536*(D:ℝ) → (D:ℝ) ≤ 32*(X:ℝ)^(2*α) →
    ∀ (a b : ℕ → ℂ), hbUnit X a → hbUnit X b →
      (∀ n ∈ Icc 1 X, b n ≠ 0 → D ≤ n ∧ n ≤ 1024*D) → hbModeNorm γ X r H a b ≤ T

private theorem hb_mode_normalize (γ : ℝ) (X r H : ℕ) (a b : ℕ → ℂ) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) :
    hbModeNorm γ X r H a b = (P*Q)*hbModeNorm γ X r H (fun n => a n/(P:ℂ)) (fun n => b n/(Q:ℂ)) := by
  have hpc : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hqc : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold hbModeNorm
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  let F := fun k : ℕ => circlePhase ((h:ℝ)*(k:ℝ)^γ)
  have he : hbBilinear X (Ioc (X/2) r) a b F = ((P:ℂ)*(Q:ℂ))*hbBilinear X (Ioc (X/2) r)
      (fun n => a n/(P:ℂ)) (fun n => b n/(Q:ℂ)) F := by
    unfold hbBilinear
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    split_ifs
    · field_simp [hpc,hqc]
    · simp
  change ‖hbBilinear _ _ _ _ F‖ = _
  rw [he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hP,abs_of_pos hQ]

private theorem hb_mode_congr (γ : ℝ) (X r H : ℕ) (a b c : ℕ → ℂ)
    (he : ∀ n ∈ Icc 1 X, b n=c n) : hbModeNorm γ X r H a b=hbModeNorm γ X r H a c := by
  unfold hbModeNorm hbBilinear
  apply sum_congr rfl
  intro h _
  congr 1
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n hn
  rw [he n hn]

theorem hb_rank_norm_of_types {q X r H : ℕ} (hq : q ∈ Icc 1 5) (hX : 2 ≤ X) (hr : r ∈ Ioc (X/2) X)
    (ef : FactorTuple q q) {α γ T P : ℝ} (ha : 1/10 ≤ α) (ha' : α ≤ 1/6) (hT : 0 ≤ T) (hP : 1 ≤ P)
    (hc : ∀ (u : Finset (Fin (q+q))) (n : ℕ), n ∈ Icc 1 X → |hbCoeff (fifthRootCut X) ef u n| ≤ P)
    (hI : hbTypeIInput γ α X r H T) (hII : hbTypeIIInput γ α X r H T) :
    (∑ h ∈ Ico H (2*H), ‖rankBoxSum (fifthRootCut X) X (Ioc (X/2) r) ef
      (fun k => circlePhase ((h:ℝ)*(k:ℝ)^γ))‖) ≤ P^2*T := by
  let z := fifthRootCut X
  let K := Ioc (X/2) r
  have hK (k) (hk : k ∈ K) : 1 ≤ k ∧ k≤X := by
    have h := mem_Ioc.mp hk
    exact ⟨by omega,h.2.trans (mem_Ioc.mp hr).2⟩
  let A := fun (u : Finset (Fin (q+q))) (n : ℕ) => (hbCoeff z ef u n : ℂ)
  have hp := zero_lt_one.trans_le hP
  have hnorm (u : Finset (Fin (q+q))) : hbUnit X (fun n => A u n/(P:ℂ)) := by
    intro n hn
    dsimp [A]; rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hp,div_le_one hp]
    exact hc u n hn
  have hb (u : Finset (Fin (q+q))) :
      (∑ h ∈ Ico H (2*H), ‖rankBoxSum z X K ef (fun k => circlePhase ((h:ℝ)*(k:ℝ)^γ))‖) =
      hbModeNorm γ X r H (A uᶜ) (A u) := by
    unfold hbModeNorm
    exact sum_congr rfl fun h _ => congrArg norm (rank_box_bilinear z ef K hK _ u)
  have hi (i : Fin (q+q)) (hf : q ≤ i.val) (hg :
      ((X:ℝ)^(2*α) ≤ 65536*(2:ℝ)^(hbExp ef i) ∧ (2:ℝ)^(hbExp ef i) ≤ 32*(X:ℝ)^(1/3:ℝ)) ∨
      (X:ℝ)^((1-α)/2) ≤ 65536*(2:ℝ)^(hbExp ef i)) :
      hbModeNorm γ X r H (A {i}ᶜ) (A {i}) ≤ P^2*T := by
    let W := hbFreeWeight (hbExp ef i) (decide (i.val=q))
    have he : ∀ n ∈ Icc 1 X, A {i} n=W n := by
      intro n hn
      simp only [A,hb_singleton_free z ef i hf (mem_Icc.mp hn).1,W,hbFreeWeight,decide_eq_true_eq]
      split_ifs <;> simp
    rw [hb_mode_congr γ X r H _ _ _ he,hb_mode_normalize γ X r H _ _ hp zero_lt_one]
    simp only [mul_one,Complex.ofReal_one,div_one]
    have h := hI _ hg _ (hnorm ({i}ᶜ)) (decide (i.val=q))
    exact (mul_le_mul_of_nonneg_left h hp.le).trans (mul_le_mul_of_nonneg_right (by nlinarith : P ≤ P^2) hT)
  by_cases hex : ∃ k ∈ K, hbCoeff z ef univ k ≠ 0
  · obtain ⟨k,hk,hn⟩ := hex
    have hd : q+q≤10 := by have := (mem_Icc.mp hq).2; omega
    have hk' : k ∈ Ioc (X/2) X := mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(hK k hk).2⟩
    rcases hb_active_box_types ef (mem_Icc.mp hq).1 hd hX hk' hn ha ha' with
      ⟨u,h1,h2⟩|⟨i,hf,h1,h2⟩|⟨i,hf,h1⟩
    · rw [hb u,hb_mode_normalize _ _ _ _ _ _ hp hp,←sq]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg P)
      apply hII (hbHead ef u) (hbHead_pos ef u) h1 h2 _ _ (hnorm _) (hnorm _)
      intro n _ hn'
      have hne : hbCoeff z ef u n ≠ 0 := by intro h; simp [A,h] at hn'
      obtain ⟨hl,hu,_⟩ := hbCoeff_support z ef u hne
      have hd' := card_le_univ u
      simp only [Fintype.card_fin] at hd'
      exact ⟨hl,hu.trans (Nat.mul_le_mul_right _ (by exact (pow_le_pow_right₀ (by norm_num : 1≤(2:ℕ)) (hd'.trans hd))))⟩
    · rw [hb {i}]; exact hi i hf (Or.inl ⟨h1,h2⟩)
    · rw [hb {i}]; exact hi i hf (Or.inr h1)
  · have hz (k) (hk : k ∈ K) : hbCoeff z ef univ k=0 := by by_contra h; exact hex ⟨k,hk,h⟩
    have hzero (h : ℕ) : rankBoxSum z X K ef (fun k => circlePhase ((h:ℝ)*(k:ℝ)^γ))=0 := by
      rw [rank_box_convolution z ef K hK _ univ]
      simp only [compl_univ,hbCoeff,prod_empty,mul_one] at *
      exact sum_eq_zero fun k hk => by rw [hz k hk]; simp
    change (∑ h ∈ Ico H (2*H), ‖rankBoxSum z X K ef _‖) ≤ _
    simp only [hzero,norm_zero,sum_const_zero]
    positivity

end
end RivatSargos2001
