import Mathlib

namespace TF47
open Set Filter Topology

private lemma flatCell (I O : ℝ → ℝ) {M a b ε : ℝ}
    (ha : 0<a) (hi : AntitoneOn I (Ioi 0)) (ho : MonotoneOn O (Ioi 0))
    (hb : ∀ t, 0<t → I t ∈ Icc 0 M ∧ O t ∈ Icc 0 M)
    (n : ℕ) (he : 0<ε) (hl : ε < (b-a)/(2*((n:ℝ)+1))) :
    ∃ t : ℝ, a ≤ t-ε ∧ t+ε ≤ b ∧ I (t-ε)-I (t+ε) ∈ Icc 0 (2*M/((n:ℝ)+1)) ∧
      O (t+ε)-O (t-ε) ∈ Icc 0 (2*M/((n:ℝ)+1)) := by
  let x (k : ℕ) := a+2*ε*k
  let F (k : ℕ) := O (x k)-I (x k)
  have pos k : 0<x k := by unfold x; positivity
  have mono : Monotone x := by intro i j hij; unfold x; gcongr
  have last : x (n+1)<b := by
    unfold x
    push_cast
    linarith [(lt_div_iff₀ (by positivity)).mp hl]
  have cell : ∃ k ∈ Finset.range (n+1), F (k+1)-F k ≤ 2*M/((n:ℝ)+1) := by
    by_contra! h
    have ht := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) h
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub] at ht
    push_cast at ht
    rw [mul_div_cancel₀ _ (by positivity)] at ht
    unfold F at ht
    linarith [(hb _ (pos 0)).1.2,(hb _ (pos 0)).2.1,
      (hb _ (pos (n+1))).1.1,(hb _ (pos (n+1))).2.2]
  obtain ⟨k,hk,h⟩ := cell
  refine ⟨x k+ε,?_⟩
  rw [add_sub_cancel_right,show x k+ε+ε=x (k+1) by unfold x; push_cast; ring]
  have hI : I (x (k+1)) ≤ I (x k) := hi (pos k) (pos (k+1)) (mono (Nat.le_succ _))
  have hO : O (x k) ≤ O (x (k+1)) := ho (pos k) (pos (k+1)) (mono (Nat.le_succ _))
  unfold F at h
  refine ⟨?_,(mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans last.le,
    ⟨sub_nonneg.mpr hI,by linarith⟩,⟨sub_nonneg.mpr hO,by linarith⟩⟩
  exact le_add_of_nonneg_right (by positivity)

private lemma flatIndex {ε : ℕ → ℝ} (te : Tendsto ε atTop (𝓝 0)) {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, ε (ψ n) < (b-a)/(2*((n:ℝ)+1)) := by
  have he (n : ℕ) := eventually_atTop.1 (te.eventually_lt_const
    (div_pos (sub_pos.mpr hab) (show 0<2*((n:ℝ)+1) by positivity)))
  choose θ hθ using he
  refine ⟨fun n => n + ∑ k ∈ Finset.range (n+1), θ k,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro n
    rw [Finset.sum_range_succ θ (n+1)]
    omega
  intro n
  apply hθ
  dsimp only
  rw [Finset.sum_range_succ]
  omega


theorem flat (I O : ℕ → ℝ → ℝ) {M l r : ℝ} (hl : 0<l) (hr : l<r)
    (hi : ∀ j, AntitoneOn (I j) (Ioi 0)) (ho : ∀ j, MonotoneOn (O j) (Ioi 0))
    (hb : ∀ j t, 0<t → I j t ∈ Icc 0 M ∧ O j t ∈ Icc 0 M)
    {ε : ℕ → ℝ} (he : ∀ j, 0 < ε j) (te : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (t : ℕ → ℝ) (s a d : ℝ), StrictMono φ ∧ s ∈ Ioo l r ∧
      Tendsto t atTop (𝓝 s) ∧ (∀ j, l < t j - ε (φ j) ∧ t j + ε (φ j) < r) ∧
      Tendsto (fun j => I (φ j) (t j - ε (φ j))) atTop (𝓝 a) ∧
      Tendsto (fun j => I (φ j) (t j + ε (φ j))) atTop (𝓝 a) ∧
      Tendsto (fun j => O (φ j) (t j - ε (φ j))) atTop (𝓝 d) ∧
      Tendsto (fun j => O (φ j) (t j + ε (φ j))) atTop (𝓝 d) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨ψ,hψ,hε⟩ := flatIndex te hv
  choose t h₁ h₂ hI hO using fun n =>
    flatCell (I (ψ n)) (O (ψ n)) (hl.trans hu) (hi _) (ho _) (hb _) n (he _) (hε n)
  let F n := I (ψ n) (t n - ε (ψ n))
  let G n := O (ψ n) (t n - ε (ψ n))
  have hmem (n) : (t n,F n,G n) ∈ Icc u v ×ˢ (Icc 0 M ×ˢ Icc 0 M) := by
    refine ⟨⟨by linarith [h₁ n,he (ψ n)], by linarith [h₂ n,he (ψ n)]⟩,?_⟩
    exact hb _ _ ((hl.trans hu).trans_le (h₁ n))
  obtain ⟨⟨s,a,d⟩,hs,σ,hσ,hlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hmem
  rw [nhds_prod_eq,nhds_prod_eq] at hlim
  have hf : Tendsto (F ∘ σ) atTop (𝓝 a) := tendsto_fst.comp (tendsto_snd.comp hlim)
  have hg : Tendsto (G ∘ σ) atTop (𝓝 d) := tendsto_snd.comp (tendsto_snd.comp hlim)
  have h0 : Tendsto (fun n : ℕ => 2*M/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_zero,←mul_div_assoc,mul_one] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*M)
  have hdiff {A : ℕ → ℝ} (h : ∀ n : ℕ, A n ∈ Icc 0 (2*M/((n:ℝ)+1))) :
      Tendsto (A ∘ σ) atTop (𝓝 0) :=
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (h n).1) (fun n => (h n).2)).comp hσ.tendsto_atTop
  refine ⟨ψ ∘ σ,t ∘ σ,s,a,d,hψ.comp hσ,⟨hu.trans_le hs.1.1,hs.1.2.trans_lt hv'⟩,
    tendsto_fst.comp hlim,fun j => ⟨hu.trans_le (h₁ _),(h₂ _).trans_lt hv'⟩,hf,?_,hg,?_⟩
  · have h := hf.sub (hdiff (A:=fun n => F n - I (ψ n) (t n + ε (ψ n))) hI)
    rw [sub_zero] at h
    exact h.congr (fun n => sub_sub_cancel _ _)
  · have h := hg.add (hdiff (A:=fun n => O (ψ n) (t n + ε (ψ n))-G n) hO)
    rw [add_zero] at h
    exact h.congr (fun n => by simp [Function.comp_apply,G])
end TF47
