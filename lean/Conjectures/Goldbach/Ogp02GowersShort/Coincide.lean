import Conjectures.Goldbach.Ogp02GowersShort.DualDFT
import Conjectures.Goldbach.Ogp02GowersShort.Dirichlet

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open OGPWindow.Arc

variable {N : ℕ} [NeZero N]

theorem common_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ),
      (1/D)^2 ≤ meanA A (fun a => ‖coeff (V a) (k a)‖ *
        ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖) := by
  choose k hk using fun a => bi_coeff B a (hV a) β
  let c := fun a => if mark A a then coeff (V a) (k a) else 0
  let F := fun a => c a * spec B β ((a:ZMod N)*k a)
  let S := range (2*A)
  obtain ⟨u,hu,he⟩ := abs_mean S F
  have h₀ : 1/D ≤ 𝔼 a ∈ S, ‖F a‖ := by
    refine h.trans (expect_le_expect ?_)
    intro a _
    by_cases hm : mark A a
    · simpa only [F,c,ite_eq_left hm,norm_mul] using hk a
    · simp [F,c,hm]
  let v := fun a => u a * c a
  have hv (a : ℕ) : ‖v a‖ ≤ 1 := by
    refine bound_mul (hu _) ?_
    unfold c
    split
    · exact coeff_bound (hV _) _
    · simp
  let w := fun a b : ℕ => v a * addPhase (a*fraction (k a)*b)
  have h₁ : 1/D ≤ ‖𝔼 a ∈ S, 𝔼 b ∈ range B, β b * w a b‖ := by
    refine h₀.trans (le_of_eq (he.trans ?_))
    congr 1
    refine expect_congr rfl (fun a _ => ?_)
    unfold F spec
    rw [mul_expect,mul_expect]
    exact expect_congr rfl (fun b _ => by rw [dilate_rep]; unfold w v; ring)
  have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/D) h₁ 2).trans
    (av_pair (range B) S β w (fun _ _ => hb _))
  rw [expect_comm] at hp
  obtain ⟨a₀,_,hz⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr (by omega : 2*A ≠ 0)) hp
  let ψ := (a₀:ℝ)*fraction (k a₀)
  refine ⟨k,ψ,hz.trans (expect_le_expect ?_)⟩
  intro a _
  have hw (b : ℕ) : w a b * star (w a₀ b) =
      v a * star (v a₀) * addPhase ((a*fraction (k a)-ψ)*b) := by
    unfold w ψ
    rw [sub_mul,sub_eq_add_neg,phase_add,phase_conj,star_mul]
    ring
  simp_rw [hw]
  rw [← mul_expect,norm_mul,norm_mul,norm_star]
  by_cases hm : mark A a
  · rw [ite_eq_left hm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_of_le_one_right (norm_nonneg _) (hv a₀)).trans ?_
    unfold v c
    rw [ite_eq_left hm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu a)
  · simp [hm,v,c]

theorem select_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hB : 0 < B) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ) (P : ℕ → Prop) (j : ℕ → ℤ),
      (∀ a, P a → mark A a) ∧
      (∀ a, P a → 1/(4*D^2) ≤ ‖coeff (V a) (k a)‖) ∧
      (∀ a, P a → |fraction (k a) - ((j a:ℝ)/a + ψ*recip a)| ≤ 4*D^2/(A*B:ℝ)) ∧
      1/(4*D^2) ≤ size A (fun a x => V a x * wave P k a x) := by
  obtain ⟨k,ψ,h₀⟩ := common_test hA hV hD hb h
  let R := 4*D^2
  let c := fun a => ‖coeff (V a) (k a)‖
  let g := fun a : ℕ => ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖
  let P := fun a => mark A a ∧ 1/R ≤ c a ∧ 1/R ≤ g a
  have hp : 0 < R := by unfold R; positivity
  have h₁ (a) (ha : P a) : near (a*fraction (k a)-ψ) (R/B) :=
    geom_near hB hp ha.2.2
  choose! j hj using h₁
  refine ⟨k,ψ,P,j,(fun _ ha => ha.1),(fun _ ha => ha.2.1),?_,?_⟩
  · intro a ha
    have ha₀ : (0:ℝ) < a := by exact_mod_cast ha.1.1.pos
    have h₂ : 0 < (A:ℝ) := by exact_mod_cast hA
    have h₃ : (A:ℝ) ≤ a := by exact_mod_cast ha.1.2.1
    have eq : fraction (k a) - ((j a:ℝ)/a + ψ*recip a) =
        ((a:ℝ)*fraction (k a) - ψ - j a) / a := by unfold recip; field_simp; ring
    rw [eq,abs_div,abs_of_pos ha₀]
    refine (div_le_div_of_nonneg_right (hj a ha) ha₀.le).trans ?_
    rw [div_div,mul_comm (B:ℝ) (a:ℝ)]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by gcongr)
  · let W := fun a x => V a x * wave P k a x
    have hpiece (a) : (if mark A a then c a * g a else 0) ≤ ‖𝔼 x, W a x‖ + 1/R := by
      have hg : g a ≤ 1 := av_one (fun _ _ => (phase_norm _).le)
      have hc : c a ≤ 1 := coeff_bound (hV a) _
      have hp₁ : 0 ≤ 1/R := by positivity
      by_cases hm : mark A a
      · rw [ite_eq_left hm]
        by_cases hP : P a
        · have hv : ‖𝔼 x, W a x‖ = c a := by simp only [W,wave,ite_eq_left hP,c,coeff]
          rw [hv]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hg) (le_add_of_nonneg_right hp₁)
        have hcg : c a * g a ≤ 1/R := by
          by_cases hca : 1/R ≤ c a
          · have hga : g a < 1/R := lt_of_not_ge (fun hh => hP ⟨hm,hca,hh⟩)
            exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hga.le
          · exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (le_of_not_ge hca)
        exact hcg.trans (le_add_of_nonneg_left (norm_nonneg _))
      · rw [ite_eq_right hm]
        positivity
    have he : (1/D)^2 ≤ size A W + 1/R := by
      refine h₀.trans ((expect_le_expect (s:=range (2*A)) (fun i _ => hpiece i)).trans ?_)
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*A ≠ 0))]
      exact le_rfl
    have hid : (1/D)^2 = 4*(1/R) := by unfold R; field_simp
    change 1/R ≤ size A W
    linarith [show 0 ≤ 1/R by positivity]

end OGPWindow.High
