import Conjectures.Goldbach.Ogp02GowersShort.Coincide
import Conjectures.Goldbach.Ogp02GowersShort.Pass
import Conjectures.Goldbach.Ogp02GowersShort.Scale

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def Law (m l : ℕ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧
    ∀ {D : ℝ} {A B N : ℕ} [NeZero N], 16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N →
      ∃ H : ℕ, 0 < H ∧ (N:ℝ) ≤ D^K * H ∧
        ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) l V →
          (∀ b, ‖β b‖ ≤ 1) → 1/D ≤ bi A B (m+2) V β →
          ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ D^K ∧
            1/D^K ≤ profile A m H q V

theorem density_energy {A N H q : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ}
    {P : ℕ → Prop} {k : ℕ → ZMod N} {T U R e : ℝ}
    (hp : many A U P) (ha : ∀ a, P a → mark A a)
    (hk : ∀ a, P a → 1/T ≤ ‖coeff (V a) (k a)‖)
    (hn : ∀ a, P a → near (q*fraction (k a)) e)
    (ht : 0 < T) (hu : 0 < U) (hT : T ≤ R) (hU : U ≤ R) (hr : 16 ≤ R)
    (hh : 0 < H) (he : 0 ≤ e) (hs : 32*e*H ≤ 1) :
    1/R^4 ≤ profile A 0 H q V := by
  have hR : 0 < R := by linarith
  have h₁ : 1/R^4 ≤ (1/T/2)^2 * (1/U) := by
    have ht₁ := one_div_le_one_div_of_le ht hT
    have hu₁ := one_div_le_one_div_of_le hu hU
    refine le_trans (b:=(1/R/2)^2 * (1/R)) ?_ (by gcongr)
    field_simp
    linarith
  rw [energy_zero]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_)
  rw [mul_expect]
  refine expect_le_expect ?_
  intro a _
  by_cases h : P a
  · rw [ite_eq_left h,ite_eq_left (ha a h),mul_one]
    refine le_trans ?_ (energy_atom (g:=V a) hh he hs (hn a h))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hk _ h) (by norm_num)) _
  · rw [ite_eq_right h,mul_zero]
    split
    · exact energy_nonneg ..
    · exact le_rfl

theorem law_zero (l : ℕ) : Law 0 l := by
  let K := (l+1)*3*4^l*rankCost l*9 + (2*(2*(2^l)+4)*6+5)
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hN
  let F := D^(l+1)
  let T := 4*F^2
  let U := T^(4^l)
  let R := U^rankCost l
  have hp : 1 ≤ D := by linarith
  have hD : 0 < D := by linarith
  have hF : D ≤ F := le_self_pow₀ hp (by positivity)
  have hf : 16 ≤ F := hd.trans hF
  have hf₀ : 0 < F := by linarith
  have ht : F ≤ T := by unfold T; nlinarith
  have ht' : 16 ≤ T := hf.trans ht
  have hu : T ≤ U := le_self_pow₀ (by linarith) (by positivity)
  have hUR : U ≤ R := (rank_facts (l:=l) (ht'.trans hu)).2.2.2
  have hTR := hu.trans hUR
  have hr := ht'.trans hTR
  have hR : 0 < R := by linarith
  have hR₉ : R^9 ≤ D^K := by
    have h₁ : T ≤ F^3 := by
      unfold T
      linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg F)]
    calc
      _ ≤ ((F^3)^(4^l))^(rankCost l*9) := by
        unfold R U
        rw [pow_mul]
        gcongr
      _ = D^((l+1)*3*4^l*rankCost l*9) := by
        unfold F
        simp only [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hp (Nat.le_add_right ..)
  have hR₈ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 8 ≤ 9)).trans hR₉
  have hR₁ := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num : (8:ℕ) ≠ 0)).trans hR₈
  have hra := hR₁.trans ha
  have ha₁ : (16:ℝ) ≤ A := hr.trans hra
  have ha₀ : 0 < A := by exact_mod_cast (show (0:ℝ) < A by linarith)
  have han : (A:ℝ) ≤ N :=
    (le_self_pow₀ (by linarith) (by omega : K ≠ 0)).trans hN
  obtain ⟨H,hh,hh₁,hh₂⟩ := choose_length (by linarith : 2 ≤ R) ((hR₈.trans ha).trans han)
  refine ⟨H,hh,hh₂.trans (mul_le_mul_of_nonneg_right hR₉ (by positivity)),?_⟩
  intro V β hv hβ h
  have hf' := (one_div_le_one_div_of_le hD hF).trans h
  obtain ⟨k,ψ,P,j,hmark,hbig,hnear,hcorr⟩ := select_test ha₀ hb hv.bound hf₀ hβ hf'
  have hm : (2:ℝ)^l ≤ T := by
    apply le_trans _ ht
    unfold F
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ D) _).trans
      (pow_le_pow_right₀ hp (Nat.le_succ _))
  have hl : (l:ℝ) ≤ T := (show (l:ℝ) ≤ 2^l by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le).trans hm
  have he : 0 ≤ T/(A*B:ℝ) := by positivity
  have he' := small_enough (l:=l) ha₁ hb hab hN (Nat.le_add_left ..) (hTR.trans hra)
  obtain ⟨q,hq,hqr,hgood⟩ := squeeze_character k j hv hmark ht' hl hm hra he he' hnear hcorr
  have hqH : q*H ≤ N := by
    have hq₈ : (q:ℝ) ≤ R^8 :=
      hqr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num))
    exact_mod_cast (mul_le_mul_of_nonneg_right hq₈ (Nat.cast_nonneg (α:=ℝ) H)).trans hh₁
  refine ⟨q,hq,hqH,hqr.trans hR₁,?_⟩
  have hs := atom_length ha₀ hb hab hr hTR hh₁
  have h₄ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 4 ≤ 9)).trans hR₉
  refine (one_div_le_one_div_of_le (by positivity) h₄).trans ?_
  exact density_energy (k:=k) hgood (fun a hg => hmark a hg.1) (fun a hg => hbig a hg.1)
    (fun _ hg => hg.2) (by positivity) (by positivity) hTR hUR hr hh (by positivity) hs

end OGPWindow.High
