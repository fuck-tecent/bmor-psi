import Conjectures.Goldbach.Ogp02GowersShort.CharacterLines
import Conjectures.Goldbach.Ogp02GowersShort.DualStep
import Conjectures.Goldbach.Ogp02GowersShort.Fourier

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

theorem av_sum {I J : Type} (S : Finset I) (T : Finset J) (f : I → J → ℂ) :
    (𝔼 i ∈ S, ∑ j ∈ T, f i j) = ∑ j ∈ T, 𝔼 i ∈ S, f i j := by
  simp only [expect_eq_sum_div_card,← sum_div]
  rw [sum_comm]

def coeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ := 𝔼 x, f x * character k x

theorem coeff_bound {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (k : ZMod N) :
    ‖coeff f k‖ ≤ 1 := av_one (fun x _ => bound_mul (hf x) (character_norm k x).le)

theorem coeff_dft (f : ZMod N → ℂ) (k : ZMod N) :
    coeff f k = ZMod.dft f (-k) / (N:ℂ) := by
  rw [coeff,expect_eq_sum_div_card,card_univ,ZMod.card,ZMod.dft_apply]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_neg,neg_neg,mul_comm x,character,smul_eq_mul,mul_comm (f x)]

theorem coeff_inv (f : ZMod N → ℂ) (x : ZMod N) :
    f x = ∑ k, coeff f k * star (character k x) := by
  have hh := congrFun (ZMod.dft_dft f) (-x)
  have hn : (N:ℂ) ≠ 0 := NeZero.ne _
  rw [ZMod.dft_apply] at hh
  simp only [neg_neg,smul_eq_mul] at hh
  symm
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
  simp only [coeff_dft,Equiv.neg_apply,neg_neg,character,neg_mul,Complex.star_def,
    ← AddChar.map_neg_eq_conj,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff hn,mul_comm (f x),← hh]
  exact sum_congr rfl (fun i _ => by rw [mul_neg,neg_neg,mul_comm])

theorem coeff_parseval {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ k, ‖coeff f k‖^2 ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
  simp only [coeff_dft,Equiv.neg_apply,neg_neg,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [parseval,div_le_iff₀ (by positivity),one_mul,sq]
  apply mul_le_mul_of_nonneg_left _ hn.le
  calc
    _ ≤ ∑ _x : ZMod N, (1:ℝ) :=
      sum_le_sum fun x _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    _ = _ := by simp [ZMod.card]

theorem dual_two_avg (f : ZMod N → ℂ) (x : ZMod N) :
    dual 2 f x = 𝔼 u, 𝔼 v, star (f u) * star (f v) * f (u+v-x) := by
  rw [show 2 = 1+1 from rfl,dual_step]
  let e : ZMod N ≃ (Fin 1 → ZMod N) :=
    { toFun := fun h _ => h-x
      invFun := fun h => x + h 0
      left_inv := fun h => by simp
      right_inv := fun h => by funext i; fin_cases i; simp }
  symm
  refine Fintype.expect_equiv e _ _ (fun u => ?_)
  simp only [e,face,full,one_mul,star_av,mul_expect,star_mul',star_star]
  refine expect_congr rfl (fun v _ => ?_)
  change _ = star (f (x+(u-x))) * (star (f v) * f (v+(u-x)))
  rw [show x+(u-x) = u by abel,show v+(u-x) = u+v-x by abel,mul_assoc]

theorem dual_two_dft (f : ZMod N → ℂ) (x : ZMod N) :
    dual 2 f x = ∑ k, (star (coeff f k) * star (coeff f k) * coeff f k) * character k x := by
  rw [dual_two_avg]
  have h (u v : ZMod N) : star (f u) * star (f v) * f (u+v-x) =
      ∑ k, (star (f u * character k u) * star (f v * character k v) * coeff f k) *
        character k x := by
    rw [coeff_inv f (u+v-x),mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    have hg : character k (u+v-x) =
        character k u * character k v * star (character k x) := by
      rw [sub_eq_add_neg,character_add,character_add]
      simp only [character,mul_neg,AddChar.map_neg_eq_conj,Complex.star_def]
    rw [hg]
    simp only [star_mul',star_star]
    ring
  simp_rw [h,av_sum]
  refine sum_congr rfl (fun k _ => ?_)
  simp_rw [← expect_mul,← mul_expect]
  rw [← star_av,← expect_mul,← star_av]
  rfl

def spec (B : ℕ) (β : ℕ → ℂ) (t : ZMod N) : ℂ :=
  𝔼 b ∈ range B, β b * character t b

theorem spec_one (B : ℕ) {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (k : ZMod N) :
    ‖spec B β k‖ ≤ 1 :=
  av_one (fun b _ => bound_mul (hb b) (character_norm k b).le)

theorem bi_coeff (B a : ℕ) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (β : ℕ → ℂ) :
    ∃ k : ZMod N, ‖innerBi B 2 a f β‖ ≤ ‖coeff f k‖ * ‖spec B β ((a:ZMod N)*k)‖ := by
  let S := fun k : ZMod N => ‖coeff f k‖ * ‖spec B β ((a:ZMod N)*k)‖
  obtain ⟨k,_,hk⟩ := exists_max_image univ S univ_nonempty
  let c := fun j => star (coeff f j) * star (coeff f j) * coeff f j
  have he : innerBi B 2 a f β = ∑ j, c j * spec B β ((a:ZMod N)*j) := by
    unfold innerBi
    simp_rw [dual_two_dft,mul_sum,av_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [spec,mul_expect]
    refine expect_congr rfl (fun b _ => ?_)
    rw [character,character,show j*((a:ZMod N)*b) = (a:ZMod N)*j*b by ring]
    unfold c
    ring
  refine ⟨k,?_⟩
  rw [he]
  calc
    _ ≤ ∑ j, ‖c j * spec B β ((a:ZMod N)*j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖coeff f j‖^2 * S k := by
      refine sum_le_sum (fun j hj => ?_)
      refine le_trans (b:=‖coeff f j‖^2 * S j) (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (hk j hj) (sq_nonneg _))
      simp only [c,S,norm_mul,norm_star]
      ring
    _ ≤ S k := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by unfold S; positivity) (coeff_parseval hf)

end OGPWindow.High
