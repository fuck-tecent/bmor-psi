import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrFourier
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrSixFourier
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrHolder

namespace Tr

open Finset TrSix
open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

variable {M : ℕ} [NeZero M]

theorem nohit (f g : ZMod M → ℝ) (L : ZMod M) (u : ℤ)
    (h : ∀ x : ZMod M, f x = 0 ∨ g (L*x+u) = 0) :
    ∑ r, F g (-r) * F f (r*L) * phase r u = 0 := by
  have hz (x : ZMod M) :
      (∑ r : ZMod M, F g (-r) * ((f x : ℂ)*ch (r*L) x) * phase r u) = 0 := by
    calc
      _ = (f x : ℂ) * P (F g) (-(L*x+u)) := by
        unfold P
        rw [mul_sum]
        apply Fintype.sum_equiv (Equiv.neg (ZMod M))
        intro r
        have e : ch (r*L) x * phase r u = ch (-r) (-(L*x+u)) := by
          unfold ch phase
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        simp only [Equiv.neg_apply]
        rw [← e]
        ring
      _ = 0 := by
        rw [inversion]
        rcases h x with he | he <;> simp [he]
  have eq (r : ZMod M) : F g (-r) * F f (r*L) * phase r u =
      C (fun x => F g (-r) * ((f x : ℂ)*ch (r*L) x) * phase r u) := by
    change F g (-r) * C _ * phase r u = _
    rw [← Cmul]
    simp only [C, ← sum_mul,div_mul_eq_mul_div]
  simp_rw [eq]
  rw [← Csum _ (fun r x => F g (-r) * ((f x : ℂ)*ch (r*L) x) * phase r u)]
  simp [hz,C]

theorem avoid (f g : ZMod M → ℝ) (L : ZMod M) (a b c : ℤ) (T : ℕ)
    (h : ∀ t ∈ range T, ∀ x : ZMod M, f x = 0 ∨
      g (L*x+((a*(t:ℤ)^2+b*(t:ℤ)+c:ℤ) : ZMod M)) = 0) :
    ∑ r, F g (-r) * F f (r*L) * wave T a b c r = 0 := by
  unfold wave raw
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm, sum_eq_zero, zero_div]
  intro t ht
  exact nohit f g L _ (h t ht)

theorem detect (f g : ZMod M → ℝ) (L : ZMod M) (hl : IsUnit L)
    (a b c : ℤ) (T : ℕ) (ha : a ≠ 0) (ht : 0 < T)
    (hm : 6*(a.natAbs*T^2+b.natAbs*T) < M)
    {K δ : ℝ} (hd : 0 ≤ δ)
    (hf : (∑ r, ‖F f r‖^((9:ℝ)/4)) ≤ K)
    (hg : (∑ r, ‖F g r‖^((9:ℝ)/4)) ≤ K)
    (he : ∀ r, r ≠ 0 → ‖F g r‖ ≤ δ^8)
    (hmargin : δ*(K+K+10000*(M:ℝ)/(T:ℝ)^2) < E g * E f) :
    ∃ t ∈ range T, ∃ x : ZMod M, f x ≠ 0 ∧
      g (L*x+((a*(t:ℤ)^2+b*(t:ℤ)+c:ℤ) : ZMod M)) ≠ 0 := by
  classical
  by_contra hh
  have h := avoid f g L a b c T fun t h1 x =>
    or_iff_not_imp_left.mpr fun hx => by
      by_contra h2
      exact hh ⟨t,h1,x,hx,h2⟩
  let S := (univ : Finset (ZMod M)).erase 0
  have hb := holder S (fun r => F g (-r)) (fun r => F f (r*L)) (wave T a b c)
    hd (fun r hr => he _ (neg_ne_zero.mpr (mem_erase.mp hr).1))
  have hle {u : ZMod M → ℝ} {k : ℝ} (hu : ∀ r, 0 ≤ u r) (hs : ∑ r, u r ≤ k) :
      ∑ r ∈ S, u r ≤ k :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => hu _).trans hs
  have h1 : (∑ r ∈ S, ‖F g (-r)‖^((9:ℝ)/4)) ≤ K := by
    apply hle (fun _ => by positivity)
    refine le_trans (le_of_eq ?_) hg
    exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ (fun _ => rfl)
  have h2 : (∑ r ∈ S, ‖F f (r*L)‖^((9:ℝ)/4)) ≤ K := by
    apply hle (fun _ => by positivity)
    refine le_trans (le_of_eq ?_) hf
    obtain ⟨v,rfl⟩ := hl
    exact Fintype.sum_equiv (v.mulRight) _ _ (fun _ => rfl)
  have h3 := hle (fun _ => by positivity) (sixth (M:=M) T a b c ha ht hm)
  have hlt := lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1 h2) h3) hd)) hmargin
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod M))] at h
  have hz : wave T a b c (0 : ZMod M) = 1 := by
    simp [wave,raw,phase,ht.ne']
  rw [neg_zero,zero_mul,Fzero,Fzero,hz,mul_one] at h
  have eqn := eq_neg_of_add_eq_zero_right h
  dsimp [S] at hlt
  rw [eqn,norm_neg,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs] at hlt
  exact (not_lt_of_ge (le_abs_self _)) hlt

end Tr
