import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadGets
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadLinear

/-! The linear endpoint tests certify a uniform upper bound on the excess ratio. -/

noncomputable section
namespace Wang2.Tail.Quad
private def Lin (a b c t : ℝ) (x z f e r : ℕ) : Prop :=
  x*a + z*b + f*c + e*t ≤ (r:ℝ)/10^6

private theorem no_fail {a b c t : ℝ} (hf : fail a b c t)
    {n l : ℕ} (hn : n ≤ 2) (hl : l ≤ 4)
    (hg : Lin a b c t n 0 0 l 177450)
    (hr : Lin a b c t (if n = 0 then 0 else 1) 0 0 ((l+1)/2) 162550)
    (hr' : Lin a b c t (if n = 1 then 1 else 0) 0 0 (l % 2) 164900)
    (ht' : l ≤ 2 → Lin a b c t (2-n) 2 2 (6-l) 999840)
    (ha₁ : n = 0 → Lin a b c t 2 0 0 ((l+1)/2) 580020)
    (ha₂ : n = 0 → Lin a b c t 4 0 0 (l % 2) 999840)
    (hb₁ : Lin a b c t 1 2 0 ((l+1)/2) 580020)
    (hb₂ : Lin a b c t (2-n) 4 0 (l % 2) 999840)
    (hc₁ : Lin a b c t 1 1 2 ((l+1)/2) 580020)
    (hc₂ : Lin a b c t (2-n) 2 4 (l % 2) 999840) : False := by
  obtain ⟨_, hba, hcb, htc, ht, _, hd, _, A, hA, hA', hf⟩ := hf
  have hl' : l ≤ 6 := by omega
  apply hf
  refine gets n l hn hl hA hA' htc hcb hba ht (by linarith only [hd])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Lin] at hg ⊢; exact hg
  · split_ifs with h <;> norm_num [Lin,h] at hr ⊢ <;> exact hr
  · split_ifs with h <;> norm_num [Lin,h] at hr' ⊢ <;> exact hr'
  · norm_num [Lin,Nat.cast_sub hn,Nat.cast_sub hl'] at ht' ⊢; exact ht'
  · norm_num [Lin] at ha₁ ⊢; exact ha₁
  · norm_num [Lin] at ha₂ ⊢; exact ha₂
  · norm_num [Lin] at hb₁ ⊢; exact hb₁
  · norm_num [Lin,Nat.cast_sub hn] at hb₂ ⊢; exact hb₂
  · norm_num [Lin] at hc₁ ⊢; exact hc₁
  · norm_num [Lin,Nat.cast_sub hn] at hc₂ ⊢; exact hc₂

theorem safe_sound {i j k y n l : ℕ} {a b c t : ℝ}
    (hs : safe i j k y n l = true) (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (hf : fail a b c t) : 0.58002-a-b-c-3*t ≤ y/800*t := by
  by_contra! h
  have apply_lin {r s u v B : ℕ} (he : lin i j k y r s u v B = true) :
      Lin a b c t r s u v B := lin_sound ha hb hc h.le he
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc] at hs
  obtain ⟨hn, hl, hg, hr, hr', ht', ha₁, ha₂, hb₁, hb₂, hc₁, hc₂⟩ := hs
  exact no_fail hf hn hl (apply_lin hg) (apply_lin hr) (apply_lin hr')
    (fun h => apply_lin (ht'.resolve_left (not_lt.mpr h)))
    (fun h => apply_lin (ha₁.resolve_left (not_not.mpr h)))
    (fun h => apply_lin (ha₂.resolve_left (not_not.mpr h)))
    (apply_lin hb₁) (apply_lin hb₂) (apply_lin hc₁) (apply_lin hc₂)


private theorem cap_sound {i j k y : ℕ} {a b c t : ℝ} (hy : y ≤ 400)
    (he : 800 * U i j k ≤ y * (2 * U i j k + 17200) + 41280000)
    (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (hf : fail a b c t) : 0.58002-a-b-c-3*t ≤ y/800*t := by
  let d := 0.58002 - a - b - c
  have hU : 10^6*d ≤ U i j k := by
    have h : 580020 ≤ U i j k + lo i + lo j + lo k := by unfold U; omega
    have h' := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at h'
    dsimp [d]
    linarith only [ha.1, hb.1, hc.1, h']
  have h₁ := mul_le_mul_of_nonneg_left hU
    (show 0 ≤ 800 - 2*(y:ℝ) by
      have hy' : (y:ℝ) ≤ 400 := by exact_mod_cast hy
      linarith only [hy'])
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at h₂
  obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := hf
  have h₃ : 2*d + 0.0172 ≤ 7*t := by dsimp [d]; linarith only [hh]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 2400 + y)
  change d - 3*t ≤ y/800*t
  linarith only [h₁, h₂, h₄]

theorem valid_sound {i j k y n l : ℕ} {a b c t : ℝ}
    (hs : valid i j k y n l = true) (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (hf : fail a b c t) : 0.58002-a-b-c-3*t ≤ y/800*t := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨hy, h | h⟩
  · exact cap_sound hy h ha hb hc hf
  · exact safe_sound h ha hb hc hf

end Wang2.Tail.Quad
end
