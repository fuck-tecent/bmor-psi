import Mathlib
import Main
import Conjectures.Goldbach.Ogp03IntervalOne

/-!
Pass directly from the arbitrary initial length estimates underlying
the short interval bound. In the negative case the positivity constraint
shortens the initial interval by exactly the absolute shift. Both lengths
are still at least half the real scale.
-/

open Filter Finset
open scoped Classical
noncomputable section
namespace Ogp

theorem initial {both : Bool} {r D K δ ε : ℝ} (hr : 1/2 ≤ r) (rate : Rate both r)
    (hd : 0 < D) (hk : 0 < K) (hd0 : 0 < δ) (hd1 : δ < 1)
    (he : 0 < ε) (he' : ε < 1/2) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → Raw f → Raw g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    requireAt both (Large L δ f) (Large L δ g) →
    (q : ℝ)/X * ‖corr (Icc 1 ⌊X⌋₊) h b q f g‖ ≤ C * L^(-r+ε) := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((nat_estimate hr rate hd hk hd0 hd1 he he').and
    (polylog_small (K:=K) (D:=D)))
  refine ⟨10,N,by norm_num,?_⟩
  intro X h b q f g hx hf hg hf1 hg1 L hh hb hq hq' hm
  obtain ⟨hnat,hx1,hl,h4,hs⟩ := hn X hx
  have hx0 := zero_lt_one.trans_le hx1
  have hdx : X/L^D ≤ X :=
    div_le_self hx0.le (Real.one_le_rpow hl hd.le)
  have hflo := Nat.floor_le hx0.le
  have hfhi := Nat.lt_floor_add_one X
  have hlen : ((1+⌊X⌋₊:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  obtain ⟨hh1,hsgn⟩ := sign_split hh
  have hm' : (h.natAbs:ℝ) ≤ L^K := by rw [shift_cast]; exact hb
  have hmax : (⌊X⌋₊:ℝ) ≤ 2*X := by linarith
  have ht : X/L^D/2 ≤ (⌊X⌋₊:ℝ) := by linarith
  rcases hsgn with hpos|hneg
  · have heq : Icc 1 ⌊X⌋₊ = Ico 1 (1+⌊X⌋₊) := by
      ext n
      simp only [mem_Icc,mem_Ico]
      omega
    rw [hpos,corr_plus _ _ _ _ _ _ hh1,heq]
    exact pay_final hx0 hq hmax hx1 (hnat 1 ⌊X⌋₊ h.natAbs q b f g le_rfl hlen ht
      hh1 hm' hq hq' hf hg hf1 hg1 hm)
  · let T := ⌊X⌋₊-h.natAbs
    have hw : ∀ n : ℕ, n ∈ Ico 1 (1+T) ↔ 0 < n ∧ n+h.natAbs ∈ Icc 1 ⌊X⌋₊ := by
      intro n
      simp only [T,mem_Ico,mem_Icc]
      omega
    have hl' : T ≤ ⌊X⌋₊ := Nat.sub_le _ _
    have ht' : X/L^D/2 ≤ (T:ℝ) := by
      have hs' : L^K * 4 ≤ X := hs
      have hsmall : h.natAbs ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
      unfold T
      rw [Nat.cast_sub hsmall]
      linarith
    have hmax' := (Nat.cast_le.mpr hl').trans hmax
    have hlen' := (Nat.cast_le.mpr (Nat.add_le_add_left hl' 1)).trans hlen
    rw [hneg,corr_minus _ _ _ _ _ _ _ hw]
    exact pay_final hx0 hq hmax' hx1 (hnat 1 T h.natAbs q (b-h.natAbs) g f le_rfl hlen' ht'
      hh1 hm' hq hq' hg hf hg1 hf1 hm.swap)

end Ogp
end
theorem Conjectures.Goldbach.Ogp03PrefixOne : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    ∀ D K δ ε : ℝ, 0 < D → 0 < K → 0 < δ → δ < 1 → 0 < ε → ε < 1/2 →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → B f → B g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    let M := fun F : ℕ → ℂ => ∀ p : ℕ, Nat.Prime p → Real.exp (L^(1-δ)) < (p : ℝ) → F p = -1
    (M f ∨ M g) → let H := X
    let S := Finset.Icc 1 ⌊X⌋₊
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C * L^(-1/2+ε)) := by
  dsimp only
  intro D K δ ε hd hk hd0 hd1 he he'
  simpa only [neg_div,Ogp.Raw,Ogp.Large,Ogp.requireAt,Bool.false_eq_true,↓reduceIte,Ogp.corr]
    using Ogp.initial le_rfl Ogp.rate_one hd hk hd0 hd1 he he'
