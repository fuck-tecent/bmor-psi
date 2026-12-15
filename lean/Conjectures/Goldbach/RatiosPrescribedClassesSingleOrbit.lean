import Mathlib
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor

open Filter GouB2
open scoped Topology

namespace Conjectures.Goldbach.RatiosPrescribedClassesSingleOrbit_aux

/-- Approach the given height from inside the closed interval, including at either endpoint. -/
theorem approach {x H : ℝ} (hH : 0 < H) (hx : |x| ≤ H) :
    ∃ l : Filter ℝ, l.NeBot ∧ Tendsto (fun y => y) l (𝓝 x) ∧
      ∀ᶠ y in l, y ≠ x ∧ |y| ≤ H := by
  rcases lt_or_ge x H with h | h
  · refine ⟨𝓝[>] x, inferInstance, nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with y (hy : x < y) (hy' : y < H)
    exact ⟨hy.ne', abs_le.mpr ⟨(abs_le.mp hx).1.trans hy.le, hy'.le⟩⟩
  · have hl : -H < x := by linarith
    refine ⟨𝓝[<] x, inferInstance, nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)]
      with y (hy : y < x) (hy' : -H < y)
    exact ⟨hy.ne, abs_le.mpr ⟨hy'.le, hy.le.trans (abs_le.mp hx).2⟩⟩

noncomputable def height (a b s t : ℂ) : ℝ :=
  max (max |a.im| |b.im|) (max |s.im| |t.im|)

/-- Vary only the imaginary part of the first numerator and pass the inequality to the limit. -/
theorem extend_bound {q : ℕ} [NeZero q] {a b s t V : ℂ} {K B H : ℝ}
    (hB : 0 ≤ B) (hH : 0 < H) (hh : height a b s t ≤ H) (hab : a + b = 1)
    (hR : ContinuousAt (fun z => Rsum q z b s t) a)
    (hV : Tendsto (fun z => raw q z b s t) (𝓝[≠] a) (𝓝 V))
    (hoff : ∀ z : ℂ, z + b ≠ 1 → z.re = a.re → height z b s t ≤ H →
      ‖Rsum q z b s t - raw q z b s t‖ ≤ K * (1 + height z b s t) ^ B) :
    ‖Rsum q a b s t - V‖ ≤ K * (1 + height a b s t) ^ B := by
  unfold height at hh
  obtain ⟨⟨ha,hb⟩,hst⟩ := (max_le_iff.mp hh).imp_left max_le_iff.mp
  obtain ⟨l,hl,hy,he⟩ := approach hH ha
  let z := fun y : ℝ => (a.re : ℂ) + (y : ℂ) * Complex.I
  have hz : Tendsto z l (𝓝 a) := by
    have hz' : Continuous z := by unfold z; fun_prop
    have aux : Tendsto z l (𝓝 (z a.im)) := (hz'.tendsto a.im).comp hy
    rwa [show z a.im = a from Complex.re_add_im a] at aux
  have hne : ∀ᶠ y in l, z y ≠ a := by
    filter_upwards [he] with y hy'
    intro h
    exact hy'.1 (by simpa [z] using congrArg Complex.im h)
  have hz' : Tendsto z l (𝓝[≠] a) := tendsto_nhdsWithin_iff.mpr ⟨hz,hne⟩
  have hr : Continuous (fun w : ℂ => K * (1 + height w b s t) ^ B) := by
    apply continuous_const.mul
    apply Continuous.rpow_const _ (fun _ => Or.inr hB)
    unfold height
    fun_prop
  apply le_of_tendsto_of_tendsto ((hR.tendsto.comp hz).sub (hV.comp hz')).norm
    ((hr.tendsto a).comp hz)
  filter_upwards [he, hne] with y hy' hzy
  apply hoff (z y)
  · exact fun h => hzy (add_right_cancel (h.trans hab.symm))
  · simp [z]
  · exact max_le (max_le (by simpa [z] using hy'.2) hb) hst

def offDiagonal (ω : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, a + b ≠ 1 →
        a.re = 1 / 2 → b.re = 1 / 2 → s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        height a b s t ≤ 100 * Real.log (2 * (q : ℝ)) →
        ‖Rsum q a b s t - raw q a b s t‖ ≤
          C * (q : ℝ) ^ (1 - ω + ε) * (1 + height a b s t) ^ B

/-- Restrict the shift to the range of the removable singularity theorem. -/
theorem continued {ω : ℝ} (h : offDiagonal ω) : RC ω := by
  classical
  obtain ⟨η₀,h₀,B,hB,h⟩ := h
  refine ⟨min η₀ (1/16), lt_min h₀ (by norm_num), B, hB, ?_⟩
  intro η hη hη' ε hε
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hη'
  obtain ⟨C,hC,hc⟩ := h η hη h₁ ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq a b s t hbox
  obtain ⟨ha,hb,hs,ht,hh⟩ := hbox
  by_cases hab : a + b = 1
  · obtain ⟨V,hV⟩ := Conjectures.Goldbach.GouDirichletRemovableMainTerm
      q hq η hη h₂.le a b s t ⟨ha,hb,hs,ht,hh⟩ hab
    have hm : Mlim q a b s t V := hV
    refine ⟨V,hm,?_⟩
    unfold Mlim at hm
    rw [ite_eq_left hab] at hm
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hH : 0 < 100 * Real.log (2 * (q : ℝ)) :=
      mul_pos (by norm_num) (Real.log_pos (by linarith))
    refine extend_bound hB hH hh hab ?_ hm ?_
    · exact (interp_Rsum_differentiable_a q hq b s t a).continuousAt
    · intro z hzb hz hzh
      exact hc q hq z b s t hzb (hz.trans ha) hb hs ht hzh
  · exact ⟨raw q a b s t, by simp [Mlim, hab], hc q hq a b s t hab ha hb hs ht hh⟩

theorem small_mass {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 14 * Real.log (N : ℝ) ^ 2 < c * N := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((2 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).const_mul_left (14 : ℝ)).bound (half_pos hc)
  apply eventually_atTop.1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 0] with N hN hpos
  have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
  simp only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one, abs_of_pos hpos'] at hN
  exact (le_abs_self _).trans_lt (hN.trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self hc) hpos'))

open Finset

/-- If every pair has a summand at most six, the first summand lies in two sets of size at most seven. -/
theorem interior_pair (N : ℕ)
    (h : 14 * Real.log (N : ℝ) ^ 2 <
      ∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime),
        Real.log (p : ℝ) * Real.log ((N-p : ℕ) : ℝ)) :
    ∃ x y : ℕ, x + y = N ∧ x.Prime ∧ y.Prime ∧ 6 < x ∧ 6 < y := by
  let S := (range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime)
  by_contra hnone
  have hsub : S ⊆ range 7 ∪ (range 7).image (fun k => N-k) := by
    intro p hp
    obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
    have hle := mem_range.mp hm
    apply mem_union.mpr
    by_cases hsmall : p < 7
    · exact Or.inl (mem_range.mpr hsmall)
    have hs : N - p < 7 := by
      by_contra! hn
      exact hnone ⟨p,N-p,by omega,hp,hp',by omega,by omega⟩
    exact Or.inr (mem_image.mpr ⟨N-p,mem_range.mpr hs,by omega⟩)
  have hcard : S.card ≤ 14 :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add_left card_image_le _).trans (by simp)))
  apply h.not_ge
  calc
    _ ≤ ∑ _p ∈ S, Real.log (N : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hm,hp,hp'⟩ := mem_filter.mp hp
      have hle := mem_range.mp hm
      rw [sq]
      exact mul_le_mul (Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast (show p ≤ N by omega)))
        (Real.log_le_log (by exact_mod_cast hp'.pos) (by exact_mod_cast Nat.sub_le N p))
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

def smallMod (q : ℕ) : Prop := q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6

theorem unit_cases {q x : ℕ} (hq : smallMod q) (hx : x.Coprime q) :
    x % q = 1 ∨ x % q = q - 1 := by
  have hq0 : 0 < q := by unfold smallMod at hq; omega
  have hu : Nat.gcd (x % q) q = 1 := by rw [← Nat.gcd_rec]; exact hx.symm
  have h : ∀ i : Fin q, Nat.gcd i.val q = 1 → i.val = 1 ∨ i.val = q-1 := by
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  exact h ⟨x % q,Nat.mod_lt x hq0⟩ hu

/-- Every unit is congruent to one or minus one. For modulus four the extra condition forces a mixed pair. -/
theorem orbit {q a b x y : ℕ} (hq : smallMod q) (ha : a.Coprime q) (hb : b.Coprime q)
    (hx : x.Coprime q) (hy : y.Coprime q) (h4 : q = 4 → 4 ∣ x + y)
    (hs : (x+y) % q = (a+b) % q) : x % q = a % q ∨ y % q = a % q := by
  have A := unit_cases hq ha
  have B := unit_cases hq hb
  have X := unit_cases hq hx
  have Y := unit_cases hq hy
  have ht := hs
  rw [Nat.add_mod, Nat.add_mod a b] at ht
  rcases hq with rfl | rfl | rfl | rfl <;> omega

noncomputable def weight (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0

/-- Either orientation supplies a positive summand, and all other terms are nonnegative. -/
theorem positive {q a b N : ℕ} (hq : smallMod q)
    (ha : a.Coprime q) (hb : b.Coprime q)
    (h4 : q = 4 → 4 ∣ N) (hs : N % q = (a+b) % q)
    (h : 14 * Real.log (N : ℝ) ^ 2 <
      ∑ p ∈ (range (N+1)).filter (fun p => p.Prime ∧ (N-p).Prime),
        Real.log (p : ℝ) * Real.log ((N-p : ℕ) : ℝ)) :
    0 < ∑ m ∈ Icc 1 N, (if m % q = a % q then weight m * weight (N-m) else 0) := by
  obtain ⟨x,y,rfl,hx,hy,hx6,hy6⟩ := interior_pair N h
  have hq' : q ≠ 0 ∧ q ≤ 6 := by unfold smallMod at hq; omega
  have hw (p : ℕ) : 0 ≤ weight p := by
    unfold weight
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have hp {p : ℕ} (h : p.Prime) : 0 < weight p := by
    rw [weight, ite_eq_left h]
    exact Real.log_pos (by exact_mod_cast h.one_lt)
  refine sum_pos' (fun m _ => ite_nonneg (mul_nonneg (hw _) (hw _)) le_rfl) ?_
  rcases orbit hq ha hb (Nat.coprime_of_lt_prime hq'.1 (hq'.2.trans_lt hx6) hx)
    (Nat.coprime_of_lt_prime hq'.1 (hq'.2.trans_lt hy6) hy) h4 hs with hxa | hya
  · refine ⟨x,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [ite_eq_left hxa, Nat.add_sub_cancel_left]
    exact mul_pos (hp hx) (hp hy)
  · refine ⟨y,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [ite_eq_left hya, Nat.add_sub_cancel]
    exact mul_pos (hp hy) (hp hx)

end Conjectures.Goldbach.RatiosPrescribedClassesSingleOrbit_aux

open Conjectures.Goldbach.RatiosPrescribedClassesSingleOrbit_aux

theorem Conjectures.Goldbach.RatiosPrescribedClassesSingleOrbit : (by
  classical
  exact let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let Mq := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1 - b) (1 - a) s t
    ∀ ω : ℝ, 0 < ω → ω ≤ 1 / 2 →
      (∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q →
        ∀ (a b s t : ℂ), a + b ≠ 1 → a.re = 1 / 2 → b.re = 1 / 2 → s.re = 1 / 2 + η → t.re = 1 / 2 + η →
          max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) →
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - Mq q a b s t‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B) →
      (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2) →
      ∀ (q : ℕ) [NeZero q], (q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 6) →
      ∀ a b : ℕ, a < q → b < q → Nat.Coprime a q → Nat.Coprime b q →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → (q = 4 → 4 ∣ N) → N % q = (a + b) % q →
        0 < ∑ m ∈ Finset.Icc 1 N, (if m % q = a % q then w m * w (N - m) else 0)) := by
  classical
  dsimp only
  intro ω hω hω' hOff hGRH q _ hq a b _ _ ha hb
  obtain ⟨c,hc,N₀,_,hmain⟩ :=
    Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor ω hω hω' (continued hOff) hGRH
  obtain ⟨N₁,h₁⟩ := small_mass hc
  refine ⟨max N₀ N₁,?_⟩
  intro N hN he h4 hs
  obtain ⟨hN₀,hN₁⟩ := max_le_iff.mp hN
  exact positive hq ha hb h4 hs ((h₁ N hN₁).trans_le (hmain N hN₀ he))
