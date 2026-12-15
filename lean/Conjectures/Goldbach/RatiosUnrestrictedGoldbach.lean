import Mathlib
import Conjectures.Goldbach.GouDirichletRemovableMainTerm
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor

open Filter GouB2
open scoped Topology

namespace RatiosUnrestricted

/-- Move vertically into the height interval, even at either endpoint. -/
lemma vertical {a : ℂ} {H : ℝ} (hH : 0 < H) (ha : |a.im| ≤ H) :
    ∃ f : ℝ → ℂ, Tendsto f (𝓝[>] 0) (𝓝[≠] a) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (f r).re = a.re ∧ |(f r).im| ≤ H := by
  let f : ℝ → ℂ := fun r => a + (if 0 ≤ a.im then -(r : ℂ) else (r : ℂ)) * Complex.I
  have hc : Continuous f := by
    unfold f
    by_cases h : 0 ≤ a.im <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have hf : Tendsto f (𝓝[>] 0) (𝓝 a) := by
    simpa [f] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≠ a ∧ (f r).re = a.re ∧ |(f r).im| ≤ H := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hH)]
      with r hr hrH
    change 0 < r at hr
    change r < H at hrH
    obtain ⟨hl, hu⟩ := abs_le.mp ha
    by_cases h : 0 ≤ a.im
    · simp only [f, ite_eq_left h, Complex.add_im, Complex.add_re, Complex.mul_I_re,
        Complex.mul_I_im, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, neg_zero, add_zero, abs_le]
      refine ⟨fun e => ?_, trivial, by linarith, by linarith⟩
      have hi := congrArg Complex.im e
      simp at hi
      linarith
    · simp only [f, ite_eq_right h, Complex.add_im, Complex.add_re, Complex.mul_I_re,
        Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, abs_le]
      refine ⟨fun e => ?_, trivial, by linarith, by linarith⟩
      have hi := congrArg Complex.im e
      simp at hi
      linarith
  exact ⟨f, tendsto_nhdsWithin_iff.mpr ⟨hf, he.mono fun _ h => h.1⟩,
    he.mono fun _ h => h.2⟩

lemma sum_continuous (q : ℕ) [NeZero q] (a b s t : ℂ) (ha : a.re = 1 / 2) :
    ContinuousAt (fun z => Rsum q z b s t) a := by
  have hne : a ≠ 1 := by
    intro e
    rw [e, Complex.one_re] at ha
    norm_num at ha
  unfold Rsum
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro χ _
  exact ((χ.differentiableAt_LFunction a (.inl hne)).continuousAt.tendsto.mul
    tendsto_const_nhds).div_const _

noncomputable def ht (a b s t : ℂ) : ℝ :=
  max (max |a.im| |b.im|) (max |s.im| |t.im|)

lemma extend (q : ℕ) [NeZero q] (hq : 1 < q) (η : ℝ) (hη : 0 < η)
    (hη' : η ≤ 1 / 16) (K B : ℝ) (hB : 0 ≤ B) (a b s t : ℂ)
    (hbox : box q η a b s t)
    (h : ∀ z : ℂ, z + b ≠ 1 → box q η z b s t →
      ‖Rsum q z b s t - raw q z b s t‖ ≤ K * (1 + ht z b s t) ^ B) :
    ∃ V : ℂ, Mlim q a b s t V ∧ ‖Rsum q a b s t - V‖ ≤ K * (1 + ht a b s t) ^ B := by
  classical
  by_cases hab : a + b = 1
  · obtain ⟨V,hV⟩ := Conjectures.Goldbach.GouDirichletRemovableMainTerm
      q hq η hη hη' a b s t hbox hab
    have hM : Mlim q a b s t V := hV
    refine ⟨V, hM, ?_⟩
    unfold Mlim at hM
    rw [ite_eq_left hab] at hM
    obtain ⟨ha,hb,hs,ht',hheight⟩ := hbox
    rw [max_le_iff, max_le_iff] at hheight
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hH : 0 < 100 * Real.log (2 * (q : ℝ)) :=
      mul_pos (by norm_num) (Real.log_pos (by linarith))
    obtain ⟨f, hf, hfbox⟩ := vertical hH hheight.1.1
    have hfa := hf.mono_right nhdsWithin_le_nhds
    have hc : Continuous (fun z => K * (1 + ht z b s t) ^ B) := by
      apply continuous_const.mul
      apply Continuous.rpow_const _ (fun _ => Or.inr hB)
      unfold ht
      fun_prop
    have hl := (((sum_continuous q a b s t ha).tendsto.comp hfa).sub (hM.comp hf)).norm
    refine le_of_tendsto_of_tendsto hl (hc.continuousAt.tendsto.comp hfa) ?_
    filter_upwards [hfbox, hf.eventually self_mem_nhdsWithin] with r hr hne
    apply h (f r)
    · exact fun he => hne (add_right_cancel (he.trans hab.symm))
    · exact ⟨hr.1.trans ha,hb,hs,ht',max_le (max_le hr.2 hheight.1.2) hheight.2⟩
  · exact ⟨raw q a b s t, by simp [Mlim, hab], h a hab hbox⟩

end RatiosUnrestricted

theorem Conjectures.Goldbach.RatiosUnrestrictedGoldbach : (by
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
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        0 < ∑ m ∈ Finset.Icc 1 N, w m * w (N - m)) := by
  classical
  dsimp only
  intro ω hω hω' hRat hGRH
  have hRC : GouB2.RC ω := by
    obtain ⟨η₀,hη₀,B,hB,hRat⟩ := hRat
    refine ⟨min η₀ (1/16), lt_min hη₀ (by norm_num), B, hB, ?_⟩
    intro η hη hη' ε hε
    obtain ⟨hη₁,hη₂⟩ := lt_min_iff.mp hη'
    obtain ⟨C,hC,hbound⟩ := hRat η hη hη₁ ε hε
    refine ⟨C,hC,?_⟩
    intro q inst hq a b s t hbox
    refine RatiosUnrestricted.extend q hq η hη hη₂.le
      (C * (q : ℝ) ^ (1 - ω + ε)) B hB a b s t hbox ?_
    rintro z hzb ⟨hz,hb,hs,ht,hheight⟩
    exact hbound q hq z b s t hzb hz hb hs ht hheight
  obtain ⟨c,hc,N₀,hN₀,hfloor⟩ :=
    Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor ω hω hω' hRC hGRH
  refine ⟨N₀, ?_⟩
  intro N hN he
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine lt_of_lt_of_le (mul_pos hc hpos) ((hfloor N hN he).trans_eq ?_)
  rw [Finset.sum_filter]
  let w (p : ℕ) : ℝ := if p.Prime then Real.log (p : ℝ) else 0
  trans ∑ p ∈ Finset.range (N+1), w p * w (N-p)
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> by_cases hq : (N-p).Prime <;> simp [w, hp, hq]
  · symm
    change (∑ p ∈ Finset.Icc 1 N, w p * w (N-p)) = _
    apply Finset.sum_subset
    · intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hp).2)
    · intro p hp hn
      simp only [Finset.mem_range, Finset.mem_Icc] at hp hn
      have hz : p = 0 := by omega
      simp [hz,w]
