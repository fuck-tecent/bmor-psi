import Conjectures.TwinPrimes.JointQuadraticPriceForTwoPairsWithLiveColumnWeights.Basics

namespace Joint
open Finset
noncomputable section
open scoped Classical

theorem ju_nonneg {R h C u d : ℝ} (G : good R h C) (hu : u ∈ unit) (hd : d ∈ unit) :
    0 ≤ basic R h C u 0 0 (1-d) := by
  let q : Fin 4 → ℝ := fun i => x 1 (1-d) i * y u 0 i
  have ho : ok 1 (1-d) u 0 q := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ⟨sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩,
      hu, ⟨le_rfl, zero_le_one⟩, ?_⟩
    intro i
    refine ⟨?_, le_rfl⟩
    fin_cases i
    · simpa [q, x, y] using hu.1
    · simp [q, x, y]
    · simpa [q, x, y] using mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hu.2)
    · simpa [q, x, y] using hd.1
  calc
    0 ≤ loss R h C u 0 q := G.2.2 _ _ _ _ _ ho
    _ = _ := by
      simp [loss, q, x, y, Fin.sum_univ_four, basic, row]
      ring

theorem ju_stationary {x a d : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hp : ∀ y ∈ unit, 0 ≤ a*(y-x)^2 + d*(y-x)) : d = 0 := by
  have hm : IsMinOn (fun y => a*(y-x)^2 + d*(y-x)) unit x := by
    intro y hy
    simpa using hp y hy
  have hl := hm.isLocalMin (Icc_mem_nhds hx.1 hx.2)
  have ht := (hasDerivAt_id' x).sub_const x
  have h := hl.hasDerivAt_eq_zero (((ht.pow 2).const_mul a).add (ht.const_mul d))
  simpa using h

theorem ju_cancel {s b R h C : ℝ} (P : Params s b R h C) (h' C' : ℝ) :
    basic R h' C' s 0 0 (1-b) = 0 := by
  have hr : m*(1-R) = 2*((1-s)*(1-b))*b := by
    rw [P.eqR]
    unfold m
    ring
  have he := P.equal
  unfold basic row at he ⊢
  linear_combination he - (h'-h)*hr - (C'-C)/4 * P.mult

theorem ju_strict {s b R h C : ℝ} (P : Params s b R h C) {h' : ℝ} (hh : h' ≤ 1) :
    0 < s^2 + b + (1-s)^2*(1-b) - m*(1+h') := by
  have hs : (0.49:ℝ) ≤ s := by linarith only [P.sb.1]
  have ht : (0.50:ℝ) ≤ 1-s := by linarith only [P.sb.2]
  have hb : (0.49:ℝ) ≤ 1-b := by linarith only [P.bb.2]
  have hs' : (0.49:ℝ)^2 ≤ s^2 := by gcongr
  have hq : (0.50:ℝ)^2 * 0.49 ≤ (1-s)^2*(1-b) := by gcongr
  unfold m
  linarith only [P.bb.1, hh, hs', hq]

theorem ju_stat1 {s b R h C : ℝ} (P : Params s b R h C) {h' C' : ℝ}
    (G : good R h' C') (hs : s ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ unit) :
    -2*(1-b)*b*(h'-h) - b*(C'-C) = 0 := by
  apply ju_stationary (a := (1-R)+(1-b)^2-R*(1-b)) hs
  intro u hu
  calc
    0 ≤ basic R h' C' u 0 0 (1-b) := ju_nonneg G hu hb
    _ = _ := by
      have h0 := ju_cancel P h' C'
      unfold basic row at h0 ⊢
      linear_combination h0 + (u-s)*P.stat1

theorem ju_stat2 {s b R h C : ℝ} (P : Params s b R h C) {h' C' : ℝ}
    (G : good R h' C') (hs : s ∈ unit) (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    2*(1-s)*(1-2*b)*(h'-h) - s*(C'-C) = 0 := by
  apply ju_stationary (a := 1+(1-s)^2-2*h'*(1-s)) hb
  intro d hd
  calc
    0 ≤ basic R h' C' s 0 0 (1-d) := ju_nonneg G hs hd
    _ = _ := by
      have h0 := ju_cancel P h' C'
      unfold basic row at h0 ⊢
      linear_combination h0 + (d-b)*P.stat2

theorem unique {s b R h C : ℝ} (P : Params s b R h C) :
    ∀ R' h' C', good R' h' C' → R' ≤ R ∧ (R'=R → h'=h ∧ C'=C) := by
  intro R' h' C' G
  have hs : s ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith only [P.sb.1], by linarith only [P.sb.2]⟩
  have hb : b ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith only [P.bb.1], by linarith only [P.bb.2]⟩
  have hs' : s ∈ unit := ⟨hs.1.le,hs.2.le⟩
  have hb' : b ∈ unit := ⟨hb.1.le,hb.2.le⟩
  constructor
  · have h₀ := ju_cancel P h' C'
    have he : basic R' h' C' s 0 0 (1-b) =
        (R-R')*(s^2+b+(1-s)^2*(1-b)-m*(1+h')) := by
      unfold basic row at h₀ ⊢
      linear_combination h₀
    have h₁ := ju_nonneg G hs' hb'
    rw [he] at h₁
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h₁ (ju_strict P G.2.1.2))
  · intro hR
    subst R'
    have h₁ := ju_stat1 P G hs hb'
    have h₂ := ju_stat2 P G hs' hb
    have he : -2*(1-b)*(h'-h) - (C'-C) = 0 := by
      apply (mul_eq_zero.mp (show b*(-2*(1-b)*(h'-h) - (C'-C)) = 0 by
        linear_combination h₁)).resolve_left hb.1.ne'
    have hd : 0 < 2*((1-s)*(1-2*b) + s*(1-b)) := by
      linarith only [P.mult, P.bb.2]
    have hh : h'-h = 0 := by
      apply (mul_eq_zero.mp (show 2*((1-s)*(1-2*b) + s*(1-b)) * (h'-h) = 0 by
        linear_combination h₂ - s*he)).resolve_left hd.ne'
    rw [hh] at he
    exact ⟨sub_eq_zero.mp hh, by linarith only [he]⟩

end
end Joint
