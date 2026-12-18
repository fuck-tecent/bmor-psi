import Mathlib

open Set

namespace Shift18

private theorem mesh_drop {d : ℝ → ℝ} {x y h : ℝ} {n : ℕ}
    (hh : 0 < h) (hx : x ≤ y)
    (hstep : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, |p-q| ≤ h →
      d q ≤ d p + (1/250 : ℝ) - (q-p))
    (hn : y-x ≤ (n : ℝ)*h) :
    d y ≤ d x + (n : ℝ)/250 - (y-x) := by
  induction n generalizing y with
  | zero =>
    have he : y=x := by push_cast at hn; linarith
    subst y
    simp
  | succ n ih =>
    by_cases hc : y-x ≤ (n:ℝ)*h
    · have he := ih hx (fun p hp q hq => hstep p hp q hq) hc
      push_cast
      linarith
    · let z := x+(n:ℝ)*h
      have hz : x ≤ z := le_add_of_nonneg_right (by positivity)
      have hzy : z ≤ y := by dsimp [z]; linarith
      have he := ih hz (fun p hp q hq => hstep p ⟨hp.1,hp.2.trans hzy⟩
        q ⟨hq.1,hq.2.trans hzy⟩) (by dsimp [z]; linarith)
      have hsmall : |z-y| ≤ h := by
        rw [abs_of_nonpos (sub_nonpos.mpr hzy)]
        push_cast at hn
        dsimp [z]
        linarith
      have hd := hstep z ⟨hz,hzy⟩ y ⟨hx,le_rfl⟩ hsmall
      push_cast
      linarith

private theorem segment {d : ℝ → ℝ} {x y a : ℝ} (ha : 5 ≤ a)
    (hx : x ≤ y)
    (hstep : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y, |p-q| ≤ a/20 →
      d q ≤ d p + (1/250 : ℝ) - (q-p)) :
    d y ≤ d x + 1/250 - (9/10 : ℝ)*(y-x) := by
  have hpos : 0 < a/20 := by linarith
  let n := ⌈(y-x)/(a/20)⌉₊
  have hlo : (y-x)/(a/20) ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) < (y-x)/(a/20)+1 :=
    Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hx) hpos.le)
  have hdrop := mesh_drop hpos hx hstep ((div_le_iff₀ hpos).mp hlo)
  have hsmall : (n : ℝ)/250 ≤ (y-x)/10+1/250 := by
    have h' : (y-x)/(a/20) ≤ 25*(y-x) := by
      apply (div_le_iff₀ hpos).2
      have hh : 1 ≤ 25*(a/20) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh)]
    linarith
  linarith

private theorem upward_impossible {d : ℝ → ℝ} {x y a : ℝ} (ha : 5 ≤ a)
    (hx : x ≤ y) (hc : Continuous d)
    (hstep : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y,
      |d p| ≤ 4*a/5 → |d q| ≤ 4*a/5 → |p-q| ≤ a/20 →
      d q ≤ d p + (1/250 : ℝ) - (q-p))
    {lo hi : ℝ} (hlo : -(4*a/5) ≤ lo) (hhi : hi ≤ 4*a/5)
    (hsep : 1/250 < hi-lo) (hl : d x ≤ lo) (hr : hi ≤ d y) : False := by
  have hright : hi ∈ d '' Icc x y :=
    intermediate_value_Icc hx hc.continuousOn ⟨by linarith,hr⟩
  obtain ⟨z,hz,hzd⟩ := hright
  let T : Set ℝ := Icc x y ∩ d ⁻¹' {hi}
  have ht : IsCompact T := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have htn : T.Nonempty := ⟨z,hz,hzd⟩
  obtain ⟨z,hz,hfirst⟩ := ht.exists_isLeast htn
  have hxz : x ≤ z := hz.1.1
  have hzvalue : d z = hi := hz.2
  have hlimage : lo ∈ d '' Icc x z :=
    intermediate_value_Icc hxz hc.continuousOn
      ⟨hl,by linarith⟩
  obtain ⟨w,hw,hwd⟩ := hlimage
  let U : Set ℝ := Icc x z ∩ d ⁻¹' {lo}
  have hu : IsCompact U := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hun : U.Nonempty := ⟨w,hw,hwd⟩
  obtain ⟨w,hw,hlast⟩ := hu.exists_isGreatest hun
  have hwvalue : d w = lo := hw.2
  have hwz : w ≤ z := hw.1.2
  have hwle : x ≤ w := hw.1.1
  have hlevels (p : ℝ) (hp : p ∈ Icc w z) : lo ≤ d p ∧ d p ≤ hi := by
    constructor
    · by_contra! hbad
      have hnext := intermediate_value_Icc hp.2
        hc.continuousOn
        (show lo ∈ Icc (d p) (d z) from ⟨hbad.le,by linarith⟩)
      obtain ⟨u,hu',hud⟩ := hnext
      have hv := hlast ⟨⟨hwle.trans (hp.1.trans hu'.1),hu'.2⟩,hud⟩
      have hpu : p < u := lt_of_le_of_ne hu'.1 (by
        intro e
        rw [← e] at hud
        linarith)
      linarith [hp.1]
    · by_contra! hbad
      have hnext := intermediate_value_Icc (hwle.trans hp.1)
        hc.continuousOn
        (show hi ∈ Icc (d x) (d p) from ⟨by linarith,hbad.le⟩)
      obtain ⟨u,hu',hud⟩ := hnext
      have hv := hfirst ⟨⟨hu'.1,hu'.2.trans (hp.2.trans hz.1.2)⟩,hud⟩
      have hpu : u < p := lt_of_le_of_ne hu'.2 (by
        intro e
        rw [e] at hud
        linarith)
      linarith [hp.2]
  have hbound (p : ℝ) (hp : p ∈ Icc w z) : |d p| ≤ 4*a/5 :=
    abs_le.mpr ⟨hlo.trans (hlevels p hp).1,(hlevels p hp).2.trans hhi⟩
  have hseg := segment ha hwz (fun p hp q hq hh =>
    hstep p ⟨hwle.trans hp.1,hp.2.trans hz.1.2⟩
          q ⟨hwle.trans hq.1,hq.2.trans hz.1.2⟩
        (hbound p hp) (hbound q hq) hh)
  linarith

theorem central_short {d : ℝ → ℝ} {x y a : ℝ} (ha : 5 ≤ a) (hay : a ≤ 6)
    (hx : x ≤ y) (hc : Continuous d)
    (hl : |d x| ≤ 7*a/10) (hr : |d y| ≤ 7*a/10)
    (hstep : ∀ p ∈ Icc x y, ∀ q ∈ Icc x y,
      |d p| ≤ 4*a/5 → |d q| ≤ 4*a/5 → |p-q| ≤ a/20 →
      d q ≤ d p + (1/250 : ℝ) - (q-p)) : y-x < 10 := by
  have hh (p : ℝ) (hp : p ∈ Icc x y) : |d p| ≤ 4*a/5 := by
    rcases abs_le.mp hl with ⟨hl₁,hl₂⟩
    rcases abs_le.mp hr with ⟨hr₁,hr₂⟩
    refine abs_le.mpr ⟨?_,?_⟩
    · by_contra! hn
      exact upward_impossible ha hp.2 hc
        (fun u hu v hv => hstep u ⟨hp.1.trans hu.1,hu.2⟩ v ⟨hp.1.trans hv.1,hv.2⟩)
        (lo := -(4*a/5)) (hi := -(7*a/10))
        le_rfl (by linarith) (by linarith) hn.le hr₁
    · by_contra! hn
      exact upward_impossible ha hp.1 hc
        (fun u hu v hv => hstep u ⟨hu.1,hu.2.trans hp.2⟩ v ⟨hv.1,hv.2.trans hp.2⟩)
        (lo := 7*a/10) (hi := 4*a/5) (by linarith) le_rfl (by linarith) hl₂ hn.le
  have hf := segment ha hx (fun p hp q hq => hstep p hp q hq (hh p hp) (hh q hq))
  linarith [(abs_le.mp hl).2,(abs_le.mp hr).1]

end Shift18
