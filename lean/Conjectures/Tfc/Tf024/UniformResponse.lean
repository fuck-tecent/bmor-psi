import Conjectures.Tfc.Tf024.ScalarLimit
open Filter Set
open scoped Topology
namespace HardCap
theorem uniform_response {X : Type*} {v V : ℕ → X → ℝ} {a C : ℝ} {q : ℕ → ℝ}
    (ha : 0<a) (hq : Tendsto q atTop atTop) (hn : ∀ j x, 0≤v j x)
    (he : ∀ j x, V j x=(v j x)^a+(v j x)^(q j))
    (hb : ∀ᶠ j in atTop, ∀ x, V j x≤C)
    (hc : ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, v j x≤1+ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ∀ x, |v j x-min ((V j x)^(1/a)) 1|<ε := by
  intro ε hε
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose k hk x hx using h
  have hkt : Tendsto k atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun j hj => hj.trans (hk j)
  let t := fun j => v (k j) (x j)
  let w := fun j => V (k j) (x j)
  have ht : ∀ᶠ j in atTop, t j ∈ Icc 0 2 := by
    filter_upwards [hkt.eventually (hc 1 zero_lt_one)] with j hj
    exact ⟨hn _ _,by simpa only [one_add_one_eq_two] using hj (x j)⟩
  have hw : ∀ᶠ j in atTop, w j ∈ Icc 0 C := by
    filter_upwards [hkt.eventually hb] with j hj
    refine ⟨?_,hj _⟩
    dsimp [w]; rw [he]; exact add_nonneg (Real.rpow_nonneg (hn _ _) _) (Real.rpow_nonneg (hn _ _) _)
  obtain ⟨z,hz,s,hs,hsl⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  obtain ⟨W,_,r,hr,hrl⟩ := isCompact_Icc.tendsto_subseq' (hs.tendsto_atTop.eventually hw).frequently
  let m := s ∘ r
  have hmt : Tendsto m atTop atTop := hs.tendsto_atTop.comp hr.tendsto_atTop
  have hvlim : Tendsto (fun j => t (m j)) atTop (𝓝 z) := hsl.comp hr.tendsto_atTop
  have hwlim : Tendsto (fun j => w (m j)) atTop (𝓝 W) := hrl
  have hz1 : z≤1 := by
    by_contra! hgt
    have hh := (hkt.comp hmt).eventually (hc ((z-1)/2) (by linarith))
    have hle := le_of_tendsto hvlim (hh.mono fun j hj => hj (x (m j)))
    linarith
  have hlaw := scalar_limit ha hz.1 hz1 hvlim (fun j => hn _ _) (hq.comp (hkt.comp hmt))
    (by simpa only [w,t,he,Function.comp_apply] using hwlim)
  have hcl := (hwlim.rpow_const (Or.inr (one_div_pos.mpr ha).le)).min (tendsto_const_nhds (x:=1))
  have hab : Tendsto (fun j => |t (m j)-min ((w (m j))^(1/a)) 1|) atTop (𝓝 0) := by
    simpa only [←hlaw,sub_self,abs_zero] using (hvlim.sub hcl).abs
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hab (fun j => hx (m j)))) hε
end HardCap
