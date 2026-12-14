import Conjectures.Tfc.Tf022Part01.BoundedProfileOptimal
open TfcTf000 SmallSetInteraction MeasureTheory Filter Topology
namespace CriticalScale
theorem critical_density_optimal {N : ℕ} {α p r e : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 0<p) (hr2 : 2<r) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ n, r<q n)
    {u : ℕ → Profile N} (hg : ∀ n, IsGroundState ⟨N,α,p,q n⟩ (u n))
    (he : Tendsto (fun n => energy ⟨N,α,p,q n⟩ (u n)) atTop (𝓝 e))
    (f : Profile N) (hm : Measurable f) (hb : ∀ x, 0≤f x ∧ f x≤1) :
    let t := 2*(N:ℝ)/((N:ℝ)+α)
    let J := ∫ x, (f x)^t
    Integrable (fun x => (f x)^t) volume → 0<J → (2*p*N/α)*e=J →
    (∀ x, Integrable (fun y => rieszKernel N α (x-y)*f y) volume) →
    Integrable (fun x => densityPotential N α f x * f x) volume →
    (∫ x, densityPotential N α f x*f x) ≤ J := by
  intro t J hi hJ hc hrow hout
  let b := fun x => (f x)^p⁻¹
  have hpos x : 0≤b x := Real.rpow_nonneg (hb x).1 _
  have hcap x : |b x|≤1 := by
    rw [abs_of_nonneg (hpos x)]
    exact Real.rpow_le_one (hb x).1 (hb x).2 (inv_pos.mpr hp).le
  have hpr : p⁻¹*r=t := by dsimp [t]; rw [hr]; field_simp <;> ring
  have hbp : absPow p b=f := by
    funext x
    change |b x|^p=f x
    rw [abs_of_nonneg (hpos x)]
    exact Real.rpow_inv_rpow (hb x).1 hp.ne'
  have hbr : absPow r b=fun x => (f x)^t := by
    funext x
    change |b x|^r=_
    rw [abs_of_nonneg (hpos x)]
    exact (Real.rpow_mul (hb x).1 _ _).symm.trans (congrArg (fun z : ℝ => (f x)^z) hpr)
  have hmass : localLq r b=J := congrArg (fun z : Profile N => ∫ x, z x) hbr
  have hrows (x) : Integrable (fun y => rieszKernel N α (x-y)*absPow p b y) (lebesgue N) := hbp ▸ hrow x
  have hh := bounded_profile_optimal hn ha han hp hr2 hr hq hqr hg he
    (b:=b) (hm.pow_const _).aestronglyMeasurable hcap (hbr ▸ hi) (hmass ▸ hJ)
    hrows (hbp ▸ hout) (hmass ▸ hc)
  rw [hmass] at hh
  change (∫ x, densityPotential N α (absPow p b) x*absPow p b x) ≤ J at hh
  rwa [hbp] at hh
end CriticalScale
