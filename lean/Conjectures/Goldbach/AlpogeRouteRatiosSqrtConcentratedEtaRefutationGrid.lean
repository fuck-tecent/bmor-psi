import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz

/-!
# A short-window grid certificate

The nearest point is chosen by rounding the normalized coordinate. Group
the conductor estimates before using the half-cell radius. Only the given
one-sided comparison is needed for the adaptive window.
-/

open Set
namespace ShortWindowGrid

theorem nearest {l h u : ℝ} (hl : l < h) {n : ℕ} (hn : 0 < n)
    (hu : u ∈ Icc l h) :
    ∃ k : ℕ, k ≤ n ∧ l + (h-l)*(k : ℝ)/(n : ℝ) ∈ Icc l h ∧
      |u - (l + (h-l)*(k : ℝ)/(n : ℝ))| ≤ (h-l)/(2*(n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd := sub_pos.mpr hl
  let t := (u-l)*(n:ℝ)/(h-l)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) hn'.le) hd.le
  have ht' : t ≤ (n:ℝ) := by
    unfold t
    rw [div_le_iff₀ hd]
    nlinarith [hu.2]
  let k := ⌊t+1/2⌋₊
  have hk₁ : (k:ℝ) ≤ t+1/2 := Nat.floor_le (by positivity)
  have hk₂ : t+1/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ n := by
    by_contra! hh
    have : (n:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hh
    linarith
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  refine ⟨k, hk, ⟨by exact le_add_of_nonneg_right (by positivity), ?_⟩, ?_⟩
  · rw [← le_sub_iff_add_le', div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left hk' hd.le
  · have hdist : |t-(k:ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have eq : u - (l + (h-l)*(k:ℝ)/(n:ℝ)) = (t-(k:ℝ))*((h-l)/(n:ℝ)) := by
      dsimp [t]
      field_simp
      ring
    rw [eq, abs_mul, abs_of_pos (div_pos hd hn')]
    exact (mul_le_mul_of_nonneg_right hdist (by positivity : 0 ≤ (h-l)/(n:ℝ))).trans_eq
      (by ring)

theorem exclude {l h P δ c : ℝ} {n : ℕ} (hl : l < h) (hn : 0 < n)
    (s : Finset ℕ) (r : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (E : ℝ → ℝ)
    (hc : 0 ≤ c)
    (hF : ∀ q ∈ s, ∀ u ∈ Icc l h, ∀ v ∈ Icc l h,
      |r u * F q u - r v * F q v| ≤ |u-v| * K q)
    (he : ∀ u ∈ Icc l h, E u ≤ r u * c * (∑ q ∈ s, F q u) + δ)
    (hg : ∀ k ≤ n, let v := l+(h-l)*(k:ℝ)/(n:ℝ)
      P + r v*c*(∑ q ∈ s, F q v) + δ + c*(∑ q ∈ s, K q)*(h-l)/(2*(n:ℝ)) < 1/6) :
    ¬ ∃ u : ℝ, l ≤ u ∧ u ≤ h ∧ 1/6 ≤ P + E u := by
  rintro ⟨u, hlu, huh, hbad⟩
  have hu : u ∈ Icc l h := ⟨hlu,huh⟩
  obtain ⟨k,hk,hv,hd⟩ := nearest hl hn hu
  let v := l+(h-l)*(k:ℝ)/(n:ℝ)
  have hkpos (q : ℕ) (hq : q ∈ s) : 0 ≤ K q := by
    have h₀ := (abs_nonneg _).trans (hF q hq h (right_mem_Icc.mpr hl.le) l (left_mem_Icc.mpr hl.le))
    exact nonneg_of_mul_nonneg_right h₀ (abs_pos.mpr (sub_ne_zero.mpr hl.ne'))
  have hx : r u * (∑ q ∈ s, F q u) - r v * (∑ q ∈ s, F q v) ≤
      (h-l)/(2*(n:ℝ)) * (∑ q ∈ s, K q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    exact (le_abs_self _).trans ((hF q hq u hu v hv).trans
      (mul_le_mul_of_nonneg_right hd (hkpos q hq)))
  have hy := mul_le_mul_of_nonneg_left hx hc
  have hz : P + r v*c*(∑ q ∈ s, F q v) + δ + c*(∑ q ∈ s, K q)*(h-l)/(2*(n:ℝ)) < 1/6 := hg k hk
  apply (not_lt_of_ge hbad)
  refine lt_of_le_of_lt ?_ hz
  have hcost : r u*c*(∑ q ∈ s, F q u) - r v*c*(∑ q ∈ s, F q v) ≤
      c*(∑ q ∈ s, K q)*(h-l)/(2*(n:ℝ)) := by
    convert hy using 1 <;> ring
  linarith only [hcost, he u hu]

end ShortWindowGrid

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaRefutationGrid : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let prim := fun (q : ℕ) [NeZero q] =>
      Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let realForm := fun (q N : ℕ) [NeZero q] (R η θ : ℝ) =>
      (1-|θ|) * ∑ χ ∈ prim q, (χ (-1 : ZMod q)).re *
        ∑ j ∈ Finset.range 65,
          let x := Complex.exp (-((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ j R η θ
          let y := Complex.exp (((Real.pi*θ : ℝ) : ℂ)*Complex.I)*J q N χ (64-j) R η (-θ)
          (Nat.choose 64 j : ℝ)*(‖x+y‖^2-‖x-y‖^2)
    let Pmain := fun N : ℕ =>
      (Real.pi/8)*(N : ℝ)/(N.totient : ℝ)*
        (∫ u : ℝ in Set.Ioi (0 : ℝ), u^2*(w u).re)
    let R := fun (q : ℕ) (η : ℝ) =>
      80*Real.log (2*(q : ℝ))+440+(2 : ℝ)^40*Real.sqrt (2*(q : ℝ))/η^2
    let E := fun (N : ℕ) (η : ℝ) =>
      (N : ℝ)^(2*η)/(N.totient : ℝ)*(Real.exp 84/4)*
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          if hq : q = 0 then 0 else
            ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R q η) η θ)
    let mass := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℝ)
    let amp := fun (j : ℕ) (k : ℝ) =>
      (k+5/4)*(j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let slope := fun (j : ℕ) (k : ℝ) =>
      let p : ℕ := j+1
      ((p : ℝ)/(84*Real.exp 1))^p*(k+2)/4
    GRH →
      ∀ (N n : ℕ) (R0 : ℕ → ℝ) (δ : ℝ),
        4000000000000000000 ≤ N → Even N → 0 < n →
        (∀ q ∈ N.divisors.filter (fun q => 3 ≤ q), 0 ≤ R0 q) →
        let l : ℝ := (2 : ℝ)^(-24 : ℝ)
        let h : ℝ := 1/16
        let grid := fun k : ℕ => l+(h-l)*(k : ℝ)/(n : ℝ)
        let short := fun u : ℝ =>
          (N : ℝ)^(2*u)*(Real.exp 84/4)/(N.totient : ℝ)*
            (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
              if hq : q = 0 then 0 else
                ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R0 q) u θ)
        let bound := (Real.exp 84/4)/(N.totient : ℝ)*
          (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
            if hq : q = 0 then 0 else
              8*∑ χ ∈ @prim q ⟨hq⟩, ∑ j ∈ Finset.range 65,
                let k := @mass q ⟨hq⟩ χ (R0 q)
                (Nat.choose 64 j : ℝ)*slope j k*amp (64-j) k)
        (∀ u ∈ Set.Icc l h, E N u ≤ short u+δ) →
        (∀ k ≤ n, Pmain N+short (grid k)+δ+bound*(h-l)/(2*(n : ℝ)) < 1/6) →
        ¬ ∃ u : ℝ, l ≤ u ∧ u ≤ h ∧ 1/6 ≤ Pmain N+E N u) := by
  classical
  intro GRH point G P M D K m Z B T sinc w W J prim realForm Pmain R E mass amp slope
  intro hGRH N n R0 δ hN _ hn hR l h grid short bound hComp hGrid
  let s := N.divisors.filter (fun q => 3 ≤ q)
  let c := (Real.exp 84/4)/(N.totient : ℝ)
  let r := fun u : ℝ => (N : ℝ)^(2*u)
  let F := fun (q : ℕ) (u : ℝ) =>
    if hq : q = 0 then (0:ℝ) else
      ∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, @realForm q N ⟨hq⟩ (R0 q) u θ
  let L := fun q : ℕ =>
    if hq : q = 0 then (0:ℝ) else
      8*∑ χ ∈ @prim q ⟨hq⟩, ∑ j ∈ Finset.range 65,
        let k := @mass q ⟨hq⟩ χ (R0 q)
        (Nat.choose 64 j : ℝ)*slope j k*amp (64-j) k
  have hl : l < h := by
    dsimp only [l,h]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have heq (u : ℝ) : short u = r u * c * (∑ q ∈ s, F q u) := by
    dsimp only [short, F, s, c, r]
    rw [mul_div_assoc]
  have hc : 0 ≤ c := by unfold c; positivity
  have hF (q : ℕ) (hq : q ∈ s) (u : ℝ) (hu : u ∈ Set.Icc l h)
      (v : ℝ) (hv : v ∈ Set.Icc l h) :
      |r u * F q u - r v * F q v| ≤ |u-v| * L q := by
    have hq' : 3 ≤ q := (Finset.mem_filter.mp hq).2
    have hq₀ : q ≠ 0 := by omega
    let : NeZero q := ⟨hq₀⟩
    have hl₀ : 0 < l := by unfold l; positivity
    have ht := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEtaParityLipschitz
      hGRH q N hq' (by omega) (R0 q) u v (hR q hq) (hl₀.trans_le hu.1) hu.2
      (hl₀.trans_le hv.1) hv.2
    simp only [F, L, r, hq₀, dite_false]
    rw [← mul_assoc, mul_comm |u-v| (8:ℝ)]
    exact ht
  refine ShortWindowGrid.exclude (P := Pmain N) (δ := δ) hl hn s r F L (E N) hc hF ?_ ?_
  · intro u hu
    rw [← heq]
    exact hComp u hu
  · intro k hk
    dsimp only
    rw [← heq]
    exact hGrid k hk
