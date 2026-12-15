import Mathlib
import Conjectures.Goldbach.BealFourBox.B016
import Conjectures.Goldbach.BealFourBox.B011
import Conjectures.Goldbach.BealFourBox.C002
import Conjectures.Goldbach.BealFourBox.C003
import Conjectures.Goldbach.BealFourBox.W003

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Rate.Tactic
-- Copyright (c) 2018 Microsoft Corporation. All rights reserved.
-- Authors: Leonardo de Moura
section
section
namespace OAI.NumberTheory.Beal.Rate.Certified
open Real Ladder
private theorem capNat (g : Rate) {n : ℕ} (h : n ≤ g.n 1) :
    Fits g (n : ℝ) (.inter .nn (.below (.home 1))) := by
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [g.cast_n] at h'
  exact (Fits.natNN g n).inter ((Fits.home g 1 (by decide)).below h')
private theorem span (g : Rate) {x : ℝ} {b : ℤ} (h : Box.homeOK b)
    (h₀ : 0 ≤ x) (h₁ : x ≤ g.r b) :
    Fits g x (.inter .nn (.below (.home b))) :=
  (Fits.nn g x h₀).inter ((Fits.home g b h).below h₁)
private theorem both (g : Rate) {x : ℝ} (h : g.r (-1) ≤ x ∧ x ≤ g.r 1) :
    Fits g x (.inter (.above (.home (-1))) (.below (.home 1))) :=
  ((Fits.home g (-1) (by decide)).above h.1).inter ((Fits.home g 1 (by decide)).below h.2)
theorem oldFee (g : Rate) {h d t e : ℝ} {k : ℕ} (hk : k ≤ g.n 1)
    (hd : d ≤ g.r 1) (ht : t ≤ g.r 1) (he : e ≤ 1)
    (h₀ : 0 ≤ h) (h₁ : h ≤ g.r 12000) :
    h * (k * (2 * (3 / exp (g.r 49000)) * max 0 (g.r 510000 + (d / 2 + t + e)))) ≤
      g.r (-10000000) := by
  have y := Fits.home g 1 (by decide)
  have cost := (((y.below hd).div (Fits.lit g 2)).add (y.below ht)).add ((Fits.one g).below he)
  have upper := (Fits.zero g).max ((Fits.home g 510000 (by decide)).add cost)
  have sc := (Fits.lit g 2).mul ((Fits.lit g 3).div (Fits.home g 49000 (by decide)).exp)
  have lhs := (span g (by decide) h₀ h₁).mul ((capNat g hk).mul (sc.mul upper))
  exact lhs.le (Fits.home g (-10000000) (by decide)) (by decide +kernel)
theorem newFee (g : Rate) {x w d t e b a : ℝ} {k : ℕ} (hk : k ≤ g.n 1)
    (hb : g.r (-1) ≤ b) (hd : d ≤ g.r 1) (ht : t ≤ g.r 1) (he : e ≤ 1)
    (hx : x ∈ Set.Icc 0 (6 * a / b)) (ha : a = g.r (-1000000000)) (hw : w ≤ g.r 510000) :
    g.r (-10000000) + k * (2 * x * (w + (d / 2 + t + e))) ≤ g.r (-9000000) := by
  subst a
  have y := Fits.home g 1 (by decide)
  have cost := (((y.below hd).div (Fits.lit g 2)).add (y.below ht)).add ((Fits.one g).below he)
  have upper := ((Fits.home g 510000 (by decide)).below hw).add cost
  have gap := ((Fits.lit g 6).mul (Fits.home g (-1000000000) (by decide))).div
    ((Fits.home g (-1) (by decide)).above hb)
  have fx := (Fits.nn g x hx.1).inter (gap.below hx.2)
  have extra := (capNat g hk).mul (((Fits.lit g 2).mul fx).mul upper)
  exact ((Fits.home g (-10000000) (by decide)).add extra).le
    (Fits.home g (-9000000) (by decide)) (by decide +kernel)
theorem ready (g : Rate) {d u : ℝ} (hd : d ≤ g.r 12000) (hu : u ≤ g.r 1) :
    4 * (d + u) ≤ g.r 200000 ∧ d + u ≤ g.r 500000 := by
  have sum := ((Fits.home g 12000 (by decide)).below hd).add ((Fits.home g 1 (by decide)).below hu)
  exact ⟨((Fits.lit g 4).mul sum).le (Fits.home g 200000 (by decide)) (by decide +kernel),
    sum.le (Fits.home g 500000 (by decide)) (by decide +kernel)⟩
theorem margin (g : Rate) {h : ℝ} {k r : ℕ} (hk : k ≤ g.n 1) (hr : r ≤ g.n 1)
    (h₀ : 0 ≤ h) (h₁ : h ≤ g.r 12000) :
    6 * g.r (-1000000000) * (k * h + r) + g.r 40000 / g.r 200000 ∈
      Set.Icc 0 (g.r (-150000)) := by
  have base := ((capNat g hk).mul (span g (by decide) h₀ h₁)).add (capNat g hr)
  have first := ((Fits.lit g 6).mul (Fits.home g (-1000000000) (by decide))).mul base
  have rhs := first.add ((Fits.home g 40000 (by decide)).div (Fits.home g 200000 (by decide)))
  exact ⟨(Fits.zero g).le rhs (by decide +kernel),
    rhs.le (Fits.home g (-150000) (by decide)) (by decide +kernel)⟩
theorem clear (g : Rate) {c : ℝ} (hc : g.r (-1) ≤ c) :
    exp (-c * √(g.r 48000)) ≤ g.r (-1000000) := by
  have fc := (Fits.home g (-1) (by decide)).above hc
  exact (fc.neg.mul (Fits.home g 48000 (by decide)).sqrt).exp.le
    (Fits.home g (-1000000) (by decide)) (by decide +kernel)
theorem depth (g : Rate) {w h t x a : ℝ}
    (hw : g.r (-1) ≤ w ∧ w ≤ g.r 1) (hh : h ≤ g.r 12000)
    (ht : t ∈ Set.Icc 0 (g.r (-150000))) (ha : g.r (-1) ≤ a)
    (hx : x ≤ (2 / a) * (g.r 71000 - g.r 48000 + g.r (-1000000))) :
    4 * w * g.r (-1000000) * h + t * x ≤ g.r (-1) := by
  have left := (((Fits.lit g 4).mul (both g hw)).mul (Fits.home g (-1000000) (by decide))).mul
    ((Fits.home g 12000 (by decide)).below hh)
  have gap := ((Fits.home g 71000 (by decide)).sub (Fits.home g 48000 (by decide))).add
    (Fits.home g (-1000000) (by decide))
  have rate := Fits.home g (-1) (by decide)
  have fx := (((Fits.lit g 2).div (rate.above ha)).mul gap).below hx
  exact (left.add ((span g (by decide) ht.1 ht.2).mul fx)).le rate (by decide +kernel)
theorem ends (g : Rate) {x y d : ℝ}
    (hx : g.r (-1) ≤ x ∧ x ≤ g.r 1) (hy : g.r (-1) ≤ y ∧ y ≤ g.r 1) (hd : d ≤ g.r 1) :
    g.r 48000 ≤ g.r 49000 - log x ∧ g.r 70000 - log y + d ≤ g.r 71000 := by
  have first := (Fits.home g 49000 (by decide)).sub (both g hx).log
  have last := ((Fits.home g 70000 (by decide)).sub (both g hy).log).add
    ((Fits.home g 1 (by decide)).below hd)
  exact ⟨(Fits.home g 48000 (by decide)).le first (by decide +kernel),
    last.le (Fits.home g 71000 (by decide)) (by decide +kernel)⟩
theorem low (g : Rate) {d w v e : ℝ} (hd : d ∈ Set.Icc 0 (g.r (-150000)))
    (hw : g.r (-1) ≤ w ∧ w ≤ g.r 1) (hv : |v| ≤ g.r 1) (he : e ∈ Set.Icc (g.r (-1)) 1) :
    d * w - (w / g.r 200000) * (v + e) ≤ e := by
  have fe := ((Fits.home g (-1) (by decide)).above he.1).inter ((Fits.one g).below he.2)
  have fw := both g hw
  have fv := ((Fits.home g 1 (by decide)).below hv).abs_back
  have amt := (fw.div (Fits.home g 200000 (by decide))).mul (fv.add fe)
  exact (((span g (by decide) hd.1 hd.2).mul fw).sub amt).le fe (by decide +kernel)
theorem ceiling (g : Rate) {x y : ℝ} (hx : x ≤ g.r 12000) (hy : y ≤ g.r 12000) :
    x + y ≤ g.r 500000 := by
  have top := Fits.home g 12000 (by decide)
  exact ((top.below hx).add (top.below hy)).le (Fits.home g 500000 (by decide)) (by decide +kernel)
theorem taper (g : Rate) {e q : ℕ} {d w f : ℝ} (he : e ≤ g.n 1)
    (hq : g.n 10000000 ≤ q) (hd : d ≤ g.r 1) (hw : g.r (-1) ≤ w) (hf : f ≤ g.r (-10000000)) :
    e * (d * (g.r 500000 / q / 2 + (g.r 200000)^2 / g.r 500000 +
      2 * g.r (-1000000000) * g.r 500000) + 6 * g.r (-1000000000) * g.r 500000)
      + g.r 500000 / w * f ≤ g.r (-10000) := by
  have H := Fits.home g 500000 (by decide)
  have Q := Nat.cast_le (α := ℝ) |>.mpr hq
  rw [g.cast_n] at Q
  have fq := (Fits.home g 10000000 (by decide)).above Q
  have a := (H.div fq).div (Fits.lit g 2)
  have b := (Fits.home g 200000 (by decide)).sq.div H
  have eta := Fits.home g (-1000000000) (by decide)
  have c := ((Fits.lit g 2).mul eta).mul H
  have lhs := ((Fits.home g 1 (by decide)).below hd).mul ((a.add b).add c)
  have cost := (capNat g he).mul (lhs.add (((Fits.lit g 6).mul eta).mul H))
  have fee := (H.div ((Fits.home g (-1) (by decide)).above hw)).mul
    ((Fits.home g (-10000000) (by decide)).below hf)
  exact (cost.add fee).le (Fits.home g (-10000) (by decide)) (by decide +kernel)
end OAI.NumberTheory.Beal.Rate.Certified
end
end

-- OAI.NumberTheory.Beal.Calibration.Fee
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral
open Real NumberField Filter
variable {K : Type} [Field K] [NumberField K] (s : Input K)
theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  exact Rate.Certified.oldFee g hcard hdisc htheta hε S.h_nonneg hr.h_le
theorem eventually_fee [IsGalois ℚ K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank ℚ K * s.band.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (Module.finrank ℚ K),
    Rate.small s.band.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      Module.finrank ℚ K *
        (2 * ((S.P.angle.leaf s.band).width - 2 * s.band.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) ≤
      g.r (-9000000) := by
    exact Rate.Certified.newFee g hrank hlo hdisc htheta hε
      (S.P.angle.leaf_width_sub s.band) hr.eta hr.avg_width_le
  linear_combination err
end OAI.NumberTheory.Beal.Calibration.State
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open WindowPrice Spectral Calibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {s : Input K} (z : Scene s)
private theorem eventually_ready :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
    g hU hlow hfar q A _ S ε hr m hm hM
  exact {
    q_pos := hr.q_pos
    m_pos := hm
    dvd := hM
    basal x := (hr.d_bounds x).1
    top x := by rw [hr.top]; exact (Rate.Certified.ready g (hr.d_bounds x).2 hU).1
    ceil x := (Rate.Certified.ready g (hr.d_bounds x).2 hU).2
    len := hr.len
    low_le := by rw [hr.top]; exact hlow.trans (g.r_strictMono.monotone (by decide))
    far_le := by rw [hr.top]; exact hfar.trans (g.r_strictMono.monotone (by decide)) }
private theorem eventually_margin (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_n (Module.finrank ℚ K)] with g hcard hrank q A _ _ S ε hr
  unfold margin
  rw [hr.eta, hr.top]
  exact Rate.Certified.margin g hcard hrank S.h_nonneg hr.h_le
private def rangeOf (g : Rate) :=
  Echo.primes (g.r 48000) (g.r 71000)
private theorem eventually_disjoint :
    ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
  simp only [Finset.disjoint_left, mem_overPrimes]
  refine z.small.eventually_all.mpr fun v _ => ?_
  filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
  have hlo := (Echo.mem_primes.mp hv).1
  exact not_lt.mpr (hlo.trans h) (g.r_strictMono (by decide))
private theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
  obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
  filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
    Rate.small hc] with g hg hc'
  exact hg _ (Rate.Certified.clear g hc')
private theorem eventually_solvent (hp : PrimeEstimate.Result) (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
  filter_upwards [eventually_clear hp, eventually_margin s, Rate.both s.band.pos,
    Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.band.width_pos] with
    g hc hm hlo hhi hlen hw q A _ _ S ε hε hr
  have hm' := hm S hr
  have hd := hc.sum_depth s.band (w := g.r 71000) (g.r_strictMono.monotone (by decide))
  have herr :
      4 * s.band.width * g.r (-1000000) * S.h +
        margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
    exact (Rate.Certified.depth g hw hr.h_le hm' hlo.1 hd).trans hε
  have hr' := hr.sum_rebate hc (w := g.r 71000) ((Rate.Certified.ends g hhi hlo hlen).1) ((Rate.Certified.ends g hhi hlo hlen).2)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
  linear_combination hr' + herr
variable [IsGalois ℚ K]
private theorem eventually_balanced (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε →
        Balanced z S g ε := by
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, hchange, eventually_disjoint z,
    eventually_solvent hp s] with g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr
  exact {
    oldFee := (hold S hr hε.2).trans ((g.r_strictMono.monotone (by decide : (-10000000:ℤ) ≤ -1)).trans hε.1)
    fee := (hfee S hr hε.2).trans (add_le_add le_rfl ((g.r_strictMono.monotone (by decide : (-9000000:ℤ) ≤ -1)).trans hε.1))
    low v hv := by rw [hr.top]; exact Rate.Certified.low g (hm S hr) hlow (hc v hv) hε
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr⟩ }
theorem bound (hp : PrimeEstimate.Result) {C : TestPrice K}
    (hwarm : Source s C) (hcold : Calibrated s C) : s.Bound := by
  obtain ⟨z,hz⟩ := hwarm
  rw [bound_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q,A,_,_,S,m,hm,hM,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      ((eventually_ready z).and (eventually_balanced z hp)))).exists
  have hready := hrdy S hgood.toRegular hm hM
  obtain ⟨W,hrecord⟩ := hz S m _ hready
  have h : Settled z S g (r.r (-500)) m C W :=
    ⟨hready, hrecord, hgood, hbal S ⟨hε, by rw [← r.r_zero]; exact r.r_strictMono.monotone (by decide)⟩ hgood.toRegular⟩
  exact h.bound
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.NeutralSubstitution.Tile
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
private lemma refocus {W : World L.series} {c : Cut} {g : ℝ → ℝ}
    {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.RealizesProfile W c g x) (ht : W.Typed c.J x) :
    L.RealizesProfile W (.full c.J) g x := by
  refine ⟨ht, hx.floor, ?_⟩
  rw [ScaledModel.view_full, ← L.view_res (c := c)]
  exact (World.has_res c.le).mpr ⟨ht.map _, hx.has⟩
private abbrev play {n : ℕ} : ModO K n → 𝓞 K :=
  ModO.rep (RingOfIntegers.basis K)
variable {ι : Type} [Fintype ι]
private def tile (I : Sector) (t : ℝ) (D : ι → Band) (n : ℕ) :
    Test K (Env.atom I (ModO K n)) :=
  ∑ σ : Gal(K/ℚ), ∑ i, Test.win
    (.marker I (fun x => σ • play x) Env.typed_atom) (D i) t
variable {I : Sector} {t : ℝ} {D : ι → Band} {n : ℕ} [NeZero n]
private lemma sees_tile {W : World L.series} {x : W.Val (fun _ => ModO K n)}
    (ha : W.Assigns (fun _ => Env.atom I (ModO K n)) x) :
    W.Sees ((tile I t D n).read L) x ↔ ∀ σ : Gal(K/ℚ), ∀ i,
      L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • (fun j ω => play (x j ω))) := by
  simp only [tile, Test.read_sum, World.sees_finset_sup, ha, true_and, Finset.mem_univ,
    forall_true_left, Test.read_win, Win.sees_read,
    Win.slope_one (w := Win.marker _ _ _) rfl, Band.lid_zero]
  rfl
private lemma tile_lower [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : GHZSystem K) (ht : 0 ≤ t)
    (hu : v.abv (discr K) = 1) (hc : Covers v.resPrime D)
    [NeZero v.resPrime.val] :
    I.mass * t * Module.finrank ℚ K * log v.resPrime.val ≤
      P.C.cost (tile I t D v.resPrime.val) := by
  obtain ⟨κ, hk, low⟩ : ∃ κ > 0, ∀ i, t * (D i).hi ≤ κ * log v.resPrime.val := by
    obtain ⟨M, hM⟩ := (Set.finite_range (fun i => t * (D i).hi / log v.resPrime.val)).bddAbove
    exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun i =>
      (div_le_iff₀ (prime_log_pos _)).mp ((hM (Set.mem_range_self i)).trans (le_max_right ..))⟩
  apply le_trans _ (P.dom v hk (by simp [tile, Test.Pure, Win.marker]))
  refine TestPrice.transferLE (P.W_transfer v hk) _ _ (.const _) (.cost _) ?_
  intro L
  have he : I.mass * t * Module.finrank ℚ K * log v.resPrime.val =
      I.mass * t * log (Nat.card (ModO K v.resPrime.val)) := by
    rw [ModO.card, Nat.cast_pow, log_pow]
    ring
  rw [← Asymptotic.const_le (u := L.U), he, L.const_testPrice, ← Read.cost_tap_id_atom_up ht]
  refine Read.cost_mono (Read.le_iff.mpr fun W x hx => ?_)
  rw [World.sees_tap]
  refine ⟨hx.assigns, ?_⟩
  have got := JetAPI.covers hk hu ht hc low ((sees_tile hx.assigns).mp hx)
  simpa [play] using got
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  (c : Cut) {f : X → 𝓞 K} {T : Test K A}
def HasWindows (L : ScaledModel v κ) (D : ι → Band) (t : ℝ)
    (f : X → 𝓞 K) (T : Test K A) : Prop :=
  ∀ (W : World L.series) x, W.Sees (T.read L) x → ∀ (σ : Gal(K/ℚ)) i,
    L.RealizesProfile W c ((D i).up 0 t) (σ • (fun j ω => f (x j ω)))
omit [Finite X] [Nonempty X] in
private lemma sum_typed (hf : A.Typed c.I f) (n : ℕ) :
    (A.prod (Env.atom c.J (ModO K n))).Typed c.I (fun x => f x.1 + play x.2) := by
  intro x y h
  simp only [hf h.1, h.2 c.le]
private lemma decouple [L.WindowLaws] (hf : A.Typed c.I f) (hw : HasWindows c L D t f T) :
    ((T + Test.tap ⟨c, f, hf, 0⟩ t).read L).cost + ((tile c.J t D n).read L).cost ≤
      ((T.read L).left (fun _ => Env.atom c.J (ModO K n)) ⊔
        Read.tapMod c t 0 (fun x => f x.1 + play x.2)).cost := by
  refine Read.cost_decouple ?_ (Read.tapMod c t 0 play) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_left, World.sees_tapMod (sum_typed c hf n), World.sees_right]
    rintro ⟨⟨ha, ht⟩, -, hs⟩
    have hy := (World.assigns_prod.mp ha).2
    refine ⟨ha, (sees_tile hy).mpr fun σ i => ?_⟩
    refine refocus ?_ ((World.assigns_atom.mp hy).1.map fun _ y => σ • play y)
    have hprofile := ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ hs) (D i)
    exact (hprofile.sub (hw W _ ht σ i)).congr (.of_forall fun j => funext fun ω => by simp)
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_sup, World.sees_left,
      World.sees_tapMod (sum_typed c hf n), World.sees_right,
      World.sees_tapMod (Env.typed_atom.mono c.le), World.sees_left, Test.read_add,
      World.sees_sup, Test.read_tap, Tap.sees_read]
    rintro ⟨⟨⟨ha, ht⟩, -, hs⟩, -, -, hy⟩
    exact ⟨ha, ht, (World.assigns_prod.mp ha).1,
      (hs.sub hy).congr (.of_forall fun j => funext fun ω => by simp)⟩
lemma increment [Profiles] [IsGalois ℚ K] [JetAPI K]
    (P : GHZSystem K) (hf : A.Typed c.I f) (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {v : FinPlace K}, v.abv (discr K) = 1 → R ≤ log v.resPrime.val →
      ∀ {ι : Type} [Fintype ι] {D : ι → Band}, Covers v.resPrime D →
      ∀ T : Test K A, (∀ L : ScaledModel P.v₀ 0, HasWindows c L D t f T) →
        P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) ≤ P.C.cost T + ε / log v.resPrime.val := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Read.tile_ub (RingOfIntegers.basis K) ht hf ε hε)
  refine ⟨N, fun {v} hu hv {ι} _ {D} hc T hw => ?_⟩
  have hp : N ≤ v.resPrime.val := by
    exact_mod_cast hv.trans (log_le_self (prime_pos _).le)
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  let cap := c.J.mass * t * Module.finrank ℚ K * log v.resPrime.val
  have lo : cap ≤ P.C.cost (tile c.J t D v.resPrime.val) := tile_lower P ht hu hc
  suffices P.C.cost (T + Test.tap ⟨c, f, hf, 0⟩ t) + P.C.cost (tile c.J t D v.resPrime.val)
      ≤ P.C.cost T + (cap + ε / log v.resPrime.val) by linarith
  refine TestPrice.transferLE (P.C_transfer) _ _ (.add (.cost _) (.cost _)) (.add (.cost _) (.const _)) ?_
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, map_add]
  simp only [L.const_testPrice]
  refine (decouple c hf (hw L)).trans ?_
  simpa only [sup_bot_eq, Read.cost_left] using
    ((hN _ hp L.series).sup_left ((T.read L).left _)).cost
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.Calibration.PolarProof
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open ProbeCalculus Cone WindowPrice Spectral PolarAux
open Real Module OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
lemma aggregate {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] {P Q R : J → Read L (fun _ => A)} {f : J → ℝ}
    (h : ∀ j, ∃ S, Read.Interp (1 / 2) (P j) (Q j) S ∧
      (R j).UB S (Asymptotic.const u (f j)))
    (B : Read L (fun _ => A)) :
    (B ⊔ Finset.univ.sup R).cost ≤
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup P).cost +
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup Q).cost +
      Asymptotic.const u (∑ j, f j) := by
  choose S hI hU using h
  rw [map_sum]
  refine ((Read.ub_finset_sup fun j _ => hU j).sup_left B).cost.trans ?_
  apply add_le_add _ le_rfl
  have hm := ((Read.interp_refl _ B).sup (Read.interp_finset_sup (d := Finset.univ)
    fun j _ => hI j)).cost (by constructor <;> norm_num)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm
lemma normalize {x y z p q d b : ℝ} (hd : 0 < d)
    (h : x ≤ (1 / 2) * y + (1 / 2) * z + (d * p - (d * q + d * b) / 2)) :
    2 * (x / d - p) + b ≤ (y / d - q) + z / d := by
  field_simp
  linarith
lemma polar_lab (s : Input K) (L : ScaledModel v κ) [L.WindowLaws] :
    Polar s L.testPrice := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  let r (j : A × Fin q) : Row s S.P.env := {
    c := S.P.angle.cut
    sig := S.primed j
    typed := S.P.typed _
    d := S.d j.1
    U, t, T, m, M, H, ht, hU, hM, hm
    hH := hH j.1
  }
  have path (a) : (S.taps a).read L = Finset.univ.sup fun j => (r j).path a := by
    simp only [S.taps_eq, Test.read_sum, State.ask, Test.read_tap]
    rfl
  have endpt (a) (n) : (S.oldMarks + S.taps a + S.reserve a n H).read L =
      S.oldMarks.read L ⊔ Finset.univ.sup fun j => (r j).endpt a n := by
    simp only [Test.read_add, path, S.reserve_eq, Test.read_sum, State.ask, Test.read_tap]
    rw [sup_assoc, ← Finset.sup_sup]
    rfl
  have price (a) (n) : S.denom * S.resCost a n H = ∑ j, (r j).price a n := by
    simp only [S.denom_mul_resCost, Row.price, r, Angle.cut_J, Angle.mass_mid]
  unfold State.resNet State.cost
  refine normalize (S.denom_pos (NeZero.pos _)) ?_
  rw [price, price, ← S.sum_j_const, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← S.P.angle.mass_mid]
  apply (Asymptotic.const_le (u := L.U)).mp
  rw [map_add, map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice, endpt, endpt, Test.read_add, path]
  exact aggregate (fun j => (r j).polar) _
theorem polar [Profiles] (s : Input K) (P : GHZSystem K) :
    Polar s P.C := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  refine TestPrice.transferLE (P.C_transfer) _ _ (.add (.const_mul 2 (.sub (.div_const (.cost _) _) (.const _))) (.const _)) (.add (.sub (.div_const (.cost _) _) (.const _)) (.div_const (.cost _) _)) ?_
  intro L
  exact polar_lab s L S U t T m M H ht hU hH hM hm
end OAI.NumberTheory.Beal.Calibration
end
end

-- OAI.NumberTheory.Beal.Calibration.SweepReduction
section
section
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology
variable {g : Rate} {v : FinPlace K}
def TagEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K}
    (_ : PrimeOK g v) (_ : v.abv (discr K) = 1)
    {κ : ℝ} (_ : 0 < κ) (L : ScaledModel v κ),
    ∃ t : s.Tags L.series,
      t.Valid (tile v) (g.r 12000) ∧
      t.markers = (s.P.markers s.slots s.top).read L
variable [Fintype A]
variable {κ : ℝ} {s : SweepData K q A J}
private theorem raw_read (s : SweepData K q A J) (L : ScaledModel v κ) :
    (s.P.taps s.B s.h).read L = s.raw L.series := by
  simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
  rfl
private theorem pure (s : SweepData K q A J) : s.test.Pure :=
  (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure⟩
private theorem st_le_sub {ι : Type} {u : Ultrafilter ι}
    {x : Asymptotic u} {a b : ℝ} (hx : 0 ≤ x)
    (h : x + Asymptotic.const u a ≤ Asymptotic.const u b) :
    Asymptotic.st x + a ≤ b := by
  rw [← le_sub_iff_add_le, ← map_sub] at h
  rwa [← le_sub_iff_add_le, ← Asymptotic.const_le (u := u), Asymptotic.const_st_of_nonneg hx h]
variable [DecidableEq A] [Nonempty A] [Fintype J]
private theorem warm_bound
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1)
    (hk : 0 < κ) (L : ScaledModel v κ) :
    L.testPrice.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  obtain ⟨c, e, hc, herr, hb⟩ := hn s hs hp L.series
  obtain ⟨t, ht, hm⟩ := ht s hs hp hu hk L
  have hd := Tags.dither hs ht hb le_rfl
  rw [hm, ← raw_read, ← Test.read_add] at hd
  refine (dither_testPrice hs hs.base_le_top ?_ hc (st_le_sub (Read.cost_nonneg _) hd)).trans
    (add_le_add le_rfl herr)
  exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])
private theorem cold_bound (S : WindowPrice.GHZSystem K)
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1) :
    S.C.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  apply (div_le_iff₀ hd).mpr
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ)) ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hb : (S.W v κ).cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred + g.r 7500 := by
    refine TestPrice.transferLE (S.W_transfer v hk) _ _ (.div_const (.cost _) _) (.const _) ?_
    exact warm_bound hn ht hs hp hu hk
  exact (sub_le_sub_left ((div_le_iff₀ hd).mp hb) _).trans (S.pf_single v hk s.pure)
theorem sweepUpper_of_estimates (S : WindowPrice.GHZSystem K)
    (hn : ∀ᶠ g in atTop, NoiseEstimate K g)
    (ht : ∀ᶠ g in atTop, TagEstimate K g) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [hn, ht, prime_unramified K] with g hn ht hp
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  exact cold_bound S hn ht hs hp hu
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end
