import Mathlib
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.H000
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.W001
import Conjectures.Goldbach.BealFourBox.Y003

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.NeutralSubstitution.Rule
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.NeutralSubstitution
open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice ProbeCalculus Filter
variable {K : Type} [Field K] [NumberField K]
def Supply (s : Spectral.Input K) {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j τ, L.Feeds W Y.cut ⟨τ, s.band.scale κ hk⟩ (a * (Y.t j + δ))
      (fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k)
def Rule (P : GHZSystem K) (s : Spectral.Input K) : Prop :=
  ∀ {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) (T : Test K A),
  Y.Large s → T.Pure →
  ∀ {κ : ℝ} (hk : 0 < κ) {δ : ℝ}, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ (S H : Finset (FinPlace K)), (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.flagTaps (s.flag v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
    P.C.cost (T + Y.taps s.band.width) - P.C.cost (T + Y.taps 0) + κ * T.fee
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end

-- OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter
namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}
theorem congr (hx : L.RealizesProfile W c f x) (h : ∀ᶠ j in L.U, x j = y j) :
    L.RealizesProfile W c f y :=
  ⟨hx.typed.congr h, hx.floor.congr h,
    hx.has.congr (h.mono fun _ hj => by dsimp; rw [hj])⟩
theorem const (a : L.ι → 𝓞 K) : L.RealizesProfile W c f (fun j _ => a j) :=
  ⟨W.typed_const _ _, W.at_const _ _, W.has_const _ _⟩
@[simp] theorem zero : L.RealizesProfile W c f 0 := const _
theorem add (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x+y) :=
  ⟨hx.typed.add hy.typed, hx.floor.add hy.floor,
    by simpa only [Pi.add_apply, map_add] using! hx.has.add hy.has⟩
theorem neg (hx : L.RealizesProfile W c f x) : L.RealizesProfile W c f (-x) :=
  ⟨hx.typed.neg, hx.floor.neg,
    by simpa only [Pi.neg_apply, map_neg] using! hx.has.neg⟩
theorem sub (hx : L.RealizesProfile W c f x) (hy : L.RealizesProfile W c f y) :
    L.RealizesProfile W c f (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg
theorem sum {ι : Type*} {s : Finset ι} {x : ι → W.Val (fun _ => 𝓞 K)}
    (hx : ∀ i ∈ s, L.RealizesProfile W c f (x i)) : L.RealizesProfile W c f (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (hx _ (by simp)).add (ih fun _ hj => hx _ (by simp [hj]))
variable [WindowLaws L]
theorem mono (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → g r ≤ f r) : L.RealizesProfile W c g x :=
  ⟨hx.typed, hx.floor, hx.has.mono (view_mono hg hf h)⟩
theorem sup (hxf : L.RealizesProfile W c f x) (hxg : L.RealizesProfile W c g x)
    (hf : Radial 0 f) (hg : Radial 0 g) :
    L.RealizesProfile W c (fun r => max (f r) (g r)) x :=
  ⟨hxf.typed, hxf.floor, by rw [← view_sup hf hg]; exact World.has_sup.mpr ⟨hxf.has, hxg.has⟩⟩
theorem of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x := by
  have he : W.HasTapMod c (max 0 d) 0 x := by
    rcases le_total 0 d with h|h
    · rwa [max_eq_right h]
    · exact World.hasTapMod_of_nonpos hx.typed hx.floor (max_le le_rfl h)
  refine ⟨hx.typed, hx.floor, World.Has.mono ?_ (view_le_mask hf h)⟩
  rw [up_zero]
  exact he.send (fun j => (L.glob j).toAddMonoidHom) (by simp)
theorem up_of_exact {d : ℝ} (hx : W.HasTapMod c d 0 x) (D : Band) :
    L.RealizesProfile W c (D.up 0 d) x := by
  apply of_exact hx (D.window_up ..).toRadial
  intro r hr
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h]
  · rw [D.up_of_notMem _ _ h]
    exact le_max_left ..
theorem of_at (ht : W.Typed c.I x) (h0 : W.At 0 x)
    {d : ℝ} (hd : W.At (up d) x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ max 0 d) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_at ht h0 hd (by simp)) hf h
theorem of_nonpos (ht : W.Typed c.I x) (h0 : W.At 0 x) (hf : Radial 0 f)
    (h : ∀ r, 0 < r → f r ≤ 0) : L.RealizesProfile W c f x :=
  of_exact (World.hasTapMod_of_nonpos ht h0 le_rfl) hf (by simpa)
theorem mul {I J : Sector} {h : ℝ → ℝ} (hx : L.RealizesProfile W (.full I) f x)
    (hy : L.RealizesProfile W (.full J) g y) (hf : Radial 0 f) (hg : Radial 0 g) (hh : Radial 0 h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h) :
    L.RealizesProfile W c h (x * y) := by
  obtain ⟨tx, fx, px⟩ := hx
  obtain ⟨ty, fy, py⟩ := hy
  rw [view_full] at px py
  refine ⟨(tx.mono hI).mul (ty.mono hJ), fx.mul fy, ?_⟩
  simp only [Pi.mul_apply, map_mul]
  exact has_view_mul hf hg hh hI hJ he px py
theorem smul (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (a : 𝓞 K) :
    L.RealizesProfile W c f (a • x) := by
  refine ⟨hx.typed.map (fun _ z => a*z), hx.floor.map (fun _ z => a*z), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  exact has_view_const_mul hf _ hx.has
theorem smul_iff (hf : Radial 0 f) {a : 𝓞 K} (ha : a ≠ 0) :
    L.RealizesProfile W c f (a • x) ↔
      L.RealizesProfile W c (fun r => max 0 (f r - (κ * -Real.log (v.abv a)) / r)) x := by
  constructor
  · rintro ⟨tx, fx, px⟩
    have e : ∀ᶠ j in L.U, ∀ i k, (a • x) j i = (a • x) j k → x j i = x j k :=
      Eventually.of_forall fun _ _ _ => mul_left_cancel₀ ha
    have t := tx.of_factors e
    have u := fx.of_factors e
    refine ⟨t, u, ?_⟩
    rw [← view_pull_scale hf (L.val_glob ha), up_zero, World.has_pull, World.has_tap]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at px
    exact ⟨⟨t.map _, u.map _⟩, px⟩
  · rintro ⟨tx, fx, px⟩
    refine ⟨tx.map (fun _ z => a*z), fx.map (fun _ z => a*z), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact has_view_scale hf (L.val_glob ha) px
theorem smul_boost (hx : L.RealizesProfile W c f x) (hf : Radial 0 f) (hg : Radial 0 g)
    {a : 𝓞 K} (h : a ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f r + (κ * -Real.log (v.abv a)) / r) :
    L.RealizesProfile W c g (a • x) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [smul_iff hg ha]
  have hd := (L.val_glob ha).nonneg
  refine hx.mono hf (hg.tilt hd)
    fun r hr => max_le (hf.le hr) (sub_le_iff_le_add.mpr ?_)
  rcases le_or_gt (g r) 0 with hn | hp
  · exact hn.trans (add_nonneg (hf.le hr) (div_nonneg hd hr.le))
  · exact h ha r hr hp
private theorem boost (hg : Radial 0 g) {d : ℝ} (hd : 0 ≤ d) :
    ∃ h, Radial 0 h ∧ ∀ r, 0 < r → h r = if 0 < g r then g r + d / r else 0 := by
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · exact Measurable.ite (measurableSet_lt measurable_const hg.measurable)
      (hg.measurable.add (measurable_const.div measurable_id')) measurable_const
  · intro r hr
    split
    · exact add_nonneg (hg.le hr) (div_nonneg hd hr.le)
    · exact le_rfl
  · obtain ⟨l, hl, hl'⟩ := hg.lower
    obtain ⟨M, hM⟩ := hg.bdd
    refine ⟨M + d/l, fun r hr => ?_⟩
    split
    · next hp =>
        exact add_le_add (hM _ hr) (div_le_div_of_nonneg_left hd hl
          (le_of_not_gt fun h => hp.ne' (hl' _ hr h)))
    · exact add_nonneg ((hg.le hr).trans (hM _ hr)) (div_nonneg hd hl.le)
  · exact hg.near.mono fun r hr => by simp [hr]
theorem linearCombination {ι : Type*} (s : Finset ι) (a : ι → K)
    {x : ι → W.Val (fun _ => 𝓞 K)} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) (x i))
    (hy : ∀ j ω, (y j ω : K) = ∑ i ∈ s, a i * x i j ω)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ i ∈ s, a i ≠ 0 → ∀ r, 0 < r → 0 < g r →
      g r ≤ f i r + (κ * -Real.log (v.abv (a i))) / r) :
    L.RealizesProfile W c g y := by
  obtain ⟨⟨b, hb⟩, hb'⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (𝓞 K)) s a
  have b_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have b_ne' : (b : K) ≠ 0 := by simpa
  have hnum : ∀ i ∈ s, ∃ n : 𝓞 K, (n : K) = b * a i := hb'
  choose! n hn using hnum
  have e : b • y = ∑ i ∈ s, n i • x i := by
    funext j ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    apply RingOfIntegers.ext
    push_cast
    change (b : K) * (y j ω : K) = ∑ i ∈ s, (n i : K) * (x i j ω : K)
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hn _ hi, mul_assoc]
  have hd := (L.val_glob b_ne).nonneg
  obtain ⟨f', hf', ef'⟩ := boost hg hd
  suffices hs : L.RealizesProfile W c f' (b • y) by
    rw [smul_iff hf' b_ne] at hs
    refine hs.mono (hf'.tilt hd) hg fun r hr => ?_
    rcases le_or_gt (g r) 0 with hn | hp
    · exact le_max_of_le_left hn
    · apply le_max_of_le_right; rw [ef' r hr, ite_eq_left hp, add_sub_cancel_right]
  rw [e]
  refine sum fun i hi => (hx i hi).smul_boost (hf i hi) hf' ?_
  intro hn_ne r hr hp
  have ai_ne : a i ≠ 0 := by
    intro hz
    exact hn_ne (by simpa [hz] using hn _ hi)
  rw [ef' r hr] at hp ⊢
  split
  · next pos =>
      rw [hn _ hi, map_mul, Real.log_mul ((v.abv.pos b_ne').ne') ((v.abv.pos ai_ne).ne'),
        neg_add, mul_add, add_div, add_comm ((κ * _) / r), ← add_assoc]
      exact add_le_add_left (h i hi ai_ne r hr pos) _
  · next hn => simp [hn] at hp
theorem of_cover {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) x)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) : L.RealizesProfile W c g x := by
  suffices ∃ f', Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    refine hx'.mono hf' hg fun r hr => ?_
    obtain ⟨i, hi, hi'⟩ := h r hr
    exact hi'.trans (h' i hi r)
  have hs : s.Nonempty := (h _ one_pos).imp fun _ hi => hi.1
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨_, hf i (by simp), hx i (by simp), by simp⟩
  | cons i s _ _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', hx.1.sup hx' hf.1 hf', fun _ => le_max_left ..,
      fun _ hj r => le_max_of_le_right (h' _ hj r)⟩
end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.SectorTap
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter NumberField
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {c : Cut} {d : ℝ}
namespace World
variable {W : World L} {x : W.Val (fun _ => 𝓞 K)}
theorem HasTapMod.at_exact (hx : W.HasTapMod c d 0 x) (ht : W.Typed c.J x) :
    W.At (up d) x := by
  have hex (i : ι) : ∃ m : ℕ, 0 < m ∧
      ((Set.range (x i)).Finite → Set.InjOn (modO m) (Set.range (x i))) := by
    by_cases h : (Set.range (x i)).Finite
    · obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and
        (SectorTap.eventually_injOn_modO h)).exists
      exact ⟨m,hm,fun _ => hi⟩
    · exact ⟨1,one_pos,fun h' => (h h').elim⟩
  choose m hm hi using hex
  have (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have h := hx.send_exact (fun i => (modO (m i)).toAddMonoidHom)
  refine (at_of_mask c.le (ht.map _) h).of_factors (ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) (Set.mem_range_self v))
theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At (up d) x :=
  ⟨fun hx => hx.at_exact ht,
   fun ha => hasTapMod_of_at (ht.mono c.le) hf ha (by simp)⟩
end World
theorem Read.tapMod_eq_tap [Fact (¬ CountableInterFilter u.toFilter)] {X : Type} [Finite X] [Nonempty X]
    {A : Env X} {f : X → 𝓞 K} (hf : A.Typed c.J f) :
    (Read.tapMod c d 0 f : Read L (fun _ => A)) = Read.tap (up d) (fun _ => f) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_tapMod (hf.mono c.le), World.sees_tap,
    World.hasTapMod_iff_at (hx.typed (.of_forall fun _ => hf)) (hx.zero.map _)]
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.WeightedSum
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Weighted
open Function OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
theorem Total.eq_sum {f : FinPlace K → ℝ} {c : ℝ} (hf : Total f c)
    (s : Finset (FinPlace K)) (hs : ∀ v ∉ s, f v = 0) :
    c = ∑ v ∈ s, v.place.weight * f v := by
  rw [← hf.eq]
  exact finsum_eq_sum_of_support_subset _ (fun v hv =>
    by_contra fun h => hv (by simp [hs v h]))
theorem finite_preimage (s : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  s.finite_toSet.preimage' fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h
variable (K) in
def overPrimes (s : Finset Nat.Primes) : Finset (FinPlace K) :=
  (finite_preimage s).toFinset
@[simp] theorem mem_overPrimes {s : Finset Nat.Primes} {v : FinPlace K} :
    v ∈ overPrimes K s ↔ v.resPrime ∈ s :=
  Set.Finite.mem_toFinset _
variable (K) in
theorem sum_overPrimes (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ v ∈ overPrimes K s, v.place.weight * f v.resPrime = ∑ p ∈ s, f p := by
  let g := (s : Set Nat.Primes).indicator f
  have hg : support g ⊆ s := Set.support_indicator_subset ..
  have he := (total_resPrime K (s.finite_toSet.subset hg)).eq_sum (overPrimes K s)
    (fun v hv => Set.indicator_of_notMem (mt mem_overPrimes.mpr hv) _)
  rw [finsum_eq_sum_of_support_subset _ hg] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · exact Finset.sum_congr rfl fun v hv =>
      congrArg _ (Set.indicator_of_mem (mem_overPrimes.mp hv) _).symm
  · exact Finset.sum_congr rfl fun p hp => Set.indicator_of_mem hp _
end OAI.NumberTheory.Beal.Weighted
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Discriminant
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open WindowPrice Spectral Calibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter
variable {K : Type} [Field K] [NumberField K] {s : Input K}
theorem exists_covers (s : Input K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv (discr K) = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr s.finite_δ).and
      (Place.eventually_iff_fin.mp (Place.eventually_one hd)))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2⟩
theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.band.width_pos.trans z.width_lt
theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt
variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}
theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le
theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos h.q_pos
variable (s)
def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v
def charge (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K * summand s v -
    2 * s.band.width * log (v.abv (discr K))
def targetL : ℝ :=
  Module.finrank ℚ K * wsum (summand s) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)
def targetR : ℝ :=
  Module.finrank ℚ K * (s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)) +
    2 * s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)
theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  rw [targetL, targetR, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Module.finrank_pos)]
  rfl
variable {s}
private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)
theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have hc : Total (charge s) (targetL s) := by
    simpa only [targetL, mul_neg, sub_neg_eq_add] using!
      (ht.mul (Module.finrank ℚ K)).sub ((total_disc K).mul (2 * s.band.width))
  exact (hc.eq_sum z.small (fun v hv => by simp [charge, hs v hv, z.covers.disc v hv])).symm
end OAI.NumberTheory.Beal.SpectralBound
end
end
end

-- OAI.NumberTheory.Beal.SpectralBound.Setup
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.SpectralBound
open Calibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
variable {K : Type} [Field K] [NumberField K] (s : Input K)
def LeafReady (v : FinPlace K) (l loss : ℝ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
    Nonempty (L.LeafPack hk s I l loss)
def HasOverlap (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (L.FlagOverlap hk s c d t U loss m)
structure Prepared {s : Input K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlap s v z.t z.U (z.loss v) z.M
theorem exists_prepared [IsGalois ℚ K] [JetAPI K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b,hb⟩ := s.exists_bound_w
  obtain ⟨t,hwt,hbt⟩ := ((eventually_gt_atTop s.band.width).and
    (eventually_gt_atTop (b/2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => JetAPI.flagOverlap s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l,hlpos,hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlap s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U,hU',htu,hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b/2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S,hS,t,U,hwt,htu,ht,fun v => by linarith [hb v],l,hlpos,loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)
end OAI.NumberTheory.Beal.SpectralBound
end
end
end
