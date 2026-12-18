import Conjectures.Erdos.P364.BaseState
import Conjectures.Erdos.P364.SplitPrimes

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QDen.lean -/
section
namespace OAI.NumberTheory.Beal.QNeutralSubstitution
open Real Filter BealWork.SplitPrimes
open NeutralSubstitution (prime_pos prime_one_lt logBand logBand_lo logBand_hi)
open scoped Classical Topology
noncomputable section

def first (c : Bool) : ℕ := if c then 1 else 5
def last (c : Bool) : ℕ := if c then 11 else 7
def Allowed (c : Bool) (p : Nat.Primes) :=
  p.val % 12 = first c ∨ p.val % 12 = last c

lemma allowed_spec {c : Bool} {p : Nat.Primes} (hp : Allowed c p) :
    3 < p.val ∧ (Split p ↔ c = true) := by
  have := p.property.one_lt
  cases c <;> simp [Allowed, Split, first, last] at hp ⊢ <;> omega

def pool (c : Bool) (x : ℝ) := (PrimeEstimate.primes (log x)).filter (Allowed c)
def residues (a : ℕ) (x : ℝ) :=
  (PrimeEstimate.primes (log x)).filter (fun p => p.val % 12 = a)

lemma one_limit {a : ℕ} (ha : a.Coprime 12) (hl : a < 12) :
    Tendsto (fun x => (∑ p ∈ residues a x, log p.val) / x) atTop (𝓝 (1/4)) := by
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha
  rw [show Nat.totient 12 = 4 by decide] at h
  norm_num at h
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine congrArg (fun y : ℝ => y / x) ?_
  symm
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro p hp
    rw [residues, Finset.mem_filter, PrimeEstimate.mem_primes,
      log_le_log_iff (Echo.p_pos p) hx] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos,Nat.le_floor hp.1⟩,
      p.property,show p.val % 12 = a % 12 from hp.2.trans (Nat.mod_eq_of_lt hl).symm⟩
  · intro n hn
    obtain ⟨h,hp,he⟩ := Finset.mem_filter.mp hn
    let p : Nat.Primes := ⟨n,hp⟩
    refine ⟨p,?_,rfl⟩
    rw [residues, Finset.mem_filter, PrimeEstimate.mem_primes,
      log_le_log_iff (Echo.p_pos p) hx]
    exact ⟨(Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp h).2,
      (show n % 12 = a % 12 from he).trans (Nat.mod_eq_of_lt hl)⟩

lemma class_limit (c : Bool) :
    Tendsto (fun x => (∑ p ∈ pool c x, log p.val) / x) atTop (𝓝 (1/2)) := by
  have h := (one_limit (a := first c) (by cases c <;> decide) (by cases c <;> decide)).add
    (one_limit (a := last c) (by cases c <;> decide) (by cases c <;> decide))
  rw [show (1:ℝ)/4 + 1/4 = 1/2 by norm_num] at h
  refine Tendsto.congr' (.of_forall fun x => ?_) h
  have he : pool c x = residues (first c) x ∪ residues (last c) x := by
    ext p
    simp [pool,residues,Allowed,and_or_left]
  have hd : Disjoint (residues (first c) x) (residues (last c) x) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact (show first c ≠ last c by cases c <;> decide)
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  dsimp only
  rw [he, Finset.sum_union hd,add_div]

variable (c : Bool)
def dens (I D : Band) := (NeutralSubstitution.denominators I D).filter (Allowed c)
def denLog (I D : Band) := ∑ p ∈ dens c I D, log p.val

lemma dens_anti (I : Band) : Antitone (dens c I) :=
  fun _ _ h => Finset.filter_subset_filter _ (NeutralSubstitution.denominators_anti I h)

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ pool c (a * exp t), log p.val) / exp t)
      atTop (𝓝 (a/2)) := by
  have hh := ((class_limit c).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  rw [one_div_mul_eq_div] at hh
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog c I (logBand hg t) / exp t)
      atTop (𝓝 ((1 / I.lo - exp g / I.hi) / 2)) := by
  rw [sub_div]
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit c (one_div_pos.mpr I.pos)).sub
      (scale_limit c (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  have he : dens c I (logBand hg t) =
      pool c (exp t/I.lo) \ pool c (exp g * exp t/I.hi) := by
    ext p
    simp only [dens, pool, NeutralSubstitution.denominators, logBand_lo, logBand_hi,
      Finset.mem_filter, Finset.mem_sdiff]
    tauto
  dsimp only
  rw [denLog, he, show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  simp only [pool,Finset.mem_filter,PrimeEstimate.mem_primes] at hp ⊢
  exact ⟨hp.1.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le)),hp.2⟩

end
end OAI.NumberTheory.Beal.QNeutralSubstitution
end

/- Channel.lean -/
section
namespace OAI.NumberTheory.Beal
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

def QFlag.conjugate (F : QFlag K) (σ : Gal(K/ℚ)) : QFlag K where
  mat i j := σ • F.mat i j
  det := by
    erw [Matrix.det_fin_two]
    apply RingOfIntegers.ext
    have e := F.det_eq
    change σ (F.α 0 : K) * σ (F.β 1 : K) - σ (F.α 1 : K) * σ (F.β 0 : K) = 1
    rw [← map_mul σ, ← map_mul σ, ← map_sub σ]
    have h : (F.α 0 : K) * F.β 1 - (F.α 1 : K) * F.β 0 = 1 := by exact_mod_cast e
    rw [h,map_one]
  w := F.w
  c := F.c
  d := F.d
  w_nonneg := F.w_nonneg
  c_nonneg := F.c_nonneg
  d_le := F.d_le

lemma QFlag.conjugate_wedge (F : QFlag K) (σ : Gal(K/ℚ)) (z : Fin 2 → K) :
    (F.conjugate σ).wedge z = σ (F.wedge (fun i => σ.symm (z i))) := by
  simp only [wedge,map_sub,map_mul,AlgEquiv.apply_symm_apply]
  rfl

namespace QNeutralSubstitution
structure Channel (K : Type) [Field K] [NumberField K] where
  s : QInput K
  σ : Gal(K/ℚ)

namespace Channel
variable (u : Channel K)

abbrev band := u.s.band
abbrev Δ := u.s.Δ
abbrev x := u.s.x
theorem x_ne_zero : u.x ≠ 0 := u.s.x_ne_zero
def flag (v : FinPlace K) := (u.s.flag v).conjugate u.σ
def choice := decide (u.σ ∈ u.s.B.subgroup)
def entry (τ : Gal(K/ℚ)) (i : Fin 2) : 𝓞 K := τ • u.x i
theorem entry_eq (τ : Gal(K/ℚ)) (i : Fin 2) :
    (u.entry τ i : K) = τ (u.x i : K) := rfl
theorem delta_pos : 0 < u.Δ := u.s.delta_pos

theorem stable : QStable u.band u.flag := by
  obtain ⟨ρ,hρ,h⟩ := u.s.stable
  refine ⟨ρ,hρ,fun z hz => ?_⟩
  let y (i : Fin 2) := u.σ.symm (z i)
  have hy : y ≠ 0 := by
    intro he
    apply hz
    funext i
    exact (map_eq_zero_iff u.σ.symm u.σ.symm.injective).mp (congrFun he i)
  simpa only [flag,QFlag.conjugate_wedge,map_eq_zero_iff u.σ u.σ.injective] using! h y hy

end Channel
end QNeutralSubstitution
end
end OAI.NumberTheory.Beal
end

/- QBoxes.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open NeutralSubstitution (Box Row finitePart primePart primePart_mean finitePart_mean prime_log_pos finite_primes denominators_eventually prime_pos logBand logBand_lo logBand_hi)

def flagRate (F : QFlag K) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

def flagBox (F : QFlag K) (D : Band) : Box K :=
  ⟨fun i j => (F.mat i j : K), flagRate F D⟩

lemma flagBox_det (F : QFlag K) (D : Band) :
    (flagBox (K := K) F D).det = 1 := by
  change (F.α 0 : K) * F.β 1 - (F.α 1 : K) * F.β 0 = 1
  exact_mod_cast F.det_eq

lemma flagBox_unit (F : QFlag K) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

lemma flagBox_vol (F : QFlag K) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : QFlag K} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) :
    (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : QFlag K} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : QFlag K} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) :
    v.abv (F.wedge x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.wedge x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, QFlag.wedge, flagBox, Fin.sum_univ_two, QFlag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1

variable (s : Channel K) (φ : FinPlace K → Gal(K/ℚ))

def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.entry (φ v) i + b i

lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) :
    Loose s φ v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩

lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Channel K} {φ}
    (hx : Loose s φ v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos _).le)

lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s φ v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ, v.abv (s.entry τ i) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one (by rw [s.entry_eq]; exact (map_ne_zero _).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => (s.entry (φ v) j : K), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (φ v)
  · intro j
    fin_cases j
    · refine ⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩
      simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
    · exact ⟨1, by simp [B]⟩
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]

variable (S : Finset (FinPlace K)) (D : Band)

structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ dens s.choice s.band D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s φ v x

structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x

variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (dens_anti _ _ hD he))
    loose := (h.fin v).loose }

def denRate : Place K → ℝ :=
  primePart (dens s.choice s.band D) (fun p => 2 * log p.val)

lemma denRate_mean : HasMean (denRate s D) (2 * denLog s.choice s.band D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _

lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos _).le
  · exact le_rfl

variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · rw [exp_zero]
    exact h.integral hv ‹_› _

def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)

def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)

lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _

lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog s.choice s.band D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.band (hns.and (eventually_loose_box s φ))
  refine ⟨C, B, ?_⟩
  intro D hD d hd
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ dens s.choice s.band D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ dens s.choice s.band D
    · obtain ⟨hn, F, hu, he, hv, hl⟩ := hB D hD v (Finset.mem_filter.mp hp).1
      change v ∉ S at hn
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox (s.flag v) D, flagBox_unit .., by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ _ hi⟩
  choose F hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC F
    ((hns.and ((finite_primes _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, hx, fun v i => (hi v i).trans (exp_le_exp.mpr hd), fun v => hl v _ (hf v)⟩

open scoped Topology

lemma admits_one (hpnt : PrimeEstimate.Result) {d : ℝ} (hd : d < s.Δ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * ((1 / s.band.lo - exp g / s.band.hi) / 2) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp [Channel.Δ, Channel.band, QInput.Δ, Band.width] at hd ⊢
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.band.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit s.choice s.band hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  rw [logBand_lo, logBand_hi]
  field_simp at ht ⊢
  linarith

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end

/- QCoercive.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral
open NeutralSubstitution (Box Row finitePart primePart primePart_mean finitePart_mean prime_log_pos finite_primes denominators_eventually prime_pos logBand logBand_lo logBand_hi)
open scoped Topology

def rowHeight (x : Row K) : ℝ := height (Gauge.sup (P := Place K)) x

lemma rowHeight_nonneg (x : Row K) : 0 ≤ rowHeight x := height_sup_nonneg x

variable {s : Channel K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {D : Band} {x : Row K}

lemma Admits.height_estimate (hx : Admits s φ S d D x)
    (f : FinPlace K → ℝ) (hf : ∀ v ∈ S, log (Gauge.sup v.place x) ≤ f v) :
    rowHeight x ≤ -D.hi * d + 2 * denLog s.choice s.band D + ∑ v ∈ S, v.place.weight * f v := by
  refine (good_sup.hasMean_height x).le
    (((hasMean_arch _).add (denRate_mean s D)).add (finitePart_mean S f)) ?_
  rintro (v | v)
  · simp only [arch, isArch_place, denRate, primePart, finitePart,
      Place.isInf_inf, ↓reduceIte, add_zero]
    exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr (sup_le (exp_pos _).le (hx.small v))
  · rw [arch_eq_zero (by simp), zero_add, finitePart]
    split
    · exact (hf _ ‹_›).trans (le_add_of_nonneg_left (denRate_nonneg s D v))
    · rw [add_zero]
      exact (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
        (sup_le (exp_pos _).le ((hx.fin v).bound ‹_›))

lemma Admits.flag_sup (hx : Admits s φ S d D x) (v) (hv : v ∈ S) :
    log (Gauge.sup v.place x) ≤ D.lo * ((s.flag v).w / 2) :=
  (log_le_iff_le_exp (good_sup.pos _ hx.ne)).mpr
    (sup_le (exp_pos _).le (flagBox_bound ((hx.fin v).flag hv)))

lemma Admits.rowHeight_upper (hx : Admits s φ S d D x) (hd : 0 ≤ d)
    (hden : denLog s.choice s.band D ≤ D.lo * s.Δ) :
    rowHeight x ≤ D.lo * (2 * s.Δ + flagTotal s S) := by
  refine (hx.height_estimate _ hx.flag_sup).trans ?_
  rw [mul_add, flagTotal, Finset.mul_sum]
  apply add_le_add
  · linarith [mul_nonneg D.hi_pos.le hd]
  · exact Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le

lemma height_controls_cross (F : QFlag K) (v : FinPlace K) :
    ∃ C ≥ 0, ∀ x : Row K, F.wedge x ≠ 0 →
      log (Gauge.sup v.place x) ≤
        log (v.abv (F.wedge x)) + (rowHeight x + C) / v.place.weight := by
  let f : Row K →ₗ[K] K :=
    (F.α 0 : K) • LinearMap.proj 1 - (F.α 1 : K) • LinearMap.proj 0
  obtain ⟨E, hE, hf⟩ := good_sup.lower (P := Place K) f
  let C := mean E - v.place.weight * E v.place
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  let g (w : Place K) :=
    log (Gauge.sup w x) + E w - log (w.abv (F.wedge x))
  have hg : HasMean g (rowHeight x + mean E - 0) :=
    ((good_sup.hasMean_height x).add hE.hasMean).sub (hasMean_log _)
  have h : v.place.weight * g v.place ≤ rowHeight x + mean E - 0 := by
    rw [← hg.eq, mean_place]
    refine single_le_finsum _ (hg.light.hasFiniteSupport.mul_right _) fun w =>
      mul_nonneg w.weight_pos.le (sub_nonneg.mpr ?_)
    exact log_le_of_le_exp_mul (w.abv.pos hx) (hf w x)
  rw [← sub_le_iff_le_add', le_div_iff₀ v.place.weight_pos]
  have hc := le_max_left C 0
  change v.place.weight * (log (Gauge.sup v.place x) + _ - log (v.abv (F.wedge x))) ≤ _ at h
  dsimp [C] at hc ⊢
  linarith

private def signed (F : QFlag K) (x : Row K) : ℝ :=
  if F.wedge x = 0 then -F.w/2 else F.w/2

variable (s φ S)

lemma rowHeight_lower (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∃ ρ > s.Δ, ∃ C : ℝ, ∀ {d : ℝ} {D : Band} {x}, Admits s φ S d D x →
      0 ≤ d → denLog s.choice s.band D ≤ D.lo * s.Δ →
      D.lo * (ρ + d - 2 * s.Δ) ≤ S.card * rowHeight x + C := by
  obtain ⟨ρ, hr, hr'⟩ := s.stable
  choose C hc hc' using (fun v => height_controls_cross (s.flag v) v)
  refine ⟨ρ, hr, ∑ v ∈ S, C v, ?_⟩
  intro d D x hx hd hden
  have hrx : ρ ≤ ∑ v ∈ S, v.place.weight * signed (s.flag v) x := by
    refine (hr' x hx.ne).trans ?_
    refine (finsum_eq_sum_of_support_subset (fun v => v.place.weight * signed (s.flag v) x)
      ?_).le
    intro v hv
    by_contra h
    exact hv (by simp [signed, hS v h])
  let f (v : FinPlace K) :=
    -D.lo * signed (s.flag v) x + (rowHeight x + C v) / v.place.weight
  have hn := rowHeight_nonneg x
  have hh := hx.height_estimate f (by
    intro v hv
    dsimp only [f, signed]
    split
    · refine (hx.flag_sup v hv).trans (le_add_of_le_of_nonneg (by linarith) ?_)
      exact div_nonneg (add_nonneg hn (hc v)) v.place.weight_pos.le
    · rename_i hne
      refine (hc' v x hne).trans (add_le_add_left ?_ _)
      refine ((log_le_iff_le_exp (v.abv.pos hne)).mpr
        (flagBox_cross ((hx.fin v).flag hv))).trans ?_
      exact mul_le_mul_of_nonneg_right (neg_le_neg D.lt.le)
        (div_nonneg (s.flag v).w_nonneg zero_le_two))
  have hfv (v : FinPlace K) :
      v.place.weight * f v =
        -D.lo * (v.place.weight * signed (s.flag v) x) + (rowHeight x + C v) := by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ v.place.weight_pos.ne', mul_left_comm]
  simp only [hfv, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hrx D.pos.le, mul_le_mul_of_nonneg_right D.lt.le hd]

def HasBasis (d : ℝ) (D : Band) : Prop :=
  ∃ b : Module.Basis (Fin 2) K (Row K), ∀ i, Admits s φ S d D (b i)

variable {s φ S} in
lemma hasBasis_of_ne {y : Row K} (hx : Admits s φ S d D x) (hy : Admits s φ S d D y)
    (hne : rowHeight x ≠ rowHeight y) : HasBasis s φ S d D := by
  have h : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff' hx.ne]
    rintro a rfl
    have ha : a ≠ 0 := by rintro rfl; exact hy.ne (zero_smul ..)
    exact hne (good_sup.height_smul ha x).symm
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h (by simp [Row]), fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases i
  · exact hx
  · exact hy

variable {s φ S} in
private lemma overlap {y : Row K} (hd : 0 ≤ d) {g : ℝ} (hg : 0 < g) {b : ℝ} (hb : 0 < b)
    (hbg : g + g = b) {t : ℝ}
    (hx : Admits s φ S d (logBand hb t) x)
    (hy : Admits s φ S d (logBand hb (t+g)) y)
    (hne : rowHeight x ≠ rowHeight y) :
    HasBasis s φ S d (logBand hg (t+g)) := by
  apply hasBasis_of_ne (hx.restrict hd _) (hy.restrict hd _) hne
  all_goals
    simp only [Band.le_iff, logBand_lo, logBand_hi, ← exp_add, exp_le_exp]
    constructor <;> linarith

lemma hasBasis_often (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.Δ,
      ∃ (g : ℝ) (hg : 0 < g), ∃ (N : ℕ) (offset : Fin N → ℝ),
        ∀ᶠ t in atTop, ∃ i, HasBasis s φ S d (logBand hg (t + offset i)) := by
  obtain ⟨ρ, hr, C, hL⟩ := rowHeight_lower s φ S hS
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.delta_pos),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
      (show 2 * s.Δ - ρ < s.Δ by linarith))]
    with d hd hd₀ hd'
  change 0 < d at hd₀
  change 2 * s.Δ - ρ < d at hd'
  let a := ρ + d - 2 * s.Δ
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨b, hb, hb', had⟩ : ∃ b : ℝ, ∃ hb : 0 < b, b < s.band.len ∧
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hb t) x := by
    obtain ⟨b, hb, hb'⟩ := ((admits_one s φ S hpnt hd).and
      (show ∀ᶠ b in 𝓝[>] (0 : ℝ), b ∈ Set.Ioo 0 s.band.len from
        Ioo_mem_nhdsGT s.band.len_pos)).exists
    exact ⟨b, hb'.1, hb'.2, hb _⟩
  let g := b / 2
  have hg : 0 < g := half_pos hb
  have hden : ∀ᶠ t in atTop,
      denLog s.choice s.band (logBand hb t) ≤ (logBand hb t).lo * s.Δ := by
    have hlt : (1 / s.band.lo - exp b / s.band.hi) / 2 < s.Δ := by
      change (1 / s.band.lo - exp b / s.band.hi) / 2 < s.band.width / 2
      rw [div_lt_div_iff_of_pos_right zero_lt_two]
      simp only [Band.width, sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right s.band.hi_pos]
      exact one_lt_exp_iff.mpr hb
    filter_upwards [(denLog_limit s.choice s.band hb hb').eventually_le_const hlt] with t ht
    exact (div_le_iff₀' (exp_pos _)).mp ht
  let U := S.card * (2 * s.Δ + flagTotal s S) + |C|
  obtain ⟨N, hN⟩ : ∃ N : ℕ, U < exp (N * g) * a :=
    ((tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg)).atTop_mul_const ha
      |>.eventually (eventually_gt_atTop U)).exists
  refine ⟨g, hg, N, fun i => i.val * g + g, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (had.and hden)
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 0] with t ht ht'
  let t' (n : ℕ) := t + n * g
  have ht₁ n := ht₀ (t' n) (ht.trans (le_add_of_nonneg_right (by positivity)))
  choose x hx using (fun n => (ht₁ n).1)
  by_contra! hbad
  have heq (n : ℕ) (hn : n ≤ N) : rowHeight (x 0) = rowHeight (x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (ih (by omega)).trans
      by_contra hne
      have hn' : t' (n+1) = t' n + g := by simp [t', add_mul, add_assoc]
      have hy := hx (n+1)
      rw [hn'] at hy
      apply hbad ⟨n, hn⟩
      simpa only [t', add_assoc] using overlap hd₀.le hg hb (add_halves _) (hx n) hy hne
  have hlo := hL (hx N) hd₀.le (ht₁ N).2
  have hhi := (hx 0).rowHeight_upper hd₀.le (ht₁ 0).2
  apply (mul_lt_mul_of_pos_left hN (exp_pos t)).not_ge
  calc
    _ = (logBand hb (t' N)).lo * a := by rw [← mul_assoc, ← exp_add]; rfl
    _ ≤ S.card * rowHeight (x N) + C := hlo
    _ ≤ S.card * ((logBand hb (t' 0)).lo * (2 * s.Δ + flagTotal s S)) +
        exp t * |C| := by
      rw [← heq N le_rfl]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi (by positivity))
        ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp_iff.mpr ht')))
    _ = exp t * U := by simp [U, t']; ring

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end
