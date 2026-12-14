import Conjectures.Erdos.P1110.Paths
import Conjectures.Erdos.P1110.Scales
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P1110.CodingPart1

-- Adapted for the Goldbach research desk from Erdos 1110 by Ben Cresswell, copyright 2026.
-- Licensed under the Apache License, Version 2.0. Upstream revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6.
-- The generating set and representability predicate are adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors, also under the Apache License, Version 2.0.
-- The adaptation reorganizes source modules, omits optional material and uses the desk's module naming.

section RunPhysical

namespace Erdos1110
open Finset Inverse Runs
noncomputable section

theorem GridLaw.Balanced.exit {P : GridLaw ℕ} {A Q D R : ℕ} {x y z ε : ℝ}
    (h : P.Balanced A Q) (hD : ∀ d ∈ P.outcomes, d ≤ D)
    (hA : 0 < A) (hQ : 0 < Q) (hR : 0 < R) (he : 0 < ε)
    (hx : ∃ a : ℤ, ((A*Q:ℕ):ℝ)*x = z + a)
    (hy : ∃ a : ℤ, (R:ℝ)*(A*x) = y + a)
    (hs : |y| ≤ 1-ε) (hb : ε ≤ |y|) :
    ‖P.mask x‖ ≤ max (2 * Real.pi * D) ε⁻¹ * |(R:ℝ) * z| := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from hR)
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q from hQ)
  have hz : |(R:ℝ) * z| = R * |z| := by rw [abs_mul, Nat.abs_cast]
  rcases lt_or_ge |(R:ℝ) * z| ε with hsmall|hbig
  · have hj : (R:ℝ) * z ≠ (Q:ℝ) * y := by
      intro hzero
      rw [hzero, abs_mul, Nat.abs_cast] at hsmall
      exact hsmall.not_ge (hb.trans (le_mul_of_one_le_left (abs_nonneg _) hQ'))
    refine (h.jump hD hA hQ hx hy hs hj (hz ▸ hsmall)).trans ?_
    exact mul_le_mul (le_max_left ..)
      ((le_mul_of_one_le_left (abs_nonneg _) hR').trans_eq hz.symm) (abs_nonneg _)
      (le_trans (by positivity : 0 ≤ 2 * Real.pi * D) (le_max_left ..))
  · refine (P.mask_norm_le _).trans ?_
    have h1 : 1 ≤ ε⁻¹ * |(R:ℝ) * z| := by
      rw [le_inv_mul_iff₀ he, mul_one]
      exact hbig
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

namespace GridAlphabet

variable {p q m n : ℕ} (G : GridAlphabet p q)

def corrMax : ℕ := p ^ (G.h + G.step) + q ^ G.w

abbrev RootSchedules (n : ℕ) := ZMod (G.B n) × ↥(tallSets n)

theorem expands_le (n : ℕ) (T : Finset ℕ) (i : ℕ) (_hi : i < (G.expanding n T).n) :
    (G.expanding n T).P i ≤ p ^ (G.h + G.step) :=
  Nat.pow_le_pow_right G.hp.le (G.large_height T i)

theorem corr_cap (n : ℕ) (T : Finset ℕ) (i : ℕ) (hi : i < (G.expanding n T).n) :
    (G.expanding n T).P i + (G.expanding n T).Q ≤ G.corrMax :=
  Nat.add_le_add_right (G.expands_le n T i hi) _

theorem schedule_bits (n : ℕ) (T : Finset ℕ) :
    HasBits (G.expanding n T) p G.h G.step T := fun _ _ => rfl

namespace Settings

variable {G} [NeZero q] [NeZero m]
variable (μ : Settings G)

def margin := min μ.τ (1 - max (1 - μ.α) μ.α)

omit [NeZero q] in
theorem margin_pos : 0 < μ.margin :=
  lt_min μ.τ_pos (sub_pos.mpr (max_lt (by linarith [μ.α_pos]) μ.α_lt))

def maskCost : ℝ := max (2 * Real.pi * ((p ^ G.h : ℕ) : ℝ)) μ.margin⁻¹

def history (j : ZMod m) (x : G.RootSchedules n) : History n G.A where
  layout := μ.layout j x.1 x.2
  root := ⟨G.A * x.1.val / G.B n, GridPath.root_div_lt (G.expanding n x.2) x.1⟩
  tall := x.2.val
  z := μ.state j x.1 x.2
  corr := (μ.path j x.1 x.2).corr
  mask i := ‖(GridLaw.uniform G.D G.nonempty).mask
    (G.phase n x.2 (angle j x.1) i)‖

variable (j : ZMod m) (x : G.RootSchedules n)

theorem history_mult (i : ℕ) :
    (μ.history j x).mult p G.h G.step i = ((p ^ G.height x.2 i : ℕ) : ℝ) := by
  change (p : ℝ)^G.h * ((p : ℝ)^G.step) ^
      (if i ∈ x.2.val then (1:ℕ) else 0) = _
  rw [GridAlphabet.height, Nat.cast_pow, pow_add]
  by_cases hc : i ∈ x.2.val <;> simp [hc]

theorem history_good {i k : ℕ} (hi : i ≤ (μ.history j x).layout.count)
    (hl : (μ.history j x).entry i ≤ k) (hr : k < (μ.history j x).exitTime i) :
    |μ.state j x.1 x.2 k| ≤ μ.τ := by
  let u := μ.layout j x.1 x.2
  have he : (μ.history j x).entry i + u.len i = u.pos i :=
    (μ.history j x).entry_add i
  exact not_lt.mp (u.good_run (μ.marks j x.1 x.2) hi (by omega) hr)

theorem history_motion :
    (μ.history j x).Motion p (q^G.w) G.h G.step G.corrMax where
  half := x.2.property
  corr := (μ.path j x.1 x.2).corr_bound (G.corr_cap n x.2)
  step i hi := by
    rw [μ.history_mult]
    exact (μ.path j x.1 x.2).step i hi
  zero i hi k hk hk' := by
    have hu := (μ.history j x).limits hi
    have hkn : k < 2*n := by omega
    let w := μ.path j x.1 x.2
    exact w.corr_zero (G.expands_le n x.2) μ.threshold hkn
      (μ.history_good j x hi hk (Nat.lt_of_succ_lt hk'))
      (μ.history_good j x hi (Nat.le_succ_of_le hk) hk')

theorem history_masks :
    (μ.history j x).Masks p G.h G.step μ.maskCost where
  unit i _ := ⟨norm_nonneg _, GridLaw.mask_norm_le _ _⟩
  jump i hi hl := by
    let u := μ.history j x
    let k := u.exitTime i - 1
    have hpos : u.exitTime i < 2*n := u.layout.pos_lt hi
    have hlt : k < 2*n := (Nat.sub_le _ _).trans_lt hpos
    have hk : k + 1 = u.exitTime i := by
      have he := u.entry_add i
      change 0 < u.layout.len i at hl
      unfold k
      omega
    have hbad : μ.τ < |μ.state j x.1 x.2 (k+1)| := by
      rw [hk]
      exact ((μ.marks j x.1 x.2) _ hpos).mpr ⟨i,hi,rfl⟩
    have hsmall : |μ.state j x.1 x.2 (k+1)| ≤ 1 - μ.margin := by
      refine abs_rep_le.trans ?_
      linarith [show μ.margin ≤ 1 - max (1 - μ.α) μ.α from min_le_right ..]
    have : NeZero G.A := ⟨G.posA.ne'⟩
    obtain ⟨_,_,hbal⟩ := G.balanced
    have hb := GridLaw.balanced_of_menu G.nonempty hbal
    rw [History.exitValue, μ.history_mult]
    exact hb.exit (fun d hd => (G.small d hd).le) G.posA
      (Nat.pow_pos (Nat.zero_lt_of_lt G.hq)) (Nat.pow_pos (Nat.zero_lt_of_lt G.hp))
      μ.margin_pos (μ.phase_state j x.1 x.2 k hlt) (μ.phase_state_succ j x.1 x.2 k hlt)
      hsmall ((min_le_left ..).trans hbad.le)

private theorem root_cancel {a b j m u : ℝ} (hb : b ≠ 0) (hm : m ≠ 0) :
    a * b * ((j + m*u) / (b*m)) = a*j/m + a*u := by
  field_simp

theorem history_zero :
    (μ.history j x).z 0 = rep μ.α ((G.A : ℝ) * j.val / m) := by
  change μ.state j x.1 x.2 0 = _
  unfold state
  apply rep_congr
  refine ⟨((G.A * x.1.val : ℕ) : ℤ), ?_⟩
  have hM : (G.expanding n x.2).mult 0 = G.A := by
    rw [GridWing.mult, (G.expanding n x.2).initial, mul_one]
    rfl
  have hQ : ((q^G.w : ℕ) : ℝ)^(2*n) = G.B n := by
    rw [← Nat.cast_pow, ← pow_mul]
  rw [hM, Nat.sub_zero, hQ, angle]
  simp only [Int.cast_natCast, Int.cast_mul, Nat.cast_add, Nat.cast_mul]
  exact root_cancel (a := G.A) (b := G.B n) (j := j.val) (u := x.1.val) (m := m)
    (by exact_mod_cast NeZero.ne (G.B n)) (by exact_mod_cast NeZero.ne m)

theorem history_injective (hc : Nat.Coprime p q) :
    ∀ x y : G.RootSchedules n,
      (μ.history j x).tall = (μ.history j y).tall →
      (μ.history j x).z (2*n) = (μ.history j y).z (2*n) →
      (μ.history j x).root = (μ.history j y).root → x = y := by
  rintro ⟨u,T⟩ ⟨v,U⟩ ht hz hr
  have he : T = U := Subtype.ext ht
  subst U
  have hd : G.A * u.val / G.B n = G.A * v.val / G.B n := congrArg Fin.val hr
  have hcop : Nat.Coprime ((G.expanding n T).R (G.expanding n T).n) (G.B n) := by
    change Nat.Coprime (G.R T (2*n)) (G.B n)
    rw [G.R_end T.property]
    exact (hc.pow_left _).pow_right _
  have hm : G.A * u.val % G.B n = G.A * v.val % G.B n :=
    (μ.path j u T).root_mod (μ.path j v T) (G.expanding_B T).symm hcop rfl hz
  have hu := Nat.mod_add_div (G.A * u.val) (G.B n)
  have hv := Nat.mod_add_div (G.A * v.val) (G.B n)
  rw [hm,hd] at hu
  have huv : u = v := ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left G.posA (hu.symm.trans hv))
  rw [huv]

def ensemble (hc : Nat.Coprime p q) :
    Ensemble (G.RootSchedules n) n G.A p (q ^ G.w) G.h G.step G.corrMax μ.maskCost where
  get := μ.history j
  motion := μ.history_motion j
  masks := μ.history_masks j
  longest x := μ.longest j x.1 x.2
  initial x y := (μ.history_zero j x).trans (μ.history_zero j y).symm
  injective := μ.history_injective j hc

theorem ensemble_scores (hc : Nat.Coprime p q) :
    (μ.ensemble (n := n) j hc).Scores (fun x => μ.scores j x.1 x.2) := by
  intro x
  refine ⟨rfl,rfl,?_⟩
  simp only [scores, schedule_wt]
  rfl

variable {i a r : ℕ}

theorem history_exit (hi : i ≤ (μ.history j x).layout.count)
    (hj : 0 < (μ.history j x).index i) :
    let u := μ.history j x
    u.exitValue p G.h G.step i =
      ((q^G.w : ℕ) : ℝ) * u.z (u.exitTime i) + u.corr (u.exitTime i-1) := by
  intro u
  obtain ⟨ht,hl⟩ := History.interior hi hj
  have hpos := u.layout.pos_lt ht
  have hk : u.exitTime i - 1 + 1 = u.exitTime i := by
    have := u.entry_add i
    change 0 < u.layout.len i at hl
    omega
  have hx : u.mult p G.h G.step (u.exitTime i - 1) * u.z (u.exitTime i - 1) -
      ((q^G.w : ℕ) : ℝ) * u.z (u.exitTime i - 1 + 1) = u.corr (u.exitTime i - 1) :=
    (μ.history_motion j x).step _ ((Nat.sub_le _ _).trans_lt hpos)
  rw [← hx,hk,History.exitValue]
  ring

theorem history_value (hi : i ≤ (μ.history j x).layout.count)
    (hj : 0 < (μ.history j x).index i) :
    let u := μ.history j x
    value p (q^G.w) G.h G.step (u.z (u.entry i)) (u.pair i) =
      u.exitValue p G.h G.step i := by
  intro u
  let L := u.layout.len i
  let s := u.entry i
  let w := G.expanding n x.2
  let a := μ.path j x.1 x.2
  have he : s + L = u.exitTime i := u.entry_add i
  obtain ⟨ht,hL⟩ := History.interior hi hj
  have hpos : u.exitTime i < 2*n := u.layout.pos_lt ht
  have hs : s + L ≤ w.n := he.trans_le hpos.le
  have hg : ∀ k, s ≤ k → k < s+L → |a.z k| ≤ μ.τ :=
    fun _ hk hk' => μ.history_good j x hi hk (hk'.trans_eq he)
  have hpair : u.pair i = (L,ones x.2 s (s+L)) := by rw [he]; rfl
  rw [hpair]
  have hv := a.value_eq (G.schedule_bits n x.2) (G.expands_le n x.2) μ.threshold
    (L := L) (s := s) hL hs hg
  rw [he] at hv ⊢
  exact hv.trans (μ.history_exit j x hi hj).symm

theorem exit_le (hi : i < (μ.history j x).layout.count) :
    |(μ.history j x).exitValue p G.h G.step i| ≤ ((p^(G.h+G.step) : ℕ) : ℝ) := by
  let u := μ.history j x
  let l := u.exitTime i - 1
  have hl : l < 2*n := (Nat.sub_le _ _).trans_lt (u.layout.pos_lt hi)
  have hz : |u.z l| ≤ 1 := ((μ.path j x.1 x.2).small l hl.le).le
  change |(μ.history j x).mult p G.h G.step l * u.z l| ≤ _
  rw [μ.history_mult, abs_mul, Nat.abs_cast]
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) hz).trans ?_
  exact_mod_cast Nat.pow_le_pow_right G.hp.le (G.large_height x.2 l)

theorem quietValue_of_run (hi : i ≤ (μ.history j x).layout.count)
    (hj : 0 < (μ.history j x).index i) (hQ : Rates.Quiet (μ.history j x).layout i a r) :
    QuietValue p (q^G.w) G.h G.step G.corrMax a r
      ((μ.history j x).exitValue p G.h G.step i) := by
  let u := μ.history j x
  let e := u.exitTime i
  let l := e - 1
  let w := μ.path j x.1 x.2
  have he : e < 2*n := u.layout.pos_lt (History.interior hi hj).1
  have hl : l < 2*n := (Nat.sub_le _ _).trans_lt he
  have hfull : e + 2^(r+a) ≤ 2*n := hQ.1
  have hgood (v : ℕ) (hv : 2^(r-a) ≤ v) (hv' : v < 2^(r+a)) :
      |w.z (e+v)| ≤ μ.τ := by
    apply le_of_not_gt
    intro hbad
    obtain ⟨t, ht', hpos⟩ := ((μ.marks j x.1 x.2) (e+v) (by omega)).mp hbad
    apply hQ.2
    exact ⟨t,ht', (Nat.add_le_add_left hv e).trans_eq hpos.symm,
      hpos.trans_lt (Nat.add_lt_add_left hv' e)⟩
  let tr := w.suffix (D := G.corrMax) (s := e) (R := 2^(r+a)) (G.schedule_bits n x.2) hfull
  refine ⟨tr, w.corr l, w.corr_bound (G.corr_cap n x.2) l hl,
    μ.history_exit j x hi hj, ?_⟩
  intro v hv hv'
  exact w.corr_zero (G.expands_le n x.2) μ.threshold
    (i := e+v) (show e+v < 2*n by omega)
    (hgood v hv (by omega)) (hgood (v+1) (by omega) hv')

def QuietExclusion (G : GridAlphabet p q) (a k n₀ : ℕ) : Prop :=
  ∀ j r : ℕ, n₀ + j/k ≤ r →
    ∀ L M e f : ℕ, L < M → 2^r ≤ M-L → M-L < 2^(r+1) →
    ∀ z : ℝ,
      let v := value p (q^G.w) G.h G.step z (L,e)
      let w := value p (q^G.w) G.h G.step z (M,f)
      Real.exp (-3 * Runs.scale j) ≤ |v| →
      Real.exp (-3 * Runs.scale j) ≤ |w| →
      QuietValue p (q^G.w) G.h G.step G.corrMax a r v →
      QuietValue p (q^G.w) G.h G.step G.corrMax a r w → False

end Settings
end GridAlphabet
end
end Erdos1110

namespace Erdos1110.Inverse
open Runs
noncomputable section

theorem value_growth {p q h t L e f : ℕ} {z : ℝ}
    (hp : 1 < p) (ht : 0 < t) (hef : e ≤ f) :
    (2:ℝ)^(f-e) * |value p q h t z (L,e)| ≤ |value p q h t z (L,f)| := by
  have hv : value p q h t z (L,f) = (p:ℝ)^(t*(f-e)) * value p q h t z (L,e) := by
    have he : height h t (L,f) = t*(f-e) + height h t (L,e) := by
      simp only [height]
      rw [add_left_comm, ← Nat.mul_add, Nat.sub_add_cancel hef]
    rw [value, value, he, pow_add]
    dsimp only
    ring
  rw [hv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^(t*(f-e)))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh : (2:ℕ)^(f-e) ≤ p^(t*(f-e)) :=
    (Nat.pow_le_pow_left (show 2 ≤ p from hp) (f-e)).trans
      (Nat.pow_le_pow_right hp.le (Nat.le_mul_of_pos_left _ ht))
  exact_mod_cast hh

end
end Erdos1110.Inverse

namespace Erdos1110.GridAlphabet.Settings
open Finset Inverse Runs
noncomputable section

variable {p q m n j U : ℕ} {G : GridAlphabet p q} [NeZero q] [NeZero m]
variable (μ : Settings G)

theorem count_displacement {e f : ℕ} {x y : ℝ} (hef : e ≤ f)
    (hsmall : Real.exp (-3 * scale j) ≤ |x|) (hbig : |y| ≤ U)
    (hgrow : (2:ℝ)^(f-e) * |x| ≤ |y|) :
    f ≤ e + U + 3*j := by
  have hexp : Real.exp (-3 * scale j) = ((2:ℝ)^(3*j))⁻¹ := by
    rw [← exp_scale, ← Real.exp_neg]
    congr 1
    unfold scale
    push_cast
    ring
  have hle := (mul_le_mul_of_nonneg_left hsmall
    (show (0:ℝ) ≤ 2^(f-e) by positivity)).trans (hgrow.trans hbig)
  rw [hexp, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hle
  have hu : (U:ℝ) ≤ 2^U := by exact_mod_cast (Nat.lt_two_pow_self (n := U)).le
  have hpow : (2:ℝ)^(f-e) ≤ 2^(U+3*j) :=
    hle.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (pow_add _ _ _).symm)
  have := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hpow
  omega

theorem admissible (b : ZMod m) (hc : Nat.Coprime p q) (F : Rates)
    (he : QuietExclusion G F.a (4*F.k) F.low) :
    (μ.ensemble (n := n) b hc).Admissible F (p^(G.h+G.step)) := by
  intro x y i hi hj hcut hl hx hy
  let u := μ.history b x
  let v := μ.history b y
  let z := u.z (u.entry i)
  let w := value p (q^G.w) G.h G.step z
  have hz : z = v.z (v.entry i) := (History.cut_info hcut).2.2
  change u.index i = v.index i at hl
  have hv₁ : w (u.layout.len i,(u.pair i).2) = u.exitValue p G.h G.step i :=
    μ.history_value b x hi hx.1
  have hv₂ : w (v.layout.len i,(v.pair i).2) = v.exitValue p G.h G.step i := by
    unfold w
    rw [hz]
    exact μ.history_value b y hj hy.1
  constructor
  · intro hL r hlo hhi hmin hxq hyq
    refine he (u.index i) r hmin _ _ (u.pair i).2 (v.pair i).2 hL hlo hhi z ?_ ?_ ?_ ?_
    · exact hx.2.trans_eq (congrArg abs hv₁.symm)
    · rw [hl]
      exact hy.2.trans_eq (congrArg abs hv₂.symm)
    · exact (congrArg (QuietValue p (q^G.w) G.h G.step G.corrMax F.a r) hv₁.symm).mp
        (μ.quietValue_of_run b x hi hx.1 hxq)
    · exact (congrArg (QuietValue p (q^G.w) G.h G.step G.corrMax F.a r) hv₂.symm).mp
        (μ.quietValue_of_run b y hj hy.1 hyq)
  · intro heq
    change u.layout.len i = v.layout.len i at heq
    change (v.pair i).2 ≤ (u.pair i).2 + _ + _
    rcases le_total (u.pair i).2 (v.pair i).2 with hef|hef
    · apply count_displacement hef hx.2 (μ.exit_le b y (History.interior hj hy.1).1)
      change (2:ℝ)^_ * |u.exitValue p G.h G.step i| ≤ |v.exitValue p G.h G.step i|
      rw [← hv₁,← hv₂,heq]
      exact value_growth G.hp G.tall hef
    · omega

theorem fibreBound_of_coprime (hc : Nat.Coprime p q) : μ.FibreBound := by
  have hq := Nat.one_lt_pow G.width.ne' G.hq
  obtain ⟨a,he⟩ := quiet_exclusion (t := G.step) G.corrMax G.hp hq
    (hc.pow_right G.w) G.expands
  obtain ⟨F,ha,hF⟩ := choose_rates a (P := QuietExclusion G a) he
  rw [← ha] at hF
  let A := max 1 μ.maskCost
  let B := Ensemble.blockCost G.A G.corrMax (p^(G.h+G.step)) F A
  refine ⟨F.loss+B+Real.log 2, 4*Real.exp B, 0, ?_⟩
  intro n m _ _ j
  have h := Ensemble.sum_tilt (μ.ensemble_scores (n := n) j hc) (μ.admissible j hc F hF)
    (Nat.pow_pos (Nat.zero_lt_of_lt G.hq)) (le_max_left 1 μ.maskCost) (le_max_right ..)
  simpa only [PathScore.allRoots,PathScore.root,Fintype.sum_prod_type] using h

end
end Erdos1110.GridAlphabet.Settings

end RunPhysical

section InverseWeights

namespace Erdos1110.Inverse

open Finset
noncomputable section

def charge (β : ℝ) (ℓ : ℕ) : ℝ := Real.exp (-β * Real.log (1 + (ℓ : ℝ)))

theorem charge_pos (β : ℝ) (ℓ : ℕ) : 0 < charge β ℓ := Real.exp_pos _

theorem charge_summable {β : ℝ} (hb : 1 < β) : Summable (charge β) := by
  apply ((Real.summable_one_div_nat_add_rpow 1 β).mpr hb).congr
  intro i
  have h : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [charge, abs_of_pos h, Real.rpow_def_of_pos h, one_div, ← Real.exp_neg]
  rw [add_comm (1 : ℝ), neg_mul, mul_comm]

def series (β : ℝ) := ∑' ℓ : ℕ, charge β ℓ

theorem series_nonneg (β : ℝ) : 0 ≤ series β :=
  tsum_nonneg fun i => (charge_pos β i).le

theorem charge_sum_le (n : ℕ) {β : ℝ} (hb : 1 < β) :
    (∑ i : Fin n, charge β i.val) ≤ series β := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (charge_summable hb).sum_le_tsum _ (fun i _ => (charge_pos β i).le)

theorem sum_via_key {ι κ : Type*} [Fintype κ] (s : Finset ι)
    (key : s → κ) (hinj : Function.Injective key)
    (f : ι → ℝ) (g : κ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (h : ∀ x : s, f x.val ≤ g (key x)) :
    ∑ i ∈ s, f i ≤ ∑ j, g j := by
  classical
  calc
    _ = ∑ x ∈ s.attach, f x.val := (sum_attach s f).symm
    _ ≤ ∑ x ∈ s.attach, g (key x) := sum_le_sum fun i _ => h i
    _ = ∑ j ∈ s.attach.image key, g j := (sum_image hinj.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg hg

theorem sum_over_functions {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (f : κ → ℝ) :
    (∑ w : ι → κ, ∏ i, f (w i)) = (∑ x, f x) ^ Fintype.card ι := by
  classical
  rw [← Fintype.prod_sum (fun (_ : ι) (x : κ) => f x), prod_const, card_univ]

theorem geom_half (N : ℕ) : (∑ j ∈ range N, (1/2 : ℝ)^j) ≤ 2 := by
  have h := geom_sum_mul_neg (1/2 : ℝ) N
  linarith only [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) N]

end
end Erdos1110.Inverse

end InverseWeights

section InverseTotal

namespace Erdos1110.Inverse

open Finset
noncomputable section

def cost (D : ℕ) (β : ℝ) := 2 * (((2*D+1 : ℕ) : ℝ)^2 * series β)

def mass (A S D : ℕ) (β : ℝ) :=
  (Fintype.card (GridPath.Tag A S) : ℝ) * cost D β * 2

theorem cost_nonneg (D : ℕ) (β : ℝ) : 0 ≤ cost D β := by
  have := series_nonneg β
  unfold cost
  positivity

theorem mass_nonneg (A S D : ℕ) (β : ℝ) : 0 ≤ mass A S D β := by
  have := cost_nonneg D β
  unfold mass
  positivity

variable {A S D n b : ℕ} {β c : ℝ}

def entryWeight (β : ℝ) (e : Entry n D) := charge β e.1.val

def keyWeight (β : ℝ) (k : Key A S n D b) := ∏ i, entryWeight β (k.2.2 i)

theorem keyWeight_nonneg (β : ℝ) (k : Key A S n D b) : 0 ≤ keyWeight β k :=
  prod_nonneg fun _ _ => (charge_pos _ _).le

theorem entryWeight_sum (n D : ℕ) (hb : 1 < β) :
    (∑ e : Entry n D, entryWeight β e) ≤ ((2*D+1 : ℕ) : ℝ)^2 * series β := by
  calc
    _ = ((2*D+1 : ℕ) : ℝ)^2 * ∑ i : Fin (n+1), charge β i.val := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl ?_
      intro i _
      simp [entryWeight, Letter, Fintype.card_prod, sq]
    _ ≤ _ := mul_le_mul_of_nonneg_left (charge_sum_le _ hb) (sq_nonneg _)

theorem keyWeight_sum (A S n D b : ℕ) (hb : 1 < β) :
    (∑ k : Key A S n D b, keyWeight β k) ≤
      (Fintype.card (GridPath.Tag A S) : ℝ) * cost D β ^ (b+1) := by
  rw [Fintype.sum_prod_type]
  have hW : (∑ w : Fin (b+1) → Entry n D, ∏ i, entryWeight β (w i)) =
      (∑ x : Entry n D, entryWeight β x) ^ (b+1) := by
    simpa only [Fintype.card_fin] using
      (sum_over_functions (ι := Fin (b+1)) (entryWeight (n := n) (D := D) β))
  simp only [keyWeight, Fintype.sum_prod_type, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [hW]
  have hNN : 0 ≤ ∑ e : Entry n D, entryWeight β e :=
    sum_nonneg fun _ _ => (charge_pos _ _).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold cost
  rw [mul_pow]
  apply mul_le_mul
  · exact_mod_cast (Nat.lt_two_pow_self (n := b+1)).le
  · exact pow_le_pow_left₀ hNN (entryWeight_sum n D hb) _
  · exact pow_nonneg hNN _
  · positivity

namespace GridPath

variable {w : GridWing} {m B : ℕ} [NeZero m] [NeZero B]

theorem code_weight (β : ℝ) {x : ZMod m × ZMod B} (p : GridPath w m B x)
    (u : RunLayout w.n) (S D b : ℕ) (hb : u.count = b) :
    Real.exp (-β * u.gaps) = keyWeight β (p.code u S D b hb) := by
  subst b
  change Real.exp (-β * u.gaps) =
    ∏ j : Fin (u.count+1), Real.exp (-β * Real.log (1 + (u.short j.val : ℝ)))
  rw [← Real.exp_sum, RunLayout.gaps, mul_sum, ← Fin.sum_univ_eq_sum_range]

variable (p : ∀ x : ZMod m × ZMod B, GridPath w m B x)
variable (u : ZMod m × ZMod B → RunLayout w.n)

theorem shell_bound (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hscale : m * B ≤ S * w.R w.n) (hP : ∀ i < w.n, w.P i + w.Q ≤ D)
    (hu : ∀ x, (p x).Supported (u x)) (hb : 1 < β) (b : ℕ) :
    (∑ x : ZMod m × ZMod B with (u x).count = b, Real.exp (-β * (u x).gaps)) ≤
      (Fintype.card (Tag w.A S) : ℝ) * cost D β ^ (b+1) := by
  let s := univ.filter (fun x => (u x).count = b)
  let f : s → Key w.A S w.n D b := fun x =>
    (p x.val).code (u x.val) S D b (mem_filter.mp x.property).2
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext ((p x.val).eq_of_code (p y.val) (u x.val) (u y.val)
      hB hcop hscale hP (hu _) (hu _) (mem_filter.mp x.property).2
      (mem_filter.mp y.property).2 h)
  exact (sum_via_key s f hi (fun x => Real.exp (-β * (u x).gaps))
    (keyWeight β) (keyWeight_nonneg β) (fun x =>
      ((p x.val).code_weight β (u x.val) S D b (mem_filter.mp x.property).2).le)).trans
    (keyWeight_sum w.A S w.n D b hb)

theorem grid_bound (hB : B = w.B) (hcop : Nat.Coprime (w.R w.n) B)
    (hscale : m * B ≤ S * w.R w.n) (hP : ∀ i < w.n, w.P i + w.Q ≤ D)
    (hu : ∀ x, (p x).Supported (u x)) (hb : 1 < β)
    (hc : cost D β * Real.exp (-c) ≤ 1/2) :
    (∑ x : ZMod m × ZMod B, Real.exp (-β * (u x).gaps - c * (u x).count)) ≤
      mass w.A S D β := by
  let H := (Fintype.card (Tag w.A S) : ℝ) * cost D β
  have hH : 0 ≤ H := mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _)
  have hm : ∀ x ∈ (univ : Finset (ZMod m × ZMod B)), (u x).count ∈ range (w.n+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (u x).count_le)
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ b ∈ range (w.n+1), H * (1/2 : ℝ)^b := by
      refine sum_le_sum ?_
      intro b _
      calc
        _ = (∑ x : ZMod m × ZMod B with (u x).count = b, Real.exp (-β * (u x).gaps)) *
            Real.exp (-c)^b := by
          rw [sum_mul]
          refine sum_congr rfl ?_
          intro x hx
          rw [(mem_filter.mp hx).2, sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
          congr 2
          ring
        _ ≤ (Fintype.card (Tag w.A S) : ℝ) * cost D β ^ (b+1) * Real.exp (-c)^b :=
          mul_le_mul_of_nonneg_right (shell_bound p u hB hcop hscale hP hu hb b)
            (pow_nonneg (Real.exp_pos _).le _)
        _ = H * (cost D β * Real.exp (-c))^b := by
          unfold H
          rw [mul_pow, pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (cost_nonneg _ _) (Real.exp_pos _).le) hc _) hH
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_half _) hH

end GridPath
end
end Erdos1110.Inverse

namespace Erdos1110.Inverse

open Finset
noncomputable section

variable {m B A S D : ℕ} [NeZero m] [NeZero B] {ι : Type*} [Fintype ι]
variable {β c : ℝ}

structure Certificate (A S D : ℕ) (μ : ℝ) (f : ZMod m → ZMod B → PathScore) where
  wing : GridWing
  path : ∀ x : ZMod m × ZMod B, GridPath wing m B x
  layout : ZMod m × ZMod B → RunLayout wing.n
  root_modulus : B = wing.B
  initial : wing.A = A
  coprime : Nat.Coprime (wing.R wing.n) B
  scale : m * B ≤ S * wing.R wing.n
  alphabet : ∀ i < wing.n, wing.P i + wing.Q ≤ D
  supported : ∀ x, (path x).Supported (layout x)
  weight : ∀ j u, (f j u).weight ≤ μ
  bad : ∀ j u, (f j u).bad = ((layout (j,u)).count : ℝ)
  gaps : ∀ j u, (f j u).gaps = (layout (j,u)).gaps

theorem Certificate.bound {μ : ℝ} {f : ZMod m → ZMod B → PathScore}
    (p : Certificate A S D μ f) (hμ : 0 ≤ μ) (hb : 1 < β)
    (hc : cost D β * Real.exp (-c) ≤ 1/2) :
    (∑ j, ∑ u, (f j u).tilt (-β) c) ≤ μ * mass A S D β := by
  have hh := GridPath.grid_bound p.path p.layout p.root_modulus p.coprime p.scale
    p.alphabet p.supported hb hc
  rw [p.initial] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hμ)
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [PathScore.tilt, p.bad j u, p.gaps j u]
  exact mul_le_mul_of_nonneg_right (p.weight j u) (Real.exp_pos _).le

theorem total (p : ZMod m → ZMod B → ι → PathScore) (μ : ι → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (h₁ : ∑ i, μ i ≤ 1)
    (hw : ∀ i, Certificate A S D (μ i) (fun j u => p j u i)) (hb : 1 < β)
    (hc : cost D β * Real.exp (-c) ≤ 1/2) :
    (∑ j, PathScore.allRoots p (-β) c j) ≤ mass A S D β := by
  unfold PathScore.allRoots PathScore.root
  calc
    _ = ∑ i, ∑ j, ∑ u, (p j u i).tilt (-β) c := by
      simp_rw [sum_comm (s := (univ : Finset (ZMod B))) (t := (univ : Finset ι))]
      rw [sum_comm]
    _ ≤ ∑ i, μ i * mass A S D β :=
      sum_le_sum fun i _ => (hw i).bound (hμ i) hb hc
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (mass_nonneg _ _ _ _) h₁

theorem cost_small {β c : ℝ} {D : ℕ} (hc : Real.log (1 + 2 * cost D β) ≤ c) :
    cost D β * Real.exp (-c) ≤ 1/2 := by
  have he : 1 + 2 * cost D β ≤ Real.exp c := by
    exact (Real.log_le_iff_le_exp (by have := cost_nonneg D β; positivity)).mp hc
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

end
end Erdos1110.Inverse

end InverseTotal

section MajorArcsInverse

namespace Erdos1110.GridAlphabet

open Finset Inverse
noncomputable section

variable {p q m n S : ℕ} (G : GridAlphabet p q)

theorem maskProduct_le (n : ℕ) (t : Finset ℕ) (x : ℝ) :
    G.maskProduct n t x ≤ 1 :=
  prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => GridLaw.mask_norm_le _ _)

theorem schedule_mass (n : ℕ) :
    ∑ t : ↥(tallSets n), (schedules n).wt t = 1 :=
  (sum_attach (tallSets n) (schedules n).wt).trans (schedules n).mass

namespace Settings
variable {G} (μ : Settings G) [NeZero q] [NeZero m]

def certificate (hc : Nat.Coprime p q) (scale : m * G.B n ≤ S * p ^ (G.pairHeight * n))
    (t : ↥(tallSets n)) :
    Certificate G.A S G.correctionBound ((schedules n).wt t)
      (fun (j : ZMod m) (u : ZMod (G.B n)) => μ.scores j u t) where
  wing := G.expanding n t
  path x := μ.path x.1 x.2 t
  layout x := μ.layout x.1 x.2 t
  root_modulus := (G.expanding_B t).symm
  initial := rfl
  coprime := by
    change Nat.Coprime (G.R t (2 * n)) (G.B n)
    rw [G.R_end t.property]
    exact hc.pow _ _
  scale := by
    change m * G.B n ≤ S * G.R t (2 * n)
    rw [G.R_end t.property]
    exact scale
  alphabet i _ := Nat.add_le_add_right (Nat.pow_le_pow_right G.hp.le (G.large_height t i)) _
  supported x := GridPath.supported_of_marks _ _
    (fun i _ => Nat.pow_le_pow_right G.hp.le (G.large_height t i)) μ.threshold
    (μ.marks x.1 x.2 t)
  weight j u := mul_le_of_le_one_right ((schedules n).nonneg _ t.property)
    (G.maskProduct_le n t (angle j u))
  bad _ _ := rfl
  gaps _ _ := rfl

theorem total {β c : ℝ}
    (hc : Nat.Coprime p q) (scale : m * G.B n ≤ S * p ^ (G.pairHeight * n))
    (hβ : 1 < β) (hcost : Real.log (1 + 2 * Inverse.cost G.correctionBound β) ≤ c) :
    (∑ j : ZMod m, PathScore.allRoots (μ.scores (n := n)) (-β) c j) ≤
      Inverse.mass G.A S G.correctionBound β :=
  Inverse.total _ (fun t => (schedules n).wt t) (fun t => (schedules n).nonneg _ t.property)
    (schedule_mass n).le (μ.certificate hc scale) hβ (Inverse.cost_small hcost)

theorem oneWing {a β c C : ℝ}
    (hc : Nat.Coprime p q) (scale : m * G.B n ≤ S * p ^ (G.pairHeight * n))
    (hβ : 1 < β) (hcost : Real.log (1 + 2 * Inverse.cost G.correctionBound β) ≤ c)
    (hC : Inverse.mass G.A S G.correctionBound β ≤ C)
    (hf : ∀ j : ZMod m, PathScore.allRoots (μ.scores (n := n)) a c j ≤ C) :
    PathScore.OneWing (μ.scores (n := n) (m := m)) a β c C :=
  ⟨hf, (μ.total hc scale hβ hcost).trans hC⟩

theorem inverseBound (hc : Nat.Coprime p q) : μ.InverseBound := by
  intro S _
  refine ⟨Real.log (1 + 2 * Inverse.cost G.correctionBound (11/10)),
    Inverse.mass G.A S G.correctionBound (11/10), 0, ?_⟩
  intro n m hm _ _ hfit
  exact μ.total hc hfit.2 (by norm_num) le_rfl

end Settings
end
end Erdos1110.GridAlphabet

end MajorArcsInverse
