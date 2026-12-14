import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.ScaleBounds
section
section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn

theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le

set_option maxRecDepth 4000 in
theorem B_pos : 0 < σ.B := by
  rw [B]
  have hall : ∀ n : ℕ, 0 < σ.S ^ n := fun n => pow_pos σ.S_pos n
  exact hall 200
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)

instance : NeZero σ.n := ⟨σ.n_pos.ne'⟩
instance : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
instance : NeZero σ.N := ⟨σ.N_pos.ne'⟩

theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)

theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one

theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem kappa_pos : 0 < σ.kappa := pow_pos σ.S_pos _
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _

set_option maxRecDepth 4000 in
theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  have h0 : 0 < (1000 : ℝ) * (σ.n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)
  have h : ∀ x : ℝ, 0 < x → 0 < (1000 : ℝ) * (σ.n : ℝ) * x := fun x hx => mul_pos h0 hx
  exact h σ.B σ.B_pos

set_option maxRecDepth 4000 in
theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  have h0 : 0 < (100 : ℝ) * (σ.n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)
  have h : ∀ x : ℝ, 0 < x → 0 < (100 : ℝ) * (σ.n : ℝ) * x := fun x hx => mul_pos h0 hx
  exact h σ.B σ.B_pos

end OAI.NumberTheory.ABC.Scale
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.ListAux
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

namespace Param

theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one

theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs

  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs

  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Count.Statement
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {R : Type*} [CommRing R]

def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0

def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0

variable [Fact p.Prime]

def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx

variable (p)

def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]

def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)

def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)

end OAI.NumberTheory.ABC.Count
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Statement
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter

def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)

section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]

def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)

def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end

def zBad (s T₀ : ℕ) : ℕ := (8*T₀)^(2^s)

def TargetLemma : Prop :=
  ∀ {s T₀ : ℕ} [NeZero s] {ε : ℝ} {ι : Type} [Fintype ι],
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2 * (s : ℝ) ≤ ε * T₀ →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∃ S : Finset K, S.card ≤ zBad s T₀ ∧
          ∀ x y : W p s K, y.slot 0 ≠ 0 → x.slot 0 / y.slot 0 ∉ S →
          ∀ T : ℕ, T₀ ∣ T →
            ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0

end OAI.NumberTheory.ABC.Vanishing
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Selection
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Filter OAI.NumberTheory.ABC.Witt Vanishing

theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩

private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩

private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]

private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij

namespace Param

variable (P : Param) [NeZero P.s]

def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0

theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes

  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i

end Param

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Saving
section
section

namespace OAI.NumberTheory.ABC.Rational

variable {Row Col : Type*}

def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))

def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)

end OAI.NumberTheory.ABC.Rational
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Probe
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

namespace Param
variable (P : Param)

abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)

abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))

def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊

structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))

structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)

end Param

def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.IntegerObstruction
section
section

namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt

def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))

end OAI.NumberTheory.ABC.Rational
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.ResidualCondition
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt

def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))

def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Directions
section
section

namespace OAI.NumberTheory.ABC.Rational

variable {R : Type*} [Ring R]

def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]

def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]

def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0

variable {S T : Type*} [Ring S] [Ring T]

theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]

end OAI.NumberTheory.ABC.Rational
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.ResidualLemma
section
section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Splitting
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Assembly
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction

namespace Param

variable {P : Param}

private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]

private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small

private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩

  apply ho P.scale (asSeed hP ha hb hspace he)
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩

end Param

theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩

  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)

  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)

  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _

end OAI.NumberTheory.ABC.Rational
end
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Deduction
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩

private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)

end OAI.NumberTheory.ABC.Rational
end
end
end
