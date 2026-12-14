import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part008LocalInterpolation
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part009FinitePlace
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part045TwoPlaceSampling
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part048VolumeBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TensorPowerBounds
section

/-!
# Tensor power and coefficient bounds for Laurent rows

Decompose a tensor power by port multiplicity and Laurent exponent.
The numbers of relevant indices grow polynomially. Local height bounds
control the cost of the summands. A lower estimate follows by allowing
phase choices for a fixed coefficient. These estimates give the upper
and lower comparisons for the common Laurent-matrix cost.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.Power

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat
open scoped Classical

variable {X J : Type} (A : Row J X) {n : ℕ}

open ModeTests

abbrev RowSector (n : ℕ) := Sector A.portLayout.net n
abbrev SectorEntries (s : RowSector A n) := (Fin n → X) × s.Seat

def pack (s : RowSector A n) : Matrix (Fin n → X) s.Seat (Laurent J) :=
  Matrix.of (fun x y => ∏ i, A.mat (x i) (y.val i))

def cert (s : RowSector A n) (a : J → ℤ) :=
  Laurent.coeffMat (pack A s) a

def paper (s : RowSector A n) (a : J → ℤ) : SectorEntries A s → ℂ :=
  vec (cert A s a)

abbrev hub (h : ℝ) := Side.east.hub h
abbrev scene (h : ℝ) := A.portLayout.scene (hub h) X

variable [Fintype J] [Fintype X]

abbrev track (σ : ℂ →+* ℂ) (z : J → ℂˣ) : RowTest X := ⟨A.eval σ z, 0⟩

def dock (s : RowSector A n) (h : ℝ) : Layout Plane (SectorEntries A s) :=
  (Layout.atom (hub h) _).prod (s.net.map wall)

def load (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) : SectorEntries A s → ℂ :=
  VolumeComparison.sectorTensor (track A σ z) s

lemma load_eq (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s = vec (Laurent.run σ z (pack A s)) := by
  funext ⟨x,y⟩
  exact (map_prod (Laurent.eval σ z) (fun i => A.mat (x i) (y.val i)) Finset.univ).symm

def deg : ℕ := (Laurent.exists_box_family (vec A.mat)).choose

lemma pack_box (s : RowSector A n) (x y) :
    ((pack A s) x y).coeff.support ⊆ Laurent.box J (n * deg A) := by
  simpa only [pack, Matrix.of_apply, Finset.card_univ, Fintype.card_fin] using
    Laurent.prod_support_in_box (s := Finset.univ)
      (f := fun i => A.mat (x i) (y.val i)) (d := deg A)
      (fun i _ => (Laurent.exists_box_family (vec A.mat)).choose_spec (x i, y.val i))

lemma mem_box {s : RowSector A n} {a} (h : paper A s a ≠ 0) :
    a ∈ Laurent.box J (n * deg A) := by
  obtain ⟨⟨x,y⟩,hxy⟩ := Function.ne_iff.mp h
  exact pack_box A s x y (Finsupp.mem_support_iff.mpr hxy)

lemma load_sum (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s =
      ∑ a ∈ Laurent.box J (n * deg A), (Laurent.powz z a : ℂ) • (σ ∘ paper A s a) := by
  rw [load_eq]
  funext ⟨x,y⟩
  rw [Finset.sum_apply]
  exact Laurent.eval_eq_sum σ z _ (pack_box A s x y)

lemma extract {s : RowSector A n} {a} (ha : paper A s a ≠ 0)
    {w : Place} (G : Laurent.InterpolationGrid w J (n * deg A))
    (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (Laurent.powz z a : ℂ) • (σ ∘ paper A s a) =
      ∑ j, G.w a j • load A σ (z * G.u j) s := by
  funext ⟨x,y⟩
  rw [Finset.sum_apply]
  simp_rw [load_eq]
  exact G.extract (mem_box A ha) σ z (pack_box A s x y)

lemma shift [Nonempty X] {s : RowSector A n} {a} (ha : paper A s a ≠ 0)
    {d g : ℝ} (hd : 1 ≤ d) (hx : Fintype.card X ≤ d) (hr : A.HasRoom d)
    (h t : ℝ) (hg : 0 < g) :
    Move t (dock A s h) ((dock A s (h+2*g)).map (· + -hub g))
      (n * (Real.log d * VolumeComparison.rate t g) -
        ((A.portLayout.sites.card : ℝ) + 1) * |ThermalPrice.reward t g|) := by
  obtain ⟨G⟩ := Laurent.exists_interpolationGrid (.arch 1) J (n * deg A)
  obtain ⟨z,hz⟩ : ∃ z, load A (.id _) z s ≠ 0 := by
    by_contra! bad
    exact (smul_ne_zero (Units.ne_zero _) ha) ((extract A ha G (.id _) 1).trans (by simp [bad]))
  refine VolumeComparison.shift (track A (.id _) z) s hz hd hx (Room.mono hr le_rfl ?_) .east h t hg
  rintro j ⟨i,hij⟩
  exact ⟨i, fun h => hij ((congrArg (Laurent.eval (.id _) z) h).trans (map_zero _))⟩

lemma pays_pack (s : RowSector A n) {w : Place} {c} (hc : Laurent.Pays w c A.mat) :
    Laurent.Pays w (n * c) (pack A s) := by
  let T := Matrix.of (fun (x : Fin n → X) (y : Fin n → A.portLayout.port) =>
    ∏ i, A.mat (x i) (y i))
  suffices h : Laurent.Pays w (n * c) T from
    h.submatrix Function.injective_id Subtype.val_injective
  intro z hz
  replace hc := hc z hz
  have hp : Real.exp (n*c) = ∏ _ : Fin n, Real.exp c := by
    simp [Real.exp_nat_mul]
  cases w with
  | arch σ =>
    rw [MatrixHeight.LocalBound, ← op_iff, hp]
    convert Op.pi (fun _ : Fin n => (op_iff ..).mpr hc.arch) using 1
    ext; simp [Laurent.run_apply, T]
  | fin v =>
    intro x y
    rw [hp, Laurent.run_apply]
    simp only [T, Matrix.of_apply, map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => hc _ _)

lemma pays (s : RowSector A n) (a : J → ℤ) {w : Place} {c} (hc : Laurent.Pays w c A.mat) :
    MatrixHeight.LocalBound w (n * c) (cert A s a) :=
  (pays_pack A s hc).coeff a

def send (s : RowSector A n) : SectorEntries A s → (Fin n → X × A.portLayout.port) :=
  fun p i => (p.1 i, p.2.val i)

lemma send_local (s : RowSector A n) (h : ℝ) :
    (dock A s h).Local ((scene A h).pow n) (send A s) :=
  VolumeComparison.sectorEmbedding_local (track A (.id _) 1) s (hub h)

lemma send_inj (s : RowSector A n) : Function.Injective (send A s) :=
  VolumeComparison.sectorEmbedding_injective (track A (.id _) 1) s

def sites (h : ℝ) := insert (hub h) (scene A h).finite_supp.toFinset

omit [Fintype J] in
lemma sites_ne (h : ℝ) : (sites A h).Nonempty := Finset.insert_nonempty ..

omit [Fintype J] in
lemma scene_supp (h : ℝ) (n : ℕ) : ((scene A h).pow n).supp ⊆ sites A h := by
  simp only [sites, Finset.coe_insert, Set.Finite.coe_toFinset]
  exact ((scene A h).supp_pow n).trans (Set.subset_insert ..)

lemma dock_supp (s : RowSector A n) (h : ℝ) : (dock A s h).supp ⊆ sites A h := by
  rintro z ⟨x,y,hxy⟩
  exact scene_supp A h n
    ⟨_,_,mt ((send_local A s h).rel_iff (send_inj A s) z x y).mp hxy⟩

def sheet (σ : ℂ →+* ℂ) (z : J → ℂˣ) : X × A.portLayout.port → ℂ :=
  vec (A.eval σ z).mat

lemma load_pull (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s = tpow (sheet A σ z) n ∘ send A s := rfl

lemma cover (σ : ℂ →+* ℂ) (z : J → ℂˣ) (n : ℕ) :
    tpow (sheet A σ z) n =
      ∑ s : RowSector A n, Function.extend (send A s) (load A σ z s) 0 := by
  refine (VolumeComparison.cover (track A σ z) n).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  funext w
  have : VolumeComparison.slice (track A σ z) s w =
      ∑ p, load A σ z s p * (if send A s p = w then 1 else 0) := VolumeComparison.extend _ _ _
  rw [this]
  by_cases h : w ∈ Set.range (send A s)
  · obtain ⟨p,rfl⟩ := h
    simp [(send_inj A s).eq_iff, (send_inj A s).extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    simp [show ∀ p, send A s p ≠ w from fun p e => h ⟨p,e⟩]

lemma sheet_pow_ne [Nonempty X] (σ : ℂ →+* ℂ) (z : J → ℂˣ) (n : ℕ) :
    tpow (sheet A σ z) n ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show sheet A σ z ≠ 0 from (A.eval σ z).vec_ne)
  exact Function.ne_iff.mpr ⟨fun _ => i, by simpa using pow_ne_zero n hi⟩

/-! ## Loss and weight -/

open Filter Topology

/-- For n > 0, universal slot budget for port sectors, coefficient exponents
and InterpolationGrid samples (any one sum at a time). -/
def slots (n : ℕ) : ℕ :=
  ((2 * deg A + 2) * n) ^ (Fintype.card A.portLayout.port + Fintype.card J)

lemma bay_slots (hn : 0 < n) : Fintype.card (RowSector A n) ≤ slots A n := by
  refine (card_sector _ _).trans ?_
  unfold slots
  gcongr
  · exact Nat.mul_pos (by omega) hn
  · rw [Nat.add_mul]
    omega
  · omega

lemma grid_slots (hn : 0 < n) :
    (2 * (n * deg A) + 2) ^ Fintype.card J ≤ slots A n := by
  unfold slots
  gcongr
  · exact Nat.mul_pos (by omega) hn
  · rw [mul_comm n, ← mul_assoc, Nat.add_mul]
    omega
  · omega

lemma box_slots (hn : 0 < n) : (Laurent.box J (n * deg A)).card ≤ slots A n := by
  rw [Laurent.card_box]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (grid_slots A hn)

lemma pay_slots {D a b : ℝ}
    (h : ∀ n : ℕ, 0 < n → n * D ≤ a * Real.log (slots A n) + b) :
    D ≤ 0 := by
  have t : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let m : ℕ := 2 * deg A + 2
  let k : ℕ := Fintype.card A.portLayout.port + Fintype.card J
  have t' : Tendsto (fun n : ℕ =>
      (a*k) * (Real.log n / n) + (a*k * Real.log m + b) / n) atTop (𝓝 0) := by
    simpa using (t.const_mul (a*k)).add
      (tendsto_const_div_atTop_nhds_zero_nat (a*k * Real.log m + b))
  refine ge_of_tendsto t' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, ← add_div, le_div_iff₀' (by positivity)]
  apply (h n hn).trans
  rw [show slots A n = (m*n)^k from rfl, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      Real.log_mul (by unfold m; positivity) (by positivity)]
  exact le_of_eq (by ring)

def risk (h t : ℝ) : ℝ := max 0 (Tensor.Flat.width (sites A h)) + t

def loss (h t : ℝ) (n : ℕ) : ℝ := risk A h t * Real.log (slots A n)

def credit (r : J → ℝ) (a : J → ℤ) : ℝ := ∑ j, (a j : ℝ) * r j

def size (X : Type) [Fintype X] := Real.log (Fintype.card X)

def weight [Nonempty X] (v : Profile) (r : J → ℝ) (h : ℝ) (s : RowSector A n) (a : J → ℤ) :=
  ice v (dock A s h) (paper A s a) + credit r a - n * h * size X

/-- Affine caps on power-sector cold bids, allowing logarithmic loss. -/
def Cap [Nonempty X] (v : Profile) (r : J → ℝ) (h b : ℝ) : Prop :=
  ∃ k c : ℝ, ∀ n : ℕ, 0 < n → ∀ (s : RowSector A n) (a), paper A s a ≠ 0 →
    weight A v r h s a ≤ n*b + k * Real.log (slots A n) + c

/-- Cold price, an asymptotic slope. -/
def price (v : Profile) (r : J → ℝ) (h : ℝ) :=
  if _ : Nonempty X then sInf {b | Cap A v r h b} else 0

variable [Nonempty X]

/-- DiskReturn-posed at one hub. -/
def ProperAt (v : Profile) (r : J → ℝ) (h : ℝ) : Prop :=
  IsGLB {b | Cap A v r h b} (price A v r h)

lemma properAt {v : Profile} {r : J → ℝ} {h}
    (hne : ∃ b, Cap A v r h b)
    (hb : ∃ c, ∀ b, Cap A v r h b → c ≤ b) : ProperAt A v r h := by
  rw [ProperAt, price, dite_eq_left ‹Nonempty X›]
  obtain ⟨c,hc⟩ := hb
  exact isGLB_csInf hne ⟨c,fun _ => hc _⟩

/-- What the bridge delivers after accounting for thermal prices.
`F` will typically be a mean of upper bounds for actual warm prices.
The estimate is for each sector and nonzero coefficient; `c` is
a height budget *before* taking powers. -/
def Receipt (v : Profile) (r : J → ℝ) (h t c F : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : RowSector A n) (a), paper A s a ≠ 0 →
    ∀ (k : ℝ) (d : Plane) (m : ℝ),
      Move t (dock A s h) ((dock A s k).map (· + d)) m →
      2 * weight A v r k s a - weight A v r h s a + m ≤
        n * (F + t*c + (t/2 + 2*h - 2*k) * size X) + loss A h t n

variable {A} {v : Profile} {r : J → ℝ} {h t c F : ℝ}

lemma Receipt.cap (R : Receipt A v r h t c F) :
    Cap A v r h (F + t * (c + size X / 2)) := by
  refine ⟨risk A h t, 0, fun n hn s a ha => ?_⟩
  have hr := R hn s a ha h 0 0 (by
    rw [show (· + 0 : Plane → Plane) = id by ext; simp, Layout.map_id]
    exact Move.refl ..)
  unfold loss at hr
  linear_combination hr

lemma Receipt.bound (R : Receipt A v r h t c F) (P : ProperAt A v r h) :
    price A v r h ≤ F + t * (c + size X / 2) := P.1 R.cap

lemma Receipt.lower (R : Receipt A v r h t c F) (ht : 0 < t)
    (P : ∀ k, ProperAt A v r k)
    {d g : ℝ} (hx : Fintype.card X ≤ d) (hr : A.HasRoom d) (hg : 0 < g) :
    2 * price A v r (h+2*g) - price A v r h - penalty t g c d (Fintype.card X) ≤ F := by
  have hd : 1 ≤ d := le_trans (by exact_mod_cast Fintype.card_pos (α := X)) hx
  have hlog := Real.log_le_log (by positivity) hx
  rw [sub_le_iff_le_add, sub_le_comm]
  refine (P h).2 (fun b hb => ?_)
  rw [sub_le_iff_le_add, ← le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  apply (P _).1
  obtain ⟨K,C,hb⟩ := hb
  refine ⟨(K + risk A h t)/2,
    (C + ((A.portLayout.sites.card : ℝ)+1) * |reward t g|)/2, fun n hn s a ha => ?_⟩
  have hm := R hn s a ha _ _ _ (shift A ha hd hx hr h t hg)
  unfold loss VolumeComparison.rate size at hm
  unfold penalty
  linear_combination (hb n hn s a ha + hm + n*(t/2)*hlog)/2

/-! ## Local estimates -/

/-- A common interface on thermal log-prices for a single sample.
`w` is the measuring place for actual warm prices; `src` is for
local arithmetic costs (before applying `σ`). -/
structure Meter (v : Profile) (t : ℝ) where
  w : Place
  src : Place
  σ : ℂ →+* ℂ
  pos : 0 < t
  tax : ℝ
  log : ∀ {Y : Type} [Finite Y] [Nonempty Y], Layout Plane Y → (Y → ℂ) → ℝ
  cap {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane (Y × Z)) (M : Matrix Y Z ℂ)
    (hn : vec M ≠ 0) {c} (hc : MatrixHeight.LocalBound src c M) :
    log L (σ ∘ vec M) ≤ ice v L (vec M) + t*c + tax * size Y
  smul {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y)
    {x} {c : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) :
    log L (c • x) = t * Real.log (w.abv c) + log L x
  pow {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (x) (n : ℕ) :
    log (L.pow n) (tpow x n) = n * log L x
  pull {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {L : Layout Plane Y} {K : Layout Plane Z} {f : Y → Z}
    (hl : L.Local K f) (hf : Function.Injective f) {x} (hx : x ∘ f ≠ 0) :
    log L (x ∘ f) ≤ log K x
  pull_eq {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {L : Layout Plane Y} {K : Layout Plane Z} {f : Y → Z}
    (hl : L.Local K f) (hf : Function.Injective f) (x)
    (hx : ∀ j ∉ Set.range f, x j = 0) :
    log L (x ∘ f) = log K x
  sum {Y I : Type} [Finite Y] [Nonempty Y] [Fintype I] [Nonempty I]
    {L : Layout Plane Y} {S : Finset Plane}
    (hs : S.Nonempty) (hl : L.supp ⊆ S) {x : I → Y → ℂ} (hx : ∑ i, x i ≠ 0)
    {b} (hb : ∀ i, x i ≠ 0 → log L (x i) ≤ b) :
    log L (∑ i, x i) ≤ (Tensor.Flat.width S + t) * Real.log (Fintype.card I) + b

namespace Meter

/-- Current warm price. -/
def value (P : Meter v t) (A : Row J X) (h : ℝ) (z : J → ℂˣ) :=
  P.log (scene A h) (sheet A P.σ z) - (h + P.tax) * size X

variable (P : Meter v t) {Y : Type} [Finite Y] [Nonempty Y]

omit [Nonempty X] in
lemma pay_sum {I : Type} [Fintype I]
    (hi : Fintype.card I ≤ slots A n)
    {L : Layout Plane Y} (hl : L.supp ⊆ sites A h)
    {x : I → Y → ℂ} (hx : ∑ i, x i ≠ 0)
    {b} (hb : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ loss A h t n + b := by
  cases isEmpty_or_nonempty I
  · simp at hx
  refine (P.sum (sites_ne A h) hl hx hb).trans (add_le_add_left ?_ _)
  exact mul_le_mul (add_le_add_left (le_max_right ..) _)
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hi))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    (add_nonneg (le_max_left ..) P.pos.le)

omit [Finite Y] [Nonempty Y] in
lemma conj_ne {x : Y → ℂ} : P.σ ∘ x ≠ 0 ↔ x ≠ 0 := by
  simp [Function.ne_iff]

variable {z : J → ℂˣ}

lemma scale (L : Layout Plane Y) {x} (hx : x ≠ 0) (a : J → ℤ)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t)) :
    P.log L ((Laurent.powz z a : ℂ) • x) = credit r a + P.log L x := by
  rw [P.smul L (Units.ne_zero _) hx, Laurent.log_abv_powz, credit, Finset.mul_sum]
  have ht := P.pos
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hz, Real.log_exp]; field_simp

/-- At a fixed n, the maximum cold weight controls the warm value
at **every** phase. -/
lemma test (hn : 0 < n)
    (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {b} (hb : ∀ (s : RowSector A n) (a), paper A s a ≠ 0 → weight A v r h s a ≤ b) :
    n * (P.value A h z - t*c) ≤ b + 2 * loss A h t n := by
  let B := b + n*(t*c + (h + P.tax)*size X)
  suffices hm : P.log ((scene A h).pow n) (tpow (sheet A P.σ z) n) ≤
      loss A h t n + (loss A h t n + B) by
    rw [P.pow] at hm
    unfold B at hm
    unfold value
    linear_combination hm
  have hx := sheet_pow_ne A P.σ z n
  rw [cover] at hx ⊢
  refine P.pay_sum (bay_slots A hn) (scene_supp A h n) hx ?_
  intro s hs
  rw [← P.pull_eq (send_local A s h) (send_inj A s)
    (Function.extend _ _ 0) (fun _ h => Function.extend_apply' _ _ _ h),
    Function.extend_comp (send_inj A s)]
  have hl : load A P.σ z s ≠ 0 := by
    intro he
    apply hs
    rw [he]
    funext i
    simp [Function.extend]
  rw [load_sum, ← Finset.sum_attach] at hl ⊢
  refine P.pay_sum (by rw [Fintype.card_coe]; exact box_slots A hn) (dock_supp A s h) hl ?_
  rintro ⟨a,_⟩ hne
  have hσ := (smul_ne_zero_iff.mp hne).2
  have ha := P.conj_ne.mp hσ
  rw [P.scale _ hσ _ hz]
  have hp : P.log (dock A s h) (P.σ ∘ paper A s a) ≤
      ice v (dock A s h) (paper A s a) + t*(n*c) + P.tax * size (Fin n → X) :=
    P.cap _ (cert A s a) ha (pays A s a hc)
  rw [show size (Fin n → X) = n * size X from by simp [size, Real.log_pow]] at hp
  unfold weight at hb
  unfold B
  linear_combination hp + hb s a ha

lemma upper_cap (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {b} (hb : Cap A v r h b) :
    P.value A h z ≤ b + t*c := by
  obtain ⟨K,C,hb⟩ := hb
  rw [← sub_nonpos]
  apply pay_slots A (a := K + 2 * risk A h t) (b := C)
  intro n hn
  have hm := P.test hn hc hz (hb n hn)
  unfold loss at hm
  linear_combination hm

lemma upper (H : ProperAt A v r h)
    (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t)) :
    P.value A h z ≤ price A v r h + t*c :=
  sub_le_iff_le_add.mp (H.2 (fun _ hb => sub_le_iff_le_add.mpr (P.upper_cap hc hz hb)))

/-- A uniform (in Meter) crude bound using just n=1. -/
lemma crude (A : Row J X) (v : Profile) (r : J → ℝ) (h t : ℝ) :
    ∃ b, ∀ (P : Meter v t) (z : J → ℂˣ), (∀ j, P.w.abv (z j) = Real.exp (r j / t)) →
      ∀ c, Laurent.Pays P.src c A.mat → P.value A h z ≤ b + t*c := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : RowSector A 1 × Laurent.box J (1*deg A) =>
    weight A v r h i.1 i.2)).bddAbove
  exact ⟨C + 2 * loss A h t 1, fun P z hz c hc => sub_le_iff_le_add.mp (by
    simpa using P.test Nat.zero_lt_one hc hz (h := h) (b := C)
      (fun s a ha => hC ⟨(s, ⟨a, mem_box A ha⟩), rfl⟩))⟩

/-- Extraction inequality. To get a lower bound on warm values,
assume upper bound f over a grid; then each coefficient price
is bounded in terms of f. Here the price on the left is still thermal. -/
lemma audit (hn : 0 < n)
    (G : Laurent.InterpolationGrid P.w J (n * deg A))
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {f} (hf : ∀ j, P.value A h (z * G.u j) ≤ f)
    {s : RowSector A n} {a} (ha : paper A s a ≠ 0) :
    P.log (dock A s h) (P.σ ∘ paper A s a) ≤
      n*f + (loss A h t n + n*(h + P.tax)*size X - credit r a) := by
  suffices hm : P.log (dock A s h) ((Laurent.powz z a : ℂ) • (P.σ ∘ paper A s a)) ≤
      loss A h t n + n*(f + (h + P.tax)*size X) by
    rw [P.scale _ (P.conj_ne.mpr ha) _ hz] at hm
    linear_combination hm
  have hx := smul_ne_zero (Laurent.powz z a).ne_zero (P.conj_ne.mpr ha)
  rw [extract A ha G] at hx ⊢
  refine P.pay_sum (G.card.trans (grid_slots A hn)) (dock_supp A s h) hx ?_
  intro j hj
  obtain ⟨hw,hl⟩ := smul_ne_zero_iff.mp hj
  rw [P.smul _ hw hl]
  rw [load_pull] at hl ⊢
  refine le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos P.pos.le
    (Real.log_nonpos (P.w.abv.nonneg _) (G.w_le_one a j)))) ?_
  refine (P.pull (send_local A s h) (send_inj A s) hl).trans ?_
  rw [P.pow]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hf j)) (Nat.cast_nonneg _)

end Meter

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.Power

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CommonLaurentCost
section

/-!
# A common Laurent-matrix cost at two places

The archimedean and p-adic comparison estimates use the same vector of
scaled logarithmic radii. Tensor powers and coefficient extraction give
the local estimates. Passing to a limit as the p-adic charge tends to
zero proves exact additivity of the common cost.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat Filter Topology
open scoped Classical

namespace Power

variable {v : Profile} {t h c : ℝ}

section
variable {X Y : Type} [Fintype X] [Fintype Y]
  [DecidableEq Y] {M : Matrix X Y ℂ}

lemma eu_pays [Nonempty X] (hn : vec M ≠ 0) {σ : Arch} (hc : MatrixHeight.LocalBound (.arch σ) c M) :
    Real.log (eu (σ ∘ vec M)) ≤ size X / 2 + c := by
  apply VolumeComparison.log_frobeniusNorm_le M hn σ
  convert hc.arch using 1
  congr!

lemma lmax_pays (hn : vec M ≠ 0) {w : Place} (hc : MatrixHeight.LocalBound w c M) :
    w.lmax (vec M) ≤ c :=
  w.lmax_le hn (fun i => hc.entry i.1 i.2)

end

/-! ## Archimedean drive -/

abbrev meter (s : Sample v t) : Meter v t where
  w := .arch 1
  src := .arch s.σ
  σ := s.σ.toAlgHom.toRingHom
  pos := s.P.tpos
  tax := t/2
  log := s.P.log
  cap L M hn _ hc := by
    have := s.P.tpos
    refine (s.upper L _).trans ?_
    linear_combination t * eu_pays hn hc
  smul L := s.P.log_smul L
  pow := s.P.log_pow
  pull hl hf _ hx := Real.log_le_log (s.P.pos _ hx) (s.P.pull_le hl hf _)
  pull_eq hl hf x hx := congrArg _ (s.P.pull_eq hl hf x hx)
  sum := s.P.log_sum_le

variable {X J : Type} [Fintype J] [Fintype X] {r : J → ℝ} {A : Row J X}

section
variable [Nonempty X] {μ : Law}

lemma value (s : Sample v t) (z : J → ℂˣ) :
    (meter s).value A h z = warm A h s z := by
  rw [warm, Gen.fee, Gen.face_eq]
  unfold Meter.value meter scene sheet
  rfl

lemma finite {n : ℕ} (hc : Laurent.Paid μ c A.mat) {s : RowSector A n} {a}
    (ha : paper A s a ≠ 0) :
    μ.fin (fun w => (Place.fin w).lmax (paper A s a)) ≤ n*c := by
  obtain ⟨B,hB,h0,hc,hpay⟩ := hc
  have hp := μ.fin_mono (LogBoundedOn.lmax (paper A s a)) (hB.fin.const_mul n)
    (fun w => lmax_pays ha (pays A s a (hpay (.fin w))))
  rw [mean_const_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (μ.arch_nonneg hB.arch (fun _ => h0 _))).trans hc)
    (Nat.cast_nonneg _))

lemma receipt (hv : Score.Conic v)
    (b : JointMean μ v t) (hc : Laurent.Paid μ c A.mat)
    {f} (hf : SampleLogBounded f)
    (hf' : ∀ σ z, Radius r t z → warm A h σ z ≤ f σ) :
    Receipt A v r h t c (b.arch f) := by
  intro n hn s a ha k d m mv
  have bridge := b.bridge mv _ ha
  rw [VolumeComparison.ice_translate hv] at bridge
  let z : ComplexPhase (fun j => r j / t) := Classical.arbitrary _
  obtain ⟨G⟩ := Laurent.exists_interpolationGrid (.arch 1) J (n * deg A)
  have hj (σ : Sample v t) (i) :
      (meter σ).value A h (z.val * G.u i) ≤ f σ := by
    rw [value]
    apply hf'
    intro j
    rw [Pi.mul_apply, Units.val_mul, norm_mul, z.radius,
      show ‖(G.u i j : ℂ)‖ = 1 from G.unit i j, mul_one]
  have arch := b.mono (SampleLogBounded.price (dock A s h) (paper A s a))
    ((hf.const_mul n).add (SampleLogBounded.const
      (loss A h t n + n*(h + t/2)*size X - credit r a)))
    (fun σ => (meter σ).audit hn G (r := r) z.radius (hj σ) ha)
  rw [mean_add, mean_const_mul, b.const] at arch
  have := b.tpos
  unfold weight
  linear_combination bridge + arch + t * finite hc ha

end

/-! ## Finite-place drive -/

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]
variable {u : LocalPriceExtension p} {μ : ProductFormula.Law p}

abbrev meterₚ (s : PadicSample u v t) : Meter v t where
  w := .fin LocalWeights.valuationPlace
  src := ProductFormula.padicPlace s.σ
  σ := s.π
  pos := s.P.tpos
  tax := 0
  log := s.P.log
  cap L M hn _ hc := by
    have := s.P.tpos
    refine (s.upper L _).trans ?_
    linear_combination t * lmax_pays hn hc
  smul L := s.P.log_smul L
  pow := s.P.log_pow
  pull hl _ _ hx := Real.log_le_log (s.P.pos _ hx) (s.P.pull_le hl _)
  pull_eq hl hf x hx := congrArg _ (s.P.pull_eq hl hf x hx)
  sum {Y I} _ _ _ _ _ _ hs hl _ hx _ hb := by
    have := s.P.tpos
    linear_combination s.P.log_sum_le hs hl hx hb +
      t * Real.log_nonneg (show 1 ≤ (Fintype.card I : ℝ) by exact_mod_cast Fintype.card_pos)

variable [Nonempty X]

lemma valueₚ (s : PadicSample u v t) (z : J → ℂˣ) :
    (meterₚ s).value A h z = warmₚ A h s z := by
  rw [Meter.value, show (meterₚ s).tax = 0 from rfl, add_zero, warmₚ, dite_eq_left ‹Nonempty X›]
  rfl

omit [HasFullValueGroup] in
lemma other {n : ℕ} (hc : Laurent.Paid μ.toLaw c A.mat) {s : RowSector A n} {a}
    (ha : paper A s a ≠ 0) :
    μ.arch (fun σ => Real.log (eu (σ ∘ paper A s a))) +
      μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax (paper A s a)) ≤
      n * (c + size X / 2) := by
  obtain ⟨B,hB,h0,hc,hpay⟩ := hc
  have hp := μ.unpaid_mono (LogBoundedOn.lmax (paper A s a))
    ((hB.comp ProductFormula.awayPlace).const_mul n)
    (fun w => lmax_pays ha (pays A s a (hpay (ProductFormula.awayPlace w))))
  have hq := μ.arch_mono (ArchLogBounded.eu (paper A s a))
    ((ArchLogBounded.const (size (Fin n → X) / 2)).add (hB.arch.const_mul n))
    (fun σ => eu_pays ha (pays A s a (hpay (.arch σ))))
  rw [mean_const_mul] at hp
  rw [mean_add, μ.arch_const, mean_const_mul,
      show size (Fin n → X) = n * size X from by simp [size, Real.log_pow]] at hq
  have hr := μ.paid_nonneg (hB.comp ProductFormula.padicPlace) (fun _ => h0 _)
  change μ.arch (fun σ => B (.arch σ)) +
    (μ.paid (fun σ => B (ProductFormula.padicPlace σ)) + μ.unpaid (fun w => B (ProductFormula.awayPlace w))) ≤ c at hc
  linear_combination hq + hp + (n : ℝ) * (hc + hr)

def phases (J : Type) [Fintype J] : Ultrafilter (J → ℂˣ) :=
  (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose

variable {z : J → ℂˣ}

lemma spin (hz : Radiusₚ r t z) : ∀ᶠ θ in phases J, Radiusₚ r t (z * θ) := by
  refine (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.2.1.mono (fun θ h j => ?_)
  rw [Pi.mul_apply, Units.val_mul, map_mul, hz, show ν _ = 1 from h j, mul_one]

lemma realize (hz : Realize u r t z) : ∀ᶠ θ in phases J, Realize u r t (z * θ) := by
  refine (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.1.mono (fun θ h j hj => ?_)
  obtain ⟨x,hx⟩ := hz j hj
  obtain ⟨n,hn,hθ⟩ := isOfFinOrder_iff_pow_eq_one.mp (h j)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] n
  have : θ j ∈ rootsOfUnity n ℂ := hθ
  rw [← hζ.map_rootsOfUnity u.ι.injective] at this
  obtain ⟨y,-,hy⟩ := this
  exact ⟨x * (y : ℂ_[p]), by rw [map_mul, hx, Pi.mul_apply, ← hy]; rfl⟩

lemma receiptₚ (hv : Score.Conic v)
    (b : PadicJointMean μ u v t) (hc : Laurent.Paid μ.toLaw c A.mat) (hz : Radiusₚ r t z)
    {f} (hf : PadicSampleLogBounded f)
    (hf' : ∀ σ, ∀ᶠ θ in phases J, warmₚ A h σ (z * θ) ≤ f σ) :
    Receipt A v r h t c (b.paid f) := by
  intro n hn s a ha k d m mv
  have bridge := b.bridge mv _ ha
  rw [VolumeComparison.ice_translate hv] at bridge
  have test (σ : PadicSample u v t) :
      σ.P.log (dock A s h) (σ.π ∘ paper A s a) ≤
        n*f σ + (loss A h t n + n*(h + 0)*size X - credit r a) := by
    obtain ⟨G,hG⟩ := (Laurent.exists_interpolationUltrafilter LocalWeights.valuationPlace J).choose_spec.2.2 (n * deg A)
      (s := {θ | warmₚ A h σ (z * θ) ≤ f σ}) (hf' σ)
    exact (meterₚ σ).audit hn G hz (fun j => (valueₚ σ _).le.trans (hG j)) ha
  have paid := b.mono (PadicSampleLogBounded.price _ _) ((hf.const_mul n).add (PadicSampleLogBounded.const _)) test
  rw [mean_add, mean_const_mul, b.const] at paid
  have := b.tpos
  unfold weight
  linear_combination bridge + paid + t * other hc ha

/-! ## Price properness -/

def bell (s : PadicSample u v t) : ValuedVolumeData := ⟨t,s.P,.east⟩

variable (hv : Score.Conic v) (src : PlaceComparison.HasLocalCouplings u v μ)

include hv src in
lemma proper (A : Row J X) (r : J → ℝ) :
    (∀ h, ProperAt A v r h) ∧ BddBelow (Set.range (price A v r)) := by
  obtain ⟨c,hc⟩ := Laurent.exists_paid μ.toLaw A.mat
  obtain ⟨B,hB,-,-,hp⟩ := id hc
  let t := (1 : ℝ)
  let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
  obtain ⟨b⟩ := src.2 t one_pos
  have hz : Radiusₚ r t z.val := z.radius
  have caps (h : ℝ) : ∃ k, Cap A v r h k := by
    obtain ⟨d,hd⟩ := Meter.crude A v r h t
    have hf : PadicSampleLogBounded (fun s : PadicSample u v t => d + t * B (ProductFormula.padicPlace s.σ)) :=
      (PadicSampleLogBounded.const _).add ((hB.comp _).const_mul t)
    exact ⟨_, Receipt.cap (receiptₚ hv b hc hz hf (fun s =>
      (spin hz).mono (fun θ hθ =>
        (valueₚ s _).ge.trans (hd (meterₚ s) _ hθ _ (hp _)))))⟩
  obtain ⟨s⟩ := b.nonempty
  let g := A.eval s.π z.val
  let K := g.volₚ (bell s) - t * B (ProductFormula.padicPlace s.σ)
  have low (h k) (hk : Cap A v r h k) : K ≤ k :=
    sub_le_iff_le_add.mpr ((g.vol_leₚ (bell s) h).trans
      ((valueₚ s z.val).ge.trans ((meterₚ s).upper_cap (hp _) hz hk)))
  have P (h) := properAt A (caps h) ⟨K, low h⟩
  exact ⟨P, K, Set.forall_mem_range.mpr (fun h => (P h).2 (fun k => low h k))⟩

include hv src in
lemma upper_p (s : PadicSample u v t) (hz : Radiusₚ r t z)
    (hc : Laurent.Pays (ProductFormula.padicPlace s.σ) c A.mat) :
    warmₚ A h s z ≤ price A v r h + t*c := by
  rw [← valueₚ]
  exact (meterₚ s).upper ((proper hv src A r).1 _) hc hz

/-! ## P-adic filter, replacing direct proof of an exact fusion rule

Take t successively smaller with generic phases. A property is eventually
true if the bath risk of missing it (as a generic-phase family) is O(t).
-/

structure Leaf (u : LocalPriceExtension p) (v : Profile) (J : Type) where
  t : ℝ
  s : PadicSample u v t
  z : J → ℂˣ

def watches (z : J → ℂˣ) (R : Set (Leaf u v J)) (s : PadicSample u v t) : Prop :=
  ∀ᶠ θ in phases J, (⟨t,s,z * θ⟩ : Leaf u v J) ∈ R

def cool (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (r : J → ℝ) : Filter (Leaf u v J) where
  sets := {R | ∃ k : ℝ, ∀ (t) (b : PadicJointMean μ u v t) (z), Radiusₚ r t z →
    (padicExpectationSpace b).failureProbability (watches z R) ≤ t*k}
  univ_sets := ⟨0, fun _ b z _ => by unfold watches; simp [ExpectationSpace.failureProbability_true]⟩
  sets_of_superset := by
    rintro R S ⟨k,hk⟩ h
    refine ⟨k, fun t b z hz => le_trans ?_ (hk t b z hz)⟩
    exact ExpectationSpace.failureProbability_antitone _ (fun _ hR => hR.mono (fun _ hx => h hx))
  inter_sets := by
    rintro R S ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, fun t b z hz => ?_⟩
    rw [mul_add]
    refine le_trans ?_ ((ExpectationSpace.failureProbability_and_le_add ..).trans (add_le_add (hk t b z hz) (hl t b z hz)))
    exact ExpectationSpace.failureProbability_antitone _ (fun _ h => h.1.and h.2)

include src in
lemma neBot (r : J → ℝ) : (cool μ u v r).NeBot := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨k,hk⟩
  have h : ∀ t : ℝ, 0 < t → 1 ≤ t*k := by
    intro t ht
    obtain ⟨b⟩ := src.2 t ht
    let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
    have hf : (phases J).toFilter ≠ ⊥ := NeBot.ne inferInstance
    simpa [hf, ExpectationSpace.failureProbability, failureIndicator, watches, (padicExpectationSpace b).const_mean] using hk t b z.val z.radius
  have h0 : 1 ≤ 0*k := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi 0) (tendsto_id.mul_const k)) (eventually_mem_nhdsWithin.mono h)
  norm_num at h0

omit [HasFullValueGroup] in
/-- Auxiliary scalar loss calculation: for a random variable bounded by
x+a, pay a again and save ε at generic misses for |y-x|<ε. -/
lemma rebate {x a ε : ℝ} (ha : 0 ≤ a)
    {T : Type} {F : Ultrafilter T} {y : T → ℝ} (hy : ∀ᶠ θ in F, y θ ≤ x + a) :
    ∀ᶠ θ in F, y θ ≤ x + 2*a - ε * failureIndicator (∀ᶠ θ in F, dist (y θ) x < ε) := by
  unfold failureIndicator
  split
  · filter_upwards [hy] with θ h
    linarith
  · rename_i bad
    filter_upwards [hy, Ultrafilter.eventually_not.mpr bad] with θ h h'
    rw [Real.dist_eq, not_lt, le_abs] at h'
    rcases h' with h' | h' <;> linarith

include hv src

lemma limit (A : Row J X) (r : J → ℝ) (h : ℝ) :
    Tendsto (fun w => warmₚ A h w.s w.z) (cool μ u v r) (𝓝 (price A v r h)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨c,hc⟩ := Laurent.exists_paid μ.toLaw A.mat
  obtain ⟨B,hB,h0,-,hp⟩ := id hc
  refine ⟨(2 * μ.paid (fun σ => B (ProductFormula.padicPlace σ)) + c + size X / 2) / ε, ?_⟩
  intro t b z hz
  rw [← mul_div_assoc, le_div_iff₀' hε]
  let x := price A v r h
  let hit (s : PadicSample u v t) := ∀ᶠ θ in phases J, dist (warmₚ A h s (z * θ)) x < ε
  have hf : PadicSampleLogBounded (fun s : PadicSample u v t =>
      x + 2 * (t * B (ProductFormula.padicPlace s.σ)) - ε * failureIndicator (hit s)) :=
    ((PadicSampleLogBounded.const _).add (((hB.comp _).const_mul _).const_mul _)).sub
      (((padicExpectationSpace b).logBounded_failureIndicator hit).const_mul _)
  have lower := Receipt.bound (receiptₚ hv b hc hz hf (fun s =>
      rebate (mul_nonneg b.tpos.le (h0 _))
        ((spin hz).mono (fun θ hθ => upper_p hv src s hθ (hp _)))))
    ((proper hv src A r).1 h)
  rw [mean_sub, mean_add, b.const, mean_const_mul, mean_const_mul,
      b.project (fun σ => B (ProductFormula.padicPlace σ)), mean_const_mul] at lower
  change ε * b.paid (fun s => failureIndicator (hit s)) ≤ _
  unfold x at lower
  linear_combination lower

lemma price_anti (A : Row J X) (r : J → ℝ) : Antitone (price A v r) := by
  have := neBot src r
  intro h k hk
  exact le_of_tendsto_of_tendsto' (limit hv src A r k) (limit hv src A r h)
    (fun w => (A.eval w.s.π w.z).fee_antiₚ (bell w.s) hk)

lemma price_prod {Y : Type} [Fintype Y] [Nonempty Y] (A : Row J X) (B : Row J Y)
    (r : J → ℝ) (h : ℝ) :
    price (A.prod B) v r h = price A v r h + price B v r h := by
  have := neBot src r
  refine tendsto_nhds_unique (limit hv src (A.prod B) r h)
    (((limit hv src A r h).add (limit hv src B r h)).congr (fun w => ?_))
  symm
  change ((A.prod B).eval w.s.π w.z).feeₚ (bell w.s) h = _
  rw [Row.eval_prod, Gen.fee_prodₚ]
  rfl

end Power

open Power

theorem HasCommonLaurentCost.holds : HasCommonLaurentCost := by
  intro p _ _ μ u v _ hv src J _ r
  have emp {X : Type} [Fintype X] [IsEmpty X] (A : Row J X) :
      price A v r = fun _ => 0 :=
    funext fun _ => dite_eq_right (not_nonempty_iff.mpr ‹_›)
  exact ⟨{
    fee A := price A v r
    anti {X} _ A := by
      cases isEmpty_or_nonempty X
      · rw [emp]; exact antitone_const
      · exact price_anti hv src A r
    bdd {X} _ A := by
      cases isEmpty_or_nonempty X
      · rw [emp]; simp
      · exact (proper hv src A r).2
    empty A := congrFun (emp A)
    prod A B := price_prod hv src A B r
    upper A h _ s _ hz _ hc := by
      rw [← value]
      exact (meter s).upper ((proper hv src A r).1 h) hc hz
    upperₚ _ _ _ s _ hz _ hc := upper_p hv src s hz hc
    lower A _ _ b _ _ _ hg hx hr hc _ hf hf' :=
      Receipt.lower (receipt hv b hc hf hf') b.tpos ((proper hv src A r).1) hx hr hg
    lowerₚ A _ t b _ _ _ hg hx hr hc _ hf hf' := by
      let z : PadicPhase u (fun j => r j / t) := Classical.arbitrary _
      refine Receipt.lower (receiptₚ hv b hc z.radius hf ?_) b.tpos (proper hv src A r).1 hx hr hg
      intro s
      filter_upwards [spin z.radius, realize z.realize] with θ h₁ h₂ using hf' s _ h₁ h₂
  }⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
