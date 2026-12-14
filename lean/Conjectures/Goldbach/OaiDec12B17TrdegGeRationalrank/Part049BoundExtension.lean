import Conjectures.Goldbach.OaiDec12B19Schanuel.Part068Separation
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part078Bridge
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part033Scale
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part035FinitePlaceBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PlaceWeights
section

/-!
# Thermal prices from extremal weights at finite places

For a finite place of a number field, the extremal bound for unit
coefficients fixes the normalization. The resulting coefficient weight
satisfies the product, contraction, sum, and direct sum laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

namespace CoefficientWeight
variable (P : CoefficientWeight v c)

def label (s : Finset Plane) (X : Type) [Finite X] :=
  P.ρ (sh s X) (shared s X K)

lemma label_pos (s : Finset Plane) (X : Type) [Finite X] [Nonempty X] :
    0 < P.label s X :=
  P.pos _ (label_ne _ _)

def IsExtremal : Prop :=
  ∀ s : Finset Plane, s.Nonempty → P.label s (ZMod 2) = (2 : ℝ) ^ (Tensor.Flat.width s)

lemma label_le (hv : v.Tight) (s : Finset Plane) (X : Type) [Fintype X] [Nonempty X] :
    P.label s X ≤ (Fintype.card X : ℝ) ^ Tensor.Flat.width s := by
  unfold label
  rw [← label_cold K hv, ← mul_one (cold ..)]
  exact P.ceiling _ (fun i => by unfold shared; split <;> simp)

lemma label_mono (s : Finset Plane)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card X ≤ Fintype.card Y) :
    P.label s X ≤ P.label s Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (s → X) → (s → Y) := fun p => f ∘ p
  have hl : (sh s X).Local (sh s Y) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have e : shared s Y K ∘ g = shared s X K := by
    funext p
    simp [shared,g]
  unfold label
  rw [← e]
  exact P.pull hl _

lemma label_pow (s : Finset Plane) (X : Type) [Finite X] (n : ℕ) :
    P.label s X ^ n = P.label s (Fin n → X) := by
  unfold label ρ
  rw [← map_pow]
  exact congrArg _ (Raw.label_pow K (X := X) (fun i : s => (i : Plane)) n)

lemma label_eq (hv : v.Tight) (hs : s.Nonempty) (hp : P.IsExtremal)
    (X : Type) [Fintype X] [Nonempty X] :
    P.label s X = (Fintype.card X : ℝ) ^ (Tensor.Flat.width s) := by
  let u := Tensor.Flat.width s
  have hu : 0 ≤ u := PeriodRelations.TensorCost.width_nonneg _
  refine le_antisymm (P.label_le hv s X) ?_
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ) ^ u)
    ((one_lt_div (P.label_pos s X)).mpr hn)
  change _ < ((_ ^ u) / _) ^ n at hn
  rw [div_pow, lt_div_iff₀ (pow_pos (P.label_pos s X) n),
    Profile.pow_rpow_comm (by positivity)] at hn
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := Fintype.card X ^ n)
    (by exact Nat.succ_le_of_lt (by positivity)) (show 1 < 2 by decide)
  have pm := P.label_mono s (X := Fin m → ZMod 2) (Y := Fin n → X)
    (by simpa [ZMod.card])
  rw [← label_pow, ← label_pow, hp s hs, Profile.pow_rpow_comm (by positivity)] at pm
  rw [pow_succ'] at hi
  refine hn.not_ge ((Real.rpow_le_rpow (by positivity)
    (show (Fintype.card X : ℝ)^n ≤ 2 * 2^m by exact_mod_cast hi.le) hu).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left pm (by positivity)

section
variable [Fintype I] [Finite X] [Nonempty X] {x : I → X → K}

/-- Isomorphic selected blocks can be pushed out to a shared label times a template. -/
lemma take (hs : s.Nonempty) (hL : L.supp ⊆ s) (hx : RespectsBlockDecomposition s L x)
    (p : I → Prop) [Nonempty (Subtype p)] (z : X → K)
    (h : ∀ i, p i → ∃ e : Equiv.Perm X, L.Local L e ∧ ∀ j, x i j = z (e j)) :
    P.ρ L z * P.label s (Subtype p) ≤ P.ρ L (∑ i, x i) := by
  cases nonempty_fintype X
  have : Nonempty I := ⟨(Classical.arbitrary (Subtype p)).val⟩
  have each i : ∃ e : Equiv.Perm X, L.Local L e ∧ (p i → ∀ j, x i j = z (e j)) := by
    by_cases hi : p i
    · obtain ⟨e,l,m⟩ := h i hi; exact ⟨e,l,fun _ => m⟩
    · exact ⟨Equiv.refl _, L.local_id,fun a => (hi a).elim⟩
  choose e le agree using each
  let J := {u : I × X // x u.1 u.2 ≠ 0}
  let draw (u : J) := u.val.2
  let tag i j : X × (s → I) := (e i j, fun _ => i)
  let send (u : J) := tag u.val.1 u.val.2
  let R := L.prod (sh s I)
  have good (u v : J) a (hr : L.rel a (draw u) (draw v)) :
      R.rel a (send u) (send v) := by
    rcases u with ⟨⟨i,k⟩,hu⟩
    rcases v with ⟨⟨j,l⟩,hv⟩
    change L.rel a (e i k) (e j l) ∧ ∀ b : s, a = b → i = j
    by_cases ha : a ∈ s
    · obtain rfl := hx a ha i j k l hr hu hv
      exact ⟨le i a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun haL => ha (hL haL)) ..,
        by rintro b rfl; exact (ha b.property).elim⟩
  obtain ⟨f,hf,ok⟩ := ThermalPrice.LocalPrice.extend_local good
  let T := L.prod (sh s (Subtype p))
  let incl := fun (u : X × (s → Subtype p)) => (u.1,Subtype.val ∘ u.2)
  have hi : T.Local R incl :=
    fun _ _ _ hr => ⟨hr.1,fun a ha => congrArg Subtype.val (hr.2 a ha)⟩
  let M := Matrix.of fun u j => if incl u = f j then (1 : K) else 0
  rw [label, ← mul, ← one_mul (P.ρ L _)]
  refine P.pay (.free M (Layout.pure_eq
    (hi.comp (T.local_fst L)) (hf.comp (T.local_snd L))) ?_ ?_)
  · intro u j
    dsimp [M]; split <;> simp
  rw [Matrix.mulVec_sum]
  obtain ⟨a,ha⟩ := hs
  funext ⟨k,g⟩
  let l := g ⟨a,ha⟩
  have row (i : I) :
      (M *ᵥ x i) (k,g) =
      if incl (k,g) = tag i ((e i).symm k) then x i ((e i).symm k) else 0 := by
    have rowterm j : M (k,g) j * x i j =
        if incl (k,g) = tag i j then x i j else 0 := by
      by_cases hj : x i j = 0
      · simp [hj]
      have fj : f j = tag i j := ok ⟨(i,j),hj⟩
      simp [M,fj]
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single_of_mem ((e i).symm k) (Finset.mem_univ _)]
    · exact rowterm _
    intro j _ h
    rw [rowterm,ite_eq_right]
    intro eq
    exact h ((e i).eq_symm_apply.mpr (congrArg Prod.fst eq).symm)
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem l.val (Finset.mem_univ _)]
  · have iff : incl (k,g) = tag l.val ((e l).symm k) ↔ ∀ a b, g a = g b := by
      simp only [incl,tag,Equiv.apply_symm_apply,Prod.mk.injEq,true_and,funext_iff,
        Function.comp_apply,Subtype.val_inj]
      exact ⟨fun h a b => (h a).trans (h b).symm, fun h b => h b ⟨a,ha⟩⟩
    rw [row, agree _ l.property, Equiv.apply_symm_apply]
    simp [iff,shared]
  · intro i _ h
    rw [row,ite_eq_right]
    intro eq
    exact h (congrFun (congrArg Prod.snd eq) ⟨a,ha⟩).symm

lemma direct (hv : v.Tight) (hr : P.HasTriangleBound) (hp : P.IsExtremal)
    (hx : RespectsBlockDecomposition s L x) (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : 0 < Tensor.Flat.width s) :
    P.ρ L (∑ i, x i) ^ (Tensor.Flat.width s)⁻¹ = ∑ i, P.ρ L (x i) ^ (Tensor.Flat.width s)⁻¹ := by
  refine le_antisymm (Plus.sum hw (hr hw le_rfl hL) x)
    (P.low L x hw fun n f => ?_)
  have : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  rw [charge, ← P.label_eq hv hs hp, ← P.pow,
      show tpow (∑ i, x i) n = ∑ g, ThermalPrice.LocalPrice.word x g by
        ext; simp [ThermalPrice.LocalPrice.word,Fintype.prod_sum]]
  exact P.take hs ((L.supp_pow n).trans hL) (ThermalPrice.LocalPrice.Apart.word hx n)
    (fun g => wordType g = wordType f) _ (fun _ eq => ThermalPrice.LocalPrice.word_equiv L x eq.symm)
end

omit [NumberField K] in
lemma batch_cold (hv : v.Tight) [Finite X] [Nonempty X] {x : X → K} {a}
    (h : TensorSupplyBound L x a) : cold v L x ≤ 2 ^ a := by
  obtain ⟨s,_,hL,p,I,_,z,W,hc,eq,hz⟩ := h.hom K.subtype
  rw [cold,eq]
  refine (v.bound_sum hL (fun i => hv.good.supply ⟨W i,(hz i).1,(hz i).2⟩)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rwa [hv.overhead]

end CoefficientWeight

abbrev placeNorm (c : FinPlace K) : UltrametricAbsoluteValue K := ⟨c.abv, c.isNonarchimedean⟩

namespace CoefficientWeight
variable (P : CoefficientWeight v c)

def toNonarchimedeanPrice (hv : v.Tight) (hr : P.HasTriangleBound) (hp : P.IsExtremal) :
    letI := placeNorm c; NonarchimedeanPrice K 1 :=
  letI := placeNorm c
  { tpos := zero_lt_one
    ρ := fun L => P.ρ L
    nonneg := fun _ _ => P.nn _ _
    prod := fun L => P.prod L
    sum := fun _ hL _ hu hw => Plus.sum hu (hr hu hw hL)
    direct := fun hx => P.direct hv hr hp hx
    batch := fun {X Y} _ _ _ _ _ _ {M} _ h y => by
      rw [Real.rpow_one]
      exact P.pay ⟨M, _, _, batch_cold hv h, norm_le_matrixMaxNorm M, rfl,rfl⟩ }

end CoefficientWeight

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.BoundExtension
section

/-!
# Extremal coefficient bounds at a finite place

A weight assigning a multiplicative bound to tensors can be translated
and optimized within the compact space of local weights. The extremal
weight achieves the finite-place lower bound, with its loss controlled
by a weighted sum over finite places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places.Coupling
open Arith Filter Topology
open scoped Classical Matrix

variable {K : Subfield ℂ} {v : Profile}
variable {I X Y : Type} {L : Layout Plane X} {s : Finset Plane}

open TensorPrice

variable {LX : Layout Plane X} {LY : Layout Plane Y}
variable [NumberField K] {c : FinPlace K} {u w : ℝ}

variable {S : Finset (FinPlace K)}
open MixedTate.Obstruction.Relay

def scores (v : Profile) (S : Finset (FinPlace K)) :
    AddSubmonoid (Ledger v S → ℝ) := {
  carrier := {f | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
    (L : Layout Plane A) (x : A → K) (a : ℝ), NonzeroIntegral x ∧ ArchimedeanNormBound x a ∧ f = excess L x a}
  zero_mem' := by
    refine ⟨Unit, inferInstance, inferInstance, ground, 1, 0, sturdy_ground, fun σ => ?_,
      funext fun p => ?_⟩
    · rw [Real.exp_zero]
      have h : realises K σ ∘ (1 : Unit → K) = Pi.single () 1 := by ext ⟨⟩; simp
      rw [h,eu_single,norm_one]
    · simp [excess, CoefficientWeight.log, frost, weightedSum]
  , add_mem' := by
    rintro _ _ ⟨A, _, _, L, x, a, hx, ha, rfl⟩ ⟨B, _, _, N, y, b, hy, hb, rfl⟩
    refine ⟨A × B, inferInstance, inferInstance, L.prod N, _, _, sturdy_mul hx hy,
      ha.mul hb, funext fun p => ?_⟩
    rw [Pi.add_apply,excess,excess,excess,add_add_add_comm,← weightedSum_add]
    refine congrArg (fun f => a+b+weightedSum f) (funext fun i => ?_)
    rw [CoefficientWeight.log_mul _ _ _ hx.ne hy.ne]
    simp only [frost,cold_tmul,Real.log_mul (cold_pos _ _ hx.ne).ne' (cold_pos _ _ hy.ne).ne']
    ring }

lemma continuous_log [Finite X] (i : S) (L : Layout Plane X) (x : X → K) :
    Continuous (fun p : Ledger v S => (leaf p i).log L x) :=
  (CoefficientWeight.continuous_log L x).comp (continuous_subtype_val.comp (continuous_apply i))

lemma continuous_excess [Fintype X] (L : Layout Plane X) (x : X → K) (a : ℝ) :
    Continuous (excess L x a : Ledger v S → ℝ) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_log i L x).sub continuous_const))

def spin (hs : Stable v) (z : Plane) (p : Ledger v S) : Ledger v S :=
  fun i => ⟨(leaf p i).shift hs z, CoefficientWeight.HasTriangleBound.shift (p i).property hs z⟩

def economy [Gauge.ScalarCover.{0}] (hv : Seed v) : ScoreSystem Plane (Ledger v S) where
  shift := spin hv.toTightConic.stable
  base p := funext fun i => Subtype.ext ((leaf p i).shift_zero hv.toTightConic.stable)
  compose z y p := funext fun i => Subtype.ext ((leaf p i).shift_add hv.toTightConic.stable z y)
  score := scores v S
  stable := by
    rintro _ ⟨A, _, _, L, x, a, hx, ha, rfl⟩ z
    refine ⟨A, inferInstance, inferInstance, L.map (z + ·), x, a, hx, ha,
      funext fun p => ?_⟩
    simp only [Function.comp_apply, excess, frost_shift hv.toTightConic.stable]
    rfl
  win := by
    rintro _ ⟨A, _, _, L, x, a, hx, ha, rfl⟩
    exact solvent hv L hx ha

open ModularFlow TensorCost

variable {g : ℝ}

/-- KernelBound an integer matrix by its cold price.
Keep track of all conjugated tensors at the same time. -/
lemma transfer [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (M : X × Y → ℂ) (mi : ∀ p, M p ∈ Reso.ints)
    (mp : v.ρ (LX.prod LY) M ≤ 2^g)
    {x : X → K} (hx : ∀ i, IsIntegral ℤ (x i))
    {out : Y → ℂ}
    (send : ∀ (σ : K →+* ℂ) j, ∑ i, σ (x i) * M (i,j) = out j) :
    ∃ y : Y → K, (∀ j, IsIntegral ℤ (y j)) ∧ (∀ σ : K →+* ℂ, σ ∘ y = out) ∧
      ∀ c (P : CoefficientWeight v c), P.ρ LY y ≤ 2^g * P.ρ LX x := by
  change ∀ p, ∃ n : ℤ, (n : ℂ) = M p at mi
  choose m hm using mi
  let N : Matrix Y X K := Matrix.of fun j i => m (i,j)
  refine ⟨N *ᵥ x, fun j => ?_, fun σ => ?_, fun c P => P.pay
    ⟨N, 2^g, 1, ?_, ?_, rfl, (mul_one _).symm⟩⟩
  · exact IsIntegral.sum _ (fun i _ => (isIntegral_intCast _).mul (hx i))
  · ext j; simp [N, Matrix.mulVec,dotProduct,hm,mul_comm _ (σ _),send]
  · unfold cold
    refine le_trans ?_ mp
    refine v.pull (f := Prod.swap) (fun _ _ _ e => ⟨e.2,e.1⟩) (fun _ => ?_)
    simp [vec,N,hm,Prod.swap]
  · exact fun j i => (FinPlace.isIntegral_iff _).mp (isIntegral_intCast _) c

lemma finisher [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (hv : v.Tight)
    (j : X × Y → ℂ)
    (ji : ∀ p, j p ∈ Reso.ints) (free : (LX.prod LY).Pure j)
    {x : X → K} (hx : NonzeroIntegral x)
    {t : Y → ℂ} (ht : ∀ i, ‖t i‖ ≤ 1)
    (send : ∀ (σ : K →+* ℂ) l, ∑ i, σ (x i) * j (i,l) = t l)
    {r d : ℝ} (cash : Cash LY t g r d) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ArchimedeanNormBound y (d * Real.log 2) ∧
      ∀ c (P : CoefficientWeight v c),
        P.log L y - frost v L y ≤ P.log LX x - g * Real.log 2 := by
  obtain ⟨B,q,m,ready,mi,mp,del,mass⟩ := cash
  obtain ⟨z,zi,ez,hz⟩ := transfer (g := 0) j ji (by simpa using v.le_one free) hx.int send
  obtain ⟨y,yi,ey,hy⟩ := transfer m mi (flatTest_iff.mp mp v hv) zi (out := B.T) (by
    intro σ b
    simp_rw [show ∀ i, σ (z i) = t i from congrFun (ez σ), del])
  have val : Real.exp (q * Real.log 2) ≤ cold v B.L y := by
    rw [two_exp,cold,ey]
    exact rate hv ready
  have ne : y ≠ 0 := by
    intro h
    rw [h,cold_zero] at val
    exact (Real.exp_pos _).not_ge val
  refine ⟨_, inferInstance, inferInstance, B.L, y, ⟨ne,yi⟩, fun σ => ?_, fun c P => ?_⟩
  · rw [ey,two_exp]
    calc
      _ = eu (∑ b, Pi.single b (B.T b)) := by congr; ext; simp [Pi.single_apply]
      _ ≤ _ := by
        refine (eu_sum ..).trans (le_trans (Finset.sum_le_sum fun b _ => ?_) mass)
        rw [eu_single,← del]
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (ht _)
  · rw [← exp_frost _ _ ne,Real.exp_le_exp] at val
    have lp : P.log B.L y ≤ (q-g) * Real.log 2 + P.log LX x := by
      apply P.log_le ne hx.ne
      rw [two_exp]
      exact (hy c P).trans (mul_le_mul_of_nonneg_left (by simpa using hz c P) (by positivity))
    linarith only [lp,val]

lemma weightedSum_le_single {f : S → ℝ} (h : ∀ i, f i ≤ 0) (i : S) :
    weightedSum f ≤ i.val.place.weight * f i := by
  have h' (j : S) : 0 ≤ -(j.val.place.weight * f j) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le (h j))
  simpa [weightedSum] using Finset.single_le_sum (fun j _ => h' j) (Finset.mem_univ i)

def dent (s : Finset Plane) (i : S) (p : Ledger v S) :=
  i.val.place.weight * ((leaf p i).log (die s) (face K s) - Tensor.Flat.width s * Real.log 2)

open Tile ThermalPrice.Agreement

lemma penalty [Gauge.ScalarCover.{0}] (relay : Principle) (hv : Seed v)
    (hs : s.Nonempty) (i : S) :
    dent s i ∈ (economy hv).penalties := by
  let w := i.val.place.weight
  have wp : 0 < w := Place.weight_pos _
  refine ⟨?_, continuous_const.mul ((continuous_log ..).sub continuous_const), ?_⟩
  · intro ε he
    let δ := ε / ((1+w) * Real.log 2)
    have hd : 0 < δ := by unfold δ; positivity
    have eq : ε = δ * ((1+w) * Real.log 2) := (div_mul_cancel₀ _ (by positivity)).symm
    let T := slip hs
    obtain ⟨r,m,hr,hm,cash⟩ := T.cash relay hd
    rw [← T.size] at cash
    let : NeZero r := ⟨by omega⟩
    let : NeZero m := ⟨by omega⟩
    let I := T.Slots r m
    let z : I → Plane := fun l => loc T.site l.2
    let N l := T.layout.map (z l + ·)
    let n : ℝ := Fintype.card I
    let x := tpi (fun _ : I => ink K T)
    have send (σ : K →+* ℂ) b :
        ∑ j, σ (x j) * T.box r m (j,b) = T.copied r m b := by
      have e j : σ (x j) = tpi (fun _ => T.Y) j := by simp [x,tpi,ink,Y,apply_ite σ]
      simp_rw [e]
      exact T.box_send r m b
    obtain ⟨A,fa,na,L,y,hy,arch_y,gain⟩ := finisher (LX := Layout.pi N) hv.tight
      (T.box r m) (by intro; unfold box gate; split <;> simp) (T.free r m)
      (sturdy_prod (fun _ => ink_sturdy K T))
      (t := T.copied r m) (by intro; unfold copied; split <;> simp) send cash
    refine ⟨I, inferInstance, inferInstance, z, excess L y (δ*n * Real.log 2),
      ⟨A,fa,na,L,y,_,hy,arch_y,rfl⟩, fun p => ?_⟩
    refine le_trans (add_le_add le_rfl (weightedSum_le_single
      (fun j => sub_nonpos.mpr ((leaf p j).sturdy L hy)) i)) ?_
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gain _ (leaf p i)) wp.le))
      (le_of_eq ?_)
    have read l : (leaf p i).log (N l) (ink K T) =
        (leaf ((economy hv).shift (z l) p) i).log (die s) (face K s) := by
      symm
      rw [CoefficientWeight.log, CoefficientWeight.ρ, planeTensor_agree K hs]
      rfl
    rw [(leaf p i).log_prod N (fun _ => (ink_sturdy K T).ne),show T.w = _ from value hs]
    simp only [dent,← read, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [eq]
    dsimp only [n,w,I]
    ring
  · intro p
    refine mul_nonpos_of_nonneg_of_nonpos wp.le (sub_nonpos.mpr ?_)
    rw [← Real.exp_le_exp, two_exp, CoefficientWeight.exp_log _ _ (label_ne _ _)]
    simpa [CoefficientWeight.label,ZMod.card] using (leaf p i).label_le hv.tight s (ZMod 2)

/-- Fundamental price surplus for integral tensors, with all labels sharp. -/
theorem exists_extremalWeights [Gauge.ScalarCover.{0}] (relay : Principle) (hv : Seed v)
    [Fintype X] [Nonempty X] (L : Layout Plane X) {x : X → K}
    (hx : NonzeroIntegral x) {a : ℝ} (ha : ArchimedeanNormBound x a) :
    ∃ p : Ledger v S, 0 ≤ excess L x a p ∧ ∀ i, (leaf p i).IsExtremal := by
  let E : ScoreSystem Plane (Ledger v S) := economy hv
  obtain ⟨p,hp,sat⟩ := E.saturate (continuous_excess L x a)
    (E.score_approx ⟨X, inferInstance, inferInstance, L, x, a, hx, ha, rfl⟩)
  refine ⟨p, hp, fun i s hs => ?_⟩
  have d : dent s i p = 0 := sat _ (penalty relay hv hs i)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (Place.weight_pos _).ne')
  change (leaf p i).ρ (die s) (face K s) = _
  rw [← CoefficientWeight.exp_log _ _ (label_ne _ _), e, two_exp]

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
