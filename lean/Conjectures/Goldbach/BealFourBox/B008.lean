import Mathlib
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Mean.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
structure Mean (X : Type*) where
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  const' (c : ℝ) : toLinearMap (fun _ => c) = c
  nonneg' {f : X → ℝ} (h : ∀ x, 0 ≤ f x) {c : ℝ} (hc : ∀ x, f x ≤ c) : 0 ≤ toLinearMap f
namespace Mean
variable {X Y : Type*}
def Bdd (f : X → ℝ) : Prop := ∃ c : ℝ, ∀ x, |f x| ≤ c
namespace Bdd
lemma const (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩
lemma of_interval {f : X → ℝ} {a b : ℝ} (ha : ∀ x, a ≤ f x) (hb : ∀ x, f x ≤ b) : Bdd f := by
  refine ⟨max b (-a), fun x => ?_⟩
  exact max_le_max (hb x) (neg_le_neg (ha x))
lemma comp {f : X → ℝ} (hf : Bdd f) (g : Y → X) : Bdd (f ∘ g) :=
  hf.imp (fun _ h y => h (g y))
lemma add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => (abs_add_le (f x) (g x)).trans (add_le_add (ha x) (hb x))⟩
lemma neg {f : X → ℝ} (hf : Bdd f) : Bdd (-f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (abs_neg (f x)).le.trans (ha x)⟩
lemma sub {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
lemma smul {f : X → ℝ} (hf : Bdd f) (c : ℝ) : Bdd (c • f) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨|c| * a, fun x => (abs_mul c (f x)).le.trans
    (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩
end Bdd
instance : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    congr
    ext f
    exact congrFun h f
instance : LinearMapClass (Mean X) ℝ (X → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add'
  map_smulₛₗ m := m.toLinearMap.map_smul'
variable (m : Mean X)
@[simp] lemma const (c : ℝ) : m (fun _ => c) = c := m.const' c
lemma nonneg {f : X → ℝ} (hf : Bdd f) (h : ∀ x, 0 ≤ f x) : 0 ≤ m f := by
  obtain ⟨a, ha⟩ := hf
  exact m.nonneg' h fun x => (le_abs_self (f x)).trans (ha x)
lemma mono {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (h : ∀ x, f x ≤ g x) : m f ≤ m g := by
  rw [← sub_nonneg, ← map_sub]
  exact m.nonneg (hg.sub hf) fun x => sub_nonneg.mpr (h x)
lemma le_const {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, f x ≤ c) : m f ≤ c :=
  (m.mono hf (.const c) h).trans (m.const c).le
lemma const_le {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, c ≤ f x) : c ≤ m f :=
  (m.const c).ge.trans (m.mono (.const c) hf h)
private theorem mean_abs_iff {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
lemma abs_le {f : X → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |m f| ≤ c :=
  mean_abs_iff.mpr ⟨m.const_le ⟨c,h⟩ fun x => (mean_abs_iff.mp (h x)).1,
    m.le_const ⟨c,h⟩ fun x => (mean_abs_iff.mp (h x)).2⟩
include m in
lemma nonempty : Nonempty X := by
  by_contra h
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have hg : ∀ x : X, (1:ℝ) ≤ 0 := fun x => (h ⟨x⟩).elim
  exact hz.not_ge ((m.const_le (.const _) hg).trans (m.const 0).le)
def map (g : X → Y) : Mean Y where
  toLinearMap := {
    toFun := fun f => m (f ∘ g)
    map_add' := fun f h => map_add m (f ∘ g) (h ∘ g)
    map_smul' := fun c f => map_smul m c (f ∘ g)
  }
  const' := m.const'
  nonneg' h _ hc := m.nonneg' (fun x => h (g x)) (fun x => hc (g x))
@[simp] lemma map_apply (g : X → Y) (f : Y → ℝ) : m.map g f = m (f ∘ g) := rfl
def pure (x : X) : Mean X where
  toLinearMap := {
    toFun := fun f => f x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  const' := fun _ => rfl
  nonneg' h _ _ := h x
@[simp] lemma pure_apply (x : X) (f : X → ℝ) : pure x f = f x := rfl
lemma add (f g : X → ℝ) : m (fun x => f x + g x) = m f + m g := map_add m f g
lemma sub (f g : X → ℝ) : m (fun x => f x - g x) = m f - m g := map_sub m f g
lemma neg (f : X → ℝ) : m (fun x => -f x) = -m f := map_neg m f
lemma mul (a : ℝ) (f : X → ℝ) : m (fun x => a * f x) = a * m f := map_smul m a f
lemma sum {I : Type*} (s : Finset I) (f : I → X → ℝ) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  rw [← map_sum]
  congr
  ext x
  simp
lemma Bdd.sum {I : Type*} (s : Finset I) (f : I → X → ℝ)
    (hf : ∀ i ∈ s, Bdd (f i)) : Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Bdd.const (X:=X) 0)
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))
end Mean
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Mean.Solve
section
namespace OAI.NumberTheory.Beal.Mean
variable {X : Type*}
theorem solve (S : Set (X → ℝ))
    (hz : 0 ∈ S)
    (ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ x, h x ≤ f x + g x)
    (hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε)
    (hb : ∀ f ∈ S, Bdd f) :
    ∃ m : Mean X, ∀ f ∈ S, 0 ≤ m f := by
  obtain ⟨x, -⟩ := hw 0 hz 1 zero_lt_one
  let V : Submodule ℝ (X → ℝ) := {
    carrier := {f | Bdd f}
    zero_mem' := Bdd.const _, add_mem' := Bdd.add
    smul_mem' := fun c _ h => Bdd.smul h c
  }
  let C : PointedCone ℝ V := {
    carrier := {g | ∃ d : ℝ, ∀ t : ℝ, 0 ≤ t → ∃ f ∈ S, ∀ y, f y ≤ t * g.val y + d}
    zero_mem' := ⟨0, fun _ _ => ⟨0, hz, by simp⟩⟩, add_mem' := by
      rintro a b ⟨d,hd⟩ ⟨e,he⟩
      refine ⟨d+e, fun t ht => ?_⟩
      obtain ⟨f,hf,hfa⟩ := hd t ht
      obtain ⟨g,hg,hgb⟩ := he t ht
      obtain ⟨h,hh,hhh⟩ := ha f hf g hg
      refine ⟨h, hh, fun y => (hhh y).trans ?_⟩
      change _ ≤ t * (a.val y + b.val y) + _
      linarith only [hfa y, hgb y]
    smul_mem' := by
      rintro ⟨r,hr⟩ g ⟨d,hd⟩
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨f,hf,hfg⟩ := hd (t*r) (mul_nonneg ht hr)
      refine ⟨f,hf,fun y => ?_⟩
      change _ ≤ t * (r * g.val y) + _
      rw [← mul_assoc]
      exact hfg y
  }
  let p : V →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {g | ∀ y, g.val y = g.val x}
      zero_mem' := fun _ => rfl, add_mem' := fun h1 h2 y => congrArg₂ (·+·) (h1 y) (h2 y)
      smul_mem' := fun c _ h y => congrArg (c * ·) (h y)
    }
    toFun := {
      toFun := fun g => g.val.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
  }
  have hp : ∀ g : p.domain, g.val ∈ C → 0 ≤ p g := by
    rintro ⟨g,hg⟩ ⟨d,hd⟩
    change 0 ≤ g.val x
    by_contra! h
    obtain ⟨t, ht⟩ := exists_nat_gt ((d+1) / (-g.val x))
    obtain ⟨f,hf,hfg⟩ := hd t (Nat.cast_nonneg _)
    obtain ⟨y,hy⟩ := hw f hf 1 zero_lt_one
    specialize hfg y
    rw [hg y] at hfg
    rw [div_lt_iff₀ (by simpa using h)] at ht
    linarith only [hy, ht, hfg]
  have hc : ∀ g : V, (∀ y, 0 ≤ g.val y) → g ∈ C := by
    intro g hg
    exact ⟨0, fun t ht => ⟨0,hz, fun y => add_nonneg (mul_nonneg ht (hg y)) le_rfl⟩⟩
  have hdense : ∀ g : V, ∃ z : p.domain, z.val + g ∈ C := by
    intro g
    obtain ⟨d,h⟩ := g.prop
    refine ⟨⟨⟨fun _ => d,Bdd.const d⟩,fun _ => rfl⟩,hc _ fun y => ?_⟩
    change 0 ≤ d + g.val y
    exact neg_le_iff_add_nonneg.mp <| (neg_le_abs (g.val y)).trans (h y)
  obtain ⟨L, hL, hC⟩ := riesz_extension C p hp hdense
  obtain ⟨M,hM⟩ := L.exists_extend
  have eM (g : V) : M g.val = L g := DFunLike.congr_fun hM g
  let m : Mean X := {
    toLinearMap := M
    const' := fun c => (eM _).trans (hL ⟨⟨fun _ => c,Bdd.const c⟩,fun _ => rfl⟩)
    nonneg' := fun hg _ hd => (hC _ (hc ⟨_, Bdd.of_interval hg hd⟩ hg)).trans (eM _).ge
  }
  refine ⟨m, fun f hf => ?_⟩
  refine (hC _ ?_).trans (eM ⟨f,hb f hf⟩).ge
  have pow (n : ℕ) : ∃ g ∈ S, ∀ y, g y ≤ n * f y := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,h⟩ := ih
      obtain ⟨g',hg',h'⟩ := ha g hg f hf
      refine ⟨g',hg',fun y => (h' y).trans ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add_left (h y) _
  obtain ⟨d, hd⟩ := hb f hf
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨g,hg,h⟩ := pow ⌊t⌋₊
  refine ⟨g,hg,fun y => (h y).trans ?_⟩
  have h₁ : (t-⌊t⌋₊) * (-f y) ≤ d :=
    (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hd y))
        (sub_nonneg.mpr (Nat.floor_le ht))).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (hd y))
        (by linarith only [Nat.lt_floor_add_one t]))
  change _ ≤ t * f y + _
  linarith only [h₁]
end OAI.NumberTheory.Beal.Mean
end

-- OAI.NumberTheory.Beal.Mean.Refine
section
noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology
section Barrier
variable {I : Type} (U : Ultrafilter I) {X : I → Type}
private abbrev Space (B : ∀ i, X i → ℝ) :=
  {x : ∀ i, X i // ∃ c, ∀ᶠ i in U, B i (x i) ≤ c}
private theorem barrier
    (m : ∀ i, Mean (X i)) (B : ∀ i, X i → ℝ) (hb : ∀ i, Bdd (B i))
    (hn : ∀ i x, 0 ≤ B i x)
    (h0 : Tendsto (fun i => m i (B i)) U (𝓝 0)) :
    ∃ M : Mean (Space U B),
      ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) → (∀ i x, 0 ≤ f i x) →
      ∀ g : Space U B → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z.val i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set (Space U B → ℝ) :=
    {h | Bdd h ∧ ∃ (f : ∀ i, X i → ℝ) (c : ℝ),
      (∀ i, Bdd (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ᶠ i in U, m i (f i) ≤ c) ∧
      (∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i))}
  have hz : 0 ∈ S := by
    refine ⟨Bdd.const _, fun i => 0, 0, fun i => Bdd.const _, fun i x => le_rfl, ?_, ?_⟩
    · exact Eventually.of_forall (fun i => (map_zero _).le)
    · simp
  have ha : ∀ h ∈ S, ∀ h' ∈ S, h + h' ∈ S := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', fun i => f i + f' i, c+c', fun i => (b i).add (b' i),
      fun i x => add_nonneg (n i x) (n' i x), ?_, ?_⟩
    · filter_upwards [l,l'] with i hi hi'
      rw [map_add]
      exact add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact (add_le_add hi hi').trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick (i) : ∃ x, f i x + B i x < m i (f i) + m i (B i) + ε/2 := by
      by_contra! h
      have hle := (m i).const_le ((b i).add (hb i)) h
      rw [map_add] at hle
      linarith only [hle,hε]
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B i (x i) ≤ c+ε := by
      filter_upwards [l, h0.eventually (ge_mem_nhds (half_pos hε))] with i hi hb
      linarith only [hx i, hi, show m i (B i) ≤ ε/2 from hb]
    let z : Space U B := ⟨x,c+ε,bd.mono fun i h =>
      (le_add_of_nonneg_left (n i _)).trans h⟩
    obtain ⟨i,hi,ri⟩ := (bd.and (r z)).exists
    refine ⟨z, ?_⟩
    change c ≤ h z + f i (x i) at ri
    linarith only [hi,ri,hn i (x i)]
  obtain ⟨M,hM⟩ := solve S hz
    (fun _ h _ h' => ⟨_,ha _ h _ h',fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b n g bg r ε hε => ?_⟩
  by_contra h
  have freq : ∃ᶠ i in U, ¬ M g ≤ m i (f i) + ε := not_eventually.mp h
  have low : ∀ᶠ i in U, m i (f i) ≤ M g - ε :=
    (Ultrafilter.frequently_iff_eventually.mp freq).mono fun i hi =>
      le_sub_iff_add_le.mpr (not_le.mp hi).le
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, M g - ε, b, n, low, ?_⟩
    intro z
    filter_upwards [r z _ (half_pos hε)] with i hi
    linarith only [hi]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  linarith only [hle,hε]
end Barrier
variable {J P : Type} {Y : P → J → Type}
structure Refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) where
  I : Type
  U : Ultrafilter I
  index : I → J
  tendsto : Tendsto index U F
  Z : P → Type
  pr : ∀ {p}, Z p → ∀ i, Y p (index i)
  mean : ∀ p, Mean (Z p)
  calm {p} (z : Z p) (f : ∀ j, Y p j → ℝ)
      (hb : ∀ j, Bdd (f j))
      (hn : ∀ j y, 0 ≤ f j y)
      (h : Tendsto (fun j => m p j (f j)) F (𝓝 0)) :
    Tendsto (fun i => f _ (pr z i)) U (𝓝 0)
  fatou {p} (f : ∀ i, Y p (index i) → ℝ)
      (hb : ∀ i, Bdd (f i)) (hn : ∀ i y, 0 ≤ f i y)
      (g : Z p → ℝ) (hg : Bdd g)
      (h : ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (pr z i) + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, mean p g ≤ m p _ (f i) + ε
theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne
theorem exists_refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot] :
    Nonempty (Refinement F m) := by
  classical
  let Q (p) := {f : ∀ j, Y p j → ℝ //
    (∀ j, Bdd (f j)) ∧ (∀ j y, 0 ≤ f j y) ∧ Tendsto (fun j => m p j (f j)) F (𝓝 0)}
  have qne (p) : Nonempty (Q p) :=
    ⟨fun j => 0, fun j => Bdd.const _, fun j y => le_rfl, by simp⟩
  have qdir (p) : IsDirectedOrder (Q p) := by
    constructor
    rintro ⟨f,b,n,h⟩ ⟨g,c,n',k⟩
    refine ⟨⟨f+g, fun j => (b j).add (c j),
      fun j y => add_nonneg (n j y) (n' j y), ?_⟩,
      fun j y => le_add_of_nonneg_right (n' j y), fun j y => le_add_of_nonneg_left (n j y)⟩
    simpa only [Pi.add_apply,map_add,add_zero] using h.add k
  have qd : IsDirectedOrder (∀ p, Q p) := by
    constructor
    intro x y
    choose z hx hy using fun p => exists_ge_ge (x p) (y p)
    exact ⟨z,hx,hy⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := atTop.curry F
  have : G.NeBot := curry_neBot _ _
  let U := Ultrafilter.of G
  have hu : (U : Filter I) ≤ G := Ultrafilter.of_le _
  have t₁ : Tendsto Prod.fst (U : Filter ((∀ p, Q p) × J)) atTop :=
    tendsto_fst.mono_left (hu.trans curry_le_prod)
  have t₂ : Tendsto Prod.snd (U : Filter ((∀ p, Q p) × J)) F :=
    tendsto_snd.mono_left (hu.trans curry_le_prod)
  let B (p) (i : I) := (i.1 p).val i.2
  have hB (p) : Tendsto (fun i => m p _ (B p i)) U (𝓝 0) := by
    intro s hs
    apply hu
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun q => (q p).property.2.2 hs
  choose M hM using fun p => barrier U (fun i => m p _) (B p)
    (fun i => (i.1 p).property.1 i.2) (fun i => (i.1 p).property.2.1 i.2) (hB p)
  refine ⟨⟨I,U, Prod.snd, t₂, (fun p => Space U (B p)), (fun z => z.val), M, ?_, hM _⟩⟩
  rintro p ⟨z,c,hc⟩ f b n h
  change Tendsto (fun i => f _ (z i)) U (𝓝 0)
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun i => lt_of_lt_of_le hn (n _ _), ?_⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ : ∃ a : ℝ, 0 < a ∧ c < a * ε := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (c/ε))
    exact ⟨a,(max_lt_iff.mp ha).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp ha).2⟩
  let g : Q p := ⟨fun j => a • f j, fun j => (b j).smul a,
    fun j y => mul_nonneg ha.le (n j y), by
      simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul a⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p g
  filter_upwards [t₁.eventually (eventually_ge_atTop q), hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (((hgi i.2 (z i)).trans he).trans_lt hac) ha.le
end OAI.NumberTheory.Beal.Mean
end
end

-- OAI.NumberTheory.Beal.LocalModel.Construction
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Cone Filter Polynomial
open scoped Classical
namespace Construction
private theorem primitive {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))
private theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral
section
variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}
private def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S := {
  carrier := {x | P.av x ≤ P.av p.val ^ n}, add_mem' {x y} hx hy := (P.ultra (x : B) y).trans (max_le hx hy)
  zero_mem' := (map_zero P.av).le.trans (pow_nonneg (P.av.nonneg _) _)
  smul_mem' r x hx := (map_mul P.av (r : B) x).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) (hS r.property)).trans hx }
private abbrev RingAt (hS : S ≤ P.int) (n : ℕ) := S ⧸ ball p P hS n
private abbrev π (hS : S ≤ P.int) (n : ℕ) : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk (ball p P hS n)
private theorem aeval_zero (hS : S ≤ P.int) (n : ℕ) (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π p P hS n).toIntAlgHom x) f = 0 ↔
    P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem
private theorem cast_pow (hS : S ≤ P.int) (n : ℕ) :
    ((p.val ^ n : ℕ) : RingAt p P hS n) = 0 := by
  rw [← map_natCast (π p P hS n)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av (((p.val ^ n : ℕ) : S) : B) ≤ P.av p.val ^ n
  simp
private def scalars : Subring B :=
  ((integralClosure ℤ (RingAt p P le_rfl 1)).toSubring.comap (π p P le_rfl 1)).map
    P.int.subtype
private theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property
private theorem alg_mem [CharZero B] {x : B}
    (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  let y : P.int := ⟨x, hx⟩
  have hzero : (p.val : RingAt p P le_rfl 1) = 0 := by
    simpa using cast_pow p P le_rfl 1
  refine ⟨y, integral_of_primitive p.property hzero (x := π p P le_rfl 1 y) hf ?_, rfl⟩
  refine (aeval_zero p P le_rfl 1 y f).mpr ?_
  change P.av (aeval x f) ≤ _
  rw [he, map_zero]
  exact pow_nonneg (P.av.nonneg _) _
private theorem lt_mem [CharZero B] {x : B}
    (hx : P.av x < 1) : x ∈ scalars p P := by
  have hp := P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp hx
  let y : P.int := ⟨x, hx.le⟩
  refine ⟨y, ?_, rfl⟩
  change IsIntegral ℤ (π p P le_rfl 1 y)
  refine ⟨X ^ k, monic_X_pow _, ?_⟩
  refine (aeval_zero p P le_rfl 1 y (X ^ k)).mpr ?_
  simpa using hk.le
private theorem integral (hS : S ≤ P.int) (h : S ≤ scalars p P)
    (n : ℕ) (x : S) : IsIntegral ℤ (π p P hS n x) := by
  obtain ⟨y, hy, he⟩ := h x.property
  change (y : B) = x at he
  change IsIntegral ℤ (π p P le_rfl 1 y) at hy
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero p P le_rfl 1 y f).mp hy
  rw [pow_one, he] at hh
  refine ⟨f ^ n, hf.pow _, ?_⟩
  refine (aeval_zero p P hS n x (f ^ n)).mpr ?_
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (P.av.nonneg _) hh n
private theorem finite_of_cover {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)
private theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] (n : ℕ) :
    Finite (RingAt p P hS n) :=
  finite_of_cover (π p P hS n) Ideal.Quotient.mk_surjective
    (integral p P hS h n) _ (pow_ne_zero n p.property.ne_zero)
    (cast_pow p P hS n)
private theorem finiteType_closure {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)
end
end Construction
open Construction
variable {B : Type} [Field B] [CharZero B]
theorem exists_of_price (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ ((fun f : ℕ → B => f (prec i)) '' i.2)) ∩ O
  have hs (i) : (s i).Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S (i) := Subring.closure (s i)
  have hO (i) : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS (i) : S i ≤ P.int := (hO i).trans (scalars_le_int p P)
  have hft (i) : Algebra.FiniteType ℤ (S i) := finiteType_closure (hs i)
  have hev : ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in U B, x (prec i) ∈ S i := by
    intro x hx
    filter_upwards [eventually_ge_mem 0 {x}] with i hi
    exact Subring.subset_closure
      ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, hx _⟩
  let L : LocalModel B p := {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O := O
    O_le_int := scalars_le_int p P
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S := S
    S_le_O := hO
    eventually_mem_S_seq := hev
    R := fun i => RingAt p P (hS i) (prec i)
    finite := fun i => Construction.finite p P (hS i) (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }
  exact ⟨L, rfl, fun _ hx ho _ => Subring.subset_closure ⟨Or.inl hx, ho⟩⟩
def withPrice {p : Nat.Primes} (L : LocalModel B p) (P : PriceAt B) (h : L.toPriceAt = P) :
    LocalModel B p :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }
def make (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1
theorem mem_make {p : Nat.Primes} {P : PriceAt B} {hp : P.av p.val < 1}
    {halg : Nonempty (AlgebraicClosure ℚ →+* B)} {base : Finset B} {x : B} (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) :
    x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.ScaledModel.Construction
section
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Beal.ScaledModel
open Cone
variable {K : Type} [Field K] [NumberField K]
variable (v : FinPlace K) (κ : ℝ)
variable {B : Type} [Field B] [CharZero B]
variable (emb : K →+* B)
open RingOfIntegers
def makeBase : Finset B :=
  Finset.univ.image fun i => emb (basis K i)
variable (hq : Nonempty (AlgebraicClosure ℚ →+* B))
theorem make_mem (P : PriceAt B) (hp : P.av v.resPrime.val < 1)
    (x : 𝓞 K) (j : LocalModel.ι B) :
    emb x ∈ (LocalModel.make v.resPrime P hp hq (makeBase emb)).S j := by
  let e := emb.comp (algebraMap (𝓞 K) K)
  change e x ∈ _
  rw [← (basis K).sum_repr x, map_sum]
  apply Subring.sum_mem
  intro i hi
  rw [map_zsmul]
  apply Subring.zsmul_mem
  apply LocalModel.mem_make
  · exact Finset.mem_image.mpr ⟨_, hi, rfl⟩
  · exact LocalModel.mem_O_of_isIntegral _ (IsIntegral.map e.toIntAlgHom (RingOfIntegers.isIntegral _))
def ofPrices {I : Type} (u : Ultrafilter I)
    (P : I → PriceAt B) (b t : I → ℝ)
    (b_pos : ∀ i, 0 < b i) (t_pos : ∀ i, 0 < t i)
    (tendsto_b : Tendsto b u atTop)
    (tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ))
    (bt_eq : 0 < κ → ∀ i, b i * t i = κ)
    (av_emb : ∀ i x, (P i).av (emb x) = v.abv x ^ t i) : ScaledModel v κ where
  B := B
  emb := emb
  I := I
  u := u
  lab i := LocalModel.make _ (P i) (by
    rw [← map_natCast emb, av_emb]
    exact Real.rpow_lt_one (v.abv.nonneg _) v.abv_resPrime_lt_one (t_pos i))
    hq (makeBase emb)
  b := b
  t := t
  b_pos := b_pos
  t_pos := t_pos
  tendsto_b := tendsto_b
  tendsto_bt := tendsto_bt
  bt_eq := bt_eq
  av_emb := av_emb
  emb_mem x i j := make_mem _ _ _ _ _ x j
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Mean.Regular
section
noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology
variable {X : Type*} [TopologicalSpace X]
def Regular (m : Mean X) :=
  ∀ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) → Antitone g →
    ∀ f : X → ℝ, Bdd f → (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) →
    Tendsto (fun t => m (g t)) atTop (𝓝 (m f))
variable [CompactSpace X]
theorem bdd_of_continuous {f : X → ℝ} (hf : Continuous f) : Bdd f := by
  obtain ⟨c,hc⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨c,fun x => hc ⟨x,rfl⟩⟩
theorem exists_regular (m : Mean X) :
    ∃ n : Mean X, n.Regular ∧ ∀ f : X → ℝ, Continuous f → n f = m f := by
  let S : Set (X → ℝ) :=
    {f | Bdd f ∧ ∃ g : ℝ → X → ℝ, (∀ t, Continuous (g t)) ∧ Antitone g ∧
      (∀ x, Tendsto (fun t => g t x) atTop (𝓝 (f x))) ∧ ∀ t, 0 ≤ m (g t)}
  have single (f : X → ℝ) (hf : Continuous f) (h : 0 ≤ m f) : f ∈ S :=
    ⟨bdd_of_continuous hf, fun _ => f, fun _ => hf, antitone_const,
      fun _ => tendsto_const_nhds, fun _ => h⟩
  have addS : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S := by
    rintro f ⟨b,g,c,a,l,h⟩ f' ⟨b',g',c',a',l',h'⟩
    exact ⟨b.add b', g + g', fun t => (c t).add (c' t), fun _ _ le x => add_le_add (a le x) (a' le x),
      fun x => (l x).add (l' x),
      fun t => by rw [Pi.add_apply,map_add]; exact add_nonneg (h t) (h' t)⟩
  have wit : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, 0 ≤ f x + ε := by
    rintro f ⟨-,g,c,a,l,h⟩ ε hε
    let A t := {x | -ε ≤ g t x}
    have cl t : IsClosed (A t) := isClosed_le continuous_const (c t)
    have mono {s t} (hst : s ≤ t) : A t ⊆ A s := fun x hx => le_trans hx (a hst x)
    have ne t : (A t).Nonempty := by
      by_contra hempty
      have low := m.le_const (bdd_of_continuous (c t))
        (fun x => le_of_not_ge (fun hx => hempty ⟨x,hx⟩))
      exact (neg_lt_zero.mpr hε).not_ge ((h t).trans low)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
      (fun s t => ⟨max s t, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      ne (fun t => (cl t).isCompact) cl
    exact ⟨x, neg_le_iff_add_nonneg.mp (ge_of_tendsto' (l x) (Set.mem_iInter.mp hx))⟩
  obtain ⟨n,hn⟩ := solve S (single 0 continuous_const (map_zero m).ge)
    (fun _ h _ h' => ⟨_,addS _ h _ h',fun _ => le_rfl⟩) wit (fun _ h => h.1)
  have ge (f : X → ℝ) (c : Continuous f) : m f ≤ n f := by
    have pos := hn _ (single _ (c.sub (continuous_const (y := m f))) (by simp))
    simpa only [map_sub,n.const,sub_nonneg] using pos
  have eq (f : X → ℝ) (c : Continuous f) : n f = m f :=
    le_antisymm (by simpa only [map_neg, neg_le_neg_iff] using ge (-f) c.neg) (ge f c)
  refine ⟨n, ?_, eq⟩
  intro g c a f b l
  have bg t := bdd_of_continuous (c t)
  rw [tendsto_order]
  constructor
  · intro _ h
    refine Eventually.of_forall fun t => h.trans_le (n.mono b (bg t) fun x => ?_)
    exact le_of_tendsto (l x) ((eventually_ge_atTop t).mono fun _ ht => a ht x)
  · intro r hr
    obtain ⟨t,ht⟩ : ∃ t, n (g t) < r := by
      by_contra! h
      have mem : (fun x => f x - r) ∈ S :=
        ⟨b.sub (.const _), fun t x => g t x - r, fun t => (c t).sub continuous_const,
          fun _ _ le x => sub_le_sub_right (a le x) _, fun x => (l x).sub_const r,
          fun t => by rw [m.sub,m.const, ← eq _ (c t)]; exact sub_nonneg.mpr (h t)⟩
      apply hr.not_ge
      simpa only [n.sub,n.const,sub_nonneg] using hn _ mem
    exact (eventually_ge_atTop t).mono fun s hs =>
      lt_of_le_of_lt (n.mono (bg s) (bg t) (a hs)) ht
end OAI.NumberTheory.Beal.Mean
end
end

-- OAI.NumberTheory.ABC.Witt.Vec
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R
namespace W
variable {p s : ℕ} {R S : Type*}
theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩
def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
def setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  ⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩
instance : CommRing (W p s R) := setup.val
def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]
def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0
@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]
@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.NumberTheory.ABC.Witt
end
end
end

-- OAI.NumberTheory.ABC.Witt.Basic
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt.W
variable {p s : ℕ} {R : Type*} [CommRing R]
def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]
private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [ite_eq_right (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [ite_eq_right (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl
theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (ite_eq_right hj)
    · exact Or.inl rfl
theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  apply W.ext; intro; simp [slot_sum_single]
@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by apply W.ext; intro; simp
theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, ite_eq_left (Finset.mem_univ _)]
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]
variable {m n : ℕ} {x y : W p s R}
def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
namespace Starts
theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)
omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))
theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))
theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))
open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨WittVector.mk p (fun k => (mathEquiv x).out.coeff (k+n)), ?_⟩
    apply W.ext; rintro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]
theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx
open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h, add_coeff_zero]
end Starts
theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]
section
variable [CharP R p]
theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl
omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [ite_eq_left (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; rintro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [ite_eq_right (lt_irrefl _)]; exact hx
  | succ i =>
    rw [ite_eq_left (Nat.zero_lt_succ _)]
    simp [hi]
end
end OAI.NumberTheory.ABC.Witt.W
end
end
end
