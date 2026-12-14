import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior052
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior049
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior053
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior054

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool

instance {b : ℕ} (a : Slab b) : Finite a.V := a.finite

namespace Slab

variable {b : ℕ} (s : Slab b)

structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w

theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩

open Classical in

def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0

end Slab

namespace Grammar

structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height

structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0

instance {s : Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : ∀ i, Slab (b i)} (a : Compression s z t S) : Finite a.D := a.finite

end Grammar

def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)

def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)

def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA

def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB

theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this

theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskWindow
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub

namespace Window
open Map

instance {b k : ℕ} (a : Window b k) : Finite a.V := a.finite
instance {b k : ℕ} (a : Window b k) : Nonempty a.V := a.nonempty

variable {b : ℕ}

section
variable {k : ℕ}

inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW

private structure Admissible (W : Window b k) (x : Fin b → Map.Plane)
    (u : Dart W.V → Map.Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t

private theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Map.Plane} {u : Dart W.V → Map.Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]

private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Map.Plane} {u : Dart newW.V → Map.Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]

end

variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2

abbrev embedStub := Map.embedStub fun i => (W i).stub

theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..

theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])

theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)

private theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Map.Plane) (x : Fin b → Map.Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have not_mem (i : I) (d : Dart (W i).V) :
      embedDart i d ∉ List.ofFn (fun t => (r t,0)) ↔
        (d.2 = 0 → (W i).terminal d.1 = none) := by
    rw [List.mem_ofFn]
    obtain ⟨v,p⟩ := d
    constructor
    · rintro h rfl
      cases he : (W i).terminal v with
      | none => rfl
      | some t =>
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) he
        exact (h ⟨t, by rw [this]⟩).elim
    · rintro h ⟨t,he⟩
      have hp : p = 0 := congrArg Prod.snd he.symm
      have hv : r t = ⟨i,v⟩ := congrArg Prod.fst he
      have := hr t
      rw [hv, terminals, h hp] at this
      cases this
  constructor

  · rintro ⟨hu,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => hu.sum ⟨i,v⟩, ?_, ?_⟩
      · intro d hd hn
        rw [Function.comp_apply, ← flip_other W φ hinv i d hd]
        exact hu.neg _ ((not_mem i d).mpr hn)
      · intro v t ht
        have : r t = ⟨i,v⟩ := (each t).unique (hr t) ht
        rw [this]
        rfl
    · rintro ⟨i,s⟩
      rw [← flip_stub W φ hinv]
      refine hu.neg _ ((not_mem i ((W i).stub s)).mpr fun hp => ?_)
      by_contra h
      exact (W i).sep _ h ⟨s, Prod.ext rfl hp⟩
  · rintro ⟨h,k1⟩
    refine ⟨⟨fun v => (h v.1).sum v.2, ?_⟩, funext fun t => (h _).val _ t (hr t)⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact k1 s
    · intro i d hd hm
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg _ hd ((not_mem i d).mp hm)

variable {W φ hinv}

theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, flip_term W' φ hinv, ?_⟩
  intro r hr u hu
  let x (t : Fin b) := u (r t,0)
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u x).mp ⟨hu,rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)

  let u' (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : u' (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root u' x).mpr
    ⟨hadm, by simpa only [same] using hwire⟩
  calc
    totalArea u = totalArea u' := by
      let := Fintype.ofFinite I
      rw [totalArea_sigma, totalArea_sigma]
      exact Finset.sum_congr rfl (fun i _ => (harea i).symm)
    _ = _ := by
      rw [hp.disk u' hu', List.map_ofFn, List.map_ofFn, Function.comp_def, hx]
      rfl

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarProject
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

namespace Knit

def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum

structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj

variable {U L : Knit b D} {V : Type} (p : U.Proj L)

theorem matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) :=
  fun d => p.compatible (h d)

variable {x : Fin b → Bool}

theorem bal_of {m : Multiset U.R} (h : Bal U.sock m) :
    Bal L.sock (m.map p.forget) := by
  obtain ⟨W, _, f, rfl⟩ := Multiset.exists_tab m
  obtain ⟨_, hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab, bal_tab]
  exact ⟨_, p.matches_of hG⟩

@[simp] theorem cost_map (m : Multiset U.R) :
    L.cost (m.map p.forget) = U.cost m := by
  simp [cost, p.charge]

@[simp] theorem mass_map (base : ℕ) (m : Multiset U.R) :
    L.mass base (m.map p.forget) = U.mass base m := by
  simp [mass, p.heat]

@[simp] theorem roots_map (m : Multiset U.R) :
    L.roots (m.map p.forget) = U.roots m := by
  simp [roots, p.terminal]

@[simp] theorem exposes_map (m : Multiset U.R) :
    L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes, p.terminal, p.bit]

theorem valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) := by
  constructor
  · rintro ⟨h, hr, he⟩
    exact ⟨h, p.bal_of h, by simpa, by simpa⟩
  · rintro ⟨h, -, hr, he⟩
    exact ⟨h, by simpa using hr, by simpa using he⟩

def cfg (c : U.Cfg x) : L.Cfg x :=
  ⟨c.rows.map p.forget, (p.valid_iff.mp c.valid).2⟩

@[simp] theorem rows_cfg (c : U.Cfg x) : (p.cfg c).rows = c.rows.map p.forget := rfl

theorem equiv_fiber [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
           {u : U.Cfg x // p.cfg u = c},
       ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  have hv (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
      U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
    rw [p.valid_iff, Multiset.map_tab, funext hg, hf,
      and_iff_left c.valid, bal_tab]
    refine ⟨?_, fun h => ⟨G,h⟩⟩
    rintro ⟨H,h⟩
    have hp := p.matches_of h
    rw [funext hg] at hp
    rwa [hm.unique hp (c.valid.sock_inj hf)]
  refine ⟨Equiv.ofBijective (fun g => ⟨⟨_, (hv _ g.2.1).mpr g.2.2⟩, ?_⟩) ?_, fun _ => rfl⟩
  · rename_i g
    apply Cfg.ext
    change (Multiset.tab _).map _ = _
    rw [Multiset.map_tab, funext g.2.1, hf]
  · constructor
    · intro g g' h
      apply Subtype.ext
      apply Multiset.tab_ext (c.valid.inj hf) g.2.1 g'.2.1
      exact congrArg (fun u => (Subtype.val u).rows) h
    · rintro ⟨u,hu⟩
      have : u.rows.map p.forget = Multiset.tab f :=
        (congrArg Cfg.rows hu).trans hf.symm
      obtain ⟨g,hg,hf'⟩ := Multiset.exists_tab_of_map_eq this
      exact ⟨⟨g,hf',(hv _ hf').mp (hg.symm ▸ u.valid)⟩, Subtype.ext (Cfg.ext hg)⟩

theorem bijective_cfg
    (h : ∀ (W : Type) [Finite W] (G : Map W) (f : W → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Function.Bijective (p.cfg (x := x)) := by
  have unique (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨W, _, f, hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    obtain ⟨g,hg,huniq⟩ := h W G f (hf.symm ▸ c.valid) hm
    refine ⟨(e ⟨g,hg⟩).1, (e ⟨g,hg⟩).2, fun u hu => ?_⟩
    obtain ⟨g',hg'⟩ := e.surjective ⟨u,hu⟩
    exact congrArg Subtype.val (hg'.symm.trans (congrArg e (Subtype.ext (huniq _ g'.2))))
  exact ⟨fun _ _ hh => (unique _).unique hh rfl, fun c => (unique c).exists⟩

end Proj
end Knit

namespace Kit

structure Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt (r : U.R) : L.wt (forget r) = U.wt r
  bijective (x : Fin b → Bool) : Function.Bijective (toProj.cfg (x := x))

namespace Refines

@[simp] theorem weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by
  simp [weight, p.wt]

variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}

theorem value (p : ∀ i, (U i).Refines (L i)) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  classical
  unfold bundleValue
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i =>
    Equiv.ofBijective _ ((p i).bijective (x i))) _ _ (fun c => ?_)
  simp

end Refines

end Kit

private theorem code_one {X K : Type} [Finite X] (f : X → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧ (∀ x, enc (f x) < Nat.card X) := by
  classical
  refine ⟨fun k => if h : ∃ x, f x = k then Finite.equivFin X h.choose else 0,
    ?_, ?_⟩
  · intro k hk k' hk'
    change ∃ x, f x = _ at hk hk'
    simp only [dite_eq_left hk, dite_eq_left hk']
    intro he
    have : hk.choose = hk'.choose := (Finite.equivFin X).injective (Fin.ext he)
    exact hk.choose_spec.symm.trans ((congrArg f this).trans hk'.choose_spec)
  · intro x
    dsimp only
    rw [dite_eq_left (show ∃ x', f x' = f x from ⟨_,rfl⟩)]
    exact Fin.isLt _

private theorem code_two {X Y K : Type} [Finite X] [Finite Y] (f : X → K) (g : Y → K) :
    ∃ enc : K → ℕ, Set.InjOn enc (Set.range f) ∧
      (∀ x, enc (f x) < Nat.card X + Nat.card Y) ∧
      (∀ y, enc (g y) < Nat.card Y) := by
  classical
  obtain ⟨a, ha, hA⟩ := code_one f
  obtain ⟨e, he, hE⟩ := code_one g
  have hE' (k) (hk : k ∈ Set.range g) : e k < Nat.card Y := by
    obtain ⟨_, rfl⟩ := hk
    exact hE _
  refine ⟨fun k => if k ∈ Set.range g then e k else a k + Nat.card Y, ?_, ?_, ?_⟩
  · intro k hk k' hk'
    dsimp only
    split_ifs with h h' h'
    · exact he h h'
    · have := hE' _ h
      omega
    · have := hE' _ h'
      omega
    · exact fun hy => ha hk hk' (Nat.add_right_cancel hy)
  · intro x
    dsimp only
    split_ifs with h
    · exact (hE' _ h).trans_le (Nat.le_add_left ..)
    · gcongr
      exact hA _
  · simp [hE]

def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

theorem Socket.recode {X K : Type} [Finite X] (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  let f (z : X × Port × Bool) :=
    if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2
  obtain ⟨enc, hi, ha, he⟩ := code_two f (fun z : Subtype P × Port × Bool => f (z.1,z.2))
  simp only [Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp] at ha he
  refine ⟨fun x i => (enc (s x i).1, enc (s x i).2), ?_, ?_, ?_⟩
  · intro x i y j
    constructor
    · intro h
      dsimp only
      rw [h]
      rfl
    · intro h
      apply Prod.ext
      · exact hi ⟨(x,i,true), rfl⟩ ⟨(y,j,false), rfl⟩ (congrArg Prod.fst h)
      · exact hi ⟨(x,i,false), rfl⟩ ⟨(y,j,true), rfl⟩ (congrArg Prod.snd h)
  · intro x i
    have h : Nat.card (Subtype P) ≤ Nat.card X := Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (ha (x,i,true)) (ha (x,i,false))).trans_le (by omega)
  · intro x hx i
    exact max_lt (he (⟨x,hx⟩,i,true)) (he (⟨x,hx⟩,i,false))

theorem SameMatches.match_iff {X K K' V : Type} {s : X → Port → Socket K}
    {t : X → Port → Socket K'} (h : SameMatches s t)
    {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun hf d => h.mp (hf d), fun hf d => h.mpr (hf d)⟩

namespace Kit

def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩

instance (U : Kit b D) : Finite U.trim.K := Set.finite_range _

theorem card_trim_key (U : Kit b D) : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  change Nat.card (Set.range _) ≤ _
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
    (by simp [Nat.card_prod, Port])

theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]

def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1

end Kit

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1, t.1), (s.2, t.2))

theorem Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp [pair, Prod.ext_iff]
  tauto

structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1

namespace Deck

variable (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal w := L.terminal w.1
  bit w := L.bit w.1
  K := L.K × ℕ
  sock w i := Socket.pair (L.sock w.1 i) ((L.rule w.1).msg w.2 i)
  pos := L.pos
  sound := by
    intro V _ hne G f hm hr
    let g (v : V) := (f v).1
    have hm' : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := L.sound hne G g hm' (by simpa [g] using hr)
    refine ⟨?_, hp⟩
    intro d e h
    exact hi (congrArg (fun p => (p.1.1,p.2.1)) h)
  charge w := L.charge w.1
  heat w := L.heat w.1
  wt w := (L.rule w.1).wt w.2
  cheap w := L.cheap _ _

def proj : L.full.toKnit.Proj L.toKnit where
  forget w := w.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

variable {V : Type}

theorem match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) fun v => (f v).2) := by
  unfold Map.Match
  rw [← forall_and]
  exact forall_congr' fun d => Socket.pair_swap

variable {x : Fin b → Bool}

def weight (c : L.Cfg x) : ℤ :=
  ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.1.rows

theorem lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) :
    ∃ u, L.proj.cfg u = c := by
  classical
  by_contra! hnone
  have hempty : IsEmpty {u // L.proj.cfg u = c} :=
    ⟨fun u => hnone u.1 u.2⟩
  exact h (by simp [weight, finsum_eq_sum_of_fintype])

private theorem sigma_decompose {X : Type} {Y : X → Type}
    (g : V → Sigma Y) {f : V → X} (hf : ∀ v, (g v).1 = f v) :
    ∃ s : ∀ v, Y (f v), g = fun v => ⟨_, s v⟩ := by
  rw [← funext hf]
  exact ⟨fun v => (g v).2, rfl⟩

open Classical in
theorem weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  obtain ⟨e,he⟩ := L.proj.equiv_fiber c hf hm
  let S := {s : (v : V) → (L.rule (f v)).state //
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)}
  let A := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧
    G.Match (onPorts L.full.sock g)}
  let lift (s : S) : A :=
    ⟨(fun v => ⟨f v,s.1 v⟩), (fun _ => rfl), L.match_full.mpr ⟨hm,s.2⟩⟩
  have hlift : Function.Bijective lift := by
    constructor
    · intro s t h
      ext v
      exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val h) v)).2
    · rintro ⟨g,hg,h⟩
      obtain ⟨s,rfl⟩ := sigma_decompose g hg
      exact ⟨⟨s,(L.match_full.mp h).2⟩,rfl⟩
  let := Fintype.ofFinite V
  let := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun s => G.Match (LocalRule.messages (fun v => L.rule (f v)) s))
      _ (by simp)]
  symm
  refine Fintype.sum_equiv ((Equiv.ofBijective _ hlift).trans e) _ _ (fun s => ?_)
  change ∏ᶠ v, _ = L.full.weight (e (lift s)).1.rows
  rw [he, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl

end Deck

open Classical

variable {I : Type} [Fintype I]

variable {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

theorem Grammar.sum_pi_fiber {R : Type*} [AddCommMonoid R]
    (π : ∀ i, Y i → X i) (g : (∀ i, Y i) → R) :
    ∑ y, g y = ∑ x : ∀ i, X i, ∑ y : ∀ i, {y // π i y = x i}, g (fun i => (y i).1) := by
  let rearr : ((x : ∀ i, X i) × (∀ i, {y // π i y = x i})) ≃
              (∀ i, (x : X i) × {y // π i y = x}) := {
    toFun p i := ⟨p.1 i, p.2 i⟩
    invFun q := ⟨fun i => (q i).1, fun i => (q i).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  let e := rearr.trans (Equiv.piCongrRight fun i => Equiv.sigmaFiberEquiv (π i))
  rw [← e.sum_comp, Fintype.sum_sigma]
  rfl

def CostGate.coeff (C : CostGate D) (j : ℤ) (q : D → ℤ) : ℝ :=
  if C.Accept j q then 2 ^ (C.exponent j q) else 0

theorem Deck.bundle_eq {b : I → ℕ} (L : ∀ i, Deck (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue (fun i => (L i).full) C x j =
      ∑ c : ∀ i, (L i).Cfg (x i),
        C.coeff j (∑ i, (L i).cost (c i).rows) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ) := by
  unfold bundleValue
  rw [Grammar.sum_pi_fiber (π := fun i => (L i).proj.cfg)]
  apply Finset.sum_congr rfl
  intro c _
  simp_rw [Deck.weight, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hc (i : I) : (L i).cost (c i).rows = (L i).full.cost (u i).1.rows := by
    simpa using (congrArg (fun c => (L i).cost c.rows) (u i).2.symm)
  simp only [hc, CostGate.coeff, ite_mul, zero_mul]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarZipper
section
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

theorem Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (hf : G.Match (onPorts sock f)) (hg : H.Match (onPorts sock g))
    (he : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (hi : Injective (onPorts sock f)) (hp : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨e, he⟩ := Multiset.tab_eq_iff.mp he.symm
  replace he := funext he
  subst g
  have hi' : Injective (onPorts sock f ∘ onDart e) := by
    refine hi.comp ?_
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simpa [onDart] using h
  have h := hf.rename e.symm
  rw [hg.unique h hi']
  exact ⟨hi', hp.rename e.symm⟩

theorem sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {p : Port}
    (hx : ∀ y q, sock y q = sock x p → y = x ∧ q = p) :
    (sockets sock m).count (sock x p) = m.count x := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab, Multiset.count_tab, Multiset.count_tab]
  exact Nat.card_congr {
    toFun d := ⟨d.1.1,(hx _ _ d.2).1⟩
    invFun i := ⟨(i.1,p), by simp [onPorts, i.2]⟩
    left_inv d := Subtype.ext (Prod.ext rfl (hx _ _ d.2).2.symm)
    right_inv _ := rfl
  }

theorem Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K}
    {m : Multiset X} (h : Bal sock m) {x y : X} {p q : Port}
    (hx : ∀ z i, sock z i = sock x p → z = x ∧ i = p)
    (hy : ∀ z i, sock z i = sock y q → z = y ∧ i = q)
    (he : sock y q = (sock x p).swap) :
    m.count x = m.count y := by
  classical
  rw [← sockets_count m hx, ← sockets_count m hy, he, inBal_count.mp h]

def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap

namespace Window

variable {k : I → ℕ}
open Map (embedDart)

def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap

theorem dart_cases {n : ℕ} (w : Window b n) {P : Dart w.V → Prop}
    (hs : ∀ i, P (w.stub i)) (ho : ∀ d, d ∉ Set.range w.stub → P d) (d) : P d := by
  by_cases h : d ∈ Set.range w.stub
  · obtain ⟨_,rfl⟩ := h
    exact hs _
  · exact ho d h

theorem flip_out {n : ℕ} (w : Window b n) {d : Dart w.V}
    (hd : d ∉ Set.range w.stub) : w.G.flip d ∉ Set.range w.stub := by
  rintro ⟨s,h⟩
  exact hd ⟨s, by simpa [w.fixed] using congrArg w.G.flip h⟩

abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

variable (w : ∀ i, Window b (k i))

abbrev Vert := (i : I) × (w i).V
abbrev inc (i : I) : Dart (w i).V → Dart (Vert w) :=
  embedDart (V := fun i => (w i).V) i

theorem embedStub_injective : Injective (embedStub w) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have : i = j := congrArg (fun d => d.1.1) h
  subst j
  congr 1
  apply (w i).inj
  simpa [embedStub, Map.embedStub, embedDart, onDart, Prod.ext_iff] using h

theorem stub_bijective {p : Dart (Vert w) → Prop}
    (hp : ∀ i d, p (embedDart i d) ↔ d ∈ Set.range (w i).stub) :
    ∃ e : Stubs k ≃ Subtype p, ∀ s, ↑(e s) = embedStub w s := by
  refine ⟨Equiv.ofBijective (fun s => ⟨embedStub w s, (hp _ _).mpr ⟨_,rfl⟩⟩) ?_,
    fun _ => rfl⟩
  refine ⟨fun _ _ h => embedStub_injective w (congrArg Subtype.val h), ?_⟩
  rintro ⟨⟨⟨i,v⟩,p'⟩,h⟩
  obtain ⟨s,he⟩ := (hp i (v,p')).mp h
  exact ⟨⟨i,s⟩, Subtype.ext (congrArg (embedDart (V := fun i => (w i).V) i) he)⟩

theorem inBal_boundary [Finite I] {s : Dart (Vert w) → Socket K}
    (p : Socket K → Prop) (hp : ∀ k, p k.swap ↔ p k)
    (h : ∀ i d, p (s (embedDart i d)) ↔ d ∈ Set.range (w i).stub)
    (hb : InBal (Multiset.tab s)) :
    InBal (Multiset.tab (s ∘ embedStub w)) := by
  classical
  have bdy := hb.filter p hp
  rw [Multiset.filter_tab] at bdy
  obtain ⟨e,he⟩ := stub_bijective w (p := p ∘ s) h
  convert bdy using 1
  exact Multiset.tab_eq_iff.mpr ⟨e, fun i => congrArg s (he i).symm⟩

theorem match_glue_iff (φ : Stubs k → Stubs k) (hinv : Involutive φ)
    (s : Dart (Vert w) → Socket K) :
    (glue w φ hinv).Match s ↔
      (∀ i, (w i).Inside (s ∘ inc w i)) ∧ Fits φ (s ∘ embedStub w) := by
  constructor
  · intro h
    constructor
    · intro i d hd
      simpa only [flip_other w φ hinv i d hd] using! h (embedDart i d)
    · intro p
      simpa only [flip_stub] using! h (embedStub w p)
  · rintro ⟨hi,hf⟩
    refine Map.stub_cases (fun i => (w i).stub) ?_ ?_
    · intro p
      rw [flip_stub]
      exact hf p
    · intro i d hd
      rw [flip_other _ _ _ _ _ hd]
      exact hi i d hd

end Window

namespace Grammar.Zipper

open Window

variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)

abbrev Key (K : Type) := Dart (Vert w) ⊕ K

def outerSocket (s : Socket K) : Socket (Key w K) := (.inr s.1, .inr s.2)

theorem outerSocket_injective : Injective (outerSocket w (K := K)) := by
  simp [Injective, outerSocket]

open Classical in
def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then
    outerSocket w (edge t h.choose)
  else
    (.inl (inc w t d), .inl (inc w t ((w t).G.flip d)))

def sock (r : Vert w) (p : Port) : Socket (Key w K) :=
  socket w edge r.1 (r.2,p)

theorem socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = outerSocket w (edge t i) := by
  have h : (w t).stub i ∈ Set.range (w t).stub := ⟨_,rfl⟩
  rw [socket, dite_eq_left h, (w t).inj h.choose_spec]

theorem inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d hd
  simp [socket, hd, (w t).flip_out hd]

theorem socket_unique (t : T) (d : Dart (w t).V) (hd : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port)
    (h : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  rw [socket, dite_eq_right hd, sock, socket] at h
  split at h
  · simp [outerSocket] at h
  · have he := Sum.inl.inj (congrArg Prod.fst h)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (v v' : (w t).V) :
    m.count ⟨t,v⟩ = m.count ⟨t,v'⟩ := by
  refine ((w t).conn v v').const (fun v => m.count ⟨t,v⟩) ?_
  refine (w t).dart_cases (fun i => by rw [(w t).fixed]) ?_
  intro d hd
  exact h.count_eq (socket_unique w edge t d hd)
    (socket_unique w edge t _ ((w t).flip_out hd)) (inside w edge t d hd)

def leader (t : T) : Vert w := ⟨t,Classical.ofNonempty⟩

open Classical in

def pack (m : Multiset (Vert w)) : Multiset T :=
  (m.filter (fun r => leader w r.1 = r)).map Sigma.fst

section
open Classical

private theorem count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => simp [pack]
  | cons r m ih =>
    rw [pack, Multiset.filter_cons]
    split
    · rename_i h
      have he : leader w t = r ↔ t = r.1 :=
        ⟨fun e => congrArg Sigma.fst e, fun e => by rw [e, h]⟩
      simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.count_cons, he, ← ih]
      rfl
    · have he : leader w t ≠ r := by rintro rfl; contradiction
      rwa [zero_add, Multiset.count_cons_of_ne he]

private theorem count_flat (m : Multiset T) (r : Vert w) :
    (m.bind (rows w)).count r = m.count r.1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, add_comm,
        Multiset.count_cons, Nat.add_right_inj, rows, Multiset.count_tab]
    obtain ⟨s,v⟩ := r
    split
    · rename_i h
      change s = t at h
      subst s
      simp
    · rename_i h
      have : t ≠ s := Ne.symm h
      simp [this]

@[simp] theorem pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  rw [Multiset.ext]
  intro t
  rw [count_pack, count_flat]
  rfl

theorem flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  rw [Multiset.ext]
  rintro ⟨t,v⟩
  rw [count_flat, count_pack]
  exact count_eq w edge h t _ _

end

variable (f : I → T)

abbrev windows (i : I) : Window b (k (f i)) := w (f i)

abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩

theorem tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma, Multiset.bind, Multiset.map_tab]
  rfl

abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2

theorem sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      outerSocket w (stubs edge f s) :=
  socket_stub ..

theorem matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (hinv : Involutive φ) (hφ : Fits φ (stubs edge f)) :
    (glue (windows w f) φ hinv).Match (onPorts (sock w edge) (present w f)) := by
  rw [match_glue_iff]
  refine ⟨fun i => inside w edge (f i), ?_⟩
  intro s
  simp only [comp_apply, sock_stub, hφ s]
  rfl

theorem balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔
      InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal, sockets_tab]
    intro h
    let p (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have hstub (i : I) (d : Dart (w (f i)).V) :
        p (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases hd : d ∈ Set.range (w (f i)).stub <;> simp [socket, p, outerSocket, hd]
    rw [← inBal_map (outerSocket w) (fun _ => rfl) (outerSocket_injective w),
        Multiset.map_tab, ← funext (sock_stub w edge f)]
    exact inBal_boundary (windows w f) (s := onPorts (sock w edge) (present w f))
      p (fun _ => and_comm) hstub h
  · intro h
    obtain ⟨φ,hinv,hφ⟩ := (inBal_tab _).mp h
    exact bal_tab.mpr ⟨_,matches_glue w edge f hinv hφ⟩

theorem injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  simpa [present] using h

theorem injective_sock (hf : Injective f) (hs : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let s := onPorts (sock w edge) (present w f)
  have internal (i : I) (d : Dart (windows w f i).V)
      (hd : d ∉ Set.range (windows w f i).stub) (e : Dart (Vert (windows w f)))
      (he : s e = s (inc (windows w f) i d)) :
      e = inc (windows w f) i d := by
    obtain ⟨h₁,h₂⟩ := socket_unique w edge (f i) d hd _ _ he
    exact Prod.ext (injective_present w f hf h₁) h₂
  rw [Injective]
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h e he => (internal i d h e he.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_
    (fun i d h he => internal i d h _ he)
  intro y he
  rw [sock_stub, sock_stub] at he
  rw [hs (outerSocket_injective w he)]

end Grammar.Zipper

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

 structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

theorem Boundary.ext {φ : Stubs k → Stubs k} {l : ℕ} {a c : Boundary φ l}
    (h : a.msg = c.msg) : a = c := by
  cases a; cases c; simp_all

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

theorem card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l * ∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sigma, two_mul,
    pow_mul, pow_add]
  simp only [Nat.card_fin]
  exact le_rfl

end Boundary

open Classical

private theorem match_filter [Finite I] {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ)
    (hsmall : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ hinv).Match s then r else 0) =
      ∑ y : Boundary φ l,
        if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
        then r else 0 := by
  have leg (y : Boundary φ l)
      (h : ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)) :
      y.msg = s ∘ embedStub w :=
    funext fun d => ((h d.1).leg d.2).symm
  split
  · rename_i hm
    obtain ⟨hi,hf⟩ := (match_glue_iff ..).mp hm
    let y : Boundary φ l := ⟨_,hf,fun _ => hsmall _⟩
    rw [Fintype.sum_eq_single y]
    · exact (ite_eq_left fun i => ⟨hi i, fun _ => rfl⟩).symm
    · exact fun z hz => ite_eq_right fun h => hz (Boundary.ext (leg z h))
  · rename_i hm
    symm
    refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hm ?_
    refine (match_glue_iff ..).mpr ⟨fun i => (h i).flip, ?_⟩
    rw [← leg y h]
    exact y.fits

def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub

variable [Fintype I]

theorem factor {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {l : ℕ} (r : Vert w → LocalRule)
    (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ hinv).Match (LocalRule.messages r s) then
        ∏ᶠ v, (r v).wt (s v)
      else 0)
    = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let (i : I) := Fintype.ofFinite (w i).V
  let (v : Vert w) := Fintype.ofFinite (r v).state
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w hinv (l := l) (LocalRule.messages r s)
    (fun d => ⟨(h d.1).fst (s d.1) d.2, (h d.1).snd (s d.1) d.2⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part, Map.partition_eq]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state) _ _ fun s => ?_
  rw [Fintype.prod_ite_zero, finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  congr!

theorem deck_factor {D : Type} (L : Deck b D)
    {φ : Stubs k → Stubs k} (hinv : Involutive φ)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows)
    (hm : (glue w φ hinv).Match (onPorts L.sock f))
    {l : ℕ} (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) := by
  rw [L.weight_eq c hf hm]
  exact factor w hinv (fun v => L.rule (f v)) h

end Window

variable {Y D : Type}

def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}

section
variable (t : X → Option (Fin b)) (β : X → Bool)

theorem mem_observations (m : Multiset X) (i : Fin b) (y : Bool) :
    (i,y) ∈ observations t β m ↔ ∃ r ∈ m, t r = some i ∧ β r = y := by
  rw [observations, Multiset.mem_bind]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases (t r) <;> simp [@eq_comm _ i, @eq_comm _ y]

theorem observations_eq_zero (m : Multiset X) :
    observations t β m = 0 ↔ ∀ r ∈ m, t r = none := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  constructor
  · intro h r hr
    cases he : t r with
    | none => rfl
    | some i => exact (h _ ((mem_observations ..).mpr ⟨r,hr,he,rfl⟩)).elim
  · rintro h ⟨i,y⟩ hi
    obtain ⟨r,hr,he,_⟩ := (mem_observations ..).mp hi
    rw [h r hr] at he
    cases he

theorem count_observations (m : Multiset X) (i : Fin b) :
    ((observations t β m).map Prod.fst).count i = (m.map t).count (some i) := by
  induction m using Multiset.induction_on with
  | empty => simp [observations]
  | cons r m ih =>
    unfold observations at ih ⊢
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.count_add, ih]
    cases he : t r <;> simp [he, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem observations_map (m : Multiset Y) (f : Y → X) :
    observations t β (m.map f) = observations (t ∘ f) (β ∘ f) m := by
  rw [observations, Multiset.bind_map]
  rfl

theorem observations_tab [Finite V] (f : V → X) :
    observations t β (Multiset.tab f) =
      observations (t ∘ f) (β ∘ f) (Multiset.tab id) := by
  rw [← observations_map, Multiset.map_tab]
  rfl

theorem observations_bind (m : Multiset Y) (f : Y → Multiset X) :
    observations t β (m.bind f) = m.bind (fun y => observations t β (f y)) :=
  Multiset.bind_assoc ..

end

namespace Knit

variable (L : Knit b D) {x : Fin b → Bool}

def obs (m : Multiset L.R) := observations L.terminal L.bit m

def terms (m : Multiset L.R) := (L.obs m).card

theorem roots_obs (m : Multiset L.R) :
    L.roots m = ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ :=
  (count_observations ..).symm

theorem exposes_obs (m : Multiset L.R) :
    L.Exposes x m ↔ ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  simp only [obs, mem_observations]
  constructor
  · rintro h i y ⟨r,hr,he,rfl⟩
    exact h r hr i he
  · exact fun h r hr i he => h i _ ⟨r,hr,he,rfl⟩

theorem valid_obs (m : Multiset L.R) :
    L.Valid x m ↔ Bal L.sock m ∧
      ((L.obs m).map Prod.fst).count ⟨0,L.pos⟩ = 1 ∧
      ∀ i y, (i,y) ∈ L.obs m → y = x i := by
  rw [← roots_obs, ← exposes_obs]
  exact ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

theorem terms_zero (m : Multiset L.R) :
    L.terms m = 0 ↔ ∀ r ∈ m, L.terminal r = none := by
  rw [terms, obs, Multiset.card_eq_zero, observations_eq_zero]

theorem Valid.terms {L} {m : Multiset (L : Knit b D).R} (h : L.Valid x m) :
    L.terms m = b := by
  suffices (L.obs m).map Prod.fst = Finset.univ.val by
    simpa [Knit.terms] using congrArg Multiset.card this
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := h.exists_match rfl
  rw [Multiset.ext]
  intro i
  rw [obs, count_observations, Multiset.map_tab, Multiset.count_tab]
  obtain ⟨v,hv,hu⟩ := (h.sound rfl hm).2.each i
  simp
  exact Fintype.card_eq_one_iff.mpr ⟨⟨v,hv⟩, fun y => Subtype.ext (hu y y.2)⟩

theorem terms_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.terms (m.bind f) = (m.map (fun x => L.terms (f x))).sum := by
  rw [terms, obs, observations_bind, Multiset.card_bind]
  rfl

theorem mass_bind (q : ℕ) (m : Multiset X) (f : X → Multiset L.R) :
    L.mass q (m.bind f) = (m.map (fun x => L.mass q (f x))).sum := by
  rw [mass, Multiset.map_bind, Multiset.sum_bind]
  rfl

theorem cost_bind (m : Multiset X) (f : X → Multiset L.R) :
    L.cost (m.bind f) = (m.map (fun x => L.cost (f x))).sum := by
  rw [cost, Multiset.map_bind, Multiset.sum_bind]
  rfl

theorem card_le_mass {q : ℕ} (hq : 0 < q) (m : Multiset L.R) :
    m.card ≤ L.mass q m := by
  unfold mass
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, add_comm]
    exact Nat.add_le_add (Nat.one_le_pow _ _ hq) ih

end Knit

namespace Grammar

theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y

private theorem read_list {a b : List X} {c d : List (Option X)}
    (h : a.map some ++ none :: c = b.map some ++ none :: d) :
    a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa using h
    | cons => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp at h
      obtain ⟨rfl,h⟩ := h
      simpa using ih h

theorem card_lists [Fintype I] [Finite X] {f : Y → I → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).length ≤ n) :
    Nat.card Y ≤ (Nat.card X + 2)^(n + Fintype.card I) := by
  let enc (is : List I) (y : Y) := is.flatMap fun i => (f y i).map some ++ [none]
  have read (is : List I) (y z : Y) (h : enc is y = enc is z) :
      ∀ i ∈ is, f y i = f z i := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have he : (f y i).map some ++ none :: enc is y =
          (f z i).map some ++ none :: enc is z := by simpa [enc] using h
      obtain ⟨h₁,h₂⟩ := read_list he
      simpa using And.intro h₁ (ih h₂)
  have inj : Injective (enc Finset.univ.toList) :=
    fun y z h => hf (funext fun i => read _ y z h i (by simp))
  rw [show Nat.card X + 2 = Nat.card (Option X) + 1 by simp]
  refine (finite_card_list inj fun y => ?_).2
  simpa [enc, List.length_flatMap, Finset.sum_add_distrib] using hn y

theorem card_soups [Fintype I] {Z : I → Type} [∀ i, Finite (Z i)]
    {m : ℕ} (hm : ∀ i, Nat.card (Z i) ≤ m)
    {f : Y → ∀ i, Multiset (Z i)} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, ∑ i, (f y i).card ≤ n) :
    Nat.card Y ≤ (m + 2)^(n + Fintype.card I) := by
  let key (i : I) : Z i ↪ Fin m :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hm i))
  have inj : Injective (fun y i => ((f y i).map (key i)).toList) := by
    intro y z h
    refine hf (funext fun i => Multiset.map_injective (key i).injective ?_)
    simpa using congrArg (fun l : List (Fin m) => (l : Multiset (Fin m))) (congrFun h i)
  simpa using card_lists inj (n := n) (fun y => by simpa using hn y)

end Grammar

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end
