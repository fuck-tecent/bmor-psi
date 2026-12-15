import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C062Subdirect
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C063StepDrop
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C064Vertical

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.LocalLift.Orbit
/-! # Polynomial lift problems

We distinguish the group of trajectories from the compact space in
which their values are read. The target is an ambient group of
trajectories. In particular the target of a subgroup child can still
be represented in the same group as its parent.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length Exceptions fraction)

universe u v w w'
variable {G : Type v} {J : Type w} {J' : Type w'} {X Y : Type u}
  [Group G] [Group J] [Group J']

structure Orbit (G J X : Type*) [Group G] [Group J] where
  π : J →* G
  read : J → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y

namespace Orbit

def problem (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ) : Problem where
  X := X
  allowed := Allowed N Q D.d
  globalLifts := {u | ∃ h, D.π h = g ∧ D.read h = u}
  localLifts p b := {u | ∃ h, D.π h = L p b g ∧ D.read h = u}

variable {D : Orbit G J X} {D' : Orbit G J' Y}
  {N Q K p : ℕ} {g : G} {L : Action G} {b : Fin p} {ε δ : ℝ}

/-- The base case needs only injectivity on the original source and one
known lift of `g`. Existence of an inverse homomorphism is unnecessary. -/
theorem terminal {S : Finset ℕ} (h : J) (hh : D.π h = g)
    (inj : Function.Injective D.π) (l : Action J)
    (nat : ∀ (p : S) (b : Fin p.val), D.π (l p b h) = L p b g)
    (res : ∀ (p : S) (b : Fin p.val) (i : ℕ), D.read (l p b h) i = D.read h (b.val+p.val*i))
    (sieve : ∃ E : Exceptions S, fraction S.card E ≤ δ ∧
      ∀ (p : S) b, b ∉ E p → ∀ F, Allowed N Q D.d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (D.read h (b.val+p.val*i))).re)
          ≤ overall N F (D.read h) + ε) :
    (D.problem L g N Q).Holds S N ε δ := by
  obtain ⟨E,hE,he⟩ := sieve
  refine ⟨E,hE,?_⟩
  rintro p b hb F hF - ⟨h',hh',rfl⟩ a ha
  have hq := inj (hh'.trans (nat p b).symm)
  subst h'
  specialize he p b hb F hF
  simp_rw [res p b]
  exact he.trans (add_le_add (ha (D.read h) ⟨h,hh,rfl⟩) le_rfl)

/-- A time-dependent change of variables. It implements a local
equality of values and sends every child trajectory to a global lift.
The changed family gets a period multiplied by `r`. -/
theorem change {M r : ℕ} (F : ℕ → X → ℂ) (hF : Allowed N Q D.d F)
    (φ : ℕ → Y → X) (hr : 0 < r) (hd : Distortion N r M D.d D'.d φ)
    (hsize : Q * r ≤ K) (hLip : Q * (M+1) ≤ K)
    (g' : G) (h : J) (h' : J') (hh' : D'.π h' = L p b g')
    (hl : ∀ i < length N b, φ (b.val+p*i) (D'.read h' i) = D.read h i)
    (hg : ∀ u, D'.π u = g' → ∃ v, D.π v = g ∧ ∀ n < N, φ n (D'.read u n) = D.read v n)
    (hε : 0 ≤ ε) :
    (D.problem L g N Q).Transfer (D'.problem L g' N K) N b F (D.read h) ε := by
  refine ⟨_,pullback hF φ hr D'.nonneg hd hsize hLip,_,⟨h',hh',rfl⟩,?_,?_⟩
  · refine le_add_of_le_of_nonneg (le_of_eq ?_) hε
    exact expect_congr rfl (fun i hi => by rw [← hl i (mem_range.mp hi)])
  · rintro a ha - ⟨u,hu,rfl⟩
    obtain ⟨v,hv,h⟩ := hg u hu
    refine (le_of_eq ?_).trans (ha (D.read v) ⟨v,hv,rfl⟩)
    exact expect_congr rfl (fun n hn => by rw [← h n (mem_range.mp hn)])

end Orbit
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Affine
/-! # Extending a rational factor without a prime-sized denominator

Only the cosets of the residual kernel trajectory need agree. An affine
map on natural indices with positive or zero integral coefficients is
enough. Its coefficients can even be chosen below the original period.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift

theorem affine_inv {p q : ℕ} (hp : Nat.Prime p) (hq : 0 < q)
    (hqp : q < p) (b : ℕ) :
    ∃ a < q, ∃ c < q, ∀ i : ℕ, a*(b+p*i)+c ≡ i [MOD q] := by
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hqp.not_ge (Nat.le_of_dvd hq h))
  have : NeZero q := ⟨hq.ne'⟩
  let u := (p : ZMod q)⁻¹
  let v := -(u*b)
  refine ⟨u.val,u.val_lt,v.val,v.val_lt,fun i => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hu : u * p = 1 := (mul_comm ..).trans (ZMod.coe_mul_inv_eq_one p hc)
  rw [mul_add,← mul_assoc,hu,one_mul]
  unfold v
  ring

namespace Orbit
open Transport (Action)

variable {G J X : Type*} [Group G] [Group J]

/-- Readout of a polynomial trajectory against a right lattice. We
only need functoriality of integer reindexing, and that equality of
cosets is preserved by left multiplication at the same index. -/
structure Affine (D : Orbit G J X) (L : Action G) where
  reindex : ℕ → ℕ → J →* J
  read : ∀ a c h n, D.read (reindex a c h) n = D.read h (a*n+c)
  kernel : ∀ a c h, D.π h = 1 → D.π (reindex a c h) = 1
  proj : ∀ (p : ℕ) (b : Fin p) h, D.π (reindex p b h) = L p b (D.π h)
  left : ∀ u h k n, D.read h n = D.read k n → D.read (u*h) n = D.read (u*k) n

namespace Affine
variable {D : Orbit G J X} {L : Action G} (s : Affine D L) {p : ℕ} (b : Fin p)

def line : J →* J := s.reindex p b

@[simp] lemma read_line (u : J) (i : ℕ) :
    D.read (s.line b u) i = D.read u (b.val+p*i) := by
  rw [line,s.read,add_comm]

@[simp] lemma proj_line (u : J) : D.π (s.line b u) = L p b (D.π u) := s.proj p b u

/-- The smooth extension is the inverse affine substitution. The
projected identity follows from injectivity of the base restriction. -/
theorem smooth {a : J} {A : G} {bound : J → Prop}
    (ha : D.π a = L p b A) (hinj : Function.Injective (L p b))
    (back : ∃ a', s.line b a' = a ∧ bound a') :
    ∃ a', D.π a' = A ∧ s.line b a' = a ∧ bound a' := by
  obtain ⟨a',ha',hb⟩ := back
  exact ⟨a',hinj (by rw [← s.proj_line,ha',ha]),ha',hb⟩

/-- The right factor is first divided by the restriction of a rational
global lift. The affine inverse is used only on this kernel residual. -/
theorem rational {r : J} {R : G} {bound : J → Prop}
    (hp : Nat.Prime p) (hr : D.π r = L p b R)
    (r₀ : J) (hr₀ : D.π r₀ = R)
    (u : J) (hu : (s.line b r₀)⁻¹ * r = u)
    {q : ℕ} (hq : 0 < q) (hqp : q < p)
    (period : ∀ n m, n ≡ m [MOD q] → D.read u n = D.read u m)
    (hb : ∀ a < q, ∀ c < q, bound (r₀ * s.reindex a c u)) :
    ∃ r', D.π r' = R ∧ (∀ i, D.read (s.line b r') i = D.read r i) ∧ bound r' := by
  obtain ⟨a,ha,c,hc,hac⟩ := affine_inv hp hq hqp b.val
  have hker : D.π u = 1 := by
    rw [← hu,map_mul,map_inv,s.proj_line,hr₀,hr,inv_mul_cancel]
  refine ⟨r₀ * s.reindex a c u,?_,?_,hb a ha c hc⟩
  · rw [map_mul,hr₀,s.kernel _ _ _ hker,mul_one]
  intro i
  rw [map_mul]
  have hu' : s.line b r₀ * u = r := by rw [← hu,mul_inv_cancel_left]
  refine Eq.trans ?_ (congrArg (fun h => D.read h i) hu')
  apply s.left
  rw [s.read_line,s.read]
  exact period _ _ (hac i)

end Affine
end Orbit
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Adjustment
/-! # Adjusting the projected factors

The middle factor is moved by elements of the subgroup on its two sides.
The lifts of the residual pair do not have to be homomorphic in the pair.
-/

noncomputable section
noncomputable section

namespace Chowla.LocalLift
open Transport (Bound rem)

variable {G J K : Type*} [Group G] [Group J] [Group K]
  {π : J →* G} {ι : K →* J} {loc new : Bound J} {res : Bound G}

/-- Left and right discrepancies have lifts with the requisite bounds
on the corrected outer pair. -/
def Adjusts (π : J →* G) (ι : K →* J) (loc : Bound J) (res : Bound G)
    (new : Bound J) : Prop :=
  ∀ a r, loc a r → ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range,
    res x y → ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧
      new (a * ι u) ((ι v)⁻¹ * r)

lemma adjusts_of_lift (bound : Bound K)
    (lift : ∀ x ∈ (π.comp ι).range, ∀ y ∈ (π.comp ι).range, res x y →
      ∃ u v, π (ι u) = x ∧ π (ι v) = y ∧ bound u v)
    (combine : ∀ a r, loc a r → ∀ u v, bound u v → new (a * ι u) ((ι v)⁻¹ * r)) :
    Adjusts π ι loc res new := by
  intro a r h x hx y hy hb
  obtain ⟨u,v,hu,hv,hb⟩ := lift x hx y hy hb
  exact ⟨u,v,hu,hv,combine _ _ h _ _ hb⟩

theorem remainder_mem (π : J →* G) (ι : K →* J)
    {a r : J} {k : K} {z : G} (h : π (a * ι k * r) = z) :
    rem z (π a,π r) ∈ (π.comp ι).range := by
  refine ⟨k,?_⟩
  rw [← h]
  simp [rem, mul_assoc]

theorem Adjusts.matching (adj : Adjusts π ι loc res new)
    {a r : J} {k : K} {g : G} {l : G →* G} {z : G × G}
    (h : π (a * ι k * r) = l g) (ha : loc a r)
    (hx : (π a)⁻¹ * l z.1 ∈ (π.comp ι).range)
    (hy : π r * (l z.2)⁻¹ ∈ (π.comp ι).range)
    (hr : res ((π a)⁻¹ * l z.1) (π r * (l z.2)⁻¹)) :
    ∃ (a' : J) (k' : K) (r' : J), new a' r' ∧
      π a' = l z.1 ∧ π (ι k') = l (rem g z) ∧ π r' = l z.2 ∧
      a' * ι k' * r' = a * ι k * r := by
  obtain ⟨u,v,hu,hv,hnew⟩ := adj a r ha _ hx _ hy hr
  refine ⟨a * ι u,u⁻¹ * k * v,(ι v)⁻¹ * r,hnew,?_,?_,?_,?_⟩
  · rw [map_mul,hu]; group
  · simp only [rem,map_mul,map_inv,hu,hv]
    rw [← h,map_mul,map_mul]
    group
  · rw [map_mul,map_inv,hv]; group
  · rw [map_mul,map_mul,map_inv]
    group

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Factor
/-! # From finite transport in the base to finite children upstairs

The branch here is associated to one possible subgroup. The control
of its projected factorization builds a fixed list of global pairs.
Each global pair can then use an independent list of lattice children.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit
open Transport (Action Bound Controlled rem)
open Law (primes)

universe u
variable {G J K : Type*} {X Y : Type u}
  [Group G] [Group J] [Group K]
  {N Q P T c m W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {A : Problem.{u} → Prop}
  {loc new : Bound J} {base out res : Bound G}

/-- The subgroup `ι` and the local size bound are specified before
the local test is chosen. Any witness of factorization can be used. -/
def factors (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (ι : K →* J) (loc : Bound J) : (D.problem L g N Q).Case :=
  fun p b _F u => ∃ a k r, loc a r ∧ D.π (a * ι k * r) = L p b g ∧
    D.read (a * ι k * r) = u

/-- Each fixed pair `z` has at most `W` children. The index of the
chosen child can depend on every part of the corrected factorization. -/
def Children (D : Orbit G J X) (L : Action G) (g : G) (N Q P : ℕ)
    (ι : K →* J) (new : Bound J) (ε : ℝ) (W : ℕ) (A : Problem.{u} → Prop)
    (z : G × G) : Prop :=
  ∃ S : Finset Problem.{u}, S.card ≤ W ∧ (∀ D' ∈ S, A D') ∧
    ∀ p ∈ primes P, ∀ (b : Fin p) (a : J) (k : K) (r : J), new a r →
      D.π a = L p b z.1 → D.π (ι k) = L p b (rem g z) → D.π r = L p b z.2 →
      ∀ F, LocalSieve.Allowed N Q D.d F →
        ∃ D' ∈ S, (D.problem L g N Q).Transfer D' N b F (D.read (a * ι k * r)) ε

theorem factor_branch
    (co : Controlled L (D.π.comp ι).range base out res P T c m)
    (proj : ∀ a r, loc a r → base (D.π a) (D.π r))
    (adjust : Adjusts D.π ι loc res new)
    (children : ∀ z : G × G, out z.1 z.2 → rem g z ∈ (D.π.comp ι).range →
      D.Children L g N Q P ι new ε W A z) :
    (D.problem L g N Q).Branch P N ε T c (m * W) A (D.factors L g N Q ι loc) := by
  classical
  obtain ⟨E,hE,he,S,hS,hout,h⟩ := co g
  have hkids (z : S) := children z (hout z z.property).1 (hout z z.property).2
  unfold Children at hkids
  choose R hR hA hkids using hkids
  refine ⟨E,hE,he,univ.biUnion R,?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : S, W := sum_le_sum fun z _ => hR z
      _ = S.card * W := by simp
      _ ≤ m * W := Nat.mul_le_mul_right _ hS
  · intro D' hD'
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hD'
    exact hA z _ hz
  · rintro p hp hpe b F hF u hu ⟨a,k,r,har,he,rfl⟩
    obtain ⟨z,hz,hx,hy,hr⟩ := h p hp hpe b _ _ (proj a r har) (remainder_mem D.π ι he)
    obtain ⟨a',k',r',har',ha',hk',hr',he'⟩ := adjust.matching he har hx hy hr
    obtain ⟨D',hD',ht⟩ := hkids ⟨z,hz⟩ p hp b a' k' r' har' ha' hk' hr' F hF
    exact ⟨D',mem_biUnion.mpr ⟨⟨z,hz⟩,mem_univ _,hD'⟩,by rw [← he']; exact ht⟩

end Chowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.Central
/-! # Passing through a central quotient

The only averaging property used for the global comparison is that a
single constant translate dominates the averaged test along a fixed
global trajectory. The chosen translate may depend on that trajectory.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length)

universe u
variable {G J J' : Type*} {X Y : Type u}
  [Group G] [Group J] [Group J']
  {N Q K p M : ℕ} {g : G} {L : Action G} {b : Fin p} {ε : ℝ}

namespace Orbit

variable {D : Orbit G J X} {D' : Orbit G J' Y}

structure Central (D : Orbit G J X) (D' : Orbit G J' Y) (M : ℕ) where
  map : J →* J'
  onto : Function.Surjective map
  proj : ∀ h, D'.π (map h) = D.π h
  q : X → Y
  agrees : ∀ h n, D'.read (map h) n = q (D.read h n)
  metric : QuotientMetric M D.d D'.d q

theorem Central.transfer (c : Central D D' M) (hk : Q * (M+1) ≤ K)
    (F A : ℕ → X → ℂ) (hA : Allowed N Q D.d A)
    (invariant : ∀ n < N, ∀ x y, c.q x = c.q y → A n x = A n y)
    (translate : ∀ u, D.π u = g → ∃ v, D.π v = g ∧ overall N A (D.read u) ≤ overall N F (D.read v))
    (h : J) (hh : D.π h = L p b g)
    (hgap : along N b F (D.read h) ≤ along N b A (D.read h) + ε) :
    (D.problem L g N Q).Transfer (D'.problem L g N K) N b F (D.read h) ε := by
  classical
  have hq : Function.Surjective c.q := by
    intro x
    obtain ⟨a,_,ha,_,_⟩ := c.metric x x 1 zero_lt_one
    exact ⟨a,ha⟩
  let G' := fun n y => A n (Function.surjInv hq y)
  have he : ∀ n < N, ∀ x, G' n (c.q x) = A n x :=
    fun n hn x => invariant n hn _ _ (Function.surjInv_eq hq _)
  have hag (n : ℕ) (hn : n < N) (u : J) (i : ℕ) :
      G' n (D'.read (c.map u) i) = A n (D.read u i) := by
    rw [c.agrees]
    exact he n hn _
  refine ⟨G',quotient c.q G' hA he c.metric D'.nonneg hk,
    D'.read (c.map h),⟨c.map h,(c.proj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro a ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := c.onto u'
    obtain ⟨v,hv,hle⟩ := translate u ((c.proj u).symm.trans hu')
    refine (le_of_eq ?_).trans (hle.trans (ha (D.read v) ⟨v,hv,rfl⟩))
    exact expect_congr rfl fun n hn => congrArg Complex.re (hag n (mem_range.mp hn) u n)

end Orbit
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Lattices
/-! # From adjusted factorizations to a finite list of lattice children

A lattice index is the only discrete datum still needed after fixing
the subgroup and global pair. The pullback, the smooth extension and
the cosets of the periodic extension may all vary from row to row.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift.Orbit

open Transport (Action Bound rem)
open Law (primes)
open Minimax (length)

universe u
variable {G J K : Type*} {X Y : Type u} [Group G] [Group J] [Group K]
  {N Q Q' P W : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {ι : K →* J} {C : Problem.{u} → Prop}
  {new : Bound J} {p : ℕ} {b : Fin p} {z : G × G}

namespace Affine

/-- Compatibility of the subgroup's progression substitution. Forming
the row map on its trajectories must be surjective, which is where
the freedom to choose real polynomial coefficients is used. -/
def Row (s : Affine D L) (ι : K →* J) (B : Orbit G K Y) {p : ℕ} (b : Fin p) : Prop :=
  ∀ k : K, ∃ u : K, s.line b (ι u) = ι k ∧ ∀ i, B.read u (b.val+p*i) = B.read k i

/-- The pullback is required only on the global interval. The same
map works for all trajectories of the subgroup. -/
def Pulls (D : Orbit G J X) (ι : K →* J) (B : Orbit G K Y) (N Q Q' : ℕ)
    (a' r' : J) : Prop :=
  ∃ t M : ℕ, 0 < t ∧ Q * t ≤ Q' ∧ Q * (M+1) ≤ Q' ∧
    ∃ φ : ℕ → Y → X, Distortion N t M D.d B.d φ ∧
      ∀ u : K, ∀ n < N, φ n (B.read u n) = D.read (a' * ι u * r') n

theorem transfer {B : Orbit G K Y} {s : Affine D L}
    (proj : ∀ k : K, B.π k = D.π (ι k)) (row : s.Row ι B b)
    (hε : 0 ≤ ε) (a r a' r' : J) (k : K)
    (ha : D.π a' = z.1) (hr : D.π r' = z.2)
    (hk : D.π (ι k) = L p b (rem g z))
    (hl : s.line b a' = a) (hc : ∀ i, D.read (s.line b r') i = D.read r i)
    (pull : Pulls D ι B N Q Q' a' r') (F : ℕ → X → ℂ)
    (hF : LocalSieve.Allowed N Q D.d F) :
    (D.problem L g N Q).Transfer (B.problem L (rem g z) N Q') N b F
      (D.read (a * ι k * r)) ε := by
  obtain ⟨t,M,ht,hqt,hqM,φ,hφ,hg⟩ := pull
  refine change F hF φ ht hφ hqt hqM _ _ k ((proj k).trans hk) ?_ ?_ hε
  · intro i hi
    obtain ⟨u,hu,hu'⟩ := row k
    rw [← hu' i,hg u _ (Minimax.lt_length.mp hi),← s.read_line,map_mul,map_mul,hl,hu]
    exact s.left _ _ _ _ (hc i)
  · intro u hu
    refine ⟨a' * ι u * r',?_,hg u⟩
    rw [map_mul,map_mul,ha,hr,← proj,hu,rem]
    group

/-- A family of lattices of cardinal at most W, specified before
seeing a row. The realization clause only refers to the right-hand
cosets on the row. -/
theorem children {I : Type*} [Fintype I] {Y : I → Type u}
    (s : Affine D L) (hε : 0 ≤ ε) (hW : Fintype.card I ≤ W)
    (B : ∀ i : I, Orbit G K (Y i))
    (proj : ∀ i k, (B i).π k = D.π (ι k))
    (row : ∀ p ∈ primes P, ∀ b : Fin p, ∀ i, s.Row ι (B i) b)
    (ha : ∀ i, C ((B i).problem L (rem g z) N Q'))
    (realize : ∀ p ∈ primes P, ∀ (b : Fin p) (a r : J), new a r →
      D.π a = L p b z.1 → D.π r = L p b z.2 →
      ∃ a' r', D.π a' = z.1 ∧ D.π r' = z.2 ∧ s.line b a' = a ∧
        (∀ j, D.read (s.line b r') j = D.read r j) ∧
        ∃ i, Pulls D ι (B i) N Q Q' a' r') :
    D.Children L g N Q P ι new ε W C z := by
  classical
  let child i := (B i).problem L (rem g z) N Q'
  refine ⟨univ.image child,card_image_le.trans ((card_univ).trans_le hW),?_,?_⟩
  · intro D' hD'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hD'
    exact ha i
  · intro p hp b a k r hn h₁ h₂ h₃ F hF
    obtain ⟨a',r',h₁',h₃',hl,hc,i,hpull⟩ := realize p hp b a r hn h₁ h₃
    exact ⟨child i,mem_image_of_mem child (mem_univ _),
      transfer (proj i) (row p hp b i) hε a r a' r' k h₁' h₃' h₂ hl hc hpull F hF⟩

end Affine
end Chowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.QuotientBranch
/-! # The quotient branch of the local lift induction -/

noncomputable section
noncomputable section
namespace Chowla.LocalLift.Orbit
open OAI.Erdos3.CircleFourier
open Vertical
open Transport (Action)

universe u
variable {G J J' : Type*} {X Y : Type u} [PseudoMetricSpace X]
  [Group G] [Group J] [Group J']
  {N Q K P M T : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {D' : Orbit G J' Y}
  {C : Problem.{u} → Prop}

def averaged (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (A : IsometricCircleAction X) (ε : ℝ) : (D.problem L g N Q).Case :=
  fun _p b F h => along N b F h ≤ along N b (family A F) h + ε

/-- A single child, no prime exceptions, and no requirement on the
chosen translate other than constancy along each global trajectory. -/
theorem Central.branch (c : Central D D' M)
    (hmetric : D.d = dist) (A : IsometricCircleAction X)
    (horbit : ∀ x y, c.q x = c.q y → ∃ t : Angle, A.act t x = y)
    (hact : ∀ t : Angle, ∃ z : J, D.π z = 1 ∧
      ∀ u n, D.read (z*u) n = A.act t (D.read u n))
    (hk : Q * (M+1) ≤ K) (hc : C (D'.problem L g N K)) :
    (D.problem L g N Q).Branch P N ε T 0 1 C (D.averaged L g N Q A ε) := by
  refine Problem.Branch.singleton _ hc ?_
  rintro p hp b F hF - ⟨h,hh,rfl⟩ hgap
  have htest : LocalSieve.Allowed (X := X) N Q dist F := by rw [← hmetric]; exact hF
  refine c.transfer hk F (family A F) (by rw [hmetric]; exact allowed A htest)
    ?_ ?_ h hh hgap
  · intro n hn x y hxy
    obtain ⟨t,rfl⟩ := horbit x y hxy
    exact (avg_invariant A (F n) t x).symm
  · intro u hu
    obtain ⟨t,hle⟩ := overall_translate A htest (D.read u)
    obtain ⟨z,hz,ha⟩ := hact t
    refine ⟨z * u,by rw [map_mul,hz,hu,one_mul],?_⟩
    rw [show D.read (z*u) = fun n => A.act t (D.read u n) from funext (ha u)]
    exact hle

end Chowla.LocalLift.Orbit
end
end

-- Chowla.LocalLift.Target
/-! # The actual projected filtration as a transport target

The range of the projected orbit homomorphism is characterized by
the images of the individual layers. We never replace one of these
images by the intersection with an ambient layer.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (deg)
open Direct (projectOrbit)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}
  (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

def target : Transport.Target B where
  space j := (F.layer j).map π.toLinearMap
  le := by
    rintro j _ ⟨x,hx,rfl⟩
    exact hf j x hx
  mono _ _ h := Submodule.map_mono (F.antitone h)
  bracket := by
    rintro i j _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨⁅x,y⁆,F.lie_mem hx hy,π.map_lie ..⟩

/-- Build a polynomial trajectory with a given coefficient at each
index, provided zero is used off the given finite support. -/
theorem build {V : Type*} [LieRing V] [LieAlgebra ℚ V] {f : NilpotentLieFiltration V s}
    (S : Finset (Unit →₀ ℕ)) (v : (Unit →₀ ℕ) → V)
    (h : ∀ a, v a ∈ f.layer (deg a)) (hs : ∀ a, v a ≠ 0 → a ∈ S) :
    ∃ u : Transport.Orbit f, ∀ a, coefficients u.log a = v a := by
  let x : VectorPolynomial Unit ℚ V := coefficients.symm (Finsupp.onFinset S v hs)
  have he : ∀ a, coefficients x a = v a := by
    intro a
    rw [show coefficients x = _ from coefficients.apply_symm_apply _,Finsupp.onFinset_apply]
  have hx : f.Adapted (fun _ : Unit => 1) x :=
    (f.adapted_iff_coefficients _ _).mpr fun a => by rw [he]; exact h a
  exact ⟨NilpotentLieFiltration.polynomialOrbitOfLog x hx,he⟩

theorem lift_coefficients
    (y : Transport.Orbit B.realification)
    (P : (Unit →₀ ℕ) → (ℝ ⊗[ℚ] L) → Prop) (hP : ∀ a, P a 0)
    (h : ∀ a, ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v) :
    ∃ x, projectOrbit F B π hf x = y ∧ ∀ a, P a (coefficients x.log a) := by
  classical
  have hi (a : Unit →₀ ℕ) : ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v ∧
      (v ≠ 0 → a ∈ (coefficients y.log).support) := by
    by_cases ha : coefficients y.log a = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero _).trans ha.symm,hP a,
        fun hn => (hn rfl).elim⟩
    obtain ⟨v,hv,hv',hh⟩ := h a
    exact ⟨v,hv,hv',hh,fun _ => Finsupp.mem_support_iff.mpr ha⟩
  choose v hv he hp hs using hi
  obtain ⟨x,hx⟩ := build _ v hv hs
  refine ⟨x,?_,fun a => (hx a).symm ▸ hp a⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hf x).log = y.log
  apply coefficients.injective
  ext a
  rw [Direct.projectOrbit_log,coefficients_map,hx]
  exact he a

theorem mem_target (y : Transport.Orbit B.realification) :
    y ∈ (target F B π hf).real.group ↔
      ∀ a, ∃ v ∈ F.realification.layer (deg a),
        realificationLieHom π v = coefficients y.log a := by
  rw [Transport.Target.mem_group]
  apply forall_congr'
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ ↔ _
  rw [realification_map]
  rfl

theorem projection_range :
    (projectOrbit F B π hf).range = (target F B π hf).real.group := by
  ext y
  rw [mem_target]
  constructor
  · rintro ⟨x,rfl⟩ a
    refine ⟨coefficients x.log a,
      (F.realification.adapted_iff_coefficients _ _).mp x.adapted a,?_⟩
    rw [Direct.projectOrbit_log,coefficients_map]
    rfl
  · intro h
    obtain ⟨x,hx,_⟩ := lift_coefficients F B π hf y (fun _ _ => True) (fun _ => trivial)
      (fun a => by obtain ⟨u,hu,he⟩ := h a; exact ⟨u,hu,he,trivial⟩)
    exact ⟨x,hx⟩

theorem projection_surjective
    (hs : ∀ j, (F.layer j).map π.toLinearMap = B.layer j) :
    Function.Surjective (projectOrbit F B π hf) := by
  intro y
  change y ∈ (projectOrbit F B π hf).range
  rw [projection_range,Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ
  rw [hs]
  exact (B.realification.adapted_iff_coefficients _ _).mp y.adapted a

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Data
/-! # Geometric bounds for lift comparisons

The target can remain fixed throughout the induction. The source
projection need only preserve filtration layers, as long as the
specified trajectory belongs to the actual projected image.
-/

noncomputable section
noncomputable section
open OAI.Erdos3 Module

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

/-- The dimensions, grids, structure constants and layer bases use
the intrinsic logarithmic complexity convention. A basis adapted to all
layers is unnecessary at the input. -/
structure Data (D : RationalFilteredNilmanifold L s d)
    (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (k : ℕ) (p : ℝ) : Prop where
  source : D.GeometryComplexityLE p
  target : B.GeometryComplexityLE p
  height : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis j)) i) ≤ p
  layers : ∀ j x, x ∈ D.filtration.layer j → π x ∈ B.filtration.layer j
  kernel : finrank ℚ (LinearMap.ker π.toLinearMap) ≤ k

theorem Data.mono {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
    {π : L →ₗ⁅ℚ⁆ M} (h : Data D B π k p) {k' : ℕ} {p' : ℝ}
    (hk : k ≤ k') (hp : p ≤ p') : Data D B π k' p' :=
  ⟨h.source.mono _ hp,h.target.mono _ hp,fun i j => (h.height i j).trans hp,
    h.layers,h.kernel.trans hk⟩

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Native
/-! # The intrinsic orbit problem and target comparison -/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

namespace Data

def orbit (h : Data D B π k p) :
    Orbit (Transport.Orbit B.filtration.realification)
      (Transport.Orbit D.filtration.realification) D.Space :=
  letI := D.metricSpace
  { π := Direct.projectOrbit D.filtration B.filtration π h.layers
    read := fun g n => OrbitNet.point D.filtration.realification D.realLattice g n
    d := dist
    nonneg := fun _ _ => dist_nonneg }

end Data

/-- Bounds are in the intrinsic logarithmic scale. C is independent of
the ambient dimension, the trajectory and the test. -/
def Comparison (s k C : ℕ) : Prop :=
  ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (B : RationalFilteredNilmanifold M s e) (π : L →ₗ⁅ℚ⁆ M)
      (p : ℝ), 2 ≤ p → ∀ (A : Data D B π k p) (P H₀ H Q : ℕ) (T : ℝ),
    H₀^2 ≤ P → H₀ ≤ H → 1 ≤ Q → 1 ≤ T → (Q:ℝ) ≤ Real.exp p → T ≤ Real.exp p →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P →
      Real.exp ((p+C)^C) ≤ H₀ →
      ∀ g ∈ A.orbit.π.range,
        (A.orbit.problem (Transport.progression B.filtration.realification) g (P*H) Q).Holds
          (Law.primes P) (P*H) (1/T) (1/T)

namespace Data

theorem progression_read (h : Data D B π k p)
    (q : ℕ) (b : Fin q) (g : Transport.Orbit D.filtration.realification) (n : ℕ) :
    h.orbit.read (Transport.progression D.filtration.realification q b g) n =
      h.orbit.read g (b.val+q*n) := by
  simp only [orbit,OrbitNet.point,Transport.progression_eval,Nat.cast_add,Nat.cast_mul]

def affine (h : Data D B π k p) :
    h.orbit.Affine (Transport.progression B.filtration.realification) where
  reindex a c := D.filtration.realification.polynomialOrbitSubstitute
    (Transport.affineSub a c) (Transport.affine_degree a c)
  read a c g n := by
    simp only [orbit,OrbitNet.point]
    congr 1
    apply D.filtration.realification.polynomialOrbitSubstitute_eval
    intro i
    simp [Transport.affineSub,add_comm]
  kernel a c g hg := by
    let l := B.filtration.realification.polynomialOrbitSubstitute
      (Transport.affineSub a c) (Transport.affine_degree a c)
    refine Eq.trans ?_ ((congrArg l hg).trans (map_one _))
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact VectorPolynomial.map_substitute _ _ _
  proj q b g := Direct.projectOrbit_progression _ _ _ h.layers q b g
  left u v w n he := by
    simp only [orbit,OrbitNet.point,map_mul] at he ⊢
    exact congrArg (fun x : D.Space => D.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) u • x) he

end Data
end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Line
/-! # The central line and the two strict decreases in kernel dimension -/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def centralIdeal (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) : LieIdeal ℚ L :=
  { Submodule.span ℚ {v} with
    lie_mem := by
      intro x y hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul,← lie_skew,hv,neg_zero,smul_zero]
      exact Submodule.zero_mem _ }

theorem central_mem (v : L) (hv : ∀ w : L, ⁅v,w⁆ = 0) :
    v ∈ centralIdeal v hv := Submodule.subset_span (Set.mem_singleton _)

theorem central_vanish {v : L} (hv : ∀ w : L, ⁅v,w⁆ = 0)
    (hp : π v = 0) : ∀ x ∈ centralIdeal v hv, π x = 0 := by
  intro x hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℚ {v} from hx)
  rw [map_smul,hp,smul_zero]

theorem Data.central (h : Data D B π k p) (hp : 0 ≤ p)
    (hne : ¬ Function.Injective π) :
    ∃ z ≠ (0:L), π z = 0 ∧ (∀ y : L, ⁅z,y⁆ = 0) ∧
      ∀ i, rationalLogHeight (D.basis.repr z i) ≤ ((p+1)^2 + 2)^7 := by
  classical
  have hker : ∃ x ≠ (0:L), π x = 0 := by
    contrapose! hne
    intro a b hab
    by_contra hn
    exact hne (a-b) (sub_ne_zero.mpr hn) (by rw [map_sub,hab,sub_self])
  obtain ⟨r,hr,z,hz,hzπ,hc,hh⟩ :=
    bounded_central_in_kernel D.basis B.basis π D.filtration hker (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (h.height i j))
      (fun i j k => rationalHeightLE_ceil_exp (h.source.2.2.1 i j k))
  have hrp : (r:ℝ) ≤ (p+1)^2 := by
    calc
      _ ≤ (e:ℝ)+d*d := by exact_mod_cast hr
      _ ≤ p+p*p := add_le_add h.target.1
        (mul_le_mul h.source.1 h.source.1 (Nat.cast_nonneg _) hp)
      _ ≤ _ := by nlinarith
  have hc' : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p+1)^2) :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨z,hz,hzπ,hc,fun i => rationalLogHeight_le_of_height (hh i)
    (rationalKernelHeight_le_budget _ _ (sq_nonneg _) hrp hc')⟩

theorem Data.quotient_drop (h : Data D B π (k+1) p)
    (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0) {v : L} (hv : v ∈ I) (hne : v ≠ 0) :
    finrank ℚ (LinearMap.ker (lieQuotientDescend I π hI).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let φ := lieQuotientDescend I π hI
  have hq : LinearMap.range φ.toLinearMap = LinearMap.range π.toLinearMap := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨u,rfl⟩ := lieQuotientMap_surjective I u
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨lieQuotientMap I u,rfl⟩
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero,Ne,Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := hv
    rw [he] at hm
    exact hne (by simpa using hm)
  have hr := φ.toLinearMap.finrank_range_add_finrank_ker
  rw [hq] at hr
  have hq' : finrank ℚ (L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ L :=
    I.toSubmodule.finrank_quotient_add_finrank
  change finrank ℚ (LinearMap.ker φ.toLinearMap) ≤ k
  have hh := π.toLinearMap.finrank_range_add_finrank_ker
  have hb := h.kernel
  omega

theorem Data.restrict_drop (h : Data D B π (k+1) p)
    (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0) :
    finrank ℚ (LinearMap.ker (π.comp K.incl).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let S : Submodule ℚ K.toSubmodule := LinearMap.ker (π.comp K.incl).toLinearMap
  have hlt : S.map K.toSubmodule.subtype < LinearMap.ker π.toLinearMap := by
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · rintro x ⟨u,hu,rfl⟩
      exact hu
    · intro he
      obtain ⟨u,_,hu⟩ := he (show v ∈ LinearMap.ker π.toLinearMap from hπ)
      exact hv (hu ▸ u.property)
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  rw [Submodule.finrank_map_subtype_eq] at hlt'
  exact Nat.le_of_lt_succ (hlt'.trans_le h.kernel)

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Split
/-! # An excess local average forces a proper subgroup

The selected test is a single vertical character on a subprogression.
The subgroup criterion applies at the ambient scale H even though
the exact length of the sampled line can differ from H.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

namespace Chowla.LocalLift
open Law (primes mem_primes)
open Minimax (length lt_length)
open Vertical

variable {P H p Q : ℕ} {b : Fin p}

theorem line_lengths (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p) :
    p ≤ P*H ∧ H ≤ 4 * length (P*H) b ∧ length (P*H) b ≤ H := by
  obtain ⟨⟨h,h'⟩,_⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hpn : p ≤ P*H := h'.le.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  have hl : 1 ≤ length (P*H) b := Minimax.length_pos hpn b
  refine ⟨hpn,?_,not_lt.mp (fun hlt =>
    (Nat.mul_le_mul_right H h).not_gt (lt_of_le_of_lt (Nat.le_add_left _ _) (lt_length.mp hlt)))⟩
  let m := length (P*H) b
  have he : P*H ≤ b.val+p*m := not_lt.mp (fun h => (lt_length.mpr h).false)
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ ≤ b.val+p*m := he
    _ ≤ p*(1+m) := by rw [mul_add,mul_one]; exact Nat.add_le_add_right b.isLt.le _
    _ ≤ (2*P)*(2*m) := Nat.mul_le_mul h'.le (by omega)
    _ = _ := by change 2*P*(2*m) = P*(4*m); ring

private theorem nontrivial_angle {k : ℤ} (hk : k ≠ 0) :
    ∃ r : ℝ, character (k • (r : Angle)) ≠ 1 := by
  refine ⟨1 / 2 / k,?_⟩
  rw [half_turn hk]
  norm_num

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d}

theorem avoid_line (v : L) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    {K : LieSubalgebra ℚ L} {T : D.Niltest StepDrop.wt} (h : StepDrop.Avoids D T K)
    {k : ℤ} (hk : k ≠ 0)
    (hf : let := D.metricSpace; ∀ (t : Angle) y, T.observable ((Central.action D v hz).act t y) =
      character (k • t) * T.observable y) : v ∉ K := by
  let := D.metricSpace
  intro hmem
  obtain ⟨r,hr⟩ := nontrivial_angle hk
  let z : D.RealGroup := realBCHLine (Central.direction D v) r
  have hm : z.coord ∈ realificationLieSubalgebra K := by
    change r • Central.direction D v ∈ realificationLieSubalgebra K
    rw [Central.direction_eq]
    exact (realificationLieSubalgebra K).smul_mem _ ((realificationLieSubalgebra K).smul_mem _
      ((rational_inclusion_mem_realificationLieSubalgebra_iff K v).mpr hmem))
  refine hr (h z hm (realBCHLine_commute _ (Central.direction_central D v hz) r) _ ?_)
  intro x
  have hact := hf (r:Angle) x
  rw [Central.action_coe] at hact
  exact hact

/-- Logarithmic size for a vertical test and its subprogression. -/
def verticalSize (u : ℝ) := 43*(u^2+3*u)

private theorem line_exp {r : ℝ} (hr : 2 ≤ r) (hH : 2 ≤ H) (hp : p ∈ primes P)
    (b : Fin p) :
    Real.exp (-(43*r))*H ≤ Real.exp (-(41*r))*length (P*H) b := by
  obtain ⟨_,hl,_⟩ := line_lengths hH hp b
  have hf : (4:ℝ) ≤ Real.exp (2*r) := by linarith [Real.add_one_le_exp (2*r)]
  have hc : Real.exp (-(43*r))*4 ≤ Real.exp (-(41*r)) := by
    refine (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (-(43*r)) * (4 * (length (P*H) b:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Real.exp_pos _).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

set_option maxHeartbeats 1000000 in
theorem split {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (D : RationalFilteredNilmanifold L s d)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v,y⁆ = 0)
    {u T : ℝ} (hu : 2 ≤ u) (hD : D.GeometryComplexityLE u)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q:ℝ) ≤ Real.exp u) (hT : 1 ≤ T) (ht : T ≤ Real.exp u)
    (hroom : Real.exp ((verticalSize u+C)^C) ≤ H)
    (hH : 2 ≤ H) (hp : p ∈ primes P) (b : Fin p)
    (g : Transport.Orbit D.filtration.realification)
    (F : ℕ → D.Space → ℂ) :
    let := D.metricSpace
    let h : ℕ → D.Space := fun i =>
      OrbitNet.point D.filtration.realification D.realLattice g i
    LocalSieve.Allowed (P*H) Q dist F →
    along (P*H) b (family (Central.action D v hz) F) h + 1 / (2*T)
      < along (P*H) b F h →
    ∃ K : LieSubalgebra ℚ L, StepDrop.Small D K ((verticalSize u+C)^C) ∧ v ∉ K ∧
      StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates StepDrop.wt g)
        K H ((verticalSize u+C)^C) := by
  intro _ h hF hgap
  let r := u^2 + 3*u
  have hr : 2 ≤ r := by unfold r; nlinarith
  have hru : u+1 ≤ r := by unfold r; nlinarith
  have hur : u ≤ r := by linarith
  have hq : (Q:ℝ) ≤ Real.exp r := hQ.trans (Real.exp_le_exp.mpr hur)
  have hbig : (2:ℝ)*Real.exp u ≤ Real.exp r := by
    refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2:ℝ) ≤ Real.exp 1) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp : Real.exp (-r) ≤ 1/(2*T) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by linarith) ((by linarith : 2*T ≤ 2*Real.exp u).trans hbig)
  obtain ⟨hpn,_,hlen⟩ := line_lengths hH hp b
  obtain ⟨a,M,q,m,f,hM,hq₀,hqQ,hm,hindices,hne,_,hl,hf,hchar,hbias⟩ :=
    extract_exp (Central.action D v hz) (D := ⟨Real.exp r,(Real.exp_pos _).le⟩)
      (Central.displacement D v hz hD hv) (b := b) hpn hF h _ le_rfl hr hq le_rfl
      (hexp.trans (by linarith only [hgap]))
  have hr43 : r ≤ verticalSize u := by change r ≤ 43*r; linarith
  have he : u ≤ verticalSize u := hur.trans hr43
  let U : D.Niltest StepDrop.wt :=
    { orbit := g, observable := f, normBound := 1, lipBound := Q,
      norm_le := hf, lipschitz := hl }
  have hU : U.ComplexityLE (verticalSize u) := by
    refine ⟨hD.mono _ he,?_⟩
    change Real.log (2 + ((1:ℝ≥0):ℝ) + ((Q:ℝ≥0):ℝ)) ≤ _
    simp only [NNReal.coe_one,NNReal.coe_natCast]
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact (by linarith only [Real.add_one_le_exp u,hu,hQ,hbig] :
      2+1+(Q:ℝ) ≤ Real.exp r).trans (Real.exp_le_exp.mpr hr43)
  have hi (i : ℕ) (h : i < M) := (hindices i h).trans_le hlen
  have ha : a ≤ H := by simpa using (hi 0 hM).le
  have hm' : M ≤ H := not_lt.mp (fun h' =>
    ((Nat.le_mul_of_pos_left H hq₀).trans (Nat.le_add_left _ a)).not_gt (hi H h'))
  have hb : StepDrop.Bias D U a q M (verticalSize u) := by
    refine (Real.exp_le_exp.mpr (by change -(43*r) ≤ -(41*r); linarith)).trans ?_
    simpa only [U,h,RationalFilteredNilmanifold.Niltest.eval,OrbitNet.point,Nat.cast_add,
      Nat.cast_mul] using hbias
  have hmax : (H:ℝ) ≤ Real.exp (verticalSize u) * H :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr (by linarith))
  obtain ⟨K,hsize,havoid,hfactor⟩ :=
    crit D w hw U a q M (verticalSize u) H (by linarith) hU hroom
      (by simpa using (Nat.cast_le.mpr ha).trans hmax) hq₀
      ((Nat.cast_le.mpr hqQ).trans (hQ.trans (Real.exp_le_exp.mpr he)))
      ((line_exp hr hH hp b).trans hm) ((Nat.cast_le.mpr hm').trans hmax) hb
  exact ⟨K,hsize,avoid_line v hz havoid hne hchar,hfactor⟩

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.QuotientModel
/-! # A intrinsic quotient by a central line of arbitrary filtration weight

We use the matrix presentation of a rational Lie quotient and push
each layer basis forward separately. No change of the original basis
or of the degree is required.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

private theorem basis_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} {U : Submodule ℚ V} (h : Submodule.span ℚ S = U)
    [FiniteDimensional ℚ V] :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U, ∀ i, (b i : V) ∈ S := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [h] at hex
  obtain ⟨w,hw,hspan,hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan),?_⟩
  intro i
  simpa only [Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.coe_span_apply] using hw i

/-- The quotient convention fixes the degree even when a whole top
layer is killed. -/
def quotientFiltration (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L) :=
  F.quotientLie (t := s) I (by rw [F.terminal]; exact bot_le)

def quotientHeight (p : ℝ) : ℝ := ((p+3)^51+2)^9

theorem quotientHeight_ge (hp : 0 ≤ p) : p ≤ quotientHeight p := by
  have h := le_power_budget (by linarith : 0 ≤ p+1) (by decide : 1 ≤ 51)
  rw [show p+1+2 = p+3 by ring] at h
  exact ((le_add_of_nonneg_right zero_le_one).trans h).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 9))

set_option maxHeartbeats 800000 in
theorem quotient_model (D : RationalFilteredNilmanifold L s d)
    (v : L) (I : LieIdeal ℚ L) (hI : I.toSubmodule = Submodule.span ℚ {v})
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    ∃ n ≤ d, ∃ E : RationalFilteredNilmanifold (L ⧸ I) s n,
      E.filtration = quotientFiltration D.filtration I ∧
      E.lattice = D.lattice.map (NilpotentLieBCHGroup.mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) ∧
      E.GeometryComplexityLE (quotientHeight p) ∧
      ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤
        quotientHeight p := by
  classical
  let q := (p+3)^51
  let H := ⌈Real.exp p⌉₊
  let G := quotientFiltration D.filtration I
  let φ := lieQuotientMap I
  have hp₁ : 0 ≤ p+1 := by positivity
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hpq : p+1 ≤ q := by
    simpa only [show p+1+2 = p+3 by ring,q] using
      le_power_budget hp₁ (by decide : 1 ≤ 51)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p+1 := by
    rw [Fintype.card_fin]; exact hD.1.trans (by linarith)
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit => v)) = I.toSubmodule := by
    rw [hI]; simp
  obtain ⟨t,ht,n,hn,b,D₀,S,hmat,_,hmat',_,hstr⟩ :=
    exists_bounded_lie_quotient_with_structure D.basis I (fun _ : Unit => v) hspan hH
      (fun i _ => rationalHeightLE_ceil_exp (hv i))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have ht' : (t:ℝ) ≤ p+1 := (Nat.cast_le.mpr ht).trans (by simp [hp])
  have hn' := (Nat.cast_le.mpr hn : (n:ℝ) ≤ Fintype.card (Fin d)).trans hd
  have hproj (i j) :
      RationalHeightLE (LinearMap.toMatrix D.basis b φ.toLinearMap i j) (rationalKernelHeight t H) := by
    rw [hmat]; exact hmat' i j
  have hden : (rationalKernelHeight t H : ℝ) ≤ Real.exp q := by
    refine (rationalKernelHeight_le_budget _ _ hp₁ ht' (ceil_exp_le_exp_add_one hp)).trans ?_
    rw [show p+1+2 = p+3 by ring]
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p+3) (by decide : 7 ≤ 51))
  have hφ (i j) : rationalLogHeight (b.repr (φ (D.basis i)) j) ≤ q := by
    have h := hproj j i
    rw [LinearMap.toMatrix_apply] at h
    exact rationalLogHeight_le_of_height h hden
  have hp' : p ≤ q := (le_add_of_nonneg_right zero_le_one).trans hpq
  have hqn : (Fintype.card (Fin n) : ℝ) ≤ q := by rw [Fintype.card_fin]; exact hn'.trans hpq
  obtain ⟨l,hl,hlq,hin,hout⟩ := exists_bchSubgroup_map_grid_exp_bound
    (hM := G.lowerCentralSeries_eq_bot) D.basis b φ (lieQuotientMap_surjective I)
    D.lattice (rationalKernelHeight_pos _ hH) D.grid_pos hproj D.inner_grid D.outer_grid
    hq₀ (hd.trans hpq) hqn hden (hD.2.1.trans (Real.exp_le_exp.mpr hp'))
  have hq : q ≤ quotientHeight p := le_power_budget hq₀ (by decide : 1 ≤ 9)
  have : Module.Finite ℚ (L ⧸ I) := Module.Finite.of_basis b
  have layer (i : Fin (s+1)) :
      ∃ f : Basis (Fin (finrank ℚ (G.layer (i.val+1)))) ℚ (G.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (f j : L ⧸ I) k) ≤ quotientHeight p := by
    let U := D.filtration.layer (i.val+1)
    let m := φ.toLinearMap.comp U.subtype
    have hs : Submodule.span ℚ (m '' Set.range (D.layerBasis i)) = G.layer (i.val+1) := by
      rw [← Submodule.map_span,(D.layerBasis i).span_eq]
      rw [show m = _ from (rfl : m = φ.toLinearMap.comp U.subtype),
        Submodule.map_comp,Submodule.map_top,Submodule.range_subtype]
      rfl
    obtain ⟨f,hf⟩ := basis_of_span hs
    refine ⟨f,fun j k => ?_⟩
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := hf j
    rw [← ha]
    exact (linearMap_coordinate_logHeight D.basis b φ.toLinearMap hq₀ (hd.trans hpq)
      hφ (D.layerBasis i a) (fun l => (hD.2.2.2 i a l).trans hp') k).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ q+2) (by decide : 4 ≤ 9))
  choose f hf using layer
  let E : RationalFilteredNilmanifold (L ⧸ I) s n :=
    ⟨G,b,f,D.lattice.map (NilpotentLieBCHGroup.map φ),l,hl,hin,hout⟩
  refine ⟨n,by simpa using hn,E,rfl,rfl,
    ⟨hn'.trans (hpq.trans hq),hlq,?_,hf⟩,fun i j => (hφ i j).trans hq⟩
  intro i j k
  have hm := rationalLieQuotientStructureHeight_le_exp _ _ _ _ hp₁ hd ht' hn'
    (ceil_exp_le_exp_add_one hp)
  rw [show p+1+2 = p+3 by ring] at hm
  exact (rationalLogHeight_le_of_height (hstr i j k) hm).trans hq

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Changes
/-! # Geometry of the two smaller projections

Both children keep the same ambient target. Their projections need only
preserve the layers. For the quotient we also use surjectivity of the
map from the original source onto the quotient source.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)

variable {L M V : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem intrinsic_t2 (E : RationalFilteredNilmanifold V s n) :
    let := moduleTopology ℝ (ℝ ⊗[ℚ] V)
    T2Space (ℝ ⊗[ℚ] V) := by
  intro _
  let f := (E.basis.baseChange ℝ).equivFun
  exact T2Space.of_injective_continuous f.injective
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)

theorem projection_comp (F : NilpotentLieFiltration L s)
    (A : NilpotentLieFiltration V s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ V) (ψ : V →ₗ⁅ℚ⁆ M)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ A.layer j)
    (hψ : ∀ j, ∀ x ∈ A.layer j, ψ x ∈ G.layer j)
    (hπ : ∀ j, ∀ x ∈ F.layer j, π x ∈ G.layer j)
    (he : ∀ x, ψ (φ x) = π x) :
    (projectOrbit A G ψ hψ).comp (projectOrbit F A φ hφ) = projectOrbit F G π hπ := by
  have h : ψ.toLinearMap.comp φ.toLinearMap = π.toLinearMap := LinearMap.ext he
  ext g : 1
  rw [MonoidHom.comp_apply]
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit A G ψ hψ (projectOrbit F A φ hφ g)).log = (projectOrbit F G π hπ g).log
  apply coefficients.injective
  ext i
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,Direct.projectOrbit_log,
    coefficients_map,coefficients_map,coefficients_map]
  change (ψ.toLinearMap.baseChange ℝ).comp (φ.toLinearMap.baseChange ℝ) (coefficients g.log i) =
    π.toLinearMap.baseChange ℝ (coefficients g.log i)
  rw [← LinearMap.baseChange_comp,h]

theorem restrict_layers (K : LieSubalgebra ℚ L) {E : RationalFilteredNilmanifold K s n}
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K) :
    ∀ j, ∀ x ∈ E.filtration.layer j, K.incl x ∈ D.filtration.layer j := by
  rw [hf]
  exact fun _ _ hx => hx

def changeHeight (p : ℝ) : ℝ := ((p+3)^5+2)^4

theorem changeHeight_ge (hp : 0 ≤ p) : p ≤ changeHeight p := by
  have ha := le_power_budget (by positivity : 0 ≤ p+1) (by decide : 1 ≤ 5)
  rw [show p+1+2=p+3 by ring] at ha
  exact ((le_add_of_nonneg_right zero_le_one).trans ha).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

theorem Data.restrict (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0)
    (E : RationalFilteredNilmanifold K s n)
    (hf : E.filtration = D.filtration.restrictLieSubalgebra K)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ p) :
    Data E B (π.comp K.incl) k ((p+2)^4) := by
  have hp' := le_power_budget hp (by decide : 1 ≤ 4)
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.restrict_drop K hv hπ⟩
  · intro i j
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp
      (by rw [Fintype.card_fin]; exact h.source.1) (fun l t => h.height t l)
      (K.incl (E.basis j)) (he j) i
  · exact fun j x hx => h.layers j _ (restrict_layers K hf j x hx)

theorem quotient_layers (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    ∀ j, ∀ x ∈ D.filtration.layer j, lieQuotientMap I x ∈ E.filtration.layer j := by
  rw [hf]
  exact fun _ x hx => ⟨x,hx,rfl⟩

theorem quotient_surjective (I : LieIdeal ℚ L) {E : RationalFilteredNilmanifold (L ⧸ I) s n}
    (hf : E.filtration = quotientFiltration D.filtration I) :
    Function.Surjective (projectOrbit D.filtration E.filtration (lieQuotientMap I)
      (quotient_layers I hf)) := by
  apply projection_surjective
  intro j
  rw [hf]
  rfl

theorem Data.quotient (h : Data D B π (k+1) p)
    (hp : 0 ≤ p) (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0)
    {v : L} (hv : v ∈ I) (hne : v ≠ 0)
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hE : E.GeometryComplexityLE p)
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p) :
    Data E B (lieQuotientDescend I π hI) k (changeHeight p) := by
  have hp' := changeHeight_ge hp
  refine ⟨hE.mono _ hp',h.target.mono _ hp',?_,?_,h.quotient_drop I hI hv hne⟩
  · obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_section D.basis E.basis
      (lieQuotientMap I).toLinearMap (lieQuotientMap_surjective I) (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (he j i))
    have hb : (rationalSolveHeight (Fintype.card (Fin n)) ⌈Real.exp p⌉₊ : ℝ) ≤
        Real.exp ((p+3)^5) := by
      rw [show p+3=p+1+2 by ring]
      exact rationalSolveHeight_le_budget _ _ (by positivity)
        (by rw [Fintype.card_fin]; exact hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    have hq : p ≤ (p+3)^5 := by
      rw [show p+3=p+1+2 by ring]
      exact (le_add_of_nonneg_right zero_le_one).trans
        (le_power_budget (by positivity) (by decide : 1 ≤ 5))
    intro i j
    have eq : lieQuotientDescend I π hI (E.basis j) = π (σ (E.basis j)) :=
      congrArg (lieQuotientDescend I π hI) (hσ _).symm
    rw [eq]
    exact linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap (hp.trans hq)
      (by rw [Fintype.card_fin]; exact h.source.1.trans hq)
      (fun l t => (h.height t l).trans hq) (σ (E.basis j))
      (fun l => rationalLogHeight_le_of_height (hvals l j) hb) i
  · intro j x hx
    rw [hf] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact h.layers j y hy

end Chowla.LocalLift
end
end

-- Chowla.LocalSieve.Terminal
/-! # The zero-dimensional leaf in the lift induction -/

noncomputable section

noncomputable section
open Chowla.Law Chowla.LocalLift
namespace Chowla.LocalSieve

variable {G J X : Type*} [Group G] [Group J]
  {D : Orbit G J X} {g : G} {A : Transport.Action G}
  {P N Q H H₀ : ℕ} {T C : ℝ}

/-- A preassigned lift of g read on every prime progression is the only
possible local lift when the trajectory projection is injective. -/
theorem Uniform.terminal (h : J) (hh : D.π h = g) (inj : Function.Injective D.π)
    (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i))
    (u : Uniform P N Q T D.d (D.read h)) :
    (D.problem A g N Q).Holds (primes P) N (1/T) (1/T) := by
  rw [one_div]
  exact Orbit.terminal h hh inj B nat res u

theorem terminal_of_code (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hH : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code D.d C (2*(1/(8*(Q : ℝ)*T))))
    (h : J) (hh : D.π h = g) (inj : Function.Injective D.π) (B : Transport.Action J)
    (nat : ∀ (p : primes P) (b : Fin p.val), D.π (B p b h) = A p b g)
    (res : ∀ (p : primes P) (b : Fin p.val) (i : ℕ),
      D.read (B p b h) i = D.read h (b.val+p.val*i)) :
    (D.problem A g (P*H) Q).Holds (primes P) (P*H) (1/T) (1/T) :=
  (uniform_of_code hP h₀ hp hH hQ hT hs c (D.read h)).terminal h hh inj B nat res

end Chowla.LocalSieve
end
end

-- Chowla.Minimax.Track
/-! # Direct products of polynomial orbit groups and their tests

The witness is the uniform mean of one observable on each factor. A sup
distance on the finite product keeps its Lipschitz constant independent of
the number of factors. Taking one extra factor contains the local orbit.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Wave LocalLift

/-- A group of trajectories, a quotient in which they are read, and the
affine restriction maps of the trajectory group. -/
structure Track where
  G : Type
  [group : Group G]
  X : Type
  read : G → ℕ → X
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  L : Transport.Action G
  sample : ∀ (p : ℕ) (b : Fin p) (g : G) (n : ℕ),
    read (L p b g) n = read g (b.val+p*n)

instance instTrackGroup (A : Track) : Group A.G := A.group

namespace Track

variable {m N : ℕ} {K L : ℝ}

def product (A B : Track) : Orbit A.G (A.G × B.G) (A.X × B.X) where
  π := MonoidHom.fst _ _
  read u n := (A.read u.1 n,B.read u.2 n)
  d x y := max (A.d x.1 y.1) (B.d x.2 y.2)
  nonneg _ _ := le_max_of_le_left (A.nonneg _ _)

def bundle (T : Fin m → Track) : Track where
  G := ∀ i, (T i).G
  X := ∀ i, (T i).X
  read g n i := (T i).read (g i) n
  d x y := ⨆ i, (T i).d (x i) (y i)
  nonneg x y := Real.iSup_nonneg fun i => (T i).nonneg (x i) (y i)
  L p b := MonoidHom.pi fun i => ((T i).L p b).comp (Pi.evalMonoidHom (fun i => (T i).G) i)
  sample p b g n := funext fun i => (T i).sample p b (g i) n

theorem coord_le (T : Fin m → Track) (x y : ∀ i, (T i).X) (i : Fin m) :
    (T i).d (x i) (y i) ≤ (bundle T).d x y :=
  le_ciSup (f := fun i => (T i).d (x i) (y i)) (Set.finite_range _).bddAbove i

/-- Evaluation on the base product is a normalized finite sum. -/
def mean (T : Fin m → Track) (φ : ∀ i, (T i).X → ℂ) :
    (∀ i, (T i).X) → ℂ := fun x => cav (uniformLaw _) (fun i => φ i (x i))

theorem regular_mean {T : Fin m → Track} {φ : ∀ i, (T i).X → ℂ}
    (hm : 0 < m) (hK : 0 ≤ K) (hφ : ∀ i, Regular (T i).d K (φ i)) :
    Regular (bundle T).d K (mean T φ) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  constructor
  · intro x
    exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => (hφ i).bound _
  intro x y
  change (∀ i, (T i).X) at x y
  rw [mean, mean, ← cav_sub]
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    ((hφ i).lip (x i) (y i)).trans (mul_le_mul_of_nonneg_left (coord_le T x y i) hK)

theorem regular_phase {A : Track} {φ : A.X → ℂ} (h : Regular A.d K φ)
    {z : ℂ} (hz : ‖z‖ = 1) : Regular A.d K (fun x => z * φ x) := by
  constructor
  · intro x
    rw [norm_mul,hz,one_mul]
    exact h.bound x
  · intro x y
    rw [← mul_sub,norm_mul,hz,one_mul]
    exact h.lip x y

theorem regular_fst {A : Track} (B : Track) {φ : A.X → ℂ} (hK : 0 ≤ K)
    (h : Regular A.d K φ) : Regular (A.product B).d K (fun x => φ x.1) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK)⟩

theorem regular_snd (A : Track) {B : Track} {ψ : B.X → ℂ} (hL : 0 ≤ L)
    (h : Regular B.d L ψ) : Regular (A.product B).d L (fun x => ψ x.2) :=
  ⟨fun _ => h.bound _, fun _ _ =>
    (h.lip _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)⟩

/-- Realization of a finite word along a trajectory. -/
def Realizes (B : Track) (K : ℝ) (x : Block N) : Prop :=
  ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧
    ∀ n < N, φ (B.read g n) = pad x n

theorem realizes_mean {T : Fin m → Track} {f : Fin m → Block N} (hm : 0 < m)
    (hK : 0 ≤ K) (h : ∀ i, (T i).Realizes K (f i)) :
    (bundle T).Realizes K (blend f) := by
  choose g φ hφ he using h
  refine ⟨g, mean T φ, regular_mean hm hK hφ, ?_⟩
  intro n hn
  rw [pad,dite_eq_left hn]
  change cav (uniformLaw _) (fun i => φ i ((T i).read (g i) n)) =
    cav (uniformLaw _) (fun i => f i ⟨n,hn⟩)
  exact cav_congr fun i => by rw [he i n hn,pad,dite_eq_left hn]

/-- Pointwise realization of a witness class, with the choice of space
made separately for each witness. -/
def Tests (allow : Track → Prop) (K : ℝ) (Good : (ℤ → ℂ) → Prop) : Prop :=
  ∀ u, Good u → ∃ B : Track, allow B ∧
    ∃ g : B.G, ∃ φ : B.X → ℂ, Regular B.d K φ ∧ ∀ n, φ (B.read g n) = u n

theorem Tests.rotated {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop}
    (h : Tests allow K Good) {x : Block N}
    (hx : x ∈ rotations {f | ∃ u, Good u ∧ f = fun i : Fin N => u i.val}) :
    ∃ B : Track, allow B ∧ B.Realizes K x := by
  obtain ⟨_,⟨u,hu,rfl⟩,z,hz,rfl⟩ := hx
  obtain ⟨B,hB,g,φ,hφ,he⟩ := h u hu
  refine ⟨B,hB,g,_,regular_phase hφ hz,?_⟩
  intro n hn
  rw [he,pad,dite_eq_left hn]
  rfl

/-- One source family on a fixed model. Varying the polynomial orbit
does not leave the original family of allowed tests. -/
def SourceModel (B : Track) (A : Source) (L : ℝ) (U : Set (ℤ → ℂ)) : Prop :=
  ∀ u ∈ U, ∃ ψ : B.X → ℂ, Regular B.d L ψ ∧
    (∃ t : B.G, ∀ n, ψ (B.read t n) = u n) ∧
    ∀ t : B.G, ∃ y ∈ A.tests, ∀ n, ψ (B.read t n) = y n

/-- The quantitative comparison required of each genuine product
projection. It is independent of all observable choices. -/
def Comparison (A B : Track) (S : Finset ℕ) (N : ℕ) (K L ε δ : ℝ) : Prop :=
  ∀ g : A.G, ∃ Q : ℕ, 3 ≤ Q ∧ K+L ≤ Q ∧
    ((A.product B).problem A.L g N Q).Holds S N ε δ

variable {A : Source} {B R : Track} {S : Finset ℕ} {U : Set (ℤ → ℂ)} {ε δ : ℝ}

theorem joint_of_comparison {g : Block N}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (h : R.Realizes K g)
    (hB : B.SourceModel A L U) (hc : R.Comparison B S N K L ε δ) :
    ∃ D : Problem.{0}, Joint D A S U g ∧ D.Holds S N ε δ := by
  obtain ⟨r,φ,hφ,he⟩ := h
  obtain ⟨Q,hQ,hKL,hcomp⟩ := hc r
  refine ⟨(R.product B).problem R.L r N Q,?_,hcomp⟩
  refine ⟨fun x => φ x.1, ?_⟩
  intro u hu
  obtain ⟨ψ,hψ,⟨t,ht⟩,hy⟩ := hB u hu
  refine ⟨fun x => ψ x.2,?_,?_,?_⟩
  · intro z hz I hI
    exact joint_allowed (R.product B).nonneg (regular_fst B hK hφ)
      (regular_snd R hL hψ) hQ hKL hz hI
  · intro p b
    let l := (R.L p b r,t)
    refine ⟨_,⟨l,rfl,rfl⟩,?_⟩
    intro i hi
    refine ⟨?_,ht i⟩
    change φ (R.read (R.L p b r) i) = _
    rw [R.sample,he _ (lt_length.mp hi)]
  · rintro _ ⟨⟨r',t'⟩,hr,rfl⟩
    change r' = r at hr
    subst r'
    obtain ⟨y,hy',hy''⟩ := hy t'
    exact ⟨y,hy',fun n hn => ⟨he n hn,hy'' n⟩⟩

end Track
end Chowla.Minimax
end
end

-- Chowla.Minimax.Polynomial
/-! # The multiplicative group of polynomial trajectories as a track -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Minimax

variable {V : Type} [LieRing V] [LieAlgebra ℚ V] {s : ℕ}
  (F : NilpotentLieFiltration V s) (Γ : Subgroup F.Group) [M : MetricSpace (F.Group ⧸ Γ)]

def polynomial : Track where
  G := Transport.Orbit F
  X := F.Group ⧸ Γ
  read g n := OrbitNet.point F Γ g n
  d := dist
  nonneg _ _ := dist_nonneg
  L := Transport.progression F
  sample p b g n := by
    unfold OrbitNet.point
    rw [Transport.progression_eval, Nat.cast_add, Nat.cast_mul]

theorem polynomial_eval (p : ℕ) (b : Fin p) (g : Transport.Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) ((polynomial F Γ).L p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem polynomial_log (p : ℕ) (b : Fin p) (g : Transport.Orbit F) :
    ((polynomial F Γ).L p b g : Transport.Orbit F).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

end Chowla.Minimax
end
end

-- Chowla.Minimax.Precision
/-! # Explicit integer tolerances for a product comparison -/

noncomputable section
noncomputable section
open Real

namespace Chowla.Minimax

/-- The period, number of intervals, and Lipschitz bound required of the comparison. -/
def testSize (q L : ℝ) : ℕ := ⌈exp q + L + 3⌉₊

/-- Simultaneous inverse tolerance for a list of M source manifolds. -/
def tolerance (q κ : ℝ) (M : ℕ) : ℕ := ⌈40 * (1+κ) * (M+1) * exp q⌉₊

variable {q κ L : ℝ} {M : ℕ}

theorem testSize_bounds (q : ℝ) (hL : 0 ≤ L) :
    3 ≤ testSize q L ∧ exp q + L ≤ testSize q L ∧ (testSize q L : ℝ) ≤ exp q + L + 4 := by
  have hi : exp q + L + 3 ≤ (testSize q L : ℝ) := Nat.le_ceil _
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ exp q + L + 3)
  unfold testSize at *
  have h₃ : (3:ℝ) ≤ ⌈exp q + L + 3⌉₊ := by linarith only [hi,hL, exp_pos q]
  exact ⟨by exact_mod_cast h₃, by linarith only [hi], by linarith only [hu]⟩

theorem sparseSize_exp (hq : 0 ≤ q) :
    (sparseSize (exp (-q)) : ℝ) ≤ 5 * exp (2*q) := by
  have hs := sparseSize_upper (exp_pos (-q)) (exp_le_one_iff.mpr (by linarith))
  rw [exp_neg, inv_pow, div_inv_eq_mul, ← exp_nat_mul, Nat.cast_ofNat] at hs
  rwa [exp_neg]

theorem tolerance_pos (q : ℝ) (hκ : 0 < κ) (M : ℕ) : 0 < tolerance q κ M :=
  Nat.ceil_pos.mpr (by positivity)

theorem tolerance_error (q : ℝ) (hκ : 0 < κ) (M : ℕ) :
    (1:ℝ) / tolerance q κ M ≤ exp (-q) / 20 ∧
      (1:ℝ) / tolerance q κ M ≤ exp (-q) / (40*κ) / (M+1) := by
  have hT : 0 < (tolerance q κ M:ℝ) := Nat.cast_pos.mpr (tolerance_pos q hκ M)
  have hi : 40 * (1+κ) * (M+1) * exp q ≤ (tolerance q κ M : ℝ) := Nat.le_ceil _
  have hm : 1 ≤ (M:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hκ.le) hm
  have hy := mul_le_mul_of_nonneg_right hx (exp_pos q).le
  have hz := mul_le_mul_of_nonneg_right hm (exp_pos q).le
  rw [exp_neg]
  constructor
  · field_simp
    linarith only [hi,hy,exp_pos q]
  · field_simp
    linarith only [hi,hz,exp_pos q]

theorem tolerance_large (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ (80*((M:ℝ)+1)+1)*exp (3*q) := by
  have hu := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 40 * (1+exp (2*q)) * (M+1) * exp q)
  have hh : exp q ≤ exp (3*q) := exp_le_exp.mpr (by linarith)
  have h₁ : 1 ≤ exp (3*q) := one_le_exp_iff.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ M+1)
  have he : exp (2*q)*exp q = exp (3*q) := by rw [← exp_add]; congr 1; ring
  have he' : (M+1:ℝ)*(exp (2*q)*exp q) = (M+1:ℝ)*exp (3*q) :=
    congrArg (fun z => (M+1:ℝ)*z) he
  unfold tolerance
  linarith only [hu,h₁,hm,he']

/-- It suffices to establish the single inverse tolerance in both slots. -/
theorem comparison_of_uniform {A B : Track} {S : Finset ℕ} {N : ℕ}
    (hκ : 0 < κ) (hL : 0 ≤ L)
    (h : ∀ g : A.G, ((A.product B).problem A.L g N (testSize q L)).Holds S N
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨h₁,h₂,_⟩ := testSize_bounds q hL
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨_,h₁,h₂,(h g).mono he hd⟩

theorem comparison_reduce {A B : Track} {S : Finset ℕ} {N : ℕ} {r : ℝ}
    (hκ : 0 < κ) (hqr : q ≤ r)
    (h : A.Comparison B S N (exp r) L
      (1/(tolerance q κ M:ℝ)) (1/(tolerance q κ M:ℝ))) :
    A.Comparison B S N (exp q) L (exp (-q)/20) (exp (-q)/(40*κ)/(M+1)) := by
  intro g
  obtain ⟨Q,hQ,hKL,hc⟩ := h g
  obtain ⟨he,hd⟩ := tolerance_error q hκ M
  exact ⟨Q,hQ,(add_le_add (exp_le_exp.mpr hqr) le_rfl).trans hKL,hc.mono he hd⟩

theorem tolerance_exp (hq : 0 ≤ q) (M : ℕ) :
    (tolerance q (exp (2*q)) M:ℝ) ≤ exp (80*((M:ℝ)+1)+1 + 3*q) := by
  rw [exp_add]
  exact (tolerance_large hq M).trans
    (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one)
      (add_one_le_exp _)) (exp_pos _).le)

theorem enlarge_size {r : ℝ} {d : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) :
    r ≤ exp ((r + d)^d) := by
  have hh : 1 ≤ r+d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact ((le_add_of_nonneg_right (Nat.cast_nonneg d)).trans
    (le_self_pow₀ hh (by omega))).trans ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _))

end Chowla.Minimax
end
end

-- Chowla.Minimax.Native
/-! # The track of a intrinsic rational filtered nilmanifold -/

noncomputable section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct NNReal

namespace Chowla.Minimax
open Direct

variable {s d : ℕ} (D : Geometry s d)

/-- Trajectories are the original one-variable polynomial orbit group. -/
def track : Track :=
  letI := D.model.metricSpace
  polynomial D.model.filtration.realification D.model.realLattice

theorem track_eval (p : ℕ) (b : Fin p) (g : D.Orbit) (n : ℤ) :
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => n) ((track D).L p b g) =
    D.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      (fun _ => b.val+p*n) g :=
  Transport.progression_eval _ _ _ _

theorem track_log (p : ℕ) (b : Fin p) (g : D.Orbit) :
    ((track D).L p b g : D.Orbit).log =
      weightedDilation (fun _ : Unit => 1) (p:ℚ)
        (translate (fun _ => (b.val:ℚ)) g.log) :=
  Transport.progression_log _ _ _

theorem track_word {q : ℝ} (a : D.Observable q) (g : D.Orbit) (n : ℕ) :
    a.val.observable ((track D).read g n) = Geometry.word a g n := rfl

theorem track_regular {q : ℝ} (a : D.Observable q) :
    Regular (track D).d (Real.exp q) a.val.observable := by
  let := D.model.metricSpace
  have hbound : (a.val.lipBound:ℝ) ≤ Real.exp q := by
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    linarith only [hb, a.val.normBound.coe_nonneg]
  refine ⟨fun x => (a.val.norm_le x).trans (by exact_mod_cast a.property.2),?_⟩
  intro x y
  change D.model.Space at x y
  change ‖a.val.observable x - a.val.observable y‖ ≤ Real.exp q * dist x y
  rw [← dist_eq_norm]
  exact (a.val.lipschitz.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right hbound dist_nonneg)

/-- Only the geometry belongs to the admitted class. No orbit or
observable is fixed by this condition. -/
def admitted (s : ℕ) (q : ℝ) (R : Track) : Prop :=
  ∃ d, ∃ D : Geometry s d, D.model.GeometryComplexityLE q ∧ R = track D

theorem track_tests (s : ℕ) (q : ℝ) :
    Track.Tests (admitted s q) (Real.exp q) (NativeWord s q) := by
  rintro _ ⟨d,D,T,hT,hb,rfl⟩
  let a : D.Observable q := ⟨T,hT,hb⟩
  exact ⟨track D,⟨d,D,hT.1,rfl⟩,T.orbit,T.observable,track_regular D a,fun _ => rfl⟩

end Chowla.Minimax
end
end

-- Chowla.Minimax.Products
/-! # A finite list of source geometries

One product projection per source geometry suffices for the entire
cost-one hull. The zero orbit needs no geometric comparison.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Classical

namespace Chowla.Minimax
open Levels Wave LocalLift

variable {A : Source} {S : Finset ℕ} {N m : ℕ} {T : Set (Block N)} {ε δ : ℝ}

/-- A roster can have no nonzero tests at all. -/
theorem lift_nonzero {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ U i)
    (hε : 0 ≤ ε) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, AtomicLift A.system (pieces (U i)) S N T m ε (d i)) :
    LiftPairing A.system S N T m ε δ := by
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, ((fraction_union _ E).trans (sum_le_sum fun i _ => hE i)).trans hd, ?_⟩
  rintro p b hb a ha _ ⟨v,⟨u,hu,z,hz,I,hI,hv⟩,rfl⟩
  by_cases hzero : u = 0
  · have hz' : 0 ≤ a := by
      simpa only [front, Pi.zero_apply, Entropy.Row.pair, zero_mul, Entropy.Row.cav,
        mul_zero, sum_const_zero, Complex.zero_re] using ha 0 A.system.zero
    have hv' : v = 0 := by funext n; simp [hv,hzero]
    simpa [line,hv'] using add_nonneg hz' hε
  obtain ⟨i,hi⟩ := hcover u hu hzero
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i,mem_univ i,hh⟩)) a ha _
    ⟨u,hi,z,hz,I,hI,fun n => hv n⟩

/-- Finite list of geometries and the source words carried by each one. -/
structure Catalogue (A : Source) where
  ι : Type 1
  [finiteIndex : Fintype ι]
  space : ι → Track
  words : ι → Set (ℤ → ℂ)
  lip : ℝ
  nonneg : 0 ≤ lip
  cover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ words i
  represents : ∀ i, (space i).SourceModel A lip (words i)

instance instCatalogueIndex {A : Source} (C : Catalogue A) : Fintype C.ι := C.finiteIndex

namespace Catalogue

variable (C : Catalogue A)

/-- Split a single exceptional budget among all the original source
spaces. Also meaningful for an empty list. -/
def share (δ : ℝ) : ℝ := δ / (Fintype.card C.ι + 1 : ℝ)

theorem share_pos (hδ : 0 < δ) : 0 < C.share δ := by unfold share; positivity

theorem share_total (hδ : 0 ≤ δ) : ∑ _ : C.ι, C.share δ ≤ δ := by
  rw [sum_const, card_univ, nsmul_eq_mul, share, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hδ]

def ProductEstimates (allow : Track → Prop) (m N : ℕ) (S : Finset ℕ)
    (K ε δ : ℝ) : Prop :=
  ∀ T : Fin m → Track, (∀ i, allow (T i)) → ∀ j,
    (Track.bundle T).Comparison (C.space j) S N K C.lip ε (C.share δ)

theorem lift {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop} {K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : Track.Tests allow K Good) (he : C.ProductEstimates allow m N S K ε δ) :
    LiftPairing A.system S N (tests N Good) m ε δ := by
  refine lift_nonzero C.words C.cover hε (C.share_total hδ) ?_
  intro i
  refine joint_atomic.{0} ?_
  intro f hf
  choose T hT hR using fun j => ht.rotated (hf j)
  exact Track.joint_of_comparison hK C.nonneg (Track.realizes_mean hm hK hR)
    (C.represents i) (he T hT i)

end Catalogue

/-- Allowed geometries of one witness factor. Only the sizes s and q
are used, before the prime band and the particular orbit are specified. -/
abbrev Geometries := ℕ → ℝ → Track → Prop

def Modeled (G : TestFamily) (allow : Geometries) : Prop :=
  ∀ s q, Track.Tests (allow s q) (exp q) (G s q)

namespace Catalogue

open Law
open Ladder (triple)
variable (C : Catalogue A) {G : TestFamily} {allow : Geometries}

theorem sparse_pos {τ : ℝ} (hτ : 0 < τ) : 0 < sparseSize τ := by
  have h := sparseSize_lower hτ
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at h
  norm_num at h

def Budget (allow : Geometries) (s N : ℕ) (S : Finset ℕ) (q κ : ℝ) : Prop :=
  C.ProductEstimates (allow s q) (sparseSize (exp (-q))) N S
    (exp q) (exp (-q)/20) (exp (-q)/(40*κ))

theorem lift_of_budget {q κ : ℝ} {s : ℕ} (hκ : 0 < κ) (h : Modeled G allow)
    (he : C.Budget allow s N S q κ) :
    LiftPairing A.system S N (tests N (G s q)) (sparseSize (exp (-q)))
      (exp (-q)/20) (exp (-q)/(40*κ)) :=
  C.lift (sparse_pos (exp_pos _)) (exp_pos _).le (by positivity)
    (by positivity) (h s q) he

def SmallGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D:ℝ) →
      (↑(2*D):ℝ) ≤ root H → C.Budget allow s (D*H) (primes D) q κ

def LargeGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H:ℝ)^(1/20:ℝ) ≤ log B → log B ≤ (H:ℝ)^(1/10:ℝ) →
      ∀ j : ℕ, (j:ℝ)+4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
        C.Budget allow s (B*(H*B^j)) (primes B) q (exp (2*q))

theorem small_lift (h : Modeled G allow) (hc : C.SmallGeometry allow) :
    SmallLift A.system G := by
  intro s hs q hq κ hκ
  obtain ⟨L,hL⟩ := hc s hs q hq κ hκ
  refine ⟨L,?_⟩
  filter_upwards [hL] with H hh
  exact fun D hd hr => C.lift_of_budget hκ h (hh D hd hr)

theorem large_lift (h : Modeled G allow) (hc : C.LargeGeometry allow) :
    LargeLift A.system G := by
  intro s hs
  obtain ⟨a,ha,hL⟩ := hc s hs
  refine ⟨a,ha,?_⟩
  filter_upwards [hL] with H hh
  exact fun B hb hl hu j hj q hq hq' =>
    C.lift_of_budget (exp_pos _) h (hh B hb hl hu j hj q hq hq')

end Catalogue
end Chowla.Minimax
end
end

-- Chowla.Minimax.Subgroups
/-! # Counting the possible rational subgroups at a dimension drop

Choose one rational spanning list for each possible Lie subalgebra.
The matrix of its coordinates determines the subalgebra, even when
the list is redundant. The excluded vector does not affect the bound.
-/

noncomputable section

noncomputable section
open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Minimax

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

private theorem subgroup_count {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    (Forbidden.formBound (d*d) ⌊exp p⌋₊ : ℝ) ≤ exp ((p+4)^4) := by
  have he : 6 ≤ exp (p+4) := by linarith [add_one_le_exp (p+4)]
  have h₁ := Forbidden.formBound_le (m:=d*d) he
    ((Nat.floor_le (exp_pos p).le).trans (exp_le_exp.mpr (by linarith)))
  rw [← exp_nat_mul] at h₁
  refine h₁.trans (exp_le_exp.mpr ?_)
  push_cast
  calc
    _ = 3*d*d*(p+4) := by ring
    _ ≤ (p+4)*(p+4)*(p+4)*(p+4) := by gcongr <;> linarith
    _ = _ := by ring

theorem subgroups (D : RationalFilteredNilmanifold L s d) (v : L)
    {p : ℝ} (hp : 2 ≤ p) (hd : (d:ℝ) ≤ p) :
    ∃ S : Finset (LieSubalgebra ℚ L), (S.card : ℝ) ≤ exp ((p+4)^4) ∧
      ∀ K, K ∈ S ↔ StepDrop.Small D K p ∧ v ∉ K := by
  let T := {K : LieSubalgebra ℚ L | StepDrop.Small D K p ∧ v ∉ K}
  choose b hb hw using fun K : T => K.property.1
  let f (K : T) := fun z : Fin d × Fin d => D.basis.repr (b K z.1) z.2
  have hf : Function.Injective f := by
    intro K M he
    have hb' : b K = b M := by
      funext i
      apply D.basis.repr.injective
      ext j
      exact congrFun he (i,j)
    apply Subtype.ext
    apply LieSubalgebra.toSubmodule_injective
    rw [← hb K, ← hb M, hb']
  obtain ⟨hfin,hcard⟩ := finite_card_bounded_height_arrays (Set.range f) ⌊exp p⌋₊ (by
    rintro _ ⟨K,rfl⟩ z
    exact (Subdirect.height_floor_exp _ _).mpr (hw K z.1 z.2))
  let e : T ≃ Set.range f := Equiv.ofInjective f hf
  let : Fintype (Set.range f) := hfin.fintype
  let : Finite T := Finite.of_injective e e.injective
  have ht : T.Finite := Set.toFinite _
  refine ⟨ht.toFinset, ?_, fun K => ht.mem_toFinset⟩
  have hcount : T.ncard = (Set.range f).ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr e
  rw [← Set.ncard_eq_toFinset_card T ht,hcount]
  rw [Fintype.card_prod,Fintype.card_fin] at hcard
  exact (Nat.cast_le.mpr hcard).trans (subgroup_count hp hd)

end Chowla.Minimax
end
end
