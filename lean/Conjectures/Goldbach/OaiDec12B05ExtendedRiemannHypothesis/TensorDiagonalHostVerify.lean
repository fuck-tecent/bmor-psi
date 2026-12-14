import Mathlib.Order.Filter.AtTopBot.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostPacket
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal8

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean -/
section

/- # A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor. -/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I

abbrev desc (s : Parts P) := (P s.1).d s.2

abbrev J (s : Parts P) := (A s.1).J (desc P s)

abbrev Choices := ∀ s, J A P s

abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

/- The new tuple from choices. -/
abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)

theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q

theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem arity [SparseGenus] : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)

theorem data_count [SparseGenus] (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(2 * p.bits w * N) := by
  rw [Fintype.card_pi]
  refine (Finset.prod_le_prod (fun i _ => (P i).data_card (p.bits w))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  have h := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans hv)
  rwa [Fintype.sum_sigma] at h

theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)

theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]

theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

include P in
/- Numerical value over an entire fiber. -/
theorem fiber [SparseGenus] (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw hg (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)

theorem bound_next [SparseGenus] (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨-,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)

variable [HasOpenLift]

theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩

variable [SparseGenus]

theorem bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hw ht z ha

theorem budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩

omit h [HasOpenLift] [SparseGenus] in
private theorem sum_near {X : Type} [Fintype X] {f g : X → ℝ}
    {n m k : ℕ} (B : Finset X) (hf : ∀ x, x ∉ B → f x = 0)
    (hg : ∀ x, x ∉ B → g x = 0)
    (hb : ∀ x ∈ B, Near (err n) (f x) (g x))
    (hc : B.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ x, f x) (∑ x, g x) := by
  rw [← Finset.sum_subset (B.subset_univ) (fun x _ => hf x),
    ← Finset.sum_subset (B.subset_univ) (fun x _ => hg x)]
  exact Near.sum_budget hb hc hm

theorem near {P : ℤ → Prop}
    (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw hg ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)

end Step

/- ## The round schedule -/

namespace Params

variable (p : Params)

/- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)

def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)

def dim (r : ℕ) := 1 + 4*r

def terminals (z : ℕ) (s : Scale) := s.N * s.B z

def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)

/- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Depth, buffer (lower bound on charge cap), overhead of certificates
are checked at worst parameter settings. -/
structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  gcongr

theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)

theorem area_mono : Monotone (area m s) := by
  intro x y h
  unfold area
  gcongr

theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  unfold cap
  gcongr

theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega

theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos

theorem quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos)
    (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))

theorem quota_step {r} (hr : r < s.T) :
    p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]

theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by
  simp [quota, terminals]

namespace Plan

variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))

theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)

theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr

theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))

theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)

end Plan

/- ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library. -/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

instance instStageFinite :
    ∀ {p : Params} {m z t : ℕ} {s : Scale} {X : Type} {b : X → ℕ} {S : (x : X) → Slab (b x)} {r : ℕ} (self : p.Stage m z t s S r), Finite self.D :=
  @Stage.finite

namespace Plan

variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch _ (start_width _ _ _)) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)

theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim π.final_width π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

end Plan
/- ## Comparing costs at large scales -/

open Filter

abbrev large : Filter Scale := comap Scale.T atTop

theorem large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ he => he.symm ▸ h)

theorem large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 := by
  filter_upwards [large_T i] with s h
  rw [s.B_one]
  exact h.trans Nat.lt_two_pow_self.le

/- Large-scale cost bound, exponentially many in a power of T. -/
def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)

namespace Cost

variable {d e : ℕ} {x y : Scale → ℕ}

theorem const (x : ℕ) : Cost 1 (fun _ => x) := by
  simpa [Cost, Scale.B_one] using large_B x

theorem B (i : ℕ) : Cost 2 (fun s => s.B i) := by
  filter_upwards [large_T i] with s h
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

private theorem budget (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => max (x s + y s) (x s * y s)) := by
  filter_upwards [hx,hy,large_T 2] with s h₁ h₂ hs
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x s ≤ 2^m := h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y s ≤ 2^m := h₂.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem add (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s + y s) :=
  (budget hx hy).mono fun _ h => (le_max_left ..).trans h

theorem mul (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s * y s) :=
  (budget hx hy).mono fun _ h => (le_max_right ..).trans h

theorem pow_aux (hx : Cost d x) (hy : ∀ᶠ s in large, y s ≤ s.T^e) :
    Cost (d+e) (fun s => x s ^ y s) := by
  filter_upwards [hx,hy] with s h₁ h₂
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₂)

theorem pow (hx : Cost d x) (n : ℕ) : Cost (d+1) (fun s => x s ^ n) :=
  hx.pow_aux (by simpa using large_T n)

theorem powT (hx : Cost d x) : Cost (d+1) (fun s => x s ^ s.T) :=
  hx.pow_aux (by simp)

theorem below (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      ((show 10^3 ≤ horizon by
        unfold horizon
        exact Nat.pow_le_pow_right (by decide) (by decide)).trans s.far_large)))
    s.T_small

theorem close (hx : Cost d x) (h : d ≤ 1000) :
    ∀ᶠ s in large, x s ≤ 2^(s.B 1) :=
  hx.mono fun s h' => h'.trans (Nat.pow_le_pow_right (by decide) (below s h).le)

end Cost
theorem dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s h
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ h)

theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl

theorem width_slack (C Z : ℕ) :
    ∀ᶠ s in large, Z + C * width t s s.T ≤ s.B (t+14) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

theorem initial_slack :
    ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m] with s h
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _
theorem area_cost : Cost 5 (fun s => area m s s.T) :=
  (Cost.const 12).powT.mul (Cost.B m)

theorem cap_cost : Cost 5 (fun s => p.cap t s s.T) :=
  (Cost.const (p.K+2)).powT.mul (Cost.B (t+50))

theorem label_slack (e : ℕ) :
    ∀ᶠ s in large,
      overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have area := area_cost m
  have cap := cap_cost p t
  have one := Cost.const 1
  have two := Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (p.K+1)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  exact (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close (by decide)

theorem depth_slack :
    ∀ᶠ s in large,
      p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (t+13)))
  have y := (Cost.const p.a).powT.mul ((Cost.B z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
theorem plan (e : ℕ) (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s : Scale, T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  suffices h : ∀ᶠ s in large, p.Plan m z t s e by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, large_B w, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hw' hdim hwidth hcap
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · intro u hu
    exact hw _ (((hw'.trans hb).trans hu).trans (by unfold patchBits; omega))
  · rw [add_comm]
    exact hwidth.trans (s.B_mono (by omega))

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme (12 * 2^(m+1))
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := ⟨2^(m+1), K, M, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T,hT⟩ := p.plan m z t e rfl (exp p.L p.H p.ML (p.ML.trans_le p.LH))
  exact ⟨T, fun s hs _ _ _ => (hT s hs).compress sep⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean -/
section

/- # A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates. -/

section
noncomputable section
private abbrev gradeIndexHostVerify0 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify1 : ℕ :=
    200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify2 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify3 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify4 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000
private abbrev gradeIndexHostVerify5 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify6 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000
private abbrev gradeIndexHostVerify7 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334
private abbrev gradeIndexHostVerify8 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667
private abbrev gradeIndexHostVerify9 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify10 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000
private abbrev gradeIndexHostVerify11 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify12 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify13 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000
private abbrev gradeIndexHostVerify14 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000
private abbrev gradeIndexHostVerify15 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify16 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify17 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostVerify18 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

/- ## Computing the score by a local check with state -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

/- ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

set_option maxRecDepth 10000 in
theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (@Nat.le_trans (s.B (peak - gap / 15) + (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B
          (10 ^ 710) + 1) + 1) + s.B (peak - gap / 30) + 1) + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 5)) (s.B (peak - gap / 40))
          (@BoundCore.R_add s true (s.B (peak - gap / 15) + (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B
          (10 ^ 710) + 1) + 1) + s.B (peak - gap / 30) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 4) 4 1
          (@BoundCore.R_add s true (s.B (peak - gap / 15)) (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B
          (10 ^ 710) + 1) + 1) + s.B (peak - gap / 30) + 1) (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) 1 3
          (@BoundCore.R_trans true (s.B (peak - gap / 15)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify7 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.R_of_eq true (s.B (peak - gap / 15))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify7 0 1)) (@BoundCore.v_B s gradeIndexHostVerify7)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify7 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify7 0 1)
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) rfl))) (@BoundCore.R_add s true (((queueNet s).depth + 1) * (s.B
          (peak - gap / 10) * (s.B (10 ^ 710) + 1) + 1) + s.B (peak - gap / 30)) 1
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 2) 2 1 (@BoundCore.R_add s true (((queueNet s).depth + 1) * (s.B
          (peak - gap / 10) * (s.B (10 ^ 710) + 1) + 1)) (s.B (peak - gap / 30))
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) 1 1 (@BoundCore.R_trans true (((queueNet s).depth + 1) * (s.B
          (peak - gap / 10) * (s.B (10 ^ 710) + 1) + 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify4 0 15))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.R_mul s true ((queueNet s).depth + 1) (s.B
          (peak - gap / 10) * (s.B (10 ^ 710) + 1) + 1) (@BoundCore.G.mk 0 2000000 0 5)
          (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3) (@BoundCore.R_add s true ((queueNet s).depth) 1
          (@BoundCore.G.mk 0 2000000 0 4) 4 1 (@BoundCore.R_trans true ((queueNet s).depth) ((s.L + qh s) ^ 2) (@BoundCore.v s
          (@BoundCore.G.mk 0 2000000 0 4)) (queue_depth s) (@BoundCore.R_pow s true (s.L + qh s) 2
          (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.R_add s true s.L (qh s) (@BoundCore.G.mk 0 1000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))
          (@BoundCore.R_trans true (qh s) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_mul s true (peak - gap / 10) s.T
          (@BoundCore.G.mk 0 0 0 gradeIndexHostVerify2) (@BoundCore.G.mk 0 0 1 1) (@BoundCore.R_of_eq true (peak - gap / 10)
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 gradeIndexHostVerify2)) (@BoundCore.v_lit s gradeIndexHostVerify2))
          (@BoundCore.R_of_eq true s.T (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.v_T s))) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2) (@BoundCore.G.mk 0 1000000 0 1) rfl))))))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 2000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 2000000 0 1) rfl))))
          (@BoundCore.R_add s true (s.B (peak - gap / 10) * (s.B (10 ^ 710) + 1)) 1
          (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 2) 2 1 (@BoundCore.R_mul s true (s.B (peak - gap / 10)) (s.B (10 ^ 710) + 1)
          (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 2)
          (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1))
          (@BoundCore.v_B s gradeIndexHostVerify2)) (@BoundCore.R_add s true (s.B (10 ^ 710)) 1
          (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.v_B s gradeIndexHostVerify0)) (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl)))))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 1) rfl))))) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify4 0 15)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify4 0 15)
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (peak - gap / 30)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.v_B s gradeIndexHostVerify8))) (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) rfl)))))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) (s.B
          (peak - gap / 40)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 5)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify8 0 5)
          (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (peak - gap / 40)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) (@BoundCore.v_B s gradeIndexHostVerify9)))))

set_option maxRecDepth 10000 in
theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    exact (@Nat.le_trans (s.B (10 ^ 9) + (s.L + 1) * (s.B (peak - gap / 40) + 1) + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 6)) (s.B (peak - gap / 50))
        (@BoundCore.R_add s true (s.B (10 ^ 9) + (s.L + 1) * (s.B (peak - gap / 40) + 1)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 5) 5 1 (@BoundCore.R_add s true (s.B (10 ^ 9)) ((s.L + 1) * (s.B
        (peak - gap / 40) + 1)) (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1) 1 4 (@BoundCore.R_trans true (s.B (10 ^ 9))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.v_B s 1000000000)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1) rfl))) (@BoundCore.R_mul s true (s.L + 1) (s.B (peak - gap / 40) + 1)
        (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 2) (@BoundCore.R_add s true s.L 1
        (@BoundCore.G.mk 0 1000000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@BoundCore.R_add s true (s.B (peak - gap / 40)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (peak - gap / 40)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) (@BoundCore.v_B s gradeIndexHostVerify9)) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1) rfl))))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)) (s.B
        (peak - gap / 50)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 6)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify10 0 6)
        (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (peak - gap / 50)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)) (@BoundCore.v_B s gradeIndexHostVerify11)))))

set_option maxRecDepth 10000 in
theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (@Nat.lt_of_le_of_lt (2 * (stateCodec s).len) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 2)) s.n
      (@BoundCore.R_mul s true 2 ((stateCodec s).len) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)
      (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))
      (@BoundCore.R_trans true ((stateCodec s).len) (s.B (peak - gap / 40)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) ((fast_state s 0).len_le) (@BoundCore.R_of_eq true (s.B (peak - gap / 40))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 1)) (@BoundCore.v_B s gradeIndexHostVerify9))))
      (@Nat.lt_of_lt_of_le (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostVerify12 0 1)) s.n (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify9 0 2)
      (@BoundCore.G.mk 0 gradeIndexHostVerify12 0 1) rfl) (@BoundCore.R_of_eq false (s.B peak) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostVerify12 0 1)) (@BoundCore.v_B s gradeIndexHostVerify12))))

set_option maxRecDepth 10000 in
theorem test_pass :
    Test w (siteCodec s).src (s.B (10^1030)) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    exact (@Nat.le_trans (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1 + s.B
        (10 ^ 1020) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 3)) (s.B (10 ^ 1030))
        (@BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1 + s.B
        (10 ^ 1020)) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 2) 2 1 (@BoundCore.R_add s true (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B
        (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1) (s.B (10 ^ 1020))
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1) 1 1 (@BoundCore.R_trans true (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B
        (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 48)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 47) 47 1 (@BoundCore.R_add s true (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) *
        ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1) (s.B
        (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 46) 46 1
        (@BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 45) 45 1
        (@BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) ((sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1)) (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1) 1 44
        (@BoundCore.R_trans true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 3)
        (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify2)) (@BoundCore.R_add s true ((packetCodec s).len * (0 + 0 + 2)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 2) 2 1 (@BoundCore.R_mul s true ((packetCodec s).len) (0 + 0 + 2)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_trans true ((packetCodec s).len) (s.B (10 ^ 710)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) ((fast_packet s w).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 710))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.v_B s gradeIndexHostVerify0)))
        (@BoundCore.R_add s true (0 + 0) 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_add s true 0 0
        (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)))
        (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl))))) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1) rfl))) (@BoundCore.R_mul s true ((sorter (s.L + qh s) (Packet s)).depth)
        (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) (@BoundCore.G.mk 0 2000000 0 4) (@BoundCore.G.mk 0 gradeIndexHostVerify5 0 11)
        (@BoundCore.R_trans true ((sorter (s.L + qh s) (Packet s)).depth) ((s.L + qh s) ^ 2) (@BoundCore.v s
        (@BoundCore.G.mk 0 2000000 0 4)) (sorter_depth (s.L + qh s) (Packet s)) (@BoundCore.R_pow s true (s.L + qh s) 2
        (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.R_add s true s.L (qh s) (@BoundCore.G.mk 0 1000000 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))
        (@BoundCore.R_trans true (qh s) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_mul s true (peak - gap / 10) s.T
        (@BoundCore.G.mk 0 0 0 gradeIndexHostVerify2) (@BoundCore.G.mk 0 0 1 1) (@BoundCore.R_of_eq true (peak - gap / 10)
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 gradeIndexHostVerify2)) (@BoundCore.v_lit s gradeIndexHostVerify2))
        (@BoundCore.R_of_eq true s.T (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.v_T s))) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexHostVerify2) (@BoundCore.G.mk 0 1000000 0 1) rfl))))))
        (@BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify5 0 10) 10 1
        (@BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3) + 2) + 1) (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify1 0 10) (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1)) (@BoundCore.v_B s gradeIndexHostVerify2))
        (@BoundCore.R_add s true ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify1 0 9) 9 1 (@BoundCore.R_mul s true ((packetCodec s).len) (0 + (4 * 0 +
        (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 9) (@BoundCore.R_trans true ((packetCodec s).len) (s.B (10 ^ 710))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) ((fast_packet s w).len_le)
        (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify0))) (@BoundCore.R_add s true (0 + (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1) + 3)) 2 (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 8) 8 1
        (@BoundCore.R_add s true 0 (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0) 0 8 (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0))) (@BoundCore.R_add s true (4 * 0 + (((packetCodec s).len + 3) *
        (0 + 0 + 3) + 1)) 3 (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 7) 7 1
        (@BoundCore.R_add s true (4 * 0) (((packetCodec s).len + 3) * (0 + 0 + 3) + 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0) 0 7 (@BoundCore.R_trans true (4 * 0) (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0)) (@BoundCore.R_mul s true 4 0
        (@BoundCore.G.mk 0 0 0 4) (@BoundCore.G.mk 0 0 0 0) (@BoundCore.R_of_eq true 4 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4))
        (@BoundCore.v_lit s 4)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)))
        (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 0)))
        (@BoundCore.R_add s true (((packetCodec s).len + 3) * (0 + 0 + 3)) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 6) 6 1
        (@BoundCore.R_mul s true ((packetCodec s).len + 3) (0 + 0 + 3) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 2)
        (@BoundCore.G.mk 0 0 0 3) (@BoundCore.R_add s true ((packetCodec s).len) 3
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) 1 1 (@BoundCore.R_trans true ((packetCodec s).len) (s.B (10 ^ 710))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) ((fast_packet s w).len_le)
        (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify0))) (@BoundCore.R_trans true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.R_of_eq true 3 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl)))) (@BoundCore.R_add s true (0 + 0) 3 (@BoundCore.G.mk 0 0 0 0) 0 3
        (@BoundCore.R_add s true 0 0 (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl))))) (@BoundCore.R_trans true 3 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.R_of_eq true 3
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl))))) (@BoundCore.R_trans true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
        (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl)))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify1 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify1 0 1) rfl))))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify5 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify5 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify5 0 1) rfl)))))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1) rfl))))
        (@BoundCore.R_trans true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 3)
        (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify2 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify2)) (@BoundCore.R_add s true ((packetCodec s).len * (0 + 0 + 2)) 1
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 2) 2 1 (@BoundCore.R_mul s true ((packetCodec s).len) (0 + 0 + 2)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_trans true ((packetCodec s).len) (s.B (10 ^ 710)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) ((fast_packet s w).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 710))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.v_B s gradeIndexHostVerify0)))
        (@BoundCore.R_add s true (0 + 0) 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_add s true 0 0
        (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)))
        (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify0 0 1) rfl))))) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify3 0 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 48)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify6 0 48)
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 1020)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1)) (@BoundCore.v_B s gradeIndexHostVerify15))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1) rfl)))) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1)) (s.B (10 ^ 1030)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 1030)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1)) (@BoundCore.v_B s gradeIndexHostVerify16)))))

set_option maxRecDepth 10000 in
theorem digits_sign :
    Digits w (siteCodec s).src (s.B (10^1100)) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by exact (@Nat.le_trans (s.B (10 ^ 1030) + s.B (10 ^ 1020) + 0 + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 3)) (s.B (10 ^ 1100)) (@BoundCore.R_add s true (s.B (10 ^ 1030) + s.B
        (10 ^ 1020) + 0) 1 (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 2) 2 1
        (@BoundCore.R_add s true (s.B (10 ^ 1030) + s.B (10 ^ 1020)) 0 (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 2) 2 0
        (@BoundCore.R_add s true (s.B (10 ^ 1030)) (s.B (10 ^ 1020)) (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 1030)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify16)) (@BoundCore.R_trans true (s.B (10 ^ 1020)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 1020)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.v_B s gradeIndexHostVerify15)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexHostVerify15 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1) rfl))))
        (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
        (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (s.B
        (10 ^ 1100)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify16 0 3)
        (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 1100)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.v_B s gradeIndexHostVerify17)))))

end

/- ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count. -/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dite_eq_right, dite_eq_right]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def hot (s : Scale) : s.Cables := fun _ _ => true

theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, ite_eq_right (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _

set_option maxRecDepth 10000 in
theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      exact (@Nat.le_trans (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) + (0 + (s.B
          (peak - gap / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2)) + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 6)) (s.B (10 ^ 1200))
          (@BoundCore.R_add s true (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) + (0 + (s.B
          (peak - gap / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2))) 1
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 5) 5 1 (@BoundCore.R_add s true (s.cablesCodec.len * (0 + 2) +
          (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (0 + (s.B (peak - gap / 50) + s.B (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2))
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) 1 4 (@BoundCore.R_trans true (s.cablesCodec.len * (0 + 2) +
          (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 3)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.R_add s true (s.cablesCodec.len * (0 + 2)) (s.pinCodec.len *
          (0 + 2) + 0 + 0 + 1) (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 2) 2 1
          (@BoundCore.R_mul s true s.cablesCodec.len (0 + 2) (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 1)
          (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_trans true s.cablesCodec.len (s.L * s.n) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 1)) (Eq.le (Scale.cables_len s)) (@BoundCore.R_mul s true s.L s.n
          (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify12 0 1) (@BoundCore.R_of_eq true (s.B 1000000)
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)) (@BoundCore.R_of_eq true (s.B peak)
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify12 0 1)) (@BoundCore.v_B s gradeIndexHostVerify12))))
          (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))) (@BoundCore.R_trans true (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 7)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 1))
          (@BoundCore.R_add s true (s.pinCodec.len * (0 + 2) + 0 + 0) 1 (@BoundCore.G.mk 0 1000000 0 6) 6 1
          (@BoundCore.R_add s true (s.pinCodec.len * (0 + 2) + 0) 0 (@BoundCore.G.mk 0 1000000 0 6) 6 0
          (@BoundCore.R_add s true (s.pinCodec.len * (0 + 2)) 0 (@BoundCore.G.mk 0 1000000 0 6) 6 0
          (@BoundCore.R_mul s true s.pinCodec.len (0 + 2) (@BoundCore.G.mk 0 1000000 0 3) (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.R_trans true s.pinCodec.len (2 * s.L + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 3)) (Scale.pin_len s) (@BoundCore.R_add s true (2 * s.L) 1
          (@BoundCore.G.mk 0 1000000 0 2) 2 1 (@BoundCore.R_mul s true 2 s.L (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2)) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
          (@BoundCore.v_B s 1000000))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2
          (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))
          (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))))
          (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 0))
          (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s
          (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 1000000 0 0)))) (@BoundCore.R_trans true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 1000000 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 7)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 7)
          (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify13 0 3)
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl))) (@BoundCore.R_add s true 0 (s.B (peak - gap / 50) + s.B
          (10 ^ 1100) + s.invocCodec.len * (0 + 2) + 2) (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 0) 0 4
          (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
          (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 0))) (@BoundCore.R_add s true (s.B (peak - gap / 50) + s.B
          (10 ^ 1100) + s.invocCodec.len * (0 + 2)) 2 (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 3) 3 1
          (@BoundCore.R_add s true (s.B (peak - gap / 50) + s.B (10 ^ 1100)) (s.invocCodec.len * (0 + 2))
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 2) 2 1 (@BoundCore.R_add s true (s.B (peak - gap / 50)) (s.B (10 ^ 1100))
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) 1 1 (@BoundCore.R_trans true (s.B (peak - gap / 50)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1))
          (@BoundCore.R_of_eq true (s.B (peak - gap / 50)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1))
          (@BoundCore.v_B s gradeIndexHostVerify11)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify11 0 1)
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 1100)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.v_B s gradeIndexHostVerify17)))
          (@BoundCore.R_trans true (s.invocCodec.len * (0 + 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 2))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.R_mul s true s.invocCodec.len (0 + 2)
          (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 1) (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.R_trans true s.invocCodec.len (s.B (peak + 10 ^ 9)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 1)) ((s.fast_invocCodec (w := 0)).len_le)
          (@BoundCore.R_of_eq true (s.B (peak + 10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 1))
          (@BoundCore.v_B s gradeIndexHostVerify14))) (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2
          (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))
          (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify14 0 2)
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl)))) (@BoundCore.R_trans true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.R_of_eq true 2
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl)))))) (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 1) rfl)))) (@Nat.le_trans
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 6)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify18 0 1)) (s.B (10 ^ 1200)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostVerify18 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostVerify17 0 6)
          (@BoundCore.G.mk 0 gradeIndexHostVerify18 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 1200)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostVerify18 0 1)) (@BoundCore.v_B s gradeIndexHostVerify18)))))

/- ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

/- Any locally supported wiring is hot or consistently encodes states. -/
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm

private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)

theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end

end
