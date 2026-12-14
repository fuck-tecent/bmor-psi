import Conjectures.Erdos.P943.Part013

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part066Count.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler
section

/-!
# Mahler compactness interface
-/

section
namespace OAI.NumberTheory.Transcendence.Arith

open Matrix

universe u

class MahlerCompact : Prop where
  compact (n : Type u) [DecidableEq n] [Fintype n] (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set (GL n ℝ), IsCompact S ∧ ∀ L : GL n ℝ, |L.val.det| ≤ d →
      (∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ (Int.cast ∘ x)‖) →
      ∃ M : GL n ℤ, L * GeneralLinearGroup.map (Int.castRingHom ℝ) M ∈ S

end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.Arith.Geometry.Count
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

/-  A bound for the number of points with all differences in `B`. -/
def Bound (B : Set V) (r : ℝ) : Prop :=
  ∀ (X : Type u) [Fintype X] (f : X → V), Injective f →
    (∀ x y, f x - f y ∈ B) → Fintype.card X ≤ r

theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop

theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs

variable [Module.IsTorsionFree ℤ V]

theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  -- choose a center-or-zero
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))

theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this

variable {ι : Type*}

private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..

/-  Iterated splitting. Think `q t i` = radius at scale t / i-th successive
minimum. The scales can be logarithmic, etc. -/
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod₀ (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _

end Parity

/-  Independent choice in basis directions. -/
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod₀ (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn

/-! ## Lattice counts -/

namespace GoN

open Metric

variable {E : Type*} [NormedAddCommGroup E]

def points (L : Submodule ℤ E) (r : ℝ) := closedBall (0 : E) r ∩ (L : Set E)

theorem mem_points {L : Submodule ℤ E} {r : ℝ} {x : E} :
    x ∈ points L r ↔ x ∈ L ∧ ‖x‖ ≤ r := by
  simp [points, and_comm]

theorem points_finite [ProperSpace E] (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    (points L r).Finite := finite_inter_discrete L isBounded_closedBall

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem card_le (r : ℝ) :
    (points L r).ncard ≤
      ∏ i ∈ Finset.range (finrank ℝ E), max 1 (2 * ((2 * r) / latticeMin L i)) := by
  have span t : Submodule.span ℤ (points L t) ≤ L :=
    Submodule.span_le.mpr fun _ h => h.2
  have : Module.IsTorsionFree ℤ E := Module.IsTorsionFree.trans ℝ
  rw [← pow_one (∏ _ ∈ _, _)]
  refine (Parity.count _ 1 (points L) (fun t i => t / latticeMin L i) (· / 2)
    (fun t i => by ring) (points_finite L) ?_ ?_ (2*r)).ncard_le (points_finite L r) ?_
  · intro t x hx h
    rw [mem_points] at h ⊢
    rw [← two_smul ℝ, norm_smul, Real.norm_ofNat] at h
    exact ⟨span _ hx, by linarith [h.2]⟩
  · intro t
    have hd : DiscreteTopology (Submodule.span ℤ (points L t)) :=
      (Topology.IsEmbedding.inclusion (t := (L : Set E)) (span t)).discreteTopology
    change (points L t).finrank ℤ ≤ _
    have hf := Finset.filter_congr (fun i hi =>
      show 1 ≤ t / latticeMin L i ↔ minimum ℝ (L : Set E) (‖·‖) i ≤ t from
      one_le_div (latticeMin_pos L (Finset.mem_range.mp hi)))
    rw [← Real.finrank_eq_int_finrank_of_discrete hd, hf,
      (discreteCost_lattice L).range_filter, Finset.card_range, mul_one]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun x hx =>
      mem_lowSpan (mem_points.mp hx).1 (mem_points.mp hx).2)
  · intro x hx y hy
    rw [mem_points] at *
    exact ⟨L.sub_mem hx.1 hy.1, (norm_sub_le ..).trans (by linarith [hx.2, hy.2])⟩

theorem le_card (r : ℝ) (hr : 0 ≤ r) :
    ∏ i ∈ Finset.range (finrank ℝ E), max 1 ((r / (finrank ℝ E + 1)) / latticeMin L i) ≤
      (points L r).ncard := by
  let C := r / (finrank ℝ E + 1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨b, hb, he⟩ := (discreteCost_lattice L).exists_basis rfl
  let u (i : Fin (finrank ℝ E)) : Finset ℝ :=
    (Finset.range (⌊C / latticeMin L i⌋₊ + 1)).image Nat.cast
  have hb_i (i) (a) (ha : a ∈ u i) : a • b i ∈ L ∧ ‖a • b i‖ ≤ C := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    constructor
    · rw [Nat.cast_smul_eq_nsmul]; exact L.toAddSubgroup.nsmul_mem (hb i) j
    have hpos := latticeMin_pos L i.isLt
    rw [norm_smul, Real.norm_natCast, he]
    exact (le_div_iff₀ hpos).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
        (Nat.floor_le (div_nonneg hC hpos.le)))
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_card_of_basis (points_finite L r) b (fun _ => by positivity) u ?_ ?_
  · intro i
    unfold u
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
      Nat.cast_add, Nat.cast_one]
    exact max_le (by simp) (Nat.lt_floor_add_one _).le
  intro a ha
  refine mem_points.mpr ⟨L.sum_mem (fun i _ => (hb_i i _ (ha i)).1), ?_⟩
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_sum (fun i _ => (hb_i i _ (ha i)).2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC).trans
    (mul_div_cancel₀ _ (by positivity)).le

/-  Power with base the dimension plus two, for constants in this file. -/
def k (n m : ℕ) : ℝ := ((n : ℝ) + 2) ^ m

lemma k_one (n) : k n 1 = n + (2:ℝ) := pow_one _

lemma k_le (n) : Monotone (k n) := fun _ _ h => pow_le_pow_right₀ (by linarith) h

lemma one_le_k (n m) : 1 ≤ k n m := one_le_pow₀ (by linarith)

lemma k_pos (n m) : 0 < k n m := one_pos.trans_le (one_le_k ..)

lemma k_mul (n a b) : k n a * k n b = k n (a+b) := (pow_add ..).symm

lemma k_pow (n a b) : k n a ^ b = k n (a*b) := (pow_mul ..).symm

lemma two_le_k (n) : 2 ≤ k n 1 := by rw [k_one]; simp

lemma nat_le_k (n) : n ≤ k n 1 := by rw [k_one]; simp

lemma k_le_error (n m) (h : m ≤ (n+2)^3) : k n m ≤ gonError n := k_le n h

def profile (r : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (finrank ℝ E), max 1 (r / latticeMin L i)

omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_nonneg (r) : 0 ≤ profile L r := Finset.prod_nonneg (fun _ _ => by positivity)

omit [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
lemma profile_scale {c a : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (r : ℝ) :
    profile L (c*r) ≤ a^(finrank ℝ E) * profile L r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) ha _) (profile_nonneg L r))
  unfold profile
  nth_rw 2 [← Finset.card_range (finrank ℝ E)]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
  rw [mul_div_assoc]
  exact max_le (one_le_mul_of_one_le_of_one_le hc (le_max_left ..))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by linarith))

theorem card_le_profile (r : ℝ) :
    (points L r).ncard ≤ k (finrank ℝ E) (2 * finrank ℝ E) * profile L r := by
  rw [← k_pow]
  refine (card_le L r).trans (le_trans ?_ (profile_scale L (c := 4) (by norm_num) ?_ r))
  · simp_rw [← mul_div_assoc, ← mul_assoc, show (2:ℝ) * 2 = 4 by norm_num]; exact le_rfl
  · rw [show 4 = (2:ℝ)^2 by norm_num]; unfold k; gcongr; simp

theorem profile_le_card (r : ℝ) (hr : 0 ≤ r) :
    profile L r ≤ k (finrank ℝ E) (finrank ℝ E) * (points L r).ncard := by
  have h := profile_scale L (c := finrank ℝ E + 1) (a := finrank ℝ E + 2)
    (by linarith) (by linarith) (r / (finrank ℝ E + 1))
  rw [mul_div_cancel₀ _ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_card L r hr) (by positivity))

theorem count (r : ℝ) (hr : 0 ≤ r) {n} (hn : finrank ℝ E = n) :
    let N := (points L r).ncard
    let P := ∏ i ∈ Finset.range n, max 1 (r / latticeMin L i)
    P ≤ gonError n * N ∧ (N : ℝ) ≤ gonError n * P := by
  subst n
  exact ⟨(profile_le_card L r hr).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (Nat.cast_nonneg _)),
    (card_le_profile L r).trans (mul_le_mul_of_nonneg_right
      (k_le_error _ _ (by ring_nf; omega)) (profile_nonneg ..))⟩

/-! ## Short basis -/

omit [IsZLattice ℝ L] in
private theorem exists_reduced {n : ℕ} (R : Fin n → ℝ)
    (b : Basis (Fin n) ℝ E) (hb : ∀ i, b i ∈ points L (R i)) :
    ∃ a : Basis (Fin n) ℝ E, (∀ i, a i ∈ points L (R i)) ∧
      ∀ i, ∀ x ∈ points L (R i), |a.repr x i| < 1 → a.repr x i = 0 := by
  have hs : {a : Basis (Fin n) ℝ E | ∀ i, a i ∈ points L (R i)}.Finite :=
    (Set.Finite.pi' (fun i => points_finite L (R i))).preimage
      (DFunLike.coe_injective.injOn)
  obtain ⟨a, ha, hm⟩ := Set.exists_min_image _ (fun a : Basis (Fin n) ℝ E => |b.det a|) hs ⟨b, hb⟩
  refine ⟨a, ha, fun i x hx he => ?_⟩
  by_contra hn
  obtain ⟨c, hc⟩ := Gauge.exists_basis_det a
    (show a.det (update (⇑a) i x) ≠ 0 by rwa [Gauge.det_update])
  have h := hm c (fun j => by
    rw [hc]
    rcases eq_or_ne j i with rfl | hji
    · rwa [update_self]
    · rw [update_of_ne hji]; exact ha j)
  rw [← b.det_mul_det a c, abs_mul, hc, Gauge.det_update] at h
  exact h.not_gt (mul_lt_of_lt_one_right (abs_pos.mpr (b.isUnit_det a).ne_zero) he)

theorem lattice_basis_of_small_box {n : ℕ} (hn : finrank ℝ E = n)
    (a : Basis (Fin n) ℝ E) (ha : ∀ i, a i ∈ L)
    (h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, (b i : E) = a i := by
  let z (i) : L := ⟨a i, ha i⟩
  have hs : ⊤ ≤ Submodule.span ℤ (Set.range z) := by
    intro x _
    let m (i) := round (a.repr x i)
    let y := ∑ i, m i • z i
    have ey : (y : E) = ∑ i, (m i : ℝ) • a i := by simp [y, z, Int.cast_smul_eq_zsmul]
    have he : (x : E) - y = 0 := by
      apply h _ (L.sub_mem x.prop y.prop)
      intro i
      rw [map_sub, Finsupp.sub_apply, ey, a.repr_sum_self]
      exact abs_sub_round _
    rw [show x = y from Subtype.ext (sub_eq_zero.mp he)]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  have hi := linearIndependent_of_top_le_span_of_card_le_finrank hs
    (by rw [Fintype.card_fin, ZLattice.rank ℝ, hn])
  exact ⟨Basis.mk hi hs, fun i => by rw [Basis.coe_mk]⟩

theorem short_basis {n} (hn : finrank ℝ E = n) :
    ∃ b : Basis (Fin n) ℤ L, ∀ i, ‖b i‖ ≤ k n n * latticeMin L i := by
  have hi (i : Fin n) : i.val < finrank ℝ E := hn.symm ▸ i.isLt
  let R (i : Fin n) := k n i.val * latticeMin L i
  have hR i : 0 < R i := mul_pos (k_pos ..) (latticeMin_pos L (hi i))
  have hmono (j i : Fin n) (hji : j < i) : k n 1 * R j ≤ R i := by
    unfold R
    rw [← mul_assoc, mul_comm (k n 1), k_mul]
    exact mul_le_mul (k_le n hji)
      ((discreteCost_lattice L).minimum_mono (Fin.le_def.mp hji.le) (hi i))
      (latticeMin_pos L (hi j)).le (k_pos ..).le
  obtain ⟨d, hd, he⟩ := (discreteCost_lattice L).exists_basis hn
  obtain ⟨a, ha, ha'⟩ := exists_reduced L R d (fun i =>
    mem_points.mpr ⟨hd i, (he i).trans_le (le_mul_of_one_le_left
      (latticeMin_pos L (hi i)).le (one_le_k ..))⟩)
  simp_rw [mem_points] at ha
  suffices h : ∀ x ∈ L, (∀ i, |a.repr x i| ≤ 1/2) → x = 0 by
    obtain ⟨b, hb⟩ := lattice_basis_of_small_box L hn a (fun i => (ha i).1) h
    refine ⟨b, fun i => ?_⟩
    rw [← Submodule.norm_coe, hb]
    exact (ha i).2.trans (mul_le_mul_of_nonneg_right (k_le n i.isLt.le)
      (latticeMin_pos L (hi i)).le)
  intro x hx h
  by_contra hne
  obtain ⟨i, himem, himax⟩ := Finset.exists_max_image (a.repr x).support id
    (Finsupp.support_nonempty_iff.mpr (by simpa))
  refine (Finsupp.mem_support_iff.mp himem)
    (ha' i x (mem_points.mpr ⟨hx, ?_⟩) ((h i).trans_lt (by norm_num)))
  rw [← a.sum_repr x]
  refine (norm_sum_le ..).trans ?_
  have hj j : ‖a.repr x j • a j‖ ≤ R j / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (h j) (ha j).2 (norm_nonneg _) (by norm_num)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← add_halves (R i)]
  refine add_le_add (hj i) ((mul_le_mul_iff_right₀ (k_pos n 1)).mp ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (R i / 2) (fun j hj' => ?_)).trans ?_
  · by_cases hz : a.repr x j = 0
    · rw [hz, zero_smul, norm_zero, mul_zero]
      exact (half_pos (hR i)).le
    have hle : j ≤ i := himax j (Finsupp.mem_support_iff.mpr hz)
    refine (mul_le_mul_of_nonneg_left (hj j) (k_pos ..).le).trans ?_
    rw [← mul_div_assoc]
    gcongr
    exact hmono j i (hle.lt_of_ne (Finset.mem_erase.mp hj').1)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (nat_le_k n)) (half_pos (hR i)).le
    exact_mod_cast (Finset.card_erase_le ..).trans_eq (by simp)

/-! ## Volume and count via a short fundamental domain -/

open MeasureTheory Bornology
open scoped Pointwise ENNReal

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
theorem min_nonneg (i) : 0 ≤ latticeMin L i := by
  by_cases h : i < finrank ℝ E
  · exact (latticeMin_pos L h).le
  unfold latticeMin minimum
  rw [Set.eq_empty_of_forall_notMem (s := {t | i < finrank ℝ
    (lowSpan ℝ (L : Set E) (‖·‖) t)}) (fun _ ht => h (lt_of_lt_of_le ht (Submodule.finrank_le _))),
    Real.sInf_empty]

/-  An intentionally loose radius for use with the comparison theorem. -/
def radius (n : ℕ) : ℝ := gonError n * latticeMin L (n-1)

omit [MeasurableSpace E] [BorelSpace E] in
lemma radius_nonneg (n) : 0 ≤ radius L n :=
  mul_nonneg (by linarith [gonError_ge n]) (min_nonneg ..)

omit [μ.IsAddHaarMeasure] in
theorem domain {n} (hn : finrank ℝ E = n) :
    ∃ F, IsAddFundamentalDomain L F μ ∧ F ⊆ closedBall (0 : E) (radius L n) := by
  obtain ⟨b, hb⟩ := short_basis L hn
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨_, ZLattice.isAddFundamentalDomain b μ, fun x hx => ?_⟩
  have hw (i : Fin n) : ‖a.repr x i • a i‖ ≤ k n n * latticeMin L (n-1) := by
    obtain ⟨hl, hu⟩ := (ZSpan.mem_fundamentalDomain a).mp hx i
    rw [norm_smul, Real.norm_of_nonneg hl]
    unfold a; rw [Basis.ofZLatticeBasis_apply, Submodule.norm_coe]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans ((hb i).trans ?_)
    exact mul_le_mul_of_nonneg_left ((discreteCost_lattice L).minimum_mono
      (by omega) (by have := i.isLt; omega)) (k_pos ..).le
  rw [mem_closedBall, dist_zero_right, ← a.sum_repr x]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hw i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, radius]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (nat_le_k n)
    (k_pos n n).le).trans ?_) (min_nonneg ..)
  rw [k_mul]
  exact k_le_error _ _ (by ring_nf; omega)

omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L] in
lemma tsum_points {s : Set E} (hs : IsBounded s) (v : ℝ≥0∞) :
    (∑' x : L, if (x : E) ∈ s then v else 0) = (s ∩ L).ncard * v := by
  let t := {x : L | (x : E) ∈ s}
  have e : Subtype.val '' t = s ∩ L := by ext; simp [t, and_comm]
  have ht : t.Finite := Set.Finite.of_finite_image
    (e.symm ▸ finite_inter_discrete L hs) Subtype.val_injective.injOn
  rw [← e, Set.ncard_image_of_injective _ Subtype.val_injective,
    tsum_eq_sum (s := ht.toFinset)
      (fun x hx => ite_eq_right (fun h : (x:E) ∈ s => hx (ht.mem_toFinset.mpr h)))]
  rw [Set.ncard_eq_toFinset_card t ht, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun x hx => ite_eq_left (ht.mem_toFinset.mp hx))

theorem measure_compare {n} (hn : finrank ℝ E = n)
    {s t : Set E} (ht : IsBounded t)
    (h : ∀ x ∈ s, closedBall x (radius L n) ⊆ t) :
    μ.real s ≤ (t ∩ L).ncard * ZLattice.covolume L μ ∧
    (s ∩ L).ncard * ZLattice.covolume L μ ≤ μ.real t := by
  have : VAddInvariantMeasure L E μ := ⟨fun x u _ => measure_preimage_vadd μ (x:E) u⟩
  obtain ⟨F, hF, hf⟩ := domain L μ hn
  have hdist (x : L) {y : E} (hy : y ∈ x +ᵥ F) : dist y x ≤ radius L n := by
    obtain ⟨z, hz, rfl⟩ := hy
    change dist ((x:E) + z) x ≤ _
    simpa using hf hz
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  constructor
  · have : μ s ≤ (t ∩ L).ncard * μ F := by
      rw [hF.measure_eq_tsum', ← tsum_points L ht]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      · exact (measure_mono Set.inter_subset_right).trans_eq (measure_vadd μ x F)
      next hx =>
        have he : s ∩ (x +ᵥ F) = ∅ := Set.eq_empty_of_forall_notMem (fun y hy =>
          hx (h y hy.1 (mem_closedBall'.mpr (hdist x hy.2))))
        rw [he, measure_empty]
    have hfb := isBounded_closedBall.subset hf
    simpa [measureReal_def] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) hfb.measure_lt_top.ne) this
  · have hs : IsBounded s := ht.subset
      (fun x hx => h x hx (mem_closedBall_self (radius_nonneg ..)))
    have : (s ∩ L).ncard * μ F ≤ μ t := by
      rw [hF.measure_eq_tsum' t, ← tsum_points L hs]
      refine ENNReal.tsum_le_tsum (fun x => ?_)
      split
      next hx =>
        exact (measure_vadd μ x F).symm.trans_le
          (measure_mono (fun y hy => ⟨h x hx (hdist x hy), hy⟩))
      exact zero_le
    simpa [measureReal_def] using ENNReal.toReal_mono ht.measure_lt_top.ne this

/-! ## Covolume and product of minima -/

def prodMin (n : ℕ) := ∏ i ∈ Finset.range n, latticeMin L i

omit [MeasurableSpace E] [BorelSpace E] in
lemma prodMin_pos {n} (hn : finrank ℝ E = n) : 0 < prodMin L n :=
  Finset.prod_pos fun _ hi => latticeMin_pos L (by rw [hn]; exact Finset.mem_range.mp hi)

omit [MeasurableSpace E] [BorelSpace E] in
theorem profile_mul {n} (hn : finrank ℝ E = n) {r : ℝ} (hr : radius L n ≤ r) :
    profile L r * prodMin L n = r^n := by
  subst n
  unfold profile prodMin
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Finset.card_range (finrank ℝ E), ← Finset.prod_const]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hpos := latticeMin_pos L hi
  have hle : latticeMin L i ≤ r :=
    ((discreteCost_lattice L).minimum_mono (j := finrank ℝ E - 1)
      (by omega) (by omega)).trans
        ((le_mul_of_one_le_left (min_nonneg ..) (gonError_ge _)).trans hr)
  rw [max_eq_right ((one_le_div hpos).mpr hle), div_mul_cancel₀ _ hpos.ne']

theorem covol_estimate {n} (hn : finrank ℝ E = n)
    (hμ : ∀ r : ℝ, 0 ≤ r → μ.real (closedBall (0 : E) r) = (2*r)^n) :
    prodMin L n ≤ k n (2*n) * ZLattice.covolume L μ ∧
    ZLattice.covolume L μ ≤ k n (3*n) * prodMin L n := by
  let r := radius L n + 1
  have hr : radius L n < r := lt_add_one _
  have hr0 := (radius_nonneg L n).trans_lt hr
  have h2r : r ≤ 2*r := by linarith
  obtain ⟨h₁, h₂⟩ := measure_compare L μ hn
    (s := closedBall (0:E) r) (t := closedBall (0:E) (2*r)) isBounded_closedBall
    (fun x hx y hy => (dist_triangle y x 0).trans (by
      rw [mem_closedBall] at hx hy; linarith))
  rw [hμ r hr0.le] at h₁
  rw [hμ _ (hr0.le.trans h2r), ← mul_assoc, mul_pow] at h₂
  have hv := ZLattice.covolume_pos L μ
  have hp t : 0 < profile L t := Finset.prod_pos (fun _ _ => by positivity)
  constructor
  · apply (mul_le_mul_iff_right₀ (hp (2*r))).mp
    rw [profile_mul L hn (hr.le.trans h2r), ← mul_assoc, mul_comm _ (k _ _)]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hn ▸ card_le_profile L (2*r)) hv.le)
  · apply (mul_le_mul_iff_right₀ (hp r)).mp
    rw [mul_left_comm (profile _ r) (k n _), profile_mul L hn hr.le]
    have h := profile_le_card L r hr0.le
    rw [hn] at h
    refine (mul_le_mul_of_nonneg_right h hv.le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (k_pos ..).le).trans ?_
    rw [show 3*n = n + 2*n by omega, ← k_mul, ← k_pow, ← mul_assoc]
    have : 2 * 2 ≤ k n 2 := by
      rw [← k_mul n 1 1]
      exact mul_self_le_mul_self zero_le_two (two_le_k n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) this _) (k_pos ..).le) (by positivity)

end GoN

/-! ## Coordinate case -/

open MeasureTheory Fintype

namespace GoN

variable {ι : Type*} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem covol_pi :
    prodMin L (card ι) ≤ k (card ι) (2 * card ι) * ZLattice.covolume L volume ∧
    ZLattice.covolume L volume ≤ k (card ι) (3 * card ι) * prodMin L (card ι) :=
  covol_estimate L volume (Module.finrank_fintype_fun_eq_card ℝ) (fun r hr => by
    rw [measureReal_def, Real.volume_pi_closedBall _ hr,
      ENNReal.toReal_ofReal (by positivity)])

theorem det_le [DecidableEq ι] (x : ι → ι → ℝ) :
    |(Pi.basisFun ℝ ι).det x| ≤ k (card ι) (card ι) * ∏ i, ‖x i‖ := by
  rw [Basis.det_apply, Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (∏ i, ‖x i‖) (fun σ _ => ?_)).trans ?_
  · rw [abs_mul, ← Int.cast_abs, show |(Equiv.Perm.sign σ : ℤ)| = 1 by simp, Int.cast_one,
      one_mul, Finset.abs_prod]
    simp_rw [Basis.toMatrix_apply, Pi.basisFun_repr]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => norm_le_pi_norm (x i) (σ i))
  · rw [nsmul_eq_mul, Finset.card_univ, card_perm]
    gcongr
    refine le_trans (b := (card ι : ℝ) ^ card ι) (by exact_mod_cast Nat.factorial_le_pow _) ?_
    unfold k; gcongr; simp

theorem det_short [DecidableEq ι] (e : ι ≃ Fin (card ι)) (x : ι → ι → ℝ)
    (h : ∀ i, ‖x i‖ ≤ k (card ι) (card ι) * latticeMin L (e i)) :
    |(Pi.basisFun ℝ ι).det x| ≤ gonError (card ι) * ZLattice.covolume L volume := by
  have hm : ∏ i, latticeMin L (e i) = prodMin L (card ι) :=
    (e.prod_comp (fun i => latticeMin L i.val)).trans (Fin.prod_univ_eq_prod_range ..)
  refine (det_le x).trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) (fun i _ => h i)) (k_pos ..).le).trans ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hm,
    k_pow, ← mul_assoc, k_mul]
  refine (mul_le_mul_of_nonneg_left (covol_pi L).1 (k_pos ..).le).trans ?_
  rw [← mul_assoc, k_mul]
  exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
    (ZLattice.covolume_pos L volume).le

theorem covol_mul_det [DecidableEq ι] (b : Basis ι ℤ L) (x : ι → ι → ℝ) :
    ZLattice.covolume L volume * |(b.ofZLatticeBasis ℝ L).det x| =
      |(Pi.basisFun ℝ ι).det x| := by
  rw [ZLattice.covolume_eq_det L b, ← Pi.basisFun_det_apply]
  have e : ((↑) : L → _) ∘ b = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext (fun _ => (Basis.ofZLatticeBasis_apply ..).symm)
  rw [e, ← abs_mul, Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]

theorem basis (e : ι ≃ Fin (card ι)) :
    ∃ b : Basis ι ℤ L, ∀ i,
      ‖b i‖ ≤ gonError (card ι) * latticeMin L (e i) ∧
      ∀ x, latticeMin L (e i) * |(b.ofZLatticeBasis ℝ L).repr x i| ≤
        gonError (card ι) * ‖x‖ := by
  have hn : finrank ℝ (ι → ℝ) = card ι := Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨d, hd⟩ := short_basis L hn
  let b := d.reindex e.symm
  have hb i : ‖b i‖ ≤ k (card ι) (card ι) * latticeMin L (e i) := by
    rw [show b i = d (e i) from Basis.reindex_apply ..]
    exact hd _
  let a := b.ofZLatticeBasis ℝ L
  refine ⟨b, fun i => ⟨(hb i).trans ?_, fun x => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega)) (min_nonneg ..)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' := norm_pos_iff.mpr hx
  let c := latticeMin L (e i) / ‖x‖
  have hc : 0 ≤ c := div_nonneg (min_nonneg ..) hx'.le
  have hj (j) : ‖update (⇑a) i (c • x) j‖ ≤ k (card ι) (card ι) * latticeMin L (e j) := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, norm_smul, Real.norm_of_nonneg hc]
      unfold c
      rw [div_mul_cancel₀ _ hx'.ne']
      exact le_mul_of_one_le_left (min_nonneg ..) (one_le_k ..)
    · unfold a
      rw [update_of_ne h, Basis.ofZLatticeBasis_apply]
      exact hb j
  have h := det_short L e _ hj
  unfold a at h
  rw [← covol_mul_det L b, Gauge.det_update, mul_comm (gonError _),
    mul_le_mul_iff_right₀ (ZLattice.covolume_pos L volume), map_smul, Finsupp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_nonneg hc] at h
  exact (div_le_iff₀ hx').mp (by rwa [mul_div_right_comm])

end GoN

open GoN

theorem GonLaws.assemblyStep : GonLaws where
  count L _ _ r hr := GoN.count L r hr (Module.finrank_fintype_fun_eq_card ℝ)
  basis L _ _ := GoN.basis L
  volume_le_count L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).1
  count_le_volume L _ _ _ _ ht h :=
    (measure_compare L volume (Module.finrank_fintype_fun_eq_card ℝ) ht h).2
  covolume L _ _ :=
    ⟨(covol_pi L).1.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (ZLattice.covolume_pos L volume).le),
     (covol_pi L).2.trans (mul_le_mul_of_nonneg_right (k_le_error _ _ (by ring_nf; omega))
      (prodMin_pos L (Module.finrank_fintype_fun_eq_card ℝ)).le)⟩

/-! ## Mahler compactness -/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
theorem GoN.isCompact_box (B D : ℝ) (hD : 0 < D) :
    IsCompact {g : GL ι ℝ | (∀ i j, |g.val i j| ≤ B) ∧ D ≤ |g.val.det|} := by
  have hc : IsCompact {M : Matrix ι ι ℝ | ∀ i j, |M i j| ≤ B} := by
    have hp : IsCompact {x : ι → ι → ℝ | ∀ i j, |x i j| ≤ B} :=
      isCompact_pi_infinite (fun _ : ι => isCompact_pi_infinite (fun _ : ι =>
        show IsCompact {a : ℝ | |a| ≤ B} by simp only [abs_le]; exact isCompact_Icc))
    exact hp
  have he : Topology.IsEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) :=
    (Units.isOpenEmbedding_val (R := Matrix ι ι ℝ)).isEmbedding
  refine he.isCompact_preimage' (hc.inter_right
    (isClosed_le continuous_const continuous_id.matrix_det.abs)) ?_
  rintro M ⟨-, hm⟩
  exact (M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp (hD.trans_le hm))))

namespace GoN

private theorem exists_lattice (g : GL ι ℝ) :
    ∃ (L : Submodule ℤ (ι → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
        (b : Basis ι ℤ L), ∀ i j, (b j : ι → ℝ) i = g.val i j := by
  let c := fun j i => g.val i j
  obtain ⟨a, ha⟩ := Gauge.exists_basis_det (Pi.basisFun ℝ ι)
    (show (Pi.basisFun ℝ ι).det c ≠ 0 by
      rw [Pi.basisFun_det_apply, show of c = g.val.transpose from rfl, det_transpose]
      exact (g.val.isUnit_iff_isUnit_det.mp g.isUnit).ne_zero)
  exact ⟨_, inferInstance, inferInstance, a.restrictScalars ℤ,
    fun i j => by rw [Basis.restrictScalars_apply, ha]⟩

variable {L : Submodule ℤ (ι → ℝ)} (b : Basis ι ℤ L) (g : GL ι ℝ)
variable (hb : ∀ i j, (b j : ι → ℝ) i = g.val i j)
include hb

private theorem mul_repr (x : L) (i : ι) :
    (∑ j, g.val i j * (b.repr x j : ℝ)) = (x : ι → ℝ) i := by
  have h := congrArg (fun y : L => (y : ι → ℝ) i) (b.sum_repr x)
  simpa [-Basis.sum_repr, hb, mul_comm] using h

private theorem exists_change (c : Basis ι ℤ L) :
    ∃ m : GL ι ℤ, ∀ i j, (c j : ι → ℝ) i =
      (g * GeneralLinearGroup.map (Int.castRingHom ℝ) m).val i j := by
  have hu := b.isUnit_det c
  rw [Basis.det_apply, ← isUnit_iff_isUnit_det] at hu
  refine ⟨hu.unit, fun i j => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [GeneralLinearGroup.map_apply, IsUnit.unit_spec, Basis.toMatrix_apply]
  exact (mul_repr b g hb (c j) i).symm

variable [DiscreteTopology L] [IsZLattice ℝ L]

private theorem covol_gl : ZLattice.covolume L volume = |g.val.det| := by
  rw [ZLattice.covolume_eq_det L b,
    show of (((↑) : L → _) ∘ b) = g.val.transpose from Matrix.ext (fun i j => hb j i),
    det_transpose]

private theorem leMin {δ : ℝ}
    (hx : ∀ x : ι → ℤ, x ≠ 0 → δ ≤ ‖g.val *ᵥ (Int.cast ∘ x)‖)
    (i : ℕ) (hi : i ∈ Finset.range (card ι)) : δ ≤ latticeMin L i := by
  obtain ⟨x, hL, hne, he⟩ := (discreteCost_lattice L).exists_eq (i := i)
    (by rw [Module.finrank_fintype_fun_eq_card]; exact Finset.mem_range.mp hi)
  let z := fun j => b.repr (⟨x, hL⟩ : L) j
  have e : g.val *ᵥ (Int.cast ∘ z) = x :=
    funext (mul_repr b g hb (⟨x, hL⟩ : L))
  have hz : z ≠ 0 := by
    intro h
    have ez : Int.cast (R := ℝ) ∘ z = 0 := by rw [h]; ext; simp
    exact hne (by rw [← e, ez, mulVec_zero])
  exact (show δ ≤ ‖x‖ by rw [← e]; exact hx z hz).trans_eq he

end GoN

theorem MahlerCompact.assemblyStep : MahlerCompact where
  compact ι _ _ d δ hδ := by
    let n := card ι
    let C := k n (2*n)
    have hc := k_pos n (2*n)
    refine ⟨_, isCompact_box (gonError n * (C*d / δ^(n-1))) (δ^n / C)
      (div_pos (pow_pos hδ _) hc), fun g hd hx => ?_⟩
    obtain ⟨L, _, _, b, hb⟩ := exists_lattice g
    have hd' : ZLattice.covolume L volume ≤ d := by rwa [covol_gl b g hb]
    have hprod : prodMin L n ≤ C * d :=
      (covol_pi L).1.trans (mul_le_mul_of_nonneg_left hd' hc.le)
    have hl := leMin b g hb hx
    have hdlo : δ^n ≤ prodMin L n := by
      exact (show δ ^ n = ∏ _ ∈ Finset.range n, δ from by simp).trans_le
        (Finset.prod_le_prod₀ (fun _ _ => hδ.le) hl)
    have hu (i) (hi : i ∈ Finset.range n) : latticeMin L i ≤ C*d / δ^(n-1) := by
      refine (le_div_iff₀ (pow_pos hδ _)).mpr (le_trans ?_ hprod)
      rw [prodMin, ← Finset.mul_prod_erase _ _ hi]
      refine mul_le_mul_of_nonneg_left ?_ (min_nonneg ..)
      rw [show n-1 = ((Finset.range n).erase i).card by rw [Finset.card_erase_of_mem hi,
        Finset.card_range], ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hδ.le)
        (fun j hj => hl j (Finset.mem_erase.mp hj).2)
    let e := Fintype.equivFin ι
    obtain ⟨b', hb'⟩ := GoN.basis L e
    obtain ⟨m, hm⟩ := exists_change b g hb b'
    refine ⟨m, fun i j => ?_, ?_⟩
    · rw [← hm]
      exact (norm_le_pi_norm (b' j : ι → ℝ) i).trans ((hb' j).1.trans
        (mul_le_mul_of_nonneg_left (hu (e j) (Finset.mem_range.mpr (e j).isLt))
          (zero_le_one.trans (gonError_ge n))))
    · rw [← covol_gl b' _ hm]
      exact (div_le_iff₀' hc).mpr (hdlo.trans (covol_pi L).1)

end OAI.NumberTheory.Transcendence.Arith

end
end
end
end

-- From the 4.36.0 mathematical port, Part040Main.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Count.Tilt
section

/-!
# Exponentially tilted lattice points in a box

Put mass proportional to `exp(-energy / R)` on exponent vectors in a box; energy is additive
in these exponents, with a positive energy for each variable occurring in the box. This is a
product of independent truncated geometric distributions. We give two estimates for a
nonnegative linear statistic: its mean is bounded by the natural center given by complete
geometric series (`mean`), and its second moment about that center is bounded by the complete
geometric variance as soon as the box is large enough (`variance`). A direct finite summation
by parts proves both.

For counting problems with an adjustable cap on energy, the tilt is convenient: any real
function of positive tilted sum has positive unweighted sum on some energy sublevel set
(`sublevel`). These lemmas will replace the continuous simplex argument of `wit:count`.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}

lemma exists_slice (s : Finset σ) (f v : σ → ℝ) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hs : 0 < ∑ x ∈ s, v x * f x) :
    ∃ a ∈ s, 0 < ∑ x ∈ s with v a ≤ v x, f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b, hb, hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h : 0 < ∑ x ∈ s, f x
  · exact ⟨b, hb, by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts : t ⊂ s :=
    ⟨filter_subset .., fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos : 0 < ∑ x ∈ t, (v x - v b) * f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul, sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb : v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx, hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a, ha, ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli : s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter, t]; grind
  exact ⟨a, hts.1 ha, by rwa [hsli]⟩

section

def mass (energy : σ → ℝ) (R : ℝ) (x : σ →₀ ℕ) := Real.exp (-(weight energy x / R))

/-  Natural mean occupancy for one variable. -/
def μ (R e : ℝ) := (Real.exp (e / R) - 1)⁻¹

/-  Natural center for the statistic `weight w`. -/
def center (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * w i

/-  Variance in the complete geometric model. -/
def varianceProxy (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * (μ R (energy i) + 1) * w i ^ 2

end

variable {energy w : σ → ℝ} {R : ℝ}

theorem sublevel {box : Finset (σ →₀ ℕ)} {f : (σ →₀ ℕ) → ℝ} (hR : 0 < R)
    (h : 0 < ∑ x ∈ box, mass energy R x * f x) :
    ∃ L, 0 < ∑ x ∈ box with weight energy x ≤ L, f x := by
  obtain ⟨a, -, ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a, by simpa only [mass, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩

lemma μ_pos {e : ℝ} (hR : 0 < R) (he : 0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR

lemma one_add {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e + 1 = μ R e * Real.exp (e / R) := by
  have h : 0 < Real.exp (e / R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'

lemma μ_le {e : ℝ} (hR : 0 < R) (he : 0 < e) : μ R e ≤ R / e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))

lemma le_μ {e : ℝ} (hR : 0 < R) (he : 0 < e) : R / e ≤ μ R e + 1 := by
  have hpos := μ_pos hR he
  rw [← inv_div, inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr : (μ R e + 1) * Real.exp (-(e / R)) = μ R e := by
    rw [one_add hR he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (μ R e + 1) * Real.add_one_le_exp (-(e / R)) + hr

lemma μ_var_le {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e * (μ R e + 1) ≤ 3 * (R / e) ^ 2 := by
  have he' := div_pos he hR
  have h : μ R e ≤ ((e / R) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le + he'.le
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div] at h
  linear_combination h + pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2

lemma mass_step {i : σ} (x : σ →₀ ℕ) (hR : 0 < R) (he : 0 < energy i) :
    mass energy R (x + single i 1) * (μ R (energy i) + 1)
      = mass energy R x * μ R (energy i) := by
  rw [one_add hR he, mul_left_comm, mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add, Finsupp.weight_single, add_div]

variable [DecidableEq σ] {N : σ →₀ ℕ}

/-  Telescope on rows of a box by pairing adjacent points. -/
lemma flux (i : σ) (g : (σ →₀ ℕ) → ℝ)
    (h0 : ∀ x, x i = 0 → g x = 0) (h1 : ∀ x, N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N, g x ≤ ∑ x ∈ Iic N, g (x + single i 1) := by
  calc ∑ x ∈ Iic N, g x
    _ = ∑ x ∈ Iic N with x i ≠ 0, g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).symm
    _ = ∑ x ∈ Iic N with x + single i 1 ≤ N, g (x + single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x + single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx, fun j => ?_⟩
      by_cases h : i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j

/- The summation by parts in coordinate i. With m the model mean in that coordinate, we
write the summand as the difference of the flux g across adjacent edges; at the bottom
it is zero, at the top nonnegative by our boundary condition on the test function f. -/
lemma stein_at {i : σ} (hR : 0 < R) (he : 0 < energy i)
    (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ x, f (x + single i 1) = f x + d)
    (htop : ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * μ R (energy i) * (μ R (energy i) + 1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm : 0 < m := μ_pos hR he
  let g (x : σ →₀ ℕ) := (mass energy R x * (m + 1)) * x i * (f x + d * m)
  have hg : ∑ x ∈ Iic N, (g x - g (x + single i 1)) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    refine flux i g (fun x hx => by simp [g, hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g, m]
  rw [hadd, mass_step x hR he, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  ring

variable {t : Finset σ}
variable (hN : N.support ⊆ t) (hR : 0 < R) (he : ∀ i ∈ t, 0 < energy i) (hw : ∀ i, 0 ≤ w i)
include hN hR he hw

/- Sum over the coordinates, weighted by w; below take f=1 or f equal to the statistic
minus its center. -/
lemma stein (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ i x, f (x + single i 1) = f x + d * w i)
    (htop : ∀ i ∈ t, 0 < w i → ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) * f x - d * varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * w i * μ R (energy i) * (μ R (energy i) + 1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t, w i * I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw : weight w x = ∑ i ∈ t, (x i : ℝ) * w i := by
      simp [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))

theorem mean :
    ∑ x ∈ Iic N, mass energy R x * (weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)

theorem variance (hbox : ∀ i ∈ t, 0 < w i → center t energy w R ≤ N i * w i) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) ^ 2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi : i ∈ t) (hw' : 0 < w i) (x : σ →₀ ℕ) (hx : N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply, sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j : ℝ) * w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul, pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop

end OAI.NumberTheory.ABC.Count.Tilt

end
end

-- OAI.NumberTheory.ABC.Count.Concentration
section

/-!
# Concentration of positive-slot degrees

The positive slots in one Witt vector have weights `p^j` and energies `j*p^j`.
On positive-slot monomials in a pair of independent vectors X and Y, tilt exponentially
as in `Tilt`. For a temperature R, the mean X-weight is at most

  M = ∑ⱼ pʲ / (exp(j pʲ / R) - 1) ≈ R ∑ⱼ 1/j,

with the second moment around M bounded by 3R² ∑ⱼ 1/j², even on a sufficiently large
finite box. Thanks to the two different scales, we can set the mean parameter in each
vector just below half the prescribed total degree D, while keeping the fluctuations
small compared with the gap.

Our output is a single linear inequality between the moments on a suitable *unweighted*
energy sublevel grid. In the count of linear conditions, the two terms will bound,
respectively, unknowns and conditions over each grid point.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)

section

abbrev Slot (s : ℕ) := Fin 2 × Fin s
abbrev Exps (s : ℕ) := Slot s →₀ ℕ

/-  Coordinate bounds for positive-slot monomials. -/
def box (s D : ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s * D

/-  Positive-slot monomials of bounded energy, in the box. -/
def grid (p s D : ℕ) (L : ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L

lemma box_apply {s D : ℕ} (i : Slot s) :
    box s D i = if i.2.val = 0 then 0 else s * D := rfl

/-  Moment estimate to give enough freedom in base exponents, on average. -/
structure Budget (p s D : ℕ) (ε K L M : ℝ) : Prop where
  big : 100 ≤ ε * D
  cutoff : L ≤ s * (D:ℝ)
  slack : (1/2 - ε/8) * D ≤ M
  half : M ≤ D / 2
  gain : 0 < ∑ x ∈ grid p s D L,
    (ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2))

end

/-  Indices of positive slots in one vector. -/
def slots (s : ℕ) := univ.filter fun i : Fin s => 0 < i.val

def both (s : ℕ) : Finset (Slot s) := univ ×ˢ slots s

variable {s p D : ℕ} {ε R K : ℝ}

lemma slot_pos {j : Fin s} (hj : j ∈ slots s) : 0 < (j.val : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2

lemma mem_both {i : Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both, slots]

lemma support_box : (box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both, Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply, he])

lemma wt_one_le (hp : 0 < p) (i : Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)

lemma wt_nonneg (i : Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity

lemma xWt_nonneg (i : Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl

lemma energy_pos (hp : 0 < p) (i : Slot s) (hi : i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))

lemma weight_energy_le (x : Exps s) :
    weight (energy p) x ≤ s * weight (wt p) x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)

def H (s : ℕ) := ∑ j ∈ slots s, (j.val : ℝ)⁻¹

lemma sum_slots (s : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ slots s, f j.val = ∑ j ∈ Ioo 0 s, f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, (mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hj).1⟩
  all_goals intros; rfl

lemma log_le_H (hs : 2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset : Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc, mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), hset] at h
  push_cast at h
  simpa only [H, sum_slots s (fun j => (j:ℝ)⁻¹)] using h

lemma squares_le (s : ℕ) : ∑ j ∈ slots s, ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)

lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s, μ R (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val := by
  simp [center, both, sum_product, xWt, energy, wt]

lemma center_twice :
    center (both s) (energy p) (wt p) R = 2 * center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center, both, sum_product, energy, wt, two_mul]

lemma center_upper (hp : 0 < p) (hR : 0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R * H s := by
  rw [center_X, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]

lemma center_lower (hp : 0 < p) (hR : 0 < R) :
    R * H s ≤ center (both s) (energy p) (xWt p) R + s * (p:ℝ)^(s-1) := by
  rw [center_X, H, mul_sum]
  have hcard : ((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
    _ ≤ (μ R (j.val * (p:ℝ)^j.val) + 1) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))

lemma variance_upper (hp : 0 < p) (hR : 0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6 * R^2 := by
  rw [varianceProxy, both, sum_product, Fin.sum_univ_two]
  simp only [xWt, energy, wt, ite_true, Fin.isValue, one_ne_zero, ite_false,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
  rw [show 6 * R^2 = 3 * R^2 * 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3 * (R / (j.val * (p:ℝ)^j.val))^2 * ((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hw.ne']; ring

/-  Pass from tilted sum on a box to positive sum on a sublevel grid. We further cap the
energy at sD since the terms are nonpositive outside. -/
lemma of_temperature {M : ℝ} (hp : 0 < p) (hs : 2 ≤ s) (hR : 0 < R) (_hε : 0 < ε) (hK : 0 ≤ K)
    (hbig : 100 ≤ ε * D)
    (hM : M = center (both s) (energy p) (xWt p) R)
    (hlo : (1/2 - ε/8) * D ≤ M)
    (hhi : M ≤ D / 2)
    (hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2*M)) :
    ∃ L, Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K * (16 * V) < _ at hmargin
  have hb (i : Slot s) (hi : i ∈ both s) (hp' : 0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i * xWt p i := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM, box_apply, ite_eq_right (mem_both.mp hi).ne', Nat.cast_mul]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _, _ * (_ - V) ≤ _ at hv
  let g (x : Exps s) :=
    ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε * D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ K * 16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x * hmargin
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s * (D:ℝ)), ⟨hbig, min_le_right .., hlo, hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
  apply sum_le_sum_of_subset_of_nonpos
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    exact sub_nonpos.mpr <| le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
      (by positivity)

/-  Choose the tilt. The harmonic denominator grows without bound; the sum of inverse
squares is bounded. This yields the desired gap between mean level and dispersion. -/
theorem exists_budget (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, Budget p s D ε K L M := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 1000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hmin : 1000 ≤ ε * s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2 * h + ε^2 * hl.le + sq_nonneg ε + hscale / 2 + 60 * hK + 1000 * hε'
    have hDr : (s:ℝ)^2 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s * (p:ℝ)^(s-1)) * hmin + ε * hDr
  have hbig : 100 ≤ ε * D :=
    (le_trans (by norm_num : (100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround

  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - ε/10) * D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu : M ≤ (1/2 - ε/10) * D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo : (1/2 - ε/8) * D ≤ M := by
    have hl : (1/2 - ε/10) * D ≤ M + s * (p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl + hround / 1000 + 24 * hεD.le / 1000
  have hhi : M ≤ D / 2 := by linear_combination hMu + hεD.le / 10

  have hsmall : (ε * Real.log s) * R < ε * ((D : ℝ) / 2) := by
    calc
      _ ≤ ε * H s * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε * ((1/2 - ε/10) * D) := by rw [mul_assoc, mul_comm _ R, hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD / 10) hε
  have hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2 * M) := by
    calc
      _ ≤ K * (16 * (6 * R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
        linear_combination
          4 * R^2 * hscale / 5 + 4 * hsquare / 5 + 2 * (ε * D) * hMu
  obtain ⟨L, h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L, M, h⟩

end OAI.NumberTheory.ABC.Count

end
end

-- OAI.NumberTheory.ABC.Count.Encoding
section

/-!
# Monomial count and packing violations

Having found an energy cutoff `L` with a favorable moment inequality, we allocate unknowns
and bound the number of coefficient extractions that will be needed per coordinate system.

We work with **exactly** homogeneous weight D (as opposed to all weights ≤ D). Each grid
point, that is, each positive-slot monomial of energy ≤ L, yields at least D − its weight
many potential monomials of this weight by distributing base powers. They give the
unknown coefficients.

On the other hand, even summing over all positive powers e we will have at most
16 x²/(ε D) violations over this grid point, where x is the deviation of its X-weight
from the mean parameter M. For each such violation we will need one coefficient extraction
(after change of coordinates and substitution of an e-th power). Indeed e ≤ 16 x/(ε D)
and a distance associated to the X base exponent fits in an interval of size x. From
homogeneity, e and the X base exponent determine the Y base exponent.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)

variable {s p : ℕ}

section

/-  After substituting an `e`-th power for the first variable, exact weight D
becomes exact weight eD in this grading. -/
def powWt (p e : ℕ) (i : Slot s) : ℝ := if i.1 = 0 then wt p i else e * wt p i

/-  Lower bound on X-weight. -/
def target (ε D : ℝ) := (1/2 - ε/4) * D

/-  Lower bound on X base exponent after substitution. -/
def charge (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - ε * e) * D

/-  An allowed monomial of the auxiliary polynomial. -/
def Input (p : ℕ) (D L : ℝ) (m : Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L

/-  A position where an output coefficient could violate a vanishing condition.

We count violations of (a) directly (so e = 1). Once (a) is imposed, we need
only count violations of (b) whose X-weight is at least e times the target in (a);
for e = 1 there is nothing to check in (b).
-/
structure Violation [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e * target ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < charge ε D e

end

variable [NeZero s]

/-! ### Positive slots and base slots -/

def tailPart (m : Exps s) := m.filter fun i => i.2 ≠ 0

def extendTerm (x : Exps s) (i j : ℕ) : Exps s :=
  x + single (0, 0) i + single (1, 0) j

lemma reconstruct (m : Exps s) : extendTerm (tailPart m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm, tailPart]
  simp [extendTerm, tailPart, hj]

lemma extend_energy (x : Exps s) (i j : ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm, Finsupp.weight_single, energy]

lemma weight_x (m : Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m) + (m (0, 0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, xWt, wt]

lemma weight_pow (m : Exps s) (e : ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m) + m (0, 0) + (m (1, 0):ℝ) * e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, powWt, wt]

variable {D : ℕ} {L ε M K : ℝ}

lemma no_base {x : Exps s} (hx : x ∈ grid p s D L) (i : Fin 2) : x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)

lemma recover {x : Exps s} (hx : x ∈ grid p s D L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart, no_base hx]
    simp [tailPart, extendTerm, hb]
  · simp [extendTerm, no_base hx]

lemma tail_in_grid (hp : 0 < p) (hb : Budget p s D ε K L M) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))

/-! ### Lower bound on available inputs -/

lemma inputs (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, ((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add

/-! ### Cost of all violations -/

def deviation (p : ℕ) (M : ℝ) (x : Exps s) := |weight (xWt p) x - M|

/- For each fixed e and positive part, violations require the X base exponent i to
lie in a short interval:
* if e=1, then i is nonnegative and i < target - (positive part X-weight),
* if e>1, then i < charge and i ≥ e * target - (positive part X-weight).

In both cases there is no room unless the deviation x of the positive part is large.
We measure in from one end to assign a positive mark at most x (actually with slack
e ε D / 16). Thus (e, mark) lies in a rectangle of size controlled by x².
-/
def mark (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0, 0) else ⌊charge ε D e⌋₊ - m (0, 0)) + 1

variable {e : ℕ} {m m' : Exps s}

lemma mark_sub (h : Violation p ε D L e m) (he : e ≠ 1) :
    m (0, 0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

lemma mark_inj (h : Violation p ε D L e m) (h' : Violation p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [mark, he] using heq
    · simp [mark, he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, h0] at hw
  have h1 : m (1, 0) = m' (1, 0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]

lemma mark_bound (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    mark ε D e m + ε * D * e / 16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark, ite_true, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le + hb.slack + hb.big / 16
  · rename_i he
    have hbig : 100 ≤ ε * D * e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark, ite_eq_right he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf + hx + hb.half + 11 * hbig / 16

/-  Code space over a positive-slot monomial. -/
def rectangle (ε : ℝ) (D : ℕ) (z : ℝ) :=
  (Ioc 0 ⌊16 * z / (ε * D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)

lemma mark_mem (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    (e, mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos, Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.le_floor ?_⟩⟩
  · linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm

lemma rectangle_card (hεD : 0 < ε * D) {z : ℝ} (hz : 0 ≤ z) :
    ε * D * (rectangle ε D z).card ≤ 16 * z^2 := by
  rw [rectangle, card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity : 0 ≤ 16 * z / (ε * D)))
  rw [← mul_assoc, mul_comm (ε * D), pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)

lemma violations (hp : 0 < p) (hb : Budget p s D ε K L M) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) ∧
      ε * D * B.card ≤ ∑ x ∈ grid p s D L, (16 * (deviation p M x)^2) := by
  let S := {q : ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2, q.1, mark ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S codes := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, mark_mem hb h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m) ⟨e', m'⟩ (h' : Violation p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf : S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)

theorem packing (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      K * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) := by
  obtain ⟨L, M, h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U, hU, huc⟩ := inputs p s D L
  obtain ⟨B, hB, hbc⟩ := violations hp h
  refine ⟨L, U, B, ?_, hU, hB⟩
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) h.big
  have hk : 0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation, sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K * hbc + (ε * D) * huc + hg

end OAI.NumberTheory.ABC.Count

end
end

-- OAI.NumberTheory.ABC.Count.PullBounds
section

/-! Weight and energy bounds for coordinate changes. -/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {f : WP (Fin 2) s R} {d : ℝ}

lemma slotwise_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (i : Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1 : ℝ)]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx

lemma deg_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg

lemma homog_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)

lemma energy_pull [CharP R p] (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (hf : Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx

end OAI.NumberTheory.ABC.Count

end
end

-- OAI.NumberTheory.ABC.Count.Recipe
section

/-!
# Number of vanishing conditions (lemma wit:count)

The theorem `recipe` selects a set of monomials to work in, along with a test set
of coefficient positions. For any linear coordinate substitution over the coefficient
ring, killing the coefficients at the test set suffices to meet both vanishing
objectives. Each test is a single linear equation over that ring.

This separates out the counting and filtration estimates from the linear algebra.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}

/-! ### Effect of the power substitution

Weight-D homogeneity goes to weight-(eD) homogeneity with respect to `powWt`.
Energy bounds are preserved. For the X-weight, lower bounds are multiplied by e.
-/

lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])

lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])

variable [CharP R p]

lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)

variable [NeZero s]

omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]

/-  Vanishing at all violations suffices. First the weight condition at e=1;
then use this to handle all higher powers. -/
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [ite_eq_right he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩

universe u

/-  Count of tests needed per coordinate system. The ratio tests/unknowns is < 1/K;
the very same list of monomials and tests works for every system, over any characteristic
p coefficient ring. -/
theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)

end OAI.NumberTheory.ABC.Count

end
end

-- OAI.NumberTheory.ABC.Count.Main
section

/-!
# Auxiliary polynomial (first step in wit:target)

Apply the count `recipe` over a field, with several coordinate systems simultaneously.
The tests give a list of linear equations, fewer than the monomials we can use,
so a single nonzero polynomial can meet the stronger vanishing conditions for all
the systems.

## Guide to `ABC.Count`

We construct the initial auxiliary polynomial f₀ of §3. The task is simultaneous
vanishing for pairs of Witt variables, in several coordinate systems. For vanishing in
one system, write X and Y for the two Witt vectors *in that system*. In proof assistant we specify
each system by its matrix from (X,Y) back to original coordinates; `pull` is precomposition
with that matrix. We work entirely with formal polynomials. For the count, we don't even
need invertibility of the coordinate changes.

* `Statement`: `Strong` expresses the desired vanishing in a single system;
  `AuxBound` is the main existence statement in the form we need for abc, with a specific
  sufficient size hypothesis on s.
* `Tilt` and `Concentration`: find an energy cutoff, by a moments argument.
* `Encoding`: a packing argument bounding all violations of `Strong`.
* `Pull` and `PullBounds`: naturality, weight bounds.
* `Recipe`: result corresponding to `wit:count` (`recipe`).
* This file: obtains `auxBound` by linear algebra.

For the size hypothesis of `recipe`, K ≥ 1 stands for 1/ξ in `wit:count` (one only
needs ξ ≤ 1), and we use

  120 K ≤ (ε log s)^2.

For `AuxBound` take K equal to one plus the number of systems. The variance
estimate in `Concentration` gives the sufficient condition 4 + 8 K ≤ ε log s
used in `AuxBound` and `Vanishing.TargetLemma`. We retain exact homogeneity
for the exponent tests for coprime triples in the effective abc proof
(lines 919–1078 of the manuscript).

Though `AuxBound` for abc is stated over a field (not necessarily algebraically closed)
in universe 0, `recipe` allows systems over rings and is universe-polymorphic.

## Comparison with §3.1

As in the paper, the energy filtration is preserved by Witt substitutions, and we want
to impose some linear conditions (coefficient extractions upon certain substitutions)
at a cost that is low compared with the number of monomials to work with, below an energy
cutoff to be determined.

We make two simplifications within this setup:

1. Work with polynomials of *exact* homogeneous weight D. Then given the positive-slot
   part of a monomial there's a single parameter left for allocating both base exponents.
   (After substituting e-th powers for X, there's still homogeneity, with reweighting.)
   For each positive-part monomial of total weight w and deviation x of X-weight from
   its mean parameter M, we get
   * at least D − w choices of monomial for our ansatz,
   * at most 16 x²/(ε D) conditions per system (including all e together).

   Thus we only need a second moment estimate, not fourth.
2. Obtain the cutoff by averaging. Interpreting the above bounds as credits and charges,
   it's enough to be solvent in aggregate with a positive monotone discount factor
   depending on energy. We take this exponential, so the tilted exponents in different
   variables are independent geometric random variables. This lets us dispense with
   simplex integrals, using only a finite summation-by-parts calculation on a lattice box
   to bound the second moment. (We work truncated, with favorable boundary terms.)

As in the paper, the key to concentration is that we have harmonic divergence for the
center and summability of the squares for the variance. We set

  M ≈ (1/2 − ε/10) D,

the target used in the paper. For example, e=1 violations (X-weight < (1/2 − ε/4) D)
occur only if the positive-part X-weight is substantially *below* its center; for higher
powers, after the e=1 conditions, the full X-weight scales by e and we need to force most
excess into the base, so violations occur only if the positive-part X-weight (now in the
power-input variable) is substantially *above* its center.

## After f₀

The polynomial we've constructed need not be nonzero at any given target. But it meets
stronger-than-needed vanishing conditions so there's room for losses. A zero estimate and
a stability argument (the other parts of §3, formalized separately) will extract suitable
derivatives to give nonvanishing.
-/

section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

/-  Solve fewer linear equations than the allowed monomials. -/
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩

theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩

end OAI.NumberTheory.ABC.Count

end
end
end

