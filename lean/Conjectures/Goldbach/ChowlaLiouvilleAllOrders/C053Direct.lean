import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0021
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C031Waves
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C052Witness

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Reverse.Cubes
/-! # Counting interval cubes and their repeated vertices -/

noncomputable section
open Filter OAI.Erdos3
open scoped Topology Classical
namespace Chowla.Reverse

abbrev window (H : ℕ) : Finset ℤ := Finset.Ico 0 H

abbrev Cube (j H : ℕ) := SupportedCube j (window H : Set ℤ)

variable {j H : ℕ}

/-- The shift attached to a vertex. All points of a supported cube are nonnegative. -/
def vertex (p : Cube j H) (ω : Fin j → Bool) : ℕ :=
  (p.val.2 + cubeShift p.val.1 ω).toNat

/-- A small nonnegative box of base points and steps fits inside the interval. -/
private def smallCube {r : ℕ} (hr : r + j * r < H)
    (u : Fin (r + 1) × (Fin j → Fin (r + 1))) : Cube j H := by
  refine ⟨((fun i => ((u.2 i).val : ℤ)), (u.1.val : ℤ)), ?_⟩
  intro ω
  change ((u.1.val : ℤ) + ∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ∈ window H
  have h₁ : 0 ≤ ∑ i, if ω i then ((u.2 i).val : ℤ) else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split <;> omega
  have h₂ : (∑ i, if ω i then ((u.2 i).val : ℤ) else 0) ≤ (j : ℤ) * r := by
    calc
      _ ≤ ∑ _i : Fin j, (r : ℤ) := Finset.sum_le_sum fun i _ => by split <;> omega
      _ = _ := by simp
  have h₃ : (r : ℤ) + j * (r : ℤ) < H := by exact_mod_cast hr
  exact Finset.mem_Ico.mpr (by omega)

private theorem smallCube_injective {r : ℕ} (hr : r + j * r < H) :
    Function.Injective (smallCube hr) := by
  intro u v he
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (show (u.1.val : ℤ) = v.1.val from congrArg (fun p => p.val.2) he)
  · funext i
    apply Fin.ext
    exact_mod_cast (show ((u.2 i).val : ℤ) = (v.2 i).val from
      congrArg (fun p => p.val.1 i) he)

/-- The total number of cubes grows at least as fast as (H / (j+1))^(j+1). -/
theorem card_cube_lower (j : ℕ) (hH : 0 < H) :
    H ^ (j + 1) ≤ (j + 1) ^ (j + 1) * Nat.card (Cube j H) := by
  let r := (H - 1) / (j + 1)
  have hd : (H - 1) % (j + 1) + (j + 1) * r = H - 1 := Nat.mod_add_div _ _
  have hm := Nat.mod_lt (H - 1) (by omega : 0 < j + 1)
  have hr : r + j * r < H := by rw [add_mul, one_mul] at hd; omega
  have hu : H ≤ (j + 1) * (r + 1) := by rw [mul_add, mul_one]; omega
  have hj : (r + 1) ^ (j + 1) ≤ Nat.card (Cube j H) := by
    have h := Nat.card_le_card_of_injective (smallCube hr) (smallCube_injective hr)
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_succ, Nat.mul_comm (r+1)] using h
  exact (Nat.pow_le_pow_left hu _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hj)

/-- The cubes on which two different Boolean vertices give the same shift. -/
noncomputable def diagonals (j H : ℕ) : Finset (Cube j H) :=
  Finset.univ.filter fun p => ¬ Function.Injective (vertex p)

private abbrev Witness (j : ℕ) := (Fin j → Bool) × (Fin j → Bool) × Fin j

private def Collides (p : Cube j H) (k : Witness j) : Prop :=
  k.1 k.2.2 ≠ k.2.1 k.2.2 ∧ cubeShift p.val.1 k.1 = cubeShift p.val.1 k.2.1

private theorem witness_exists (p : ↥(diagonals j H)) : ∃ k, Collides p.val k := by
  have hb : ¬ Function.Injective (vertex p.val) :=
    (Finset.mem_filter.mp p.property).2
  unfold Function.Injective at hb
  push Not at hb
  obtain ⟨ω, ω', he, hn⟩ := hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  refine ⟨(ω, ω', i), hi, ?_⟩
  have h1 := Finset.mem_Ico.mp (p.val.property ω)
  have h2 := Finset.mem_Ico.mp (p.val.property ω')
  unfold vertex at he
  change cubeShift p.val.val.1 ω = cubeShift p.val.val.1 ω'
  omega

/-- Record the base in the slot of one differing bit and all the other axis points. -/
private def encode (p : Cube j H) (i : Fin j) (a : Fin j) : Fin H :=
  if a = i then
    ⟨p.val.2.toNat, by have h := Finset.mem_Ico.mp p.base_mem; omega⟩
  else
    ⟨(p.val.2 + p.val.1 a).toNat, by have h := Finset.mem_Ico.mp (p.axis_mem a); omega⟩

private theorem recover_step {u v : Fin j → ℤ} {ω ω' : Fin j → Bool} {i : Fin j}
    (hω : ω i ≠ ω' i) (hu : cubeShift u ω = cubeShift u ω')
    (hv : cubeShift v ω = cubeShift v ω') (h : ∀ a, a ≠ i → u a = v a) : u i = v i := by
  have aux (w : Fin j → Bool) :
      cubeShift u w - cubeShift v w = if w i then u i - v i else 0 := by
    unfold cubeShift
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · cases w i <;> simp
    · intro a _ ha
      simp [h a ha]
    · simp
  have h₁ := aux ω
  have h₂ := aux ω'
  rw [hu, hv] at h₁
  cases e₁ : ω i <;> cases e₂ : ω' i <;> simp [e₁, e₂] at hω h₁ h₂ <;> omega

private theorem recover_cube {p q : Cube j H} {k : Witness j}
    (hp : Collides p k) (hq : Collides q k)
    (he : encode p k.2.2 = encode q k.2.2) : p = q := by
  have hb : p.val.2 = q.val.2 := by
    have hp' := Finset.mem_Ico.mp p.base_mem
    have hq' := Finset.mem_Ico.mp q.base_mem
    have ee := congrArg Fin.val (congrFun he k.2.2)
    simp only [encode, ↓reduceIte] at ee
    omega
  have hs (a : Fin j) (ha : a ≠ k.2.2) : p.val.1 a = q.val.1 a := by
    have hp' := Finset.mem_Ico.mp (p.axis_mem a)
    have hq' := Finset.mem_Ico.mp (q.axis_mem a)
    have ee := congrArg Fin.val (congrFun he a)
    simp only [encode, ha, ↓reduceIte] at ee
    omega
  apply Subtype.ext
  refine Prod.ext (funext fun a => ?_) hb
  by_cases ha : a = k.2.2
  · subst a
    exact recover_step hp.1 hp.2 hq.2 hs
  · exact hs a ha

/-- At a fixed collision and differing bit, H^j codes suffice. -/
theorem card_diagonals_le (j H : ℕ) :
    (diagonals j H).card ≤ (2 ^ j * (2 ^ j * j)) * H ^ j := by
  choose k hk using (@witness_exists j H)
  let code (p : ↥(diagonals j H)) := (k p, encode p.val (k p).2.2)
  have hinj : Function.Injective code := by
    intro p q h
    have he : k p = k q := congrArg Prod.fst h
    have ec : encode p.val (k p).2.2 = encode q.val (k q).2.2 := congrArg Prod.snd h
    rw [he] at ec
    exact Subtype.ext (recover_cube (he ▸ hk p) (hk q) ec)
  have hcard := Fintype.card_le_of_injective code hinj
  simpa only [Witness, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] using hcard

theorem card_cube_pos (j : ℕ) (hH : 0 < H) : 0 < (Nat.card (Cube j H) : ℝ) := by
  have h : (window H).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact Nat.cast_pos.mpr (card_supportedCube_pos j h)

/-- The fraction of degenerate cubes tends to zero, with order-dependent bound O(1/H). -/
theorem eventually_diagonals_lt (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ((diagonals j H).card : ℝ) / Nat.card (Cube j H) < δ := by
  let B : ℕ := 2 ^ j * (2 ^ j * j)
  let C : ℕ := B * (j + 1) ^ (j + 1)
  have hlim : Tendsto (fun H : ℕ => (C : ℝ) / H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (gt_mem_nhds hδ)]
    with H hH hsmall
  refine lt_of_le_of_lt ?_ hsmall
  rw [div_le_div_iff₀ (card_cube_pos j hH) (by positivity)]
  have hmul : (diagonals j H).card * H ≤ C * Nat.card (Cube j H) := by
    calc
      _ ≤ B * H ^ j * H := Nat.mul_le_mul_right H (card_diagonals_le j H)
      _ = B * H ^ (j + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ B * ((j + 1) ^ (j + 1) * Nat.card (Cube j H)) :=
        Nat.mul_le_mul_left _ (card_cube_lower j hH)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  exact_mod_cast hmul

end Chowla.Reverse
end

-- Chowla.Extract.Cubes
/-! # A single distinct pattern from a mean of short Gowers powers

The starting point is summed on a finite interval containing every possible
nonzero summand. Translating the minimum vertex to zero and conjugating the
whole product if necessary preserves its real part. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace Chowla.Extract
open Chowla.Reverse

variable {s K N L p j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The left margin covers even the largest displacement.
The denominator remains the original word length. -/
def energy (s K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N,
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / N

/-- Starting at the minimum vertex gives the original function in the first slot. -/
def pattern (N : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, 𝔼 x ∈ range N,
    B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))

def Supported (N : ℕ) (B : ℤ → ℂ) : Prop :=
  ∀ x : ℤ, x ∉ window N → B x = 0

def cubeTerm (q : Cube s K) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (B (x + (p:ℤ) * j * vertex q ω))

def cubeMean (N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (q : Cube s K) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / N

private theorem norm_pow (hs : 0 < s) (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (K : ℕ) :
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s) =
      (∑ q : Cube s K, (cubeTerm q B p j x).re) / Nat.card (Cube s K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hf : LinearForms.Fits (4*K+1) (window K) := by
    refine LinearForms.fits_of_small ?_
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
    rw [abs_of_nonneg hy₁]
    omega
  rw [finiteSupportGowersNorm_eq_restricted hf.reflects,
    restrictedGowersNorm_imageExtension_pow hf.reflects, supportedCubeSum, Complex.re_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun q => congrArg Complex.re ?_
  unfold mixedCubeProduct cubeTerm
  refine prod_congr rfl fun ω _ => ?_
  rw [vertex, Int.toNat_of_nonneg (mem_Ico.mp (q.property ω)).1]

/-- Expand first, so a single cube can be chosen for every prime and start. -/
theorem energy_expand (hs : 0 < s) (K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) :
    energy s K N L S T B =
      (∑ q : Cube s K, cubeMean N L S T B q) / Nat.card (Cube s K) := by
  have hx (p j : ℕ) :
      (∑ x ∈ Ico (-(L:ℤ)) N, finiteSupportGowersNorm s (window K)
          (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / (N:ℝ) =
        (∑ q : Cube s K, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ)) /
          Nat.card (Cube s K) := by
    simp_rw [norm_pow hs]
    rw [← sum_div, sum_comm, ← sum_div, div_right_comm]
  simp only [energy, hx, ← expect_div, expect_sum_comm, cubeMean]

private theorem conj_re (a : ℕ) (z : ℂ) : (conjugationPower a z).re = z.re := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change (star (conjugationPower a z)).re = z.re
    rw [Complex.star_def, Complex.conj_re, ha]

private theorem conj_add (a b : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower b z) = conjugationPower (a+b) z := by
  induction a with
  | zero => simp [conjugationPower]
  | succ a ha =>
    rw [Nat.succ_add]
    exact congrArg star ha

private theorem conj_twice (a : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower a z) = z := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change star (conjugationPower a (star (conjugationPower a z))) = z
    rw [conjugationPower_star, ha, star_star]

private theorem vertex_lt (q : Cube s K) (ω : Fin s → Bool) : vertex q ω < K := by
  have := mem_Ico.mp (q.property ω)
  unfold vertex
  omega

private theorem enumerate_min (hk : k+1 = 2^s) (q : Cube s K) :
    ∃ e : Fin (k+1) ≃ (Fin s → Bool), ∀ ω, vertex q (e 0) ≤ vertex q ω := by
  obtain ⟨ω, _, hw⟩ := exists_min_image univ (vertex q) univ_nonempty
  let f : Fin (k+1) ≃ (Fin s → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [hk])).symm
  refine ⟨f.trans (Equiv.swap (f 0) ω), fun v => ?_⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hw v (mem_univ _)

private def shifts (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  vertex q (e i.succ) - vertex q (e 0)

private def powers (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  booleanWeight (e 0) + booleanWeight (e i.succ)

private theorem translate_term (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (B : ℤ → ℂ) (p j x : ℕ) :
    (cubeTerm q B p j ((x:ℤ) - (p:ℤ)*j*vertex q (e 0))).re =
      (B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  unfold cubeTerm
  rw [← e.prod_comp, Fin.prod_univ_succ, sub_add_cancel, ← conj_re (booleanWeight (e 0)),
    map_mul, map_prod, conj_twice]
  refine congrArg Complex.re (congrArg (B x * ·) (prod_congr rfl fun i _ => ?_))
  rw [powers, conj_add, shifts, Nat.cast_sub (he _)]
  congr 2
  ring

private theorem translate_sum (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : p*j*K ≤ L) :
    (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ) =
      (𝔼 x ∈ range N, B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  let d := (p:ℤ) * j * vertex q (e 0)
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : d ≤ L := by
    have := (Nat.mul_le_mul_left (p*j) (vertex_lt q (e 0)).le).trans hL
    unfold d
    exact_mod_cast this
  let u (x : ℕ) := (x:ℤ) - d
  have hu : Set.InjOn u (range N) := by
    intro a _ b _ heq
    unfold u at heq
    omega
  have hsub : (range N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hzero (y : ℤ) (_ : y ∈ Ico (-(L:ℤ)) N) (hy : y ∉ (range N).image u) :
      (cubeTerm q B p j y).re = 0 := by
    have hn : y + d ∉ window N := by
      intro hm
      obtain ⟨ha, hb⟩ := mem_Ico.mp hm
      exact hy (mem_image.mpr ⟨(y+d).toNat, mem_range.mpr (by omega),
        by unfold u; omega⟩)
    have hz : cubeTerm q B p j y = 0 := by
      unfold cubeTerm
      apply prod_eq_zero (mem_univ (e 0))
      rw [hB _ hn, map_zero]
    rw [hz, Complex.zero_re]
  rw [← sum_subset hsub hzero, sum_image hu, Complex.re_expect, expect_eq_sum_div_card,
    card_range]
  exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => translate_term q e he B p j x)

theorem pattern_bound (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) : ‖pattern N S T B h a‖ ≤ 1 := by
  unfold pattern
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hS fun p _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hT fun j _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le ⟨0, mem_range.mpr hN⟩ fun x _ => ?_)
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB _)
  exact (prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => (conjugationPower_norm _ _).trans_le (hB _)))

private theorem cubeMean_pattern (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L) :
    cubeMean N L S T B q = (pattern N S T B (shifts q e) (powers e)).re := by
  rw [cubeMean, pattern, Complex.re_expect]
  refine expect_congr rfl fun p hp => ?_
  rw [Complex.re_expect]
  exact expect_congr rfl fun j hj => translate_sum q e he hB (hL p hp j hj)

/-- The exact diagonal loss. This holds for any two finite nonempty step sets,
without any distribution or primality assumption. -/
theorem extract_pattern (hs : 0 < s) (hK : 0 < K) (hN : 0 < N) (hk : k+1 = 2^s)
    (hS : S.Nonempty) (hT : T.Nonempty) (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Cube s K) <
      energy s K N L S T B) :
    ∃ h a : Fin k → ℕ, Function.Injective h ∧ (∀ i, 0 < h i ∧ h i < K) ∧
      δ < ‖pattern N S T B h a‖ := by
  by_contra! h
  have hc (q : Cube s K) : cubeMean N L S T B q ≤ δ +
      (if ¬ Function.Injective (vertex q) then (1 : ℝ) else 0) := by
    obtain ⟨e, he⟩ := enumerate_min hk q
    rw [cubeMean_pattern q e he hsup hL]
    refine (Complex.re_le_norm _).trans ?_
    by_cases hi : Function.Injective (vertex q)
    · rw [ite_eq_right (not_not.mpr hi), add_zero]
      apply h
      · intro i j hij
        have hi₁ := he (e i.succ)
        have hj₁ := he (e j.succ)
        unfold shifts at hij
        exact Fin.succ_inj.mp (e.injective (hi (by omega)))
      · intro i
        have hn : vertex q (e i.succ) ≠ vertex q (e 0) :=
          fun h => Fin.succ_ne_zero i (e.injective (hi h))
        have hm := he (e i.succ)
        have ht := vertex_lt q (e i.succ)
        unfold shifts
        omega
    · rw [ite_eq_left hi]
      exact (pattern_bound hN hS hT hB _ _).trans (le_add_of_nonneg_left hδ)
  rw [energy_expand hs] at hlarge
  have hp := card_cube_pos s hK
  refine hlarge.not_ge ((div_le_div_of_nonneg_right
    (sum_le_sum (fun q _ => hc q)) hp.le).trans_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, sum_boole, add_div, mul_div_cancel_left₀ _ hp.ne']
  rfl

end Chowla.Extract
end
end

-- Chowla.Extract.Swap
/-! # Exchanging the two steps

Split the integer starts into residue classes of the auxiliary step.
The normalization is exact for the zero-extended word, even when the
last row has fewer than M points. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {M N j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The subsequence in one residue class of the auxiliary step. -/
def row (B : ℤ → ℂ) (j b : ℕ) (v : ℕ) : ℂ := B ((b:ℤ) + j * (v:ℤ))

/-- The prime progression average in the coordinates of a single row. -/
def sample (M : ℕ) (S : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) (j b : ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 v ∈ range M, row B j b v *
    ∏ i, conjugationPower (a i) (row B j b (v + p * h i))

def rowNorm (s M : ℕ) (B : ℤ → ℂ) (j b : ℕ) : ℝ :=
  finiteSupportGowersNorm s (window M) (fun y => B ((b:ℤ) + j * y))

def rows (s M : ℕ) (T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2^s)

/-- Divide by the auxiliary step. Zero extension makes the padding exact. -/
theorem split_starts (hj : 0 < j) (hcover : N ≤ j*M) (F : ℕ → ℂ)
    (hF : ∀ x, N ≤ x → F x = 0) :
    (𝔼 x ∈ range N, F x) =
      ((j:ℂ) * M / N) * (𝔼 b ∈ range j, 𝔼 y ∈ range M, F (b+j*y)) := by
  let r (u : ℕ × ℕ) := u.1 + j*u.2
  have he : (∑ x ∈ range N, F x) = ∑ u ∈ range j ×ˢ range M, F (r u) := by
    rw [sum_subset (range_mono hcover) (fun x _ hx => hF x (not_lt.mp (mt mem_range.mpr hx)))]
    refine sum_nbij' (fun x => (x % j, x/j)) r ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hu := mem_range.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hj),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr (by rwa [mul_comm]))⟩
    · rintro ⟨b,y⟩ hu
      obtain ⟨hb,hy⟩ := mem_product.mp hu
      simp only [mem_range] at hb hy
      change b+j*y ∈ range (j*M)
      rw [mem_range]
      have h := Nat.mul_le_mul_left j hy
      rw [Nat.mul_succ] at h
      omega
    · intro x _
      exact Nat.mod_add_div _ _
    · rintro ⟨b,y⟩ hu
      have hb : b < j := mem_range.mp (mem_product.mp hu).1
      change ((b+j*y) % j,(b+j*y)/j) = (b,y)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left b y hj,
        Nat.div_eq_of_lt hb, zero_add]
    · intro x _
      change F x = F (x % j+j*(x/j))
      rw [Nat.mod_add_div]
  rw [expect_eq_sum_div_card, card_range, he, ← card_mul_expect,
    card_product, card_range, card_range, Nat.cast_mul, expect_product, div_mul_eq_mul_div]

/-- The two step averages commute before the prime estimate is made.
The smallest shift is zero, so padding is always legitimate. -/
theorem interchange (hB : Supported N B)
    (hT : ∀ j ∈ T, 0 < j ∧ N ≤ j*M) (S : Finset ℕ) (h a : Fin k → ℕ) :
    pattern N S T B h a =
      𝔼 j ∈ T, ((j:ℂ)*M/N) * (𝔼 b ∈ range j, sample M S B h a j b) := by
  rw [pattern, expect_comm]
  refine expect_congr rfl fun j hj => ?_
  unfold sample
  rw [expect_comm (range j) S, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  let F (x : ℕ) := B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun hx' => by
      have := (mem_Ico.mp hx').2
      omega
    unfold F
    rw [hB x hn, zero_mul]
  rw [split_starts (hT _ hj).1 (hT _ hj).2 F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => expect_congr rfl fun y _ => ?_)
  simp only [F, row, Nat.cast_add, Nat.cast_mul]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  congr 2
  ring

/-- Jensen for the powers of two occurring in the Gowers normalization. -/
theorem power_mean {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (f : ι → ℝ) (s : ℕ) :
    (𝔼 x ∈ A, f x) ^ (2^s) ≤ 𝔼 x ∈ A, f x ^ (2^s) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have h : (𝔼 x ∈ A, f x)^2 ≤ 𝔼 x ∈ A, f x^2 := by
      simpa only [mul_one, one_pow, expect_const hA] using
        expect_mul_sq_le_sq_mul_sq A f (fun _ => (1:ℝ))
    simp_rw [pow_succ' 2 s, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => f x^2))

theorem power_rows (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j) (s M : ℕ) (B : ℤ → ℂ) :
    (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) ^ (2^s) ≤ rows s M T B := by
  refine (power_mean hT _ s).trans (expect_le_expect fun j hj' => ?_)
  exact power_mean ⟨0, mem_range.mpr (hj j hj')⟩ _ s

private theorem complex_mean_sq {ι : Type*} {A : Finset ι} (ha : A.Nonempty) (f : ι → ℂ) :
    ‖𝔼 x ∈ A, f x‖^2 ≤ 𝔼 x ∈ A, ‖f x‖^2 := by
  have hu := power_mean ha (fun x => ‖f x‖) 1
  rw [pow_one] at hu
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (RCLike.norm_expect_le (K := ℂ) (s := A) (f := f)) 2).trans hu

/-- Uniform bound for the mean of the squared prime samples after padding. -/
theorem interchange_sq (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (S : Finset ℕ) (h a : Fin k → ℕ) :
    ‖pattern N S T B h a‖^2 ≤
      9 * (𝔼 j ∈ T, 𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) := by
  rw [interchange (T := T) (M := M) hB (fun j hj₀ => ⟨(hj j hj₀).1, (hj j hj₀).2.1⟩) S h a]
  rw [mul_expect]
  refine (complex_mean_sq hT _).trans (expect_le_expect fun j hj' => ?_)
  have hi := hj _ hj'
  have hc : ‖(j:ℂ)*M/N‖ ≤ 3 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact_mod_cast hi.2.2
  rw [norm_mul, mul_pow]
  have hleft : ‖(j:ℂ)*M/N‖ ^ 2 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by norm_num)
  have hright := complex_mean_sq (A := range j) ⟨0, mem_range.mpr hi.1⟩ (sample M S B h a j)
  exact mul_le_mul hleft hright (sq_nonneg _) (by norm_num)

end Chowla.Extract
end
end

-- Chowla.Extract.Energy
/-! # Passing from a correlation to the mean of local Gowers powers

Average over all integer starts in the same padded range as the later
cube extraction. Since the test is multiplied by a zero-extended word,
every translated correlation has exactly the original value. This also
covers starts with negative quotient on their residue progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ}

/-- A short progression with integer start. -/
def slice (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (t : ℤ) := B (x + p * (j:ℤ) * t)

def localPair (K : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteCorrelation (window K) (slice p j x B) (slice p j x (C p))

def localPower (s K : ℕ) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteSupportGowersNorm s (window K) (slice p j x B) ^ (2^s)

private lemma card_starts (L N : ℕ) : (Ico (-(L:ℤ)) N).card = L+N := by
  rw [Int.card_Ico]
  omega

theorem shift_corr (hB : Supported N B) (C : ℤ → ℂ)
    {d : ℤ} (hd : 0 ≤ d) (hL : d ≤ L) :
    finiteCorrelation (window N) B C =
      (∑ x ∈ Ico (-(L:ℤ)) N, B (x+d) * star (C (x+d))) / (N:ℂ) := by
  let u (x : ℤ) := x - d
  have hi : Set.InjOn u (window N) := by
    intro x _ y _ h
    unfold u at h
    omega
  have hsub : (window N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Ico.mp hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hz (x : ℤ) (_ : x ∈ Ico (-(L:ℤ)) N) (hx : x ∉ (window N).image u) :
      B (x+d) * star (C (x+d)) = 0 := by
    rw [hB _ (fun h => hx (mem_image.mpr ⟨x+d,h,add_sub_cancel_right x d⟩)), zero_mul]
  have hw : (window N).card = N := by rw [window, Int.card_Ico]; omega
  rw [finiteCorrelation, expect_eq_sum_div_card, hw, ← sum_subset hsub hz, sum_image hi]
  simp only [u, sub_add_cancel]

theorem average_starts (hB : Supported N B) (hK : 0 < K) (hL : p*j*K ≤ L)
    (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (C p) =
      (∑ x ∈ Ico (-(L:ℤ)) N, localPair K B C p j x) / (N:ℂ) := by
  have hp : (window K).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  unfold localPair finiteCorrelation slice
  rw [← expect_sum_comm, expect_div]
  refine (expect_const hp _).symm.trans (expect_congr rfl fun t ht => ?_)
  obtain ⟨ht₀,ht₁⟩ := mem_Ico.mp ht
  have hl : (p:ℤ) * j * t ≤ L := by
    have hu : (p:ℤ) * j * K ≤ L := by exact_mod_cast hL
    exact (mul_le_mul_of_nonneg_left ht₁.le (by positivity)).trans hu
  exact shift_corr hB (C p) (by positivity) hl

theorem mean_corr (S : Finset ℕ) (N : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x) =
      𝔼 p ∈ S, finiteCorrelation (window N) B (C p) := by
  rw [finiteCorrelation]
  conv_rhs =>
    unfold finiteCorrelation
    rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect]
  simp only [expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum, map_natCast]

/-- The affine upper bound on correlation is preserved by convex mixtures. -/
def Detects (s K : ℕ) (δ τ : ℝ) (F U : ℤ → ℂ) : Prop :=
  τ^(2^s) * ‖finiteCorrelation (window K) F U‖ ≤
    τ^(2^s) * δ + finiteSupportGowersNorm s (window K) F ^ (2^s)

theorem detects_of_direct (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    {F U : ℤ → ℂ} (hF : ∀ x ∈ window K, ‖F x‖ ≤ 1)
    (hU : ∀ x ∈ window K, ‖U x‖ ≤ 1)
    (hd : δ ≤ ‖finiteCorrelation (window K) F U‖ →
      τ ≤ finiteSupportGowersNorm s (window K) F) : Detects s K δ τ F U := by
  unfold Detects
  by_cases h : δ ≤ ‖finiteCorrelation (window K) F U‖
  · have hc := norm_finiteCorrelation_le
      (show (window K).Nonempty from ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩) F U hF hU
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      ((pow_le_pow_left₀ hτ (hd h) _).trans (le_add_of_nonneg_left (by positivity)))
  · refine (mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity)).trans
      (le_add_of_nonneg_right ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ, pow_mul]
    exact sq_nonneg _

private lemma bounded_starts {α : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hN : 0 < N) (hL : L ≤ N)
    (F : ℤ → ℂ) (G : ℤ → ℝ)
    (hd : ∀ x ∈ Ico (-(L:ℤ)) N, α * ‖F x‖ ≤ α * δ + G x) :
    α * ‖(∑ x ∈ Ico (-(L:ℤ)) N, F x) / (N:ℂ)‖ ≤
      α * (2 * δ) + (∑ x ∈ Ico (-(L:ℤ)) N, G x) / (N:ℝ) := by
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hN), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_starts]
  refine add_le_add_left ?_ _
  have hc : ((L+N:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show L+N ≤ 2*N by omega)
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hα hδ)).trans_eq (by ring)

theorem energy_of_corr (hB : Supported N B)
    (hN : 0 < N) (hK : 0 < K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ S, ∀ j ∈ T, ∀ x ∈ Ico (-(L:ℤ)) N,
      Detects s K δ τ (slice p j x B) (slice p j x (C p)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K N L S T B := by
  let α := τ^(2^s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  let G (p j : ℕ) := (∑ x ∈ Ico (-(L:ℤ)) N, localPower s K B p j x) / (N:ℝ)
  have hu (p : ℕ) (hp : p ∈ S) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
      α * (2 * δ) + (𝔼 j ∈ T, G p j) := by
    have hstep (j : ℕ) (hj : j ∈ T) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
        α * (2 * δ) + G p j := by
      rw [average_starts hB hK (hspan _ hp _ hj) C]
      exact bounded_starts hα hδ hN hL (localPair K B C p j)
        (localPower s K B p j) (hd p hp j hj)
    have h := expect_le_expect hstep
    rwa [expect_const hT, expect_add_distrib, expect_const hT] at h
  rw [mean_corr] at hc
  have hz := mul_le_mul_of_nonneg_left
    (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hz
  have hw := hz.trans (expect_le_expect hu)
  rw [expect_add_distrib, expect_const hS] at hw
  change 2 * (α * δ) ≤ 𝔼 p ∈ S, 𝔼 j ∈ T, G p j
  linarith only [hw]

end Chowla.Extract
end
end

-- Chowla.Extract.Atoms
/-! # Short progression tests pulled back from local words

The only direct estimate needed is the single-atom implication. The
correlation bound then passes to arbitrary closed convex mixtures. The
underlying row is selected once for all t in the short progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace Chowla.Extract
open Chowla.Reverse Chowla.Levels Chowla.Raise

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ} {W : IntegerWaves}

def Direct (W : IntegerWaves) (s K : ℕ) (δ τ : ℝ) : Prop :=
  ∀ (F U : ℤ → ℂ), (∀ x ∈ window K, ‖F x‖ ≤ 1) → U ∈ W.atoms →
    δ ≤ ‖finiteCorrelation (window K) F U‖ → τ ≤ finiteSupportGowersNorm s (window K) F

/-- This formulation asks only about values inside the original finite word. -/
def HasRows (W : IntegerWaves) (N : ℕ) (S : Finset ℕ) (C : ℕ → ℤ → ℂ) : Prop :=
  ∀ p ∈ S, ∀ b : Fin p, ∃ a ∈ W.toWaves.hull, ∀ n ∈ window N,
    n.toNat % p = b.val → C p n = a (n.toNat / p)

private lemma corr_hull {V : Waves} (F : ℤ → ℂ) (K : ℕ) (r : ℤ → ℕ)
    {a : Word} (ha : a ∈ V.hull) {c : ℝ}
    (h : ∀ U ∈ V.atoms, ‖finiteCorrelation (window K) F (fun t => U (r t))‖ ≤ c) :
    ‖finiteCorrelation (window K) F (fun t => a (r t))‖ ≤ c := by
  let ℓ (U : Word) := finiteCorrelation (window K) F (fun t => U (r t))
  have hℓ : Continuous ℓ := by
    unfold ℓ finiteCorrelation
    simp only [expect_eq_sum_div_card]
    refine Continuous.div_const (continuous_finsetSum _ fun t _ => ?_) _
    exact continuous_const.mul (continuous_apply _).star
  have hlin (u v : ℝ) (x y : Word) :
      ℓ (u • x + v • y) = u • ℓ x + v • ℓ y := by
    simp only [ℓ, finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, mul_expect,
      ← expect_add_distrib]
    exact expect_congr rfl fun t _ => by ring
  let A := {U : Word | ‖ℓ U‖ ≤ c}
  have hA : V.atoms ⊆ A := fun U hU => h U hU
  have hc : IsClosed A := isClosed_le hℓ.norm continuous_const
  have hv : Convex ℝ A := by
    intro x hx y hy u v hu hv huv
    change ‖ℓ x‖ ≤ c at hx
    change ‖ℓ y‖ ≤ c at hy
    change ‖ℓ (u • x + v • y)‖ ≤ c
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * c) huv]
  exact closedConvexHull_min hA hv hc ha

private lemma congr_pair (hsup : Supported N B) (K p j : ℕ) (x : ℤ) (F G : ℤ → ℂ)
    (he : ∀ t ∈ window K, x + (p:ℤ) * j * t ∈ window N → F t = G t) :
    finiteCorrelation (window K) (slice p j x B) F =
      finiteCorrelation (window K) (slice p j x B) G := by
  unfold finiteCorrelation
  refine expect_congr rfl fun t ht => ?_
  by_cases h : x + (p:ℤ) * j * t ∈ window N
  · rw [he _ ht h]
  · simp only [slice, hsup _ h, zero_mul]

theorem HasRows.detect (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hp : p ∈ S) (hp' : 0 < p) (hj : 0 < j) (x : ℤ) :
    Detects s K δ τ (slice p j x B) (slice p j x (C p)) := by
  have hn : (p:ℤ) ≠ 0 := by positivity
  have hr := Int.emod_lt_of_pos x (show 0 < (p:ℤ) by positivity)
  let b : Fin p := ⟨(x % (p:ℤ)).toNat, by omega⟩
  obtain ⟨a, ha, he⟩ := hc _ hp b
  let r (t : ℤ) := (x + (p:ℤ)*j*t).toNat / p
  have heq : finiteCorrelation (window K) (slice p j x B) (slice p j x (C p)) =
      finiteCorrelation (window K) (slice p j x B) (fun t => a (r t)) := by
    refine congr_pair hsup _ _ _ _ _ _ (fun t _ ht => he _ ht ?_)
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_emod, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_emod_self_left]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hn)).symm
  unfold Detects
  rw [heq, ← le_div_iff₀' (pow_pos hτ (2^s))]
  apply corr_hull _ _ _ ha
  rintro _ ⟨U,hU,rfl⟩
  let V (t : ℤ) := U (x/(p:ℤ) + j*t)
  have hv : V ∈ W.atoms := W.affine _ j hj hU
  have hf : ∀ t ∈ window K, ‖slice p j x B t‖ ≤ 1 := fun _ _ => hB _
  have hw := detects_of_direct hs hK hδ hτ.le hf (fun t _ => W.bound hv t)
    (hd _ _ hf hv)
  have hx : finiteCorrelation (window K) (slice p j x B) (fun t => U (r t)) =
      finiteCorrelation (window K) (slice p j x B) V := by
    refine congr_pair hsup _ _ _ _ _ _ ?_
    intro t _ ht
    unfold r V
    rw [Int.natCast_ediv, Int.toNat_of_nonneg (mem_Ico.mp ht).1,
      mul_assoc, Int.add_mul_ediv_left _ _ hn]
  rw [hx, le_div_iff₀' (pow_pos hτ (2^s))]
  exact hw

/-- A correlation with arbitrary mixtures of local words gives an energy
bound independent of K whenever the single-atom estimate is uniform in K. -/
theorem HasRows.energy (hc : HasRows W N S C)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Direct W s K δ τ) (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hp : ∀ p ∈ S, 0 < p) (hj : ∀ j ∈ T, 0 < j)
    (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hl : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ Extract.energy s K N L S T B :=
  energy_of_corr hsup hN hK hS hT hL hspan hδ hτ.le
    (fun p hp₀ j hj₀ x _ => hc.detect hsup hB hs hK hδ hτ hd hp₀ (hp p hp₀) (hj j hj₀) x) hl

/-- Extend a finite family of words to integer arguments by zero. -/
def extend (v : ∀ _p : S, Fin N → ℂ) (p : ℕ) (n : ℤ) : ℂ :=
  if hp : p ∈ S then
    if hn : 0 ≤ n ∧ n < N then v ⟨p,hp⟩ ⟨n.toNat,by omega⟩ else 0
  else 0

theorem hasRows_of_localRows {v : ∀ _p : S, Fin N → ℂ}
    (h : Raise.LocalRows W.toWaves S N 1 v) : HasRows W N S (extend v) := by
  intro p hp b
  obtain ⟨x,⟨a,ha,rfl⟩,hx⟩ := h ⟨p,hp⟩ b
  refine ⟨a,ha,?_⟩
  intro n hn hb
  obtain ⟨hu,hv⟩ := mem_Ico.mp hn
  let i : Fin N := ⟨n.toNat,by omega⟩
  have hi := hx i hb
  rw [one_smul] at hi
  rw [extend, dite_eq_left hp, dite_eq_left ⟨hu,hv⟩]
  exact hi

end Chowla.Extract
end
end

-- Chowla.Direct.Hull
/-! # Closed mixtures of interval detectors

The bound on the pairing supplied by a direct estimate is affine in
the Gowers power. Its sublevel set in the test variable is closed and
convex in the topology of pointwise convergence.
-/

noncomputable section

open OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s M : ℕ} {δ τ : ℝ} {F U : ℤ → ℂ} {S : Set (ℤ → ℂ)}

theorem continuous_correlation (Q : Finset ℤ) (F : ℤ → ℂ) :
    Continuous (finiteCorrelation Q F) := by
  unfold finiteCorrelation
  simp only [Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (continuous_apply x).star

theorem correlation_linear_right (Q : Finset ℤ) (F U V : ℤ → ℂ) (a b : ℝ) :
    finiteCorrelation Q F (a • U + b • V) =
      a • finiteCorrelation Q F U + b • finiteCorrelation Q F V := by
  simp only [finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.star_def,
    map_add, map_mul, Complex.conj_ofReal, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro _ _
  ring

/-- The same affine inequality passes to an arbitrary closed mixture. -/
theorem detects_hull (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, Detects s M δ τ F V) (hU : U ∈ closedConvexHull ℝ S) :
    Detects s M δ τ F U := by
  let α := τ ^ (2 ^ s)
  let R := α * δ + finiteSupportGowersNorm s (window M) F ^ (2 ^ s)
  let C := {W : ℤ → ℂ | α * ‖finiteCorrelation (window M) F W‖ ≤ R}
  have hc : IsClosed C :=
    isClosed_le (continuous_const.mul (continuous_correlation (window M) F).norm) continuous_const
  have hv : Convex ℝ C := by
    intro V hV W hW a b ha hb hab
    change α * ‖finiteCorrelation (window M) F V‖ ≤ R at hV
    change α * ‖finiteCorrelation (window M) F W‖ ≤ R at hW
    change α * ‖finiteCorrelation (window M) F (a • V + b • W)‖ ≤ R
    rw [correlation_linear_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hτ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hV ha, mul_le_mul_of_nonneg_left hW hb,
      congrArg (fun t : ℝ => t * R) hab]
  exact closedConvexHull_min (show S ⊆ C from fun V hV => hS V hV) hv hc hU

/-- Only equality on the tested window is needed. This accommodates a
short final progression, padded by a zero-extended first input. -/
theorem detects_of_direct_hull (hs : 0 < s) (hM : 0 < M) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hF : ∀ x ∈ window M, ‖F x‖ ≤ 1)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hU : ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M, F x ≠ 0 → V x = U x) :
    Detects s M δ τ F U := by
  obtain ⟨V,hV,he⟩ := hU
  have heq : finiteCorrelation (window M) F V = finiteCorrelation (window M) F U := by
    apply Finset.expect_congr rfl
    intro x hx
    by_cases h : F x = 0
    · simp [h]
    · rw [he x hx h]
  have hh := detects_hull hτ
    (fun W hW => detects_of_direct hs hM hδ hτ hF (hS W hW) (hd W hW)) hV
  unfold Detects at hh ⊢
  rwa [← heq]

end Chowla.Direct
end

-- Chowla.Direct.Rows
/-! # From a mean of local words to the Gowers powers on rows -/

noncomputable section

open Finset OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s N M P j : ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ} {T : Finset ℕ}

theorem window_expect (K : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ window K, F x) = 𝔼 y ∈ range K, F (y : ℤ) := by
  have he : window K = (range K).image (fun y : ℕ => (y : ℤ)) := by
    ext x
    rw [mem_Ico, mem_image]
    constructor
    · intro h
      exact ⟨x.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_range.mp hy
      omega
  rw [he, expect_image (show Set.InjOn (fun y : ℕ => (y : ℤ)) (range K) from
    fun _ _ _ _ h => Int.ofNat_injective h)]

/-- Exact normalization of the padded row expansion. -/
theorem split_correlation (hB : Supported N B) (hj : 0 < j) (hcover : N ≤ j * M)
    (U : ℤ → ℂ) :
    finiteCorrelation (window N) B U =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, finiteCorrelation (window M)
        (fun y => B ((b : ℤ) + j * y)) (fun y => U ((b : ℤ) + j * y))) := by
  let F (x : ℕ) := B x * star (U x)
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun h => by
      have := (mem_Ico.mp h).2
      omega
    rw [show F x = B x * star (U x) from rfl, hB x hn, zero_mul]
  rw [finiteCorrelation, window_expect, split_starts hj hcover F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => ?_)
  rw [finiteCorrelation, window_expect]
  simp only [F, Nat.cast_add, Nat.cast_mul]

/-- A detector on each row yields a large mean of the row powers.
The padded length M need only cover every row and overcount the full
interval by a factor of at most two. -/
theorem rows_of_detects (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N)
    (hτ : 0 ≤ τ)
    (hd : ∀ j ∈ T, ∀ b ∈ range j, Detects s M δ τ
      (fun y => B ((b : ℤ) + j * y)) (fun y => C j ((b : ℤ) + j * y)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  have hu (j) (h : j ∈ T) :
      α * ‖finiteCorrelation (window N) B (C j)‖ ≤
      2 * (α * δ + 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)) := by
    obtain ⟨hpos, hlo, hhi⟩ := hj j h
    have hfac : ‖(j : ℂ) * M / N‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hN)]
      exact_mod_cast hhi
    rw [split_correlation hB hpos hlo, norm_mul, mul_left_comm]
    apply mul_le_mul hfac _ (by positivity) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hα).trans
    have hdj := hd j h
    unfold Detects at hdj
    have hr := expect_le_expect hdj
    rw [← mul_expect, expect_add_distrib, expect_const
      (show (range j).Nonempty from ⟨0, mem_range.mpr hpos⟩)] at hr
    exact hr
  rw [mean_corr] at hc
  have hmean := mul_le_mul_of_nonneg_left (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hmean
  have hh := hmean.trans (expect_le_expect hu)
  rw [← mul_expect, expect_add_distrib, expect_const hT] at hh
  change α * δ ≤ 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)
  linarith only [hh]

/-- Transfer from closed mixtures of local words. A witness may be
chosen separately on each progression and only needs to agree where
the row of B is nonzero. -/
theorem rows_of_direct_hull {S : Set (ℤ → ℂ)}
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, ∀ F : ℤ → ℂ, (∀ x ∈ window M, ‖F x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hC : ∀ j ∈ T, ∀ b ∈ range j, ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M,
      B ((b : ℤ) + j * x) ≠ 0 → V x = C j ((b : ℤ) + j * x))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ ?_ hc
  intro j h b hb
  exact detects_of_direct_hull hs hM hδ hτ (fun _ _ => hBu _) hS
    (fun V hV => hd V hV _ (fun _ _ => hBu _)) (hC j h b hb)

end Chowla.Direct
end

-- Chowla.Direct.Unit
/-! # Unit bounds on normalized Gowers norms -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
  {φ : A →+ B} {Q : Finset A}

/-- Unit-bounded entries give a unit-bounded normalized Gowers power.
The interval or finite support may be empty. -/
theorem finiteSupportGowersNorm_pow_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) ≤ 1 := by
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  let X := SupportedCube (j + 1) (Q : Set A)
  by_cases hX : Nat.card X = 0
  · rw [hX, Nat.cast_zero, div_zero]
    exact zero_le_one
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.pos_of_ne_zero hX
  rw [div_le_iff₀ hpos, one_mul]
  apply (Complex.re_le_norm _).trans
  unfold supportedCubeSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [mixedCubeProduct, norm_prod, conjugationPower_norm]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hf _ (p.property ω))
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- The normalized Gowers norm of a one-bounded sequence is at most one. -/
theorem finiteSupportGowersNorm_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (j + 1) (by decide : (2 : ℕ) ≠ 0)) zero_le_one
  rw [one_pow]
  exact finiteSupportGowersNorm_pow_le_one_of_embedding hφ j f hf

end Chowla.Direct
end

-- Chowla.Direct.Padding
/-! # From cyclic detection to detection on a cut interval

The correlation uses the uniform measure of the full interval even when
the test has a shorter support. Move the cut to the zero-extended input,
then remove it inside the cyclic Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {N M a b : ℕ} [NeZero N] [NeZero M]

/-- The only loss in the pairing is the density of the original interval
inside the padded group. The indicator is transferred to the first slot. -/
theorem norm_padded_correlation (hMN : M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) :
    ‖finiteCorrelation Finset.univ
      (fun y : ZMod N =>
        imageExtension (integerCyclicMap N) (Finset.Ico 0 (M : ℤ)) v y *
        finiteIndicator (cyclicInterval (a : ZMod N) (b - a)) y)
      (fun y => u y.val)‖ =
    ((M : ℝ) / N) * ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let J := Finset.Ico (a : ℤ) (b : ℤ)
  let φ := integerCyclicMap N
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hpair : (𝔼 x ∈ Q, v x * (finiteIndicator I (φ x) * star (u (φ x).val))) =
      finiteCorrelation Q v (fun x => u x * finiteIndicator J x) := by
    apply Finset.expect_congr rfl
    intro x hx
    obtain ⟨hx0, hxm⟩ := Finset.mem_Ico.mp hx
    have hval : ((φ x).val : ℤ) = x := by
      change (((x : ZMod N).val : ℕ) : ℤ) = x
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 (by omega)]
    have hmem : φ x ∈ I ↔ x ∈ J := by
      rw [mem_cyclicInterval_representatives a b hab (hb.trans hMN), Finset.mem_Ico]
      omega
    rw [hval]
    by_cases hxJ : x ∈ J <;> simp [finiteIndicator, hmem, hxJ]
  have he := expect_imageExtension_mul φ Q hQ v
    (fun y => finiteIndicator I y * star (u y.val))
  rw [hpair, hcard, ZMod.card] at he
  unfold finiteCorrelation
  simp only [mul_assoc]
  rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rfl

/-- Quantitative detector transfer for an arbitrary word. The loss in
the output is polynomial in the cyclic lower bound, with exponent
depending only on the Gowers order. -/
theorem interval_cut_of_cyclic (s : ℕ) (hMN : 2 * M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) (hv : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1)
    {ρ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ρ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖)
    (hdet : ∀ f : ZMod N → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      ((M : ℝ) / N) * ρ ≤ ‖finiteCorrelation Finset.univ f (fun y => u y.val)‖ →
      η ≤ gowersNorm (s + 2) f) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤
      finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let φ := integerCyclicMap N
  let g := imageExtension φ Q v
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums N 0 M (by omega)
  have hg (y : ZMod N) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ Q v hφ.injOn hv y
  have hcut : η ≤ gowersNorm (s + 2) (fun y => g y * finiteIndicator I y) := by
    apply hdet
    · intro y
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one I y)).trans (hg y)
    · rw [norm_padded_correlation (by omega : M ≤ N) hab hb v u]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (gowersNorm_transfer_cyclicInterval s g hg (a : ZMod N) (b - a) hη hη1 hcut).trans
    (gowersNorm_imageExtension_le_finiteSupport (s + 1) φ Q hQ hφ v)

end Chowla.Direct
end

-- Chowla.Direct.Transfer
/-! # A uniform quantitative bound for the interval detector -/

noncomputable section

open OAI.Erdos3

namespace Chowla.Direct

/-- A test for which one has a cyclic Gowers lower bound. The extra
eight units in the input budget cover the density lost by padding. -/
def CyclicWitness (d c : ℕ) (p : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-(p + 8)) ≤ ‖finiteCorrelation Finset.univ f (fun x => u x.val)‖ →
    Real.exp (-((p + 8 + c) ^ c)) ≤ gowersNorm (d + 1) f

private theorem padded_threshold (M : ℕ) [NeZero M] (p : ℝ) :
    Real.exp (-(p + 8)) ≤ ((M : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.exp (-p) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc
    _ = Real.exp (-p - 8) := by congr 1; ring
    _ ≤ Real.exp (-p) / 8 := exp_sub_eight_le_eighth_exp _
    _ ≤ Real.exp (-p) / 2 := by gcongr; norm_num
    _ = _ := by push_cast; field_simp

private theorem cutoff_threshold (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-cyclicCutoffBudget s c p) ≤ Real.exp (-((p + 8 + c) ^ c)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hfac : (1 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  unfold cyclicCutoffBudget
  exact (le_mul_of_one_le_left (by positivity) hfac).trans (le_add_of_nonneg_left (by positivity))

/-- Degree at least one is essential for removing an interval cutoff.
The resulting exponent is uniform in the test, the cut, and the length. -/
theorem exists_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C, hC, hbound⟩ := exists_cyclicDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu M _ a b hab hb v hv hc
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound p hp))).trans
    ((cyclic_transfer_exponential s c p).trans ?_)
  apply interval_cut_of_cyclic s (le_refl (2 * M)) hab hb v u hv (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicCutoffBudget_nonneg s c hp))) hc
  intro f hf h
  exact (cutoff_threshold s c hp).trans (hu (2 * M) f hf ((padded_threshold M p).trans h))

end Chowla.Direct
end

-- Chowla.Direct.Moments
/-! # Controlling discarded entries by high moments

This comparison permits a large pointwise input in a direct test when
its values above the chosen truncation level have a small moment.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A moment bound without any supremum assumption. -/
theorem norm_gowersMoment_le_moment (s : ℕ) (v : G → ℂ) :
    ‖gowersMoment s v‖ ≤ 𝔼 x, ‖v x‖ ^ (2 ^ s) := by
  induction s generalizing v with
  | zero =>
    simp only [gowersMoment, pow_zero, pow_one]
    exact RCLike.norm_expect_le (K := ℂ)
  | succ s ih =>
    let a (x : G) := ‖v x‖ ^ (2 ^ s)
    have hstep (h : G) : (𝔼 x, a x * a (x + h)) ≤ 𝔼 x, a x ^ 2 := by
      have he : (𝔼 x, a (x + h) ^ 2) = 𝔼 x, a x ^ 2 :=
        Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
      have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun x => a (x + h))
      rw [he, ← pow_two] at hcs
      exact le_of_sq_le_sq hcs (Finset.expect_nonneg fun x _ => sq_nonneg (a x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment s (multiplicativeDerivative v h)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : G, 𝔼 x, a x ^ 2 := by
        apply Finset.expect_le_expect
        intro h _
        apply (ih _).trans
        simpa only [a, multiplicativeDerivative, norm_mul, norm_star, mul_pow] using hstep h
      _ = _ := by simp only [a, Fintype.expect_const, pow_succ (2 : ℕ) s, pow_mul]

theorem gowersNorm_pow_le_moment (s : ℕ) (v : G → ℂ) :
    gowersNorm (s + 1) v ^ (2 ^ (s + 1)) ≤ 𝔼 x, ‖v x‖ ^ (2 ^ (s + 1)) := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_moment _ v

/-- An embedding into a larger group preserves unnormalized moments. -/
theorem sum_imageExtension_norm_pow {A : Type*} [AddCommGroup A]
    [DecidableEq G] (φ : A →+ G) (Q : Finset A) (hφ : Set.InjOn φ (Q : Set A))
    (v : A → ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∑ y, ‖imageExtension φ Q v y‖ ^ k = ∑ x ∈ Q, ‖v x‖ ^ k := by
  calc
    _ = ∑ y ∈ Q.image φ, ‖imageExtension φ Q v y‖ ^ k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [imageExtension_eq_zero v (by simpa using hy), norm_zero, zero_pow hk]
    _ = _ := by
      rw [Finset.sum_image hφ]
      exact Finset.sum_congr rfl fun x hx => by rw [imageExtension_apply hφ _ hx]

/-- Uniformly over all positive interval lengths, the normalized Gowers
norm is at most twice the normalized moment norm. -/
theorem finiteSupportGowersNorm_le_of_moment (s : ℕ) {M : ℕ} [NeZero M] (v : ℤ → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1))) ≤ η ^ (2 ^ (s + 1))) :
    finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤ 2 * η := by
  let Q := Finset.Ico 0 (M : ℤ)
  let φ := integerCyclicMap (2 * M)
  let k := 2 ^ (s + 1)
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  have hp : (𝔼 y, ‖imageExtension φ Q v y‖ ^ k) ≤ η ^ k := by
    refine le_trans ?_ h
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      sum_imageExtension_norm_pow φ Q hφ.injOn v hk, ZMod.card]
    apply div_le_div_of_nonneg_left
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast hQ.card_pos
    · exact_mod_cast hcard.trans_le (by omega : M ≤ 2 * M)
  have hg := le_of_pow_le_pow_left₀ hk hη
    ((gowersNorm_pow_le_moment s (imageExtension φ Q v)).trans hp)
  have hden := (density_mul_finiteSupportGowersNorm_le s φ Q hQ hφ v).trans hg
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hratio : (Q.card : ℝ) / Fintype.card (ZMod (2 * M)) = 1 / 2 := by
    rw [hcard, ZMod.card]
    push_cast
    field_simp
  rw [hratio] at hden
  change finiteSupportGowersNorm (s + 1) Q v ≤ 2 * η
  linarith

end Chowla.Direct
end

-- Chowla.Direct.Truncation
/-! # A direct estimate under a high moment hypothesis

A bounded-input detector can be applied to a truncated and rescaled
input. A single higher moment controls both the error in the correlation
and the error in the normalized Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Scalar homogeneity with the supported-cube normalization. -/
theorem finiteSupportGowersNorm_const_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype B] [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (s : ℕ) (c : ℂ) (v : A → ℂ) :
    finiteSupportGowersNorm (s + 1) Q (fun x => c * v x) =
      ‖c‖ * finiteSupportGowersNorm (s + 1) Q v := by
  have he : imageExtension φ Q (fun x => c * v x) = fun y => c * imageExtension φ Q v y := by
    funext y
    by_cases hy : y ∈ φ '' (Q : Set A)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, mul_zero]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, gowersNorm_const_mul, mul_div_assoc]

/-- Signed correction which deletes all entries of modulus greater
than the cap. -/
noncomputable def correction (A : ℝ) (v : ℤ → ℂ) (x : ℤ) :=
  if ‖v x‖ ≤ A then 0 else -v x

theorem correction_moment {A R : ℝ} (hA : 1 ≤ A) (Q : Finset ℤ) (v : ℤ → ℂ)
    {k D : ℕ} (hm : (𝔼 x ∈ Q, ‖v x‖ ^ (D + k)) ≤ R * A ^ k)
    {j : ℕ} (hj : j ≠ 0) (hjD : j ≤ D) :
    (𝔼 x ∈ Q, ‖correction A v x‖ ^ j) ≤ R := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  apply le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [Finset.expect_mul]
  apply le_trans _ hm
  apply Finset.expect_le_expect
  intro x _
  unfold correction
  split_ifs with hx
  · rw [norm_zero, zero_pow hj, zero_mul]
    positivity
  · rw [norm_neg, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (hA.trans ((lt_of_not_ge hx).le)) hjD)
      (pow_le_pow_left₀ hpos.le ((lt_of_not_ge hx).le) k) (by positivity) (by positivity)

/-- Transfer a bounded detector to inputs controlled only in a higher
moment. The final error is independent of the length. -/
theorem detector_of_moment (s : ℕ) {M : ℕ} [NeZero M] (u v : ℤ → ℂ)
    {A ε δ η : ℝ} {k : ℕ} (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖u x‖ ≤ 1)
    (hm : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1) + k)) ≤
      ε ^ (2 ^ (s + 1)) * A ^ k)
    (hc : A * δ + ε ^ (2 ^ (s + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v u‖)
    (hdet : ∀ g : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖g x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g u‖ →
      η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) g) :
    A * η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  let Q := Finset.Ico 0 (M : ℤ)
  let t := correction A v
  let f (x : ℤ) := v x + t x
  let g (x : ℤ) := (A : ℂ)⁻¹ * f x
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hscale : ‖(A : ℂ)⁻¹‖ = A⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hg (x) (_hx : x ∈ Q) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul, hscale, inv_mul_le_iff₀ hpos, mul_one]
    unfold f t correction
    split_ifs with h
    · simpa using h
    · simpa using hpos.le
  have ht : ‖finiteCorrelation Q t u‖ ≤ ε ^ (2 ^ (s + 1)) := by
    have h1 := correction_moment hA Q v hm (one_ne_zero : (1 : ℕ) ≠ 0) Nat.one_le_two_pow
    simp only [pow_one] at h1
    apply le_trans _ h1
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x hx)
  have he : finiteCorrelation Q v u = finiteCorrelation Q f u - finiteCorrelation Q t u := by
    simp only [finiteCorrelation, f, add_mul, Finset.expect_add_distrib, add_sub_cancel_right]
  have hc' : δ ≤ ‖finiteCorrelation Q g u‖ := by
    have hcg : finiteCorrelation Q g u = (A : ℂ)⁻¹ * finiteCorrelation Q f u := by
      simp only [finiteCorrelation, g, mul_assoc, Finset.mul_expect]
    rw [hcg, norm_mul, hscale, le_inv_mul_iff₀ hpos]
    rw [he] at hc
    linarith [norm_sub_le (finiteCorrelation Q f u) (finiteCorrelation Q t u)]
  have hdet' := hdet g hg hc'
  have hφ := integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  rw [finiteSupportGowersNorm_const_mul hφ s (A : ℂ)⁻¹ f, hscale, le_inv_mul_iff₀ hpos] at hdet'
  have ht' : finiteSupportGowersNorm (s + 1) Q t ≤ 2 * ε :=
    finiteSupportGowersNorm_le_of_moment s t hε
      (correction_moment hA Q v hm (pow_ne_zero _ (by decide)) le_rfl)
  exact hdet'.trans ((finiteSupportGowersNorm_add_of_embedding hφ s v t).trans
    (add_le_add le_rfl ht'))

end Chowla.Direct
end

-- Chowla.Direct.Periodic
/-! # Periodic factors in the direct estimate

A mask on a residue class contracts the normalized interval Gowers norm.
Take a cyclic model with modulus divisible by the period and reflecting
all additive quadruples in the interval. The support normalization in
the model cancels, even for a very large modulus.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- A multiplier factoring through a finite quotient is bounded on
Gowers norms of order at least two, with cost at most its ℓ¹ norm. -/
theorem gowersNorm_mul_pullback {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (s : ℕ) (φ : G →+ K) (w : K → ℂ) (f : G → ℂ) :
    gowersNorm (s + 2) (fun x => f x * w (φ x)) ≤
      (∑ a, ‖w a‖) * gowersNorm (s + 2) f := by
  let g (a : K) (x : G) := w a * (f x * finiteIndicator {a} (φ x))
  have he : (fun x => f x * w (φ x)) = (fun x => ∑ a, g a x) := by
    funext x
    rw [Finset.sum_eq_single (φ x)]
    · simp [g, finiteIndicator, mul_comm]
    · intro a _ h
      simp [g, finiteIndicator, Ne.symm h]
    · simp
  rw [he, Finset.sum_mul]
  apply (gowersNorm_sum (s + 1) g).trans
  apply Finset.sum_le_sum
  intro a _
  unfold g
  rw [gowersNorm_const_mul]
  exact mul_le_mul_of_nonneg_left (gowersNorm_mul_fiber s φ a f) (norm_nonneg _)

/-- Periodic multiplication on the integers. The embedding has no effect
on the normalized estimate, so the interval can have any length. -/
theorem finiteSupportGowersNorm_mul_periodic (s : ℕ) {q : ℕ} [NeZero q]
    (w : ZMod q → ℂ) (v : ℤ → ℂ) (a b : ℤ) :
    finiteSupportGowersNorm (s + 2) (Finset.Ico a b)
      (fun x => v x * w (x : ZMod q)) ≤
      (∑ j, ‖w j‖) * finiteSupportGowersNorm (s + 2) (Finset.Ico a b) v := by
  let M := 2 * (b - a).toNat + 1
  have hM : 0 < M := Nat.succ_pos _
  let N := M * q
  have hN : M ≤ N := Nat.le_mul_of_pos_right M (NeZero.pos q)
  let : NeZero N := ⟨(hM.trans_le hN).ne'⟩
  let φ := integerCyclicMap N
  let ψ := (ZMod.castHom (dvd_mul_left q M) (ZMod q)).toAddMonoidHom
  let I := Finset.Ico a b
  have hφ : ReflectsPairSums φ (I : Set ℤ) :=
    integerInterval_reflectsPairSums N a b (by unfold M at hN; omega)
  have he : imageExtension φ I (fun x => v x * w (x : ZMod q)) =
      fun y => imageExtension φ I v y * w (ψ y) := by
    funext y
    by_cases hy : y ∈ φ '' (I : Set ℤ)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
      have hcast : ψ (φ x) = (x : ZMod q) := by
        change (ZMod.castHom (dvd_mul_left q M) (ZMod q)) (x : ZMod N) = _
        rw [map_intCast]
      rw [hcast]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, zero_mul]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gowersNorm_mul_pullback s ψ w _)
    (gowersNorm_nonneg (s + 1) _)

/-- Interval detection with a periodic weight. A bound by exp(B) on
the sum of the absolute weights costs B in the final exponent.
For a single residue class one can take B = 0. -/
theorem exists_periodic_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨C, hC, htr⟩ := exists_cut_transfer d hd c
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine ⟨C, hC, ?_⟩
  intro p hp u hu q _ w B hw hB M _ a b hab hb v hv hc
  let g : ℤ → ℂ := fun x => v x * star (w (x : ZMod q))
  have hg (x) (hx : x ∈ Finset.Ico 0 (M : ℤ)) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hv x hx)
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
    simpa only [g, finiteCorrelation, star_mul, mul_assoc] using hc
  have hdet := htr p hp u hu M a b hab hb g hg hcorr
  have hnorm := finiteSupportGowersNorm_mul_periodic s (fun j => star (w j)) v 0 M
  simp only [norm_star] at hnorm
  have hn : 0 ≤ finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
    rw [finiteSupportGowersNorm_eq_restricted
      (integerInterval_reflectsPairSums (2 * M) 0 M (by omega))]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  rw [show -((p + C) ^ C + B) = -(p + C) ^ C - B by ring,
    Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hdet.trans (hnorm.trans (mul_le_mul_of_nonneg_right hB hn))

end Chowla.Direct
end

-- Chowla.Direct.Weighted
/-! # A detector with periodic weights and high moments

This variant is useful when the tested sequence is an unbounded
sieve weight. The cap, moment, and tolerance may all vary with the
length. The detector exponent is independent of these parameters.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Take a periodic and interval cut of the test, and truncate the input
using one higher moment. This result also applies when the period is
longer than the interval. -/
theorem exists_weighted_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      A * Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  obtain ⟨C, hC, hdet⟩ := exists_periodic_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB M _ a b hab hb v A ε k hA hε hm hc
  refine detector_of_moment d _ v hA hε ?_ hm hc (hdet p hp u hu q w B hw hB M a b hab hb)
  intro x _
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (hw _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hunit x)

end Chowla.Direct
end

-- Chowla.Direct.Cyclic
/-! # Using a high-moment detector with an ambient cyclic cube estimate -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {D M : ℕ} [NeZero D] [NeZero M]

/-- Zero extension via canonical nonnegative representatives. -/
noncomputable def padded (D M : ℕ) (v : ℤ → ℂ) (x : ZMod D) : ℂ :=
  if x.val < M then v (x.val : ℤ) else 0

omit [NeZero M] in
theorem padded_eq_imageExtension (hMD : 2 * M ≤ D) (v : ℤ → ℂ) :
    padded D M v = imageExtension (integerCyclicMap D) (Finset.Ico 0 (M : ℤ)) v := by
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  have hv (y : ℤ) (hy : y ∈ Finset.Ico 0 (M : ℤ)) :
      (((integerCyclicMap D y).val : ℕ) : ℤ) = y := by
    obtain ⟨hy0, hyM⟩ := Finset.mem_Ico.mp hy
    change (((y : ZMod D).val : ℕ) : ℤ) = y
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 (by omega)]
  funext x
  by_cases h : x.val < M
  · have hx : (x.val : ℤ) ∈ Finset.Ico 0 (M : ℤ) := Finset.mem_Ico.mpr (by omega)
    have he := imageExtension_apply hφ.injOn v hx
    have he' : integerCyclicMap D (x.val : ℤ) = x := by
      change ((x.val : ℤ) : ZMod D) = x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he'] at he
    rw [padded, ite_eq_left h, he]
  · rw [padded, ite_eq_right h]
    symm
    apply imageExtension_eq_zero
    rintro ⟨y,hy,rfl⟩
    have := hv y hy
    have := (Finset.mem_Ico.mp hy).2
    omega

/-- Comparison with a cube average on any sufficiently large cyclic group. -/
theorem density_mul_norm_le_padded (hMD : 2 * M ≤ D) (s : ℕ) (v : ℤ → ℂ) :
    ((M : ℝ) / D) * finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤
      gowersNorm (s + 1) (padded D M v) := by
  rw [padded_eq_imageExtension hMD]
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  simpa using density_mul_finiteSupportGowersNorm_le s _ _ hQ hφ v

/-- The weighted direct proof can end with a cyclic Gowers norm.
No compatibility between the period q and the modulus D is required. -/
theorem exists_weighted_cyclic_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (D M : ℕ) [NeZero D] [NeZero M] (a b : ℕ), 2 * M ≤ D → a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      ((M : ℝ) / D) * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε) ≤
        gowersNorm (d + 1) (padded D M v) := by
  obtain ⟨C, hC, hdet⟩ := exists_weighted_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB D M _ _ a b hMD hab hb v A ε k hA hε hm hc
  have hh := hdet p hp u hu hunit q w B hw hB M a b hab hb v A ε k hA hε hm hc
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M : ℝ) / D)).trans (density_mul_norm_le_padded hMD d v)

end Chowla.Direct
end

-- Chowla.Direct.Waves
/-! # The direct estimate for integer waves and local rows -/

noncomputable section

open Finset OAI.Erdos3
open Chowla.Reverse Chowla.Extract
open scoped BigOperators Classical

namespace Chowla.Direct

/-- Any order-connected cut has a half-open representation on a given
finite window, including the case of empty intersection. -/
theorem cut_on_window (M : ℕ) (I : Set ℤ) (hI : I.OrdConnected) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧ ∀ x ∈ window M,
      x ∈ I ↔ x ∈ Ico (a : ℤ) (b : ℤ) := by
  let S := (window M).filter fun x => x ∈ I
  by_cases hs : S.Nonempty
  · have hmin := mem_filter.mp (S.min'_mem hs)
    have hmax := mem_filter.mp (S.max'_mem hs)
    have hm := mem_Ico.mp hmin.1
    have hn := mem_Ico.mp hmax.1
    have hlo := S.min'_le _ (S.max'_mem hs)
    refine ⟨(S.min' hs).toNat, (S.max' hs).toNat + 1, by omega, by omega, ?_⟩
    intro x hx
    rw [mem_Ico]
    constructor
    · intro hi
      have h : x ∈ S := mem_filter.mpr ⟨hx, hi⟩
      have := S.min'_le _ h
      have := S.le_max' _ h
      omega
    · intro h
      exact hI.out hmin.2 hmax.2 (Set.mem_Icc.mpr (by omega))
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    intro x hx
    have hn : x ∉ I := fun hi => hs ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
    simp [hn]

/-- Every phased interval piece inherits the direct estimate from the
uncut cyclic tests. -/
theorem exists_source_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ A : Wave.Source, (∀ u ∈ A.tests, CyclicWitness d c p u) →
      ∀ M : ℕ, 0 < M → Extract.Direct A.integer (d + 1) M
        (Real.exp (-p)) (Real.exp (-((p + C) ^ C))) := by
  obtain ⟨C, hC, hdet⟩ := exists_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp A hA M hM F U hF hU hc
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨u,hu,z,hz,I,hI,he⟩ := hU
  obtain ⟨a,b,hab,hb,hmem⟩ := cut_on_window M I hI
  let V (x : ℤ) := u x * finiteIndicator (Ico (a : ℤ) (b : ℤ)) x
  have heq : finiteCorrelation (window M) F U = star z * finiteCorrelation (window M) F V := by
    rw [finiteCorrelation, finiteCorrelation, mul_expect]
    apply expect_congr rfl
    intro x hx
    rw [he, hmem x hx]
    unfold V finiteIndicator
    by_cases h : x ∈ Ico (a : ℤ) (b : ℤ)
    · rw [ite_eq_left h, ite_eq_left h, mul_one, star_mul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, star_zero, mul_zero, mul_zero]
  rw [heq, norm_mul, norm_star, hz, one_mul] at hc
  exact hdet p hp u (hA u hu) M a b hab hb F hF hc

/-- The same local input to the short-grid method also yields long
row powers directly in the regime N = P M. -/
theorem rows_of_hasRows {W : Raise.IntegerWaves} {s M P N : ℕ} {T : Finset ℕ}
    {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ}
    (hC : HasRows W N T C)
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Extract.Direct W s M δ τ)
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ.le ?_ hc
  intro j h b _
  have he (U : ℤ → ℂ) : Extract.slice j 1 b U = fun y => U ((b : ℤ) + j * y) := by
    funext y
    simp [Extract.slice]
  simpa only [he] using
    hC.detect hB hBu hs hM hδ hτ hd h (hj' j h).1 (j := 1) Nat.zero_lt_one (b : ℤ)

end Chowla.Direct
end
