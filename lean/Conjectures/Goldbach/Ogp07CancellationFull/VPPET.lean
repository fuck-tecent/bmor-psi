import Conjectures.Goldbach.Ogp07CancellationBoth.PeluseGCS

/- Adapted from meredith2328, 599c62b32, PelusePET.lean.
   A common multiple replaces the common leading coefficient. -/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

/-!
# Quantitative PET Induction for Distinct-Degree 1D Polynomials (`KKL §4` / `Peluse §4`)

Proves quantitative box-norm control for counting operators of 1D polynomial progressions
`x, x + P_1(z), ..., x + P_ℓ(z)` where `P_1` has unique top degree `d` and leading
coefficient `c_top ≠ 0`, with ZERO dependence on coefficient magnitudes or `max |P_j| / N`.

The output directions are nonzero multilinear homogeneous polynomials of degree `d - 1`
in `(h_1, ..., h_r)` whose every nonzero monomial coefficient divides `d! * c_top`.
-/

/-! ## Section 1: Multivariable `z`-Polynomials and Descendancy Invariant -/

/-- A multivariable integer polynomial in `r` variables with individual degrees `≤ d`. -/
abbrev MPoly (d r : ℕ) := (Fin r → Fin (d + 1)) → ℤ

/-- Evaluate `p : MPoly d r` at `h : Fin r → ℤ`. -/
def evalMPoly {d r : ℕ} (p : MPoly d r) (h : Fin r → ℤ) : ℤ :=
  ∑ u : Fin r → Fin (d + 1), p u * ∏ k : Fin r, (h k) ^ (u k).val

/-- Embed `p : MPoly d r` into `MPoly d (r + 1)` ignoring the new last variable `h_r`. -/
def embedMPoly {d r : ℕ} (p : MPoly d r) : MPoly d (r + 1) :=
  fun u => if (u (Fin.last r)).val = 0 then p (fun k => u (Fin.castSucc k)) else 0

/-- Multiply `p : MPoly d r` by `c * h_r` (for `h_r` the new last variable). -/
def mulLastVar {d r : ℕ} (_hd : 1 ≤ d) (c : ℤ) (p : MPoly d r) : MPoly d (r + 1) :=
  fun u => if (u (Fin.last r)).val = 1 then c * p (fun k => u (Fin.castSucc k)) else 0

lemma evalMPoly_zero {d r : ℕ} (h : Fin r → ℤ) : evalMPoly (0 : MPoly d r) h = 0 := by
  simp [evalMPoly]

lemma evalMPoly_add {d r : ℕ} (p q : MPoly d r) (h : Fin r → ℤ) :
    evalMPoly (p + q) h = evalMPoly p h + evalMPoly q h := by
  simp only [evalMPoly, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma evalMPoly_sub {d r : ℕ} (p q : MPoly d r) (h : Fin r → ℤ) :
    evalMPoly (p - q) h = evalMPoly p h - evalMPoly q h := by
  simp only [evalMPoly, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma evalMPoly_smul {d r : ℕ} (c : ℤ) (p : MPoly d r) (h : Fin r → ℤ) :
    evalMPoly (fun u => c * p u) h = c * evalMPoly p h := by
  simp only [evalMPoly, Finset.mul_sum, mul_assoc]

lemma embedMPoly_injective {d r : ℕ} : Function.Injective (@embedMPoly d r) := by
  intro p q hpq
  ext u
  have h := congrFun hpq (Fin.snoc (α := fun _ => Fin (d + 1)) u ⟨0, Nat.succ_pos d⟩)
  simpa [embedMPoly, Fin.snoc_last, Fin.snoc_castSucc] using h

lemma embedMPoly_zero {d r : ℕ} : embedMPoly (0 : MPoly d r) = 0 := by
  ext u; simp [embedMPoly]

lemma embedMPoly_sub {d r : ℕ} (p q : MPoly d r) :
    embedMPoly (p - q) = embedMPoly p - embedMPoly q := by
  ext u; by_cases h : (u (Fin.last r)).val = 0 <;> simp [embedMPoly, h]

lemma evalMPoly_embed {d r : ℕ} (p : MPoly d r) (h : Fin r → ℤ) (a : ℤ) :
    evalMPoly (embedMPoly p) (Fin.snoc (α := fun _ => ℤ) h a) = evalMPoly p h := by
  unfold evalMPoly embedMPoly
  let E : (Fin (r + 1) → Fin (d + 1)) ≃ (Fin r → Fin (d + 1)) × Fin (d + 1) :=
    { toFun := fun u => (fun k => u (Fin.castSucc k), u (Fin.last r))
      invFun := fun q => Fin.snoc (α := fun _ => Fin (d + 1)) q.1 q.2
      left_inv := fun u => by
        ext k; cases k using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      right_inv := fun ⟨v, b⟩ => by
        ext
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (⟨0, Nat.succ_pos d⟩ : Fin (d + 1))]
  · dsimp only [E, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, pow_zero, mul_one]
  · intro b _ hb
    dsimp only [E, Equiv.coe_fn_symm_mk]
    have hne : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
    simp only [Fin.snoc_last, eq_false hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- A `z`-polynomial of degree `≤ d` with zero constant term: `∑_{i : Fin d} q i (h) * z^(i+1)`. -/
abbrev ZPoly (d r : ℕ) := Fin d → MPoly d r

/-- Evaluate `q : ZPoly d r` at `(z, h)`. -/
def evalZ {d r : ℕ} (q : ZPoly d r) (z : ℤ) (h : Fin r → ℤ) : ℤ :=
  ∑ i : Fin d, evalMPoly (q i) h * z ^ (i.val + 1)

lemma evalZ_zero {d r : ℕ} (z : ℤ) (h : Fin r → ℤ) : evalZ (0 : ZPoly d r) z h = 0 := by
  simp [evalZ, evalMPoly_zero]

lemma evalZ_sub {d r : ℕ} (p q : ZPoly d r) (z : ℤ) (h : Fin r → ℤ) :
    evalZ (p - q) z h = evalZ p z h - evalZ q z h := by
  simp only [evalZ, Pi.sub_apply, evalMPoly_sub, sub_mul, Finset.sum_sub_distrib]

/-- Degree in `z` of `q : ZPoly d r`: `0` if `q = 0`, else `1 + max {i : Fin d | q i ≠ 0}` in `1..d`. -/
noncomputable def degZ {d r : ℕ} (q : ZPoly d r) : ℕ :=
  if h : (Finset.univ.filter (fun i : Fin d => q i ≠ 0)).Nonempty then
    ((Finset.univ.filter (fun i : Fin d => q i ≠ 0)).max' h).val + 1
  else 0

lemma degZ_le {d r : ℕ} (q : ZPoly d r) : degZ q ≤ d := by
  unfold degZ
  split_ifs with h
  · exact ((Finset.univ.filter (fun i : Fin d => q i ≠ 0)).max' h).isLt
  · exact Nat.zero_le d

lemma degZ_eq_zero_iff {d r : ℕ} (q : ZPoly d r) : degZ q = 0 ↔ q = 0 := by
  unfold degZ
  constructor
  · intro h0
    by_cases hne : (Finset.univ.filter (fun i : Fin d => q i ≠ 0)).Nonempty
    · simp only [eq_true hne, ↓reduceDIte] at h0
      exact absurd h0 (Nat.succ_ne_zero _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      ext i u
      by_contra hne0
      have hi : q i ≠ 0 := fun hqi => hne0 (by simp [hqi])
      have hmem : i ∈ Finset.univ.filter (fun j : Fin d => q j ≠ 0) := by simp [hi]
      rw [hne] at hmem
      exact Finset.notMem_empty i hmem
  · rintro rfl
    simp

lemma degZ_pos_iff {d r : ℕ} (q : ZPoly d r) : 1 ≤ degZ q ↔ q ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, degZ_eq_zero_iff]

lemma coeff_eq_zero_of_gt_degZ {d r : ℕ} (q : ZPoly d r) {i : Fin d} (hi : degZ q < i.val + 1) :
    q i = 0 := by
  by_contra hne
  have hmem : i ∈ Finset.univ.filter (fun j : Fin d => q j ≠ 0) := by simp [hne]
  have hneS : (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).Nonempty := ⟨i, hmem⟩
  have hle : i ≤ (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).max' hneS :=
    Finset.le_max' _ i hmem
  have hdeg : degZ q = ((Finset.univ.filter (fun j : Fin d => q j ≠ 0)).max' hneS).val + 1 := by
    unfold degZ; simp only [eq_true hneS, ↓reduceDIte]
  have hval : i.val ≤ ((Finset.univ.filter (fun j : Fin d => q j ≠ 0)).max' hneS).val := hle
  omega

/-- Leading `z`-coefficient of `q : ZPoly d r` (`0` if `q = 0`). -/
noncomputable def leadZ {d r : ℕ} (q : ZPoly d r) : MPoly d r :=
  if h : 1 ≤ degZ q then q ⟨degZ q - 1, by have := degZ_le q; omega⟩ else 0

lemma leadZ_ne_zero_of_ne_zero {d r : ℕ} {q : ZPoly d r} (hq : q ≠ 0) : leadZ q ≠ 0 := by
  have hpos : 1 ≤ degZ q := (degZ_pos_iff q).mpr hq
  unfold leadZ
  simp only [eq_true hpos, ↓reduceDIte]
  have hneS : (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).Nonempty := by
    by_contra hempty
    have h0 : degZ q = 0 := by unfold degZ; simp only [eq_false hempty, ↓reduceDIte]
    omega
  have hmem := Finset.max'_mem (Finset.univ.filter (fun j : Fin d => q j ≠ 0)) hneS
  rw [Finset.mem_filter] at hmem
  have heq : (⟨degZ q - 1, by have := degZ_le q; omega⟩ : Fin d) =
      (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).max' hneS := by
    ext
    unfold degZ; simp only [eq_true hneS, ↓reduceDIte]; omega
  rw [heq]
  exact hmem.2

lemma degZ_eq_of_coeff {d r : ℕ} {q : ZPoly d r} {k : Fin d}
    (hk : q k ≠ 0) (hgt : ∀ j : Fin d, k.val < j.val → q j = 0) :
    degZ q = k.val + 1 ∧ leadZ q = q k := by
  have hmem : k ∈ Finset.univ.filter (fun j : Fin d => q j ≠ 0) := by simp [hk]
  have hneS : (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).Nonempty := ⟨k, hmem⟩
  have hmax : (Finset.univ.filter (fun j : Fin d => q j ≠ 0)).max' hneS = k := by
    apply le_antisymm
    · apply Finset.max'_le
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hlt
      push Not at hlt
      exact hj.2 (hgt j hlt)
    · exact Finset.le_max' _ k hmem
  have hdeg : degZ q = k.val + 1 := by
    unfold degZ; simp only [eq_true hneS, ↓reduceDIte, hmax]
  refine ⟨hdeg, ?_⟩
  unfold leadZ
  have hpos1 : 1 ≤ degZ q := by omega
  simp only [eq_true hpos1, ↓reduceDIte]
  exact congrArg q (Fin.ext (by dsimp only; omega))

/-- Embed `q : ZPoly d r` into `ZPoly d (r + 1)` (independent of the new last variable). -/
def embedZ {d r : ℕ} (q : ZPoly d r) : ZPoly d (r + 1) :=
  fun i => embedMPoly (q i)

lemma embedZ_injective {d r : ℕ} : Function.Injective (@embedZ d r) := by
  intro p q hpq; ext i u
  have h := congrFun (embedMPoly_injective (congrFun hpq i)) u
  exact h

lemma evalZ_embed {d r : ℕ} (q : ZPoly d r) (z : ℤ) (h : Fin r → ℤ) (a : ℤ) :
    evalZ (embedZ q) z (Fin.snoc (α := fun _ => ℤ) h a) = evalZ q z h := by
  simp only [evalZ, embedZ, evalMPoly_embed]

lemma degZ_embed {d r : ℕ} (q : ZPoly d r) : degZ (embedZ q) = degZ q := by
  have hfilt : Finset.univ.filter (fun i : Fin d => embedZ q i ≠ 0) =
      Finset.univ.filter (fun i : Fin d => q i ≠ 0) := by
    refine Finset.filter_congr fun i _ => ?_
    simp only [embedZ, ne_eq]
    exact ⟨fun h hq => h (by rw [hq, embedMPoly_zero]),
      fun h hq => h (embedMPoly_injective (by rw [hq, embedMPoly_zero]))⟩
  unfold degZ
  simp only [hfilt]

lemma leadZ_embed {d r : ℕ} (q : ZPoly d r) : leadZ (embedZ q) = embedMPoly (leadZ q) := by
  unfold leadZ
  by_cases h : 1 ≤ degZ q
  · have h' : 1 ≤ degZ (embedZ q) := by rwa [degZ_embed]
    simp only [eq_true h, eq_true h', ↓reduceDIte, embedZ]
    exact congrArg (fun k => embedMPoly (q k)) (Fin.ext (by dsimp only; rw [degZ_embed]))
  · have h' : ¬ 1 ≤ degZ (embedZ q) := by rwa [degZ_embed]
    simp only [eq_false h, eq_false h', ↓reduceDIte, embedMPoly_zero]

/-- Discrete shift operator `sigma q (z, h, a) = q(z + a, h) - q(a, h)` in `ZPoly d (r + 1)`. -/
def sigmaZ {d r : ℕ} (q : ZPoly d r) : ZPoly d (r + 1) :=
  fun l u =>
    let a := (u (Fin.last r)).val
    if h : l.val + a < d then
      (Nat.choose (l.val + 1 + a) (l.val + 1) : ℤ) * q ⟨l.val + a, h⟩ (fun k => u (Fin.castSucc k))
    else 0

lemma sigmaZ_sub {d r : ℕ} (p q : ZPoly d r) : sigmaZ (p - q) = sigmaZ p - sigmaZ q := by
  ext l u
  simp only [sigmaZ, Pi.sub_apply]
  split_ifs <;> ring

lemma evalZ_sigma {d r : ℕ} (q : ZPoly d r) (z : ℤ) (h : Fin r → ℤ) (a : ℤ) :
    evalZ (sigmaZ q) z (Fin.snoc (α := fun _ => ℤ) h a) = evalZ q (z + a) h - evalZ q a h := by
  unfold evalZ sigmaZ
  -- Expand each `(z + a)^(i+1) - a^(i+1) = ∑_{l=0}^i C(i+1, l+1) * z^(l+1) * a^(i-l)`!
  have hbin : ∀ i : Fin d,
      evalMPoly (q i) h * (z + a) ^ (i.val + 1) - evalMPoly (q i) h * a ^ (i.val + 1) =
      ∑ l ∈ Finset.range (i.val + 1),
        (Nat.choose (i.val + 1) (l + 1) : ℤ) * evalMPoly (q i) h * a ^ (i.val - l) * z ^ (l + 1) := by
    intro i
    rw [← mul_sub, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hsub : i.val + 1 - (l + 1) = i.val - l := by omega
    rw [hsub]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hbin i]
  -- Swap `i : Fin d` and `l : Fin d` directly into `b : Fin (d + 1)` with `l.val + b.val < d`!
  have hswap :
      ∑ i : Fin d, ∑ l ∈ Finset.range (i.val + 1),
        (Nat.choose (i.val + 1) (l + 1) : ℤ) * evalMPoly (q i) h * a ^ (i.val - l) * z ^ (l + 1) =
      ∑ l : Fin d, (∑ b : Fin (d + 1),
        if hlt : l.val + b.val < d then
          (Nat.choose (l.val + 1 + b.val) (l.val + 1) : ℤ) * evalMPoly (q ⟨l.val + b.val, hlt⟩) h * a ^ b.val
        else 0) * z ^ (l.val + 1) := by
    have h1 : ∀ i : Fin d,
        ∑ l ∈ Finset.range (i.val + 1),
          (Nat.choose (i.val + 1) (l + 1) : ℤ) * evalMPoly (q i) h * a ^ (i.val - l) * z ^ (l + 1) =
        ∑ l : Fin d, if l.val ≤ i.val then
          (Nat.choose (i.val + 1) (l.val + 1) : ℤ) * evalMPoly (q i) h * a ^ (i.val - l.val) * z ^ (l.val + 1) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun l hl => ⟨l, by rw [Finset.mem_range] at hl; omega⟩) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_range] at hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro l₁ _ l₂ _ heq; exact congrArg Fin.val heq
      · intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact ⟨l.val, Finset.mem_range.mpr (by omega), rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hrhs_f :
        (∑ b : Fin (d + 1), (if hlt : l.val + b.val < d then
          (Nat.choose (l.val + 1 + b.val) (l.val + 1) : ℤ) * evalMPoly (q ⟨l.val + b.val, hlt⟩) h * a ^ b.val
        else 0) * z ^ (l.val + 1)) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin (d + 1) => l.val + b.val < d),
          (if hlt : l.val + b.val < d then
            (Nat.choose (l.val + 1 + b.val) (l.val + 1) : ℤ) * evalMPoly (q ⟨l.val + b.val, hlt⟩) h * a ^ b.val
          else 0) * z ^ (l.val + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hlt : l.val + b.val < d <;> simp [hlt]
    rw [hrhs_f]
    refine Finset.sum_bij (fun i _ => ⟨i.val - l.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      ext; omega
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨l.val + b.val, hb⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; simp
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : l.val + (i.val - l.val) < d := by omega
      simp only [eq_true hlt, ↓reduceDIte]
      have hidx : (⟨l.val + (i.val - l.val), hlt⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
      have harg : l.val + 1 + (i.val - l.val) = i.val + 1 := by omega
      rw [hidx, harg]
  let E : (Fin (r + 1) → Fin (d + 1)) ≃ (Fin r → Fin (d + 1)) × Fin (d + 1) :=
    { toFun := fun u => (fun k => u (Fin.castSucc k), u (Fin.last r))
      invFun := fun p => Fin.snoc (α := fun _ => Fin (d + 1)) p.1 p.2
      left_inv := fun u => by
        ext k; cases k using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast j => simp [Fin.snoc_castSucc]
      right_inv := fun ⟨v, b⟩ => by
        ext
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  rw [hswap]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  unfold evalMPoly
  rw [← Equiv.sum_comp E.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hlt : l.val + b.val < d
  · simp only [eq_true hlt, ↓reduceDIte]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [E, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, eq_true hlt, ↓reduceDIte]
    ring
  · simp only [eq_false hlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    dsimp only [E, Equiv.coe_fn_symm_mk]
    simp only [Fin.snoc_last, eq_false hlt, ↓reduceDIte, zero_mul]

lemma sigmaZ_eq_embedZ_of_ge_degZ {d r : ℕ} (q : ZPoly d r) {l : Fin d} (hl : degZ q ≤ l.val + 1) :
    sigmaZ q l = embedZ q l := by
  ext u
  unfold sigmaZ embedZ embedMPoly
  by_cases ha : (u (Fin.last r)).val = 0
  · have hlt : l.val + (u (Fin.last r)).val < d := by omega
    simp only [eq_true hlt, ↓reduceDIte, eq_true ha, ↓reduceIte]
    have hidx : (⟨l.val + (u (Fin.last r)).val, hlt⟩ : Fin d) = l := Fin.ext (by dsimp only; omega)
    have hch : l.val + 1 + (u (Fin.last r)).val = l.val + 1 := by omega
    rw [hidx, hch, Nat.choose_self, Nat.cast_one, one_mul]
  · simp only [eq_false ha, ↓reduceIte]
    split_ifs with hlt
    · have hgt : degZ q < (⟨l.val + (u (Fin.last r)).val, hlt⟩ : Fin d).val + 1 := by dsimp only; omega
      rw [coeff_eq_zero_of_gt_degZ q hgt, Pi.zero_apply, mul_zero]
    · rfl

lemma degZ_leadZ_sigmaZ {d r : ℕ} (q : ZPoly d r) :
    degZ (sigmaZ q) = degZ q ∧ leadZ (sigmaZ q) = embedMPoly (leadZ q) := by
  by_cases hq : q = 0
  · subst hq
    have hs0 : sigmaZ (0 : ZPoly d r) = 0 := by ext l u; simp [sigmaZ]
    have h0 : degZ (0 : ZPoly d r) = 0 := (degZ_eq_zero_iff 0).mpr rfl
    have h0' : degZ (0 : ZPoly d (r + 1)) = 0 := (degZ_eq_zero_iff 0).mpr rfl
    have hl0 : leadZ (0 : ZPoly d r) = 0 := by
      unfold leadZ
      have hn : ¬ 1 ≤ degZ (0 : ZPoly d r) := by omega
      simp only [eq_false hn, ↓reduceDIte]
    have hl0' : leadZ (0 : ZPoly d (r + 1)) = 0 := by
      unfold leadZ
      have hn : ¬ 1 ≤ degZ (0 : ZPoly d (r + 1)) := by omega
      simp only [eq_false hn, ↓reduceDIte]
    exact ⟨by rw [hs0, h0', h0], by rw [hs0, hl0', hl0, embedMPoly_zero]⟩
  · have hpos : 1 ≤ degZ q := (degZ_pos_iff q).mpr hq
    have hle : degZ q ≤ d := degZ_le q
    let k : Fin d := ⟨degZ q - 1, by omega⟩
    have hk_eq : sigmaZ q k = embedMPoly (leadZ q) := by
      have h1 := sigmaZ_eq_embedZ_of_ge_degZ q (l := k) (by dsimp only [k]; omega)
      rw [h1]
      unfold embedZ leadZ
      simp only [eq_true hpos, ↓reduceDIte]
      rfl
    have hk_ne : sigmaZ q k ≠ 0 := by
      rw [hk_eq]
      intro h0
      exact leadZ_ne_zero_of_ne_zero hq (embedMPoly_injective (h0.trans embedMPoly_zero.symm))
    have hgt : ∀ j : Fin d, k.val < j.val → sigmaZ q j = 0 := by
      intro j hj
      rw [sigmaZ_eq_embedZ_of_ge_degZ q (by dsimp only [k] at hj; omega)]
      unfold embedZ
      rw [coeff_eq_zero_of_gt_degZ q (by dsimp only [k] at hj; omega), embedMPoly_zero]
    have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
    exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

lemma degZ_leadZ_sigmaZ_sub_embedZ {d r : ℕ} {q : ZPoly d r} (hq : 2 ≤ degZ q) :
    degZ (sigmaZ q - embedZ q) = degZ q - 1 ∧
    leadZ (sigmaZ q - embedZ q) = mulLastVar (by have := degZ_le q; omega) (degZ q : ℤ) (leadZ q) := by
  have hle : degZ q ≤ d := degZ_le q
  have hne : q ≠ 0 := (degZ_pos_iff q).mp (by omega)
  let k : Fin d := ⟨degZ q - 2, by omega⟩
  have hgt : ∀ j : Fin d, k.val < j.val → (sigmaZ q - embedZ q) j = 0 := by
    intro j hj
    simp only [Pi.sub_apply]
    rw [sigmaZ_eq_embedZ_of_ge_degZ q (by dsimp only [k] at hj; omega), sub_self]
  have hk_eq : (sigmaZ q - embedZ q) k = mulLastVar (by omega) (degZ q : ℤ) (leadZ q) := by
    ext u
    simp only [Pi.sub_apply, sigmaZ, embedZ, embedMPoly, mulLastVar]
    by_cases ha0 : (u (Fin.last r)).val = 0
    · have hlt : k.val + (u (Fin.last r)).val < d := by dsimp only [k]; omega
      have hne1 : (u (Fin.last r)).val ≠ 1 := by omega
      simp only [eq_true hlt, ↓reduceDIte, eq_true ha0, eq_false hne1, ↓reduceIte]
      have hidx : (⟨k.val + (u (Fin.last r)).val, hlt⟩ : Fin d) = k := Fin.ext (by dsimp only; omega)
      have hch : k.val + 1 + (u (Fin.last r)).val = k.val + 1 := by omega
      rw [hidx, hch, Nat.choose_self, Nat.cast_one, one_mul, sub_self]
    · by_cases ha1 : (u (Fin.last r)).val = 1
      · have hlt : k.val + (u (Fin.last r)).val < d := by dsimp only [k]; omega
        simp only [eq_true hlt, ↓reduceDIte, eq_false ha0, eq_true ha1, ↓reduceIte, sub_zero]
        have hidx : (⟨k.val + (u (Fin.last r)).val, hlt⟩ : Fin d) = ⟨degZ q - 1, by omega⟩ :=
          Fin.ext (by dsimp only [k]; omega)
        have hch : Nat.choose (k.val + 1 + (u (Fin.last r)).val) (k.val + 1) = degZ q := by
          have h1 : k.val + 1 + (u (Fin.last r)).val = degZ q := by dsimp only [k]; omega
          have h2 : k.val + 1 = degZ q - 1 := by dsimp only [k]; omega
          rw [h1, h2, ← Nat.choose_symm (by omega : degZ q - 1 ≤ degZ q)]
          have h3 : degZ q - (degZ q - 1) = 1 := by omega
          rw [h3, Nat.choose_one_right]
        rw [hidx, hch]
        unfold leadZ
        have hpos1 : 1 ≤ degZ q := by omega
        simp only [eq_true hpos1, ↓reduceDIte]
      · simp only [eq_false ha0, eq_false ha1, ↓reduceIte, sub_zero]
        split_ifs with hlt
        · have hgt_q : degZ q < (⟨k.val + (u (Fin.last r)).val, hlt⟩ : Fin d).val + 1 := by
            dsimp only [k]; omega
          rw [coeff_eq_zero_of_gt_degZ q hgt_q, Pi.zero_apply, mul_zero]
        · rfl
  have hk_ne : (sigmaZ q - embedZ q) k ≠ 0 := by
    rw [hk_eq]
    intro h0
    have hlne := leadZ_ne_zero_of_ne_zero hne
    have hex : ∃ v : Fin r → Fin (d + 1), leadZ q v ≠ 0 := by
      by_contra hall; push Not at hall; exact hlne (funext hall)
    obtain ⟨v, hv⟩ := hex
    let u : Fin (r + 1) → Fin (d + 1) := Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩
    have hu := congrFun h0 u
    simp only [mulLastVar, u, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, Pi.zero_apply,
      mul_eq_zero] at hu
    rcases hu with hdeg0 | hv0
    · exact (by omega : (degZ q : ℤ) ≠ 0) hdeg0
    · exact hv hv0
  have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
  exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

/-- A nonzero multilinear homogeneous polynomial of degree `deg` whose every nonzero coefficient divides `c`. -/
def IsPureMultilinearHomog {d r : ℕ} (c : ℤ) (deg : ℕ) (p : MPoly d r) : Prop :=
  p ≠ 0 ∧ ∀ u : Fin r → Fin (d + 1), p u ≠ 0 →
    (∀ k : Fin r, (u k).val ≤ 1) ∧ (∑ k : Fin r, (u k).val = deg) ∧ p u ∣ c

lemma isPureMultilinearHomog_embed {d r : ℕ} {c : ℤ} {deg : ℕ} {p : MPoly d r}
    (hp : IsPureMultilinearHomog c deg p) :
    IsPureMultilinearHomog c deg (embedMPoly p) := by
  refine ⟨fun h0 => hp.1 (embedMPoly_injective (h0.trans embedMPoly_zero.symm)), fun u hu => ?_⟩
  have hlast : (u (Fin.last r)).val = 0 := by
    by_contra hne
    exact hu (by simp [embedMPoly, hne])
  have hpv : p (fun k => u (Fin.castSucc k)) ≠ 0 := by
    simpa [embedMPoly, hlast] using hu
  obtain ⟨h1, h2, h3⟩ := hp.2 _ hpv
  refine ⟨fun k => ?_, ?_, ?_⟩
  · cases k using Fin.lastCases with
    | last => omega
    | cast j => exact h1 j
  · rw [Fin.sum_univ_castSucc, hlast, add_zero]; exact h2
  · simp [embedMPoly, hlast, h3]

lemma isPureMultilinearHomog_mulLastVar {d r : ℕ} (hd : 1 ≤ d) {c m : ℤ} (hm : m ≠ 0)
    {deg : ℕ} {p : MPoly d r} (hp : IsPureMultilinearHomog c deg p) :
    IsPureMultilinearHomog (m * c) (deg + 1) (mulLastVar hd m p) := by
  refine ⟨?_, fun u hu => ?_⟩
  · intro h0
    have hex : ∃ v, p v ≠ 0 := by by_contra h; push Not at h; exact hp.1 (funext h)
    obtain ⟨v, hv⟩ := hex
    have := congrFun h0 (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩)
    simp only [mulLastVar, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, Pi.zero_apply,
      mul_eq_zero] at this
    rcases this with hm0 | hv0
    · exact hm hm0
    · exact hv hv0
  · have hlast : (u (Fin.last r)).val = 1 := by
      by_contra hne; exact hu (by simp [mulLastVar, hne])
    have hpv : p (fun k => u (Fin.castSucc k)) ≠ 0 := by
      intro h0; exact hu (by simp [mulLastVar, hlast, h0])
    obtain ⟨h1, h2, h3⟩ := hp.2 _ hpv
    refine ⟨fun k => ?_, ?_, ?_⟩
    · cases k using Fin.lastCases with
      | last => omega
      | cast j => exact h1 j
    · rw [Fin.sum_univ_castSucc, hlast, h2]
    · simp only [mulLastVar, hlast, if_true]; exact mul_dvd_mul_left m h3

lemma isPureMultilinearHomog_mulLastVar_add_embed {d r : ℕ} (hd : 1 ≤ d) {c₁ m : ℤ} (hm : m ≠ 0)
    {deg : ℕ} {p₁ p₂ : MPoly d r}
    (hp₁ : IsPureMultilinearHomog c₁ deg p₁)
    (hp₂ : IsPureMultilinearHomog (m * c₁) (deg + 1) p₂) :
    IsPureMultilinearHomog (m * c₁) (deg + 1) (mulLastVar hd m p₁ + embedMPoly p₂) := by
  have hm1 := isPureMultilinearHomog_mulLastVar hd hm hp₁
  have hm2 := isPureMultilinearHomog_embed hp₂
  refine ⟨?_, fun u hu => ?_⟩
  · intro h0
    have hex : ∃ v, p₁ v ≠ 0 := by by_contra h; push Not at h; exact hp₁.1 (funext h)
    obtain ⟨v, hv⟩ := hex
    have := congrFun h0 (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨1, by omega⟩)
    simp only [Pi.add_apply, mulLastVar, embedMPoly, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte,
      Nat.one_ne_zero, add_zero, Pi.zero_apply, mul_eq_zero] at this
    rcases this with hm0 | hv0
    · exact hm hm0
    · exact hv hv0
  · by_cases hlast0 : (u (Fin.last r)).val = 0
    · have hml : mulLastVar hd m p₁ u = 0 := by simp [mulLastVar, hlast0]
      have hu2 : embedMPoly p₂ u ≠ 0 := by simpa [Pi.add_apply, hml] using hu
      obtain ⟨h1, h2, h3⟩ := hm2.2 u hu2
      exact ⟨h1, h2, by simp [Pi.add_apply, hml, h3]⟩
    · have hem : embedMPoly p₂ u = 0 := by simp [embedMPoly, hlast0]
      have hu1 : mulLastVar hd m p₁ u ≠ 0 := by simpa [Pi.add_apply, hem] using hu
      obtain ⟨h1, h2, h3⟩ := hm1.2 u hu1
      exact ⟨h1, h2, by simp [Pi.add_apply, hem, h3]⟩

lemma factorial_div_mul_eq {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ((k : ℤ) * (((d.factorial / k.factorial : ℕ) : ℤ))) = ((d.factorial / (k - 1).factorial : ℕ) : ℤ) := by
  have hfac : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hdvd : k.factorial ∣ d.factorial := Nat.factorial_dvd_factorial hkd
  have hdvd' : (k - 1).factorial ∣ d.factorial := Nat.factorial_dvd_factorial (by omega)
  have hnat : k * (d.factorial / k.factorial) = d.factorial / (k - 1).factorial := by
    have h1 : (k - 1).factorial * (k * (d.factorial / k.factorial)) = d.factorial := by
      calc (k - 1).factorial * (k * (d.factorial / k.factorial))
          = (k * (k - 1).factorial) * (d.factorial / k.factorial) := by ring
        _ = k.factorial * (d.factorial / k.factorial) := by rw [← hfac]
        _ = d.factorial := Nat.mul_div_cancel' hdvd
    have h2 : (k - 1).factorial * (d.factorial / (k - 1).factorial) = d.factorial :=
      Nat.mul_div_cancel' hdvd'
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k - 1)) (h1.trans h2.symm)
  exact_mod_cast hnat

/-- Core descendancy invariant for a normal 1D family `Q : Fin s → ZPoly d r` descending from
    distinct-degree polynomials with unique top degree `d` and leading coefficient `c_top ≠ 0`. -/
structure DescendsFrom (d : ℕ) (c_top : ℤ) {r s : ℕ} (Q : Fin s → ZPoly d r) : Prop where
  hs : 1 ≤ s
  hc : c_top ≠ 0
  nonzero : ∀ j : Fin s, Q j ≠ 0
  injective : Function.Injective Q
  max_deg : ∀ j : Fin s, degZ (Q j) ≤ degZ (Q ⟨0, hs⟩)
  lead_zero : IsPureMultilinearHomog (((d.factorial / (degZ (Q ⟨0, hs⟩)).factorial : ℕ) : ℤ) * c_top)
      (d - degZ (Q ⟨0, hs⟩)) (leadZ (Q ⟨0, hs⟩))
  lead_diff : ∀ j : Fin s, j ≠ ⟨0, hs⟩ →
      IsPureMultilinearHomog (((d.factorial / (degZ (Q ⟨0, hs⟩ - Q j)).factorial : ℕ) : ℤ) * c_top)
        (d - degZ (Q ⟨0, hs⟩ - Q j)) (leadZ (Q ⟨0, hs⟩ - Q j))

/-! ## Section 2: `vdC` Family Transform, Descendancy Preservation, and Termination -/

/-- Helper: given a `Q : Fin s → ZPoly d r` with `2 ≤ degZ (Q 0)` and `m : Fin s`, construct
    the deduplicated nonzero family `∂_m Q` as a `List (ZPoly d (r + 1))` with
    `sigmaZ (Q 0) - embedZ (Q m)` at the head! -/
noncomputable def vdcStepList {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) (m : Fin s) :
    List (ZPoly d (r + 1)) :=
  let q0 : ZPoly d (r + 1) := sigmaZ (Q ⟨0, hs⟩) - embedZ (Q m)
  let raw : List (ZPoly d (r + 1)) :=
    (List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
    (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))
  q0 :: (raw.filter (fun p => decide (p ≠ 0 ∧ p ≠ q0))).dedup

lemma vdcStepList_nodup {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) (m : Fin s) :
    (vdcStepList hs Q m).Nodup := by
  unfold vdcStepList
  dsimp only
  rw [List.nodup_cons]
  refine ⟨?_, List.nodup_dedup _⟩
  intro hmem
  rw [List.mem_dedup, List.mem_filter] at hmem
  have := of_decide_eq_true hmem.2
  exact this.2 rfl

lemma vdcStepList_length_le {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) (m : Fin s) :
    (vdcStepList hs Q m).length ≤ 2 * s := by
  unfold vdcStepList
  dsimp only
  let q0 : ZPoly d (r + 1) := sigmaZ (Q ⟨0, hs⟩) - embedZ (Q m)
  let raw := (List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
    (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))
  -- Both `q0` (from `j = 0` in first half) and `0` (from `j = m` in second half) are dropped by filter!
  have hq0_mem : q0 ∈ raw := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨0, hs⟩, List.mem_finRange _, rfl⟩
  have hraw_len : raw.length = 2 * s := by simp [raw]; ring
  have hsub : (raw.filter (fun p => decide (p ≠ 0 ∧ p ≠ q0))).dedup.length ≤ raw.length - 1 := by
    have h1 := (List.dedup_sublist (l := raw.filter (fun p => decide (p ≠ 0 ∧ p ≠ q0)))).length_le
    -- Since `q0 ∈ raw` and `decide (q0 ≠ 0 ∧ q0 ≠ q0) = false`, `filter.length < raw.length`!
    have hlt : (raw.filter (fun p => decide (p ≠ 0 ∧ p ≠ q0))).length < raw.length := by
      have hne_all : ¬ ∀ x ∈ raw, decide (x ≠ 0 ∧ x ≠ q0) = true := by
        intro hall
        have := of_decide_eq_true (hall q0 hq0_mem)
        exact this.2 rfl
      exact List.length_filter_lt_length_iff_exists.mpr ⟨q0, hq0_mem, by simp⟩
    omega
  simp only [List.length_cons]
  dsimp only [q0, raw] at hsub hraw_len ⊢
  omega

/-- Key non-collision: `sigmaZ (Q 0) - embedZ (Q m)` is distinct from EVERY other shifted/unshifted
    polynomial when `2 ≤ degZ (Q 0)` and `Q` is injective! -/
lemma sigmaZ_head_distinct {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r} (hD : DescendsFrom d c_top Q)
    (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s) :
    (∀ j : Fin s, j ≠ ⟨0, hD.hs⟩ → sigmaZ (Q j) - embedZ (Q m) ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) ∧
    (∀ j : Fin s, embedZ (Q j) - embedZ (Q m) ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) := by
  have heval0 : ∀ (q : ZPoly d r) (l : Fin d) (v : Fin r → Fin (d + 1)),
      sigmaZ q l (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩) = q l v := by
    intro q l v
    simp only [sigmaZ, Fin.snoc_last, Fin.snoc_castSucc, add_zero, l.isLt, ↓reduceDIte,
      Nat.choose_self, Nat.cast_one, one_mul]
  constructor
  · intro j hj heq
    have hsq : sigmaZ (Q j) = sigmaZ (Q ⟨0, hD.hs⟩) := sub_left_inj.mp heq
    apply hj
    apply hD.injective
    ext l v
    have h1 := congrFun (congrFun hsq l) (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩)
    rwa [heval0, heval0] at h1
  · intro j heq
    have hsq : embedZ (Q j) = sigmaZ (Q ⟨0, hD.hs⟩) := sub_left_inj.mp heq
    by_cases hj : j = ⟨0, hD.hs⟩
    · subst hj
      have h0 : sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q ⟨0, hD.hs⟩) = 0 := sub_eq_zero.mpr hsq.symm
      have hd1 := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
      rw [h0, (degZ_eq_zero_iff 0).mpr rfl] at hd1
      omega
    · apply hj
      apply hD.injective
      ext l v
      have h1 := congrFun (congrFun hsq l) (Fin.snoc (α := fun _ => Fin (d + 1)) v ⟨0, Nat.succ_pos d⟩)
      simp only [embedZ, embedMPoly, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte] at h1
      rwa [heval0] at h1

lemma vdcStepList_length_ge_two {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFrom d c_top Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (hs2 : 2 ≤ s) (m : Fin s) :
    2 ≤ (vdcStepList hD.hs Q m).length := by
  let j : Fin s := if m.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hjm : j ≠ m := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [j] at hv
    split_ifs at hv <;> (dsimp only at hv; omega)
  let p : ZPoly d (r + 1) := embedZ (Q j) - embedZ (Q m)
  have hp0 : p ≠ 0 := fun h0 => hjm (hD.injective (embedZ_injective (sub_eq_zero.mp h0)))
  have hpq : p ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := (sigmaZ_head_distinct hD hdeg2 m).2 j
  unfold vdcStepList
  dsimp only
  simp only [List.length_cons]
  have hmem : p ∈ ((List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
      (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))).filter
        (fun x => decide (x ≠ 0 ∧ x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m))) := by
    rw [List.mem_filter]
    refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩),
      decide_eq_true ⟨hp0, hpq⟩⟩
  have hmem' : p ∈ (((List.finRange s).map (fun j => sigmaZ (Q j) - embedZ (Q m)) ++
      (List.finRange s).map (fun j => embedZ (Q j) - embedZ (Q m))).filter
        (fun x => decide (x ≠ 0 ∧ x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)))).dedup :=
    List.mem_dedup.mpr hmem
  have hpos := List.length_pos_of_mem hmem'
  omega

/-- Pure `IsPureMultilinearHomog` closure for `(sigmaZ (Q 0) - embedZ (Q j))` (covering BOTH `q' = 0` via `j = m`
    and `q' = embedZ (Q j) - embedZ (Q m)`!). -/
lemma lead_sigmaZ_sub_embedZ_desc {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFrom d c_top Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (j : Fin s) :
    sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j) ≠ 0 ∧
    IsPureMultilinearHomog
      (((d.factorial / (degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j))).factorial : ℕ) : ℤ) * c_top)
      (d - degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j)))
      (leadZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j))) := by
  set q0 := Q ⟨0, hD.hs⟩ with hq0_def
  set d1 := degZ q0 with hd1_def
  have hd1_ge2 : 2 ≤ d1 := hdeg2
  have hd1_le : d1 ≤ d := degZ_le q0
  have hsplit : sigmaZ q0 - embedZ (Q j) = (sigmaZ q0 - embedZ q0) + embedZ (q0 - Q j) := by
    ext l u; simp [embedZ, embedMPoly_sub]
  have hT1 := degZ_leadZ_sigmaZ_sub_embedZ hdeg2
  have hT1_deg : degZ (sigmaZ q0 - embedZ q0) = d1 - 1 := hT1.1
  have hT1_pure : IsPureMultilinearHomog
      (((d.factorial / (d1 - 1).factorial : ℕ) : ℤ) * c_top) (d - (d1 - 1))
      (leadZ (sigmaZ q0 - embedZ q0)) := by
    rw [hT1.2]
    have hmul := isPureMultilinearHomog_mulLastVar (by omega : 1 ≤ d) (by omega : (d1 : ℤ) ≠ 0) hD.lead_zero
    have hcoef : (d1 : ℤ) * ((((d.factorial / d1.factorial : ℕ) : ℤ)) * c_top) =
        (((d.factorial / (d1 - 1).factorial : ℕ) : ℤ)) * c_top := by
      rw [← mul_assoc, factorial_div_mul_eq (by omega) hd1_le]
    have hdeg_eq : d - d1 + 1 = d - (d1 - 1) := by omega
    rwa [hcoef, hdeg_eq] at hmul
  -- Check cases on `j = 0` vs `j ≠ 0`!
  by_cases hj0 : j = ⟨0, hD.hs⟩
  · subst hj0
    have hne : sigmaZ q0 - embedZ q0 ≠ 0 := by
      intro h0; have := hT1_deg; rw [h0, (degZ_eq_zero_iff 0).mpr rfl] at this; omega
    refine ⟨hne, ?_⟩
    rw [hT1_deg]
    exact hT1_pure
  · have hdiff_ne : q0 - Q j ≠ 0 := sub_ne_zero.mpr fun h => hj0 (hD.injective h.symm)
    set d1j := degZ (q0 - Q j) with hd1j_def
    have hd1j_pos : 1 ≤ d1j := (degZ_pos_iff _).mpr hdiff_ne
    have hd1j_le : d1j ≤ d1 := by
      by_contra hgt; push Not at hgt
      have hpos : 1 ≤ degZ (q0 - Q j) := hd1j_pos
      have hneL := leadZ_ne_zero_of_ne_zero hdiff_ne
      unfold leadZ at hneL
      simp only [eq_true hpos, ↓reduceDIte] at hneL
      have h0a : q0 ⟨degZ (q0 - Q j) - 1, by have := degZ_le (q0 - Q j); omega⟩ = 0 :=
        coeff_eq_zero_of_gt_degZ q0 (by dsimp only; rw [← hd1_def, ← hd1j_def]; omega)
      have h0b : Q j ⟨degZ (q0 - Q j) - 1, by have := degZ_le (q0 - Q j); omega⟩ = 0 :=
        coeff_eq_zero_of_gt_degZ (Q j) (by have hmj := hD.max_deg j; dsimp only; rw [← hd1j_def]; change degZ (Q j) < d1j - 1 + 1; rw [← hq0_def, ← hd1_def] at hmj; omega)
      simp only [Pi.sub_apply, h0a, h0b, sub_zero] at hneL
      exact hneL rfl
    have hT2_deg : degZ (embedZ (q0 - Q j)) = d1j := degZ_embed _
    have hT2_lead : leadZ (embedZ (q0 - Q j)) = embedMPoly (leadZ (q0 - Q j)) := leadZ_embed _
    -- Compare `d1j` against `d1 - 1` (`d1j = d1`, `d1j < d1 - 1`, or `d1j = d1 - 1`)!
    by_cases htop : d1j = d1
    · -- Subcase B1: `d1j = d1 > d1 - 1`, so `embedZ (q0 - Q j)` dominates!
      let k : Fin d := ⟨d1 - 1, by omega⟩
      have hk_eq : (sigmaZ q0 - embedZ (Q j)) k = embedMPoly (leadZ (q0 - Q j)) := by
        rw [hsplit, Pi.add_apply]
        have h10 : (sigmaZ q0 - embedZ q0) k = 0 :=
          coeff_eq_zero_of_gt_degZ _ (by rw [hT1_deg]; dsimp only [k]; omega)
        rw [h10, zero_add]
        unfold embedZ leadZ
        have hpos1 : 1 ≤ degZ (q0 - Q j) := hd1j_pos
        simp only [eq_true hpos1, ↓reduceDIte]
        exact congrArg (fun idx => embedMPoly ((q0 - Q j) idx)) (Fin.ext (by dsimp only [k]; exact congrArg (· - 1) htop.symm))
      have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by
        rw [hk_eq]; intro h0
        exact leadZ_ne_zero_of_ne_zero hdiff_ne (embedMPoly_injective (h0.trans embedMPoly_zero.symm))
      have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
        intro i hi
        rw [hsplit, Pi.add_apply]
        have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
        have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
        rw [h10, h20, add_zero]
      have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
      have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1j := by rw [hd_eq]; dsimp only [k]; omega
      refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
      rw [hdeg_val, hl_eq, hk_eq]
      exact isPureMultilinearHomog_embed (hD.lead_diff j hj0)
    · by_cases hlt : d1j < d1 - 1
      · -- Subcase B2: `d1j < d1 - 1`, so `sigmaZ q0 - embedZ q0` dominates!
        let k : Fin d := ⟨d1 - 2, by omega⟩
        have hk_eq : (sigmaZ q0 - embedZ (Q j)) k = leadZ (sigmaZ q0 - embedZ q0) := by
          rw [hsplit, Pi.add_apply]
          have h20 : embedZ (q0 - Q j) k = 0 :=
            coeff_eq_zero_of_gt_degZ _ (by rw [hT2_deg]; dsimp only [k]; omega)
          rw [h20, add_zero]
          unfold leadZ
          have hpos1 : 1 ≤ degZ (sigmaZ q0 - embedZ q0) := by rw [hT1_deg]; omega
          simp only [eq_true hpos1, ↓reduceDIte]
          exact congrArg (sigmaZ q0 - embedZ q0) (Fin.ext (by dsimp only [k]; rw [hT1_deg]; omega))
        have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by rw [hk_eq]; exact hT1_pure.1
        have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
          intro i hi
          rw [hsplit, Pi.add_apply]
          have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
          have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
          rw [h10, h20, add_zero]
        have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
        have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1 - 1 := by rw [hd_eq]; dsimp only [k]; omega
        refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
        rw [hdeg_val, hl_eq, hk_eq]
        exact hT1_pure
      · -- Subcase B3: `d1j = d1 - 1`, disjoint supports on `u (last) = 1` vs `u (last) = 0`!
        have heq_d : d1j = d1 - 1 := by omega
        let k : Fin d := ⟨d1 - 2, by omega⟩
        have hk_eq : (sigmaZ q0 - embedZ (Q j)) k =
            mulLastVar (by omega) (d1 : ℤ) (leadZ q0) + embedMPoly (leadZ (q0 - Q j)) := by
          rw [hsplit, Pi.add_apply]
          have h1 : (sigmaZ q0 - embedZ q0) k = leadZ (sigmaZ q0 - embedZ q0) := by
            unfold leadZ
            have hpos1 : 1 ≤ degZ (sigmaZ q0 - embedZ q0) := by rw [hT1_deg]; omega
            simp only [eq_true hpos1, ↓reduceDIte]
            exact congrArg (sigmaZ q0 - embedZ q0) (Fin.ext (by dsimp only [k]; rw [hT1_deg]; omega))
          have h2 : embedZ (q0 - Q j) k = embedMPoly (leadZ (q0 - Q j)) := by
            unfold embedZ leadZ
            have hpos2 : 1 ≤ degZ (q0 - Q j) := hd1j_pos
            simp only [eq_true hpos2, ↓reduceDIte]
            exact congrArg (fun idx => embedMPoly ((q0 - Q j) idx)) (Fin.ext (by dsimp only [k]; omega))
          rw [h1, hT1.2, h2]
        have hcoef : (d1 : ℤ) * ((((d.factorial / d1.factorial : ℕ) : ℤ)) * c_top) =
            (((d.factorial / (d1 - 1).factorial : ℕ) : ℤ)) * c_top := by
          rw [← mul_assoc, factorial_div_mul_eq (by omega) hd1_le]
        have hp2 := hD.lead_diff j hj0
        have hp2' : IsPureMultilinearHomog
            ((d1 : ℤ) * ((((d.factorial / d1.factorial : ℕ) : ℤ)) * c_top))
            ((d - d1) + 1) (leadZ (q0 - Q j)) := by
          rw [hcoef, show d - d1 + 1 = d - d1j by omega, ← heq_d]
          exact hp2
        have hsum_pure := isPureMultilinearHomog_mulLastVar_add_embed (by omega : 1 ≤ d)
          (by omega : (d1 : ℤ) ≠ 0) hD.lead_zero hp2'
        have hk_ne : (sigmaZ q0 - embedZ (Q j)) k ≠ 0 := by rw [hk_eq]; exact hsum_pure.1
        have hgt_k : ∀ i : Fin d, k.val < i.val → (sigmaZ q0 - embedZ (Q j)) i = 0 := by
          intro i hi
          rw [hsplit, Pi.add_apply]
          have h10 := coeff_eq_zero_of_gt_degZ (sigmaZ q0 - embedZ q0) (i := i) (by rw [hT1_deg]; dsimp only [k] at hi; omega)
          have h20 := coeff_eq_zero_of_gt_degZ (embedZ (q0 - Q j)) (i := i) (by rw [hT2_deg]; dsimp only [k] at hi; omega)
          rw [h10, h20, add_zero]
        have ⟨hd_eq, hl_eq⟩ := degZ_eq_of_coeff hk_ne hgt_k
        have hdeg_val : degZ (sigmaZ q0 - embedZ (Q j)) = d1 - 1 := by rw [hd_eq]; dsimp only [k]; omega
        refine ⟨(degZ_pos_iff _).mp (by omega), ?_⟩
        rw [hdeg_val, hl_eq, hk_eq]
        rw [hcoef, show d - d1 + 1 = d - (d1 - 1) by omega] at hsum_pure
        exact hsum_pure

/-- `∂_m Q` preserves `DescendsFrom d c_top` whenever `degZ (Q 0) ≥ 2` and `degZ (sigmaZ (Q 0) - embedZ (Q m))`
    is maximal among all elements of `∂_m Q`! -/
lemma vdcStepList_descends {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFrom d c_top Q) (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s)
    (hmax : ∀ p ∈ vdcStepList hD.hs Q m, degZ p ≤ degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m))) :
    let L := vdcStepList hD.hs Q m
    DescendsFrom d c_top (fun i : Fin L.length => L.get i) := by
  intro L
  have hlen : 1 ≤ L.length := by simp [L, vdcStepList]
  have hget0 : L.get ⟨0, hlen⟩ = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := rfl
  have hhead := lead_sigmaZ_sub_embedZ_desc hD hdeg2 m
  refine ⟨hlen, hD.hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    set x := L.get i
    have hmem : x ∈ vdcStepList hD.hs Q m := List.get_mem L i
    by_cases hi : i = ⟨0, hlen⟩
    · subst hi; rw [show x = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) from hget0]; exact hhead.1
    · unfold vdcStepList at hmem; dsimp only at hmem
      rw [List.mem_cons] at hmem
      rcases hmem with h0 | htail
      · rw [h0]; exact hhead.1
      · rw [List.mem_dedup, List.mem_filter] at htail
        exact (of_decide_eq_true htail.2).1
  · intro i₁ i₂ heq
    exact (List.nodup_iff_injective_get.mp (vdcStepList_nodup hD.hs Q m)) heq
  · intro i
    rw [hget0]
    exact hmax _ (List.get_mem L i)
  · rw [hget0]; exact hhead.2
  · intro i hi
    rw [hget0]
    set x := L.get i
    have hmem : x ∈ vdcStepList hD.hs Q m := List.get_mem L i
    have hne0 : x ≠ sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) := fun h =>
      hi ((List.nodup_iff_injective_get.mp (vdcStepList_nodup hD.hs Q m)) (h.trans hget0.symm))
    unfold vdcStepList at hmem; dsimp only at hmem
    rw [List.mem_cons] at hmem
    rcases hmem with h0 | htail
    · exact absurd h0 hne0
    · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
      rcases htail.1 with ⟨j, _, hjeq⟩ | ⟨j, _, hjeq⟩
      · -- Case A: `x = sigmaZ (Q j) - embedZ (Q m)` (`j ≠ 0`)!
        have hj0 : j ≠ ⟨0, hD.hs⟩ := fun h => hne0 (by rw [← hjeq, h])
        have hdiff_eq : (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) - x = sigmaZ (Q ⟨0, hD.hs⟩ - Q j) := by
          rw [← hjeq, sigmaZ_sub]; ring
        rw [hdiff_eq]
        have hsig := degZ_leadZ_sigmaZ (Q ⟨0, hD.hs⟩ - Q j)
        rw [hsig.1, hsig.2]
        exact isPureMultilinearHomog_embed (hD.lead_diff j hj0)
      · -- Case B: `x = embedZ (Q j) - embedZ (Q m)`!
        have hdiff_eq : (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) - x = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q j) := by
          rw [← hjeq]; ring
        rw [hdiff_eq]
        exact (lead_sigmaZ_sub_embedZ_desc hD hdeg2 j).2

/-- Set of distinct leading coefficients of degree-`l` polynomials in `Q`. -/
noncomputable def petLeadSet {d r s : ℕ} (Q : Fin s → ZPoly d r) (l : ℕ) : Finset (MPoly d r) :=
  (Finset.univ.filter (fun j : Fin s => degZ (Q j) = l)).image (fun j => leadZ (Q j))

/-- Degree and leading coefficient of `p - q` when `degZ q < degZ p`. -/
lemma degZ_leadZ_sub_of_lt {d r : ℕ} {p q : ZPoly d r} (hlt : degZ q < degZ p) :
    degZ (p - q) = degZ p ∧ leadZ (p - q) = leadZ p := by
  have hp_pos : 1 ≤ degZ p := by omega
  have hp_le : degZ p ≤ d := degZ_le p
  let k : Fin d := ⟨degZ p - 1, by omega⟩
  have hk_eq : (p - q) k = leadZ p := by
    simp only [Pi.sub_apply]
    have hq0 : q k = 0 := coeff_eq_zero_of_gt_degZ q (by dsimp only [k]; omega)
    rw [hq0, sub_zero]
    unfold leadZ
    simp only [eq_true hp_pos, ↓reduceDIte]
    rfl
  have hk_ne : (p - q) k ≠ 0 := by
    rw [hk_eq]
    exact leadZ_ne_zero_of_ne_zero ((degZ_pos_iff p).mp hp_pos)
  have hgt : ∀ j : Fin d, k.val < j.val → (p - q) j = 0 := by
    intro j hj
    simp only [Pi.sub_apply]
    rw [coeff_eq_zero_of_gt_degZ p (by dsimp only [k] at hj; omega),
      coeff_eq_zero_of_gt_degZ q (by dsimp only [k] at hj; omega), sub_self]
  have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
  exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

/-- Upper bound `degZ (p - q) ≤ max (degZ p) (degZ q)`. -/
lemma degZ_sub_le_max {d r : ℕ} (p q : ZPoly d r) : degZ (p - q) ≤ max (degZ p) (degZ q) := by
  by_contra hgt; push Not at hgt
  have hpos : 1 ≤ degZ (p - q) := by omega
  have hne := leadZ_ne_zero_of_ne_zero ((degZ_pos_iff _).mp hpos)
  unfold leadZ at hne
  simp only [eq_true hpos, ↓reduceDIte] at hne
  have hp0 : p ⟨degZ (p - q) - 1, by have := degZ_le (p - q); omega⟩ = 0 :=
    coeff_eq_zero_of_gt_degZ p (by have := le_max_left (degZ p) (degZ q); dsimp only; omega)
  have hq0 : q ⟨degZ (p - q) - 1, by have := degZ_le (p - q); omega⟩ = 0 :=
    coeff_eq_zero_of_gt_degZ q (by have := le_max_right (degZ p) (degZ q); dsimp only; omega)
  simp only [Pi.sub_apply, hp0, hq0, sub_self] at hne
  exact hne rfl

/-- When `degZ p = degZ q = e ≥ 1` and `leadZ p ≠ leadZ q`, `p - q` has degree `e` and leading coeff `leadZ p - leadZ q`. -/
lemma degZ_leadZ_sub_of_eq_ne {d r : ℕ} {p q : ZPoly d r} {e : ℕ} (he : 1 ≤ e)
    (hp : degZ p = e) (hq : degZ q = e) (hne : leadZ p ≠ leadZ q) :
    degZ (p - q) = e ∧ leadZ (p - q) = leadZ p - leadZ q := by
  have he_le : e ≤ d := hp ▸ degZ_le p
  let k : Fin d := ⟨e - 1, by omega⟩
  have hk_eq : (p - q) k = leadZ p - leadZ q := by
    simp only [Pi.sub_apply]
    unfold leadZ
    have hpos_p : 1 ≤ degZ p := by omega
    have hpos_q : 1 ≤ degZ q := by omega
    simp only [eq_true hpos_p, eq_true hpos_q, ↓reduceDIte]
    have h1 : p k = p ⟨degZ p - 1, by have := degZ_le p; omega⟩ :=
      congrArg p (Fin.ext (by dsimp only [k]; omega))
    have h2 : q k = q ⟨degZ q - 1, by have := degZ_le q; omega⟩ :=
      congrArg q (Fin.ext (by dsimp only [k]; omega))
    rw [h1, h2]
  have hk_ne : (p - q) k ≠ 0 := by rw [hk_eq]; exact sub_ne_zero.mpr hne
  have hgt : ∀ j : Fin d, k.val < j.val → (p - q) j = 0 := by
    intro j hj
    simp only [Pi.sub_apply]
    rw [coeff_eq_zero_of_gt_degZ p (by rw [hp]; dsimp only [k] at hj; omega),
      coeff_eq_zero_of_gt_degZ q (by rw [hq]; dsimp only [k] at hj; omega), sub_self]
  have ⟨hd, hl⟩ := degZ_eq_of_coeff hk_ne hgt
  exact ⟨by dsimp only [k] at hd; omega, hl.trans hk_eq⟩

/-- When `degZ p = degZ q = e ≥ 1` and `leadZ p = leadZ q`, `degZ (p - q) < e`. -/
lemma degZ_sub_lt_of_eq_lead {d r : ℕ} {p q : ZPoly d r} {e : ℕ} (he : 1 ≤ e)
    (hp : degZ p = e) (hq : degZ q = e) (heq : leadZ p = leadZ q) :
    degZ (p - q) < e := by
  have hle : degZ (p - q) ≤ e := (degZ_sub_le_max p q).trans (by rw [hp, hq, max_self])
  by_contra hge; push Not at hge
  have hdeg : degZ (p - q) = e := le_antisymm hle hge
  have hpos_sub : 1 ≤ degZ (p - q) := by omega
  have hpos_p : 1 ≤ degZ p := by omega
  have hpos_q : 1 ≤ degZ q := by omega
  have hne := leadZ_ne_zero_of_ne_zero ((degZ_pos_iff _).mp hpos_sub)
  unfold leadZ at hne heq
  simp only [eq_true hpos_sub, eq_true hpos_p, eq_true hpos_q, ↓reduceDIte] at hne heq
  have h1 : p ⟨degZ (p - q) - 1, by have := degZ_le (p - q); omega⟩ =
      p ⟨degZ p - 1, by have := degZ_le p; omega⟩ := congrArg p (Fin.ext (by dsimp only; omega))
  have h2 : q ⟨degZ (p - q) - 1, by have := degZ_le (p - q); omega⟩ =
      q ⟨degZ q - 1, by have := degZ_le q; omega⟩ := congrArg q (Fin.ext (by dsimp only; omega))
  simp only [Pi.sub_apply, h1, h2, heq, sub_self] at hne
  exact hne rfl

/-- Effect of `vdcStepList` on `petLeadSet` for degrees `> degZ (Q m)` and `= degZ (Q m)`. -/
lemma vdcStepList_petLeadSet {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFrom d c_top Q) (m : Fin s)
    (hmin : ∀ j : Fin s, degZ (Q m) ≤ degZ (Q j)) :
    let L := vdcStepList hD.hs Q m
    let Q' : Fin L.length → ZPoly d (r + 1) := fun i => L.get i
    (∀ e : ℕ, degZ (Q m) < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
    (petLeadSet Q' (degZ (Q m))).card ≤ (petLeadSet Q (degZ (Q m))).card - 1 := by
  intro L Q'
  have hdm_pos : 1 ≤ degZ (Q m) := (degZ_pos_iff _).mpr (hD.nonzero m)
  have hmem_iff : ∀ p : ZPoly d (r + 1), p ∈ L ↔
      p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) ∨
      (p ≠ 0 ∧ ∃ j : Fin s, p = sigmaZ (Q j) - embedZ (Q m) ∨ p = embedZ (Q j) - embedZ (Q m)) := by
    intro p
    dsimp only [L, vdcStepList]
    rw [List.mem_cons, List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (rfl | ⟨(⟨j, _, rfl⟩ | ⟨j, _, rfl⟩), hp⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(of_decide_eq_true hp).1, j, Or.inl rfl⟩
      · exact Or.inr ⟨(of_decide_eq_true hp).1, j, Or.inr rfl⟩
    · rintro (rfl | ⟨hp0, j, hjeq | hjeq⟩)
      · exact Or.inl rfl
      · by_cases hq0 : p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
        · exact Or.inl hq0
        · exact Or.inr ⟨Or.inl ⟨j, List.mem_finRange j, hjeq.symm⟩, decide_eq_true ⟨hp0, hq0⟩⟩
      · by_cases hq0 : p = sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
        · exact Or.inl hq0
        · exact Or.inr ⟨Or.inr ⟨j, List.mem_finRange j, hjeq.symm⟩, decide_eq_true ⟨hp0, hq0⟩⟩
  -- Helper: classify `degZ` and `leadZ` of `sigmaZ (Q j) - embedZ (Q m)` and `embedZ (Q j) - embedZ (Q m)`!
  have hpiece : ∀ (p : ZPoly d (r + 1)) (j : Fin s),
      (p = sigmaZ (Q j) - embedZ (Q m) ∨ p = embedZ (Q j) - embedZ (Q m)) →
      (degZ (Q m) < degZ (Q j) → degZ p = degZ (Q j) ∧ leadZ p = embedMPoly (leadZ (Q j))) ∧
      (degZ (Q j) = degZ (Q m) →
        (leadZ (Q j) = leadZ (Q m) → degZ p < degZ (Q m)) ∧
        (leadZ (Q j) ≠ leadZ (Q m) → degZ p = degZ (Q m) ∧ leadZ p = embedMPoly (leadZ (Q j) - leadZ (Q m)))) := by
    intro p j hpj
    have hdeg_s : degZ (sigmaZ (Q j)) = degZ (Q j) := (degZ_leadZ_sigmaZ (Q j)).1
    have hlead_s : leadZ (sigmaZ (Q j)) = embedMPoly (leadZ (Q j)) := (degZ_leadZ_sigmaZ (Q j)).2
    have hdeg_e : degZ (embedZ (Q j)) = degZ (Q j) := degZ_embed (Q j)
    have hlead_e : leadZ (embedZ (Q j)) = embedMPoly (leadZ (Q j)) := leadZ_embed (Q j)
    have hdeg_m : degZ (embedZ (Q m)) = degZ (Q m) := degZ_embed (Q m)
    have hlead_m : leadZ (embedZ (Q m)) = embedMPoly (leadZ (Q m)) := leadZ_embed (Q m)
    rcases hpj with rfl | rfl
    · refine ⟨fun hlt => ?_, fun heq => ⟨fun hle => ?_, fun hne => ?_⟩⟩
      · have h := degZ_leadZ_sub_of_lt (p := sigmaZ (Q j)) (q := embedZ (Q m)) (by omega)
        exact ⟨h.1.trans hdeg_s, h.2.trans hlead_s⟩
      · exact degZ_sub_lt_of_eq_lead hdm_pos (hdeg_s.trans heq) hdeg_m (by rw [hlead_s, hlead_m, hle])
      · have hne' : leadZ (sigmaZ (Q j)) ≠ leadZ (embedZ (Q m)) := by
          rw [hlead_s, hlead_m]; exact fun h => hne (embedMPoly_injective h)
        have h := degZ_leadZ_sub_of_eq_ne hdm_pos (hdeg_s.trans heq) hdeg_m hne'
        exact ⟨h.1, h.2.trans (by rw [hlead_s, hlead_m, embedMPoly_sub])⟩
    · refine ⟨fun hlt => ?_, fun heq => ⟨fun hle => ?_, fun hne => ?_⟩⟩
      · have h := degZ_leadZ_sub_of_lt (p := embedZ (Q j)) (q := embedZ (Q m)) (by omega)
        exact ⟨h.1.trans hdeg_e, h.2.trans hlead_e⟩
      · exact degZ_sub_lt_of_eq_lead hdm_pos (hdeg_e.trans heq) hdeg_m (by rw [hlead_e, hlead_m, hle])
      · have hne' : leadZ (embedZ (Q j)) ≠ leadZ (embedZ (Q m)) := by
          rw [hlead_e, hlead_m]; exact fun h => hne (embedMPoly_injective h)
        have h := degZ_leadZ_sub_of_eq_ne hdm_pos (hdeg_e.trans heq) hdeg_m hne'
        exact ⟨h.1, h.2.trans (by rw [hlead_e, hlead_m, embedMPoly_sub])⟩
  constructor
  · intro e he
    have heq_set : petLeadSet Q' e = (petLeadSet Q e).image embedMPoly := by
      ext c
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi_deg, rfl⟩
        have hmem := (hmem_iff (Q' i)).mp (List.get_mem L i)
        have hex : ∃ j : Fin s, Q' i = sigmaZ (Q j) - embedZ (Q m) ∨ Q' i = embedZ (Q j) - embedZ (Q m) := by
          rcases hmem with h0 | ⟨_, j, hj⟩
          · exact ⟨⟨0, hD.hs⟩, Or.inl h0⟩
          · exact ⟨j, hj⟩
        obtain ⟨j, hj⟩ := hex
        have hmj := hmin j
        by_cases hgt : degZ (Q m) < degZ (Q j)
        · have hp := (hpiece (Q' i) j hj).1 hgt
          exact ⟨leadZ (Q j), ⟨j, by omega, rfl⟩, hp.2.symm⟩
        · have heqm : degZ (Q j) = degZ (Q m) := by omega
          by_cases hle : leadZ (Q j) = leadZ (Q m)
          · have := ((hpiece (Q' i) j hj).2 heqm).1 hle; omega
          · have := ((hpiece (Q' i) j hj).2 heqm).2 hle; omega
      · rintro ⟨c0, ⟨j, hj_deg, rfl⟩, rfl⟩
        have hp_info := (hpiece (sigmaZ (Q j) - embedZ (Q m)) j (Or.inl rfl)).1 (by omega)
        have hp_ne : sigmaZ (Q j) - embedZ (Q m) ≠ 0 := (degZ_pos_iff _).mp (by omega)
        have hp_mem : sigmaZ (Q j) - embedZ (Q m) ∈ L :=
          (hmem_iff _).mpr (Or.inr ⟨hp_ne, j, Or.inl rfl⟩)
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp_mem
        refine ⟨i, ?_, ?_⟩
        · change degZ (L.get i) = e; rw [hi, hp_info.1, hj_deg]
        · change leadZ (L.get i) = _; rw [hi, hp_info.2]
    rw [heq_set, Finset.card_image_of_injective _ embedMPoly_injective]
  · have hsub : petLeadSet Q' (degZ (Q m)) ⊆
        ((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).image (fun c => embedMPoly (c - leadZ (Q m))) := by
      intro c hc
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase] at hc ⊢
      rcases hc with ⟨i, hi_deg, rfl⟩
      have hmem := (hmem_iff (Q' i)).mp (List.get_mem L i)
      have hex : ∃ j : Fin s, Q' i = sigmaZ (Q j) - embedZ (Q m) ∨ Q' i = embedZ (Q j) - embedZ (Q m) := by
        rcases hmem with h0 | ⟨_, j, hj⟩
        · exact ⟨⟨0, hD.hs⟩, Or.inl h0⟩
        · exact ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hex
      have hmj := hmin j
      by_cases hgt : degZ (Q m) < degZ (Q j)
      · have hp := (hpiece (Q' i) j hj).1 hgt; omega
      · have heqm : degZ (Q j) = degZ (Q m) := by omega
        by_cases hle : leadZ (Q j) = leadZ (Q m)
        · have := ((hpiece (Q' i) j hj).2 heqm).1 hle; omega
        · have hp := ((hpiece (Q' i) j hj).2 heqm).2 hle
          exact ⟨leadZ (Q j), ⟨hle, j, heqm, rfl⟩, hp.2.symm⟩
    have hcm_mem : leadZ (Q m) ∈ petLeadSet Q (degZ (Q m)) := by
      simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨m, rfl, rfl⟩
    calc (petLeadSet Q' (degZ (Q m))).card
        ≤ (((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).image (fun c => embedMPoly (c - leadZ (Q m)))).card :=
          Finset.card_le_card hsub
      _ ≤ ((petLeadSet Q (degZ (Q m))).erase (leadZ (Q m))).card := Finset.card_image_le
      _ = (petLeadSet Q (degZ (Q m))).card - 1 := Finset.card_erase_of_mem hcm_mem

/-- A finite sequence of valid `vdC` family steps from `Q₁` to `Q₂`. -/
inductive PetPath (d : ℕ) (c_top : ℤ) :
    ∀ {r₁ s₁ r₂ s₂ : ℕ}, (Fin s₁ → ZPoly d r₁) → (Fin s₂ → ZPoly d r₂) → Type
  | nil {r s : ℕ} (Q : Fin s → ZPoly d r) : PetPath d c_top Q Q
  | step {r₁ s₁ r₂ s₂ : ℕ} {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
      (hD : DescendsFrom d c_top Q₁) (hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD.hs⟩)) (m : Fin s₁)
      (hmax : ∀ p ∈ vdcStepList hD.hs Q₁ m, degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD.hs⟩) - embedZ (Q₁ m)))
      (rest : PetPath d c_top
        (fun i : Fin (vdcStepList hD.hs Q₁ m).length => (vdcStepList hD.hs Q₁ m).get i) Q₂) :
      PetPath d c_top Q₁ Q₂

noncomputable def PetPath.trans {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂} {Q₃ : Fin s₃ → ZPoly d r₃} :
    PetPath d c_top Q₁ Q₂ → PetPath d c_top Q₂ Q₃ → PetPath d c_top Q₁ Q₃
  | .nil _, p2 => p2
  | .step hD hdeg2 m hmax rest, p2 => .step hD hdeg2 m hmax (rest.trans p2)

noncomputable def PetPath.len {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂} :
    PetPath d c_top Q₁ Q₂ → ℕ
  | .nil _ => 0
  | .step _ _ _ _ rest => rest.len + 1

lemma PetPath.len_trans {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ r₃ s₃ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂} {Q₃ : Fin s₃ → ZPoly d r₃}
    (p1 : PetPath d c_top Q₁ Q₂) (p2 : PetPath d c_top Q₂ Q₃) :
    (p1.trans p2).len = p1.len + p2.len := by
  induction p1 with
  | nil _ => simp [PetPath.trans, PetPath.len]
  | step _ _ _ _ _ ih => simp [PetPath.trans, PetPath.len, ih]; ring

lemma PetPath.r_eq {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
    (p : PetPath d c_top Q₁ Q₂) : r₂ = r₁ + p.len := by
  induction p with
  | nil _ => simp [PetPath.len]
  | step _ _ _ _ _ ih => simp [PetPath.len]; omega

lemma PetPath.s_le {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
    (p : PetPath d c_top Q₁ Q₂) : s₂ ≤ 2 ^ p.len * s₁ := by
  induction p with
  | nil _ => simp [PetPath.len]
  | @step _ _ _ _ Q₁' _ hD _ m _ rest ih =>
    simp only [PetPath.len, pow_succ]
    have hlen := vdcStepList_length_le hD.hs Q₁' m
    calc _ ≤ 2 ^ rest.len * (vdcStepList hD.hs Q₁' m).length := ih
      _ ≤ 2 ^ rest.len * (2 * _) := Nat.mul_le_mul_left _ hlen
      _ = 2 ^ rest.len * 2 * _ := by ring

lemma PetPath.s_ge_two {d : ℕ} {c_top : ℤ} {r₁ s₁ r₂ s₂ : ℕ}
    {Q₁ : Fin s₁ → ZPoly d r₁} {Q₂ : Fin s₂ → ZPoly d r₂}
    (p : PetPath d c_top Q₁ Q₂) : 2 ≤ s₁ → 2 ≤ s₂ := by
  induction p with
  | nil _ => intro h; exact h
  | @step _ _ _ _ _ _ hD hdeg2 m _ _ ih =>
    intro h2
    exact ih (vdcStepList_length_ge_two hD hdeg2 h2 m)

/-- Helper loop for `clearStepBound`: clears `w` remaining leading-coefficient classes of degree `b + 1`. -/
def clearStepLoop (prev : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, cur => prev cur
  | w + 1, cur =>
      let t1 := prev cur
      let s1 := 2 ^ (t1 + 1) * cur
      t1 + 1 + clearStepLoop prev w s1

/-- Explicit computable upper bound on steps to clear all polynomials of degree `≤ b` starting from size `≤ s`. -/
def clearStepBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, s => clearStepLoop (clearStepBound b) s s

/-- Helper loop for `petTotalStepBound`: clears `w` remaining top-degree classes of degree `k + 2`. -/
def petTotalStepLoop (k : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, cur => prev cur
  | w + 1, cur =>
      let t1 := clearStepBound (k + 1) cur
      let s1 := 2 ^ (t1 + 1) * cur
      t1 + 1 + petTotalStepLoop k prev w s1

/-- Explicit computable upper bound on steps to reduce a family of max degree `≤ k + 1` and size `≤ s` to linear. -/
def petTotalStepBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, s => petTotalStepLoop k (petTotalStepBound k) s s

lemma clearStepLoop_mono {prev : ℕ → ℕ} (hprev : ∀ c₁ c₂, c₁ ≤ c₂ → prev c₁ ≤ prev c₂) :
    ∀ (w₁ w₂ c₁ c₂ : ℕ), w₁ ≤ w₂ → c₁ ≤ c₂ → clearStepLoop prev w₁ c₁ ≤ clearStepLoop prev w₂ c₂ := by
  intro w₁
  induction w₁ with
  | zero =>
    intro w₂ c₁ c₂ _ hc
    cases w₂ with
    | zero => exact hprev c₁ c₂ hc
    | succ w₂' =>
      simp only [clearStepLoop]
      have h1 := hprev c₁ c₂ hc
      omega
  | succ w₁' ih =>
    intro w₂ c₁ c₂ hw hc
    cases w₂ with
    | zero => omega
    | succ w₂' =>
      simp only [clearStepLoop]
      have ht1 := hprev c₁ c₂ hc
      have hs1 : 2 ^ (prev c₁ + 1) * c₁ ≤ 2 ^ (prev c₂ + 1) * c₂ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)) hc
      have hrest := ih w₂' _ _ (by omega) hs1
      omega

lemma clearStepBound_mono_s : ∀ (b : ℕ) {s₁ s₂ : ℕ}, s₁ ≤ s₂ → clearStepBound b s₁ ≤ clearStepBound b s₂
  | 0, _, _, _ => by simp only [clearStepBound]; exact le_rfl
  | b + 1, _, _, hle => clearStepLoop_mono (fun _ _ hc => clearStepBound_mono_s b hc) _ _ _ _ hle hle

lemma petTotalStepLoop_mono (k : ℕ) {prev : ℕ → ℕ} (hprev : ∀ c₁ c₂, c₁ ≤ c₂ → prev c₁ ≤ prev c₂) :
    ∀ (w₁ w₂ c₁ c₂ : ℕ), w₁ ≤ w₂ → c₁ ≤ c₂ → petTotalStepLoop k prev w₁ c₁ ≤ petTotalStepLoop k prev w₂ c₂ := by
  intro w₁
  induction w₁ with
  | zero =>
    intro w₂
    induction w₂ with
    | zero => intro c₁ c₂ _ hc; exact hprev c₁ c₂ hc
    | succ w₂' ihw =>
      intro c₁ c₂ _ hc
      simp only [petTotalStepLoop]
      have hle_c : c₁ ≤ 2 ^ (clearStepBound (k + 1) c₂ + 1) * c₂ :=
        hc.trans (Nat.le_mul_of_pos_left c₂ (Nat.pow_pos (by norm_num : 0 < 2)))
      have h1 := ihw c₁ _ (Nat.zero_le _) hle_c
      simp only [petTotalStepLoop] at h1
      omega
  | succ w₁' ih =>
    intro w₂ c₁ c₂ hw hc
    cases w₂ with
    | zero => omega
    | succ w₂' =>
      simp only [petTotalStepLoop]
      have ht1 := clearStepBound_mono_s (k + 1) hc
      have hs1 : 2 ^ (clearStepBound (k + 1) c₁ + 1) * c₁ ≤ 2 ^ (clearStepBound (k + 1) c₂ + 1) * c₂ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)) hc
      have hrest := ih w₂' _ _ (by omega) hs1
      omega

lemma petTotalStepBound_mono_s : ∀ (k : ℕ) {s₁ s₂ : ℕ}, s₁ ≤ s₂ → petTotalStepBound k s₁ ≤ petTotalStepBound k s₂
  | 0, _, _, _ => by simp only [petTotalStepBound]; exact le_rfl
  | k + 1, _, _, hle => petTotalStepLoop_mono k (fun _ _ hc => petTotalStepBound_mono_s k hc) _ _ _ _ hle hle

/-- Clear all polynomials of degree `≤ b` (when `b < degZ (Q 0)`) without changing `petLeadSet` above `b`. -/
lemma pet_clear_below {d : ℕ} {c_top : ℤ} : ∀ (b : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
    (hD : DescendsFrom d c_top Q), b < degZ (Q ⟨0, hD.hs⟩) →
    ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (P : PetPath d c_top Q Q'),
      P.len ≤ clearStepBound b s ∧
      ∃ (hD' : DescendsFrom d c_top Q'),
        degZ (Q' ⟨0, hD'.hs⟩) = degZ (Q ⟨0, hD.hs⟩) ∧
        (∀ e : ℕ, b < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
        (∀ j : Fin s', b < degZ (Q' j)) := by
  intro b
  induction b with
  | zero =>
    intro r s Q hD _
    exact ⟨r, s, Q, .nil Q, by simp only [PetPath.len, clearStepBound, le_refl],
      hD, rfl, fun _ _ => rfl, fun j => (degZ_pos_iff _).mpr (hD.nonzero j)⟩
  | succ b ihb =>
    -- Inner induction on `w` with `(petLeadSet Q (b + 1)).card ≤ w`!
    suffices hloop : ∀ (w : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
        (hD : DescendsFrom d c_top Q), b + 1 < degZ (Q ⟨0, hD.hs⟩) →
        (petLeadSet Q (b + 1)).card ≤ w →
        ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (P : PetPath d c_top Q Q'),
          P.len ≤ clearStepLoop (clearStepBound b) w s ∧
          ∃ (hD' : DescendsFrom d c_top Q'),
            degZ (Q' ⟨0, hD'.hs⟩) = degZ (Q ⟨0, hD.hs⟩) ∧
            (∀ e : ℕ, b + 1 < e → (petLeadSet Q' e).card = (petLeadSet Q e).card) ∧
            (∀ j : Fin s', b + 1 < degZ (Q' j)) by
      intro r s Q hD hlt
      have hw_le : (petLeadSet Q (b + 1)).card ≤ s := by
        calc (petLeadSet Q (b + 1)).card
            ≤ (Finset.univ.filter (fun j : Fin s => degZ (Q j) = b + 1)).card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
          _ = s := Fintype.card_fin s
      simpa only [clearStepBound] using hloop s Q hD hlt hw_le
    intro w
    induction w with
    | zero =>
      intro r s Q hD hlt hw0
      obtain ⟨r', s', Q', P, hPlen, hD', hdeg', hlead', hgtb⟩ := ihb Q hD (by omega)
      refine ⟨r', s', Q', P, by simpa only [clearStepLoop] using hPlen,
        hD', hdeg', fun e he => hlead' e (by omega), fun j => ?_⟩
      have hgb := hgtb j
      by_contra hle; push Not at hle
      have heq : degZ (Q' j) = b + 1 := by omega
      have hmem : leadZ (Q' j) ∈ petLeadSet Q' (b + 1) := by
        simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j, heq, rfl⟩
      have hpos : 0 < (petLeadSet Q' (b + 1)).card := Finset.card_pos.mpr ⟨_, hmem⟩
      have hcard := hlead' (b + 1) (by omega)
      omega
    | succ w ihw =>
      intro r s Q hD hlt hw
      -- Step 1: clear below `b`!
      obtain ⟨r₁, s₁, Q₁, P₁, hP1len, hD₁, hdeg₁, hlead₁, hgtb₁⟩ := ihb Q hD (by omega)
      by_cases hzero : (petLeadSet Q₁ (b + 1)).card = 0
      · -- Already no degree `b + 1` polynomials!
        have hlen_le : P₁.len ≤ clearStepLoop (clearStepBound b) (w + 1) s := by
          simp only [clearStepLoop]; omega
        refine ⟨r₁, s₁, Q₁, P₁, hlen_le, hD₁, hdeg₁, fun e he => hlead₁ e (by omega), fun j => ?_⟩
        have hgb := hgtb₁ j
        by_contra hle; push Not at hle
        have heq : degZ (Q₁ j) = b + 1 := by omega
        have hmem : leadZ (Q₁ j) ∈ petLeadSet Q₁ (b + 1) := by
          simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, heq, rfl⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      · -- Pick `m : Fin s₁` with `degZ (Q₁ m) = b + 1` and apply 1 `vdC` step!
        have hne : (petLeadSet Q₁ (b + 1)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨_, hm_mem⟩ := hne
        simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
        obtain ⟨m, hm_deg, _⟩ := hm_mem
        have hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD₁.hs⟩) := by omega
        have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = degZ (Q₁ ⟨0, hD₁.hs⟩) := by
          have h := degZ_leadZ_sub_of_lt (p := sigmaZ (Q₁ ⟨0, hD₁.hs⟩)) (q := embedZ (Q₁ m))
            (by rw [(degZ_leadZ_sigmaZ _).1, degZ_embed]; omega)
          exact h.1.trans (degZ_leadZ_sigmaZ _).1
        have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
            degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
          intro p hp
          rw [hhead_deg]
          dsimp only [vdcStepList] at hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | htail
          · rw [hhead_deg]
          · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
            rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
            · refine (degZ_sub_le_max _ _).trans ?_
              rw [(degZ_leadZ_sigmaZ _).1, degZ_embed]
              exact max_le (hD₁.max_deg j) (by omega)
            · refine (degZ_sub_le_max _ _).trans ?_
              rw [degZ_embed, degZ_embed]
              exact max_le (hD₁.max_deg j) (by omega)
        let L := vdcStepList hD₁.hs Q₁ m
        let Q₂ : Fin L.length → ZPoly d (r₁ + 1) := fun i => L.get i
        have hD₂ : DescendsFrom d c_top Q₂ := vdcStepList_descends hD₁ hdeg2 m hmax
        have hmin₁ : ∀ j : Fin s₁, degZ (Q₁ m) ≤ degZ (Q₁ j) := fun j => by have := hgtb₁ j; omega
        have ⟨hlead_gt, hlead_eq⟩ := vdcStepList_petLeadSet hD₁ m hmin₁
        have hdeg₂ : degZ (Q₂ ⟨0, hD₂.hs⟩) = degZ (Q₁ ⟨0, hD₁.hs⟩) := hhead_deg
        have hw₂ : (petLeadSet Q₂ (b + 1)).card ≤ w := by
          have h1 : (petLeadSet Q₁ (b + 1)).card = (petLeadSet Q (b + 1)).card := hlead₁ (b + 1) (by omega)
          rw [hm_deg] at hlead_eq
          dsimp only [Q₂, L]
          omega
        obtain ⟨r', s', Q', P₂, hP2len, hD', hdeg', hlead', hgtb'⟩ := ihw Q₂ hD₂ (by omega) hw₂
        let Pfull := P₁.trans (.step hD₁ hdeg2 m hmax P₂)
        have hlen_s2 : L.length ≤ 2 ^ (clearStepBound b s + 1) * s := by
          have h1 := vdcStepList_length_le hD₁.hs Q₁ m
          have h2 := P₁.s_le
          have hpow : 2 ^ P₁.len ≤ 2 ^ clearStepBound b s := Nat.pow_le_pow_right (by norm_num : 0 < 2) hP1len
          calc L.length ≤ 2 * s₁ := h1
            _ ≤ 2 * (2 ^ P₁.len * s) := Nat.mul_le_mul_left 2 h2
            _ ≤ 2 * (2 ^ clearStepBound b s * s) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hpow)
            _ = 2 ^ (clearStepBound b s + 1) * s := by rw [pow_succ]; ring
        have hP2_mono : clearStepLoop (clearStepBound b) w L.length ≤
            clearStepLoop (clearStepBound b) w (2 ^ (clearStepBound b s + 1) * s) :=
          clearStepLoop_mono (fun _ _ hc => clearStepBound_mono_s b hc) w w _ _ le_rfl hlen_s2
        refine ⟨r', s', Q', Pfull, ?_, hD', by omega, fun e he => ?_, hgtb'⟩
        · dsimp only [Pfull]
          rw [PetPath.len_trans]
          simp only [PetPath.len, clearStepLoop]
          omega
        · rw [hlead' e he, hlead_gt e (by omega), hlead₁ e (by omega)]

/-- Reduce any `DescendsFrom d c_top Q` to a linear (`degZ = 1`) descendant family in `≤ petTotalStepBound (d - 1) s` steps! -/
lemma pet_reduce_to_linear {d : ℕ} {c_top : ℤ} : ∀ (k : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
    (hD : DescendsFrom d c_top Q), degZ (Q ⟨0, hD.hs⟩) ≤ k + 1 →
    ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (P : PetPath d c_top Q Q'),
      P.len ≤ petTotalStepBound k s ∧
      ∃ (hD' : DescendsFrom d c_top Q'), degZ (Q' ⟨0, hD'.hs⟩) = 1 := by
  intro k
  induction k with
  | zero =>
    intro r s Q hD hle
    have hpos : 1 ≤ degZ (Q ⟨0, hD.hs⟩) := (degZ_pos_iff _).mpr (hD.nonzero _)
    exact ⟨r, s, Q, .nil Q, by simp only [PetPath.len, petTotalStepBound, le_refl], hD, by omega⟩
  | succ k ihk =>
    suffices hloop : ∀ (w : ℕ) {r s : ℕ} (Q : Fin s → ZPoly d r)
        (hD : DescendsFrom d c_top Q), degZ (Q ⟨0, hD.hs⟩) ≤ k + 2 →
        (petLeadSet Q (k + 2)).card ≤ w →
        ∃ (r' s' : ℕ) (Q' : Fin s' → ZPoly d r') (P : PetPath d c_top Q Q'),
          P.len ≤ petTotalStepLoop k (petTotalStepBound k) w s ∧
          ∃ (hD' : DescendsFrom d c_top Q'), degZ (Q' ⟨0, hD'.hs⟩) = 1 by
      intro r s Q hD hle
      have hw_le : (petLeadSet Q (k + 2)).card ≤ s := by
        calc (petLeadSet Q (k + 2)).card
            ≤ (Finset.univ.filter (fun j : Fin s => degZ (Q j) = k + 2)).card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
          _ = s := Fintype.card_fin s
      simpa only [petTotalStepBound] using hloop s Q hD hle hw_le
    intro w
    induction w with
    | zero =>
      intro r s Q hD hle hw0
      have hlt : degZ (Q ⟨0, hD.hs⟩) ≤ k + 1 := by
        by_contra hgt; push Not at hgt
        have heq : degZ (Q ⟨0, hD.hs⟩) = k + 2 := by omega
        have hmem : leadZ (Q ⟨0, hD.hs⟩) ∈ petLeadSet Q (k + 2) := by
          simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨0, hD.hs⟩, heq, rfl⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      simpa only [petTotalStepLoop] using ihk Q hD hlt
    | succ w ihw =>
      intro r s Q hD hle hw
      by_cases hlt : degZ (Q ⟨0, hD.hs⟩) ≤ k + 1
      · obtain ⟨r', s', Q', P, hPlen, hD', hlin'⟩ := ihk Q hD hlt
        have hmono : petTotalStepBound k s ≤ petTotalStepLoop k (petTotalStepBound k) (w + 1) s :=
          petTotalStepLoop_mono k (fun _ _ hc => petTotalStepBound_mono_s k hc) 0 (w + 1) s s (Nat.zero_le _) le_rfl
        exact ⟨r', s', Q', P, hPlen.trans hmono, hD', hlin'⟩
      · have hdeg_eq : degZ (Q ⟨0, hD.hs⟩) = k + 2 := by omega
        -- Clear all polynomials of degree `≤ k + 1`!
        obtain ⟨r₁, s₁, Q₁, P₁, hP1len, hD₁, hdeg₁, hlead₁, hgt₁⟩ :=
          pet_clear_below (k + 1) Q hD (by omega)
        have hall_deg : ∀ j : Fin s₁, degZ (Q₁ j) = k + 2 := fun j => by
          have h1 := hgt₁ j; have h2 := hD₁.max_deg j; omega
        have hdeg2 : 2 ≤ degZ (Q₁ ⟨0, hD₁.hs⟩) := by omega
        -- Pick `m : Fin s₁`: if there is `m` with `leadZ (Q₁ m) ≠ leadZ (Q₁ 0)`, choose it; else choose `m = 0`!
        have hex_m : ∃ m : Fin s₁,
            (∀ p ∈ vdcStepList hD₁.hs Q₁ m, degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m))) ∧
            (petLeadSet (fun i : Fin (vdcStepList hD₁.hs Q₁ m).length => (vdcStepList hD₁.hs Q₁ m).get i) (k + 2)).card ≤ w ∧
            degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) ≤ k + 2 := by
          by_cases hother : ∃ m : Fin s₁, leadZ (Q₁ m) ≠ leadZ (Q₁ ⟨0, hD₁.hs⟩)
          · obtain ⟨m, hm_ne⟩ := hother
            have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = k + 2 := by
              have hne' : leadZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩)) ≠ leadZ (embedZ (Q₁ m)) := by
                rw [(degZ_leadZ_sigmaZ _).2, leadZ_embed]
                exact fun h => hm_ne (embedMPoly_injective h).symm
              exact (degZ_leadZ_sub_of_eq_ne (by omega : 1 ≤ k + 2)
                (by rw [(degZ_leadZ_sigmaZ _).1]; omega)
                (by rw [degZ_embed, hall_deg m]) hne').1
            have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
                degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
              intro p hp
              rw [hhead_deg]
              dsimp only [vdcStepList] at hp
              rw [List.mem_cons] at hp
              rcases hp with rfl | htail
              · rw [hhead_deg]
              · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
                rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
                · refine (degZ_sub_le_max _ _).trans ?_
                  rw [(degZ_leadZ_sigmaZ _).1, degZ_embed, hall_deg j, hall_deg m, max_self]
                · refine (degZ_sub_le_max _ _).trans ?_
                  rw [degZ_embed, degZ_embed, hall_deg j, hall_deg m, max_self]
            have hmin₁ : ∀ j : Fin s₁, degZ (Q₁ m) ≤ degZ (Q₁ j) := fun j => by rw [hall_deg m, hall_deg j]
            have hlead_eq := (vdcStepList_petLeadSet hD₁ m hmin₁).2
            rw [hall_deg m] at hlead_eq
            have hcard1 : (petLeadSet Q₁ (k + 2)).card = (petLeadSet Q (k + 2)).card := hlead₁ (k + 2) (by omega)
            exact ⟨m, hmax, by omega, by omega⟩
          · push Not at hother
            let m : Fin s₁ := ⟨0, hD₁.hs⟩
            have hhead_deg : degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) = k + 1 := by
              have h := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
              dsimp only [m]; omega
            have hmax : ∀ p ∈ vdcStepList hD₁.hs Q₁ m,
                degZ p ≤ degZ (sigmaZ (Q₁ ⟨0, hD₁.hs⟩) - embedZ (Q₁ m)) := by
              intro p hp
              rw [hhead_deg]
              dsimp only [vdcStepList] at hp
              rw [List.mem_cons] at hp
              rcases hp with rfl | htail
              · rw [hhead_deg]
              · rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
                rcases htail.1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
                · have hlt := degZ_sub_lt_of_eq_lead (by omega : 1 ≤ k + 2)
                    (by rw [(degZ_leadZ_sigmaZ _).1, hall_deg j])
                    (by rw [degZ_embed, hall_deg m])
                    (by rw [(degZ_leadZ_sigmaZ _).2, leadZ_embed, hother j, hother m])
                  omega
                · have hlt := degZ_sub_lt_of_eq_lead (by omega : 1 ≤ k + 2)
                    (by rw [degZ_embed, hall_deg j])
                    (by rw [degZ_embed, hall_deg m])
                    (by rw [leadZ_embed, leadZ_embed, hother j, hother m])
                  omega
            have hcard0 : (petLeadSet (fun i : Fin (vdcStepList hD₁.hs Q₁ m).length => (vdcStepList hD₁.hs Q₁ m).get i) (k + 2)).card = 0 := by
              rw [Finset.card_eq_zero]
              ext c
              simp only [petLeadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_exists, not_and]
              intro i hi _
              have := hmax _ (List.get_mem _ i)
              omega
            exact ⟨m, hmax, by omega, by omega⟩
        obtain ⟨m, hmax, hw₂, hdeg₂_le⟩ := hex_m
        let L := vdcStepList hD₁.hs Q₁ m
        let Q₂ : Fin L.length → ZPoly d (r₁ + 1) := fun i => L.get i
        have hD₂ : DescendsFrom d c_top Q₂ := vdcStepList_descends hD₁ hdeg2 m hmax
        obtain ⟨r', s', Q', P₂, hP2len, hD', hlin'⟩ := ihw Q₂ hD₂ hdeg₂_le hw₂
        let Pfull := P₁.trans (.step hD₁ hdeg2 m hmax P₂)
        have hlen_s2 : L.length ≤ 2 ^ (clearStepBound (k + 1) s + 1) * s := by
          have h1 := vdcStepList_length_le hD₁.hs Q₁ m
          have h2 := P₁.s_le
          have hpow : 2 ^ P₁.len ≤ 2 ^ clearStepBound (k + 1) s := Nat.pow_le_pow_right (by norm_num : 0 < 2) hP1len
          calc L.length ≤ 2 * s₁ := h1
            _ ≤ 2 * (2 ^ P₁.len * s) := Nat.mul_le_mul_left 2 h2
            _ ≤ 2 * (2 ^ clearStepBound (k + 1) s * s) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s hpow)
            _ = 2 ^ (clearStepBound (k + 1) s + 1) * s := by rw [pow_succ]; ring
        have hP2_mono : petTotalStepLoop k (petTotalStepBound k) w L.length ≤
            petTotalStepLoop k (petTotalStepBound k) w (2 ^ (clearStepBound (k + 1) s + 1) * s) :=
          petTotalStepLoop_mono k (fun _ _ hc => petTotalStepBound_mono_s k hc) w w _ _ le_rfl hlen_s2
        refine ⟨r', s', Q', Pfull, ?_, hD', hlin'⟩
        dsimp only [Pfull]
        rw [PetPath.len_trans]
        simp only [PetPath.len, petTotalStepLoop]
        omega

end Conjectures.Goldbach.Ogp07.Peluse.Varied
