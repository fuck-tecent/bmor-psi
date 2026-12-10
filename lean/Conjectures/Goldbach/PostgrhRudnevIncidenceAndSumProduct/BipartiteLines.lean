import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Quadrics
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled

namespace Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.BipartiteLines

open MvPolynomial Polynomial Finset BigOperators
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.PolyAlgebra
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Quadrics
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.Flecnode
open Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.DoublyRuled

noncomputable section

variable {K : Type*} [Field K]

/-! ### Part 1: Incidence counting for de Zeeuw's `xLine` and `yLine` families -/

/-- Incidence condition between an `xLine` tuple `(y0, u, b)` and a `yLine` tuple `(x0, v, c)`. -/
abbrev hitXY (l m : K × K × K) : Prop :=
  l.2.1 * m.1 + l.2.2 = m.2.1 * l.1 + m.2.2

/-- Number of intersecting pairs between `L` (`xLine` tuples) and `M` (`yLine` tuples). -/
def incCard [DecidableEq K] (L M : Finset (K × K × K)) : ℕ :=
  ((L ×ˢ M).filter (fun z : (K × K × K) × (K × K × K) => hitXY z.1 z.2)).card

lemma incCard_eq_sum_M [DecidableEq K] (L M : Finset (K × K × K)) :
    incCard L M = ∑ m ∈ M, (L.filter (fun l => hitXY l m)).card := by
  classical
  unfold incCard
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.card_filter]

lemma incCard_eq_sum_L [DecidableEq K] (L M : Finset (K × K × K)) :
    incCard L M = ∑ l ∈ L, (M.filter (fun m => hitXY l m)).card := by
  classical
  unfold incCard
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.card_filter]

lemma incCard_le_mul [DecidableEq K] (L M : Finset (K × K × K)) :
    incCard L M ≤ L.card * M.card := by
  unfold incCard
  exact (Finset.card_filter_le _ _).trans (Finset.card_product L M).le

lemma incCard_mono [DecidableEq K] {L1 L2 M1 M2 : Finset (K × K × K)}
    (hL : L1 ⊆ L2) (hM : M1 ⊆ M2) :
    incCard L1 M1 ≤ incCard L2 M2 := by
  unfold incCard
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hL hM))

/-- If `xLine l` does not lie in `V(g)`, then `l` meets at most `g.totalDegree` lines `m ∈ M`
whose `yLine m` lies in `V(g)` (assuming distinct `m.1` in `M`). -/
lemma card_M_hit_le_deg [DecidableEq K] [Infinite K]
    (g : Poly3 K) (l : K × K × K) (M : Finset (K × K × K))
    (hM_x : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.1 ≠ b.1)
    (hM_van : ∀ m ∈ M, (yLine m.1 m.2.1 m.2.2).restrict g = 0)
    (hl_not : (xLine l.1 l.2.1 l.2.2).restrict g ≠ 0) :
    (M.filter (fun m => hitXY l m)).card ≤ g.totalDegree := by
  classical
  let A := M.filter (fun m => hitXY l m)
  have hmap : A.image Prod.fst ⊆ ((xLine l.1 l.2.1 l.2.2).restrict g).roots.toFinset := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hmM, hhit⟩ := Finset.mem_filter.mp hm
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hl_not, Polynomial.IsRoot.def, Line3.eval_restrict]
    have hpt : (xLine l.1 l.2.1 l.2.2).point m.1 = (yLine m.1 m.2.1 m.2.2).point l.1 := by
      simp only [xLine, yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero]
      exact Prod.ext rfl (Prod.ext rfl (by unfold hitXY at hhit; linear_combination hhit))
    rw [hpt]
    exact (Line3.restrict_eq_zero_iff_forall (yLine m.1 m.2.1 m.2.2) g).mp (hM_van m hmM) l.1
  have hinj : Set.InjOn Prod.fst (A : Set (K × K × K)) := by
    intro a ha b hb heq
    by_contra hne
    exact hM_x a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne heq
  calc A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((xLine l.1 l.2.1 l.2.2).restrict g).roots.toFinset.card := Finset.card_le_card hmap
    _ ≤ ((xLine l.1 l.2.1 l.2.2).restrict g).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((xLine l.1 l.2.1 l.2.2).restrict g).natDegree := Polynomial.card_roots' _
    _ ≤ g.totalDegree := Line3.natDegree_restrict_le _ g

/-- Symmetric version: if `yLine m` does not lie in `V(g)`, then `m` meets at most `g.totalDegree`
lines `l ∈ L` whose `xLine l` lies in `V(g)` (assuming distinct `l.1` in `L`). -/
lemma card_L_hit_le_deg [DecidableEq K] [Infinite K]
    (g : Poly3 K) (m : K × K × K) (L : Finset (K × K × K))
    (hL_y : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.1 ≠ b.1)
    (hL_van : ∀ l ∈ L, (xLine l.1 l.2.1 l.2.2).restrict g = 0)
    (hm_not : (yLine m.1 m.2.1 m.2.2).restrict g ≠ 0) :
    (L.filter (fun l => hitXY l m)).card ≤ g.totalDegree := by
  classical
  let A := L.filter (fun l => hitXY l m)
  have hmap : A.image Prod.fst ⊆ ((yLine m.1 m.2.1 m.2.2).restrict g).roots.toFinset := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hlL, hhit⟩ := Finset.mem_filter.mp hl
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hm_not, Polynomial.IsRoot.def, Line3.eval_restrict]
    have hpt : (yLine m.1 m.2.1 m.2.2).point l.1 = (xLine l.1 l.2.1 l.2.2).point m.1 := by
      simp only [xLine, yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero]
      exact Prod.ext rfl (Prod.ext rfl (by unfold hitXY at hhit; linear_combination -hhit))
    rw [hpt]
    exact (Line3.restrict_eq_zero_iff_forall (xLine l.1 l.2.1 l.2.2) g).mp (hL_van l hlL) m.1
  have hinj : Set.InjOn Prod.fst (A : Set (K × K × K)) := by
    intro a ha b hb heq
    by_contra hne
    exact hL_y a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne heq
  calc A.card = (A.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((yLine m.1 m.2.1 m.2.2).restrict g).roots.toFinset.card := Finset.card_le_card hmap
    _ ≤ ((yLine m.1 m.2.1 m.2.2).restrict g).roots.card := Multiset.toFinset_card_le _
    _ ≤ ((yLine m.1 m.2.1 m.2.2).restrict g).natDegree := Polynomial.card_roots' _
    _ ≤ g.totalDegree := Line3.natDegree_restrict_le _ g

/-! ### Part 2: Purely combinatorial Chebyshev degree-reduction sampling -/

/-- Exact first and second centered moments of `X_A(ω) = |{a ∈ A | ω a = 0}|` over `Ω = L → Fin R`. -/
private lemma chebyshev_subset_bound {α : Type*} [DecidableEq α]
    (L A : Finset α) (hAL : A ⊆ L) (R d0 : ℕ) (hR : 0 < R)
    (hdeg1 : 2 * R * (d0 + 1) ≤ A.card) (hdeg2 : 400 * R ≤ A.card) :
    let Ω := {x : α // x ∈ L} → Fin R
    let z0 : Fin R := ⟨0, hR⟩
    let X (ω : Ω) : ℕ := (L.attach.filter (fun x => x.1 ∈ A ∧ ω x = z0)).card
    100 * (Finset.univ.filter (fun ω : Ω => X ω ≤ d0)).card ≤ Fintype.card Ω := by
  intro Ω z0 X
  haveI : NeZero R := ⟨by omega⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  -- Define centered indicator f_x(ω) = (if ω x = z0 then 1 else 0) - 1 / R
  let ind (x : {x : α // x ∈ L}) (ω : Ω) : ℝ :=
    (if ω x = z0 then (1 : ℝ) else 0) - (1 : ℝ) / (R : ℝ)
  have hsum_single : ∀ x : {x : α // x ∈ L}, ∑ ω : Ω, ind x ω = 0 := by
    intro x
    let e := Equiv.piSplitAt x (fun _ : {y : α // y ∈ L} => Fin R)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ (g : ∀ y : {y // y ≠ x}, Fin R),
        ∑ a : Fin R, ind x (e.symm (a, g)) = 0 := by
      intro g
      have hval : ∀ a : Fin R, ind x (e.symm (a, g)) =
          (if a = z0 then (1 : ℝ) else 0) - (1 : ℝ) / (R : ℝ) := by
        intro a; simp [ind, e]
      simp only [hval, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hR_pos.ne']
      ring
    simp [hinner]
  have hsum_sq : ∀ x : {x : α // x ∈ L},
      ∑ ω : Ω, (ind x ω) ^ 2 ≤ ((1 : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := by
    intro x
    let e := Equiv.piSplitAt x (fun _ : {y : α // y ∈ L} => Fin R)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ (g : ∀ y : {y // y ≠ x}, Fin R),
        ∑ a : Fin R, (ind x (e.symm (a, g))) ^ 2 = (1 : ℝ) - (1 : ℝ) / (R : ℝ) := by
      intro g
      have hval : ∀ a : Fin R, (ind x (e.symm (a, g))) ^ 2 =
          ((if a = z0 then (1 : ℝ) else 0) - (2 : ℝ) / (R : ℝ) * (if a = z0 then (1 : ℝ) else 0)) +
          ((1 : ℝ) / (R : ℝ)) ^ 2 := by
        intro a; simp only [ind, e, Equiv.piSplitAt_symm_apply]; split_ifs <;> ring
      simp only [hval, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hR_pos.ne']
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_prod : (Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) : ℝ) * (R : ℝ) =
        (Fintype.card Ω : ℝ) := by
      have h1 : Fintype.card (Fin R × ∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) =
          Fintype.card Ω := Fintype.card_congr e.symm
      rw [Fintype.card_prod, Fintype.card_fin] at h1
      have h2 : ((R : ℕ) * Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) : ℝ) =
          (Fintype.card Ω : ℝ) := by exact_mod_cast h1
      linarith
    have h1 : (1 : ℝ) - (1 : ℝ) / (R : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
      linarith
    have hcard_nn : (0 : ℝ) ≤ Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) := by
      positivity
    calc (Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) : ℝ) * ((1 : ℝ) - 1 / (R : ℝ))
        ≤ (Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 hcard_nn
      _ = ((1 : ℝ) / (R : ℝ)) *
          ((Fintype.card (∀ y : {y : {x : α // x ∈ L} // y ≠ x}, Fin R) : ℝ) * (R : ℝ)) := by
          field_simp [hR_pos.ne']
      _ = ((1 : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := by rw [hcard_prod]
  have hsum_cross : ∀ x y : {x : α // x ∈ L}, x ≠ y → ∑ ω : Ω, ind x ω * ind y ω = 0 := by
    intro x y hxy
    let e := Equiv.piSplitAt x (fun _ : {z : α // z ∈ L} => Fin R)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ (g : ∀ z : {z // z ≠ x}, Fin R),
        ∑ a : Fin R, ind x (e.symm (a, g)) * ind y (e.symm (a, g)) = 0 := by
      intro g
      have hy_const : ∀ a : Fin R, ind y (e.symm (a, g)) =
          (if g ⟨y, hxy.symm⟩ = z0 then (1 : ℝ) else 0) - (1 : ℝ) / (R : ℝ) := by
        intro a; simp [ind, e, hxy.symm]
      have hx_val : ∀ a : Fin R, ind x (e.symm (a, g)) =
          (if a = z0 then (1 : ℝ) else 0) - (1 : ℝ) / (R : ℝ) := by
        intro a; simp [ind, e]
      simp only [hy_const, hx_val, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h0 : (1 : ℝ) - (R : ℝ) * (1 / (R : ℝ)) = 0 := by field_simp [hR_pos.ne']; ring
      rw [h0, zero_mul]
    simp [hinner]
  -- Variance of X over Ω
  let A' : Finset {x : α // x ∈ L} := L.attach.filter (fun x => x.1 ∈ A)
  have hA'_card : A'.card = A.card := by
    have hbi : A'.image Subtype.val = A := by
      ext a
      simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨_, _, ha, heq⟩ => heq ▸ ha, fun ha => ⟨a, hAL ha, ha, rfl⟩⟩
    rw [← hbi, Finset.card_image_of_injective _ Subtype.val_injective]
  have hX_diff : ∀ ω : Ω, (X ω : ℝ) - (A.card : ℝ) / (R : ℝ) = ∑ x ∈ A', ind x ω := by
    intro ω
    have hX_eq : (X ω : ℝ) = ∑ x ∈ A', (if ω x = z0 then (1 : ℝ) else 0) := by
      have hfilt : L.attach.filter (fun x => x.1 ∈ A ∧ ω x = z0) =
          A'.filter (fun x => ω x = z0) := by
        ext x; simp [A']
      rw [show X ω = (L.attach.filter (fun x => x.1 ∈ A ∧ ω x = z0)).card from rfl, hfilt,
        Finset.card_filter]
      simp
    rw [hX_eq, Finset.sum_sub_distrib, Finset.sum_const, hA'_card, nsmul_eq_mul]
    ring
  have hvar : ∑ ω : Ω, ((X ω : ℝ) - (A.card : ℝ) / (R : ℝ)) ^ 2 ≤
      ((A.card : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := by
    have hexp : ∀ ω : Ω, ((X ω : ℝ) - (A.card : ℝ) / (R : ℝ)) ^ 2 =
        ∑ x ∈ A', ∑ y ∈ A', ind x ω * ind y ω := by
      intro ω; rw [hX_diff ω, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ x ∈ A', ∑ ω : Ω, ∑ y ∈ A', ind x ω * ind y ω) =
        ∑ x ∈ A', ∑ y ∈ A', ∑ ω : Ω, ind x ω * ind y ω :=
      Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [hswap]
    have hdiag : ∀ x ∈ A', (∑ y ∈ A', ∑ ω : Ω, ind x ω * ind y ω) =
        ∑ ω : Ω, (ind x ω) ^ 2 := by
      intro x hx
      rw [Finset.sum_eq_single x]
      · simp_rw [sq]
      · intro y _ hne; exact hsum_cross x y hne.symm
      · intro hnot; exact absurd hx hnot
    calc ∑ x ∈ A', ∑ y ∈ A', ∑ ω : Ω, ind x ω * ind y ω
        = ∑ x ∈ A', ∑ ω : Ω, (ind x ω) ^ 2 := Finset.sum_congr rfl hdiag
      _ ≤ ∑ _x ∈ A', ((1 : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) :=
          Finset.sum_le_sum fun x _ => hsum_sq x
      _ = (A'.card : ℝ) * (((1 : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((A.card : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := by rw [hA'_card]; ring
  -- Apply Chebyshev inequality on Bad = {ω | X ω ≤ d0}
  let Bad := Finset.univ.filter (fun ω : Ω => X ω ≤ d0)
  have hcheb : (Bad.card : ℝ) * ((A.card : ℝ) / (2 * (R : ℝ))) ^ 2 ≤
      ((A.card : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := by
    calc (Bad.card : ℝ) * ((A.card : ℝ) / (2 * (R : ℝ))) ^ 2
        = ∑ _ω ∈ Bad, ((A.card : ℝ) / (2 * (R : ℝ))) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ Bad, ((X ω : ℝ) - (A.card : ℝ) / (R : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : X ω ≤ d0 := (Finset.mem_filter.mp hω).2
            have hd_le : (X ω : ℝ) ≤ (A.card : ℝ) / (2 * (R : ℝ)) := by
              have h1 : (2 : ℝ) * (R : ℝ) * ((d0 : ℝ) + 1) ≤ (A.card : ℝ) := by exact_mod_cast hdeg1
              have h2 : (X ω : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hle
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R : ℝ))]
              nlinarith
            have hdiff : (A.card : ℝ) / (2 * (R : ℝ)) ≤ (A.card : ℝ) / (R : ℝ) - (X ω : ℝ) := by
              have : (A.card : ℝ) / (R : ℝ) - (A.card : ℝ) / (2 * (R : ℝ)) =
                  (A.card : ℝ) / (2 * (R : ℝ)) := by ring
              linarith
            have hnn : (0 : ℝ) ≤ (A.card : ℝ) / (2 * (R : ℝ)) := by positivity
            nlinarith [sq_nonneg ((X ω : ℝ) - (A.card : ℝ) / (R : ℝ))]
      _ ≤ ∑ ω : Ω, ((X ω : ℝ) - (A.card : ℝ) / (R : ℝ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun ω => sq_nonneg _)
      _ ≤ ((A.card : ℝ) / (R : ℝ)) * (Fintype.card Ω : ℝ) := hvar
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
    have : 0 < A.card := by omega
    exact_mod_cast this
  have h400 : (400 : ℝ) * (R : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hdeg2
  have hreal : (100 : ℝ) * (Bad.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have hmul : (Bad.card : ℝ) * ((A.card : ℝ) / (4 * (R : ℝ))) ≤ (Fintype.card Ω : ℝ) := by
      have h1 : ((A.card : ℝ) / (2 * (R : ℝ))) ^ 2 =
          ((A.card : ℝ) / (R : ℝ)) * ((A.card : ℝ) / (4 * (R : ℝ))) := by ring
      rw [h1, ← mul_assoc, mul_comm (Bad.card : ℝ), mul_assoc] at hcheb
      exact le_of_mul_le_mul_left hcheb (div_pos hA_pos hR_pos)
    have h100 : (100 : ℝ) ≤ (A.card : ℝ) / (4 * (R : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (R : ℝ))]
      linarith
    have hbad_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := by positivity
    nlinarith
  exact_mod_cast hreal

/-- Chebyshev + Markov degree-reduction sampling lemma:
if every `m ∈ M'` has `deg_L(m) ≥ 2 * R * (d0 + 1)` and `deg_L(m) ≥ 400 * R`,
then there exists `Lsub ⊆ L` with `R * Lsub.card ≤ 4 * L.card` such that the good subset
`Mgood = {m ∈ M' | d0 + 1 ≤ deg_{Lsub}(m)}` captures at least `3/4` of `incCard L M'`. -/
theorem chebyshev_sample [DecidableEq K]
    (L M' : Finset (K × K × K)) (R d0 : ℕ) (hR : 0 < R)
    (hdeg1 : ∀ m ∈ M', 2 * R * (d0 + 1) ≤ (L.filter (fun l => hitXY l m)).card)
    (hdeg2 : ∀ m ∈ M', 400 * R ≤ (L.filter (fun l => hitXY l m)).card) :
    ∃ Lsub ⊆ L, R * Lsub.card ≤ 4 * L.card ∧
      3 * incCard L M' ≤ 4 * incCard L (M'.filter (fun m => d0 + 1 ≤ (Lsub.filter (fun l => hitXY l m)).card)) := by
  classical
  let Ω := {x : K × K × K // x ∈ L} → Fin R
  let z0 : Fin R := ⟨0, hR⟩
  let LsubOf (ω : Ω) : Finset (K × K × K) :=
    (L.attach.filter (fun x => ω x = z0)).image Subtype.val
  have hLsub_sub : ∀ ω : Ω, LsubOf ω ⊆ L := by
    intro ω a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.2
  have hLsub_card : ∀ ω : Ω, (LsubOf ω).card = (L.attach.filter (fun x => ω x = z0)).card := by
    intro ω; exact Finset.card_image_of_injective _ Subtype.val_injective
  -- Step 1: ∑_ω (R * |LsubOf ω|) = |L| * |Ω|
  have hsum_Lsub : ∑ ω : Ω, R * (LsubOf ω).card = L.card * Fintype.card Ω := by
    simp_rw [hLsub_card, Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ x ∈ L.attach, ∑ ω : Ω, R * (if ω x = z0 then 1 else 0) = Fintype.card Ω := by
      intro x _
      let e := Equiv.piSplitAt x (fun _ : {y : K × K × K // y ∈ L} => Fin R)
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ g : ∀ y : {y // y ≠ x}, Fin R,
          ∑ a : Fin R, R * (if e.symm (a, g) x = z0 then 1 else 0) = R := by
        intro g
        have hval : ∀ a : Fin R, R * (if e.symm (a, g) x = z0 then 1 else 0) =
            if a = z0 then R else 0 := fun a => by simp [e]
        simp only [hval, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h1 : Fintype.card (Fin R × ∀ y : {y : {x : K × K × K // x ∈ L} // y ≠ x}, Fin R) =
          Fintype.card Ω := Fintype.card_congr e.symm
      rw [Fintype.card_prod, Fintype.card_fin] at h1
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, smul_eq_mul]
  -- Markov bound 1: |E1_bad| * 4 ≤ |Ω|
  let E1_bad := Finset.univ.filter (fun ω : Ω => 4 * L.card < R * (LsubOf ω).card)
  have hE1 : 4 * E1_bad.card ≤ Fintype.card Ω := by
    by_cases hL0 : L.card = 0
    · have hE0 : E1_bad = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _
        have h0 : (LsubOf ω).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp (by
          rw [← Finset.card_eq_zero.mp hL0]; exact hLsub_sub ω))
        rw [hL0, h0]; omega
      simp [hE0]
    · have h1 : E1_bad.card * (4 * L.card) ≤ L.card * Fintype.card Ω := by
        calc E1_bad.card * (4 * L.card)
            = ∑ _ω ∈ E1_bad, (4 * L.card) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ ω ∈ E1_bad, R * (LsubOf ω).card :=
              Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2
          _ ≤ ∑ ω : Ω, R * (LsubOf ω).card :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = L.card * Fintype.card Ω := hsum_Lsub
      have hL_pos : 0 < L.card := Nat.pos_of_ne_zero hL0
      nlinarith
  -- Step 2: Bad weight Y(ω) = ∑_{m ∈ M', deg_{LsubOf ω}(m) ≤ d0} deg_L(m)
  let degL (m : K × K × K) : ℕ := (L.filter (fun l => hitXY l m)).card
  let degSub (ω : Ω) (m : K × K × K) : ℕ := ((LsubOf ω).filter (fun l => hitXY l m)).card
  have hdegSub_eq : ∀ (ω : Ω) (m : K × K × K),
      degSub ω m = (L.attach.filter (fun x => x.1 ∈ L.filter (fun l => hitXY l m) ∧ ω x = z0)).card := by
    intro ω m
    unfold degSub LsubOf
    have hbi : (L.attach.filter (fun x => x.1 ∈ L.filter (fun l => hitXY l m) ∧ ω x = z0)).image Subtype.val =
        ((L.attach.filter (fun x => ω x = z0)).image Subtype.val).filter (fun l => hitXY l m) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hxL, ⟨⟨_, hhit⟩, hω⟩, rfl⟩
        exact ⟨⟨x, hxL, hω, rfl⟩, hhit⟩
      · rintro ⟨⟨x, hxL, hω, rfl⟩, hhit⟩
        exact ⟨x, hxL, ⟨⟨hxL, hhit⟩, hω⟩, rfl⟩
    rw [← hbi, Finset.card_image_of_injective _ Subtype.val_injective]
  let Y (ω : Ω) : ℕ := ∑ m ∈ M', if degSub ω m ≤ d0 then degL m else 0
  have hsum_Y : 100 * ∑ ω : Ω, Y ω ≤ incCard L M' * Fintype.card Ω := by
    have hswap : ∑ ω : Ω, Y ω =
        ∑ m ∈ M', degL m * (Finset.univ.filter (fun ω : Ω => degSub ω m ≤ d0)).card := by
      unfold Y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hswap, Finset.mul_sum, incCard_eq_sum_M, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    have hcheb := chebyshev_subset_bound L (L.filter (fun l => hitXY l m))
      (Finset.filter_subset _ _) R d0 hR (hdeg1 m hm) (hdeg2 m hm)
    have hcheb' : 100 * (Finset.univ.filter (fun ω : Ω => degSub ω m ≤ d0)).card ≤ Fintype.card Ω := by
      have hfilt : Finset.univ.filter (fun ω : Ω => degSub ω m ≤ d0) =
          Finset.univ.filter (fun ω : (↥L → Fin R) =>
            (L.attach.filter (fun x => x.1 ∈ L.filter (fun l => hitXY l m) ∧ ω x = ⟨0, hR⟩)).card ≤ d0) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdegSub_eq, z0]
      rw [hfilt]
      exact hcheb
    calc 100 * (degL m * (Finset.univ.filter (fun ω : Ω => degSub ω m ≤ d0)).card)
        = degL m * (100 * (Finset.univ.filter (fun ω : Ω => degSub ω m ≤ d0)).card) := by ring
      _ ≤ degL m * Fintype.card Ω := Nat.mul_le_mul_left _ hcheb'
  -- Markov bound 2: E2_bad = {ω | incCard L M' < 4 * Y ω} has 25 * |E2_bad| ≤ |Ω|
  let E2_bad := Finset.univ.filter (fun ω : Ω => incCard L M' < 4 * Y ω)
  have hE2 : 25 * E2_bad.card ≤ Fintype.card Ω := by
    by_cases hI0 : incCard L M' = 0
    · have hE0 : E2_bad = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _
        have hY0 : Y ω = 0 := by
          have hle : Y ω ≤ incCard L M' := by
            rw [incCard_eq_sum_M]
            exact Finset.sum_le_sum fun m _ => by unfold degL; split_ifs <;> omega
          omega
        omega
      simp [hE0]
    · have h1 : 25 * E2_bad.card * incCard L M' ≤ incCard L M' * Fintype.card Ω := by
        calc 25 * E2_bad.card * incCard L M'
            = 25 * ∑ _ω ∈ E2_bad, incCard L M' := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 25 * ∑ ω ∈ E2_bad, (4 * Y ω) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2)
          _ = 100 * ∑ ω ∈ E2_bad, Y ω := by rw [← Finset.mul_sum]; ring
          _ ≤ 100 * ∑ ω : Ω, Y ω := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          _ ≤ incCard L M' * Fintype.card Ω := hsum_Y
      have hI_pos : 0 < incCard L M' := Nat.pos_of_ne_zero hI0
      nlinarith
  -- Pigeonhole: |E1_bad ∪ E2_bad| < |Ω| (since |Ω| = R^|L| > 0)!
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have hunion_lt : (E1_bad ∪ E2_bad).card < Fintype.card Ω := by
    have hle := Finset.card_union_le E1_bad E2_bad
    omega
  have hgood_nonempty : (Finset.univ \ (E1_bad ∪ E2_bad)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨ω, hω⟩ := hgood_nonempty
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hω
  have h1 : R * (LsubOf ω).card ≤ 4 * L.card := by
    have := hω.2.1; simp only [E1_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact this
  have h2 : 4 * Y ω ≤ incCard L M' := by
    have := hω.2.2; simp only [E2_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact this
  refine ⟨LsubOf ω, hLsub_sub ω, h1, ?_⟩
  have hsplit : incCard L M' =
      incCard L (M'.filter (fun m => d0 + 1 ≤ ((LsubOf ω).filter (fun l => hitXY l m)).card)) + Y ω := by
    rw [incCard_eq_sum_M, incCard_eq_sum_M]
    unfold Y degL degSub
    have hsum_part := Finset.sum_filter_add_sum_filter_not M'
      (fun m => d0 + 1 ≤ ((LsubOf ω).filter (fun l => hitXY l m)).card)
      (fun m => (L.filter (fun l => hitXY l m)).card)
    rw [← hsum_part]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hm, h⟩ <;> exact ⟨hm, by omega⟩
  omega

/-! ### Part 3: Explicit 2-step linear shear `shear3` and generic position -/

/-- Pure `z`-shear `X 0 ↦ X 0 + a X 2, X 1 ↦ X 1 + b X 2, X 2 ↦ X 2`. -/
def shearZ (a b : K) : Poly3 K ≃ₐ[K] Poly3 K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 2,
      MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 2, MvPolynomial.X 2])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 2,
      MvPolynomial.X 1 - MvPolynomial.C b * MvPolynomial.X 2, MvPolynomial.X 2])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Pure `(x, y)`-shear `X 0 ↦ X 0 - α X 1, X 1 ↦ X 1, X 2 ↦ X 2`. -/
def shearXY (α : K) : Poly3 K ≃ₐ[K] Poly3 K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1,
      MvPolynomial.X 1, MvPolynomial.X 2])
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1,
      MvPolynomial.X 1, MvPolynomial.X 2])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Combined 2-step shear `shear3 a b α = (shearZ a b).trans (shearXY α)`. -/
def shear3 (a b α : K) : Poly3 K ≃ₐ[K] Poly3 K :=
  (shearZ a b).trans (shearXY α)

/-- Forward point map matching `shear3 a b α`:
`eval3 (shear3 a b α f) (mapPt a b α p) = eval3 f p`. -/
def mapPt (a b α : K) (p : Pt3 K) : Pt3 K :=
  (p.1 + α * p.2.1 - (a + α * b) * p.2.2, p.2.1 - b * p.2.2, p.2.2)

/-- Inverse point map for `mapPt a b α`. -/
def unmapPt (a b α : K) (q : Pt3 K) : Pt3 K :=
  (q.1 - α * q.2.1 + a * q.2.2, q.2.1 + b * q.2.2, q.2.2)

lemma unmapPt_mapPt (a b α : K) (p : Pt3 K) : unmapPt a b α (mapPt a b α p) = p := by
  unfold unmapPt mapPt
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

lemma mapPt_unmapPt (a b α : K) (q : Pt3 K) : mapPt a b α (unmapPt a b α q) = q := by
  unfold unmapPt mapPt
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

lemma eval3_shearZ (a b : K) (f : Poly3 K) (q : Pt3 K) :
    eval3 (shearZ a b f) q = eval3 f (q.1 + a * q.2.2, q.2.1 + b * q.2.2, q.2.2) := by
  unfold eval3 shearZ
  have h : (MvPolynomial.aeval ![q.1, q.2.1, q.2.2]).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 2,
        MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 2, MvPolynomial.X 2]) =
      MvPolynomial.aeval ![q.1 + a * q.2.2, q.2.1 + b * q.2.2, q.2.2] := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
  have h2 := AlgHom.congr_fun h f
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h2

lemma eval3_shearXY (α : K) (f : Poly3 K) (q : Pt3 K) :
    eval3 (shearXY α f) q = eval3 f (q.1 - α * q.2.1, q.2.1, q.2.2) := by
  unfold eval3 shearXY
  have h : (MvPolynomial.aeval ![q.1, q.2.1, q.2.2]).comp
      (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1,
        MvPolynomial.X 1, MvPolynomial.X 2]) =
      MvPolynomial.aeval ![q.1 - α * q.2.1, q.2.1, q.2.2] := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
  have h2 := AlgHom.congr_fun h f
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h2

lemma eval3_shear3 (a b α : K) (f : Poly3 K) (p : Pt3 K) :
    eval3 (shear3 a b α f) (mapPt a b α p) = eval3 f p := by
  change eval3 (shearXY α (shearZ a b f)) (mapPt a b α p) = eval3 f p
  rw [eval3_shearXY, eval3_shearZ]
  congr 1
  unfold mapPt
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

private lemma totalDegree_aeval_lin_le (v : Fin 3 → Poly3 K) (hv : ∀ i, (v i).totalDegree ≤ 1)
    (f : Poly3 K) : (MvPolynomial.aeval v f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  have hprod_eq : (s.prod fun i e => (v i) ^ e) = ∏ i : Fin 3, (v i) ^ (s i) :=
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
  have hprod_deg : (∏ i : Fin 3, (v i) ^ (s i)).totalDegree ≤ ∑ i : Fin 3, s i := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ (fun i => (v i) ^ (s i))).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc s i * (v i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hv i)
      _ = s i := mul_one _
  have hsum_eq : (∑ i : Fin 3, s i) = s.sum (fun _ e => e) :=
    (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
  calc ((algebraMap K (Poly3 K)) (f.coeff s) * ∏ i : Fin 3, (v i) ^ (s i)).totalDegree
      ≤ ((algebraMap K (Poly3 K)) (f.coeff s)).totalDegree +
        (∏ i : Fin 3, (v i) ^ (s i)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Fin 3, s i := by
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left hprod_deg 0
    _ = s.sum (fun _ e => e) := by rw [zero_add, hsum_eq]
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs

lemma totalDegree_shearZ (a b : K) (f : Poly3 K) : (shearZ a b f).totalDegree = f.totalDegree := by
  have hle : ∀ (u v : K) (P : Poly3 K), (shearZ u v P).totalDegree ≤ P.totalDegree := by
    intro u v P
    apply totalDegree_aeval_lin_le
    intro i; fin_cases i
    · change (MvPolynomial.X 0 + MvPolynomial.C u * MvPolynomial.X 2 : Poly3 K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 0).le ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · change (MvPolynomial.X 1 + MvPolynomial.C v * MvPolynomial.X 2 : Poly3 K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 1).le ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · change (MvPolynomial.X 2 : Poly3 K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_X 2).le
  apply le_antisymm (hle a b f)
  have h := hle (-a) (-b) (shearZ a b f)
  have hinv : shearZ (-a) (-b) (shearZ a b f) = f := by
    have hcomp : (shearZ (-a) (-b)).toAlgHom.comp (shearZ a b).toAlgHom = AlgHom.id K (Poly3 K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shearZ]
    exact AlgHom.congr_fun hcomp f
  rwa [hinv] at h

lemma totalDegree_shearXY (α : K) (f : Poly3 K) : (shearXY α f).totalDegree = f.totalDegree := by
  have hle : ∀ (u : K) (P : Poly3 K), (shearXY u P).totalDegree ≤ P.totalDegree := by
    intro u P
    apply totalDegree_aeval_lin_le
    intro i; fin_cases i
    · change (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 : Poly3 K).totalDegree ≤ 1
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 0).le ?_)
      have hneg : -(MvPolynomial.C u * MvPolynomial.X 1 : Poly3 K) = MvPolynomial.C (-u) * MvPolynomial.X 1 := by
        rw [map_neg, neg_mul]
      rw [hneg]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    · change (MvPolynomial.X 1 : Poly3 K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_X 1).le
    · change (MvPolynomial.X 2 : Poly3 K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_X 2).le
  apply le_antisymm (hle α f)
  have h := hle (-α) (shearXY α f)
  have hinv : shearXY (-α) (shearXY α f) = f := by
    have hcomp : (shearXY (-α)).toAlgHom.comp (shearXY α).toAlgHom = AlgHom.id K (Poly3 K) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shearXY]
    exact AlgHom.congr_fun hcomp f
  rwa [hinv] at h

lemma totalDegree_shear3 (a b α : K) (f : Poly3 K) :
    (shear3 a b α f).totalDegree = f.totalDegree := by
  change (shearXY α (shearZ a b f)).totalDegree = f.totalDegree
  rw [totalDegree_shearXY, totalDegree_shearZ]

lemma irreducible_algEquiv (e : Poly3 K ≃ₐ[K] Poly3 K) {f : Poly3 K} (hf : Irreducible f) :
    Irreducible (e f) :=
  (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf

/-- Chain rule for `fz` under `shearZ a b`. -/
lemma fz_shearZ (a b : K) (P : Poly3 K) :
    fz (shearZ a b P) = shearZ a b (MvPolynomial.C a * fx P + MvPolynomial.C b * fy P + fz P) := by
  have hs0 : shearZ a b (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 2 := by
    simp [shearZ]
  have hs1 : shearZ a b (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C b * MvPolynomial.X 2 := by
    simp [shearZ]
  have hs2 : shearZ a b (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [shearZ]
  have hC : ∀ c : K, shearZ a b (MvPolynomial.C c) = MvPolynomial.C c := fun c => by simp [shearZ]
  induction P using MvPolynomial.induction_on with
  | C c => simp [fx, fy, fz, shearZ]
  | add p q ihp ihq =>
    simp only [fx, fy, fz, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
    simp only [map_add, map_mul, hC]
    ring
  | mul_X p i ih =>
    fin_cases i
    · change fz (shearZ a b (p * MvPolynomial.X 0)) =
          shearZ a b (MvPolynomial.C a * fx (p * MvPolynomial.X 0) +
            MvPolynomial.C b * fy (p * MvPolynomial.X 0) + fz (p * MvPolynomial.X 0))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih, hs0]
      simp only [map_add, map_mul, map_one, map_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hC, hs0,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
    · change fz (shearZ a b (p * MvPolynomial.X 1)) =
          shearZ a b (MvPolynomial.C a * fx (p * MvPolynomial.X 1) +
            MvPolynomial.C b * fy (p * MvPolynomial.X 1) + fz (p * MvPolynomial.X 1))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih, hs1]
      simp only [map_add, map_mul, map_one, map_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hC, hs1,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · change fz (shearZ a b (p * MvPolynomial.X 2)) =
          shearZ a b (MvPolynomial.C a * fx (p * MvPolynomial.X 2) +
            MvPolynomial.C b * fy (p * MvPolynomial.X 2) + fz (p * MvPolynomial.X 2))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih, hs2]
      simp only [map_add, map_mul, map_one, map_zero, hC, hs2,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring

/-- Chain rules for `fx`, `fy`, `fz` under `shearXY α`. -/
lemma pderiv_shearXY (α : K) (P : Poly3 K) :
    fx (shearXY α P) = shearXY α (fx P) ∧
    fy (shearXY α P) = shearXY α (fy P - MvPolynomial.C α * fx P) ∧
    fz (shearXY α P) = shearXY α (fz P) := by
  have hs0 : shearXY α (MvPolynomial.X 0) = MvPolynomial.X 0 - MvPolynomial.C α * MvPolynomial.X 1 := by
    simp [shearXY]
  have hs1 : shearXY α (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [shearXY]
  have hs2 : shearXY α (MvPolynomial.X 2) = MvPolynomial.X 2 := by simp [shearXY]
  have hC : ∀ c : K, shearXY α (MvPolynomial.C c) = MvPolynomial.C c := fun c => by simp [shearXY]
  induction P using MvPolynomial.induction_on with
  | C c => simp [fx, fy, fz, shearXY]
  | add p q ihp ihq =>
    simp only [fx, fy, fz, map_add] at ihp ihq ⊢
    refine ⟨by rw [ihp.1, ihq.1], ?_, by rw [ihp.2.2, ihq.2.2]⟩
    rw [ihp.2.1, ihq.2.1]
    simp only [map_sub, map_add, map_mul, hC]
    ring
  | mul_X p i ih =>
    fin_cases i
    · change fx (shearXY α (p * MvPolynomial.X 0)) = shearXY α (fx (p * MvPolynomial.X 0)) ∧
        fy (shearXY α (p * MvPolynomial.X 0)) = shearXY α (fy (p * MvPolynomial.X 0) - MvPolynomial.C α * fx (p * MvPolynomial.X 0)) ∧
        fz (shearXY α (p * MvPolynomial.X 0)) = shearXY α (fz (p * MvPolynomial.X 0))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih.1, ih.2.1, ih.2.2, hs0]
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [map_sub, map_add, map_mul, map_one, map_zero, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hC, hs0,
          MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
          MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]; ring)
    · change fx (shearXY α (p * MvPolynomial.X 1)) = shearXY α (fx (p * MvPolynomial.X 1)) ∧
        fy (shearXY α (p * MvPolynomial.X 1)) = shearXY α (fy (p * MvPolynomial.X 1) - MvPolynomial.C α * fx (p * MvPolynomial.X 1)) ∧
        fz (shearXY α (p * MvPolynomial.X 1)) = shearXY α (fz (p * MvPolynomial.X 1))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih.1, ih.2.1, ih.2.2, hs1]
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [map_sub, map_add, map_mul, map_one, map_zero, hC, hs1,
          MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
          MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]; try ring)
    · change fx (shearXY α (p * MvPolynomial.X 2)) = shearXY α (fx (p * MvPolynomial.X 2)) ∧
        fy (shearXY α (p * MvPolynomial.X 2)) = shearXY α (fy (p * MvPolynomial.X 2) - MvPolynomial.C α * fx (p * MvPolynomial.X 2)) ∧
        fz (shearXY α (p * MvPolynomial.X 2)) = shearXY α (fz (p * MvPolynomial.X 2))
      simp only [fx, fy, fz, map_mul, MvPolynomial.pderiv_mul] at ih ⊢
      rw [ih.1, ih.2.1, ih.2.2, hs2]
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [map_sub, map_add, map_mul, map_one, map_zero, hC, hs2,
          MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
          MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]; try ring)

/-- Exact transformation of `T0` under `shearXY α`:
`T0 (shearXY α f) = shearXY α (α^2 * R0 f - 2 * α * S0 f + T0 f)`. -/
lemma T0_shearXY (α : K) (f : Poly3 K) :
    T0 (shearXY α f) =
      shearXY α (MvPolynomial.C (α ^ 2) * R0 f - 2 * MvPolynomial.C α * S0 f + T0 f) := by
  have hDy : ∀ P : Poly3 K,
      DyPoly (shearXY α f) (shearXY α P) =
        shearXY α (DyPoly f P - MvPolynomial.C α * DxPoly f P) := by
    intro P
    unfold DyPoly DxPoly
    rw [(pderiv_shearXY α f).2.2, (pderiv_shearXY α P).2.1, (pderiv_shearXY α f).2.1,
      (pderiv_shearXY α P).2.2]
    simp only [map_sub, map_mul]
    ring
  unfold T0
  rw [(pderiv_shearXY α f).2.2, (pderiv_shearXY α f).2.1, hDy, hDy]
  have hDy_sub : DyPoly f (fy f - MvPolynomial.C α * fx f) =
      DyPoly f (fy f) - MvPolynomial.C α * DyPoly f (fx f) := by
    unfold DyPoly fy fz; simp; ring
  have hDx_sub : DxPoly f (fy f - MvPolynomial.C α * fx f) =
      DxPoly f (fy f) - MvPolynomial.C α * DxPoly f (fx f) := by
    unfold DxPoly fx fz; simp; ring
  rw [hDy_sub, hDx_sub]
  simp only [map_neg, map_sub, map_add, map_mul, map_ofNat]
  have hS1 : shearXY α (S0 f) = -(shearXY α (fz f) * shearXY α (DyPoly f (fx f)) -
      shearXY α (fx f) * shearXY α (DyPoly f (fz f))) := by
    unfold S0; simp only [map_neg, map_sub, map_mul]
  have hS2 : shearXY α (S0 f) = -(shearXY α (fz f) * shearXY α (DxPoly f (fy f)) -
      shearXY α (fy f) * shearXY α (DxPoly f (fz f))) := by
    rw [S0_eq_Dx_fy f]; simp only [map_neg, map_sub, map_mul]
  have hR : shearXY α (R0 f) = -(shearXY α (fz f) * shearXY α (DxPoly f (fx f)) -
      shearXY α (fx f) * shearXY α (DxPoly f (fz f))) := by
    unfold R0; simp only [map_neg, map_sub, map_mul]
  have hα2 : shearXY α (MvPolynomial.C (α ^ 2)) = (shearXY α (MvPolynomial.C α)) ^ 2 := by
    rw [map_pow, map_pow]
  rw [hα2]
  linear_combination -(shearXY α (MvPolynomial.C α)) ^ 2 * hR +
    shearXY α (MvPolynomial.C α) * hS1 + shearXY α (MvPolynomial.C α) * hS2

/-- If `f : Poly3 K` has `1 ≤ f.totalDegree < p` (over `CharP K p`), then at least one coordinate
derivative `fx f, fy f, fz f` is nonzero. -/
lemma exists_pderiv_ne_zero {p : ℕ} [CharP K p] (f : Poly3 K)
    (hdeg1 : 1 ≤ f.totalDegree) (hdegp : f.totalDegree < p) :
    fx f ≠ 0 ∨ fy f ≠ 0 ∨ fz f ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨h0, h1, h2⟩ := hall
  have hf_ne : f ≠ 0 := by intro h; rw [h, MvPolynomial.totalDegree_zero] at hdeg1; omega
  have hex : ∃ s ∈ f.support, s.sum (fun _ e => e) = f.totalDegree := by
    obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf_ne)
      (fun s => s.sum (fun _ e => e))
    exact ⟨s, hs, hmax.symm⟩
  obtain ⟨s, hs, hsum⟩ := hex
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hsum
  have hci : ∀ i : Fin 3, MvPolynomial.pderiv i f = 0 → s i = 0 := by
    intro i hi
    by_contra hne
    have hsi_pos : 0 < s i := Nat.pos_of_ne_zero hne
    have hsi_lt : s i < p := by
      have : s i ≤ s 0 + s 1 + s 2 := by
        fin_cases i
        · exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        · exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        · exact Nat.le_add_left _ _
      omega
    let s' := s - Finsupp.single i 1
    have hs'_add : s' + Finsupp.single i 1 = s := by
      ext j
      simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp; omega
      · simp [hji]
    have hc := congrArg (fun P : Poly3 K => P.coeff s') hi
    rw [MvPolynomial.coeff_pderiv, hs'_add] at hc
    have hcz : (0 : Poly3 K).coeff s' = 0 := by simp
    rw [hcz] at hc
    have hcast_ne : ((s i : ℕ) : K) ≠ 0 := by
      intro hzero
      have hdvd := (CharP.cast_eq_zero_iff K p (s i)).mp hzero
      have hle := Nat.le_of_dvd hsi_pos hdvd
      omega
    have hcoeff_ne : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hmul_ne : f.coeff s * (s i : K) ≠ 0 := mul_ne_zero hcoeff_ne hcast_ne
    have hsi_eq : (s' i + 1 : ℕ) = s i := by
      have := congrArg (fun u : Fin 3 →₀ ℕ => u i) hs'_add
      simpa using this
    have hsi_K : ((s' i : K) + 1) = (s i : K) := by rw [← hsi_eq]; push_cast; rfl
    rw [hsi_K] at hc
    exact hmul_ne hc
  have hs0 := hci 0 h0
  have hs1 := hci 1 h1
  have hs2 := hci 2 h2
  omega

/-- Generic 2-step shear for an irreducible `f` (`3 ≤ deg f < p`) and finite `Lf, Mf`:
produces `(a, b, α)` so that `f' = shear3 a b α f` has `¬ f' ∣ fz f'`, `¬ f' ∣ T0 f'`,
and all lines in `Lf, Mf` map to direction `(1, m, n)` with `mL l ≠ mM m` for every `(l, m) ∈ Lf × Mf`. -/
theorem exists_good_shear [IsAlgClosed K] {p : ℕ} [CharP K p]
    (f : Poly3 K) (hf : Irreducible f) (hdeg3 : 3 ≤ f.totalDegree) (hdegp : f.totalDegree < p)
    (Lf Mf : Finset (K × K × K)) :
    ∃ a b α : K,
      let f' := shear3 a b α f
      Irreducible f' ∧ f'.totalDegree = f.totalDegree ∧
      ¬ f' ∣ fz f' ∧ ¬ f' ∣ T0 f' ∧
      (∀ l ∈ Lf, 1 - (a + α * b) * l.2.1 ≠ 0) ∧
      (∀ m ∈ Mf, α - (a + α * b) * m.2.1 ≠ 0) ∧
      (∀ l ∈ Lf, ∀ m ∈ Mf, 1 - a * l.2.1 - b * m.2.1 ≠ 0) := by
  classical
  have hchar2 : (2 : K) ≠ 0 := by
    intro h0
    have hdvd := (CharP.cast_eq_zero_iff K p 2).mp h0
    have hp_le := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Step 1: Pick (a, b) ∈ K² such that:
  --   (1) C a * fx f + C b * fy f + fz f ≠ 0
  --   (2) ∀ l ∈ Lf, 1 - a * l.2.1 ≠ 0
  --   (3) ∀ m ∈ Mf, 1 - b * m.2.1 ≠ 0
  --   (4) ∀ l ∈ Lf, ∀ m ∈ Mf, 1 - a * l.2.1 - b * m.2.1 ≠ 0
  have hpderiv := exists_pderiv_ne_zero f (by omega) hdegp
  -- Pick a single point q_p ∈ K³ where (fx f q_p, fy f q_p, fz f q_p) ≠ (0, 0, 0)
  have hex_qp : ∃ qp : Pt3 K, eval3 (fx f) qp ≠ 0 ∨ eval3 (fy f) qp ≠ 0 ∨ eval3 (fz f) qp ≠ 0 := by
    rcases hpderiv with h0 | h1 | h2
    · obtain ⟨v, hv⟩ := exists_eval_ne_zero_mv h0
      refine ⟨(v 0, v 1, v 2), Or.inl ?_⟩
      have hveq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      simpa [eval3, hveq] using hv
    · obtain ⟨v, hv⟩ := exists_eval_ne_zero_mv h1
      refine ⟨(v 0, v 1, v 2), Or.inr (Or.inl ?_)⟩
      have hveq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      simpa [eval3, hveq] using hv
    · obtain ⟨v, hv⟩ := exists_eval_ne_zero_mv h2
      refine ⟨(v 0, v 1, v 2), Or.inr (Or.inr ?_)⟩
      have hveq : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl
      simpa [eval3, hveq] using hv
  obtain ⟨qp, hqp⟩ := hex_qp
  -- Build a single nonzero polynomial in 2 variables (a, b) vanishing on all bad (a, b)!
  let P_ab : MvPolynomial (Fin 2) K :=
    (MvPolynomial.C (eval3 (fx f) qp) * MvPolynomial.X 0 +
     MvPolynomial.C (eval3 (fy f) qp) * MvPolynomial.X 1 +
     MvPolynomial.C (eval3 (fz f) qp)) *
    (∏ l ∈ Lf, (1 - MvPolynomial.C l.2.1 * MvPolynomial.X 0)) *
    (∏ m ∈ Mf, (1 - MvPolynomial.C m.2.1 * MvPolynomial.X 1)) *
    (∏ lm ∈ Lf ×ˢ Mf, (1 - MvPolynomial.C lm.1.2.1 * MvPolynomial.X 0 -
      MvPolynomial.C lm.2.2.1 * MvPolynomial.X 1))
  have hP_ab_ne : P_ab ≠ 0 := by
    have hfac1 : (MvPolynomial.C (eval3 (fx f) qp) * MvPolynomial.X 0 +
        MvPolynomial.C (eval3 (fy f) qp) * MvPolynomial.X 1 +
        MvPolynomial.C (eval3 (fz f) qp) : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0
      have hv0 := congrArg (MvPolynomial.eval ![0, 0]) h0
      have hv1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      have hv2 := congrArg (MvPolynomial.eval ![0, 1]) h0
      simp only [map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add] at hv0 hv1 hv2
      rcases hqp with hx | hy | hz
      · exact hx (by linear_combination hv1 - hv0)
      · exact hy (by linear_combination hv2 - hv0)
      · exact hz hv0
    have hfac2 : ∀ c : K, (1 - MvPolynomial.C c * MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro c h0
      have hv := congrArg (MvPolynomial.eval ![0, 0]) h0
      simp at hv
    have hfac3 : ∀ c : K, (1 - MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro c h0
      have hv := congrArg (MvPolynomial.eval ![0, 0]) h0
      simp at hv
    have hfac4 : ∀ c d : K, (1 - MvPolynomial.C c * MvPolynomial.X 0 -
        MvPolynomial.C d * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro c d h0
      have hv := congrArg (MvPolynomial.eval ![0, 0]) h0
      simp at hv
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hfac1 ?_) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun l _ => hfac2 l.2.1
    · exact Finset.prod_ne_zero_iff.mpr fun m _ => hfac3 m.2.1
    · exact Finset.prod_ne_zero_iff.mpr fun lm _ => hfac4 lm.1.2.1 lm.2.2.1
  obtain ⟨ab, hab⟩ := exists_eval_ne_zero_mv hP_ab_ne
  let a := ab 0
  let b := ab 1
  simp only [P_ab, map_mul, map_prod, map_sub, map_add, map_one, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at hab
  have hfz_val : eval3 (fx f) qp * a + eval3 (fy f) qp * b + eval3 (fz f) qp ≠ 0 := fun h =>
    hab (by simp [a, b, h])
  have h1a : ∀ l ∈ Lf, 1 - l.2.1 * a ≠ 0 := fun l hl h =>
    hab (by
      have h0 : ∏ x ∈ Lf, (1 - x.2.1 * ab 0) = 0 := Finset.prod_eq_zero hl h
      simp [h0])
  have h1b : ∀ m ∈ Mf, 1 - m.2.1 * b ≠ 0 := fun m hm h =>
    hab (by
      have h0 : ∏ x ∈ Mf, (1 - x.2.1 * ab 1) = 0 := Finset.prod_eq_zero hm h
      simp [h0])
  have h1ab : ∀ l ∈ Lf, ∀ m ∈ Mf, 1 - a * l.2.1 - b * m.2.1 ≠ 0 := fun l hl m hm h =>
    hab (by
      have h0 : ∏ x ∈ Lf ×ˢ Mf, (1 - x.1.2.1 * ab 0 - x.2.2.1 * ab 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_product.mpr ⟨hl, hm⟩)
          (show 1 - (l, m).1.2.1 * ab 0 - (l, m).2.2.1 * ab 1 = 0 by
            dsimp only [a, b] at h; linear_combination h)
      simp [h0])
  -- Let f1 = shearZ a b f; check Irreducible f1, f1.totalDegree = f.totalDegree, ¬ f1 ∣ fz f1!
  let f1 := shearZ a b f
  have hf1_irr : Irreducible f1 := irreducible_algEquiv (shearZ a b) hf
  have hf1_deg : f1.totalDegree = f.totalDegree := totalDegree_shearZ a b f
  have hfz1_ne : fz f1 ≠ 0 := by
    intro h0
    have hq := congrArg (fun P => eval3 P (qp.1 - a * qp.2.2, qp.2.1 - b * qp.2.2, qp.2.2)) h0
    rw [fz_shearZ, eval3_shearZ] at hq
    have hpt_eq : (qp.1 - a * qp.2.2 + a * qp.2.2, qp.2.1 - b * qp.2.2 + b * qp.2.2, qp.2.2) = qp :=
      Prod.ext (by ring) (Prod.ext (by ring) rfl)
    rw [hpt_eq] at hq
    have h0ev : eval3 (0 : Poly3 K) (qp.1 - a * qp.2.2, qp.2.1 - b * qp.2.2, qp.2.2) = 0 := by
      unfold eval3; simp
    rw [h0ev] at hq
    simp only [eval3_add, eval3_mul, eval3_C] at hq
    exact hfz_val (by linear_combination hq)
  have hfz1_ndvd : ¬ f1 ∣ fz f1 := by
    have hlt : (fz f1).totalDegree < f1.totalDegree := by
      have h1 := totalDegree_pderiv_le 2 f1
      change (fz f1).totalDegree ≤ f1.totalDegree - 1 at h1
      omega
    exact not_dvd_of_totalDegree_lt hfz1_ne hlt
  -- Step 2: By not_all_second_form_zero, there exists q0 ∈ V(f1) with (R0 f1, S0 f1, T0 f1)(q0) ≠ (0, 0, 0)!
  have hnot_all : ¬ (f1 ∣ R0 f1 ∧ f1 ∣ S0 f1 ∧ f1 ∣ T0 f1) :=
    not_all_second_form_zero f1 hf1_irr (by omega) (by omega) hfz1_ndvd
  have hex_q0 : ∃ q0 : Pt3 K, eval3 f1 q0 = 0 ∧
      (eval3 (R0 f1) q0 ≠ 0 ∨ eval3 (S0 f1) q0 ≠ 0 ∨ eval3 (T0 f1) q0 ≠ 0) := by
    by_contra hall
    push Not at hall
    apply hnot_all
    refine ⟨?_, ?_, ?_⟩
    · exact dvd_of_vanish_open (W := (1 : Poly3 K)) hf1_irr
        (fun h => hf1_irr.not_isUnit (isUnit_of_dvd_one h)) (fun q hfq _ => (hall q hfq).1)
    · exact dvd_of_vanish_open (W := (1 : Poly3 K)) hf1_irr
        (fun h => hf1_irr.not_isUnit (isUnit_of_dvd_one h)) (fun q hfq _ => (hall q hfq).2.1)
    · exact dvd_of_vanish_open (W := (1 : Poly3 K)) hf1_irr
        (fun h => hf1_irr.not_isUnit (isUnit_of_dvd_one h)) (fun q hfq _ => (hall q hfq).2.2)
  obtain ⟨q0, hfq0, hq0_ne⟩ := hex_q0
  -- Pick α : K avoiding the nonzero polynomial P_α(α):
  let P_α : K[X] :=
    (Polynomial.C (eval3 (R0 f1) q0) * Polynomial.X ^ 2 -
     2 * Polynomial.C (eval3 (S0 f1) q0) * Polynomial.X +
     Polynomial.C (eval3 (T0 f1) q0)) *
    (∏ l ∈ Lf, (Polynomial.C (1 - a * l.2.1) - Polynomial.C (b * l.2.1) * Polynomial.X)) *
    (∏ m ∈ Mf, (Polynomial.C (1 - b * m.2.1) * Polynomial.X - Polynomial.C (a * m.2.1)))
  have hP_α_ne : P_α ≠ 0 := by
    have hq_ne : (Polynomial.C (eval3 (R0 f1) q0) * Polynomial.X ^ 2 -
        2 * Polynomial.C (eval3 (S0 f1) q0) * Polynomial.X +
        Polynomial.C (eval3 (T0 f1) q0) : K[X]) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun G : K[X] => G.coeff 0) h0
      have hc1 := congrArg (fun G : K[X] => G.coeff 1) h0
      have hc2 := congrArg (fun G : K[X] => G.coeff 2) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero,
        Polynomial.coeff_ofNat_mul, OfNat.ofNat_ne_zero, ↓reduceIte] at hc0 hc1 hc2
      -- Evaluate directly at coeff 0, 1, 2 cleanly:
      have hT : eval3 (T0 f1) q0 = 0 := by
        have := congrArg (Polynomial.eval 0) h0; simpa using this
      have h2S : 2 * eval3 (S0 f1) q0 = 0 := by
        have hv1 := congrArg (Polynomial.eval 1) h0
        have hvm1 := congrArg (Polynomial.eval (-1)) h0
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_zero] at hv1 hvm1
        have h4S : 4 * eval3 (S0 f1) q0 = 0 := by linear_combination hvm1 - hv1
        have : 2 * (2 * eval3 (S0 f1) q0) = 0 := by linear_combination h4S
        exact (mul_eq_zero.mp this).resolve_left hchar2
      have hS : eval3 (S0 f1) q0 = 0 := (mul_eq_zero.mp h2S).resolve_left hchar2
      have hR : eval3 (R0 f1) q0 = 0 := by
        have hv1 := congrArg (Polynomial.eval 1) h0
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_zero,
          hS, hT, mul_zero, one_pow, mul_one, sub_zero, add_zero] at hv1
        exact hv1
      rcases hq0_ne with h | h | h
      · exact h hR
      · exact h hS
      · exact h hT
    have hlinL : ∀ l ∈ Lf,
        (Polynomial.C (1 - a * l.2.1) - Polynomial.C (b * l.2.1) * Polynomial.X : K[X]) ≠ 0 := by
      intro l hl h0
      have hv := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_zero, mul_zero, sub_zero] at hv
      exact h1a l hl (by linear_combination hv)
    have hlinM : ∀ m ∈ Mf,
        (Polynomial.C (1 - b * m.2.1) * Polynomial.X - Polynomial.C (a * m.2.1) : K[X]) ≠ 0 := by
      intro m hm h0
      have hc := congrArg (fun G : K[X] => G.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_zero, one_ne_zero, ↓reduceIte, sub_zero] at hc
      exact h1b m hm (by linear_combination hc)
    refine mul_ne_zero (mul_ne_zero hq_ne ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr hlinL
    · exact Finset.prod_ne_zero_iff.mpr hlinM
  obtain ⟨α, hα⟩ := exists_eval_ne_zero_poly hP_α_ne
  simp only [P_α, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_prod] at hα
  have hT_val : eval3 (R0 f1) q0 * α ^ 2 - 2 * eval3 (S0 f1) q0 * α + eval3 (T0 f1) q0 ≠ 0 :=
    fun h => hα (by simp [h])
  have hL_val : ∀ l ∈ Lf, 1 - (a + α * b) * l.2.1 ≠ 0 := fun l hl h =>
    hα (by
      have h0 : ∏ x ∈ Lf, (1 - a * x.2.1 - b * x.2.1 * α) = 0 :=
        Finset.prod_eq_zero hl (by linear_combination h)
      simp [h0])
  have hM_val : ∀ m ∈ Mf, α - (a + α * b) * m.2.1 ≠ 0 := fun m hm h =>
    hα (by
      have h0 : ∏ x ∈ Mf, ((1 - b * x.2.1) * α - a * x.2.1) = 0 :=
        Finset.prod_eq_zero hm (by linear_combination h)
      simp [h0])
  refine ⟨a, b, α, ?_, ?_, ?_, ?_, hL_val, hM_val, h1ab⟩
  · exact irreducible_algEquiv (shear3 a b α) hf
  · exact totalDegree_shear3 a b α f
  · -- ¬ shear3 a b α f ∣ fz (shear3 a b α f)
    change ¬ shearXY α f1 ∣ fz (shearXY α f1)
    rw [(pderiv_shearXY α f1).2.2]
    rintro ⟨U, hU⟩
    apply hfz1_ndvd
    refine ⟨(shearXY α).symm U, ?_⟩
    have h2 := congrArg (shearXY α).symm hU
    simpa [map_mul] using h2
  · -- ¬ shear3 a b α f ∣ T0 (shear3 a b α f)
    change ¬ shearXY α f1 ∣ T0 (shearXY α f1)
    rw [T0_shearXY]
    rintro ⟨U, hU⟩
    let q0' : Pt3 K := (q0.1 + α * q0.2.1, q0.2.1, q0.2.2)
    have hq_eq : (q0'.1 - α * q0'.2.1, q0'.2.1, q0'.2.2) = q0 :=
      Prod.ext (by simp [q0']) (Prod.ext rfl rfl)
    have hv := congrArg (fun P => eval3 P q0') hU
    rw [eval3_mul, eval3_shearXY, eval3_shearXY, hq_eq, hfq0, zero_mul] at hv
    have h2ev : eval3 (2 : Poly3 K) q0 = 2 := by unfold eval3; simp
    simp only [eval3_add, eval3_sub, eval3_mul, eval3_C, h2ev] at hv
    exact hT_val (by linear_combination hv)

/-! ### Part 4: Irreducible surface factor incidence bound (`3 ≤ deg f < p`) -/

/-- For an irreducible surface `f : Poly3 K` with `3 ≤ deg f < p` containing `xLine`s `Lf` and
`yLine`s `Mf`, all incidences except those inside a small bad subgrid `Lbad × Mbad`
(`|Lbad|, |Mbad| ≤ 11 * deg(f)^2`) are bounded by `11 * deg(f) * (|Lf| + |Mf|)`. -/
theorem irreducible_factor_inc_bound [DecidableEq K] [IsAlgClosed K] {p : ℕ} [CharP K p]
    (f : Poly3 K) (hf : Irreducible f) (hdeg3 : 3 ≤ f.totalDegree) (hdegp : f.totalDegree < p)
    (Lf Mf : Finset (K × K × K))
    (hL_y : ∀ a ∈ Lf, ∀ b ∈ Lf, a ≠ b → a.1 ≠ b.1)
    (hM_x : ∀ a ∈ Mf, ∀ b ∈ Mf, a ≠ b → a.1 ≠ b.1)
    (hLf_van : ∀ l ∈ Lf, (xLine l.1 l.2.1 l.2.2).restrict f = 0)
    (hMf_van : ∀ m ∈ Mf, (yLine m.1 m.2.1 m.2.2).restrict f = 0) :
    ∃ Lbad ⊆ Lf, ∃ Mbad ⊆ Mf,
      Lbad.card ≤ 11 * f.totalDegree ^ 2 ∧ Mbad.card ≤ 11 * f.totalDegree ^ 2 ∧
      incCard Lf Mf ≤ 11 * f.totalDegree * (Lf.card + Mf.card) + incCard Lbad Mbad := by
  classical
  obtain ⟨a, b, α, hf'_irr, hf'_deg, hfz', hT0', hLx, hMx, hcross⟩ :=
    exists_good_shear f hf hdeg3 hdegp Lf Mf
  let f' : Poly3 K := shear3 a b α f
  -- Mapped lines in V(f') with x-component of direction equal to 1
  let lMap (l : K × K × K) : Line3 K :=
    ⟨mapPt a b α (0, l.1, l.2.2),
      (1, (-b * l.2.1) / (1 - (a + α * b) * l.2.1), l.2.1 / (1 - (a + α * b) * l.2.1)),
      by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  let mMap (m : K × K × K) : Line3 K :=
    ⟨mapPt a b α (m.1, 0, m.2.2),
      (1, (1 - b * m.2.1) / (α - (a + α * b) * m.2.1), m.2.1 / (α - (a + α * b) * m.2.1)),
      by intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
  have hlMap_pt : ∀ l ∈ Lf, ∀ t : K,
      mapPt a b α ((xLine l.1 l.2.1 l.2.2).point t) =
        (lMap l).point ((1 - (a + α * b) * l.2.1) * t) := by
    intro l hl t
    have hden := hLx l hl
    have hc1 : (1 - (a + α * b) * l.2.1) * t * (-b * l.2.1 / (1 - (a + α * b) * l.2.1)) = t * (-b * l.2.1) := by
      rw [mul_comm _ t, mul_assoc, mul_div_cancel₀ _ hden]
    have hc2 : (1 - (a + α * b) * l.2.1) * t * (l.2.1 / (1 - (a + α * b) * l.2.1)) = t * l.2.1 := by
      rw [mul_comm _ t, mul_assoc, mul_div_cancel₀ _ hden]
    simp only [xLine, lMap, Line3.point, mapPt, zero_add, mul_one, mul_zero, add_zero]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · dsimp only; rw [hc1]; ring
    · dsimp only; rw [hc2]
  have hmMap_pt : ∀ m ∈ Mf, ∀ t : K,
      mapPt a b α ((yLine m.1 m.2.1 m.2.2).point t) =
        (mMap m).point ((α - (a + α * b) * m.2.1) * t) := by
    intro m hm t
    have hden := hMx m hm
    have hc1 : (α - (a + α * b) * m.2.1) * t * ((1 - b * m.2.1) / (α - (a + α * b) * m.2.1)) = t * (1 - b * m.2.1) := by
      rw [mul_comm _ t, mul_assoc, mul_div_cancel₀ _ hden]
    have hc2 : (α - (a + α * b) * m.2.1) * t * (m.2.1 / (α - (a + α * b) * m.2.1)) = t * m.2.1 := by
      rw [mul_comm _ t, mul_assoc, mul_div_cancel₀ _ hden]
    simp only [yLine, mMap, Line3.point, mapPt, zero_add, mul_one, mul_zero, add_zero]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · dsimp only; rw [hc1]; ring
    · dsimp only; rw [hc2]
  have hlMap_van : ∀ l ∈ Lf, (lMap l).restrict f' = 0 := by
    intro l hl
    rw [Line3.restrict_eq_zero_iff_forall]
    intro s
    have hden := hLx l hl
    have hs : (lMap l).point s = mapPt a b α ((xLine l.1 l.2.1 l.2.2).point (s / (1 - (a + α * b) * l.2.1))) := by
      rw [hlMap_pt l hl, mul_div_cancel₀ _ hden]
    rw [hs, eval3_shear3]
    exact (Line3.restrict_eq_zero_iff_forall _ f).mp (hLf_van l hl) _
  have hmMap_van : ∀ m ∈ Mf, (mMap m).restrict f' = 0 := by
    intro m hm
    rw [Line3.restrict_eq_zero_iff_forall]
    intro s
    have hden := hMx m hm
    have hs : (mMap m).point s = mapPt a b α ((yLine m.1 m.2.1 m.2.2).point (s / (α - (a + α * b) * m.2.1))) := by
      rw [hmMap_pt m hm, mul_div_cancel₀ _ hden]
    rw [hs, eval3_shear3]
    exact (Line3.restrict_eq_zero_iff_forall _ f).mp (hMf_van m hm) _
  have hslope_ne : ∀ l ∈ Lf, ∀ m ∈ Mf,
      (-b * l.2.1) / (1 - (a + α * b) * l.2.1) ≠ (1 - b * m.2.1) / (α - (a + α * b) * m.2.1) := by
    intro l hl m hm heq
    have h1 := hLx l hl
    have h2 := hMx m hm
    have hcross_eq : (-b * l.2.1) * (α - (a + α * b) * m.2.1) =
        (1 - b * m.2.1) * (1 - (a + α * b) * l.2.1) := by
      have hL1 : (-b * l.2.1) / (1 - (a + α * b) * l.2.1) * (1 - (a + α * b) * l.2.1) = -b * l.2.1 :=
        div_mul_cancel₀ _ h1
      have hR1 : (1 - b * m.2.1) / (α - (a + α * b) * m.2.1) * (α - (a + α * b) * m.2.1) = 1 - b * m.2.1 :=
        div_mul_cancel₀ _ h2
      calc (-b * l.2.1) * (α - (a + α * b) * m.2.1)
          = ((-b * l.2.1) / (1 - (a + α * b) * l.2.1) * (1 - (a + α * b) * l.2.1)) *
            (α - (a + α * b) * m.2.1) := by rw [hL1]
        _ = ((1 - b * m.2.1) / (α - (a + α * b) * m.2.1) * (α - (a + α * b) * m.2.1)) *
            (1 - (a + α * b) * l.2.1) := by rw [heq]; ring
        _ = (1 - b * m.2.1) * (1 - (a + α * b) * l.2.1) := by rw [hR1]
    exact hcross l hl m hm (by linear_combination -hcross_eq)
  have hlMap_inj : ∀ l1 ∈ Lf, ∀ l2 ∈ Lf, (lMap l1).pts = (lMap l2).pts → l1 = l2 := by
    intro l1 hl1 l2 hl2 hpts
    have hmem : (lMap l1).point 0 ∈ (lMap l2).pts := by rw [← hpts]; exact ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have hden2 := hLx l2 hl2
    have hpt1 : (lMap l1).point 0 = mapPt a b α ((xLine l1.1 l1.2.1 l1.2.2).point 0) := by
      rw [hlMap_pt l1 hl1 0, mul_zero]
    have hpt2 : (lMap l2).point s =
        mapPt a b α ((xLine l2.1 l2.2.1 l2.2.2).point (s / (1 - (a + α * b) * l2.2.1))) := by
      rw [hlMap_pt l2 hl2, mul_div_cancel₀ _ hden2]
    rw [hpt1, hpt2] at hs
    have hun := congrArg (unmapPt a b α) hs
    rw [unmapPt_mapPt, unmapPt_mapPt] at hun
    have hy : l1.1 = l2.1 := by
      have := congrArg (fun p : Pt3 K => p.2.1) hun
      simpa [xLine, Line3.point] using this.symm
    by_contra hne
    exact hL_y l1 hl1 l2 hl2 hne hy
  have hmMap_inj : ∀ m1 ∈ Mf, ∀ m2 ∈ Mf, (mMap m1).pts = (mMap m2).pts → m1 = m2 := by
    intro m1 hm1 m2 hm2 hpts
    have hmem : (mMap m1).point 0 ∈ (mMap m2).pts := by rw [← hpts]; exact ⟨0, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    have hden2 := hMx m2 hm2
    have hpt1 : (mMap m1).point 0 = mapPt a b α ((yLine m1.1 m1.2.1 m1.2.2).point 0) := by
      rw [hmMap_pt m1 hm1 0, mul_zero]
    have hpt2 : (mMap m2).point s =
        mapPt a b α ((yLine m2.1 m2.2.1 m2.2.2).point (s / (α - (a + α * b) * m2.2.1))) := by
      rw [hmMap_pt m2 hm2, mul_div_cancel₀ _ hden2]
    rw [hpt1, hpt2] at hs
    have hun := congrArg (unmapPt a b α) hs
    rw [unmapPt_mapPt, unmapPt_mapPt] at hun
    have hx : m1.1 = m2.1 := by
      have := congrArg Prod.fst hun
      simpa [yLine, Line3.point] using this.symm
    by_contra hne
    exact hM_x m1 hm1 m2 hm2 hne hx
  -- Meet identity: when hitXY l m, lMap l and mMap m meet at mapPt (m.1, l.1, l.2.1 * m.1 + l.2.2)
  have hmeet : ∀ l ∈ Lf, ∀ m ∈ Mf, hitXY l m →
      (lMap l).point ((1 - (a + α * b) * l.2.1) * m.1) =
        (mMap m).point ((α - (a + α * b) * m.2.1) * l.1) := by
    intro l hl m hm hhit
    rw [← hlMap_pt l hl m.1, ← hmMap_pt m hm l.1]
    congr 1
    simp only [xLine, yLine, Line3.point, zero_add, mul_one, mul_zero, add_zero]
    exact Prod.ext rfl (Prod.ext rfl (by unfold hitXY at hhit; linear_combination hhit))
  -- Main case split: find G : Poly3 K with ¬ f' ∣ G, G.totalDegree ≤ 11 * f'.totalDegree,
  -- vanishing at every intersection point of lMap l and mMap m!
  have hex_G : ∃ G : Poly3 K, ¬ f' ∣ G ∧ G.totalDegree ≤ 11 * f'.totalDegree ∧
      ∀ l ∈ Lf, ∀ m ∈ Mf, hitXY l m →
        eval3 G ((lMap l).point ((1 - (a + α * b) * l.2.1) * m.1)) = 0 := by
    by_cases hL1 : f' ∣ L1Poly f'
    · by_cases hL0 : f' ∣ L0Poly f'
      · by_cases hHess : f' ∣ HessDisc f'
        · -- f' ∣ HessDisc f' → T0 f' vanishes at every intersection point!
          refine ⟨T0 f', hT0', (totalDegree_T0_le f').trans (by omega), ?_⟩
          intro l hl m hm hhit
          have h2 := two_lines_at_point_vanish f' (lMap l) (mMap m)
            ((-b * l.2.1) / (1 - (a + α * b) * l.2.1)) (l.2.1 / (1 - (a + α * b) * l.2.1))
            ((1 - b * m.2.1) / (α - (a + α * b) * m.2.1)) (m.2.1 / (α - (a + α * b) * m.2.1))
            ((1 - (a + α * b) * l.2.1) * m.1) ((α - (a + α * b) * m.2.1) * l.1)
            rfl rfl (hlMap_van l hl) (hmMap_van m hm) (hslope_ne l hl m hm) (hmeet l hl m hm hhit)
          apply h2.2
          obtain ⟨U, hU⟩ := hHess
          rw [hU, eval3_mul]
          have hf0 : eval3 f' ((lMap l).point ((1 - (a + α * b) * l.2.1) * m.1)) = 0 :=
            (Line3.restrict_eq_zero_iff_forall (lMap l) f').mp (hlMap_van l hl) _
          rw [hf0, zero_mul]
        · -- Impossible by DoublyRuled.not_both_L1_L0_dvd!
          have hf'_deg' : f'.totalDegree = f.totalDegree := hf'_deg
          exact absurd ⟨hL1, hL0⟩
            (not_both_L1_L0_dvd f' hf'_irr (by omega) (by omega) hfz' hT0' hHess)
      · -- ¬ f' ∣ L0Poly f'
        refine ⟨L0Poly f', hL0, totalDegree_L0Poly_le f', ?_⟩
        intro l hl m hm hhit
        have h2 := two_lines_at_point_vanish f' (lMap l) (mMap m)
          ((-b * l.2.1) / (1 - (a + α * b) * l.2.1)) (l.2.1 / (1 - (a + α * b) * l.2.1))
          ((1 - b * m.2.1) / (α - (a + α * b) * m.2.1)) (m.2.1 / (α - (a + α * b) * m.2.1))
          ((1 - (a + α * b) * l.2.1) * m.1) ((α - (a + α * b) * m.2.1) * l.1)
          rfl rfl (hlMap_van l hl) (hmMap_van m hm) (hslope_ne l hl m hm) (hmeet l hl m hm hhit)
        have h1 := line_vanishing_Q2_Q3_Flec f' (lMap l)
          ((-b * l.2.1) / (1 - (a + α * b) * l.2.1)) (l.2.1 / (1 - (a + α * b) * l.2.1))
          rfl (hlMap_van l hl) ((1 - (a + α * b) * l.2.1) * m.1)
        have hlin := h1.2.2.2.1
        rw [h2.1, zero_mul, zero_add] at hlin
        exact hlin
    · -- ¬ f' ∣ L1Poly f'
      refine ⟨L1Poly f', hL1, totalDegree_L1Poly_le f', ?_⟩
      intro l hl m hm hhit
      exact (two_lines_at_point_vanish f' (lMap l) (mMap m)
        ((-b * l.2.1) / (1 - (a + α * b) * l.2.1)) (l.2.1 / (1 - (a + α * b) * l.2.1))
        ((1 - b * m.2.1) / (α - (a + α * b) * m.2.1)) (m.2.1 / (α - (a + α * b) * m.2.1))
        ((1 - (a + α * b) * l.2.1) * m.1) ((α - (a + α * b) * m.2.1) * l.1)
        rfl rfl (hlMap_van l hl) (hmMap_van m hm) (hslope_ne l hl m hm) (hmeet l hl m hm hhit)).1
  obtain ⟨G, hG_ndvd, hG_deg, hG_van⟩ := hex_G
  let Lbad := Lf.filter (fun l => (lMap l).restrict G = 0)
  let Mbad := Mf.filter (fun m => (mMap m).restrict G = 0)
  have hLbad_card : Lbad.card ≤ 11 * f.totalDegree ^ 2 := by
    let img := Lbad.image lMap
    have hcard : img.card = Lbad.card := by
      apply Finset.card_image_of_injOn
      intro l1 hl1 l2 hl2 heq
      exact hlMap_inj l1 (Finset.mem_filter.mp hl1).1 l2 (Finset.mem_filter.mp hl2).1 (congrArg Line3.pts heq)
    have hbd := card_lines_le_mul_deg hf'_irr hG_ndvd img
      (by
        intro L1 hL1' L2 hL2' hne hpts
        obtain ⟨l1, hl1, rfl⟩ := Finset.mem_image.mp hL1'
        obtain ⟨l2, hl2, rfl⟩ := Finset.mem_image.mp hL2'
        exact hne (congrArg lMap (hlMap_inj l1 (Finset.mem_filter.mp hl1).1
          l2 (Finset.mem_filter.mp hl2).1 hpts)))
      (by
        intro L hL'
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hL'
        exact hlMap_van l (Finset.mem_filter.mp hl).1)
      (by
        intro L hL'
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hL'
        exact (Finset.mem_filter.mp hl).2)
    rw [hcard, hf'_deg] at hbd
    have hG_deg' : G.totalDegree ≤ 11 * f.totalDegree := by rwa [hf'_deg] at hG_deg
    calc Lbad.card ≤ f.totalDegree * G.totalDegree := hbd
      _ ≤ f.totalDegree * (11 * f.totalDegree) := Nat.mul_le_mul_left _ hG_deg'
      _ = 11 * f.totalDegree ^ 2 := by ring
  have hMbad_card : Mbad.card ≤ 11 * f.totalDegree ^ 2 := by
    let img := Mbad.image mMap
    have hcard : img.card = Mbad.card := by
      apply Finset.card_image_of_injOn
      intro m1 hm1 m2 hm2 heq
      exact hmMap_inj m1 (Finset.mem_filter.mp hm1).1 m2 (Finset.mem_filter.mp hm2).1 (congrArg Line3.pts heq)
    have hbd := card_lines_le_mul_deg hf'_irr hG_ndvd img
      (by
        intro M1 hM1' M2 hM2' hne hpts
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hM1'
        obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp hM2'
        exact hne (congrArg mMap (hmMap_inj m1 (Finset.mem_filter.mp hm1).1
          m2 (Finset.mem_filter.mp hm2).1 hpts)))
      (by
        intro M hM'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hM'
        exact hmMap_van m (Finset.mem_filter.mp hm).1)
      (by
        intro M hM'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hM'
        exact (Finset.mem_filter.mp hm).2)
    rw [hcard, hf'_deg] at hbd
    have hG_deg' : G.totalDegree ≤ 11 * f.totalDegree := by rwa [hf'_deg] at hG_deg
    calc Mbad.card ≤ f.totalDegree * G.totalDegree := hbd
      _ ≤ f.totalDegree * (11 * f.totalDegree) := Nat.mul_le_mul_left _ hG_deg'
      _ = 11 * f.totalDegree ^ 2 := by ring
  have hG_deg' : G.totalDegree ≤ 11 * f.totalDegree := by rwa [hf'_deg] at hG_deg
  -- Bound incidences with l ∈ Lf \ Lbad
  have hgoodL : incCard (Lf \ Lbad) Mf ≤ 11 * f.totalDegree * Lf.card := by
    rw [incCard_eq_sum_L]
    calc ∑ l ∈ Lf \ Lbad, (Mf.filter (fun m => hitXY l m)).card
        ≤ ∑ _l ∈ Lf \ Lbad, 11 * f.totalDegree := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlLf : l ∈ Lf := (Finset.mem_sdiff.mp hl).1
          have hl_not : (lMap l).restrict G ≠ 0 := by
            intro h0; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨hlLf, h0⟩)
          let A := Mf.filter (fun m => hitXY l m)
          let φ : K × K × K → K := fun m => (1 - (a + α * b) * l.2.1) * m.1
          have hsub : A.image φ ⊆ ((lMap l).restrict G).roots.toFinset := by
            intro x hx
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hmMf, hhit⟩ := Finset.mem_filter.mp hm
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hl_not, Polynomial.IsRoot.def, Line3.eval_restrict]
            exact hG_van l hlLf m hmMf hhit
          have hinj : Set.InjOn φ (A : Set (K × K × K)) := by
            intro m1 hm1 m2 hm2 heq
            by_contra hne
            have h1 := mul_left_cancel₀ (hLx l hlLf) heq
            exact hM_x m1 (Finset.mem_filter.mp hm1).1 m2 (Finset.mem_filter.mp hm2).1 hne h1
          calc A.card = (A.image φ).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((lMap l).restrict G).roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ ((lMap l).restrict G).roots.card := Multiset.toFinset_card_le _
            _ ≤ ((lMap l).restrict G).natDegree := Polynomial.card_roots' _
            _ ≤ G.totalDegree := Line3.natDegree_restrict_le _ G
            _ ≤ 11 * f.totalDegree := hG_deg'
      _ = (Lf \ Lbad).card * (11 * f.totalDegree) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Lf.card * (11 * f.totalDegree) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      _ = 11 * f.totalDegree * Lf.card := mul_comm _ _
  -- Bound incidences with m ∈ Mf \ Mbad
  have hgoodM : incCard Lf (Mf \ Mbad) ≤ 11 * f.totalDegree * Mf.card := by
    rw [incCard_eq_sum_M]
    calc ∑ m ∈ Mf \ Mbad, (Lf.filter (fun l => hitXY l m)).card
        ≤ ∑ _m ∈ Mf \ Mbad, 11 * f.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmMf : m ∈ Mf := (Finset.mem_sdiff.mp hm).1
          have hm_not : (mMap m).restrict G ≠ 0 := by
            intro h0; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨hmMf, h0⟩)
          let A := Lf.filter (fun l => hitXY l m)
          let ψ : K × K × K → K := fun l => (α - (a + α * b) * m.2.1) * l.1
          have hsub : A.image ψ ⊆ ((mMap m).restrict G).roots.toFinset := by
            intro x hx
            obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hlLf, hhit⟩ := Finset.mem_filter.mp hl
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hm_not, Polynomial.IsRoot.def, Line3.eval_restrict]
            rw [← hmeet l hlLf m hmMf hhit]
            exact hG_van l hlLf m hmMf hhit
          have hinj : Set.InjOn ψ (A : Set (K × K × K)) := by
            intro l1 hl1 l2 hl2 heq
            by_contra hne
            have h1 := mul_left_cancel₀ (hMx m hmMf) heq
            exact hL_y l1 (Finset.mem_filter.mp hl1).1 l2 (Finset.mem_filter.mp hl2).1 hne h1
          calc A.card = (A.image ψ).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((mMap m).restrict G).roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ ((mMap m).restrict G).roots.card := Multiset.toFinset_card_le _
            _ ≤ ((mMap m).restrict G).natDegree := Polynomial.card_roots' _
            _ ≤ G.totalDegree := Line3.natDegree_restrict_le _ G
            _ ≤ 11 * f.totalDegree := hG_deg'
      _ = (Mf \ Mbad).card * (11 * f.totalDegree) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Mf.card * (11 * f.totalDegree) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      _ = 11 * f.totalDegree * Mf.card := mul_comm _ _
  -- Cover Lf × Mf by ((Lf \ Lbad) × Mf) ∪ (Lf × (Mf \ Mbad)) ∪ (Lbad × Mbad)
  have hcover : incCard Lf Mf ≤ incCard (Lf \ Lbad) Mf + incCard Lf (Mf \ Mbad) + incCard Lbad Mbad := by
    unfold incCard
    have hsub : (Lf ×ˢ Mf).filter (fun z => hitXY z.1 z.2) ⊆
        (((Lf \ Lbad) ×ˢ Mf).filter (fun z => hitXY z.1 z.2) ∪
         (Lf ×ˢ (Mf \ Mbad)).filter (fun z => hitXY z.1 z.2)) ∪
        (Lbad ×ˢ Mbad).filter (fun z => hitXY z.1 z.2) := by
      intro z hz
      obtain ⟨hzp, hhit⟩ := Finset.mem_filter.mp hz
      obtain ⟨hl, hm⟩ := Finset.mem_product.mp hzp
      by_cases hlB : z.1 ∈ Lbad
      · by_cases hmB : z.2 ∈ Mbad
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlB, hmB⟩, hhit⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl, Finset.mem_sdiff.mpr ⟨hm, hmB⟩⟩, hhit⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hl, hlB⟩, hm⟩, hhit⟩))
    calc ((Lf ×ˢ Mf).filter (fun z => hitXY z.1 z.2)).card
        ≤ ((((Lf \ Lbad) ×ˢ Mf).filter (fun z => hitXY z.1 z.2) ∪
            (Lf ×ˢ (Mf \ Mbad)).filter (fun z => hitXY z.1 z.2)) ∪
           (Lbad ×ˢ Mbad).filter (fun z => hitXY z.1 z.2)).card := Finset.card_le_card hsub
      _ ≤ (((Lf \ Lbad) ×ˢ Mf).filter (fun z => hitXY z.1 z.2) ∪
           (Lf ×ˢ (Mf \ Mbad)).filter (fun z => hitXY z.1 z.2)).card +
          ((Lbad ×ˢ Mbad).filter (fun z => hitXY z.1 z.2)).card := Finset.card_union_le _ _
      _ ≤ (((Lf \ Lbad) ×ˢ Mf).filter (fun z => hitXY z.1 z.2)).card +
          ((Lf ×ˢ (Mf \ Mbad)).filter (fun z => hitXY z.1 z.2)).card +
          ((Lbad ×ˢ Mbad).filter (fun z => hitXY z.1 z.2)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
  refine ⟨Lbad, Finset.filter_subset _ _, Mbad, Finset.filter_subset _ _, hLbad_card, hMbad_card, ?_⟩
  linarith [hcover, hgoodL, hgoodM]

/-! ### Part 5: Irreducible factorization of nonzero `Poly3 K` -/

/-- Any nonzero polynomial `Q : Poly3 K` over an infinite field has a finite set `F` of
irreducible factors with `∑ f ∈ F, f.totalDegree ≤ Q.totalDegree`, such that every line
in `V(Q)` lies in `V(f)` for some `f ∈ F`. -/
lemma exists_irred_factors_poly3 [DecidableEq K] [Infinite K] (Q : Poly3 K) (hQ : Q ≠ 0) :
    ∃ F : Finset (Poly3 K),
      (∀ f ∈ F, Irreducible f) ∧
      (∑ f ∈ F, f.totalDegree) ≤ Q.totalDegree ∧
      (∀ ℓ : Line3 K, ℓ.restrict Q = 0 → ∃ f ∈ F, ℓ.restrict f = 0) := by
  classical
  let m : Multiset (Poly3 K) := UniqueFactorizationMonoid.factors Q
  have hirr : ∀ f ∈ m, Irreducible f := fun f hf => UniqueFactorizationMonoid.irreducible_of_factor f hf
  have hassoc : Associated m.prod Q := UniqueFactorizationMonoid.factors_prod hQ
  obtain ⟨u, hu⟩ := hassoc
  -- Prove by induction on any multiset of nonzero polynomials that sum of degrees = degree of prod
  have hdeg_multiset : ∀ s : Multiset (Poly3 K), (∀ f ∈ s, f ≠ 0) →
      (s.map MvPolynomial.totalDegree).sum = s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _; simp [MvPolynomial.totalDegree_one]
    | cons a t ih =>
      intro hall
      have ha : a ≠ 0 := hall a (Multiset.mem_cons_self a t)
      have ht : ∀ f ∈ t, f ≠ 0 := fun f hf => hall f (Multiset.mem_cons_of_mem hf)
      have htp_ne : t.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => ht 0 h0 rfl)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, totalDegree_mul_eq ha htp_ne, ih ht]
  have hm_ne : ∀ f ∈ m, f ≠ 0 := fun f hf => (hirr f hf).ne_zero
  have hm_prod_ne : m.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hm_ne 0 h0 rfl)
  have hu_ne : (u : Poly3 K) ≠ 0 := u.ne_zero
  have hu_deg : (u : Poly3 K).totalDegree = 0 :=
    ((isUnit_poly3_iff (P := (u : Poly3 K))).mp u.isUnit).2
  have hQ_deg : (m.map MvPolynomial.totalDegree).sum = Q.totalDegree := by
    rw [hdeg_multiset m hm_ne, ← hu, totalDegree_mul_eq hm_prod_ne hu_ne, hu_deg, add_zero]
  refine ⟨m.toFinset, ?_, ?_, ?_⟩
  · intro f hf; exact hirr f (Multiset.mem_toFinset.mp hf)
  · rw [← hQ_deg]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le m)
    change (m.dedup.map MvPolynomial.totalDegree).sum ≤ (m.map MvPolynomial.totalDegree).sum
    conv_rhs => rw [ht, Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  · intro ℓ hℓQ
    rw [← hu, Line3.restrict_mul] at hℓQ
    have hu_eq : (u : Poly3 K) = MvPolynomial.C ((u : Poly3 K).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg
    have hc_ne : (u : Poly3 K).coeff 0 ≠ 0 := fun h0 => hu_ne (by rw [hu_eq, h0, map_zero])
    have hres_C : ∀ c : K, ℓ.restrict (MvPolynomial.C c) = Polynomial.C c := fun c => by
      unfold Line3.restrict; simp
    have hu_res : ℓ.restrict (u : Poly3 K) ≠ 0 := by
      rw [hu_eq, hres_C]
      exact Polynomial.C_ne_zero.mpr hc_ne
    have hm_res : ℓ.restrict m.prod = 0 := (mul_eq_zero.mp hℓQ).resolve_right hu_res
    -- Find a factor f ∈ m with ℓ.restrict f = 0
    have hex_m : ∀ s : Multiset (Poly3 K), ℓ.restrict s.prod = 0 → ∃ f ∈ s, ℓ.restrict f = 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro h0
        have h1 : ℓ.restrict (1 : Poly3 K) = (1 : K[X]) := by
          have : (1 : Poly3 K) = MvPolynomial.C (1 : K) := (map_one MvPolynomial.C).symm
          rw [this, hres_C, map_one]
        rw [Multiset.prod_zero, h1] at h0
        exact absurd h0 one_ne_zero
      | cons a t ih =>
        intro h0
        rw [Multiset.prod_cons, Line3.restrict_mul] at h0
        rcases mul_eq_zero.mp h0 with ha | ht
        · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
        · obtain ⟨f, hf, hfr⟩ := ih ht
          exact ⟨f, Multiset.mem_cons_of_mem hf, hfr⟩
    obtain ⟨f, hf, hfr⟩ := hex_m m hm_res
    exact ⟨f, Multiset.mem_toFinset.mpr hf, hfr⟩

/-! ### Part 6: Main Bipartite Line Incidence Bound (de Zeeuw / Rudnev Theorem) -/

/-- Helper: sum of squares is at most square of sum for natural numbers. -/
private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (g : α → ℕ) :
    ∑ x ∈ s, (g x) ^ 2 ≤ (∑ x ∈ s, g x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : (g a + ∑ x ∈ t, g x) ^ 2 = (g a) ^ 2 + 2 * g a * (∑ x ∈ t, g x) + (∑ x ∈ t, g x) ^ 2 := by ring
    omega

/-- Main balanced bipartite line incidence theorem over an algebraically closed field `K` of
characteristic `p > 2`: for `|L| = |M| = n ≤ p^2` (`xLine`s with distinct `y`-coordinates,
`yLine`s with distinct `x`-coordinates, every two `m1 ≠ m2 ∈ M` sharing at most `k` lines of `L`),
`incCard L M ≤ 1000000 * (n * Nat.sqrt n + k * n)`. -/
theorem bipartite_lines_bound [DecidableEq K] [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : 2 < p)
    (L M : Finset (K × K × K)) (n k : ℕ)
    (hLn : L.card = n) (hMn : M.card = n) (hnp : n ≤ p ^ 2)
    (hL_y : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.1 ≠ b.1)
    (hL_u : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.2.1 ≠ b.2.1)
    (hM_x : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.1 ≠ b.1)
    (hM_v : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.2.1 ≠ b.2.1)
    (hcap : ∀ m1 ∈ M, ∀ m2 ∈ M, m1 ≠ m2 →
      (L.filter (fun l => hitXY l m1 ∧ hitXY l m2)).card ≤ k) :
    incCard L M ≤ 1000000 * (n * Nat.sqrt n + k * n) := by
  classical
  induction n using Nat.strong_induction_on generalizing L M with
  | ind n ih =>
    by_cases hn_small : n ≤ 2 * 10 ^ 11
    · -- Base case: n ≤ 2 * 10^11
      by_cases hn0 : n = 0
      · subst hn0
        have hL0 : L = ∅ := Finset.card_eq_zero.mp hLn
        subst hL0; simp [incCard]
      · have hle_mul : incCard L M ≤ n * n := by
          calc incCard L M ≤ L.card * M.card := incCard_le_mul L M
            _ = n * n := by rw [hLn, hMn]
        let s := Nat.sqrt n
        have hs_pos : 1 ≤ s := by
          have : 1 ≤ n := Nat.pos_of_ne_zero hn0
          exact Nat.le_sqrt.mpr (by omega)
        have hlt_sq : n < (s + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt n
        have hn_le_4s2 : n ≤ 4 * s ^ 2 := by nlinarith
        have hn_le_C0s : n ≤ 1000000 * s := by
          by_contra hgt
          push Not at hgt
          nlinarith
        calc incCard L M ≤ n * n := hle_mul
          _ ≤ n * (1000000 * s) := Nat.mul_le_mul_left n hn_le_C0s
          _ = 1000000 * (n * s) := by ring
          _ ≤ 1000000 * (n * s + k * n) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    · -- Inductive case: n > 2 * 10^11
      push Not at hn_small
      let s := Nat.sqrt n
      have hs_sq_le : s ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hn_lt_s1 : n < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
      have hs_ge : 447213 ≤ s := by
        by_contra hlt; push Not at hlt; nlinarith
      have hn_le_4s2 : n ≤ 4 * s ^ 2 := by nlinarith
      by_contra hcontra
      push Not at hcontra
      -- Step 1: Trim low-degree lines from M
      let M' := M.filter (fun m => 250000 * s ≤ (L.filter (fun l => hitXY l m)).card)
      have hM'_sub : M' ⊆ M := Finset.filter_subset _ _
      have hM'_inc : 3 * incCard L M < 4 * incCard L M' := by
        have hsplit : incCard L M = incCard L M' + incCard L (M \ M') := by
          rw [incCard_eq_sum_M, incCard_eq_sum_M, incCard_eq_sum_M]
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM'_sub]
        have hlow : incCard L (M \ M') ≤ n * (250000 * s) := by
          rw [incCard_eq_sum_M]
          calc ∑ m ∈ M \ M', (L.filter (fun l => hitXY l m)).card
              ≤ ∑ _m ∈ M \ M', 250000 * s := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hnot : ¬ (250000 * s ≤ (L.filter (fun l => hitXY l m)).card) := fun h =>
                  (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1, h⟩)
                omega
            _ = (M \ M').card * (250000 * s) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ M.card * (250000 * s) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
            _ = n * (250000 * s) := by rw [hMn]
        nlinarith
      -- Step 2: Degree d0 and Chebyshev sampling with R = 100000
      let R : ℕ := 100000
      let u : ℕ := Nat.sqrt (24 * n / R)
      let d0 : ℕ := u + 1
      have hu_sq_le : u ^ 2 ≤ 24 * n / R := by simpa [sq] using Nat.sqrt_le (24 * n / R)
      have hu_lt : 24 * n / R < d0 ^ 2 := by simpa [sq, d0] using Nat.lt_succ_sqrt (24 * n / R)
      have hu_ge : 6928 ≤ u := by
        have hdiv : 48000000 ≤ 24 * n / R := by dsimp only [R]; omega
        by_contra hlt; push Not at hlt
        have hlt2 : 24 * n / R < (u + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (24 * n / R)
        nlinarith only [hdiv, hlt, hlt2]
      have hd0_sq : d0 ^ 2 ≤ 2 * u ^ 2 := by dsimp only [d0]; nlinarith only [hu_ge]
      have hd0_sq_n : 100000 * d0 ^ 2 ≤ 48 * n := by
        have h1 : 100000 * u ^ 2 ≤ 24 * n := by
          calc 100000 * u ^ 2 ≤ 100000 * (24 * n / 100000) := Nat.mul_le_mul_left 100000 hu_sq_le
            _ ≤ 24 * n := Nat.mul_div_le (24 * n) 100000
        nlinarith only [hd0_sq, h1]
      have hd0_le_s : d0 ≤ s := by
        by_contra hlt; push Not at hlt
        have hsq_lt : s ^ 2 < d0 ^ 2 := by nlinarith only [hlt]
        nlinarith only [hd0_sq_n, hn_le_4s2, hsq_lt]
      have hd0_lt_p : d0 < p := by
        by_contra hge; push Not at hge
        have : p ^ 2 ≤ d0 ^ 2 := Nat.pow_le_pow_left hge 2
        nlinarith only [hd0_sq_n, hnp, this, hn_small]
      have hdeg1_M' : ∀ m ∈ M', 2 * R * (d0 + 1) ≤ (L.filter (fun l => hitXY l m)).card := by
        intro m hm
        have hbase := (Finset.mem_filter.mp hm).2
        have hu4 : 4 * (d0 + 1) ≤ 5 * s := by
          have hd1 : (d0 + 1) ^ 2 ≤ 4 * d0 ^ 2 := by dsimp only [d0]; nlinarith only [hu_ge]
          have hsq : 16 * (d0 + 1) ^ 2 ≤ 25 * s ^ 2 := by nlinarith only [hd1, hd0_sq_n, hn_le_4s2]
          by_contra hgt; push Not at hgt; nlinarith only [hgt, hsq]
        dsimp only [R]; nlinarith only [hbase, hu4]
      have hdeg2_M' : ∀ m ∈ M', 400 * R ≤ (L.filter (fun l => hitXY l m)).card := by
        intro m hm
        have hbase := (Finset.mem_filter.mp hm).2
        dsimp only [R]; nlinarith only [hbase, hs_ge]
      obtain ⟨Lsub, hLsub_sub, hLsub_card, hMgood_inc⟩ :=
        chebyshev_sample L M' R d0 (by positivity) hdeg1_M' hdeg2_M'
      let Mgood := M'.filter (fun m => d0 + 1 ≤ (Lsub.filter (fun l => hitXY l m)).card)
      have hMgood_sub : Mgood ⊆ M := (Finset.filter_subset _ _).trans hM'_sub
      -- Step 3: Polynomial Q of degree ≤ d0 vanishing on all xLine l (l ∈ Lsub)
      have hchoose : Lsub.card * (d0 + 1) < (d0 + 3).choose 3 := by
        have h6 : 6 * (d0 + 3).choose 3 = (d0 + 3) * (d0 + 2) * (d0 + 1) := by
          have h2 : ∀ k : ℕ, 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
            intro k
            induction k with
            | zero => decide
            | succ j ihj =>
              rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
              nlinarith only [ihj]
          induction d0 with
          | zero => decide
          | succ k ih =>
            rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ]
            have hk2 := h2 (k + 1)
            nlinarith only [ih, hk2]
        have hLsub6 : 6 * Lsub.card ≤ 24 * n / R := by
          rw [Nat.le_div_iff_mul_le (by positivity : 0 < R)]
          rw [hLn] at hLsub_card
          nlinarith only [hLsub_card]
        have hlt_prod : 6 * Lsub.card < (d0 + 3) * (d0 + 2) := by nlinarith only [hLsub6, hu_lt]
        have hmul_lt : 6 * (Lsub.card * (d0 + 1)) < 6 * (d0 + 3).choose 3 := by nlinarith only [hlt_prod, h6]
        omega
      let linesSub : Finset (Line3 K) := Lsub.image (fun l => xLine l.1 l.2.1 l.2.2)
      have hlinesSub_card : linesSub.card * (d0 + 1) < (d0 + 3).choose 3 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ Finset.card_image_le) hchoose
      obtain ⟨Q, hQ_ne, hQ_deg, hQ_van⟩ := exists_poly_vanishing_on_lines linesSub d0 hlinesSub_card
      have hQ_Lsub : ∀ l ∈ Lsub, (xLine l.1 l.2.1 l.2.2).restrict Q = 0 := fun l hl =>
        hQ_van _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
      have hQ_Mgood : ∀ m ∈ Mgood, (yLine m.1 m.2.1 m.2.2).restrict Q = 0 := by
        intro m hm
        by_contra hm_not
        have hdeg_le := card_L_hit_le_deg Q m Lsub
          (fun a ha b hb hne => hL_y a (hLsub_sub ha) b (hLsub_sub hb) hne) hQ_Lsub hm_not
        have hdeg_ge := (Finset.mem_filter.mp hm).2
        omega
      -- Step 4: Factor Q into irreducibles F and partition Mgood across F
      obtain ⟨F, hF_irr, hF_deg_sum, hF_cover⟩ := exists_irred_factors_poly3 Q hQ_ne
      have hF_card_le : F.card ≤ d0 := by
        calc F.card = ∑ _f ∈ F, 1 := by simp
          _ ≤ ∑ f ∈ F, f.totalDegree := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hirr := hF_irr f hf
            by_contra h0
            have hd0' : f.totalDegree = 0 := by omega
            exact hirr.not_isUnit ((isUnit_poly3_iff (P := f)).mpr ⟨hirr.ne_zero, hd0'⟩)
          _ ≤ Q.totalDegree := hF_deg_sum
          _ ≤ d0 := hQ_deg
      have hMgood_ex : ∀ m ∈ Mgood, ∃ f ∈ F, (yLine m.1 m.2.1 m.2.2).restrict f = 0 := fun m hm =>
        hF_cover (yLine m.1 m.2.1 m.2.2) (hQ_Mgood m hm)
      let owner : {m : K × K × K // m ∈ Mgood} → Poly3 K :=
        fun m => Classical.choose (hMgood_ex m.1 m.2)
      have howner_mem : ∀ m : {m // m ∈ Mgood}, owner m ∈ F := fun m =>
        (Classical.choose_spec (hMgood_ex m.1 m.2)).1
      have howner_van : ∀ m : {m // m ∈ Mgood}, (yLine m.1.1 m.1.2.1 m.1.2.2).restrict (owner m) = 0 :=
        fun m => (Classical.choose_spec (hMgood_ex m.1 m.2)).2
      let Mf (f : Poly3 K) : Finset (K × K × K) :=
        Mgood.filter (fun m => ∃ hm : m ∈ Mgood, owner ⟨m, hm⟩ = f)
      let Lf (f : Poly3 K) : Finset (K × K × K) :=
        L.filter (fun l => (xLine l.1 l.2.1 l.2.2).restrict f = 0)
      have hMf_sub : ∀ f, Mf f ⊆ Mgood := fun f => Finset.filter_subset _ _
      have hMf_disj : Set.PairwiseDisjoint (F : Set (Poly3 K)) Mf := by
        intro f1 _ f2 _ hne
        change Disjoint (Mf f1) (Mf f2)
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        obtain ⟨_, hm1g, heq1⟩ := Finset.mem_filter.mp hm1
        obtain ⟨_, _, heq2⟩ := Finset.mem_filter.mp hm2
        exact hne (heq1.symm.trans heq2)
      have hMf_union : F.biUnion Mf = Mgood := by
        ext m
        simp only [Finset.mem_biUnion, Mf, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hm, _, _⟩; exact hm
        · intro hm; exact ⟨owner ⟨m, hm⟩, howner_mem ⟨m, hm⟩, hm, hm, rfl⟩
      have hMf_card_sum : ∑ f ∈ F, (Mf f).card = Mgood.card := by
        rw [← Finset.card_biUnion hMf_disj, hMf_union]
      have hMf_van : ∀ f ∈ F, ∀ m ∈ Mf f, (yLine m.1 m.2.1 m.2.2).restrict f = 0 := by
        intro f _ m hm
        obtain ⟨_, hmg, heq⟩ := Finset.mem_filter.mp hm
        rw [← heq]; exact howner_van ⟨m, hmg⟩
      -- Step 5: For each f ∈ F with 3 ≤ f.totalDegree, extract (Lbad_f, Mbad_f)
      have hfac_bad : ∀ f ∈ F, 3 ≤ f.totalDegree →
          ∃ Lbad_f ⊆ Lf f, ∃ Mbad_f ⊆ Mf f,
            Lbad_f.card ≤ 11 * f.totalDegree ^ 2 ∧ Mbad_f.card ≤ 11 * f.totalDegree ^ 2 ∧
            incCard (Lf f) (Mf f) ≤ 11 * f.totalDegree * ((Lf f).card + (Mf f).card) + incCard Lbad_f Mbad_f := by
        intro f hf hdeg3
        have hf_lt_p : f.totalDegree < p := by
          have hle : f.totalDegree ≤ ∑ g ∈ F, g.totalDegree :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf
          omega
        exact irreducible_factor_inc_bound f (hF_irr f hf) hdeg3 hf_lt_p (Lf f) (Mf f)
          (fun a ha b hb hne => hL_y a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
          (fun a ha b hb hne => hM_x a (hMgood_sub (hMf_sub f ha)) b (hMgood_sub (hMf_sub f hb)) hne)
          (fun l hl => (Finset.mem_filter.mp hl).2) (hMf_van f hf)
      let F3 := F.filter (fun f => 3 ≤ f.totalDegree)
      let LbadOf (f : Poly3 K) : Finset (K × K × K) :=
        if h : f ∈ F ∧ 3 ≤ f.totalDegree then Classical.choose (hfac_bad f h.1 h.2) else ∅
      let MbadOf (f : Poly3 K) : Finset (K × K × K) :=
        if h : f ∈ F ∧ 3 ≤ f.totalDegree then
          Classical.choose (Classical.choose_spec (hfac_bad f h.1 h.2)).2 else ∅
      have hbad_spec : ∀ f ∈ F3,
          LbadOf f ⊆ Lf f ∧ MbadOf f ⊆ Mf f ∧
          (LbadOf f).card ≤ 11 * f.totalDegree ^ 2 ∧ (MbadOf f).card ≤ 11 * f.totalDegree ^ 2 ∧
          incCard (Lf f) (Mf f) ≤ 11 * f.totalDegree * ((Lf f).card + (Mf f).card) +
            incCard (LbadOf f) (MbadOf f) := by
        intro f hf3
        have hf : f ∈ F ∧ 3 ≤ f.totalDegree := Finset.mem_filter.mp hf3
        have h1 := Classical.choose_spec (hfac_bad f hf.1 hf.2)
        have h2 := Classical.choose_spec h1.2
        simp only [LbadOf, MbadOf, dif_pos hf]
        exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
      let Lbad : Finset (K × K × K) := F3.biUnion LbadOf
      let Mbad : Finset (K × K × K) := F3.biUnion MbadOf
      have hLbad_sub : Lbad ⊆ L := by
        intro l hl
        obtain ⟨f, hf3, hlf⟩ := Finset.mem_biUnion.mp hl
        exact (Finset.mem_filter.mp ((hbad_spec f hf3).1 hlf)).1
      have hMbad_sub : Mbad ⊆ M := by
        intro m hm
        obtain ⟨f, hf3, hmf⟩ := Finset.mem_biUnion.mp hm
        exact hMgood_sub (hMf_sub f ((hbad_spec f hf3).2.1 hmf))
      have hLbad_card : Lbad.card ≤ 11 * d0 ^ 2 := by
        calc Lbad.card ≤ ∑ f ∈ F3, (LbadOf f).card := Finset.card_biUnion_le
          _ ≤ ∑ f ∈ F3, 11 * f.totalDegree ^ 2 := Finset.sum_le_sum fun f hf3 => (hbad_spec f hf3).2.2.1
          _ ≤ ∑ f ∈ F, 11 * f.totalDegree ^ 2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 11 * ∑ f ∈ F, f.totalDegree ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ 11 * (∑ f ∈ F, f.totalDegree) ^ 2 := Nat.mul_le_mul_left 11 (sum_sq_le_sq_sum F _)
          _ ≤ 11 * d0 ^ 2 := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (hF_deg_sum.trans hQ_deg) 2)
      have hMbad_card : Mbad.card ≤ 11 * d0 ^ 2 := by
        calc Mbad.card ≤ ∑ f ∈ F3, (MbadOf f).card := Finset.card_biUnion_le
          _ ≤ ∑ f ∈ F3, 11 * f.totalDegree ^ 2 := Finset.sum_le_sum fun f hf3 => (hbad_spec f hf3).2.2.2.1
          _ ≤ ∑ f ∈ F, 11 * f.totalDegree ^ 2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 11 * ∑ f ∈ F, f.totalDegree ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ 11 * (∑ f ∈ F, f.totalDegree) ^ 2 := Nat.mul_le_mul_left 11 (sum_sq_le_sq_sum F _)
          _ ≤ 11 * d0 ^ 2 := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left (hF_deg_sum.trans hQ_deg) 2)
      -- Step 6: Bound incCard Lbad Mbad by strong induction on n' = max Lbad.card Mbad.card
      let n' := max Lbad.card Mbad.card
      have hn'_100 : 100 * n' ≤ n := by
        have h1 : n' ≤ 11 * d0 ^ 2 := max_le hLbad_card hMbad_card
        nlinarith only [h1, hd0_sq_n]
      have hn'_lt : n' < n := by omega
      have hLpad_ex : ∃ Lpad, Lbad ⊆ Lpad ∧ Lpad ⊆ L ∧ Lpad.card = n' := by
        have hle : n' - Lbad.card ≤ (L \ Lbad).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLbad_sub, hLn]; omega
        obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hle
        refine ⟨Lbad ∪ E, Finset.subset_union_left, Finset.union_subset hLbad_sub (hE_sub.trans Finset.sdiff_subset), ?_⟩
        have hdisj : Disjoint Lbad E := Disjoint.mono_right hE_sub Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdisj, hE_card]
        have : Lbad.card ≤ n' := le_max_left _ _
        omega
      have hMpad_ex : ∃ Mpad, Mbad ⊆ Mpad ∧ Mpad ⊆ M ∧ Mpad.card = n' := by
        have hle : n' - Mbad.card ≤ (M \ Mbad).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMbad_sub, hMn]; omega
        obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hle
        refine ⟨Mbad ∪ E, Finset.subset_union_left, Finset.union_subset hMbad_sub (hE_sub.trans Finset.sdiff_subset), ?_⟩
        have hdisj : Disjoint Mbad E := Disjoint.mono_right hE_sub Finset.disjoint_sdiff
        rw [Finset.card_union_of_disjoint hdisj, hE_card]
        have : Mbad.card ≤ n' := le_max_right _ _
        omega
      obtain ⟨Lpad, hLpad_sup, hLpad_sub, hLpad_card⟩ := hLpad_ex
      obtain ⟨Mpad, hMpad_sup, hMpad_sub, hMpad_card⟩ := hMpad_ex
      have hbad_IH : incCard Lbad Mbad ≤ 1000000 * (n' * Nat.sqrt n' + k * n') := by
        calc incCard Lbad Mbad ≤ incCard Lpad Mpad := incCard_mono hLpad_sup hMpad_sup
          _ ≤ 1000000 * (n' * Nat.sqrt n' + k * n') :=
            ih n' hn'_lt Lpad Mpad hLpad_card hMpad_card (le_trans (le_of_lt hn'_lt) hnp)
              (fun a ha b hb hne => hL_y a (hLpad_sub ha) b (hLpad_sub hb) hne)
              (fun a ha b hb hne => hL_u a (hLpad_sub ha) b (hLpad_sub hb) hne)
              (fun a ha b hb hne => hM_x a (hMpad_sub ha) b (hMpad_sub hb) hne)
              (fun a ha b hb hne => hM_v a (hMpad_sub ha) b (hMpad_sub hb) hne)
              (fun m1 hm1 m2 hm2 hne =>
                (Finset.card_le_card (Finset.filter_subset_filter _ hLpad_sub)).trans
                  (hcap m1 (hMpad_sub hm1) m2 (hMpad_sub hm2) hne))
      have hbad_100 : 100 * incCard Lbad Mbad ≤ 1000000 * (n * s + k * n) := by
        have hsq_le : Nat.sqrt n' ≤ s := Nat.sqrt_le_sqrt (le_of_lt hn'_lt)
        have h1 : 100 * (n' * Nat.sqrt n' + k * n') ≤ n * s + k * n := by
          nlinarith only [hn'_100, hsq_le]
        nlinarith only [hbad_IH, h1]
      -- Step 7: Sum incidences over all irreducible factors f ∈ F
      have hMbad_disj : Set.PairwiseDisjoint (F3 : Set (Poly3 K)) MbadOf := by
        intro f1 hf1 f2 hf2 hne
        exact (hMf_disj (Finset.mem_filter.mp hf1).1 (Finset.mem_filter.mp hf2).1 hne).mono
          (hbad_spec f1 hf1).2.1 (hbad_spec f2 hf2).2.1
      have hsum_bad : ∑ f ∈ F3, incCard (LbadOf f) (MbadOf f) ≤ incCard Lbad Mbad := by
        calc ∑ f ∈ F3, incCard (LbadOf f) (MbadOf f)
            ≤ ∑ f ∈ F3, incCard Lbad (MbadOf f) :=
              Finset.sum_le_sum fun f hf3 => incCard_mono (Finset.subset_biUnion_of_mem LbadOf hf3) subset_rfl
          _ = ∑ f ∈ F3, ∑ m ∈ MbadOf f, (Lbad.filter (fun l => hitXY l m)).card := by
              refine Finset.sum_congr rfl fun f _ => incCard_eq_sum_M _ _
          _ = ∑ m ∈ F3.biUnion MbadOf, (Lbad.filter (fun l => hitXY l m)).card :=
              (Finset.sum_biUnion hMbad_disj).symm
          _ = incCard Lbad Mbad := (incCard_eq_sum_M Lbad Mbad).symm
      have hfactor_inc : ∀ f ∈ F,
          incCard L (Mf f) ≤ 25 * n * f.totalDegree + (k + 2) * (Mf f).card +
            (if f ∈ F3 then incCard (LbadOf f) (MbadOf f) else 0) := by
        intro f hf
        have hsplitL : incCard L (Mf f) = incCard (Lf f) (Mf f) + incCard (L \ Lf f) (Mf f) := by
          rw [incCard_eq_sum_L, incCard_eq_sum_L, incCard_eq_sum_L]
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have hoff : incCard (L \ Lf f) (Mf f) ≤ n * f.totalDegree := by
          rw [incCard_eq_sum_L]
          calc ∑ l ∈ L \ Lf f, ((Mf f).filter (fun m => hitXY l m)).card
              ≤ ∑ _l ∈ L \ Lf f, f.totalDegree := by
                refine Finset.sum_le_sum fun l hl => ?_
                have hlL : l ∈ L := (Finset.mem_sdiff.mp hl).1
                have hl_not : (xLine l.1 l.2.1 l.2.2).restrict f ≠ 0 := fun h0 =>
                  (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨hlL, h0⟩)
                exact card_M_hit_le_deg f l (Mf f)
                  (fun a ha b hb hne => hM_x a (hMgood_sub (hMf_sub f ha)) b (hMgood_sub (hMf_sub f hb)) hne)
                  (hMf_van f hf) hl_not
            _ = (L \ Lf f).card * f.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ L.card * f.totalDegree := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
            _ = n * f.totalDegree := by rw [hLn]
        have hLf_le : (Lf f).card ≤ n := by
          rw [← hLn]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hMf_le : (Mf f).card ≤ n := by
          rw [← hMn]; exact Finset.card_le_card ((hMf_sub f).trans hMgood_sub)
        by_cases hdeg3 : 3 ≤ f.totalDegree
        · have hf3 : f ∈ F3 := Finset.mem_filter.mpr ⟨hf, hdeg3⟩
          have hbd := (hbad_spec f hf3).2.2.2.2
          rw [if_pos hf3]
          nlinarith only [hsplitL, hoff, hbd, hLf_le, hMf_le]
        · have hf3_not : f ∉ F3 := fun h => hdeg3 (Finset.mem_filter.mp h).2
          rw [if_neg hf3_not, add_zero]
          have hdeg2 : f.totalDegree ≤ 2 := by omega
          have hdeg1 : 1 ≤ f.totalDegree := by
            by_contra h0
            have hd0' : f.totalDegree = 0 := by omega
            exact (hF_irr f hf).not_isUnit ((isUnit_poly3_iff (P := f)).mpr ⟨(hF_irr f hf).ne_zero, hd0'⟩)
          have hq := card_intersections_deg_le_two f (hF_irr f hf).ne_zero hdeg2 k (Lf f) (Mf f)
            (fun a ha b hb hne => hL_y a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
            (fun a ha b hb hne => hL_u a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
            (fun a ha b hb hne => hM_v a (hMgood_sub (hMf_sub f ha)) b (hMgood_sub (hMf_sub f hb)) hne)
            (fun l hl => (Finset.mem_filter.mp hl).2) (hMf_van f hf)
            (fun m1 hm1 m2 hm2 hne =>
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
                (hcap m1 (hMgood_sub (hMf_sub f hm1)) m2 (hMgood_sub (hMf_sub f hm2)) hne))
          have hq_inc : incCard (Lf f) (Mf f) ≤ 2 * (Lf f).card + (k + 2) * (Mf f).card := by
            unfold incCard hitXY
            exact hq
          nlinarith only [hsplitL, hoff, hq_inc, hLf_le, hdeg1]
      -- Final summation contradiction!
      have hMgood_tot : incCard L Mgood ≤ 25 * n * d0 + (k + 2) * n + incCard Lbad Mbad := by
        have hpart : incCard L Mgood = ∑ f ∈ F, incCard L (Mf f) := by
          rw [incCard_eq_sum_M, ← hMf_union, Finset.sum_biUnion hMf_disj]
          exact Finset.sum_congr rfl fun f _ => (incCard_eq_sum_M L (Mf f)).symm
        rw [hpart]
        calc ∑ f ∈ F, incCard L (Mf f)
            ≤ ∑ f ∈ F, (25 * n * f.totalDegree + (k + 2) * (Mf f).card +
                (if f ∈ F3 then incCard (LbadOf f) (MbadOf f) else 0)) :=
              Finset.sum_le_sum hfactor_inc
          _ = (∑ f ∈ F, 25 * n * f.totalDegree) + (∑ f ∈ F, (k + 2) * (Mf f).card) +
              (∑ f ∈ F, if f ∈ F3 then incCard (LbadOf f) (MbadOf f) else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = 25 * n * (∑ f ∈ F, f.totalDegree) + (k + 2) * (∑ f ∈ F, (Mf f).card) +
              ∑ f ∈ F3, incCard (LbadOf f) (MbadOf f) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter]
              congr 2
              ext f; simp [F3]
          _ ≤ 25 * n * d0 + (k + 2) * n + incCard Lbad Mbad := by
              have hMgood_le : Mgood.card ≤ n := by rw [← hMn]; exact Finset.card_le_card hMgood_sub
              rw [hMf_card_sum]
              exact Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_left _ (hF_deg_sum.trans hQ_deg))
                (Nat.mul_le_mul_left _ hMgood_le)) hsum_bad
      -- Contradiction: 9 * incCard L M < 16 * incCard L Mgood, while 1600 * incCard L Mgood ≤ 900 * C0 * (n * s + k * n)!
      have hMgood_inc' : 3 * incCard L M' ≤ 4 * incCard L Mgood := hMgood_inc
      have h9_16 : 9 * incCard L M < 16 * incCard L Mgood := by nlinarith only [hM'_inc, hMgood_inc']
      have hcontra' : 1000000 * (n * s + k * n) < incCard L M := hcontra
      nlinarith only [h9_16, hcontra', hMgood_tot, hbad_100, hd0_le_s, hs_ge]

end

end Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.BipartiteLines
