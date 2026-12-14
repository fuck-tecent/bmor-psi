import Conjectures.Erdos.Ms19VojtaProductCount.JetInterpretation
import Conjectures.Erdos.Ms19VojtaProductCount.FinitePlaceCost

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Polynomial Families

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

structure Menu (h : Unlimited H) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation (small h) M.Q M.Q
  y : A → I → M.Q
  j : A → M.Q
  base : A
  jacobian (a) : jac D (y a) = j a
  j_ne (a) : j a ≠ 0
  generates (a i) : y a i ∈ IntermediateField.adjoin (small h) (Set.range (y base))
  modest (a i) : y a i ∈ M.modestField .rat h

namespace Menu

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I] (P : Menu h I A)

def Integral : Prop := ∀ a i, Whole (P.y a i)

theorem jac_ne (a) : jac P.D (P.y a) ≠ 0 := by rw [P.jacobian]; exact P.j_ne _

theorem y_ne (a i) : P.y a i ≠ 0 := ne_of_jac (P.jac_ne a) i

end Menu

def FullBound (h : Unlimited H) (integral : Prop) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (P : Menu h I A),
    (integral → P.Integral) →
  ∀ (g : M.Cost .rat),
    (∀ v, ∃ a, g v ≤ M.logAbs (P.j a) v - full (P.y a) v) →
    Minor H (M.mean g)

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end

-- Independent Perturbations

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

class Finishing (M : ManySortedModel C) [M.Basic] : Prop extends AuxiliaryLaws M where
  exists_st (r : ℝ) : ∃ x : M.R, Limited x ∧ st x = r
  integer {x : M.Z} : Limited (M.ofInt x : M.R) → ∃ z : ℤ, x = z

variable (h : Unlimited H) {N : ℕ} (hN : 0 < N)

def Noise (H : M.R) (N : ℕ) (x : M.Q) : Prop :=
  x ≠ 0 ∧ Whole x ∧ M.height x ≤ H / N

include hN

theorem Noise.modest {x} (hx : Noise H N x) : x ∈ M.modestField .rat h :=
  (Modest.self h.nonneg).of_le (M.height_nonneg _)
    (hx.2.2.trans (div_le_self h.nonneg (Nat.one_le_cast.mpr hN)))

theorem noise [Finishing M] : ∃ u : ℕ → M.Q, (∀ i, Noise H N (u i)) ∧
    AlgebraicIndependent (small h) u := by
  obtain ⟨v, hv, hg⟩ := AuxiliaryLaws.grid (M := M)
  have mods (x) (hx : x ∈ M.modestField .rat h) : Modest H (M.logAbs x v) :=
    (show Modest H (M.height x) from hx).of_abs_le ((v.abs_logAbs_rat_le x).trans (le_abs_self _))

  let σ := fun x => st (M.logAbs x v / H)
  have hab : -(N : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
  refine exists_independent_of_slopes v.abv (v.isNonarchimedean hv)
    (M.modestField .rat h) ?_ σ ?_ ?_ ?_ _ hab ?_
  · intro z; exact (show Little H (M.height z.val) from z.property).modest
  · intro x y he
    simp only [σ, logAbs_apply, he]
  · intro z
    exact ((show Little H (M.height z.val) from z.property).of_abs_le
      ((v.abs_logAbs_rat_le z.val).trans (le_abs_self _))).st_div_eq_zero
  · intro x hx y hy hx0 hy0
    unfold σ
    rw [M.logAbs_mul hx0 hy0, Cost.plus_apply, add_div]
    exact (mods x hx).limited_div.st_add (mods y hy).limited_div

  intro r hr
  obtain ⟨t, ht, et⟩ := Finishing.exists_st (M := M) (-r)
  have hinv : Limited (N : M.R)⁻¹ :=
    limited_inv_of_st_ne (by rw [st_natCast]; positivity)
  have ht0 : 0 < t := Limited.zero.lt ht (by rw [et, st_zero]; exact neg_pos.mpr hr.2)
  have htN : t < (N : M.R)⁻¹ :=
    ht.lt hinv (by rw [et, st_inv, st_natCast]; exact neg_lt.mp hr.1)
  obtain ⟨x, hxw, hx0, hxh, hxe⟩ := hg (H * t) (mul_nonneg h.nonneg ht0.le)
  have hn : Noise H N x := by
    refine ⟨hx0, hxw, hxh.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left htN.le h.nonneg
  refine ⟨x, hn.modest h hN, hx0, hn, ?_⟩
  have hl : Little H (H * t + M.logAbs x v) :=
    (Limited.one.little h).of_abs_le (hxe.trans (le_abs_self _))
  have e := hl.st_div_eq_zero
  rw [add_div, mul_div_cancel_left₀ _ h.pos.ne',
    ht.st_add (mods x (hn.modest h hN)).limited_div, et] at e
  exact (neg_add_eq_zero.mp e).symm

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end

-- Auxiliary Expansion

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]

open IntermediateField

def Menu.ground (P : Menu h I A) :=
  adjoin (small h) (Set.range (P.y P.base))

structure Expansion (P : Menu h I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → M.Q
  w_ne (p j) : w p j ≠ 0
  w_mem (p j) : w p j ∈ P.ground
  w_mod (p j) : w p j ∈ M.modestField .rat h

namespace Expansion

variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

def z (t : J → M.Q) (p : A × B) (j : J) : M.Q := e.w p j * t j

def coords (t : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => P.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

variable {t : J → M.Q}

theorem z_ne (ht : ∀ j, t j ≠ 0) (p j) : e.z t p j ≠ 0 :=
  mul_ne_zero (e.w_ne p j) (ht j)

theorem coords_ne (ht : ∀ j, t j ≠ 0) (p k) : e.coords t p k ≠ 0 := by
  cases k with
  | inl i => exact mul_ne_zero (P.y_ne _ _) (zpow_ne_zero _ (e.z_ne ht p _))
  | inr j => exact e.z_ne ht p j

private theorem coords_mod (ht : ∀ j, t j ∈ M.modestField .rat h) (p k) :
    e.coords t p k ∈ M.modestField .rat h := by
  have hz (j) : e.z t p j ∈ M.modestField .rat h := mul_mem (e.w_mod p j) (ht j)
  cases k with
  | inl i => exact mul_mem (P.modest _ _) (zpow_mem (hz _) _)
  | inr j => exact hz j

private theorem generates (ht : ∀ j, t j ≠ 0) (b : B) (p k) :
    e.coords t p k ∈ adjoin (small h) (Set.range (e.coords t (P.base, b))) := by
  let a := (P.base, b)
  let F := adjoin (small h) (Set.range (e.coords t a))
  have mem k' : e.coords t a k' ∈ F := subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : e.z t a j ∈ F := mem (.inr j)
  have hF : P.ground ≤ F := by
    rw [Menu.ground, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hm := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords, Sum.elim_inl, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at hm
    exact hm
  have ht' j : t j ∈ F := by
    have hm := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, mul_div_cancel_left₀ _ (e.w_ne a j)] at hm
    exact hm
  have hz' j : e.z t p j ∈ F := F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inl i => exact F.mul_mem (hF (P.generates _ _)) (zpow_mem (hz' _) _)
  | inr j => exact hz' j

theorem z_mul (r u : J → M.Q) (p j) : e.z (r * u) p j = e.z r p j * u j :=
  (mul_assoc ..).symm

theorem exists_menu [Finishing M] [Fintype J] [DecidableEq J]
    [Nonempty B] [Finite B] [Finite A]
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    {N : ℕ} (hN : 0 < N) :
    ∃ (u : J → M.Q) (P' : Menu h (I ⊕ J) (A × B)), (∀ j, Noise H N (u j)) ∧
      P'.y = e.coords (r * u) ∧ ∀ p, P'.j p = P.j p.1 := by
  obtain ⟨w, hw, hi⟩ := noise h hN
  let S := Set.range (Function.uncurry P.y) ∪ Set.range (Function.uncurry (e.z r))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨f, E, h0, hid⟩ := select J hi hs
  let u := w ∘ f
  have ht (j) : (r * u) j ≠ 0 := mul_ne_zero (hr j) (hw (f j)).1
  refine ⟨u, {
    D := Sum.elim P.D E
    y := e.coords (r * u)
    j := fun p => P.j p.1
    base := (P.base, Classical.ofNonempty)
    jacobian := ?_
    j_ne := fun _ => P.j_ne _
    generates := e.generates ht _
    modest := e.coords_mod (fun j => mul_mem (hm j) ((hw _).modest h hN))
  }, fun _ => hw _, rfl, fun _ => rfl⟩
  intro p
  rw [← P.jacobian]
  refine jac_expand _ (P.y_ne _) (e.z_ne ht p) ?_ ?_ _ _
  · intro j i; exact h0 j _ (.inl ⟨(p.1, i), rfl⟩)
  · intro j l
    rw [z_mul, ld_mul _ (e.z_ne hr p l) (show u l ≠ 0 from (hw _).1),
      h0 j (e.z r p l) (.inr ⟨(p, l), rfl⟩), zero_add]
    exact hid j l

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end

-- Expansion Bounds

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

theorem minor_of_error {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H B x : K} (h : Unlimited H) (hB : Modest H B)
    (hx : ∀ n : ℕ, 0 < n → Minor H (x - B / n)) : Minor H x := by
  intro k
  obtain ⟨m, hm⟩ := hB
  let n := 2 * k * m + 1
  have hn : 0 < n := Nat.succ_pos _
  have h1 := hx n hn (2 * k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h1
  have h2 : 2 * k * (B / n) ≤ H := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm H]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h.nonneg
    exact_mod_cast (Nat.le_succ _ : 2 * k * m ≤ n)
  linarith only [h1, h2]

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

private theorem height_zpow_le (x : M.Q) (n : ℤ) :
    M.height (x ^ n) ≤ n.natAbs * M.height x := by
  have hn (k : ℕ) : M.height (x ^ k) ≤ k * M.height x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (M.height_mul_le _ _).trans (add_le_add_left ih _)
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hn n
  | negSucc n => rw [zpow_negSucc, M.height_inv]; exact hn n.succ

namespace Expansion
variable {h : Unlimited H} {I A : Type} [Fintype I] [DecidableEq I]
variable {P : Menu h I A} {J B : Type} (e : Expansion P J B)

private def factor (u : J → M.Q) (p : A × B) : I ⊕ J → M.Q :=
  Sum.elim (fun i => u (e.key p i) ^ e.n p i) u

private theorem coords_mul (r u : J → M.Q) (p) :
    e.coords (r * u) p = e.coords r p * e.factor u p := by
  funext k
  cases k with
  | inl i =>
    simp only [coords, factor, Pi.mul_apply, Sum.elim_inl, z_mul, mul_zpow, mul_assoc]
  | inr j => exact e.z_mul ..

private theorem factor_ne {u : J → M.Q} (hu : ∀ j, u j ≠ 0) (p k) :
    e.factor u p k ≠ 0 := by
  cases k with
  | inr j => exact hu j
  | inl i => exact zpow_ne_zero _ (hu _)

private def wt (p : A × B) : I ⊕ J → ℕ :=
  Sum.elim (fun i => (e.n p i).natAbs) (fun _ => 1)

private theorem factor_small {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) (p k) :
    M.height (e.factor u p k) ≤ e.wt p k * (H / N) := by
  cases k with
  | inr j =>
    simp only [wt, Sum.elim_inr, Nat.cast_one, one_mul]
    exact (hu j).2.2
  | inl i =>
    exact (height_zpow_le _ _).trans
      (mul_le_mul_of_nonneg_left (hu _).2.2 (Nat.cast_nonneg _))

variable [Fintype A] [Fintype J] [Fintype B]

private def budget : M.R :=
  ∑ p, ∑ k, 2 * (e.wt p k * H)

private theorem budget_modest : Modest H e.budget :=
  Modest.sum fun _ _ => Modest.sum fun _ _ => (Limited.ofNat 2).mul_modest
    ((Limited.natCast _).mul_modest (Modest.self h.nonneg))

private theorem mean_factors {u : J → M.Q} {N : ℕ} (hu : ∀ j, Noise H N (u j)) :
    M.mean (∑ p, full (e.factor u p)) ≤ e.budget / N := by
  simp only [mean_sum, budget, Finset.sum_div]
  refine Finset.sum_le_sum fun p _ =>
    (mean_full_le _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (e.factor_small hu p k) zero_le_two

theorem compare [Finishing M] [Nonempty B] {integral : Prop}
    (hb : FullBound h integral)
    {r : J → M.Q} (hr : ∀ j, r j ≠ 0) (hm : ∀ j, r j ∈ M.modestField .rat h)
    (hi : integral → (∀ p i, e.n p i = 1) ∧ ∀ p k, Whole (e.coords r p k))
    {g : M.Cost .rat}
    (hg : ∀ v, ∃ p : A × B, g v ≤ M.logAbs (P.j p.1) v - full (e.coords r p) v) :
    Minor H (M.mean g) := by
  classical
  refine minor_of_error h e.budget_modest fun N hN => ?_
  obtain ⟨u, P', hu, hy, hj⟩ := e.exists_menu hr hm hN
  have hi' (hi₀ : integral) : P'.Integral := by
    intro p k
    rw [hy, coords_mul]
    refine AuxiliaryLaws.mul ((hi hi₀).2 p k) ?_
    cases k with
    | inl i =>
      rw [factor, Sum.elim_inl, (hi hi₀).1, zpow_one]
      exact (hu _).2.1
    | inr j => exact (hu j).2.1
  let err := ∑ p, full (e.factor u p)
  refine (hb P' hi' (g - err) ?_).of_le ?_
  · intro v
    obtain ⟨p, hp⟩ := hg v
    have hs : full (e.factor u p) ≤ err :=
      Finset.single_le_sum (fun i _ => full_nonneg (e.factor u i)) (Finset.mem_univ p)
    have hc : full (P'.y p) ≤ full (e.coords r p) + err := by
      rw [hy, e.coords_mul]
      exact (full_mul_le _ _ (e.coords_ne hr p) (e.factor_ne (fun j => (hu j).1) p)).trans
        (add_le_add_right hs _)
    have hv := Cost.le_iff.mp hc v
    rw [Cost.plus_apply] at hv
    refine ⟨p, ?_⟩
    rw [hj, Cost.sub_apply]
    linarith only [hp, hv]
  · simpa only [mean_sub] using sub_le_sub_left (e.mean_factors hu) (M.mean g)

end Expansion

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end
