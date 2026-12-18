import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Erdos.Ms14HallSubgroupMobiusFormulaAndAbsSum

namespace Ms14PGroupAux

lemma zmod_pow_neZero {p : ℕ} [hp : Fact (Nat.Prime p)] (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k hp.out.ne_zero⟩

lemma zmod_subsingleton_of_eq_one {n : ℕ} (h : n = 1) : Subsingleton (ZMod n) := by
  subst h; infer_instance

local instance (p : ℕ) [hp : Fact (Nat.Prime p)] (k : ℕ) : NeZero (p ^ k) := zmod_pow_neZero k
local instance (p : ℕ) : Subsingleton (ZMod (p ^ 0)) := zmod_subsingleton_of_eq_one (pow_zero p)
local instance (p a : ℕ) : Subsingleton (ZMod (p ^ min 0 a)) := zmod_subsingleton_of_eq_one (by simp)
local instance (p a : ℕ) : Subsingleton (ZMod (p ^ min a 0)) := zmod_subsingleton_of_eq_one (by simp)

lemma zmod_pow_ann {p k n : ℕ} (h : n ≤ k) (x : ZMod (p ^ n)) : p ^ k • x = 0 := by
  have heq : ((p ^ k : ℕ) : ZMod (p ^ n)) = 0 :=
    (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ n)).mpr (pow_dvd_pow p h)
  rw [nsmul_eq_mul, heq, zero_mul]

lemma zmod_pow_mul_zero {p k n : ℕ} [hp : Fact (Nat.Prime p)] (x : ZMod (p ^ n)) :
    (k : ZMod (p ^ n)) * x = k • x := (nsmul_eq_mul k x).symm

lemma zmod_castHom_val_eq {p m n : ℕ} [hp : Fact (Nat.Prime p)]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : n = m) (x : ZMod (p ^ m)) :
    ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) ((x.val : ℕ) : ZMod (p ^ n)) =
      ZMod.castHom (dvd_pow_self p (by omega : m ≠ 0)) (ZMod p) x := by
  subst hmn
  rw [ZMod.natCast_zmod_val]

lemma p_sq_sub_one {p : ℕ} (hp : 1 ≤ p) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp, h1]; ring

lemma p_sq_sub_p {p : ℕ} (hp : 1 ≤ p) : p ^ 2 - p = p * (p - 1) := by
  have h1 : p ≤ p ^ 2 := by nlinarith
  zify [hp, h1]; ring

lemma zmod_pow_smul_cast {p k d m n : ℕ} [Fact (Nat.Prime p)] (x : ZMod (p ^ m)) :
    p ^ k • ((p ^ d * x.val : ℕ) : ZMod (p ^ n)) = ((p ^ (k + d) * x.val : ℕ) : ZMod (p ^ n)) := by
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add]

lemma card_subtype_equiv {α β : Type*} [Fintype β] (e : α ≃ β) (P : α → Prop)
    [DecidablePred (fun b => P (e.symm b))] :
    Nat.card {a : α // P a} = (Finset.univ.filter (fun b => P (e.symm b))).card := by
  have he : {a : α // P a} ≃ {b : β // P (e.symm b)} :=
    { toFun := fun ⟨a, ha⟩ => ⟨e a, by rwa [Equiv.symm_apply_apply]⟩
      invFun := fun ⟨b, hb⟩ => ⟨e.symm b, hb⟩
      left_inv := fun ⟨a, _⟩ => Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨b, _⟩ => Subtype.ext (e.apply_symm_apply b) }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_zmod_pow {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) :
    Nat.card (ZMod (p ^ k)) = p ^ k := by
  letI := zmod_pow_neZero (p := p) k
  simp [Nat.card_eq_fintype_card]

lemma zmod_castHom_fiber {p k : ℕ} [hp : Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    ∀ r : ZMod p,
      ((Finset.univ : Finset (ZMod (p ^ k))).filter
        (fun x => ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x = r)).card =
        p ^ (k - 1) := by
  letI := zmod_pow_neZero (p := p) k
  letI := zmod_pow_neZero (p := p) (k - 1)
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let φ := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  intro r
  refine (Finset.card_bij (fun (t : Fin (p ^ (k - 1))) _ =>
      ((r.val + p * t.val : ℕ) : ZMod (p ^ k))) ?_ ?_ ?_).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro t₁ _ t₂ _ heq
    rw [ZMod.natCast_eq_natCast_iff] at heq
    have hmod : (r.val + p * t₁.val) % p ^ k = (r.val + p * t₂.val) % p ^ k := heq
    have hpk : p ^ k = p * p ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ']
    have hlt1 : r.val + p * t₁.val < p ^ k := by
      have hr := r.val_lt; have ht := t₁.isLt; rw [hpk]; nlinarith
    have hlt2 : r.val + p * t₂.val < p ^ k := by
      have hr := r.val_lt; have ht := t₂.isLt; rw [hpk]; nlinarith
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.out.pos (by omega))
  · intro x hx
    have hφ : φ x = r := (Finset.mem_filter.mp hx).2
    have hpk : p ^ k = p * p ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ']
    have hmod : x.val % p = r.val := by
      have : ((x.val : ℕ) : ZMod p) = r := by simpa [φ] using hφ
      rw [← this, ZMod.val_natCast]
    have hlt : x.val / p < p ^ (k - 1) := by
      exact Nat.div_lt_of_lt_mul (x.val_lt.trans_eq hpk)
    refine ⟨⟨x.val / p, hlt⟩, Finset.mem_univ _, ?_⟩
    have hdiv : r.val + p * (x.val / p) = x.val := by
      rw [← hmod]; linarith [Nat.mod_add_div x.val p]
    rw [hdiv, ZMod.natCast_zmod_val]

lemma card_preimage_pred {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β) (P : β → Prop) [DecidablePred P] (c : ℕ)
    (hfib : ∀ b : β, ((Finset.univ : Finset α).filter (fun a => f a = b)).card = c) :
    ((Finset.univ : Finset α).filter (fun a => P (f a))).card =
      c * ((Finset.univ : Finset β).filter P).card := by
  have hbi : (Finset.univ : Finset α).filter (fun a => P (f a)) =
      ((Finset.univ : Finset β).filter P).biUnion (fun b => (Finset.univ : Finset α).filter (fun a => f a = b)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨f a, h, rfl⟩, fun ⟨b, hb, he⟩ => he ▸ hb⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun b _ => hfib b]; simp [mul_comm]
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun a h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

lemma card_zmod_not_dvd {p k : ℕ} [hp : Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    letI := zmod_pow_neZero (p := p) k
    ((Finset.univ : Finset (ZMod (p ^ k))).filter
      (fun x => ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0)).card =
      p ^ (k - 1) * (p - 1) := by
  letI := zmod_pow_neZero (p := p) k
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [card_preimage_pred _ (fun r : ZMod p => r ≠ 0) (p ^ (k - 1)) (zmod_castHom_fiber hk)]
  congr 1
  have : (Finset.univ : Finset (ZMod p)).filter (fun r => r ≠ 0) = (Finset.univ : Finset (ZMod p)).erase 0 := by
    ext r; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

lemma card_zmod_pair_nonzero {p : ℕ} [hp : Fact (Nat.Prime p)] :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x ≠ (0, 0))).card = p ^ 2 - 1 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  have : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => x ≠ (0, 0)) =
      (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0) := by ext x; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    ZMod.card, sq]

lemma card_gl2_fp {p : ℕ} [hp : Fact (Nat.Prime p)] :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0)).card = (p ^ 2 - 1) * (p ^ 2 - p) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  have hfib : ∀ (ab : ZMod p × ZMod p),
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun cd => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0)).card =
        if ab = (0, 0) then 0 else p * (p - 1) := by
    intro ⟨a, b⟩
    split_ifs with h0
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp
    · by_cases ha : a = 0
      · subst ha
        have hb : b ≠ 0 := fun h => h0 (Prod.ext rfl h)
        have hset : (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun cd => 0 * cd.2 - b * cd.1 ≠ 0) =
            ((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ (Finset.univ : Finset (ZMod p)) := by
          ext ⟨c, d⟩; simp [hb, mul_eq_zero, neg_eq_zero]
        rw [hset, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, mul_comm]
      · have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun cd => (a, b).1 * cd.2 - (a, b).2 * cd.1 ≠ 0)).card =
            ((Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0)).card := by
          refine (Finset.card_bij (s := (Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0))
            (fun cu _ => (cu.1, (cu.2 + b * cu.1) * a⁻¹)) ?_ ?_ ?_).symm
          · intro ⟨c, u⟩ hcu
            have hu : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hcu).2).1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
            have : a * ((u + b * c) * a⁻¹) - b * c = u := by field_simp [ha]; ring
            rw [this]; exact hu
          · intro ⟨c₁, u₁⟩ _ ⟨c₂, u₂⟩ _ heq
            rcases Prod.mk.inj heq with ⟨rfl, h2⟩
            have : u₁ + b * c₁ = u₂ + b * c₁ := mul_right_cancel₀ (inv_ne_zero ha) h2
            exact Prod.ext rfl (add_right_cancel this)
          · intro ⟨c, d⟩ hcd
            have hne : a * d - b * c ≠ 0 := (Finset.mem_filter.mp hcd).2
            refine ⟨(c, a * d - b * c), Finset.mem_product.mpr ⟨Finset.mem_univ c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩, ?_⟩
            refine Prod.ext rfl ?_
            field_simp [ha]; ring
        rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hsum : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0)).card =
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun ab => ab ≠ (0, 0))).sum
        (fun ab => ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun cd => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0)).card) := by
    let e4 : (ZMod p × ZMod p × ZMod p × ZMod p) ≃ (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
      { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))
        invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have h0 : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0)).card =
        ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        (fun s => s.1.1 * s.2.2 - s.1.2 * s.2.1 ≠ 0)).card :=
      Finset.card_bij (fun t _ => e4 t) (fun t ht => by simpa [e4] using ht)
        (fun _ _ _ _ h => e4.injective h) (fun s hs => ⟨e4.symm s, by simpa [e4] using hs, e4.apply_symm_apply s⟩)
    have hcast : ∀ (ab : ZMod p × ZMod p),
        (Finset.univ : Finset (ZMod p × ZMod p)).sum
          (fun cd => if ab.1 * cd.2 - ab.2 * cd.1 ≠ 0 then 1 else 0) =
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun cd => ab.1 * cd.2 - ab.2 * cd.1 ≠ 0)).card :=
      fun ab => (Finset.card_filter _ _).symm
    rw [h0, Finset.card_filter, Fintype.sum_prod_type]
    dsimp only
    simp_rw [hcast]
    rw [← Finset.sum_subset (Finset.filter_subset (fun ab : ZMod p × ZMod p => ab ≠ (0, 0)) Finset.univ)]
    intro ab _ hab
    have hab0 : ab = (0, 0) := by simpa using hab
    rw [hfib, if_pos hab0]
  rw [hsum, Finset.sum_congr rfl fun ab hab => by rw [hfib, if_neg (Finset.mem_filter.mp hab).2],
    Finset.sum_const, card_zmod_pair_nonzero, smul_eq_mul]
  have hp2 : 2 ≤ p := hp.out.two_le
  have : p * (p - 1) = p ^ 2 - p := by
    rw [Nat.mul_sub_left_distrib, sq, mul_one]
  rw [this]

lemma card_gl2_lift {p a b c d : ℕ} [hp : Fact (Nat.Prime p)]
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    letI := zmod_pow_neZero (p := p) a
    letI := zmod_pow_neZero (p := p) b
    letI := zmod_pow_neZero (p := p) c
    letI := zmod_pow_neZero (p := p) d
    let fa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
    let fb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
    let fc := ZMod.castHom (dvd_pow_self p (by omega : c ≠ 0)) (ZMod p)
    let fd := ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)
    ((Finset.univ : Finset (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c) × ZMod (p ^ d))).filter
      (fun t => fa t.1 * fd t.2.2.2 - fb t.2.1 * fc t.2.2.1 ≠ 0)).card =
      p ^ (a - 1 + (b - 1) + (c - 1) + (d - 1)) * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI := zmod_pow_neZero (p := p) c
  letI := zmod_pow_neZero (p := p) d
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let fa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  let fb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
  let fc := ZMod.castHom (dvd_pow_self p (by omega : c ≠ 0)) (ZMod p)
  let fd := ZMod.castHom (dvd_pow_self p (by omega : d ≠ 0)) (ZMod p)
  let F : ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c) × ZMod (p ^ d) →
      ZMod p × ZMod p × ZMod p × ZMod p := fun t => (fa t.1, fb t.2.1, fc t.2.2.1, fd t.2.2.2)
  have hfib : ∀ r : ZMod p × ZMod p × ZMod p × ZMod p,
      ((Finset.univ).filter (fun t => F t = r)).card = p ^ (a - 1 + (b - 1) + (c - 1) + (d - 1)) := by
    rintro ⟨r1, r2, r3, r4⟩
    have hset : (Finset.univ).filter (fun t => F t = (r1, r2, r3, r4)) =
        (Finset.univ.filter (fun x => fa x = r1)) ×ˢ
        ((Finset.univ.filter (fun x => fb x = r2)) ×ˢ
        ((Finset.univ.filter (fun x => fc x = r3)) ×ˢ
         (Finset.univ.filter (fun x => fd x = r4)))) := by
      ext ⟨t1, t2, t3, t4⟩; simp [F, and_assoc]
    rw [hset, Finset.card_product, Finset.card_product, Finset.card_product,
      zmod_castHom_fiber ha, zmod_castHom_fiber hb, zmod_castHom_fiber hc, zmod_castHom_fiber hd,
      pow_add, pow_add, pow_add]
    ring
  dsimp only
  have hret := card_preimage_pred F (fun r => r.1 * r.2.2.2 - r.2.1 * r.2.2.1 ≠ 0) _ hfib
  rw [card_gl2_fp] at hret
  exact hret

lemma zmod_pair_lift_nz {p a b : ℕ} [hp : Fact (Nat.Prime p)] (ha : 1 ≤ a) (hb : 1 ≤ b) :
    letI := zmod_pow_neZero (p := p) a
    letI := zmod_pow_neZero (p := p) b
    let fa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
    let fb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
    ((Finset.univ : Finset (ZMod (p ^ a) × ZMod (p ^ b))).filter
      (fun t => (fa t.1, fb t.2) ≠ (0, 0))).card = p ^ (a - 1 + (b - 1)) * (p ^ 2 - 1) := by
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let fa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  let fb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
  let F : ZMod (p ^ a) × ZMod (p ^ b) → ZMod p × ZMod p := fun t => (fa t.1, fb t.2)
  have hfib : ∀ r : ZMod p × ZMod p,
      ((Finset.univ).filter (fun t => F t = r)).card = p ^ (a - 1 + (b - 1)) := by
    rintro ⟨r1, r2⟩
    have hset : (Finset.univ).filter (fun t => F t = (r1, r2)) =
        (Finset.univ.filter (fun x => fa x = r1)) ×ˢ (Finset.univ.filter (fun x => fb x = r2)) := by
      ext ⟨t1, t2⟩; simp [F]
    rw [hset, Finset.card_product, zmod_castHom_fiber ha, zmod_castHom_fiber hb, pow_add]
  exact (card_preimage_pred F (fun r => r ≠ (0, 0)) _ hfib).trans (by rw [card_zmod_pair_nonzero])

noncomputable def zmod_torsion_equiv {p m n : ℕ} [hp : Fact (Nat.Prime p)] :
    {x : ZMod (p ^ n) // p ^ m • x = 0} ≃ ZMod (p ^ min m n) := by
  letI := zmod_pow_neZero (p := p) n
  letI := zmod_pow_neZero (p := p) (min m n)
  let d := n - min m n
  have hd : min m n + d = n := Nat.add_sub_cancel' (min_le_right m n)
  have hpk : p ^ n = p ^ d * p ^ min m n := by rw [← pow_add, add_comm, hd]
  refine
    { toFun := fun x => ((x.val.val / p ^ d : ℕ) : ZMod (p ^ min m n))
      invFun := fun y => ⟨((p ^ d * y.val : ℕ) : ZMod (p ^ n)), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, ← mul_assoc, ← pow_add, ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
        have hxd : p ^ d ∣ x.val := by
          have h1 : p ^ d * p ^ min m n ∣ p ^ m * x.val := hpk ▸ hx
          by_cases hmn : m ≤ n
          · have hmin : min m n = m := min_eq_left hmn
            rw [hmin, mul_comm (p ^ m)] at h1
            exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos m) h1
          · have hd0 : d = 0 := by omega
            simp [hd0]
        have hlt : x.val / p ^ d < p ^ min m n := by
          have hxlt : x.val < p ^ d * p ^ min m n := x.val_lt.trans_eq hpk
          exact Nat.div_lt_of_lt_mul hxlt
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hxd, ZMod.natCast_zmod_val]
      right_inv := fun y => by
        have hlt : p ^ d * y.val < p ^ n := by
          rw [hpk]; exact Nat.mul_lt_mul_of_pos_left y.val_lt (pow_pos hp.out.pos d)
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos d),
          ZMod.natCast_zmod_val] }

lemma zmod_cast_val_mul {p n k : ℕ} [hp : Fact (Nat.Prime p)] (hk : k ≤ n) (y : ZMod (p ^ (n - k))) :
    letI := zmod_pow_neZero (p := p) n
    letI := zmod_pow_neZero (p := p) (n - k)
    ((p ^ k : ℕ) : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) = 0 ↔ y = 0 := by
  letI := zmod_pow_neZero (p := p) n
  letI := zmod_pow_neZero (p := p) (n - k)
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hpk : p ^ n = p ^ k * p ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hpk, mul_dvd_mul_iff_left (pow_pos hp.out.pos k).ne', ← ZMod.natCast_eq_zero_iff,
    ZMod.natCast_zmod_val]

noncomputable def zmod_hom_equiv_torsion (n : ℕ) [NeZero n] (M : Type*) [AddCommGroup M] :
    (ZMod n →+ M) ≃ {m : M // n • m = 0} :=
  { toFun := fun f => ⟨f 1, by rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
    invFun := fun ⟨m, hm⟩ =>
      { toFun := fun x => x.val • m
        map_zero' := by simp
        map_add' := fun x y => by
          rw [ZMod.val_add, ← add_smul]
          have h := Nat.mod_add_div (x.val + y.val) n
          conv_rhs => rw [← h, add_smul, mul_comm, mul_smul, hm, smul_zero, add_zero] }
    left_inv := fun f => by
      ext x
      change x.val • f 1 = f x
      rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    right_inv := fun ⟨m, hm⟩ => by
      apply Subtype.ext
      change (1 : ZMod n).val • m = m
      by_cases hn1 : n = 1
      · subst hn1; simp at hm; simp [hm]
      · haveI : Fact (1 < n) := ⟨by have := NeZero.ne n; omega⟩
        simp [ZMod.val_one] }

noncomputable def prod_hom_equiv (p u v a b : ℕ) [hp : Fact (Nat.Prime p)] :
    ((ZMod (p ^ u) × ZMod (p ^ v)) →+ (ZMod (p ^ a) × ZMod (p ^ b))) ≃
      (ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min v a) × ZMod (p ^ min v b)) := by
  letI := zmod_pow_neZero (p := p) u
  letI := zmod_pow_neZero (p := p) v
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  let e_ua := (zmod_torsion_equiv (p := p) (m := u) (n := a))
  let e_ub := (zmod_torsion_equiv (p := p) (m := u) (n := b))
  let e_va := (zmod_torsion_equiv (p := p) (m := v) (n := a))
  let e_vb := (zmod_torsion_equiv (p := p) (m := v) (n := b))
  let e_u : (ZMod (p ^ u) →+ ZMod (p ^ a) × ZMod (p ^ b)) ≃
      (ZMod (p ^ min u a) × ZMod (p ^ min u b)) :=
    (zmod_hom_equiv_torsion (p ^ u) _).trans
      ({ toFun := fun ⟨⟨x, y⟩, h⟩ => (e_ua ⟨x, by simpa using congrArg Prod.fst h⟩,
           e_ub ⟨y, by simpa using congrArg Prod.snd h⟩)
         invFun := fun ⟨x, y⟩ => ⟨((e_ua.symm x).1, (e_ub.symm y).1),
           Prod.ext (e_ua.symm x).2 (e_ub.symm y).2⟩
         left_inv := fun ⟨⟨x, y⟩, h⟩ => by
           apply Subtype.ext; exact Prod.ext (congrArg Subtype.val (e_ua.left_inv _))
             (congrArg Subtype.val (e_ub.left_inv _))
         right_inv := fun ⟨x, y⟩ => Prod.ext (e_ua.right_inv x) (e_ub.right_inv y) })
  let e_v : (ZMod (p ^ v) →+ ZMod (p ^ a) × ZMod (p ^ b)) ≃
      (ZMod (p ^ min v a) × ZMod (p ^ min v b)) :=
    (zmod_hom_equiv_torsion (p ^ v) _).trans
      ({ toFun := fun ⟨⟨x, y⟩, h⟩ => (e_va ⟨x, by simpa using congrArg Prod.fst h⟩,
           e_vb ⟨y, by simpa using congrArg Prod.snd h⟩)
         invFun := fun ⟨x, y⟩ => ⟨((e_va.symm x).1, (e_vb.symm y).1),
           Prod.ext (e_va.symm x).2 (e_vb.symm y).2⟩
         left_inv := fun ⟨⟨x, y⟩, h⟩ => by
           apply Subtype.ext; exact Prod.ext (congrArg Subtype.val (e_va.left_inv _))
             (congrArg Subtype.val (e_vb.left_inv _))
         right_inv := fun ⟨x, y⟩ => Prod.ext (e_va.right_inv x) (e_vb.right_inv y) })
  refine
    { toFun := fun f =>
        let p1 := e_u (f.comp (AddMonoidHom.inl _ _))
        let p2 := e_v (f.comp (AddMonoidHom.inr _ _))
        (p1.1, p1.2, p2.1, p2.2)
      invFun := fun ⟨x, y, z, w⟩ => (e_u.symm (x, y)).coprod (e_v.symm (z, w))
      left_inv := fun f => by
        ext t
        · simp [AddMonoidHom.coprod_apply, e_u.left_inv]
        · simp [AddMonoidHom.coprod_apply, e_v.left_inv]
      right_inv := fun ⟨x, y, z, w⟩ => by
        have h1 : ((e_u.symm (x, y)).coprod (e_v.symm (z, w))).comp (AddMonoidHom.inl _ _) = e_u.symm (x, y) := by
          ext t <;> simp
        have h2 : ((e_u.symm (x, y)).coprod (e_v.symm (z, w))).comp (AddMonoidHom.inr _ _) = e_v.symm (z, w) := by
          ext t <;> simp
        simp [h1, h2, e_u.right_inv, e_v.right_inv] }

lemma prod_hom_eval (p u v a b : ℕ) [hp : Fact (Nat.Prime p)]
    (x : ZMod (p ^ min u a)) (y : ZMod (p ^ min u b))
    (z : ZMod (p ^ min v a)) (w : ZMod (p ^ min v b)) :
    letI := zmod_pow_neZero (p := p) u
    letI := zmod_pow_neZero (p := p) v
    letI := zmod_pow_neZero (p := p) a
    letI := zmod_pow_neZero (p := p) b
    letI := zmod_pow_neZero (p := p) (min u a)
    letI := zmod_pow_neZero (p := p) (min u b)
    letI := zmod_pow_neZero (p := p) (min v a)
    letI := zmod_pow_neZero (p := p) (min v b)
    let f := (prod_hom_equiv p u v a b).symm (x, y, z, w)
    f (1, 0) = (((p ^ (a - min u a) * x.val : ℕ) : ZMod (p ^ a)),
                ((p ^ (b - min u b) * y.val : ℕ) : ZMod (p ^ b))) ∧
    f (0, 1) = (((p ^ (a - min v a) * z.val : ℕ) : ZMod (p ^ a)),
                ((p ^ (b - min v b) * w.val : ℕ) : ZMod (p ^ b))) := by
  letI := zmod_pow_neZero (p := p) u
  letI := zmod_pow_neZero (p := p) v
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI := zmod_pow_neZero (p := p) (min u a)
  letI := zmod_pow_neZero (p := p) (min u b)
  letI := zmod_pow_neZero (p := p) (min v a)
  letI := zmod_pow_neZero (p := p) (min v b)
  constructor
  · change (1 : ZMod (p ^ u)).val •
        (((p ^ (a - min u a) * x.val : ℕ) : ZMod (p ^ a)),
         ((p ^ (b - min u b) * y.val : ℕ) : ZMod (p ^ b))) +
      (0 : ZMod (p ^ v)).val •
        (((p ^ (a - min v a) * z.val : ℕ) : ZMod (p ^ a)),
         ((p ^ (b - min v b) * w.val : ℕ) : ZMod (p ^ b))) = _
    rw [ZMod.val_zero, zero_smul, add_zero]
    by_cases hu0 : u = 0
    · subst hu0
      have h10 : (1 : ZMod (p ^ 0)).val = 0 := by rw [Subsingleton.elim (1 : ZMod (p ^ 0)) 0, ZMod.val_zero]
      have hx0 : x.val = 0 := by rw [Subsingleton.elim x 0, ZMod.val_zero]
      have hy0 : y.val = 0 := by rw [Subsingleton.elim y 0, ZMod.val_zero]
      rw [h10, hx0, hy0, zero_smul]; exact Prod.ext (by simp) (by simp)
    · haveI : Fact (1 < p ^ u) := ⟨one_lt_pow₀ hp.out.one_lt hu0⟩
      rw [ZMod.val_one, one_smul]
  · change (0 : ZMod (p ^ u)).val •
        (((p ^ (a - min u a) * x.val : ℕ) : ZMod (p ^ a)),
         ((p ^ (b - min u b) * y.val : ℕ) : ZMod (p ^ b))) +
      (1 : ZMod (p ^ v)).val •
        (((p ^ (a - min v a) * z.val : ℕ) : ZMod (p ^ a)),
         ((p ^ (b - min v b) * w.val : ℕ) : ZMod (p ^ b))) = _
    rw [ZMod.val_zero, zero_smul, zero_add]
    by_cases hv0 : v = 0
    · subst hv0
      have h10 : (1 : ZMod (p ^ 0)).val = 0 := by rw [Subsingleton.elim (1 : ZMod (p ^ 0)) 0, ZMod.val_zero]
      have hz0 : z.val = 0 := by rw [Subsingleton.elim z 0, ZMod.val_zero]
      have hw0 : w.val = 0 := by rw [Subsingleton.elim w 0, ZMod.val_zero]
      rw [h10, hz0, hw0, zero_smul]; exact Prod.ext (by simp) (by simp)
    · haveI : Fact (1 < p ^ v) := ⟨one_lt_pow₀ hp.out.one_lt hv0⟩
      rw [ZMod.val_one, one_smul]

lemma surj_of_mod_p_gen {p : ℕ} [hp : Fact (Nat.Prime p)] {M : Type*} [AddCommGroup M]
    (a : ℕ) (hann : ∀ y : M, p ^ a • y = 0) {S : AddSubgroup M}
    (hmod : ∀ y : M, ∃ s ∈ S, ∃ y' : M, y - s = p • y') : ∀ y : M, y ∈ S := by
  have hstep : ∀ k : ℕ, ∀ y : M, ∃ s ∈ S, ∃ y' : M, y - s = p ^ k • y' := by
    intro k
    induction k with
    | zero => intro y; exact ⟨0, S.zero_mem, y, by simp⟩
    | succ k ih =>
      intro y
      rcases ih y with ⟨s, hs, y', hy'⟩
      rcases hmod y' with ⟨s', hs', y'', hy''⟩
      refine ⟨s + p ^ k • s', S.add_mem hs (S.nsmul_mem hs' _), y'', ?_⟩
      have : y - (s + p ^ k • s') = p ^ k • (y' - s') := by rw [smul_sub, ← hy']; abel
      rw [this, hy'', ← mul_smul, pow_succ]
  intro y
  rcases hstep a y with ⟨s, hs, y', hy'⟩
  rw [hann y', sub_eq_zero] at hy'
  exact hy' ▸ hs

lemma zmod_surj_1d {p a u v : ℕ} [hp : Fact (Nat.Prime p)] (ha : 1 ≤ a)
    (f : (ZMod (p ^ u) × ZMod (p ^ v)) →+ ZMod (p ^ a) × ZMod (p ^ 0)) :
    Function.Surjective f ↔
      (ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) (f (1, 0)).1 ≠ 0 ∨
       ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) (f (0, 1)).1 ≠ 0) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let φ := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  constructor
  · intro hsurj
    rcases hsurj (1, 0) with ⟨⟨t1, t2⟩, ht⟩
    have hsplit : f (t1, t2) = t1.val • f (1, 0) + t2.val • f (0, 1) := by
      have : (t1, t2) = t1.val • (1, 0) + t2.val • (0, 1) := by ext <;> simp [nsmul_eq_mul]
      rw [this, map_add, map_nsmul, map_nsmul]
    rw [hsplit] at ht
    have hfst := congrArg (fun q : ZMod (p ^ a) × ZMod (p ^ 0) => φ q.1) ht
    dsimp only at hfst
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, map_add, map_nsmul, map_nsmul, map_one,
      nsmul_eq_mul, nsmul_eq_mul] at hfst
    by_contra h
    push_neg at h
    change φ (f (1, 0)).1 = 0 ∧ φ (f (0, 1)).1 = 0 at h
    rw [h.1, h.2] at hfst
    simp at hfst
  · intro hne y
    suffices hy : y ∈ f.range by exact hy
    refine surj_of_mod_p_gen (p := p) a (fun q => Prod.ext (zmod_pow_ann le_rfl q.1) (Subsingleton.elim _ _))
      (fun q => ?_) y
    let r : ZMod p := φ q.1
    have hex : ∃ c1 c2 : ℕ, (c1 : ZMod p) * φ (f (1, 0)).1 + (c2 : ZMod p) * φ (f (0, 1)).1 = r := by
      rcases hne with hne1 | hne2
      · refine ⟨(r * (φ (f (1, 0)).1)⁻¹).val, 0, ?_⟩
        rw [Nat.cast_zero, zero_mul, add_zero, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hne1]
      · refine ⟨0, (r * (φ (f (0, 1)).1)⁻¹).val, ?_⟩
        rw [Nat.cast_zero, zero_mul, zero_add, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hne2]
    rcases hex with ⟨c1, c2, hc⟩
    refine ⟨f ((c1 : ZMod (p ^ u)), (c2 : ZMod (p ^ v))), ⟨_, rfl⟩, ?_⟩
    have hfs : f ((c1 : ZMod (p ^ u)), (c2 : ZMod (p ^ v))) = c1 • f (1, 0) + c2 • f (0, 1) := by
      have : ((c1 : ZMod (p ^ u)), (c2 : ZMod (p ^ v))) = c1 • (1, 0) + c2 • (0, 1) := by
        apply Prod.ext <;> simp [nsmul_eq_mul]
      rw [this, map_add, map_nsmul, map_nsmul]
    set d := q.1 - (c1 • f (1, 0) + c2 • f (0, 1)).1
    have hdiff0 : φ d = 0 := by
      dsimp only [d]
      rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, map_sub, map_add, map_nsmul, map_nsmul,
        nsmul_eq_mul, nsmul_eq_mul, hc, sub_self]
    have hdvd : p ∣ d.val := by
      have : ((d.val : ℕ) : ZMod p) = 0 := by simpa [φ] using hdiff0
      exact (ZMod.natCast_eq_zero_iff d.val p).mp this
    refine ⟨(((d.val / p : ℕ) : ZMod (p ^ a)), 0), ?_⟩
    rw [hfs]
    apply Prod.ext
    · change d = (p • (((d.val / p : ℕ) : ZMod (p ^ a)), (0 : ZMod (p ^ 0)))).1
      rw [Prod.smul_fst, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
    · exact Subsingleton.elim _ _

lemma zmod_surj_2d {p a b u v : ℕ} [hp : Fact (Nat.Prime p)] (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hba : b ≤ a)
    (f : (ZMod (p ^ u) × ZMod (p ^ v)) →+ ZMod (p ^ a) × ZMod (p ^ b)) :
    Function.Surjective f ↔
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) (f (1, 0)).1 *
      ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p) (f (0, 1)).2 -
      ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p) (f (1, 0)).2 *
      ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p) (f (0, 1)).1 ≠ 0 := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let φa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
  let φb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
  let x1 := φa (f (1, 0)).1; let y1 := φb (f (1, 0)).2
  let x2 := φa (f (0, 1)).1; let y2 := φb (f (0, 1)).2
  constructor
  · intro hsurj hdet
    have hsol : ∀ r1 r2 : ZMod p, ∃ c1 c2 : ZMod p, c1 * x1 + c2 * x2 = r1 ∧ c1 * y1 + c2 * y2 = r2 := by
      intro r1 r2
      rcases hsurj ((r1.val : ZMod (p ^ a)), (r2.val : ZMod (p ^ b))) with ⟨⟨t1, t2⟩, ht⟩
      have hsplit : f (t1, t2) = t1.val • f (1, 0) + t2.val • f (0, 1) := by
        have : (t1, t2) = t1.val • (1, 0) + t2.val • (0, 1) := by apply Prod.ext <;> simp [nsmul_eq_mul]
        rw [this, map_add, map_nsmul, map_nsmul]
      rw [hsplit] at ht
      refine ⟨(t1.val : ZMod p), (t2.val : ZMod p), ?_, ?_⟩
      · have h := congrArg (fun q : ZMod (p ^ a) × ZMod (p ^ b) => φa q.1) ht
        dsimp only at h
        rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, map_add, map_nsmul, map_nsmul,
          nsmul_eq_mul, nsmul_eq_mul, map_natCast, ZMod.natCast_zmod_val] at h
        exact h
      · have h := congrArg (fun q : ZMod (p ^ a) × ZMod (p ^ b) => φb q.2) ht
        dsimp only at h
        rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, map_add, map_nsmul, map_nsmul,
          nsmul_eq_mul, nsmul_eq_mul, map_natCast, ZMod.natCast_zmod_val] at h
        exact h
    rcases hsol 1 0 with ⟨c1, c2, h11, h12⟩
    rcases hsol 0 1 with ⟨d1, d2, h21, h22⟩
    have hdet' : x1 * y2 - y1 * x2 = 0 := hdet
    have : (c1 * d2 - c2 * d1) * (x1 * y2 - y1 * x2) =
        (c1 * x1 + c2 * x2) * (d1 * y1 + d2 * y2) - (c1 * y1 + c2 * y2) * (d1 * x1 + d2 * x2) := by ring
    rw [hdet', h11, h12, h21, h22] at this
    simp at this
  · intro hdet y
    suffices hy : y ∈ f.range by exact hy
    refine surj_of_mod_p_gen (p := p) a (fun q => Prod.ext (zmod_pow_ann le_rfl q.1) (zmod_pow_ann hba q.2))
      (fun q => ?_) y
    let r1 := φa q.1; let r2 := φb q.2
    let det := x1 * y2 - y1 * x2
    have hdet' : det ≠ 0 := hdet
    let c1 : ZMod p := (r1 * y2 - r2 * x2) * det⁻¹
    let c2 : ZMod p := (x1 * r2 - y1 * r1) * det⁻¹
    have hc1 : c1 * x1 + c2 * x2 = r1 := by
      have : ((r1 * y2 - r2 * x2) * x1 + (x1 * r2 - y1 * r1) * x2) = r1 * (x1 * y2 - y1 * x2) := by ring
      dsimp only [c1, c2, det] at hdet' ⊢
      calc (r1 * y2 - r2 * x2) * (x1 * y2 - y1 * x2)⁻¹ * x1 + (x1 * r2 - y1 * r1) * (x1 * y2 - y1 * x2)⁻¹ * x2
          = ((r1 * y2 - r2 * x2) * x1 + (x1 * r2 - y1 * r1) * x2) * (x1 * y2 - y1 * x2)⁻¹ := by ring
        _ = r1 * (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2)⁻¹ := by rw [this]
        _ = r1 := mul_inv_cancel_right₀ hdet' r1
    have hc2 : c1 * y1 + c2 * y2 = r2 := by
      have : ((r1 * y2 - r2 * x2) * y1 + (x1 * r2 - y1 * r1) * y2) = r2 * (x1 * y2 - y1 * x2) := by ring
      dsimp only [c1, c2, det] at hdet' ⊢
      calc (r1 * y2 - r2 * x2) * (x1 * y2 - y1 * x2)⁻¹ * y1 + (x1 * r2 - y1 * r1) * (x1 * y2 - y1 * x2)⁻¹ * y2
          = ((r1 * y2 - r2 * x2) * y1 + (x1 * r2 - y1 * r1) * y2) * (x1 * y2 - y1 * x2)⁻¹ := by ring
        _ = r2 * (x1 * y2 - y1 * x2) * (x1 * y2 - y1 * x2)⁻¹ := by rw [this]
        _ = r2 := mul_inv_cancel_right₀ hdet' r2
    refine ⟨f ((c1.val : ZMod (p ^ u)), (c2.val : ZMod (p ^ v))), ⟨_, rfl⟩, ?_⟩
    have hfs : f ((c1.val : ZMod (p ^ u)), (c2.val : ZMod (p ^ v))) = c1.val • f (1, 0) + c2.val • f (0, 1) := by
      have : ((c1.val : ZMod (p ^ u)), (c2.val : ZMod (p ^ v))) = c1.val • (1, 0) + c2.val • (0, 1) := by
        apply Prod.ext <;> simp [nsmul_eq_mul]
      rw [this, map_add, map_nsmul, map_nsmul]
    set d1 := q.1 - (c1.val • f (1, 0) + c2.val • f (0, 1)).1
    set d2 := q.2 - (c1.val • f (1, 0) + c2.val • f (0, 1)).2
    have hd1 : p ∣ d1.val := by
      have : φa d1 = 0 := by simp [d1, Prod.fst_add, Prod.smul_fst, map_sub, map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, x1, x2, r1, hc1]
      exact (ZMod.natCast_eq_zero_iff d1.val p).mp (by simpa [φa] using this)
    have hd2 : p ∣ d2.val := by
      have : φb d2 = 0 := by simp [d2, Prod.snd_add, Prod.smul_snd, map_sub, map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, y1, y2, r2, hc2]
      exact (ZMod.natCast_eq_zero_iff d2.val p).mp (by simpa [φb] using this)
    refine ⟨(((d1.val / p : ℕ) : ZMod (p ^ a)), ((d2.val / p : ℕ) : ZMod (p ^ b))), ?_⟩
    rw [hfs]
    apply Prod.ext
    · change d1 = (p • (((d1.val / p : ℕ) : ZMod (p ^ a)), ((d2.val / p : ℕ) : ZMod (p ^ b)))).1
      rw [Prod.smul_fst, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd1, ZMod.natCast_zmod_val]
    · change d2 = (p • (((d1.val / p : ℕ) : ZMod (p ^ a)), ((d2.val / p : ℕ) : ZMod (p ^ b)))).2
      rw [Prod.smul_snd, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hd2, ZMod.natCast_zmod_val]

lemma card_aut_formula (p a b : ℕ) [hp : Fact (Nat.Prime p)] (hba : b ≤ a) :
    Nat.card ((ZMod (p ^ a) × ZMod (p ^ b)) ≃+ (ZMod (p ^ a) × ZMod (p ^ b))) =
      if a = 0 then 1
      else if b = 0 then p ^ (a - 1) * (p - 1)
      else if a = b then p ^ (4 * a - 4) * (p ^ 2 - 1) * (p ^ 2 - p)
      else p ^ (a + 3 * b - 2) * (p - 1) ^ 2 := by
  classical
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  have heq_surj : (A ≃+ A) ≃ {f : A →+ A // Function.Surjective f} :=
    { toFun := fun e => ⟨e.toAddMonoidHom, e.surjective⟩
      invFun := fun ⟨f, hf⟩ => AddEquiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩
      left_inv := fun e => by apply AddEquiv.ext; intro x; rfl
      right_inv := fun ⟨f, hf⟩ => Subtype.ext (AddMonoidHom.ext fun x => rfl) }
  rw [Nat.card_congr heq_surj]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by omega
    subst hb0
    rw [if_pos rfl]
    haveI : Unique {f : (ZMod (p ^ 0) × ZMod (p ^ 0)) →+ (ZMod (p ^ 0) × ZMod (p ^ 0)) // Function.Surjective f} :=
      ⟨⟨⟨AddMonoidHom.id _, Function.surjective_id⟩⟩, fun ⟨f, _⟩ => Subtype.ext (by ext x <;> exact Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  · rw [if_neg ha0]
    have ha1 : 1 ≤ a := by omega
    let φa := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
    let e := prod_hom_equiv p a b a b
    have hcard_e : Nat.card {f : A →+ A // Function.Surjective f} =
        ((Finset.univ).filter (fun t => Function.Surjective (e.symm t))).card :=
      card_subtype_equiv e (fun f => Function.Surjective f)
    rw [hcard_e]
    by_cases hb0 : b = 0
    · subst hb0
      rw [if_pos rfl]
      haveI : Subsingleton (ZMod (p ^ min a 0)) := zmod_subsingleton_of_eq_one (by simp)
      haveI : Subsingleton (ZMod (p ^ min 0 a)) := zmod_subsingleton_of_eq_one (by simp)
      haveI : Subsingleton (ZMod (p ^ min 0 0)) := zmod_subsingleton_of_eq_one (by simp)
      have hset : ∀ t : ZMod (p ^ min a a) × ZMod (p ^ min a 0) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 0),
          Function.Surjective (e.symm t) ↔
            ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.1 ≠ 0 := by
        rintro ⟨x, y, z, w⟩
        rw [zmod_surj_1d ha1]
        rcases prod_hom_eval p a 0 a 0 x y z w with ⟨h1, h2⟩
        dsimp only [e]
        rw [h1, h2]
        have hzero : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
            ((p ^ (a - min 0 a) * z.val : ℕ) : ZMod (p ^ a)) = 0 := by
          rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), zero_mul]
        have hfst : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
            ((p ^ (a - min a a) * x.val : ℕ) : ZMod (p ^ a)) =
            ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) x := by
          rw [show a - min a a = 0 by omega, pow_zero, one_mul, zmod_castHom_val_eq (by omega) ha1 (by simp)]
        dsimp only
        rw [hzero, hfst]; simp
      simp_rw [hset]
      have hprod : (Finset.univ : Finset (ZMod (p ^ min a a) × ZMod (p ^ min a 0) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 0))).filter
          (fun t => ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.1 ≠ 0) =
          (Finset.univ.filter (fun x => ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) x ≠ 0)) ×ˢ
          Finset.univ := by
        ext ⟨x, y, z, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [hprod, Finset.card_product, card_zmod_not_dvd (by simp [ha1])]
      have h1 : (Finset.univ : Finset (ZMod (p ^ min a 0) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 0))).card = 1 := by
        simp [ZMod.card]
      rw [h1, mul_one, min_self]
    · rw [if_neg hb0]
      have hb1 : 1 ≤ b := by omega
      let φb := ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl]
        have hset : ∀ t : ZMod (p ^ min a a) × ZMod (p ^ min a a) × ZMod (p ^ min a a) × ZMod (p ^ min a a),
            Function.Surjective (e.symm t) ↔
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.1 *
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.2.2.2 -
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.2.1 *
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.2.2.1 ≠ 0 := by
          rintro ⟨x, y, z, w⟩
          rw [zmod_surj_2d ha1 ha1 le_rfl]
          rcases prod_hom_eval p a a a a x y z w with ⟨h1, h2⟩
          dsimp only [e]; rw [h1, h2]
          dsimp only
          simp only [min_self, Nat.sub_self, pow_zero, one_mul, zmod_castHom_val_eq (by omega : 1 ≤ min a a) ha1 (by simp)]
        simp_rw [hset]
        rw [card_gl2_lift (by simp [ha1]) (by simp [ha1]) (by simp [ha1]) (by simp [ha1])]
        have : min a a - 1 + (min a a - 1) + (min a a - 1) + (min a a - 1) = 4 * a - 4 := by
          rw [min_self]; omega
        rw [this, mul_assoc]
      · rw [if_neg hab]
        have hset : ∀ t : ZMod (p ^ min a a) × ZMod (p ^ min a b) × ZMod (p ^ min b a) × ZMod (p ^ min b b),
            Function.Surjective (e.symm t) ↔
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.1 ≠ 0 ∧
              ZMod.castHom (dvd_pow_self p (by omega : min b b ≠ 0)) (ZMod p) t.2.2.2 ≠ 0 := by
          rintro ⟨x, y, z, w⟩
          rw [zmod_surj_2d ha1 hb1 hba]
          rcases prod_hom_eval p a b a b x y z w with ⟨h1, h2⟩
          dsimp only [e]; rw [h1, h2]
          dsimp only
          have hz0 : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
              ((p ^ (a - min b a) * z.val : ℕ) : ZMod (p ^ a)) = 0 := by
            rw [map_natCast, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega), zero_mul]
          have hx' : ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
              ((p ^ (a - min a a) * x.val : ℕ) : ZMod (p ^ a)) =
              ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) x := by
            rw [show a - min a a = 0 by omega, pow_zero, one_mul, zmod_castHom_val_eq (by omega) ha1 (by simp)]
          have hw' : ZMod.castHom (dvd_pow_self p (by omega : b ≠ 0)) (ZMod p)
              ((p ^ (b - min b b) * w.val : ℕ) : ZMod (p ^ b)) =
              ZMod.castHom (dvd_pow_self p (by omega : min b b ≠ 0)) (ZMod p) w := by
            rw [show b - min b b = 0 by omega, pow_zero, one_mul, zmod_castHom_val_eq (by omega) hb1 (by simp)]
          rw [hz0, hx', hw', mul_zero, sub_zero, mul_ne_zero_iff]
        simp_rw [hset]
        have hprod : (Finset.univ : Finset (ZMod (p ^ min a a) × ZMod (p ^ min a b) × ZMod (p ^ min b a) × ZMod (p ^ min b b))).filter
            (fun t => ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) t.1 ≠ 0 ∧
              ZMod.castHom (dvd_pow_self p (by omega : min b b ≠ 0)) (ZMod p) t.2.2.2 ≠ 0) =
            (Finset.univ.filter (fun x => ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p) x ≠ 0)) ×ˢ
            (Finset.univ ×ˢ (Finset.univ ×ˢ
              (Finset.univ.filter (fun w => ZMod.castHom (dvd_pow_self p (by omega : min b b ≠ 0)) (ZMod p) w ≠ 0)))) := by
          ext ⟨x, y, z, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product,
          card_zmod_not_dvd (by simp [ha1]), card_zmod_not_dvd (by simp [hb1])]
        have hmin_ab : min a b = b := min_eq_right hba
        have hmin_ba : min b a = b := min_eq_left hba
        have hcy : (Finset.univ : Finset (ZMod (p ^ min a b))).card = p ^ b := by
          letI := zmod_pow_neZero (p := p) (min a b); rw [Finset.card_univ, ZMod.card, hmin_ab]
        have hcz : (Finset.univ : Finset (ZMod (p ^ min b a))).card = p ^ b := by
          letI := zmod_pow_neZero (p := p) (min b a); rw [Finset.card_univ, ZMod.card, hmin_ba]
        rw [hcy, hcz, min_self, min_self]
        have hexp : p ^ (a - 1) * p ^ b * p ^ b * p ^ (b - 1) = p ^ (a + 3 * b - 2) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        rw [sq]
        calc p ^ (a - 1) * (p - 1) * (p ^ b * (p ^ b * (p ^ (b - 1) * (p - 1))))
            = (p ^ (a - 1) * p ^ b * p ^ b * p ^ (b - 1)) * ((p - 1) * (p - 1)) := by ring
          _ = p ^ (a + 3 * b - 2) * ((p - 1) * (p - 1)) := by rw [hexp]

lemma aut_lower_and_eq (p a b : ℕ) [hp : Fact (Nat.Prime p)] (hba : b ≤ a) :
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    Nat.card A * (p ^ b) ^ 2 ≤ 4 * Nat.card (A ≃+ A) ∧
    (p = 2 → 0 < b → b < a → Nat.card A * (p ^ b) ^ 2 = 4 * Nat.card (A ≃+ A)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  dsimp only
  have hcardA : Nat.card (ZMod (p ^ a) × ZMod (p ^ b)) = p ^ a * p ^ b := by
    rw [Nat.card_prod, card_zmod_pow, card_zmod_pow]
  rw [hcardA, card_aut_formula p a b hba]
  have hlhs : p ^ a * p ^ b * (p ^ b) ^ 2 = p ^ (a + 3 * b) := by
    rw [sq, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  rw [hlhs]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  · rw [if_neg ha0]
    by_cases hb0 : b = 0
    · subst hb0; simp only [ite_true, mul_zero, add_zero, lt_self_iff_false, false_imp_iff, implies_true, and_true]
      have : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [this]
      have : p ≤ 4 * (p - 1) := by omega
      nlinarith
    · rw [if_neg hb0]
      by_cases hab : a = b
      · subst hab; simp only [ite_true, lt_self_iff_false, implies_true, and_true]
        have h1 : p ^ (a + 3 * a) = p ^ (4 * a - 4) * p ^ 4 := by
          rw [← pow_add]; congr 1; omega
        have h3 : p ^ 4 ≤ 4 * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
          have hp2' : 1 ≤ p ^ 2 := by nlinarith
          have hpp : p ≤ p ^ 2 := by nlinarith
          zify [hp.out.one_le, hp2', hpp]
          have h2z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
          nlinarith [sq_nonneg ((p : ℤ) - 2)]
        rw [h1]
        have hmul := Nat.mul_le_mul_left (p ^ (4 * a - 4)) h3
        refine ⟨?_, fun _ _ h => h.elim⟩
        exact hmul.trans_eq (by ring)
      · rw [if_neg hab]
        have h1 : p ^ (a + 3 * b) = p ^ (a + 3 * b - 2) * p ^ 2 := by
          rw [← pow_add]; congr 1; omega
        constructor
        · rw [h1]
          have h2z : p ^ 2 ≤ 4 * (p - 1) ^ 2 := by
            zify [hp.out.one_le]
            have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
            nlinarith
          exact (Nat.mul_le_mul_left _ h2z).trans (by ring_nf; exact le_rfl)
        · rintro rfl _ _; rw [h1]; ring

lemma card_surj_formula (p a b : ℕ) [hp : Fact (Nat.Prime p)] (hba : b ≤ a) :
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    Nat.card {ψ : (Fin 2 → ZMod (p ^ a)) →+ A // Function.Surjective ψ} =
      Nat.card (A ≃+ A) * (if a = b then 1 else p ^ (a - b - 1) * (p + 1)) := by
  classical
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  let eFin : (Fin 2 → ZMod (p ^ a)) ≃+ (ZMod (p ^ a) × ZMod (p ^ a)) :=
    { toFun := fun g => (g 0, g 1)
      invFun := fun ⟨x, y⟩ i => if i = 0 then x else y
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨x, y⟩ => rfl
      map_add' := fun _ _ => rfl }
  have heq : {ψ : (Fin 2 → ZMod (p ^ a)) →+ A // Function.Surjective ψ} ≃
      {f : (ZMod (p ^ a) × ZMod (p ^ a)) →+ A // Function.Surjective f} :=
    { toFun := fun ⟨ψ, hψ⟩ => ⟨ψ.comp eFin.symm.toAddMonoidHom, hψ.comp eFin.symm.surjective⟩
      invFun := fun ⟨f, hf⟩ => ⟨f.comp eFin.toAddMonoidHom, hf.comp eFin.surjective⟩
      left_inv := fun ⟨ψ, _⟩ => Subtype.ext (AddMonoidHom.ext fun g => by simp)
      right_inv := fun ⟨f, _⟩ => Subtype.ext (AddMonoidHom.ext fun x => by simp) }
  dsimp only
  rw [Nat.card_congr heq, card_aut_formula p a b hba]
  let e := prod_hom_equiv p a a a b
  have hcard_e : Nat.card {f : (ZMod (p ^ a) × ZMod (p ^ a)) →+ A // Function.Surjective f} =
      ((Finset.univ).filter (fun t => Function.Surjective (e.symm t))).card :=
    card_subtype_equiv e (fun f => Function.Surjective f)
  rw [hcard_e]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [ite_true, mul_one]
    haveI : Unique (ZMod (p ^ min 0 0) × ZMod (p ^ min 0 0) × ZMod (p ^ min 0 0) × ZMod (p ^ min 0 0)) :=
      uniqueOfSubsingleton (0, 0, 0, 0)
    rw [Finset.filter_true_of_mem (fun t _ y => ⟨(0, 0), Subsingleton.elim _ _⟩),
      Finset.card_univ, Fintype.card_unique]
  · rw [if_neg ha0]
    have ha1 : 1 ≤ a := by omega
    by_cases hb0 : b = 0
    · subst hb0
      rw [if_pos rfl, if_neg ha0]
      let φa := ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p)
      have hset : ∀ t : ZMod (p ^ min a a) × ZMod (p ^ min a 0) × ZMod (p ^ min a a) × ZMod (p ^ min a 0),
          Function.Surjective (e.symm t) ↔ (φa t.1, φa t.2.2.1) ≠ (0, 0) := by
        rintro ⟨x, y, z, w⟩
        rw [zmod_surj_1d ha1]
        rcases prod_hom_eval p a a a 0 x y z w with ⟨h1, h2⟩
        dsimp only [e]; rw [h1, h2]
        dsimp only
        rw [show a - min a a = 0 by omega, pow_zero, one_mul, one_mul,
          zmod_castHom_val_eq (by omega : 1 ≤ min a a) ha1 (by simp)]
        have hz' := zmod_castHom_val_eq (p := p) (by omega : 1 ≤ min a a) ha1 (by simp) z
        simp only [φa, ne_eq, Prod.mk.injEq, not_and_or, ← hz']
      simp_rw [hset]
      have hbij : ((Finset.univ : Finset (ZMod (p ^ min a a) × ZMod (p ^ min a 0) × ZMod (p ^ min a a) × ZMod (p ^ min a 0))).filter
          (fun t => (φa t.1, φa t.2.2.1) ≠ (0, 0))).card =
          ((Finset.univ : Finset (ZMod (p ^ min a a) × ZMod (p ^ min a a))).filter
          (fun t => (φa t.1, φa t.2) ≠ (0, 0))).card := by
        refine Finset.card_bij (fun t _ => (t.1, t.2.2.1)) (fun t ht => by simpa using ht) ?_ ?_
        · rintro ⟨x1, y1, z1, w1⟩ _ ⟨x2, y2, z2, w2⟩ _ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
        · rintro ⟨x, z⟩ h; exact ⟨(x, 0, z, 0), by simpa using h, rfl⟩
      rw [hbij, zmod_pair_lift_nz (by simp [ha1]) (by simp [ha1]), min_self, Nat.sub_zero, pow_add]
      have hdiff : p ^ 2 - 1 = (p - 1) * (p + 1) := p_sq_sub_one hp.out.one_le
      rw [hdiff]; ring
    · rw [if_neg hb0]
      have hb1 : 1 ≤ b := by omega
      let φa := ZMod.castHom (dvd_pow_self p (by omega : min a a ≠ 0)) (ZMod p)
      let φb := ZMod.castHom (dvd_pow_self p (by omega : min a b ≠ 0)) (ZMod p)
      have hset : ∀ t : ZMod (p ^ min a a) × ZMod (p ^ min a b) × ZMod (p ^ min a a) × ZMod (p ^ min a b),
          Function.Surjective (e.symm t) ↔ φa t.1 * φb t.2.2.2 - φb t.2.1 * φa t.2.2.1 ≠ 0 := by
        rintro ⟨x, y, z, w⟩
        rw [zmod_surj_2d ha1 hb1 hba]
        rcases prod_hom_eval p a a a b x y z w with ⟨h1, h2⟩
        dsimp only [e]; rw [h1, h2]
        dsimp only
        rw [show a - min a a = 0 by omega, show b - min a b = 0 by omega, pow_zero]
        simp only [one_mul,
          zmod_castHom_val_eq (by omega : 1 ≤ min a a) ha1 (by simp),
          zmod_castHom_val_eq (by omega : 1 ≤ min a b) hb1 (by omega)]
        rfl
      simp_rw [hset]
      rw [card_gl2_lift (by simp [ha1]) (by omega) (by simp [ha1]) (by omega)]
      have hmb : min a b = b := min_eq_right hba
      rw [min_self, hmb]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos rfl, mul_one, mul_assoc]
        congr 1; congr 1; omega
      · rw [if_neg hab, if_neg hab]
        have hd1 : p ^ 2 - 1 = (p - 1) * (p + 1) := p_sq_sub_one hp.out.one_le
        have hd2 : p ^ 2 - p = p * (p - 1) := p_sq_sub_p hp.out.one_le
        rw [hd1, hd2, sq]
        have hexp : p ^ (a - 1 + (b - 1) + (a - 1) + (b - 1)) * p = p ^ (a + 3 * b - 2) * p ^ (a - b - 1) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        calc p ^ (a - 1 + (b - 1) + (a - 1) + (b - 1)) * ((p - 1) * (p + 1) * (p * (p - 1)))
            = (p ^ (a - 1 + (b - 1) + (a - 1) + (b - 1)) * p) * ((p - 1) * (p - 1) * (p + 1)) := by ring
          _ = p ^ (a + 3 * b - 2) * (p - 1) * (p - 1) * (p ^ (a - b - 1) * (p + 1)) := by rw [hexp]; ring
          _ = _ := by ring

lemma inj_of_ptorsion {p : ℕ} [hp : Fact (Nat.Prime p)] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (u : ℕ) (hann : ∀ x : M, p ^ u • x = 0)
    (f : M →+ N) (hinj : ∀ x : M, p • x = 0 → f x = 0 → x = 0) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  have hstep : ∀ k : ℕ, ∀ x : M, p ^ k • x = 0 → f x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx _; simpa using hx
    | succ k ih =>
      intro x hx hfx
      have hpx : p • (p ^ k • x) = 0 := by rwa [← mul_smul, ← pow_succ']
      have hfpx : f (p ^ k • x) = 0 := by rw [map_nsmul, hfx, smul_zero]
      exact ih x (hinj _ hpx hfpx) hfx
  intro x hfx
  exact hstep u x (hann x) hfx

lemma zmod_ptorsion_mem {p u : ℕ} [hp : Fact (Nat.Prime p)] (hu : 1 ≤ u)
    (x : ZMod (p ^ u)) (hx : p • x = 0) :
    letI := zmod_pow_neZero (p := p) u
    ∃ c : ZMod p, x = ((c.val * p ^ (u - 1) : ℕ) : ZMod (p ^ u)) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hx
  have hpu : p ^ u = p * p ^ (u - 1) := by rw [← pow_succ', Nat.sub_add_cancel hu]
  have hx' : p * p ^ (u - 1) ∣ p * x.val := hpu ▸ hx
  rw [mul_dvd_mul_iff_left hp.out.pos.ne'] at hx'
  obtain ⟨q, hq⟩ := hx'
  have hqlt : q < p := by
    have := x.val_lt.trans_eq hpu
    rw [hq, mul_comm p] at this
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨(q : ZMod p), ?_⟩
  rw [ZMod.val_natCast_of_lt hqlt, mul_comm, ← hq, ZMod.natCast_zmod_val]

lemma zmod_mul_pow_pred_eq_zero {p a : ℕ} [hp : Fact (Nat.Prime p)] (ha : 1 ≤ a) (n : ℕ) :
    letI := zmod_pow_neZero (p := p) a
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ((p ^ (a - 1) * n : ℕ) : ZMod (p ^ a)) = 0 ↔ ((n : ℕ) : ZMod p) = 0 := by
  letI := zmod_pow_neZero (p := p) a
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hpa : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [hpa, mul_dvd_mul_iff_left (pow_pos hp.out.pos _).ne']

lemma card_inj_formula (p a b u v : ℕ) [hp : Fact (Nat.Prime p)]
    (hvu : v ≤ u) (hua : u ≤ a) (hvb : v ≤ b) :
    Nat.card {ι : (ZMod (p ^ u) × ZMod (p ^ v)) →+ (ZMod (p ^ a) × ZMod (p ^ b)) // Function.Injective ι} =
      Nat.card ((ZMod (p ^ u) × ZMod (p ^ v)) ≃+ (ZMod (p ^ u) × ZMod (p ^ v))) *
        (if u = v then 1 else if u ≤ b then p ^ (u - v - 1) * (p + 1) else p ^ (b - v)) := by
  classical
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI := zmod_pow_neZero (p := p) u
  letI := zmod_pow_neZero (p := p) v
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  rw [card_aut_formula p u v hvu]
  let e := prod_hom_equiv p u v a b
  have hcard_e : Nat.card {ι : (ZMod (p ^ u) × ZMod (p ^ v)) →+ (ZMod (p ^ a) × ZMod (p ^ b)) // Function.Injective ι} =
      ((Finset.univ).filter (fun t => Function.Injective (e.symm t))).card :=
    card_subtype_equiv e (fun f => Function.Injective f)
  rw [hcard_e]
  have hann : ∀ s : ZMod (p ^ u) × ZMod (p ^ v), p ^ u • s = 0 :=
    fun s => Prod.ext (zmod_pow_ann le_rfl s.1) (zmod_pow_ann hvu s.2)
  by_cases hu0 : u = 0
  · subst hu0
    have hv0 : v = 0 := by omega
    subst hv0
    simp only [ite_true, mul_one]
    haveI : Unique (ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b)) :=
      uniqueOfSubsingleton (0, 0, 0, 0)
    rw [Finset.filter_true_of_mem (fun _ _ x y _ => Subsingleton.elim x y),
      Finset.card_univ, Fintype.card_unique]
  · rw [if_neg hu0]
    have hu1 : 1 ≤ u := by omega
    have ha1 : 1 ≤ a := by omega
    have hmua : min u a = u := min_eq_left hua
    have hmva : min v a = v := min_eq_left (by omega)
    have hmvb : min v b = v := min_eq_left hvb
    by_cases hv0 : v = 0
    · subst hv0
      rw [if_pos rfl, if_neg hu0]
      let φu := ZMod.castHom (dvd_pow_self p (by omega : min u a ≠ 0)) (ZMod p)
      by_cases hub : u ≤ b
      · rw [if_pos hub]
        have hmub : min u b = u := min_eq_left hub
        have hb1 : 1 ≤ b := by omega
        let φub := ZMod.castHom (dvd_pow_self p (by omega : min u b ≠ 0)) (ZMod p)
        have hset : ∀ t : ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b),
            Function.Injective (e.symm t) ↔ (φu t.1, φub t.2.1) ≠ (0, 0) := by
          rintro ⟨x, y, z, w⟩
          rcases prod_hom_eval p u 0 a b x y z w with ⟨h1, _⟩
          have hg1 : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) =
              (((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)),
               ((p ^ (b - 1) * y.val : ℕ) : ZMod (p ^ b))) := by
            have h0 : (((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ 0))) = p ^ (u - 1) • (1, 0) :=
              Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, mul_one]) (Subsingleton.elim _ _)
            rw [h0, map_nsmul, h1]
            exact Prod.ext
              ((zmod_pow_smul_cast x).trans (by rw [show u - 1 + (a - min u a) = a - 1 by omega]))
              ((zmod_pow_smul_cast y).trans (by rw [show u - 1 + (b - min u b) = b - 1 by omega]))
          constructor
          · intro hinj h0
            rcases Prod.mk.inj h0 with ⟨hx0, hy0⟩
            have hx' : ((x.val : ℕ) : ZMod p) = 0 := by simpa [φu] using hx0
            have hy' : ((y.val : ℕ) : ZMod p) = 0 := by simpa [φub] using hy0
            have hzero : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) = 0 := by
              rw [hg1]; exact Prod.ext ((zmod_mul_pow_pred_eq_zero ha1 _).mpr hx')
                ((zmod_mul_pow_pred_eq_zero hb1 _).mpr hy')
            have := congrArg Prod.fst (hinj (hzero.trans (map_zero _).symm))
            simp only [Prod.fst_zero, ZMod.natCast_eq_zero_iff] at this
            have := Nat.le_of_dvd (pow_pos hp.out.pos _) this
            have := Nat.pow_le_pow_iff_right hp.out.one_lt |>.mp this
            omega
          · intro hne
            refine inj_of_ptorsion u hann _ fun ⟨s1, s2⟩ hps hfs => ?_
            rcases zmod_ptorsion_mem hu1 s1 (congrArg Prod.fst hps) with ⟨c, rfl⟩
            have hs2 : s2 = 0 := Subsingleton.elim _ _
            subst hs2
            have hfc : e.symm (x, y, z, w) ((c.val * p ^ (u - 1) : ℕ), 0) =
                c.val • e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) := by
              rw [← map_nsmul]; congr 1
              exact Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, ← Nat.cast_mul]) (Subsingleton.elim _ _)
            rw [hfc, hg1] at hfs
            have hfs1 : c.val • ((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)) = 0 := congrArg Prod.fst hfs
            have hfs2 : c.val • ((p ^ (b - 1) * y.val : ℕ) : ZMod (p ^ b)) = 0 := congrArg Prod.snd hfs
            have hc0 : c = 0 := by
              by_contra hcn
              have h1' : ((c.val * x.val : ℕ) : ZMod p) = 0 := (zmod_mul_pow_pred_eq_zero ha1 _).mp
                (by rwa [nsmul_eq_mul, ← Nat.cast_mul, mul_left_comm] at hfs1)
              have h2' : ((c.val * y.val : ℕ) : ZMod p) = 0 := (zmod_mul_pow_pred_eq_zero hb1 _).mp
                (by rwa [nsmul_eq_mul, ← Nat.cast_mul, mul_left_comm] at hfs2)
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at h1' h2'
              exact hne (Prod.ext (by simpa [φu] using h1'.resolve_left hcn)
                (by simpa [φub] using h2'.resolve_left hcn))
            exact Prod.ext (by simp [hc0]) rfl
        simp_rw [hset]
        have hbij : ((Finset.univ : Finset (ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b))).filter
            (fun t => (φu t.1, φub t.2.1) ≠ (0, 0))).card =
            ((Finset.univ : Finset (ZMod (p ^ min u a) × ZMod (p ^ min u b))).filter
            (fun t => (φu t.1, φub t.2) ≠ (0, 0))).card := by
          refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun t ht => by simpa using ht) ?_ ?_
          · rintro ⟨x1, y1, z1, w1⟩ _ ⟨x2, y2, z2, w2⟩ _ h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
          · rintro ⟨x, y⟩ h; exact ⟨(x, y, 0, 0), by simpa using h, rfl⟩
        rw [hbij, zmod_pair_lift_nz (by omega) (by omega), hmua, hmub, Nat.sub_zero, pow_add]
        have hd1 : p ^ 2 - 1 = (p - 1) * (p + 1) := p_sq_sub_one hp.out.one_le
        rw [hd1]; ring
      · rw [if_neg hub]
        have hmub : min u b = b := min_eq_right (by omega)
        have hset : ∀ t : ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b),
            Function.Injective (e.symm t) ↔ φu t.1 ≠ 0 := by
          rintro ⟨x, y, z, w⟩
          rcases prod_hom_eval p u 0 a b x y z w with ⟨h1, _⟩
          have hg1 : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) =
              (((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)), 0) := by
            have h0 : (((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ 0))) = p ^ (u - 1) • (1, 0) :=
              Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, mul_one]) (Subsingleton.elim _ _)
            rw [h0, map_nsmul, h1]
            exact Prod.ext
              ((zmod_pow_smul_cast x).trans (by rw [show u - 1 + (a - min u a) = a - 1 by omega]))
              ((zmod_pow_smul_cast y).trans ((ZMod.natCast_eq_zero_iff _ _).mpr
                (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)))
          constructor
          · intro hinj hx0
            have hx' : ((x.val : ℕ) : ZMod p) = 0 := by simpa [φu] using hx0
            have hzero : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) = 0 := by
              rw [hg1]; exact Prod.ext ((zmod_mul_pow_pred_eq_zero ha1 _).mpr hx') rfl
            have := congrArg Prod.fst (hinj (hzero.trans (map_zero _).symm))
            simp only [Prod.fst_zero, ZMod.natCast_eq_zero_iff] at this
            have := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos _) this)
            omega
          · intro hne
            refine inj_of_ptorsion u hann _ fun ⟨s1, s2⟩ hps hfs => ?_
            rcases zmod_ptorsion_mem hu1 s1 (congrArg Prod.fst hps) with ⟨c, rfl⟩
            have hs2 : s2 = 0 := Subsingleton.elim _ _; subst hs2
            have hfc : e.symm (x, y, z, w) ((c.val * p ^ (u - 1) : ℕ), 0) =
                c.val • e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) := by
              rw [← map_nsmul]; congr 1
              exact Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, ← Nat.cast_mul]) (Subsingleton.elim _ _)
            rw [hfc, hg1] at hfs
            have hfs1 : c.val • ((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)) = 0 := congrArg Prod.fst hfs
            have h1' : ((c.val * x.val : ℕ) : ZMod p) = 0 := (zmod_mul_pow_pred_eq_zero ha1 _).mp
              (by rwa [nsmul_eq_mul, ← Nat.cast_mul, mul_left_comm] at hfs1)
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_eq_zero] at h1'
            have hc0 : c = 0 := h1'.resolve_right (by simpa [φu] using hne)
            exact Prod.ext (by simp [hc0]) rfl
        simp_rw [hset]
        have hprod : (Finset.univ : Finset (ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b))).filter
            (fun t => φu t.1 ≠ 0) = (Finset.univ.filter (fun x => φu x ≠ 0)) ×ˢ Finset.univ := by ext; simp
        rw [hprod, Finset.card_product, card_zmod_not_dvd (by omega), hmua, Nat.sub_zero]
        have hrest : (Finset.univ : Finset (ZMod (p ^ min u b) × ZMod (p ^ min 0 a) × ZMod (p ^ min 0 b))).card = p ^ b := by
          letI := zmod_pow_neZero (p := p) (min u b)
          simp [ZMod.card, hmub]
        rw [hrest]
    · rw [if_neg hv0]
      have hv1 : 1 ≤ v := by omega
      have hb1 : 1 ≤ b := by omega
      let φu := ZMod.castHom (dvd_pow_self p (by omega : min u a ≠ 0)) (ZMod p)
      let φv := ZMod.castHom (dvd_pow_self p (by omega : min v a ≠ 0)) (ZMod p)
      let φvb := ZMod.castHom (dvd_pow_self p (by omega : min v b ≠ 0)) (ZMod p)
      by_cases hub : u ≤ b
      · have hmub : min u b = u := min_eq_left hub
        let φub := ZMod.castHom (dvd_pow_self p (by omega : min u b ≠ 0)) (ZMod p)
        have hset : ∀ t : ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min v a) × ZMod (p ^ min v b),
            Function.Injective (e.symm t) ↔ φu t.1 * φvb t.2.2.2 - φub t.2.1 * φv t.2.2.1 ≠ 0 := by
          rintro ⟨x, y, z, w⟩
          rcases prod_hom_eval p u v a b x y z w with ⟨h1, h2⟩
          have hg1 : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) =
              (((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)),
               ((p ^ (b - 1) * y.val : ℕ) : ZMod (p ^ b))) := by
            have h0 : (((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ v))) = p ^ (u - 1) • (1, 0) :=
              Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, mul_one]) (by rw [Prod.smul_snd, smul_zero])
            rw [h0, map_nsmul, h1]
            exact Prod.ext
              ((zmod_pow_smul_cast x).trans (by rw [show u - 1 + (a - min u a) = a - 1 by omega]))
              ((zmod_pow_smul_cast y).trans (by rw [show u - 1 + (b - min u b) = b - 1 by omega]))
          have hg2 : e.symm (x, y, z, w) (0, (p ^ (v - 1) : ℕ)) =
              (((p ^ (a - 1) * z.val : ℕ) : ZMod (p ^ a)),
               ((p ^ (b - 1) * w.val : ℕ) : ZMod (p ^ b))) := by
            have h0 : ((0 : ZMod (p ^ u)), ((p ^ (v - 1) : ℕ) : ZMod (p ^ v))) = p ^ (v - 1) • (0, 1) :=
              Prod.ext (by rw [Prod.smul_fst, smul_zero]) (by rw [Prod.smul_snd, nsmul_eq_mul, mul_one])
            rw [h0, map_nsmul, h2]
            exact Prod.ext
              ((zmod_pow_smul_cast z).trans (by rw [show v - 1 + (a - min v a) = a - 1 by omega]))
              ((zmod_pow_smul_cast w).trans (by rw [show v - 1 + (b - min v b) = b - 1 by omega]))
          let x' := φu x; let y' := φub y; let z' := φv z; let w' := φvb w
          have hlin : ∀ c1 c2 : ZMod p,
              e.symm (x, y, z, w) ((c1.val * p ^ (u - 1) : ℕ), (c2.val * p ^ (v - 1) : ℕ)) = 0 ↔
                c1 * x' + c2 * z' = 0 ∧ c1 * y' + c2 * w' = 0 := by
            intro c1 c2
            have hs : (((c1.val * p ^ (u - 1) : ℕ) : ZMod (p ^ u)), ((c2.val * p ^ (v - 1) : ℕ) : ZMod (p ^ v))) =
                c1.val • ((((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ v)))) +
                c2.val • (((0 : ZMod (p ^ u)), ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)))) :=
              Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, nsmul_eq_mul, ← Nat.cast_mul])
                (by rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_zero, zero_add, nsmul_eq_mul, ← Nat.cast_mul])
            rw [hs, map_add, map_nsmul, map_nsmul, hg1, hg2, Prod.ext_iff]
            have hf1 : c1.val • ((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)) +
                c2.val • ((p ^ (a - 1) * z.val : ℕ) : ZMod (p ^ a)) =
                ((p ^ (a - 1) * (c1.val * x.val + c2.val * z.val) : ℕ) : ZMod (p ^ a)) := by
              simp [nsmul_eq_mul]; ring
            have hf2 : c1.val • ((p ^ (b - 1) * y.val : ℕ) : ZMod (p ^ b)) +
                c2.val • ((p ^ (b - 1) * w.val : ℕ) : ZMod (p ^ b)) =
                ((p ^ (b - 1) * (c1.val * y.val + c2.val * w.val) : ℕ) : ZMod (p ^ b)) := by
              simp [nsmul_eq_mul]; ring
            simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
            rw [hf1, hf2, zmod_mul_pow_pred_eq_zero ha1, zmod_mul_pow_pred_eq_zero hb1]
            simp [x', y', z', w', φu, φub, φv, φvb, ZMod.natCast_zmod_val]
          constructor
          · intro hinj hdet
            have hdet' : x' * w' - y' * z' = 0 := hdet
            have hnt : ∃ c1 c2 : ZMod p, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ c1 * x' + c2 * z' = 0 ∧ c1 * y' + c2 * w' = 0 := by
              by_cases hz : z' = 0
              · by_cases hw : w' = 0
                · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hz], by simp [hw]⟩
                · rw [hz, mul_zero, sub_zero, mul_eq_zero] at hdet'
                  have hx0 : x' = 0 := hdet'.resolve_right hw
                  exact ⟨w', -y', Or.inl hw, by simp [hx0, hz], by ring⟩
              · exact ⟨z', -x', Or.inl hz, by ring, by linear_combination -hdet'⟩
            rcases hnt with ⟨c1, c2, hcn, h1', h2'⟩
            have hz := (hlin c1 c2).mpr ⟨h1', h2'⟩
            have heq0 := hinj (hz.trans (map_zero _).symm)
            rcases hcn with h1n | h2n
            · have hf := congrArg Prod.fst heq0
              simp only [Prod.fst_zero, ZMod.natCast_eq_zero_iff] at hf
              rw [mul_comm, show p ^ u = p ^ (u - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hu1],
                mul_dvd_mul_iff_left (pow_pos hp.out.pos _).ne', ← ZMod.natCast_eq_zero_iff,
                ZMod.natCast_zmod_val] at hf
              exact h1n hf
            · have hs := congrArg Prod.snd heq0
              simp only [Prod.snd_zero, ZMod.natCast_eq_zero_iff] at hs
              rw [mul_comm, show p ^ v = p ^ (v - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hv1],
                mul_dvd_mul_iff_left (pow_pos hp.out.pos _).ne', ← ZMod.natCast_eq_zero_iff,
                ZMod.natCast_zmod_val] at hs
              exact h2n hs
          · intro hdet
            refine inj_of_ptorsion u hann _ fun ⟨s1, s2⟩ hps hfs => ?_
            rcases zmod_ptorsion_mem hu1 s1 (congrArg Prod.fst hps) with ⟨c1, rfl⟩
            rcases zmod_ptorsion_mem hv1 s2 (congrArg Prod.snd hps) with ⟨c2, rfl⟩
            rcases (hlin c1 c2).mp hfs with ⟨h1', h2'⟩
            have hdet' : x' * w' - y' * z' ≠ 0 := hdet
            have hc1 : c1 = 0 := by
              have : c1 * (x' * w' - y' * z') = 0 := by linear_combination w' * h1' - z' * h2'
              exact (mul_eq_zero.mp this).resolve_right hdet'
            have hc2 : c2 = 0 := by
              have : c2 * (x' * w' - y' * z') = 0 := by linear_combination -y' * h1' + x' * h2'
              exact (mul_eq_zero.mp this).resolve_right hdet'
            simp [hc1, hc2]
        simp_rw [hset]
        rw [card_gl2_lift (by omega) (by omega) (by omega) (by omega), hmua, hmub, hmva, hmvb]
        by_cases huv : u = v
        · subst huv; rw [if_pos rfl, if_pos rfl, mul_one, mul_assoc]
          congr 1; congr 1; omega
        · rw [if_neg huv, if_neg huv, if_pos hub]
          have hd1 : p ^ 2 - 1 = (p - 1) * (p + 1) := p_sq_sub_one hp.out.one_le
          have hd2 : p ^ 2 - p = p * (p - 1) := p_sq_sub_p hp.out.one_le
          rw [hd1, hd2, sq]
          have hexp : p ^ (u - 1 + (u - 1) + (v - 1) + (v - 1)) * p = p ^ (u + 3 * v - 2) * p ^ (u - v - 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          calc p ^ (u - 1 + (u - 1) + (v - 1) + (v - 1)) * ((p - 1) * (p + 1) * (p * (p - 1)))
              = (p ^ (u - 1 + (u - 1) + (v - 1) + (v - 1)) * p) * ((p - 1) * (p - 1) * (p + 1)) := by ring
            _ = _ := by rw [hexp]; ring
      · have hmub : min u b = b := min_eq_right (by omega)
        have huv : u ≠ v := by omega
        rw [if_neg huv, if_neg huv, if_neg hub]
        have hset : ∀ t : ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min v a) × ZMod (p ^ min v b),
            Function.Injective (e.symm t) ↔ φu t.1 ≠ 0 ∧ φvb t.2.2.2 ≠ 0 := by
          rintro ⟨x, y, z, w⟩
          rcases prod_hom_eval p u v a b x y z w with ⟨h1, h2⟩
          have hg1 : e.symm (x, y, z, w) ((p ^ (u - 1) : ℕ), 0) =
              (((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)), 0) := by
            have h0 : (((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ v))) = p ^ (u - 1) • (1, 0) :=
              Prod.ext (by rw [Prod.smul_fst, nsmul_eq_mul, mul_one]) (by rw [Prod.smul_snd, smul_zero])
            rw [h0, map_nsmul, h1]
            exact Prod.ext
              ((zmod_pow_smul_cast x).trans (by rw [show u - 1 + (a - min u a) = a - 1 by omega]))
              ((zmod_pow_smul_cast y).trans ((ZMod.natCast_eq_zero_iff _ _).mpr
                (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)))
          have hg2 : e.symm (x, y, z, w) (0, (p ^ (v - 1) : ℕ)) =
              (((p ^ (a - 1) * z.val : ℕ) : ZMod (p ^ a)),
               ((p ^ (b - 1) * w.val : ℕ) : ZMod (p ^ b))) := by
            have h0 : ((0 : ZMod (p ^ u)), ((p ^ (v - 1) : ℕ) : ZMod (p ^ v))) = p ^ (v - 1) • (0, 1) :=
              Prod.ext (by rw [Prod.smul_fst, smul_zero]) (by rw [Prod.smul_snd, nsmul_eq_mul, mul_one])
            rw [h0, map_nsmul, h2]
            exact Prod.ext
              ((zmod_pow_smul_cast z).trans (by rw [show v - 1 + (a - min v a) = a - 1 by omega]))
              ((zmod_pow_smul_cast w).trans (by rw [show v - 1 + (b - min v b) = b - 1 by omega]))
          let x' := φu x; let z' := φv z; let w' := φvb w
          have hlin : ∀ c1 c2 : ZMod p,
              e.symm (x, y, z, w) ((c1.val * p ^ (u - 1) : ℕ), (c2.val * p ^ (v - 1) : ℕ)) = 0 ↔
                c1 * x' + c2 * z' = 0 ∧ c2 * w' = 0 := by
            intro c1 c2
            have hs : (((c1.val * p ^ (u - 1) : ℕ) : ZMod (p ^ u)), ((c2.val * p ^ (v - 1) : ℕ) : ZMod (p ^ v))) =
                c1.val • ((((p ^ (u - 1) : ℕ) : ZMod (p ^ u)), (0 : ZMod (p ^ v)))) +
                c2.val • (((0 : ZMod (p ^ u)), ((p ^ (v - 1) : ℕ) : ZMod (p ^ v)))) :=
              Prod.ext (by rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero, add_zero, nsmul_eq_mul, ← Nat.cast_mul])
                (by rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_zero, zero_add, nsmul_eq_mul, ← Nat.cast_mul])
            rw [hs, map_add, map_nsmul, map_nsmul, hg1, hg2, Prod.ext_iff]
            have hf1 : c1.val • ((p ^ (a - 1) * x.val : ℕ) : ZMod (p ^ a)) +
                c2.val • ((p ^ (a - 1) * z.val : ℕ) : ZMod (p ^ a)) =
                ((p ^ (a - 1) * (c1.val * x.val + c2.val * z.val) : ℕ) : ZMod (p ^ a)) := by
              simp [nsmul_eq_mul]; ring
            have hf2 : c1.val • (0 : ZMod (p ^ b)) +
                c2.val • ((p ^ (b - 1) * w.val : ℕ) : ZMod (p ^ b)) =
                ((p ^ (b - 1) * (c2.val * w.val) : ℕ) : ZMod (p ^ b)) := by
              simp [nsmul_eq_mul]; ring
            simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
            rw [hf1, hf2, zmod_mul_pow_pred_eq_zero ha1, zmod_mul_pow_pred_eq_zero hb1]
            simp [x', z', w', φu, φv, φvb, ZMod.natCast_zmod_val]
          constructor
          · intro hinj
            have hnz : ∀ c1 c2 : ZMod p, c1 * x' + c2 * z' = 0 → c2 * w' = 0 → c1 = 0 ∧ c2 = 0 := by
              intro c1 c2 h1' h2'
              have heq0 := hinj (((hlin c1 c2).mpr ⟨h1', h2'⟩).trans (map_zero _).symm)
              constructor
              · have hf := congrArg Prod.fst heq0
                simp only [Prod.fst_zero, ZMod.natCast_eq_zero_iff] at hf
                rwa [mul_comm, show p ^ u = p ^ (u - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hu1],
                  mul_dvd_mul_iff_left (pow_pos hp.out.pos _).ne', ← ZMod.natCast_eq_zero_iff,
                  ZMod.natCast_zmod_val] at hf
              · have hs := congrArg Prod.snd heq0
                simp only [Prod.snd_zero, ZMod.natCast_eq_zero_iff] at hs
                rwa [mul_comm, show p ^ v = p ^ (v - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hv1],
                  mul_dvd_mul_iff_left (pow_pos hp.out.pos _).ne', ← ZMod.natCast_eq_zero_iff,
                  ZMod.natCast_zmod_val] at hs
            constructor
            · intro hx0; exact one_ne_zero (hnz 1 0 (by simp [show x' = 0 from hx0]) (by simp)).1
            · intro hw0
              have hw0' : w' = 0 := hw0
              by_cases hz0 : z' = 0
              · exact one_ne_zero (hnz 0 1 (by simp [hz0]) (by simp [hw0'])).2
              · exact hz0 (hnz z' (-x') (by ring) (by simp [hw0'])).1
          · rintro ⟨hx', hw'⟩
            refine inj_of_ptorsion u hann _ fun ⟨s1, s2⟩ hps hfs => ?_
            rcases zmod_ptorsion_mem hu1 s1 (congrArg Prod.fst hps) with ⟨c1, rfl⟩
            rcases zmod_ptorsion_mem hv1 s2 (congrArg Prod.snd hps) with ⟨c2, rfl⟩
            rcases (hlin c1 c2).mp hfs with ⟨h1', h2'⟩
            have hc2 : c2 = 0 := (mul_eq_zero.mp h2').resolve_right hw'
            rw [hc2, zero_mul, add_zero] at h1'
            have hc1 : c1 = 0 := (mul_eq_zero.mp h1').resolve_right hx'
            simp [hc1, hc2]
        simp_rw [hset]
        have hprod : (Finset.univ : Finset (ZMod (p ^ min u a) × ZMod (p ^ min u b) × ZMod (p ^ min v a) × ZMod (p ^ min v b))).filter
            (fun t => φu t.1 ≠ 0 ∧ φvb t.2.2.2 ≠ 0) =
            (Finset.univ.filter (fun x => φu x ≠ 0)) ×ˢ
            (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ.filter (fun w => φvb w ≠ 0)))) := by
          ext ⟨x, y, z, w⟩; simp
        rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product,
          card_zmod_not_dvd (by omega), card_zmod_not_dvd (by omega), hmua, hmvb]
        have hcy : (Finset.univ : Finset (ZMod (p ^ min u b))).card = p ^ b := by
          letI := zmod_pow_neZero (p := p) (min u b); rw [Finset.card_univ, ZMod.card, hmub]
        have hcz : (Finset.univ : Finset (ZMod (p ^ min v a))).card = p ^ v := by
          letI := zmod_pow_neZero (p := p) (min v a); rw [Finset.card_univ, ZMod.card, hmva]
        rw [hcy, hcz, sq]
        have hexp : p ^ (u - 1) * p ^ b * p ^ v * p ^ (v - 1) = p ^ (u + 3 * v - 2) * p ^ (b - v) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        calc p ^ (u - 1) * (p - 1) * (p ^ b * (p ^ v * (p ^ (v - 1) * (p - 1))))
            = (p ^ (u - 1) * p ^ b * p ^ v * p ^ (v - 1)) * ((p - 1) * (p - 1)) := by ring
          _ = _ := by rw [hexp]; ring

lemma card_subgroup_type (p a b u v : ℕ) [hp : Fact (Nat.Prime p)]
    (hvu : v ≤ u) (hua : u ≤ a) (hvb : v ≤ b) :
    let A := ZMod (p ^ a) × ZMod (p ^ b)
    Nat.card {B : AddSubgroup A // Nonempty (B ≃+ (ZMod (p ^ u) × ZMod (p ^ v)))} =
      if u = v then 1 else if u ≤ b then p ^ (u - v - 1) * (p + 1) else p ^ (b - v) := by
  classical
  let A := ZMod (p ^ a) × ZMod (p ^ b)
  let B0 := ZMod (p ^ u) × ZMod (p ^ v)
  letI := zmod_pow_neZero (p := p) a
  letI := zmod_pow_neZero (p := p) b
  letI := zmod_pow_neZero (p := p) u
  letI := zmod_pow_neZero (p := p) v
  letI := Fintype.ofFinite (AddSubgroup A)
  letI : Finite (B0 →+ A) := Finite.of_equiv _ (prod_hom_equiv p u v a b).symm
  letI : Finite (B0 →+ B0) := Finite.of_equiv _ (prod_hom_equiv p u v u v).symm
  letI := Fintype.ofFinite (B0 →+ A)
  letI : Finite (B0 ≃+ B0) := Finite.of_injective (fun σ : B0 ≃+ B0 => σ.toAddMonoidHom)
    (fun _ _ h => AddEquiv.ext (fun x => congrArg (fun f : B0 →+ B0 => f x) h))
  letI := Fintype.ofFinite (B0 ≃+ B0)
  have hfib : ∀ B : {B : AddSubgroup A // Nonempty (B ≃+ B0)},
      Nat.card {ι : B0 →+ A // Function.Injective ι ∧ ι.range = B.1} = Nat.card (B0 ≃+ B0) := by
    rintro ⟨B, ⟨eB⟩⟩
    refine Nat.card_congr
      { toFun := fun ⟨ι, hi, hr⟩ =>
          (AddEquiv.ofBijective ι.rangeRestrict ⟨fun x y h => hi (congrArg Subtype.val h),
            fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).trans ((AddEquiv.addSubgroupCongr hr).trans eB)
        invFun := fun σ => ⟨B.subtype.comp (eB.symm.toAddMonoidHom.comp σ.toAddMonoidHom),
          Subtype.val_injective.comp (eB.symm.injective.comp σ.injective), by
            ext x; simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply,
              AddSubgroup.coe_subtype]
            exact ⟨fun ⟨t, ht⟩ => ht ▸ (eB.symm (σ t)).2,
              fun hx => ⟨σ.symm (eB ⟨x, hx⟩), by simp⟩⟩⟩
        left_inv := fun ⟨ι, hi, hr⟩ => Subtype.ext (AddMonoidHom.ext fun t => by
          dsimp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
            AddEquiv.trans_apply]
          rw [eB.symm_apply_apply]
          rfl)
        right_inv := fun σ => AddEquiv.ext fun t => by
          change eB (⟨((eB.symm (σ t)).1), _⟩) = σ t
          exact eB.apply_symm_apply (σ t) }
  have htot : Nat.card {ι : B0 →+ A // Function.Injective ι} =
      Nat.card (B0 ≃+ B0) * Nat.card {B : AddSubgroup A // Nonempty (B ≃+ B0)} := by
    have heq : {ι : B0 →+ A // Function.Injective ι} ≃
        Σ B : {B : AddSubgroup A // Nonempty (B ≃+ B0)}, {ι : B0 →+ A // Function.Injective ι ∧ ι.range = B.1} :=
      { toFun := fun ⟨ι, hi⟩ => ⟨⟨ι.range, ⟨(AddEquiv.ofBijective ι.rangeRestrict
          ⟨fun x y h => hi (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm⟩⟩, ⟨ι, hi, rfl⟩⟩
        invFun := fun ⟨_, ⟨ι, hi, _⟩⟩ => ⟨ι, hi⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨B, hB⟩, ⟨ι, hi, hr⟩⟩ => by
          dsimp only at hr ⊢
          refine Sigma.ext (Subtype.ext hr) ?_
          subst hr; rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib' : ∀ B : {B : AddSubgroup A // Nonempty (B ≃+ B0)},
        Fintype.card {ι : B0 →+ A // Function.Injective ι ∧ ι.range = B.1} = Nat.card (B0 ≃+ B0) := by
      intro B; rw [← Nat.card_eq_fintype_card]; exact hfib B
    simp_rw [hfib', Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_comm]
  have haut_pos : 0 < Nat.card (B0 ≃+ B0) := Nat.card_pos_iff.mpr ⟨⟨AddEquiv.refl _⟩, inferInstance⟩
  have hmul := card_inj_formula p a b u v hvu hua hvb
  rw [htot] at hmul
  exact Nat.eq_of_mul_eq_mul_left haut_pos hmul


end Ms14PGroupAux
