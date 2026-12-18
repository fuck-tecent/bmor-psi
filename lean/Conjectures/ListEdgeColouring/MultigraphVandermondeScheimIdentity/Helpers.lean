import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

namespace MultigraphVandermondeScheimAux

open Classical

noncomputable section

variable {V E : Type}

def Adj (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def Star (ends : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => v ∈ ends e)

def ActV (ends : E → Sym2 V) (S : Finset E) : Finset V :=
  S.biUnion (fun e => (ends e).toFinset)

def Cubic (ends : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ v ∈ ActV ends S, (Star ends S v).card = 3

def TriSgn (a b d : Fin 3) : ℤ :=
  if a + 1 = b ∧ b + 1 = d then 1 else -1

def Col3 [Fintype E] (ends : E → Sym2 V) (S : Finset E) : Finset (E → Fin 3) :=
  Finset.univ.filter (fun c =>
    (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj ends e f → c e ≠ c f)

def Rot (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : Prop :=
  ∀ v ∈ ActV ends S, Finset.univ.image (ρ v) = Star ends S v

def ColSgn (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) (c : E → Fin 3) : ℤ :=
  ∏ v ∈ ActV ends S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))

def SigSum [Fintype E] (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : ℤ :=
  ∑ c ∈ Col3 ends S, ColSgn ends S ρ c

def VPoly (ends : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : MvPolynomial E ℤ :=
  ∏ v ∈ ActV ends S,
    (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1)) *
    (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
    (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))

def DegTwo (S : Finset E) : E →₀ ℕ :=
  ∑ e ∈ S, Finsupp.single e 2

lemma mem_actV_iff {ends : E → Sym2 V} {S : Finset E} {v : V} :
    v ∈ ActV ends S ↔ ∃ e ∈ S, v ∈ ends e := by
  simp [ActV, Sym2.mem_toFinset]

lemma mem_star_iff {ends : E → Sym2 V} {S : Finset E} {v : V} {e : E} :
    e ∈ Star ends S v ↔ e ∈ S ∧ v ∈ ends e := by
  simp [Star]

lemma sym2_not_isDiag_exists_ne {z : Sym2 V} (hz : ¬ z.IsDiag) :
    ∃ u v : V, u ≠ v ∧ z = s(u, v) := by
  refine Sym2.inductionOn z ?_ hz
  intro u v huv
  exact ⟨u, v, huv, rfl⟩

lemma sym2_other_endpoint {z : Sym2 V} (hz : ¬ z.IsDiag) {v : V} (hv : v ∈ z) :
    ∃ u : V, u ≠ v ∧ z = s(v, u) := by
  obtain ⟨a, b, hab, rfl⟩ := sym2_not_isDiag_exists_ne hz
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, Sym2.eq_swap⟩

lemma sym2_other_unique {z : Sym2 V} {v u1 u2 : V}
    (h1 : z = s(v, u1)) (h2 : z = s(v, u2)) : u1 = u2 := by
  have heq : s(v, u1) = s(v, u2) := h1.symm.trans h2
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1', h2'⟩
  · exact h
  · exact h2'.trans h1'

lemma fin3_three_way_inj (im i0 : Fin 3) (hne : i0 ≠ im) :
    Function.Injective (fun i : Fin 3 => if i = im then (1 : Fin 3) else if i = i0 then 0 else 2) := by
  revert im i0 hne
  decide

lemma finsupp_sum_apply {α β : Type} (s : Finset α) (f : α → β →₀ ℕ) (b : β) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

-- ============================================================================
-- Part 1: Finite Fin 3 and Perm (Fin 3) lemmas
-- ============================================================================

lemma triSgn_perm_left (σ : Equiv.Perm (Fin 3)) (a b d : Fin 3)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    TriSgn (σ a) (σ b) (σ d) = (Equiv.Perm.sign σ : ℤ) * TriSgn a b d := by
  revert σ a b d hab hbd had
  decide

lemma triSgn_perm_arg (τ : Equiv.Perm (Fin 3)) (a b d : Fin 3)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    let f : Fin 3 → Fin 3 := fun i => if i = 0 then a else if i = 1 then b else d
    TriSgn (f (τ 0)) (f (τ 1)) (f (τ 2)) = (Equiv.Perm.sign τ : ℤ) * TriSgn a b d := by
  revert τ a b d hab hbd had
  decide

lemma triSgn_swap02 (a b d : Fin 3) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    let sw : Fin 3 → Fin 3 := fun x => if x = 0 then 2 else if x = 2 then 0 else 1
    TriSgn (sw a) (sw b) (sw d) = - TriSgn a b d := by
  revert a b d hab hbd had
  decide

lemma triSgn_eq_one_or_neg_one (a b d : Fin 3) :
    TriSgn a b d = 1 ∨ TriSgn a b d = -1 := by
  unfold TriSgn
  split_ifs <;> simp

lemma perm_fin3_card : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  decide

lemma perm_fin3_univ_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

lemma fin3_eq_0_1_2 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma natAbs_sum_pm1_mod2 {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∑ x ∈ s, f x).natAbs % 2 = s.card % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rcases hfa with h1 | h1 <;> rw [h1] <;> omega

lemma prod_pm1_eq_one_or_neg_one {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rcases hfa with h1 | h1 <;> rcases hih with h2 | h2 <;> simp [h1, h2]

lemma prod_odd_neg_one_range (r : ℕ) :
    (∏ i ∈ Finset.range (2 * r), if i % 2 = 1 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    have he1 : (2 * r) % 2 = 0 := by omega
    have ho1 : (2 * r + 1) % 2 = 1 := by omega
    simp [he1, ho1, pow_succ]

-- ============================================================================
-- Part 2: Handshaking and basic Rot properties
-- ============================================================================

lemma handshaking {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} (hCub : Cubic ends S) :
    2 * S.card = 3 * (ActV ends S).card ∧ Even (ActV ends S).card := by
  have hL : ∑ v ∈ ActV ends S, (Star ends S v).card = 3 * (ActV ends S).card := by
    calc ∑ v ∈ ActV ends S, (Star ends S v).card
        = ∑ _v ∈ ActV ends S, 3 := Finset.sum_congr rfl (fun v hv => hCub.2 v hv)
      _ = (ActV ends S).card * 3 := by simp
      _ = 3 * (ActV ends S).card := mul_comm _ _
  have hSwap :
      ∑ v ∈ ActV ends S, (Star ends S v).card =
      ∑ e ∈ S, ((ActV ends S).filter (fun v => v ∈ ends e)).card := by
    simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hR : ∑ e ∈ S, ((ActV ends S).filter (fun v => v ∈ ends e)).card = 2 * S.card := by
    have hEach : ∀ e ∈ S, ((ActV ends S).filter (fun v => v ∈ ends e)).card = 2 := by
      intro e heS
      obtain ⟨u, w, huw, heuw⟩ := sym2_not_isDiag_exists_ne (hLoop e)
      have hfilt : (ActV ends S).filter (fun v => v ∈ ends e) = {u, w} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, heuw, Sym2.mem_iff]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨mem_actV_iff.mpr ⟨e, heS, by rw [heuw]; simp⟩, Or.inl rfl⟩
          · exact ⟨mem_actV_iff.mpr ⟨e, heS, by rw [heuw]; simp⟩, Or.inr rfl⟩
      rw [hfilt, Finset.card_pair huw]
    calc ∑ e ∈ S, ((ActV ends S).filter (fun v => v ∈ ends e)).card
        = ∑ _e ∈ S, 2 := Finset.sum_congr rfl hEach
      _ = S.card * 2 := by simp
      _ = 2 * S.card := mul_comm _ _
  have heq : 2 * S.card = 3 * (ActV ends S).card := by omega
  exact ⟨heq, ⟨(ActV ends S).card / 2, by omega⟩⟩

lemma rot_injective {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ) {v : V} (hv : v ∈ ActV ends S) :
    Function.Injective (ρ v) := by
  have hcard : (Finset.univ.image (ρ v)).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [hRot v hv, hCub.2 v hv]
    decide
  have hinjOn := Finset.injOn_of_card_image_eq hcard
  intro i j hij
  exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij

lemma rot_mem_star {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hRot : Rot ends S ρ) {v : V} (hv : v ∈ ActV ends S) (i : Fin 3) :
    ρ v i ∈ Star ends S v := by
  rw [← hRot v hv]
  exact Finset.mem_image_of_mem (ρ v) (Finset.mem_univ i)

lemma col3_comp_rot_injective [Fintype E] {ends : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ) {c : E → Fin 3} (hc : c ∈ Col3 ends S)
    {v : V} (hv : v ∈ ActV ends S) :
    Function.Injective (fun i : Fin 3 => c (ρ v i)) := by
  have hc' := (Finset.mem_filter.mp hc).2
  intro i j hij
  by_contra hne
  have hri := mem_star_iff.mp (rot_mem_star hRot hv i)
  have hrj := mem_star_iff.mp (rot_mem_star hRot hv j)
  have hneE : ρ v i ≠ ρ v j := fun h => hne (rot_injective hCub hRot hv h)
  exact hc'.2 (ρ v i) hri.1 (ρ v j) hrj.1 ⟨hneE, v, hri.2, hrj.2⟩ hij

-- ============================================================================
-- Part 3: S_3 free action, 6-divisibility, parity match, rotation invariance
-- ============================================================================

lemma six_div_and_parity [Fintype E] {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ) :
    6 ∣ (Col3 ends S).card ∧ 6 ∣ (SigSum ends S ρ).natAbs ∧
    ((SigSum ends S ρ).natAbs / 6) % 2 = ((Col3 ends S).card / 6) % 2 := by
  have hEven : Even (ActV ends S).card := (handshaking hLoop hCub).2
  obtain ⟨e0, he0S⟩ := hCub.1
  obtain ⟨v0, _, _, he0uv⟩ := sym2_not_isDiag_exists_ne (hLoop e0)
  have hv0A : v0 ∈ ActV ends S := mem_actV_iff.mpr ⟨e0, he0S, by rw [he0uv]; simp⟩
  let act : Equiv.Perm (Fin 3) → (E → Fin 3) → (E → Fin 3) :=
    fun σ c e => if e ∈ S then σ (c e) else 0
  have hActMem : ∀ σ c, c ∈ Col3 ends S → act σ c ∈ Col3 ends S := by
    intro σ c hc
    have hc' := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro e he; simp [act, he]
    · intro e he f hf hadj
      simp only [act, he, hf, ↓reduceIte]
      intro hEq
      exact hc'.2 e he f hf hadj (σ.injective hEq)
  have hActSgn : ∀ σ c, c ∈ Col3 ends S → ColSgn ends S ρ (act σ c) = ColSgn ends S ρ c := by
    intro σ c hc
    unfold ColSgn
    have hPoint : ∀ v ∈ ActV ends S,
        TriSgn (act σ c (ρ v 0)) (act σ c (ρ v 1)) (act σ c (ρ v 2)) =
        (Equiv.Perm.sign σ : ℤ) * TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
      intro v hv
      have h0S : ρ v 0 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 0)).1
      have h1S : ρ v 1 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 1)).1
      have h2S : ρ v 2 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 2)).1
      have hinj := col3_comp_rot_injective hCub hRot hc hv
      simp only [act, h0S, h1S, h2S, ↓reduceIte]
      exact triSgn_perm_left σ (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
        (fun h => by cases hinj h) (fun h => by cases hinj h) (fun h => by cases hinj h)
    rw [Finset.prod_congr rfl hPoint, Finset.prod_mul_distrib, Finset.prod_const]
    obtain ⟨m, hm⟩ := hEven
    have hpow : ((Equiv.Perm.sign σ : ℤ)) ^ (ActV ends S).card = 1 := by
      rw [hm, ← two_mul, pow_mul]
      have hsq : ((Equiv.Perm.sign σ : ℤ)) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsq, one_pow]
    rw [hpow, one_mul]
  let Col0 : Finset (E → Fin 3) :=
    (Col3 ends S).filter (fun c => c (ρ v0 0) = 0 ∧ c (ρ v0 1) = 1 ∧ c (ρ v0 2) = 2)
  have hBij : Finset.image (fun p : Equiv.Perm (Fin 3) × (E → Fin 3) => act p.1 p.2)
      (Finset.univ ×ˢ Col0) = Col3 ends S := by
    ext c
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨σ, c0, hc0, rfl⟩
      exact hActMem σ c0 (Finset.mem_filter.mp hc0).1
    · intro hc
      have hinj := col3_comp_rot_injective hCub hRot hc hv0A
      let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i => c (ρ v0 i))
        (Finite.injective_iff_bijective.mp hinj)
      let c0 : E → Fin 3 := act σ⁻¹ c
      have hc0Mem : c0 ∈ Col0 := by
        refine Finset.mem_filter.mpr ⟨hActMem σ⁻¹ c hc, ?_, ?_, ?_⟩
        · have h0S : ρ v0 0 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv0A 0)).1
          simp only [c0, act, h0S, ↓reduceIte]
          exact σ.symm_apply_apply 0
        · have h1S : ρ v0 1 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv0A 1)).1
          simp only [c0, act, h1S, ↓reduceIte]
          exact σ.symm_apply_apply 1
        · have h2S : ρ v0 2 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv0A 2)).1
          simp only [c0, act, h2S, ↓reduceIte]
          exact σ.symm_apply_apply 2
      refine ⟨σ, c0, hc0Mem, ?_⟩
      funext e
      by_cases heS : e ∈ S
      · simp [c0, act, heS]
      · simp [c0, act, heS, (Finset.mem_filter.mp hc).2.1 e heS]
  have hInjOn : Set.InjOn (fun p : Equiv.Perm (Fin 3) × (E → Fin 3) => act p.1 p.2)
      ((Finset.univ ×ˢ Col0 : Finset (Equiv.Perm (Fin 3) × (E → Fin 3))) : Set _) := by
    rintro ⟨σ1, c1⟩ h1 ⟨σ2, c2⟩ h2 hEq
    have hc1 : c1 ∈ Col3 ends S ∧ c1 (ρ v0 0) = 0 ∧ c1 (ρ v0 1) = 1 ∧ c1 (ρ v0 2) = 2 :=
      Finset.mem_filter.mp (Finset.mem_product.mp h1).2
    have hc2 : c2 ∈ Col3 ends S ∧ c2 (ρ v0 0) = 0 ∧ c2 (ρ v0 1) = 1 ∧ c2 (ρ v0 2) = 2 :=
      Finset.mem_filter.mp (Finset.mem_product.mp h2).2
    have hσ : σ1 = σ2 := by
      apply Equiv.ext
      intro i
      have hiS : ρ v0 i ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv0A i)).1
      have hEval := congrFun hEq (ρ v0 i)
      simp only [act, hiS, ↓reduceIte] at hEval
      rcases fin3_eq_0_1_2 i with rfl | rfl | rfl
      · rwa [hc1.2.1, hc2.2.1] at hEval
      · rwa [hc1.2.2.1, hc2.2.2.1] at hEval
      · rwa [hc1.2.2.2, hc2.2.2.2] at hEval
    subst hσ
    congr 1
    funext e
    by_cases heS : e ∈ S
    · have hEval := congrFun hEq e
      simp only [act, heS, ↓reduceIte] at hEval
      exact σ1.injective hEval
    · rw [(Finset.mem_filter.mp hc1.1).2.1 e heS, (Finset.mem_filter.mp hc2.1).2.1 e heS]
  have hCardEq : (Col3 ends S).card = 6 * Col0.card := by
    rw [← hBij, Finset.card_image_of_injOn hInjOn, Finset.card_product, perm_fin3_card]
  let Z : ℤ := ∑ c0 ∈ Col0, ColSgn ends S ρ c0
  have hSumEq : SigSum ends S ρ = 6 * Z := by
    unfold SigSum
    rw [← hBij, Finset.sum_image hInjOn, Finset.sum_product]
    have hInner : ∀ σ : Equiv.Perm (Fin 3),
        ∑ c0 ∈ Col0, ColSgn ends S ρ (act σ c0) = Z := by
      intro σ
      exact Finset.sum_congr rfl (fun c0 hc0 => hActSgn σ c0 (Finset.mem_filter.mp hc0).1)
    simp only [hInner, Finset.sum_const, perm_fin3_card]
    change (6 : ℕ) • Z = 6 * Z
    simp
  have hNatAbsEq : (SigSum ends S ρ).natAbs = 6 * Z.natAbs := by
    rw [hSumEq, Int.natAbs_mul]
    rfl
  have hZmod2 : Z.natAbs % 2 = Col0.card % 2 := by
    apply natAbs_sum_pm1_mod2
    intro c0 _
    apply prod_pm1_eq_one_or_neg_one
    intro v _
    exact triSgn_eq_one_or_neg_one _ _ _
  refine ⟨⟨Col0.card, hCardEq⟩, ⟨Z.natAbs, hNatAbsEq⟩, ?_⟩
  rw [hNatAbsEq, hCardEq, Nat.mul_div_right _ (by decide : 0 < 6), Nat.mul_div_right _ (by decide : 0 < 6)]
  exact hZmod2

lemma rot_invariance [Fintype E] {ends : E → Sym2 V} {S : Finset E}
    {ρ ρ' : V → Fin 3 → E} (hCub : Cubic ends S) (hRot : Rot ends S ρ) (hRot' : Rot ends S ρ') :
    (SigSum ends S ρ').natAbs = (SigSum ends S ρ).natAbs := by
  have hMatch : ∀ v ∈ ActV ends S, ∃ τ : Equiv.Perm (Fin 3), ∀ i : Fin 3, ρ' v i = ρ v (τ i) := by
    intro v hv
    have hEx : ∀ i : Fin 3, ∃ j : Fin 3, ρ' v i = ρ v j := by
      intro i
      have hmem : ρ' v i ∈ Finset.univ.image (ρ v) := by
        rw [hRot v hv, ← hRot' v hv]
        exact Finset.mem_image_of_mem (ρ' v) (Finset.mem_univ i)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj.symm⟩
    choose f hf using hEx
    have hfInj : Function.Injective f := by
      intro i1 i2 h12
      apply rot_injective hCub hRot' hv
      rw [hf i1, hf i2, h12]
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj), hf⟩
  let τ : V → Equiv.Perm (Fin 3) := fun v =>
    if hv : v ∈ ActV ends S then (hMatch v hv).choose else 1
  have hτSpec : ∀ v ∈ ActV ends S, ∀ i : Fin 3, ρ' v i = ρ v (τ v i) := by
    intro v hv i
    simp only [τ, hv, ↓reduceDIte]
    exact (hMatch v hv).choose_spec i
  let ε : ℤ := ∏ v ∈ ActV ends S, (Equiv.Perm.sign (τ v) : ℤ)
  have hεAbs : ε.natAbs = 1 := by
    have hpm : ε = 1 ∨ ε = -1 := by
      apply prod_pm1_eq_one_or_neg_one
      intro v _
      rcases Int.units_eq_one_or (Equiv.Perm.sign (τ v)) with h | h <;> simp [h]
    rcases hpm with h | h <;> simp [h]
  have hColEq : ∀ c ∈ Col3 ends S, ColSgn ends S ρ' c = ε * ColSgn ends S ρ c := by
    intro c hc
    unfold ColSgn
    have hPt : ∀ v ∈ ActV ends S,
        TriSgn (c (ρ' v 0)) (c (ρ' v 1)) (c (ρ' v 2)) =
        (Equiv.Perm.sign (τ v) : ℤ) * TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
      intro v hv
      have hinj := col3_comp_rot_injective hCub hRot hc hv
      have h01 : c (ρ v 0) ≠ c (ρ v 1) := fun h => by cases hinj h
      have h12 : c (ρ v 1) ≠ c (ρ v 2) := fun h => by cases hinj h
      have h02 : c (ρ v 0) ≠ c (ρ v 2) := fun h => by cases hinj h
      have hArg := triSgn_perm_arg (τ v) (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) h01 h12 h02
      have hEqF : ∀ i : Fin 3, (if i = 0 then c (ρ v 0) else if i = 1 then c (ρ v 1) else c (ρ v 2)) = c (ρ v i) := by
        intro i; fin_cases i <;> rfl
      rw [hτSpec v hv 0, hτSpec v hv 1, hτSpec v hv 2]
      simpa only [hEqF] using hArg
    rw [Finset.prod_congr rfl hPt, Finset.prod_mul_distrib]
  have hSumEq : SigSum ends S ρ' = ε * SigSum ends S ρ := by
    unfold SigSum
    rw [Finset.sum_congr rfl hColEq, ← Finset.mul_sum]
  rw [hSumEq, Int.natAbs_mul, hεAbs, one_mul]

-- ============================================================================
-- Part 4: Total degree bound for VPoly
-- ============================================================================

lemma vpoly_totalDegree_le {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic ends S) :
    (VPoly ends S ρ).totalDegree ≤ 2 * S.card := by
  have hDiff : ∀ a b : E, (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial E ℤ).totalDegree ≤ 1 := by
    intro a b
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    have hneg : (-MvPolynomial.X b : MvPolynomial E ℤ).totalDegree ≤ 1 := by
      have heq : (-MvPolynomial.X b : MvPolynomial E ℤ) = MvPolynomial.C (-1 : ℤ) * MvPolynomial.X b := by simp
      rw [heq]
      calc (MvPolynomial.C (-1 : ℤ) * MvPolynomial.X b : MvPolynomial E ℤ).totalDegree
          ≤ (MvPolynomial.C (-1 : ℤ) : MvPolynomial E ℤ).totalDegree +
            (MvPolynomial.X b : MvPolynomial E ℤ).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        _ = 1 := rfl
    simp [MvPolynomial.totalDegree_X, hneg]
  have hVert : ∀ v : V,
      ((MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
       (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
       (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))).totalDegree ≤ 3 := by
    intro v
    calc ((MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
          (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
          (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))).totalDegree
        ≤ ((MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
          (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2))).totalDegree +
          (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0) : MvPolynomial E ℤ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ).totalDegree +
          (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2) : MvPolynomial E ℤ).totalDegree +
          (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0) : MvPolynomial E ℤ).totalDegree := by
            gcongr; exact MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 1 + 1 := by
            have := hDiff (ρ v 0) (ρ v 1)
            have := hDiff (ρ v 1) (ρ v 2)
            have := hDiff (ρ v 2) (ρ v 0)
            omega
      _ = 3 := rfl
  have hProdDeg : ∀ (s : Finset V) (f : V → MvPolynomial E ℤ),
      (∏ v ∈ s, f v).totalDegree ≤ ∑ v ∈ s, (f v).totalDegree := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.totalDegree_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
  have hHandshake := (handshaking hLoop hCub).1
  unfold VPoly
  calc (∏ v ∈ ActV ends S,
          (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
          (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
          (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))).totalDegree
      ≤ ∑ v ∈ ActV ends S,
          ((MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
           (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
           (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0))).totalDegree :=
        hProdDeg _ _
    _ ≤ ∑ _v ∈ ActV ends S, 3 := by
        apply Finset.sum_le_sum
        intro v _
        exact hVert v
    _ = 3 * (ActV ends S).card := by simp [mul_comm]
    _ = 2 * S.card := hHandshake.symm

-- ============================================================================
-- Part 5: Vandermonde expansion and 2-regular multigraph cycle theorem
-- ============================================================================

def monDeg (ρ : V → Fin 3 → E) (v : V) (π : Equiv.Perm (Fin 3)) : E →₀ ℕ :=
  Finsupp.single (ρ v 0) (π 0).val +
  Finsupp.single (ρ v 1) (π 1).val +
  Finsupp.single (ρ v 2) (π 2).val

lemma monomial_add3 (e0 e1 e2 : E) (a b d : ℕ) (c : ℤ) :
    MvPolynomial.monomial (Finsupp.single e0 a + Finsupp.single e1 b + Finsupp.single e2 d) c =
    MvPolynomial.C c * (MvPolynomial.X e0 : MvPolynomial E ℤ) ^ a *
      (MvPolynomial.X e1) ^ b * (MvPolynomial.X e2) ^ d := by
  have h1 : (MvPolynomial.X e0 : MvPolynomial E ℤ) ^ a = MvPolynomial.monomial (Finsupp.single e0 a) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h2 : (MvPolynomial.X e1 : MvPolynomial E ℤ) ^ b = MvPolynomial.monomial (Finsupp.single e1 b) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have h3 : (MvPolynomial.X e2 : MvPolynomial E ℤ) ^ d = MvPolynomial.monomial (Finsupp.single e2 d) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [h1, h2, h3, MvPolynomial.C_apply]
  simp only [MvPolynomial.monomial_mul_monomial, zero_add, mul_one]

lemma vandermonde_expand (ρ : V → Fin 3 → E) (v : V) :
    (MvPolynomial.X (ρ v 0) - MvPolynomial.X (ρ v 1) : MvPolynomial E ℤ) *
    (MvPolynomial.X (ρ v 1) - MvPolynomial.X (ρ v 2)) *
    (MvPolynomial.X (ρ v 2) - MvPolynomial.X (ρ v 0)) =
    ∑ π : Equiv.Perm (Fin 3), MvPolynomial.monomial (monDeg ρ v π) (TriSgn (π 0) (π 1) (π 2)) := by
  simp only [monDeg, monomial_add3]
  have hSum : ∑ π : Equiv.Perm (Fin 3),
      MvPolynomial.C (TriSgn (π 0) (π 1) (π 2)) *
        (MvPolynomial.X (ρ v 0) : MvPolynomial E ℤ) ^ (π 0).val *
        (MvPolynomial.X (ρ v 1)) ^ (π 1).val *
        (MvPolynomial.X (ρ v 2)) ^ (π 2).val =
      ∑ π ∈ ({1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
              Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))),
      MvPolynomial.C (TriSgn (π 0) (π 1) (π 2)) *
        (MvPolynomial.X (ρ v 0) : MvPolynomial E ℤ) ^ (π 0).val *
        (MvPolynomial.X (ρ v 1)) ^ (π 1).val *
        (MvPolynomial.X (ρ v 2)) ^ (π 2).val := by
    rw [← perm_fin3_univ_eq]
  rw [hSum]
  have hne1 : (1 : Equiv.Perm (Fin 3)) ∉ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hne2 : (Equiv.swap (0 : Fin 3) 1) ∉ ({Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hne3 : (Equiv.swap (0 : Fin 3) 2) ∉ ({Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hne4 : (Equiv.swap (1 : Fin 3) 2) ∉ ({
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  have hne5 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∉ ({
      Equiv.swap 1 2 * Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) := by decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_insert hne4, Finset.sum_insert hne5, Finset.sum_singleton]
  have hv1 : TriSgn ((1 : Equiv.Perm (Fin 3)) 0) ((1 : Equiv.Perm (Fin 3)) 1) ((1 : Equiv.Perm (Fin 3)) 2) = 1 := by decide
  have hv2 : TriSgn ((Equiv.swap (0 : Fin 3) 1) 0) ((Equiv.swap 0 1) 1) ((Equiv.swap 0 1) 2) = -1 := by decide
  have hv3 : TriSgn ((Equiv.swap (0 : Fin 3) 2) 0) ((Equiv.swap 0 2) 1) ((Equiv.swap 0 2) 2) = -1 := by decide
  have hv4 : TriSgn ((Equiv.swap (1 : Fin 3) 2) 0) ((Equiv.swap 1 2) 1) ((Equiv.swap 1 2) 2) = -1 := by decide
  have hv5 : TriSgn ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0)
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1)
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2) = 1 := by decide
  have hv6 : TriSgn ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0)
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1)
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2) = 1 := by decide
  rw [hv1, hv2, hv3, hv4, hv5, hv6]
  have hval :
      ((1 : Equiv.Perm (Fin 3)) 0).val = 0 ∧ ((1 : Equiv.Perm (Fin 3)) 1).val = 1 ∧ ((1 : Equiv.Perm (Fin 3)) 2).val = 2 ∧
      ((Equiv.swap (0 : Fin 3) 1) 0).val = 1 ∧ ((Equiv.swap (0 : Fin 3) 1) 1).val = 0 ∧ ((Equiv.swap (0 : Fin 3) 1) 2).val = 2 ∧
      ((Equiv.swap (0 : Fin 3) 2) 0).val = 2 ∧ ((Equiv.swap (0 : Fin 3) 2) 1).val = 1 ∧ ((Equiv.swap (0 : Fin 3) 2) 2).val = 0 ∧
      ((Equiv.swap (1 : Fin 3) 2) 0).val = 0 ∧ ((Equiv.swap (1 : Fin 3) 2) 1).val = 2 ∧ ((Equiv.swap (1 : Fin 3) 2) 2).val = 1 ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0).val = 1 ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1).val = 2 ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2).val = 0 ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0).val = 2 ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1).val = 0 ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2).val = 1 := by
    decide
  rcases hval with ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3⟩
  rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3]
  simp only [map_one, map_neg]
  ring

-- 2-regular multigraph definitions

def TwoReg (ends : E → Sym2 V) (U : Finset V) (R : Finset E) : Prop :=
  (∀ e ∈ R, ∀ v ∈ ends e, v ∈ U) ∧ ∀ v ∈ U, (Star ends R v).card = 2

def Orient [Fintype E] (ends : E → Sym2 V) (U : Finset V) (R : Finset E) :
    Finset ({v : V // v ∈ U} → E) :=
  Finset.univ.filter (fun out =>
    (∀ v : {v : V // v ∈ U}, out v ∈ Star ends R v.val) ∧
    ∀ e ∈ R, ∀ u w : {v : V // v ∈ U}, ends e = s(u.val, w.val) → (out u = e ↔ out w ≠ e))

def Col2 [Fintype E] (ends : E → Sym2 V) (U : Finset V) (R : Finset E) :
    Finset (E → Bool) :=
  Finset.univ.filter (fun col =>
    (∀ e, e ∉ R → col e = false) ∧
    ∀ v ∈ U, ((Star ends R v).filter (fun e => col e = false)).card = 1)

def colVertSgn (vSgn : V → E → ℤ) (ends : E → Sym2 V) (R : Finset E) (col : E → Bool) (v : V) : ℤ :=
  ∑ e ∈ (Star ends R v).filter (fun e => col e = false), vSgn v e

def OrientSum [Fintype E] (vSgn : V → E → ℤ) (ends : E → Sym2 V) (U : Finset V) (R : Finset E) : ℤ :=
  ∑ out ∈ Orient ends U R, ∏ v : {v : V // v ∈ U}, vSgn v.val (out v)

def Col2Sum [Fintype E] (vSgn : V → E → ℤ) (ends : E → Sym2 V) (U : Finset V) (R : Finset E) : ℤ :=
  ∑ col ∈ Col2 ends U R, ∏ v ∈ U, colVertSgn vSgn ends R col v

lemma twoReg_other_edge {ends : E → Sym2 V} {U : Finset V} {R : Finset E}
    (hTR : TwoReg ends U R) {v : V} (hv : v ∈ U) {e : E} (he : e ∈ Star ends R v) :
    ∃! e' : E, e' ∈ Star ends R v ∧ e' ≠ e := by
  have hcard : ((Star ends R v).erase e).card = 1 := by
    rw [Finset.card_erase_of_mem he, hTR.2 v hv]
  obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hcard
  refine ⟨e', ?_, ?_⟩
  · have hm : e' ∈ (Star ends R v).erase e := by rw [he']; simp
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
  · intro x ⟨hx1, hx2⟩
    have hm : x ∈ (Star ends R v).erase e := Finset.mem_erase.mpr ⟨hx2, hx1⟩
    rw [he', Finset.mem_singleton] at hm
    exact hm

lemma star_eq_pair_of_twoReg {ends : E → Sym2 V} {U : Finset V} {R : Finset E}
    (hTR : TwoReg ends U R) {v : V} (hv : v ∈ U) {e1 e2 : E}
    (h1 : e1 ∈ Star ends R v) (h2 : e2 ∈ Star ends R v) (hne : e1 ≠ e2) :
    Star ends R v = {e1, e2} := by
  apply Finset.Subset.antisymm
  · intro x hx
    by_cases hx1 : x = e1
    · simp [hx1]
    · have huniq := twoReg_other_edge hTR hv h1
      have : x = e2 := (huniq.unique ⟨hx, hx1⟩ ⟨h2, hne.symm⟩)
      simp [this]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h1
    · rw [Finset.mem_singleton.mp hx']; exact h2

lemma twoReg_extract_cycle {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {U : Finset V} {R : Finset E} (hTR : TwoReg ends U R) (hUne : U.Nonempty) :
    ∃ (L : ℕ) (vc : ℕ → V) (ec : ℕ → E),
      2 ≤ L ∧
      (∀ i, vc (i + L) = vc i) ∧ (∀ i, ec (i + L) = ec i) ∧
      (∀ i < L, vc i ∈ U ∧ ec i ∈ Star ends R (vc i)) ∧
      (∀ i < L, ends (ec i) = s(vc i, vc ((i + 1) % L))) ∧
      (∀ i < L, ec ((i + L - 1) % L) ≠ ec i ∧
        Star ends R (vc i) = {ec ((i + L - 1) % L), ec i}) ∧
      (∀ i < L, ∀ j < L, vc i = vc j → i = j) ∧
      (∀ i < L, ∀ j < L, ec i = ec j → i = j) := by
  let Dart := {p : V × E // p.1 ∈ U ∧ p.2 ∈ Star ends R p.1}
  have hStepEx : ∀ d : Dart, ∃ d' : Dart,
      ends d.val.2 = s(d.val.1, d'.val.1) ∧ d'.val.1 ≠ d.val.1 ∧ d'.val.2 ≠ d.val.2 := by
    intro ⟨⟨v, e⟩, hv, he⟩
    have he' := mem_star_iff.mp he
    obtain ⟨v', hv'ne, hevv'⟩ := sym2_other_endpoint (hLoop e) he'.2
    have hv'U : v' ∈ U := hTR.1 e he'.1 v' (by rw [hevv']; simp)
    have heStar' : e ∈ Star ends R v' := mem_star_iff.mpr ⟨he'.1, by rw [hevv']; simp⟩
    obtain ⟨e', ⟨he'Star, he'ne⟩, _⟩ := twoReg_other_edge hTR hv'U heStar'
    exact ⟨⟨(v', e'), hv'U, he'Star⟩, hevv', hv'ne, he'ne⟩
  let step : Dart → Dart := fun d => (hStepEx d).choose
  have hStepSpec : ∀ d : Dart,
      ends d.val.2 = s(d.val.1, (step d).val.1) ∧
      (step d).val.1 ≠ d.val.1 ∧
      (step d).val.2 ≠ d.val.2 :=
    fun d => (hStepEx d).choose_spec
  have hStepInj : Function.Injective step := by
    intro d1 d2 hEq
    have hs1 := hStepSpec d1
    have hs2 := hStepSpec d2
    set d' := step d1
    have hd2 : step d2 = d' := hEq.symm
    have h1Star : d1.val.2 ∈ Star ends R d'.val.1 := by
      refine mem_star_iff.mpr ⟨(mem_star_iff.mp d1.property.2).1, ?_⟩
      rw [hs1.1]; simp
    have h2Star : d2.val.2 ∈ Star ends R d'.val.1 := by
      refine mem_star_iff.mpr ⟨(mem_star_iff.mp d2.property.2).1, ?_⟩
      rw [hs2.1, hd2]; simp
    have huniq := twoReg_other_edge hTR d'.property.1 d'.property.2
    have heEq : d1.val.2 = d2.val.2 :=
      huniq.unique ⟨h1Star, hs1.2.2.symm⟩ ⟨h2Star, (hd2 ▸ hs2.2.2).symm⟩
    have hvEq : d1.val.1 = d2.val.1 := by
      have ha : ends d1.val.2 = s(d'.val.1, d1.val.1) := hs1.1.trans Sym2.eq_swap
      have hb : ends d1.val.2 = s(d'.val.1, d2.val.1) := heEq ▸ (hs2.1.trans (by rw [hd2]; exact Sym2.eq_swap))
      exact sym2_other_unique ha hb
    exact Subtype.ext (Prod.ext hvEq heEq)
  obtain ⟨v0, hv0U⟩ := hUne
  obtain ⟨e0, he0Star⟩ := Finset.card_pos.mp (by rw [hTR.2 v0 hv0U]; omega : 0 < (Star ends R v0).card)
  let p0 : Dart := ⟨(v0, e0), hv0U, he0Star⟩
  have hPerEx : ∃ k : ℕ, 0 < k ∧ step^[k] p0 = p0 := by
    let Dfin : Finset (V × E) := (U ×ˢ R).filter (fun p => p.1 ∈ ends p.2)
    have hlt : Dfin.card < (Finset.range (Dfin.card + 1)).card := by rw [Finset.card_range]; omega
    have hmaps : ∀ k ∈ Finset.range (Dfin.card + 1), (step^[k] p0).val ∈ Dfin := by
      intro k _
      have hp := (step^[k] p0).property
      have he := mem_star_iff.mp hp.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1, he.1⟩, he.2⟩
    obtain ⟨a, ha, b, hb, hab, heqVal⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    have heq : step^[a] p0 = step^[b] p0 := Subtype.ext heqVal
    clear ha hb hlt hmaps heqVal
    wlog hlt' : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have h1 : step^[a] (step^[b - a] p0) = step^[a] p0 := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt')]
      exact heq.symm
    exact (hStepInj.iterate a) h1
  let L : ℕ := Nat.find hPerEx
  have hLpos : 0 < L := (Nat.find_spec hPerEx).1
  have hLper : step^[L] p0 = p0 := (Nat.find_spec hPerEx).2
  have hLmin : ∀ k : ℕ, 0 < k → k < L → step^[k] p0 ≠ p0 :=
    fun k hk hkl heq => Nat.find_min hPerEx hkl ⟨hk, heq⟩
  have hIterAdd : ∀ i : ℕ, step^[i + L] p0 = step^[i] p0 := by
    intro i
    rw [Function.iterate_add_apply, hLper]
  have hIterMod : ∀ i : ℕ, step^[i % L] p0 = step^[i] p0 := by
    intro i
    have hdiv : ∀ q r : ℕ, step^[r + q * L] p0 = step^[r] p0 := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        have : r + (q + 1) * L = (r + q * L) + L := by ring
        rw [this, hIterAdd, ih]
    have hm := hdiv (i / L) (i % L)
    have hEq : i % L + i / L * L = i := by
      rw [mul_comm, Nat.mod_add_div]
    rw [hEq] at hm
    exact hm.symm
  let vc : ℕ → V := fun i => (step^[i] p0).val.1
  let ec : ℕ → E := fun i => (step^[i] p0).val.2
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have h1 : step p0 = p0 := by simpa [hL1] using hLper
    exact (hStepSpec p0).2.1 (congrArg (fun d => d.val.1) h1)
  have hStepSucc : ∀ i : ℕ, step (step^[i] p0) = step^[i + 1] p0 :=
    fun i => (Function.iterate_succ_apply' step i p0).symm
  have hEnds : ∀ i : ℕ, ends (ec i) = s(vc i, vc ((i + 1) % L)) := by
    intro i
    have hs := (hStepSpec (step^[i] p0)).1
    rw [hStepSucc i, ← hIterMod (i + 1)] at hs
    exact hs
  have hPrevStep : ∀ i < L, step (step^[(i + L - 1) % L] p0) = step^[i] p0 := by
    intro i hi
    rw [hStepSucc, ← hIterMod ((i + L - 1) % L + 1)]
    have hm : ((i + L - 1) % L + 1) % L = i := by
      by_cases hi0 : i = 0
      · subst hi0
        have : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self]
      · have h1 : (i + L - 1) % L = i - 1 := by
          have : i + L - 1 = (i - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
    rw [hm]
  have hStarAt : ∀ i < L, ec ((i + L - 1) % L) ≠ ec i ∧
      Star ends R (vc i) = {ec ((i + L - 1) % L), ec i} := by
    intro i hi
    set j := (i + L - 1) % L
    have hps := hPrevStep i hi
    have hs := hStepSpec (step^[j] p0)
    rw [hps] at hs
    have hne : ec j ≠ ec i := hs.2.2.symm
    have h1 : ec j ∈ Star ends R (vc i) := by
      refine mem_star_iff.mpr ⟨(mem_star_iff.mp (step^[j] p0).property.2).1, ?_⟩
      change vc i ∈ ends (step^[j] p0).val.2
      rw [hs.1]
      exact Sym2.mem_iff.mpr (Or.inr rfl)
    have h2 : ec i ∈ Star ends R (vc i) := (step^[i] p0).property.2
    exact ⟨hne, star_eq_pair_of_twoReg hTR (step^[i] p0).property.1 h1 h2 hne⟩
  have hVcInj : ∀ i < L, ∀ j < L, vc i = vc j → i = j := by
    have hGap : ∀ d : ℕ, 0 < d → d < L → ∀ i j : ℕ, i < L → j < L → j - i = d → i < j → vc i ≠ vc j := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hdpos hdL i j hi hj hdiff hij hvEq
        by_cases hd1 : d = 1
        · have hj1 : j = i + 1 := by omega
          subst hj1
          have hs := (hStepSpec (step^[i] p0)).2.1
          rw [hStepSucc] at hs
          exact hs hvEq.symm
        · have hji2 : 2 ≤ j - i := by omega
          have hStarI := hStarAt i hi
          have hejStar : ec j ∈ Star ends R (vc i) := by
            rw [hvEq]; exact (step^[j] p0).property.2
          rw [hStarI.2, Finset.mem_insert, Finset.mem_singleton] at hejStar
          rcases hejStar with hejPrev | hejSame
          · set j1 := j - 1
            have hj1L : j1 < L := by omega
            have hj1succ : j1 + 1 = j := by omega
            have hps : step (step^[j1] p0) = step^[j] p0 := by
              rw [hStepSucc, hj1succ]
            have hsj1 := hStepSpec (step^[j1] p0)
            rw [hps] at hsj1
            have hej1Star : ec j1 ∈ Star ends R (vc i) := by
              refine mem_star_iff.mpr ⟨(mem_star_iff.mp (step^[j1] p0).property.2).1, ?_⟩
              rw [hvEq]
              change vc j ∈ ends (step^[j1] p0).val.2
              rw [hsj1.1]
              exact Sym2.mem_iff.mpr (Or.inr rfl)
            have hej1ne : ec j1 ≠ ec ((i + L - 1) % L) := by
              rw [← hejPrev]; exact hsj1.2.2.symm
            rw [hStarI.2, Finset.mem_insert, Finset.mem_singleton] at hej1Star
            have hej1Eq : ec j1 = ec i := hej1Star.resolve_left hej1ne
            have hvj1Eq : vc j1 = vc (i + 1) := by
              have hA : ends (ec i) = s(vc i, vc (i + 1)) := by
                have hs := (hStepSpec (step^[i] p0)).1
                rw [hStepSucc] at hs; exact hs
              have hB : ends (ec i) = s(vc i, vc j1) := by
                rw [← hej1Eq, hsj1.1, hvEq]; exact Sym2.eq_swap
              exact (sym2_other_unique hA hB).symm
            by_cases hd2 : d = 2
            · have hsame : j1 = i + 1 := by omega
              rw [hsame] at hej1Eq
              have hs := (hStepSpec (step^[i] p0)).2.2
              rw [hStepSucc] at hs
              exact hs hej1Eq
            · exact ih (d - 2) (by omega) (by omega) (by omega) (i + 1) j1
                (by omega) hj1L (by omega) (by omega) hvj1Eq.symm
          · have hSameDart : step^[j] p0 = step^[i] p0 :=
              Subtype.ext (Prod.ext hvEq.symm hejSame)
            have hPer : step^[j - i] p0 = p0 := by
              apply hStepInj.iterate i
              rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij)]
              exact hSameDart
            exact hLmin (j - i) (by omega) (by omega) hPer
    intro i hi j hj hvEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hGap (j - i) (by omega) (by omega) i j hi hj rfl hlt hvEq
    · exact hGap (i - j) (by omega) (by omega) j i hj hi rfl hgt hvEq.symm
  have hEcInj : ∀ i < L, ∀ j < L, ec i = ec j → i = j := by
    intro i hi j hj heEq
    by_contra hne
    have hE1 := hEnds i
    have hE2 := hEnds j
    rw [heEq] at hE1
    have hEqSym : s(vc i, vc ((i + 1) % L)) = s(vc j, vc ((j + 1) % L)) := hE1.symm.trans hE2
    rcases Sym2.eq_iff.mp hEqSym with ⟨hv1, _⟩ | ⟨hv1, hv2⟩
    · exact hne (hVcInj i hi j hj hv1)
    · have hj1 : i = (j + 1) % L := hVcInj i hi ((j + 1) % L) (Nat.mod_lt _ hLpos) hv1
      have hi1 : (i + 1) % L = j := hVcInj ((i + 1) % L) (Nat.mod_lt _ hLpos) j hj hv2
      have hL2' : L = 2 := by
        by_cases hjm : j + 1 < L
        · rw [Nat.mod_eq_of_lt hjm] at hj1
          subst hj1
          by_cases hjm2 : j + 2 < L
          · have : (j + 1 + 1) % L = j + 2 := Nat.mod_eq_of_lt hjm2
            rw [this] at hi1; omega
          · have : j + 1 + 1 = L := by omega
            rw [this, Nat.mod_self] at hi1; omega
        · have hjL : j + 1 = L := by omega
          rw [hjL, Nat.mod_self] at hj1
          subst hj1
          rw [Nat.mod_eq_of_lt (by omega : 1 < L)] at hi1
          omega
      have hne01 : ec 0 ≠ ec 1 := by
        have hs := (hStepSpec p0).2.2
        exact hs.symm
      have hij01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hij01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne01 heEq
      · exact hne01 heEq.symm
  exact ⟨L, vc, ec, hL2,
    fun i => congrArg (fun d => d.val.1) (hIterAdd i),
    fun i => congrArg (fun d => d.val.2) (hIterAdd i),
    fun i _ => (step^[i] p0).property,
    fun i _ => hEnds i,
    hStarAt, hVcInj, hEcInj⟩

lemma single_cycle_orient_eq_col2 [Fintype E] {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    {vSgn : V → E → ℤ} {U_C : Finset V} {R_C : Finset E} {L : ℕ} {vc : ℕ → V} {ec : ℕ → E}
    (hL2 : 2 ≤ L)
    (hUC : U_C = (Finset.range L).image vc)
    (hRC : R_C = (Finset.range L).image ec)
    (hEnds : ∀ i < L, ends (ec i) = s(vc i, vc ((i + 1) % L)))
    (hStar : ∀ i < L, ec ((i + L - 1) % L) ≠ ec i ∧
      Star ends R_C (vc i) = {ec ((i + L - 1) % L), ec i})
    (hVcInj : ∀ i < L, ∀ j < L, vc i = vc j → i = j)
    (hEcInj : ∀ i < L, ∀ j < L, ec i = ec j → i = j)
    (hAnti : ∀ v ∈ U_C, ∀ e1 ∈ Star ends R_C v, ∀ e2 ∈ Star ends R_C v,
      e1 ≠ e2 → vSgn v e2 = - vSgn v e1) :
    OrientSum vSgn ends U_C R_C = (-1 : ℤ) ^ (L / 2) * Col2Sum vSgn ends U_C R_C ∧
    (¬ Even L → Col2Sum vSgn ends U_C R_C = 0) := by
  have hLpos : 0 < L := by omega
  have hIdxV : ∀ v ∈ U_C, ∃ i < L, vc i = v := by
    intro v hv
    rw [hUC] at hv
    obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hv
    exact ⟨i, Finset.mem_range.mp hi, hiv⟩
  let idxV : V → ℕ := fun v => if hv : v ∈ U_C then (hIdxV v hv).choose else 0
  have hIdxVSpec : ∀ v ∈ U_C, idxV v < L ∧ vc (idxV v) = v := by
    intro v hv
    simp only [idxV, hv, ↓reduceDIte]
    exact (hIdxV v hv).choose_spec
  have hIdxV_vc : ∀ i < L, idxV (vc i) = i := by
    intro i hi
    have hmem : vc i ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hi)
    have hsp := hIdxVSpec (vc i) hmem
    exact hVcInj _ hsp.1 i hi hsp.2
  have hIdxE : ∀ e ∈ R_C, ∃ i < L, ec i = e := by
    intro e he
    rw [hRC] at he
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp he
    exact ⟨i, Finset.mem_range.mp hi, hie⟩
  let idxE : E → ℕ := fun e => if he : e ∈ R_C then (hIdxE e he).choose else 0
  have hIdxESpec : ∀ e ∈ R_C, idxE e < L ∧ ec (idxE e) = e := by
    intro e he
    simp only [idxE, he, ↓reduceDIte]
    exact (hIdxE e he).choose_spec
  have hIdxE_ec : ∀ i < L, idxE (ec i) = i := by
    intro i hi
    have hmem : ec i ∈ R_C := by rw [hRC]; exact Finset.mem_image_of_mem ec (Finset.mem_range.mpr hi)
    have hsp := hIdxESpec (ec i) hmem
    exact hEcInj _ hsp.1 i hi hsp.2
  have hPrevLt : ∀ i < L, (i + L - 1) % L < L := fun _ _ => Nat.mod_lt _ hLpos
  have hPrevSucc : ∀ i < L, ((i + L - 1) % L + 1) % L = i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L), Nat.sub_add_cancel (by omega), Nat.mod_self]
    · have : (i + L - 1) % L = i - 1 := by
        have h1 : i + L - 1 = (i - 1) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hSuccPrev : ∀ i < L, ((i + 1) % L + L - 1) % L = i := by
    intro i hi
    by_cases h1 : i + 1 < L
    · rw [Nat.mod_eq_of_lt h1]
      have : i + 1 + L - 1 = i + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hiL : i + 1 = L := by omega
      rw [hiL, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      omega
  -- Orientations of the cycle
  let outFwd : {v : V // v ∈ U_C} → E := fun v => ec (idxV v.val)
  let outBwd : {v : V // v ∈ U_C} → E := fun v => ec ((idxV v.val + L - 1) % L)
  have hFwdMem : outFwd ∈ Orient ends U_C R_C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro ⟨v, hv⟩
      have hsp := hIdxVSpec v hv
      have hst := (hStar (idxV v) hsp.1).2
      rw [hsp.2] at hst
      simp only [outFwd, hst, Finset.mem_insert, Finset.mem_singleton, or_true]
    · intro e heR ⟨u, hu⟩ ⟨w, hw⟩ heuw
      obtain ⟨i, hi, rfl⟩ := hIdxE e heR
      have huSp := hIdxVSpec u hu
      have hwSp := hIdxVSpec w hw
      have hEqS : s(vc i, vc ((i + 1) % L)) = s(u, w) := (hEnds i hi).symm.trans heuw
      have hiu : idxV (vc i) = i := hIdxV_vc i hi
      have hi1 : idxV (vc ((i + 1) % L)) = (i + 1) % L := hIdxV_vc _ (Nat.mod_lt _ hLpos)
      have hneMod : i ≠ (i + 1) % L := by
        intro h
        have hvcEq : vc i = vc ((i + 1) % L) := congrArg vc h
        have hdiag : (ends (ec i)).IsDiag := by rw [hEnds i hi, hvcEq]; simp
        exact hLoop (ec i) hdiag
      rcases Sym2.eq_iff.mp hEqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [outFwd, hiu, hi1]
        exact ⟨fun _ h => hneMod (hEcInj _ (Nat.mod_lt _ hLpos) i hi h).symm, fun _ => trivial⟩
      · simp only [outFwd, hiu, hi1]
        exact ⟨fun h => absurd (hEcInj _ (Nat.mod_lt _ hLpos) i hi h).symm hneMod, fun h => absurd rfl h⟩
  have hBwdMem : outBwd ∈ Orient ends U_C R_C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro ⟨v, hv⟩
      have hsp := hIdxVSpec v hv
      have hst := (hStar (idxV v) hsp.1).2
      rw [hsp.2] at hst
      simp only [outBwd, hst, Finset.mem_insert, Finset.mem_singleton, true_or]
    · intro e heR ⟨u, hu⟩ ⟨w, hw⟩ heuw
      obtain ⟨i, hi, rfl⟩ := hIdxE e heR
      have hEqS : s(vc i, vc ((i + 1) % L)) = s(u, w) := (hEnds i hi).symm.trans heuw
      have hiu : idxV (vc i) = i := hIdxV_vc i hi
      have hi1 : idxV (vc ((i + 1) % L)) = (i + 1) % L := hIdxV_vc _ (Nat.mod_lt _ hLpos)
      have hnePrev : (i + L - 1) % L ≠ i := by
        intro h
        exact (hStar i hi).1 (congrArg ec h)
      rcases Sym2.eq_iff.mp hEqS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [outBwd, hiu, hi1, hSuccPrev i hi]
        exact ⟨fun h => absurd (hEcInj _ (hPrevLt i hi) i hi h) hnePrev, fun h => absurd rfl h⟩
      · simp only [outBwd, hiu, hi1, hSuccPrev i hi]
        exact ⟨fun _ h => hnePrev (hEcInj _ (hPrevLt i hi) i hi h), fun _ => trivial⟩
  have hOrientEq : Orient ends U_C R_C = {outFwd, outBwd} := by
    ext out
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hout
      have hout' := (Finset.mem_filter.mp hout).2
      have hv0 : vc 0 ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hLpos)
      have h0star := hout'.1 ⟨vc 0, hv0⟩
      rw [(hStar 0 hLpos).2, Finset.mem_insert, Finset.mem_singleton] at h0star
      rcases h0star with h0bwd | h0fwd
      · right
        have hStepBwd : ∀ i < L, ∀ (hiU : vc i ∈ U_C), out ⟨vc i, hiU⟩ = ec ((i + L - 1) % L) := by
          intro i hi
          induction i with
          | zero => intro hiU; exact h0bwd
          | succ i ih =>
            intro hiU
            have hiL : i < L := by omega
            have hiU' : vc i ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hiL)
            have hprev := ih hiL hiU'
            have hecR : ec i ∈ R_C := by rw [hRC]; exact Finset.mem_image_of_mem ec (Finset.mem_range.mpr hiL)
            have hEndsI : ends (ec i) = s(vc i, vc (i + 1)) := by
              rw [hEnds i hiL, Nat.mod_eq_of_lt hi]
            have hneI : out ⟨vc i, hiU'⟩ ≠ ec i := by
              rw [hprev]; exact (hStar i hiL).1
            have hAtNext : out ⟨vc (i + 1), hiU⟩ = ec i :=
              (hout'.2 (ec i) hecR ⟨vc (i + 1), hiU⟩ ⟨vc i, hiU'⟩ (hEndsI.trans Sym2.eq_swap)).mpr hneI
            have hmod : (i + 1 + L - 1) % L = i := by
              have : i + 1 + L - 1 = i + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
            rw [hmod]; exact hAtNext
        funext ⟨v, hv⟩
        have hsp := hIdxVSpec v hv
        have := hStepBwd (idxV v) hsp.1 (hsp.2.symm ▸ hv)
        simpa [outBwd, hsp.2] using this
      · left
        have hStepFwd : ∀ i < L, ∀ (hiU : vc i ∈ U_C), out ⟨vc i, hiU⟩ = ec i := by
          intro i hi
          induction i with
          | zero => intro hiU; exact h0fwd
          | succ i ih =>
            intro hiU
            have hiL : i < L := by omega
            have hiU' : vc i ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hiL)
            have hprev := ih hiL hiU'
            have hecR : ec i ∈ R_C := by rw [hRC]; exact Finset.mem_image_of_mem ec (Finset.mem_range.mpr hiL)
            have hEndsI : ends (ec i) = s(vc i, vc (i + 1)) := by
              rw [hEnds i hiL, Nat.mod_eq_of_lt hi]
            have hNotI : out ⟨vc (i + 1), hiU⟩ ≠ ec i :=
              (hout'.2 (ec i) hecR ⟨vc i, hiU'⟩ ⟨vc (i + 1), hiU⟩ hEndsI).mp hprev
            have hst := hout'.1 ⟨vc (i + 1), hiU⟩
            rw [(hStar (i + 1) hi).2, Finset.mem_insert, Finset.mem_singleton] at hst
            have hmod : (i + 1 + L - 1) % L = i := by
              have : i + 1 + L - 1 = i + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
            rw [hmod] at hst
            exact hst.resolve_left hNotI
        funext ⟨v, hv⟩
        have hsp := hIdxVSpec v hv
        have := hStepFwd (idxV v) hsp.1 (hsp.2.symm ▸ hv)
        simpa [outFwd, hsp.2] using this
    · rintro (rfl | rfl)
      · exact hFwdMem
      · exact hBwdMem
  have hFwdNeBwd : outFwd ≠ outBwd := by
    intro h
    have hv0 : vc 0 ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hLpos)
    have h0 := congrFun h ⟨vc 0, hv0⟩
    simp only [outFwd, outBwd, hIdxV_vc 0 hLpos] at h0
    exact (hStar 0 hLpos).1 h0.symm
  have hCardUC : U_C.card = L := by
    rw [hUC, Finset.card_image_of_injOn (fun i hi j hj hij =>
      hVcInj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij), Finset.card_range]
  have hBwdProd :
      (∏ v : {v : V // v ∈ U_C}, vSgn v.val (outBwd v)) =
      (-1 : ℤ) ^ L * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v) := by
    have hPt : ∀ v : {v : V // v ∈ U_C},
        vSgn v.val (outBwd v) = (-1 : ℤ) * vSgn v.val (outFwd v) := by
      intro ⟨v, hv⟩
      have hsp := hIdxVSpec v hv
      have hst := hStar (idxV v) hsp.1
      have hst' : Star ends R_C v = {ec ((idxV v + L - 1) % L), ec (idxV v)} := by
        simpa only [hsp.2] using hst.2
      have h1 : outFwd ⟨v, hv⟩ ∈ Star ends R_C v := by
        rw [hst']; simp [outFwd]
      have h2 : outBwd ⟨v, hv⟩ ∈ Star ends R_C v := by
        rw [hst']; simp [outBwd]
      have hne : outFwd ⟨v, hv⟩ ≠ outBwd ⟨v, hv⟩ := hst.1.symm
      rw [hAnti v hv _ h1 _ h2 hne]
      ring
    calc (∏ v : {v : V // v ∈ U_C}, vSgn v.val (outBwd v))
        = ∏ v : {v : V // v ∈ U_C}, ((-1 : ℤ) * vSgn v.val (outFwd v)) :=
            Finset.prod_congr rfl (fun v _ => hPt v)
      _ = (∏ _v : {v : V // v ∈ U_C}, (-1 : ℤ)) * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℤ) ^ L * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hCardUC]
  have hOrientSum :
      OrientSum vSgn ends U_C R_C =
      (1 + (-1 : ℤ) ^ L) * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v) := by
    unfold OrientSum
    rw [hOrientEq, Finset.sum_pair hFwdNeBwd, hBwdProd]
    ring
  -- 2-colourings of the cycle
  have hColAlt : ∀ col ∈ Col2 ends U_C R_C, ∀ i < L,
      col (ec i) = if i % 2 = 0 then col (ec 0) else !(col (ec 0)) := by
    intro col hcol i hi
    have hcol' := (Finset.mem_filter.mp hcol).2
    induction i with
    | zero => simp
    | succ i ih =>
      have hiL : i < L := by omega
      have hih := ih hiL
      have hvNext : vc (i + 1) ∈ U_C := by
        rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hi)
      have hcard1 := hcol'.2 (vc (i + 1)) hvNext
      have hst := hStar (i + 1) hi
      have hmod : (i + 1 + L - 1) % L = i := by
        have : i + 1 + L - 1 = i + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
      rw [hmod] at hst
      rw [hst.2] at hcard1
      have hne : ec i ≠ ec (i + 1) := hst.1
      have hDiff : col (ec (i + 1)) = !(col (ec i)) := by
        cases hci : col (ec i) <;> cases hcn : col (ec (i + 1))
        · exfalso
          have hf : ({ec i, ec (i + 1)} : Finset E).filter (fun e => col e = false) = {ec i, ec (i + 1)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hci⟩
              · exact ⟨Or.inr rfl, hcn⟩
          rw [hf, Finset.card_pair hne] at hcard1; omega
        · rfl
        · rfl
        · exfalso
          have hf : ({ec i, ec (i + 1)} : Finset E).filter (fun e => col e = false) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hx⟩
            · rw [hci] at hx; cases hx
            · rw [hcn] at hx; cases hx
          rw [hf, Finset.card_empty] at hcard1; omega
      rw [hDiff, hih]
      by_cases hp : i % 2 = 0
      · have hp' : (i + 1) % 2 ≠ 0 := by omega
        simp [hp, hp']
      · have hp' : (i + 1) % 2 = 0 := by omega
        simp [hp, hp']
  by_cases hEvenL : Even L
  · obtain ⟨r, hr⟩ := hEvenL
    have hL2r : L = 2 * r := by omega
    let col0 : E → Bool := fun e => if e ∈ R_C then decide (idxE e % 2 = 1) else false
    let col1 : E → Bool := fun e => if e ∈ R_C then decide (idxE e % 2 = 0) else false
    have hCol0ec : ∀ i < L, col0 (ec i) = decide (i % 2 = 1) := by
      intro i hi
      have hmem : ec i ∈ R_C := by rw [hRC]; exact Finset.mem_image_of_mem ec (Finset.mem_range.mpr hi)
      simp [col0, hmem, hIdxE_ec i hi]
    have hCol1ec : ∀ i < L, col1 (ec i) = decide (i % 2 = 0) := by
      intro i hi
      have hmem : ec i ∈ R_C := by rw [hRC]; exact Finset.mem_image_of_mem ec (Finset.mem_range.mpr hi)
      simp [col1, hmem, hIdxE_ec i hi]
    have hPrevPar : ∀ i < L, ((i + L - 1) % L) % 2 ≠ i % 2 := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
        omega
      · have : (i + L - 1) % L = i - 1 := by
          have h1 : i + L - 1 = (i - 1) + L := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
    have hCol0Mem : col0 ∈ Col2 ends U_C R_C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro e he; simp [col0, he]
      · intro v hv
        have hsp := hIdxVSpec v hv
        set i := idxV v
        have hst := hStar i hsp.1
        rw [← hsp.2, hst.2]
        have hp1 := hCol0ec i hsp.1
        have hp2 := hCol0ec ((i + L - 1) % L) (hPrevLt i hsp.1)
        have hpar := hPrevPar i hsp.1
        by_cases hi0 : i % 2 = 0
        · have hprev1 : ((i + L - 1) % L) % 2 = 1 := by omega
          have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec i} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rw [hp2] at hx; simp [hprev1] at hx
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, by rw [hp1]; simp [hi0]⟩
          rw [hf, Finset.card_singleton]
        · have hi1 : i % 2 = 1 := by omega
          have hprev0 : ((i + L - 1) % L) % 2 = 0 := by omega
          have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec ((i + L - 1) % L)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rw [hp1] at hx; simp [hi1] at hx
            · rintro rfl; exact ⟨Or.inl rfl, by rw [hp2]; simp [hprev0]⟩
          rw [hf, Finset.card_singleton]
    have hCol1Mem : col1 ∈ Col2 ends U_C R_C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro e he; simp [col1, he]
      · intro v hv
        have hsp := hIdxVSpec v hv
        set i := idxV v
        have hst := hStar i hsp.1
        rw [← hsp.2, hst.2]
        have hp1 := hCol1ec i hsp.1
        have hp2 := hCol1ec ((i + L - 1) % L) (hPrevLt i hsp.1)
        have hpar := hPrevPar i hsp.1
        by_cases hi0 : i % 2 = 0
        · have hprev1 : ((i + L - 1) % L) % 2 = 1 := by omega
          have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col1 e = false) = {ec ((i + L - 1) % L)} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rw [hp1] at hx; simp [hi0] at hx
            · rintro rfl; exact ⟨Or.inl rfl, by rw [hp2]; simp [hprev1]⟩
          rw [hf, Finset.card_singleton]
        · have hi1 : i % 2 = 1 := by omega
          have hprev0 : ((i + L - 1) % L) % 2 = 0 := by omega
          have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col1 e = false) = {ec i} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rw [hp2] at hx; simp [hprev0] at hx
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, by rw [hp1]; simp [hi1]⟩
          rw [hf, Finset.card_singleton]
    have hColEq : Col2 ends U_C R_C = {col0, col1} := by
      ext col
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hcol
        have hcol' := (Finset.mem_filter.mp hcol).2
        cases h0 : col (ec 0)
        · left
          funext e
          by_cases he : e ∈ R_C
          · obtain ⟨i, hi, rfl⟩ := hIdxE e he
            rw [hColAlt col hcol i hi, h0, hCol0ec i hi]
            by_cases hp : i % 2 = 0
            · simp [hp]
            · have : i % 2 = 1 := by omega
              simp [this]
          · simp [col0, he, hcol'.1 e he]
        · right
          funext e
          by_cases he : e ∈ R_C
          · obtain ⟨i, hi, rfl⟩ := hIdxE e he
            rw [hColAlt col hcol i hi, h0, hCol1ec i hi]
            by_cases hp : i % 2 = 0
            · simp [hp]
            · simp [hp]
          · simp [col1, he, hcol'.1 e he]
      · rintro (rfl | rfl)
        · exact hCol0Mem
        · exact hCol1Mem
    have hCol0Ne1 : col0 ≠ col1 := by
      intro h
      have h0 := congrFun h (ec 0)
      rw [hCol0ec 0 hLpos, hCol1ec 0 hLpos] at h0
      simp at h0
    have hCol0Vert : ∀ i < L,
        colVertSgn vSgn ends R_C col0 (vc i) =
        (if i % 2 = 1 then (-1 : ℤ) else 1) * vSgn (vc i) (ec i) := by
      intro i hi
      unfold colVertSgn
      have hst := hStar i hi
      rw [hst.2]
      have hp1 := hCol0ec i hi
      have hp2 := hCol0ec ((i + L - 1) % L) (hPrevLt i hi)
      have hpar := hPrevPar i hi
      by_cases hi1 : i % 2 = 1
      · have hprev0 : ((i + L - 1) % L) % 2 = 0 := by omega
        have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec ((i + L - 1) % L)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · rw [hp1] at hx; simp [hi1] at hx
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hp2]; simp [hprev0]⟩
        rw [hf, Finset.sum_singleton]
        have hvMem : vc i ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hi)
        have he1 : ec i ∈ Star ends R_C (vc i) := by rw [hst.2]; simp
        have he2 : ec ((i + L - 1) % L) ∈ Star ends R_C (vc i) := by rw [hst.2]; simp
        rw [hAnti (vc i) hvMem _ he1 _ he2 hst.1.symm]
        simp [hi1]
      · have hi0 : i % 2 = 0 := by omega
        have hprev1 : ((i + L - 1) % L) % 2 = 1 := by omega
        have hf : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rw [hp2] at hx; simp [hprev1] at hx
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hp1]; simp [hi0]⟩
        rw [hf, Finset.sum_singleton]
        simp [hi1]
    have hCol1Vert : ∀ v ∈ U_C, colVertSgn vSgn ends R_C col1 v = - colVertSgn vSgn ends R_C col0 v := by
      intro v hv
      have hsp := hIdxVSpec v hv
      set i := idxV v
      have hst := hStar i hsp.1
      rw [← hsp.2]
      unfold colVertSgn
      rw [hst.2]
      have hp01 := hCol0ec i hsp.1
      have hp02 := hCol0ec ((i + L - 1) % L) (hPrevLt i hsp.1)
      have hp11 := hCol1ec i hsp.1
      have hp12 := hCol1ec ((i + L - 1) % L) (hPrevLt i hsp.1)
      have hpar := hPrevPar i hsp.1
      have he1 : ec i ∈ Star ends R_C (vc i) := by rw [hst.2]; simp
      have he2 : ec ((i + L - 1) % L) ∈ Star ends R_C (vc i) := by rw [hst.2]; simp
      have hvMem : vc i ∈ U_C := hsp.2.symm ▸ hv
      by_cases hi1 : i % 2 = 1
      · have hprev0 : ((i + L - 1) % L) % 2 = 0 := by omega
        have hf0 : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec ((i + L - 1) % L)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · rw [hp01] at hx; simp [hi1] at hx
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hp02]; simp [hprev0]⟩
        have hf1 : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col1 e = false) = {ec i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rw [hp12] at hx; simp [hprev0] at hx
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hp11]; simp [hi1]⟩
        rw [hf0, hf1, Finset.sum_singleton, Finset.sum_singleton]
        exact hAnti (vc i) hvMem _ he2 _ he1 hst.1
      · have hi0 : i % 2 = 0 := by omega
        have hprev1 : ((i + L - 1) % L) % 2 = 1 := by omega
        have hf0 : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col0 e = false) = {ec i} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rw [hp02] at hx; simp [hprev1] at hx
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rw [hp01]; simp [hi0]⟩
        have hf1 : ({ec ((i + L - 1) % L), ec i} : Finset E).filter (fun e => col1 e = false) = {ec ((i + L - 1) % L)} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩
            · rfl
            · rw [hp11] at hx; simp [hi0] at hx
          · rintro rfl; exact ⟨Or.inl rfl, by rw [hp12]; simp [hprev1]⟩
        rw [hf0, hf1, Finset.sum_singleton, Finset.sum_singleton]
        exact hAnti (vc i) hvMem _ he1 _ he2 hst.1.symm
    have hProdCol0 :
        (∏ v ∈ U_C, colVertSgn vSgn ends R_C col0 v) =
        (-1 : ℤ) ^ r * (∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)) := by
      have hInjRange : Set.InjOn vc (Finset.range L : Set ℕ) :=
        fun i hi j hj hij => hVcInj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
      have hLHS : (∏ v ∈ U_C, colVertSgn vSgn ends R_C col0 v) =
          ∏ i ∈ Finset.range L, colVertSgn vSgn ends R_C col0 (vc i) := by
        rw [hUC, Finset.prod_image hInjRange]
      have hRHS : (∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)) =
          ∏ i ∈ Finset.range L, vSgn (vc i) (ec i) := by
        calc (∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v))
            = ∏ v ∈ U_C, vSgn v (ec (idxV v)) := by
                rw [← Finset.prod_coe_sort U_C (fun v => vSgn v (ec (idxV v)))]
          _ = ∏ i ∈ Finset.range L, vSgn (vc i) (ec (idxV (vc i))) := by
                rw [hUC, Finset.prod_image hInjRange]
          _ = ∏ i ∈ Finset.range L, vSgn (vc i) (ec i) :=
                Finset.prod_congr rfl (fun i hi => by rw [hIdxV_vc i (Finset.mem_range.mp hi)])
      rw [hLHS, hRHS]
      calc (∏ i ∈ Finset.range L, colVertSgn vSgn ends R_C col0 (vc i))
          = ∏ i ∈ Finset.range L, ((if i % 2 = 1 then (-1 : ℤ) else 1) * vSgn (vc i) (ec i)) :=
              Finset.prod_congr rfl (fun i hi => hCol0Vert i (Finset.mem_range.mp hi))
        _ = (∏ i ∈ Finset.range L, if i % 2 = 1 then (-1 : ℤ) else 1) *
              ∏ i ∈ Finset.range L, vSgn (vc i) (ec i) := Finset.prod_mul_distrib
        _ = (-1 : ℤ) ^ r * ∏ i ∈ Finset.range L, vSgn (vc i) (ec i) := by
              rw [hL2r, prod_odd_neg_one_range r]
    have hProdCol1 :
        (∏ v ∈ U_C, colVertSgn vSgn ends R_C col1 v) =
        ∏ v ∈ U_C, colVertSgn vSgn ends R_C col0 v := by
      have h1 : (∏ v ∈ U_C, colVertSgn vSgn ends R_C col1 v) =
          ∏ v ∈ U_C, ((-1 : ℤ) * colVertSgn vSgn ends R_C col0 v) :=
        Finset.prod_congr rfl (fun v hv => by rw [hCol1Vert v hv]; ring)
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, hCardUC, hL2r, pow_mul]
      simp
    have hCol2Sum :
        Col2Sum vSgn ends U_C R_C =
        2 * ((-1 : ℤ) ^ r * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)) := by
      unfold Col2Sum
      rw [hColEq, Finset.sum_pair hCol0Ne1, hProdCol1, hProdCol0]
      ring
    refine ⟨?_, fun h => absurd ⟨r, hr⟩ h⟩
    rw [hOrientSum, hCol2Sum, hL2r]
    have hDiv : (2 * r) / 2 = r := by omega
    have hEvenPow : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; simp
    have hSq : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by rw [← pow_add, ← two_mul, hEvenPow]
    rw [hDiv, hEvenPow]
    calc (1 + 1) * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)
        = 2 * (1 * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)) := by ring
      _ = 2 * (((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v)) := by rw [hSq]
      _ = (-1 : ℤ) ^ r * (2 * ((-1 : ℤ) ^ r * ∏ v : {v : V // v ∈ U_C}, vSgn v.val (outFwd v))) := by ring
  · have hOddL : L % 2 = 1 := by
      by_contra h
      exact hEvenL ⟨L / 2, by omega⟩
    have hColEmpty : Col2 ends U_C R_C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro col hcol
      have hcol' := (Finset.mem_filter.mp hcol).2
      have hLast := hColAlt col hcol (L - 1) (by omega)
      have hLm1Even : (L - 1) % 2 = 0 := by omega
      simp only [hLm1Even, ↓reduceIte] at hLast
      have hv0 : vc 0 ∈ U_C := by rw [hUC]; exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hLpos)
      have hcard1 := hcol'.2 (vc 0) hv0
      have hst := hStar 0 hLpos
      have hmod0 : (0 + L - 1) % L = L - 1 := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod0] at hst
      rw [hst.2] at hcard1
      cases h0 : col (ec 0)
      · have hL0 : col (ec (L - 1)) = false := by rw [hLast, h0]
        have hf : ({ec (L - 1), ec 0} : Finset E).filter (fun e => col e = false) = {ec (L - 1), ec 0} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hL0⟩
            · exact ⟨Or.inr rfl, h0⟩
        rw [hf, Finset.card_pair hst.1] at hcard1; omega
      · have hL1 : col (ec (L - 1)) = true := by rw [hLast, h0]
        have hf : ({ec (L - 1), ec 0} : Finset E).filter (fun e => col e = false) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hx⟩
          · rw [hL1] at hx; cases hx
          · rw [h0] at hx; cases hx
        rw [hf, Finset.card_empty] at hcard1; omega
    have hPowOdd : (-1 : ℤ) ^ L = -1 := by
      have : L = 2 * (L / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; simp
    have hC0 : Col2Sum vSgn ends U_C R_C = 0 := by
      unfold Col2Sum; rw [hColEmpty, Finset.sum_empty]
    refine ⟨?_, fun _ => hC0⟩
    rw [hOrientSum, hC0, hPowOdd]
    ring

lemma twoReg_split_sums [Fintype E] {ends : E → Sym2 V} {vSgn : V → E → ℤ}
    {U U1 U2 : Finset V} {R R1 R2 : Finset E}
    (hUdisj : Disjoint U1 U2) (hUunion : U1 ∪ U2 = U)
    (hRdisj : Disjoint R1 R2) (hRunion : R1 ∪ R2 = R)
    (hClosed1 : ∀ e ∈ R1, ∀ v ∈ ends e, v ∈ U1)
    (hClosed2 : ∀ e ∈ R2, ∀ v ∈ ends e, v ∈ U2) :
    OrientSum vSgn ends U R = OrientSum vSgn ends U1 R1 * OrientSum vSgn ends U2 R2 ∧
    Col2Sum vSgn ends U R = Col2Sum vSgn ends U1 R1 * Col2Sum vSgn ends U2 R2 := by
  have hStar1 : ∀ v ∈ U1, Star ends R v = Star ends R1 v := by
    intro v hv1
    ext e
    simp only [mem_star_iff, ← hRunion, Finset.mem_union]
    constructor
    · rintro ⟨he1 | he2, hve⟩
      · exact ⟨he1, hve⟩
      · exact absurd (hClosed2 e he2 v hve) (Finset.disjoint_left.mp hUdisj hv1)
    · rintro ⟨he1, hve⟩; exact ⟨Or.inl he1, hve⟩
  have hStar2 : ∀ v ∈ U2, Star ends R v = Star ends R2 v := by
    intro v hv2
    ext e
    simp only [mem_star_iff, ← hRunion, Finset.mem_union]
    constructor
    · rintro ⟨he1 | he2, hve⟩
      · exact absurd (hClosed1 e he1 v hve) (Finset.disjoint_right.mp hUdisj hv2)
      · exact ⟨he2, hve⟩
    · rintro ⟨he2, hve⟩; exact ⟨Or.inr he2, hve⟩
  -- Part A: OrientSum factorization
  let joinO : ({v : V // v ∈ U1} → E) × ({v : V // v ∈ U2} → E) → ({v : V // v ∈ U} → E) :=
    fun p v =>
      if h1 : v.val ∈ U1 then p.1 ⟨v.val, h1⟩
      else p.2 ⟨v.val, by
        have hmem : v.val ∈ U1 ∪ U2 := hUunion ▸ v.property
        exact (Finset.mem_union.mp hmem).resolve_left h1⟩
  have hJoinOBij :
      Finset.image joinO (Orient ends U1 R1 ×ˢ Orient ends U2 R2) = Orient ends U R := by
    ext out
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨o1, o2, ⟨ho1, ho2⟩, rfl⟩
      have ho1' := (Finset.mem_filter.mp ho1).2
      have ho2' := (Finset.mem_filter.mp ho2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro ⟨v, hv⟩
        by_cases h1 : v ∈ U1
        · simp only [joinO, h1, ↓reduceDIte, hStar1 v h1]
          exact ho1'.1 ⟨v, h1⟩
        · have h2 : v ∈ U2 := (Finset.mem_union.mp (hUunion ▸ hv)).resolve_left h1
          simp only [joinO, h1, ↓reduceDIte, hStar2 v h2]
          exact ho2'.1 ⟨v, h2⟩
      · intro e heR ⟨u, hu⟩ ⟨w, hw⟩ heuw
        rcases Finset.mem_union.mp (hRunion ▸ heR) with he1 | he2
        · have hu1 : u ∈ U1 := hClosed1 e he1 u (by rw [heuw]; simp)
          have hw1 : w ∈ U1 := hClosed1 e he1 w (by rw [heuw]; simp)
          simp only [joinO, hu1, hw1, ↓reduceDIte]
          exact ho1'.2 e he1 ⟨u, hu1⟩ ⟨w, hw1⟩ heuw
        · have hu2 : u ∈ U2 := hClosed2 e he2 u (by rw [heuw]; simp)
          have hw2 : w ∈ U2 := hClosed2 e he2 w (by rw [heuw]; simp)
          have hu1 : u ∉ U1 := Finset.disjoint_right.mp hUdisj hu2
          have hw1 : w ∉ U1 := Finset.disjoint_right.mp hUdisj hw2
          simp only [joinO, hu1, hw1, ↓reduceDIte]
          exact ho2'.2 e he2 ⟨u, hu2⟩ ⟨w, hw2⟩ heuw
    · intro hout
      have hout' := (Finset.mem_filter.mp hout).2
      let o1 : {v : V // v ∈ U1} → E := fun v => out ⟨v.val, hUunion ▸ Finset.mem_union_left _ v.property⟩
      let o2 : {v : V // v ∈ U2} → E := fun v => out ⟨v.val, hUunion ▸ Finset.mem_union_right _ v.property⟩
      have ho1 : o1 ∈ Orient ends U1 R1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro ⟨v, hv1⟩
          rw [← hStar1 v hv1]
          exact hout'.1 ⟨v, hUunion ▸ Finset.mem_union_left _ hv1⟩
        · intro e he1 ⟨u, hu1⟩ ⟨w, hw1⟩ heuw
          exact hout'.2 e (hRunion ▸ Finset.mem_union_left _ he1)
            ⟨u, hUunion ▸ Finset.mem_union_left _ hu1⟩ ⟨w, hUunion ▸ Finset.mem_union_left _ hw1⟩ heuw
      have ho2 : o2 ∈ Orient ends U2 R2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro ⟨v, hv2⟩
          rw [← hStar2 v hv2]
          exact hout'.1 ⟨v, hUunion ▸ Finset.mem_union_right _ hv2⟩
        · intro e he2 ⟨u, hu2⟩ ⟨w, hw2⟩ heuw
          exact hout'.2 e (hRunion ▸ Finset.mem_union_right _ he2)
            ⟨u, hUunion ▸ Finset.mem_union_right _ hu2⟩ ⟨w, hUunion ▸ Finset.mem_union_right _ hw2⟩ heuw
      refine ⟨o1, o2, ⟨ho1, ho2⟩, ?_⟩
      funext ⟨v, hv⟩
      by_cases h1 : v ∈ U1 <;> simp [joinO, o1, o2, h1]
  have hJoinOInj : Set.InjOn joinO ((Orient ends U1 R1 ×ˢ Orient ends U2 R2 : Finset _) : Set _) := by
    rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ hEq
    apply Prod.ext
    · funext ⟨v, hv1⟩
      have h := congrFun hEq ⟨v, hUunion ▸ Finset.mem_union_left _ hv1⟩
      simpa [joinO, hv1] using h
    · funext ⟨v, hv2⟩
      have hv1 : v ∉ U1 := Finset.disjoint_right.mp hUdisj hv2
      have h := congrFun hEq ⟨v, hUunion ▸ Finset.mem_union_right _ hv2⟩
      simpa [joinO, hv1] using h
  have hOrientFac : OrientSum vSgn ends U R = OrientSum vSgn ends U1 R1 * OrientSum vSgn ends U2 R2 := by
    unfold OrientSum
    rw [← hJoinOBij, Finset.sum_image hJoinOInj, Finset.sum_product]
    have hProdSplit : ∀ (o1 : {v : V // v ∈ U1} → E) (o2 : {v : V // v ∈ U2} → E),
        (∏ v : {v : V // v ∈ U}, vSgn v.val (joinO (o1, o2) v)) =
        (∏ v : {v : V // v ∈ U1}, vSgn v.val (o1 v)) *
        (∏ v : {v : V // v ∈ U2}, vSgn v.val (o2 v)) := by
      intro o1 o2
      let fU : V → ℤ := fun v =>
        if h1 : v ∈ U1 then vSgn v (o1 ⟨v, h1⟩)
        else if h2 : v ∈ U2 then vSgn v (o2 ⟨v, h2⟩)
        else 1
      have hL : (∏ v : {v : V // v ∈ U}, vSgn v.val (joinO (o1, o2) v)) = ∏ v ∈ U, fU v := by
        rw [← Finset.prod_coe_sort U fU]
        apply Finset.prod_congr rfl
        intro ⟨v, hv⟩ _
        by_cases h1 : v ∈ U1
        · simp [joinO, fU, h1]
        · have h2 : v ∈ U2 := (Finset.mem_union.mp (hUunion ▸ hv)).resolve_left h1
          simp [joinO, fU, h1, h2]
      have hR1 : (∏ v : {v : V // v ∈ U1}, vSgn v.val (o1 v)) = ∏ v ∈ U1, fU v := by
        rw [← Finset.prod_coe_sort U1 fU]
        apply Finset.prod_congr rfl
        intro ⟨v, hv1⟩ _; simp [fU, hv1]
      have hR2 : (∏ v : {v : V // v ∈ U2}, vSgn v.val (o2 v)) = ∏ v ∈ U2, fU v := by
        rw [← Finset.prod_coe_sort U2 fU]
        apply Finset.prod_congr rfl
        intro ⟨v, hv2⟩ _
        have hv1 : v ∉ U1 := Finset.disjoint_right.mp hUdisj hv2
        simp [fU, hv1, hv2]
      rw [hL, hR1, hR2, ← hUunion, Finset.prod_union hUdisj]
    calc ∑ o1 ∈ Orient ends U1 R1, ∑ o2 ∈ Orient ends U2 R2,
          ∏ v : {v : V // v ∈ U}, vSgn v.val (joinO (o1, o2) v)
        = ∑ o1 ∈ Orient ends U1 R1, ∑ o2 ∈ Orient ends U2 R2,
          ((∏ v : {v : V // v ∈ U1}, vSgn v.val (o1 v)) *
           (∏ v : {v : V // v ∈ U2}, vSgn v.val (o2 v))) := by
            apply Finset.sum_congr rfl; intro o1 _; apply Finset.sum_congr rfl; intro o2 _
            exact hProdSplit o1 o2
      _ = (∑ o1 ∈ Orient ends U1 R1, ∏ v : {v : V // v ∈ U1}, vSgn v.val (o1 v)) *
          (∑ o2 ∈ Orient ends U2 R2, ∏ v : {v : V // v ∈ U2}, vSgn v.val (o2 v)) := by
            rw [Finset.sum_mul_sum]
  -- Part B: Col2Sum factorization
  let joinC : (E → Bool) × (E → Bool) → (E → Bool) :=
    fun p e => if e ∈ R1 then p.1 e else p.2 e
  have hJoinCBij :
      Finset.image joinC (Col2 ends U1 R1 ×ˢ Col2 ends U2 R2) = Col2 ends U R := by
    ext col
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨c1, c2, ⟨hc1, hc2⟩, rfl⟩
      have hc1' := (Finset.mem_filter.mp hc1).2
      have hc2' := (Finset.mem_filter.mp hc2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro e heNotR
        have he1 : e ∉ R1 := fun h => heNotR (hRunion ▸ Finset.mem_union_left _ h)
        have he2 : e ∉ R2 := fun h => heNotR (hRunion ▸ Finset.mem_union_right _ h)
        simp [joinC, he1, hc2'.1 e he2]
      · intro v hv
        rcases Finset.mem_union.mp (hUunion ▸ hv) with hv1 | hv2
        · rw [hStar1 v hv1]
          have hfeq : (Star ends R1 v).filter (fun e => joinC (c1, c2) e = false) =
              (Star ends R1 v).filter (fun e => c1 e = false) := by
            apply Finset.filter_congr
            intro e he
            have he1 : e ∈ R1 := (mem_star_iff.mp he).1
            simp [joinC, he1]
          rw [hfeq]; exact hc1'.2 v hv1
        · rw [hStar2 v hv2]
          have hfeq : (Star ends R2 v).filter (fun e => joinC (c1, c2) e = false) =
              (Star ends R2 v).filter (fun e => c2 e = false) := by
            apply Finset.filter_congr
            intro e he
            have he2 : e ∈ R2 := (mem_star_iff.mp he).1
            have he1 : e ∉ R1 := Finset.disjoint_right.mp hRdisj he2
            simp [joinC, he1]
          rw [hfeq]; exact hc2'.2 v hv2
    · intro hcol
      have hcol' := (Finset.mem_filter.mp hcol).2
      let c1 : E → Bool := fun e => if e ∈ R1 then col e else false
      let c2 : E → Bool := fun e => if e ∈ R2 then col e else false
      have hc1 : c1 ∈ Col2 ends U1 R1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro e he; simp [c1, he]
        · intro v hv1
          have hfeq : (Star ends R1 v).filter (fun e => c1 e = false) =
              (Star ends R v).filter (fun e => col e = false) := by
            rw [hStar1 v hv1]
            apply Finset.filter_congr
            intro e he; simp [c1, (mem_star_iff.mp he).1]
          rw [hfeq]; exact hcol'.2 v (hUunion ▸ Finset.mem_union_left _ hv1)
      have hc2 : c2 ∈ Col2 ends U2 R2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro e he; simp [c2, he]
        · intro v hv2
          have hfeq : (Star ends R2 v).filter (fun e => c2 e = false) =
              (Star ends R v).filter (fun e => col e = false) := by
            rw [hStar2 v hv2]
            apply Finset.filter_congr
            intro e he; simp [c2, (mem_star_iff.mp he).1]
          rw [hfeq]; exact hcol'.2 v (hUunion ▸ Finset.mem_union_right _ hv2)
      refine ⟨c1, c2, ⟨hc1, hc2⟩, ?_⟩
      funext e
      by_cases he1 : e ∈ R1
      · simp [joinC, c1, he1]
      · by_cases he2 : e ∈ R2
        · simp [joinC, c2, he1, he2]
        · have heR : e ∉ R := by rw [← hRunion, Finset.mem_union]; tauto
          simp [joinC, c2, he1, he2, hcol'.1 e heR]
  have hJoinCInj : Set.InjOn joinC ((Col2 ends U1 R1 ×ˢ Col2 ends U2 R2 : Finset _) : Set _) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb hEq
    have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2.1
    have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).2.1
    have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2.1
    have hb2 := (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).2.1
    apply Prod.ext
    · funext e
      by_cases he1 : e ∈ R1
      · have := congrFun hEq e; simpa [joinC, he1] using this
      · rw [ha1 e he1, hb1 e he1]
    · funext e
      by_cases he2 : e ∈ R2
      · have he1 : e ∉ R1 := Finset.disjoint_right.mp hRdisj he2
        have := congrFun hEq e; simpa [joinC, he1] using this
      · rw [ha2 e he2, hb2 e he2]
  have hCol2Fac : Col2Sum vSgn ends U R = Col2Sum vSgn ends U1 R1 * Col2Sum vSgn ends U2 R2 := by
    unfold Col2Sum
    rw [← hJoinCBij, Finset.sum_image hJoinCInj, Finset.sum_product]
    have hProdC : ∀ c1 c2,
        (∏ v ∈ U, colVertSgn vSgn ends R (joinC (c1, c2)) v) =
        (∏ v ∈ U1, colVertSgn vSgn ends R1 c1 v) *
        (∏ v ∈ U2, colVertSgn vSgn ends R2 c2 v) := by
      intro c1 c2
      rw [← hUunion, Finset.prod_union hUdisj]
      congr 1
      · apply Finset.prod_congr rfl
        intro v hv1
        unfold colVertSgn
        rw [hStar1 v hv1]
        congr 1
        apply Finset.filter_congr
        intro e he; simp [joinC, (mem_star_iff.mp he).1]
      · apply Finset.prod_congr rfl
        intro v hv2
        unfold colVertSgn
        rw [hStar2 v hv2]
        congr 1
        apply Finset.filter_congr
        intro e he
        have he1 : e ∉ R1 := Finset.disjoint_right.mp hRdisj (mem_star_iff.mp he).1
        simp [joinC, he1]
    calc ∑ c1 ∈ Col2 ends U1 R1, ∑ c2 ∈ Col2 ends U2 R2,
          ∏ v ∈ U, colVertSgn vSgn ends R (joinC (c1, c2)) v
        = ∑ c1 ∈ Col2 ends U1 R1, ∑ c2 ∈ Col2 ends U2 R2,
          ((∏ v ∈ U1, colVertSgn vSgn ends R1 c1 v) *
           (∏ v ∈ U2, colVertSgn vSgn ends R2 c2 v)) := by
            apply Finset.sum_congr rfl; intro c1 _; apply Finset.sum_congr rfl; intro c2 _
            exact hProdC c1 c2
      _ = (∑ c1 ∈ Col2 ends U1 R1, ∏ v ∈ U1, colVertSgn vSgn ends R1 c1 v) *
          (∑ c2 ∈ Col2 ends U2 R2, ∏ v ∈ U2, colVertSgn vSgn ends R2 c2 v) := by
            rw [Finset.sum_mul_sum]
  exact ⟨hOrientFac, hCol2Fac⟩

lemma twoReg_orient_eq_col2 [Fintype E] {ends : E → Sym2 V} (hLoop : ∀ e, ¬ (ends e).IsDiag)
    (vSgn : V → E → ℤ) :
    ∀ n : ℕ, ∀ (U : Finset V) (R : Finset E),
      U.card = n → Even n → TwoReg ends U R →
      (∀ v ∈ U, ∀ e1 ∈ Star ends R v, ∀ e2 ∈ Star ends R v, e1 ≠ e2 → vSgn v e2 = - vSgn v e1) →
      OrientSum vSgn ends U R = (-1 : ℤ) ^ (n / 2) * Col2Sum vSgn ends U R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U R hCard hEven hTR hAnti
    by_cases hUempty : U = ∅
    · subst hUempty
      have hn0 : n = 0 := by simpa using hCard.symm
      subst hn0
      have hRempty : R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e heR
        obtain ⟨u, _, _, heuv⟩ := sym2_not_isDiag_exists_ne (hLoop e)
        exact Finset.notMem_empty u (hTR.1 e heR u (by rw [heuv]; simp))
      subst hRempty
      have hO1 : Orient ends (∅ : Finset V) (∅ : Finset E) = {fun v => False.elim (Finset.notMem_empty v.val v.property)} := by
        ext f
        simp only [Orient, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext ⟨v, hv⟩; exact False.elim (Finset.notMem_empty v hv)
        · rintro rfl; exact ⟨fun v => False.elim (Finset.notMem_empty v.val v.property),
            fun e he => False.elim (Finset.notMem_empty e he)⟩
      have hC1 : Col2 ends (∅ : Finset V) (∅ : Finset E) = {fun _ => false} := by
        ext col
        simp only [Col2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext e; exact h.1 e (Finset.notMem_empty e)
        · rintro rfl; exact ⟨fun _ _ => rfl, fun v hv => False.elim (Finset.notMem_empty v hv)⟩
      unfold OrientSum Col2Sum
      rw [hO1, hC1, Finset.sum_singleton, Finset.sum_singleton]
      simp
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUempty
      obtain ⟨L, vc, ec, hL2, _, _, hIn, hEnds, hStarR, hVcInj, hEcInj⟩ :=
        twoReg_extract_cycle hLoop hTR hUne
      let U_C : Finset V := (Finset.range L).image vc
      let R_C : Finset E := (Finset.range L).image ec
      let U' : Finset V := U \ U_C
      let R' : Finset E := R \ R_C
      have hUCsub : U_C ⊆ U := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (hIn i (Finset.mem_range.mp hi)).1
      have hRCsub : R_C ⊆ R := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact (mem_star_iff.mp (hIn i (Finset.mem_range.mp hi)).2).1
      have hClosedC : ∀ e ∈ R_C, ∀ v ∈ ends e, v ∈ U_C := by
        intro e he v hve
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        have hiL := Finset.mem_range.mp hi
        rw [hEnds i hiL] at hve
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr hiL)
        · exact Finset.mem_image_of_mem vc (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
      have hStarEqC : ∀ i < L, Star ends R_C (vc i) = Star ends R (vc i) := by
        intro i hi
        apply Finset.Subset.antisymm
        · exact Finset.filter_subset_filter _ hRCsub
        · intro e he
          rw [(hStarR i hi).2, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_star_iff.mpr ⟨Finset.mem_image_of_mem ec (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))),
              (mem_star_iff.mp (by rw [(hStarR i hi).2]; simp : ec ((i + L - 1) % L) ∈ Star ends R (vc i))).2⟩
          · exact mem_star_iff.mpr ⟨Finset.mem_image_of_mem ec (Finset.mem_range.mpr hi),
              (mem_star_iff.mp (hIn i hi).2).2⟩
      have hClosed' : ∀ e ∈ R', ∀ v ∈ ends e, v ∈ U' := by
        intro e heR' v hve
        have heR := (Finset.mem_sdiff.mp heR').1
        have heNotC := (Finset.mem_sdiff.mp heR').2
        refine Finset.mem_sdiff.mpr ⟨hTR.1 e heR v hve, ?_⟩
        intro hvC
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvC
        have hiL := Finset.mem_range.mp hi
        have heStar : e ∈ Star ends R (vc i) := mem_star_iff.mpr ⟨heR, hve⟩
        rw [← hStarEqC i hiL] at heStar
        exact heNotC (mem_star_iff.mp heStar).1
      have hUdisj : Disjoint U_C U' := Finset.disjoint_sdiff
      have hUunion : U_C ∪ U' = U := Finset.union_sdiff_of_subset hUCsub
      have hRdisj : Disjoint R_C R' := Finset.disjoint_sdiff
      have hRunion : R_C ∪ R' = R := Finset.union_sdiff_of_subset hRCsub
      have hSplit := twoReg_split_sums (vSgn := vSgn) hUdisj hUunion hRdisj hRunion hClosedC hClosed'
      have hStarC : ∀ i < L, ec ((i + L - 1) % L) ≠ ec i ∧
          Star ends R_C (vc i) = {ec ((i + L - 1) % L), ec i} := by
        intro i hi
        exact ⟨(hStarR i hi).1, (hStarEqC i hi).trans (hStarR i hi).2⟩
      have hAntiC : ∀ v ∈ U_C, ∀ e1 ∈ Star ends R_C v, ∀ e2 ∈ Star ends R_C v,
          e1 ≠ e2 → vSgn v e2 = - vSgn v e1 := by
        intro v hv e1 he1 e2 he2 hne
        exact hAnti v (hUCsub hv) e1 (Finset.filter_subset_filter _ hRCsub he1)
          e2 (Finset.filter_subset_filter _ hRCsub he2) hne
      have hCyc := single_cycle_orient_eq_col2 hLoop hL2 rfl rfl hEnds hStarC hVcInj hEcInj hAntiC
      have hCardUC : U_C.card = L := by
        rw [Finset.card_image_of_injOn (fun i hi j hj hij =>
          hVcInj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij), Finset.card_range]
      have hCardSum : L + U'.card = n := by
        rw [← hCardUC, ← Finset.card_union_of_disjoint hUdisj, hUunion, hCard]
      by_cases hEvenL : Even L
      · have hEven' : Even U'.card := by
          obtain ⟨a, ha⟩ := hEven
          obtain ⟨b, hb⟩ := hEvenL
          exact ⟨a - b, by omega⟩
        have hTR' : TwoReg ends U' R' := by
          refine ⟨hClosed', ?_⟩
          intro v hv'
          have hvU := (Finset.mem_sdiff.mp hv').1
          have hvNotC := (Finset.mem_sdiff.mp hv').2
          have hst : Star ends R' v = Star ends R v := by
            ext e
            simp only [mem_star_iff, R', Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨heR, _⟩, hve⟩; exact ⟨heR, hve⟩
            · rintro ⟨heR, hve⟩
              refine ⟨⟨heR, ?_⟩, hve⟩
              intro heC
              exact hvNotC (hClosedC e heC v hve)
          rw [hst]; exact hTR.2 v hvU
        have hAnti' : ∀ v ∈ U', ∀ e1 ∈ Star ends R' v, ∀ e2 ∈ Star ends R' v,
            e1 ≠ e2 → vSgn v e2 = - vSgn v e1 := by
          intro v hv e1 he1 e2 he2 hne
          exact hAnti v (Finset.mem_sdiff.mp hv).1 e1
            (Finset.filter_subset_filter _ Finset.sdiff_subset he1)
            e2 (Finset.filter_subset_filter _ Finset.sdiff_subset he2) hne
        have hIH := ih U'.card (by omega) U' R' rfl hEven' hTR' hAnti'
        rw [hSplit.1, hSplit.2, hCyc.1, hIH]
        have hHalf : L / 2 + U'.card / 2 = n / 2 := by
          obtain ⟨a, ha⟩ := hEven
          obtain ⟨b, hb⟩ := hEvenL
          omega
        calc (-1 : ℤ) ^ (L / 2) * Col2Sum vSgn ends U_C R_C *
              ((-1 : ℤ) ^ (U'.card / 2) * Col2Sum vSgn ends U' R')
            = ((-1 : ℤ) ^ (L / 2) * (-1 : ℤ) ^ (U'.card / 2)) *
              (Col2Sum vSgn ends U_C R_C * Col2Sum vSgn ends U' R') := by ring
          _ = (-1 : ℤ) ^ (n / 2) * (Col2Sum vSgn ends U_C R_C * Col2Sum vSgn ends U' R') := by
              rw [← pow_add, hHalf]
      · rw [hSplit.1, hSplit.2, hCyc.1, hCyc.2 hEvenL]
        simp

-- ============================================================================
-- Part 6: Scheim coefficient identity via 1-factor decomposition
-- ============================================================================

def vSgn (ρ : V → Fin 3 → E) (M : Finset E) (v : V) (e0 : E) : ℤ :=
  let f : Fin 3 → Fin 3 := fun i => if ρ v i ∈ M then 1 else if ρ v i = e0 then 0 else 2
  TriSgn (f 0) (f 1) (f 2)

lemma vSgn_antisymm {ends : E → Sym2 V} {S M : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic ends S) (hRot : Rot ends S ρ) (hMsub : M ⊆ S)
    {v : V} (hv : v ∈ ActV ends S) (hM1 : (Star ends M v).card = 1)
    {e1 e2 : E} (h1 : e1 ∈ Star ends (S \ M) v) (h2 : e2 ∈ Star ends (S \ M) v) (hne : e1 ≠ e2) :
    vSgn ρ M v e2 = - vSgn ρ M v e1 := by
  have hinj := rot_injective hCub hRot hv
  have hmemS : ∀ e ∈ Star ends S v, ∃ i : Fin 3, ρ v i = e := by
    intro e he
    rw [← hRot v hv] at he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    exact ⟨i, hi⟩
  obtain ⟨m, hmEq⟩ := Finset.card_eq_one.mp hM1
  have hmStarM : m ∈ Star ends M v := by rw [hmEq]; simp
  have hmM : m ∈ M := (mem_star_iff.mp hmStarM).1
  have hmS : m ∈ Star ends S v := Finset.filter_subset_filter _ hMsub hmStarM
  have he1S : e1 ∈ Star ends S v := Finset.filter_subset_filter _ Finset.sdiff_subset h1
  have he2S : e2 ∈ Star ends S v := Finset.filter_subset_filter _ Finset.sdiff_subset h2
  have he1NotM : e1 ∉ M := (Finset.mem_sdiff.mp (mem_star_iff.mp h1).1).2
  have he2NotM : e2 ∉ M := (Finset.mem_sdiff.mp (mem_star_iff.mp h2).1).2
  obtain ⟨im, him⟩ := hmemS m hmS
  obtain ⟨i1, hi1⟩ := hmemS e1 he1S
  obtain ⟨i2, hi2⟩ := hmemS e2 he2S
  have h12 : i1 ≠ i2 := fun h => hne (hi1.symm.trans (h ▸ hi2))
  have hm1 : im ≠ i1 := fun h => he1NotM ((him.symm.trans (h ▸ hi1)) ▸ hmM)
  have hm2 : im ≠ i2 := fun h => he2NotM ((him.symm.trans (h ▸ hi2)) ▸ hmM)
  have hOnlyM : ∀ i : Fin 3, ρ v i ∈ M ↔ i = im := by
    intro i
    constructor
    · intro hiM
      have hst : ρ v i ∈ Star ends M v := mem_star_iff.mpr ⟨hiM, (mem_star_iff.mp (rot_mem_star hRot hv i)).2⟩
      rw [hmEq, Finset.mem_singleton] at hst
      exact hinj (hst.trans him.symm)
    · rintro rfl; rw [him]; exact hmM
  let f1 : Fin 3 → Fin 3 := fun i => if ρ v i ∈ M then 1 else if ρ v i = e1 then 0 else 2
  let f2 : Fin 3 → Fin 3 := fun i => if ρ v i ∈ M then 1 else if ρ v i = e2 then 0 else 2
  let sw : Fin 3 → Fin 3 := fun x => if x = 0 then 2 else if x = 2 then 0 else 1
  have hf1m : f1 im = 1 := by simp [f1, hOnlyM im]
  have hf1_1 : f1 i1 = 0 := by simp [f1, hi1, he1NotM]
  have hf1_2 : f1 i2 = 2 := by simp [f1, hi2, he2NotM, hne.symm]
  have hf1Inj : Function.Injective f1 := by
    intro a b hab
    have hall : ∀ i : Fin 3, i = im ∨ i = i1 ∨ i = i2 := by
      intro i; fin_cases i <;> fin_cases im <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
    rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
    · rfl
    · rw [hf1m, hf1_1] at hab; cases hab
    · rw [hf1m, hf1_2] at hab; cases hab
    · rw [hf1_1, hf1m] at hab; cases hab
    · rfl
    · rw [hf1_1, hf1_2] at hab; cases hab
    · rw [hf1_2, hf1m] at hab; cases hab
    · rw [hf1_2, hf1_1] at hab; cases hab
    · rfl
  have hf2Eq : ∀ i : Fin 3, f2 i = sw (f1 i) := by
    have hfm : f2 im = sw (f1 im) := by simp [f1, f2, sw, hOnlyM im]
    have hf1' : f2 i1 = sw (f1 i1) := by simp [f1, f2, sw, hi1, he1NotM, hne]
    have hf2' : f2 i2 = sw (f1 i2) := by simp [f1, f2, sw, hi2, he2NotM, hne.symm]
    intro i
    have hall : i = im ∨ i = i1 ∨ i = i2 := by
      fin_cases i <;> fin_cases im <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
    rcases hall with hi | hi | hi
    · rw [hi]; exact hfm
    · rw [hi]; exact hf1'
    · rw [hi]; exact hf2'
  unfold vSgn
  change TriSgn (f2 0) (f2 1) (f2 2) = - TriSgn (f1 0) (f1 1) (f1 2)
  rw [hf2Eq 0, hf2Eq 1, hf2Eq 2]
  exact triSgn_swap02 (f1 0) (f1 1) (f1 2)
    (fun h => by cases hf1Inj h) (fun h => by cases hf1Inj h) (fun h => by cases hf1Inj h)


end

end MultigraphVandermondeScheimAux
