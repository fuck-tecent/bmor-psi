import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs
import Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination
import Conjectures.ListEdgeColouring.CubicCutSigmaMultiplicativity

namespace CubicOrderSixAux

open Classical

noncomputable section

variable {V E : Type}

def Loop (g : E → Sym2 V) : Prop := ∀ e, ¬ (g e).IsDiag
def Adj (g : E → Sym2 V) (e f : E) : Prop := e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f
def Proper (g : E → Sym2 V) (S : Finset E) (c : E → ℕ) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f
def Plain (g : E → Sym2 V) (S : Finset E) (k : ℕ) : Prop :=
  ∃ c : E → ℕ, Proper g S c ∧ (S.image c).card ≤ k
def Star (g : E → Sym2 V) (S : Finset E) (v : V) : Finset E := S.filter (fun e => v ∈ g e)
def ActV (g : E → Sym2 V) (S : Finset E) : Finset V := S.biUnion (fun e => (g e).toFinset)
def Cut (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset E :=
  S.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)
def Conn (g : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ W ⊆ ActV g S, W.Nonempty → W ≠ ActV g S → (Cut g S W).Nonempty
def NoBridge (g : E → Sym2 V) (S : Finset E) : Prop :=
  ∀ W ⊆ ActV g S, (Cut g S W).card ≠ 1
def Bip (g : E → Sym2 V) (S : Finset E) : Prop :=
  ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ g e, ∀ v ∈ g e, u ≠ v → p u ≠ p v
def Cubic (g : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ v ∈ ActV g S, (Star g S v).card = 3
def TriSgn (a b d : Fin 3) : ℤ := if a + 1 = b ∧ b + 1 = d then 1 else -1
def Col3 [Fintype E] (g : E → Sym2 V) (S : Finset E) : Finset (E → Fin 3) :=
  Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f)
def Rot (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : Prop :=
  ∀ v ∈ ActV g S, Finset.univ.image (ρ v) = Star g S v
def ColSgn (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) (c : E → Fin 3) : ℤ :=
  ∏ v ∈ ActV g S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
def SigSum [Fintype E] (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : ℤ :=
  ∑ c ∈ Col3 g S, ColSgn g S ρ c
def Ind (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset E :=
  S.filter (fun e => ∀ v ∈ g e, v ∈ W)

def Split2 (g : E → Sym2 V) (S : Finset E) (g1 : E → Sym2 V) (S1 : Finset E)
    (g2 : E → Sym2 V) (S2 : Finset E) : Prop :=
  ∃ W ⊆ ActV g S, W.Nonempty ∧ W ≠ ActV g S ∧ ∃ f1 f2, f1 ≠ f2 ∧ Cut g S W = {f1, f2} ∧
    ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
      g1 = Function.update g f1 s(u1, u2) ∧ S1 = insert f1 (Ind g S W) ∧
      g2 = Function.update g f2 s(v1, v2) ∧ S2 = insert f2 (Ind g S (ActV g S \ W))

-- ============================================================================
-- Part 1: Basic lemmas, handshaking, Perm(Fin 3) action, unique-coloring lemma
-- ============================================================================

lemma mem_actV_iff {g : E → Sym2 V} {S : Finset E} {v : V} :
    v ∈ ActV g S ↔ ∃ e ∈ S, v ∈ g e := by
  simp [ActV, Sym2.mem_toFinset]

lemma mem_star_iff {g : E → Sym2 V} {S : Finset E} {v : V} {e : E} :
    e ∈ Star g S v ↔ e ∈ S ∧ v ∈ g e := by
  simp [Star]

lemma mem_ind_iff {g : E → Sym2 V} {S : Finset E} {W : Finset V} {e : E} :
    e ∈ Ind g S W ↔ e ∈ S ∧ ∀ v ∈ g e, v ∈ W := by
  simp [Ind]

lemma mem_cut_iff {g : E → Sym2 V} {S : Finset E} {W : Finset V} {e : E} :
    e ∈ Cut g S W ↔ e ∈ S ∧ (∃ u ∈ W, u ∈ g e) ∧ (∃ v, v ∉ W ∧ v ∈ g e) := by
  simp [Cut]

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

lemma sym2_eq_mk_of_mem_ne {z : Sym2 V} {u v : V} (huv : u ≠ v) (hu : u ∈ z) (hv : v ∈ z) :
    z = s(u, v) := by
  refine Sym2.inductionOn z ?_ hu hv
  intro a b ha hb
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl huv

lemma fin3_unique_third (a b x y : Fin 3) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  revert a b x y hab hxa hxb hya hyb
  decide

lemma triSgn_perm_left (σ : Equiv.Perm (Fin 3)) (a b d : Fin 3)
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    TriSgn (σ a) (σ b) (σ d) = (Equiv.Perm.sign σ : ℤ) * TriSgn a b d := by
  revert σ a b d hab hbd had
  decide

lemma triSgn_ne_zero (a b d : Fin 3) : TriSgn a b d ≠ 0 := by
  revert a b d; decide

lemma triSgn_mul_self (a b d : Fin 3) : TriSgn a b d * TriSgn a b d = 1 := by
  revert a b d; decide

lemma handshaking {g : E → Sym2 V} (hLoop : Loop g) {S : Finset E} (hCub : Cubic g S) :
    2 * S.card = 3 * (ActV g S).card ∧ Even (ActV g S).card := by
  have h1 : (∑ v ∈ ActV g S, (Star g S v).card) = 3 * (ActV g S).card := by
    rw [Finset.sum_congr rfl (fun v hv => hCub.2 v hv), Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : (∑ v ∈ ActV g S, (Star g S v).card) = 2 * S.card := by
    have hsw : (∑ v ∈ ActV g S, (Star g S v).card) =
        ∑ e ∈ S, ((ActV g S).filter (fun v => v ∈ g e)).card := by
      simp only [Star, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsw]
    have hpt : ∀ e ∈ S, ((ActV g S).filter (fun v => v ∈ g e)).card = 2 := by
      intro e heS
      obtain ⟨u, v, huv, heuv⟩ := sym2_not_isDiag_exists_ne (hLoop e)
      have hEq : (ActV g S).filter (fun w => w ∈ g e) = {u, v} := by
        ext w
        simp only [Finset.mem_filter, heuv, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨mem_actV_iff.mpr ⟨e, heS, by rw [heuv]; exact Sym2.mem_mk_left _ _⟩, Or.inl rfl⟩
          · exact ⟨mem_actV_iff.mpr ⟨e, heS, by rw [heuv]; exact Sym2.mem_mk_right _ _⟩, Or.inr rfl⟩
      rw [hEq, Finset.card_pair huv]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hEq : 2 * S.card = 3 * (ActV g S).card := h2.symm.trans h1
  refine ⟨hEq, ?_⟩
  refine ⟨(ActV g S).card / 2, ?_⟩
  omega

lemma exists_rot_of_cubic {g : E → Sym2 V} {S : Finset E} (hCub : Cubic g S) :
    ∃ ρ : V → Fin 3 → E, Rot g S ρ := by
  obtain ⟨e0, _⟩ := hCub.1
  have hEach : ∀ v : V, ∃ f : Fin 3 → E, v ∈ ActV g S → Finset.univ.image f = Star g S v := by
    intro v
    by_cases hv : v ∈ ActV g S
    · let eqv : Fin 3 ≃ {e : E // e ∈ Star g S v} := (Finset.equivFinOfCardEq (hCub.2 v hv)).symm
      refine ⟨fun i => (eqv i).val, fun _ => ?_⟩
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eqv i).property, fun he => ⟨eqv.symm ⟨e, he⟩, by simp⟩⟩
    · exact ⟨fun _ => e0, fun h => absurd h hv⟩
  exact ⟨fun v => (hEach v).choose, fun v hv => (hEach v).choose_spec hv⟩

lemma rot_injective {g : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic g S) (hRot : Rot g S ρ) {v : V} (hv : v ∈ ActV g S) :
    Function.Injective (ρ v) := by
  have hcard : (Finset.univ.image (ρ v)).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [hRot v hv, hCub.2 v hv]; decide
  intro i j hij
  exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ i) (Finset.mem_univ j) hij

lemma rot_mem_star {g : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hRot : Rot g S ρ) {v : V} (hv : v ∈ ActV g S) (i : Fin 3) :
    ρ v i ∈ Star g S v := by
  rw [← hRot v hv]; exact Finset.mem_image_of_mem (ρ v) (Finset.mem_univ i)

lemma col3_comp_rot_injective [Fintype E] {g : E → Sym2 V} {S : Finset E} {ρ : V → Fin 3 → E}
    (hCub : Cubic g S) (hRot : Rot g S ρ) {c : E → Fin 3} (hc : c ∈ Col3 g S)
    {v : V} (hv : v ∈ ActV g S) :
    Function.Injective (fun i : Fin 3 => c (ρ v i)) := by
  have hprop := (Finset.mem_filter.mp hc).2.2
  have hinj := rot_injective hCub hRot hv
  intro i j hij
  by_contra hne
  have hi := mem_star_iff.mp (rot_mem_star hRot hv i)
  have hj := mem_star_iff.mp (rot_mem_star hRot hv j)
  exact hprop (ρ v i) hi.1 (ρ v j) hj.1 ⟨fun h => hne (hinj h), v, hi.2, hj.2⟩ hij

lemma col3_nonempty_of_plain [Fintype E] {g : E → Sym2 V} {S : Finset E}
    (hPl : Plain g S 3) : (Col3 g S).Nonempty := by
  obtain ⟨c0, hProp, hCard⟩ := hPl
  let eFin := (S.image c0).equivFin
  let c : E → Fin 3 := fun e =>
    if he : e ∈ S then Fin.castLE hCard (eFin ⟨c0 e, Finset.mem_image_of_mem c0 he⟩) else 0
  refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [c, he], ?_⟩⟩
  intro e he f hf hadj hceq
  simp only [c, he, hf, ↓reduceDIte] at hceq
  exact hProp e he f hf hadj (congrArg Subtype.val (eFin.injective (Fin.castLE_injective hCard hceq)))

lemma plain_of_col3_nonempty [Fintype E] {g : E → Sym2 V} {S : Finset E}
    (hne : (Col3 g S).Nonempty) : Plain g S 3 := by
  obtain ⟨c, hc⟩ := hne
  refine ⟨fun e => (c e).val, fun e he f hf hadj hEq =>
    (Finset.mem_filter.mp hc).2.2 e he f hf hadj (Fin.ext hEq), ?_⟩
  have hSub : S.image (fun e => (c e).val) ⊆ Finset.range 3 := by
    intro n hn
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (c e).isLt
  exact le_trans (Finset.card_le_card hSub) (by simp)

def permCol (S : Finset E) (σ : Equiv.Perm (Fin 3)) (c : E → Fin 3) : E → Fin 3 :=
  fun e => if e ∈ S then σ (c e) else 0

lemma permCol_mem [Fintype E] {g : E → Sym2 V} {S : Finset E} (σ : Equiv.Perm (Fin 3))
    {c : E → Fin 3} (hc : c ∈ Col3 g S) : permCol S σ c ∈ Col3 g S := by
  have hc' := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [permCol, he], ?_⟩
  intro e he f hf hadj hEq
  simp only [permCol, he, hf, ↓reduceIte] at hEq
  exact hc'.2 e he f hf hadj (σ.injective hEq)

lemma permCol_colSgn [Fintype E] {g : E → Sym2 V} (hLoop : Loop g)
    {S : Finset E} {ρ : V → Fin 3 → E} (hCub : Cubic g S) (hRot : Rot g S ρ)
    (σ : Equiv.Perm (Fin 3)) {c : E → Fin 3} (hc : c ∈ Col3 g S) :
    ColSgn g S ρ (permCol S σ c) = ColSgn g S ρ c := by
  unfold ColSgn
  have hPt : ∀ v ∈ ActV g S,
      TriSgn (permCol S σ c (ρ v 0)) (permCol S σ c (ρ v 1)) (permCol S σ c (ρ v 2)) =
      (Equiv.Perm.sign σ : ℤ) * TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
    intro v hv
    have h0 : ρ v 0 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 0)).1
    have h1 : ρ v 1 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 1)).1
    have h2 : ρ v 2 ∈ S := (mem_star_iff.mp (rot_mem_star hRot hv 2)).1
    simp only [permCol, h0, h1, h2, ↓reduceIte]
    have hinj := col3_comp_rot_injective hCub hRot hc hv
    exact triSgn_perm_left σ (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
      (fun h => by have := hinj h; cases this)
      (fun h => by have := hinj h; cases this)
      (fun h => by have := hinj h; cases this)
  rw [Finset.prod_congr rfl hPt, Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨k, hk⟩ := (handshaking hLoop hCub).2
  have hEvenPow : (Equiv.Perm.sign σ : ℤ) ^ (ActV g S).card = 1 := by
    rw [hk, ← two_mul, pow_mul]
    have hsq : ((Equiv.Perm.sign σ : ℤ) ^ 2) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_pow]
  rw [hEvenPow, one_mul]

lemma unique_from_star_imp_sigSum_ne_zero [Fintype E] {g : E → Sym2 V} (hLoop : Loop g)
    {S : Finset E} (hCub : Cubic g S) (hPl : Plain g S 3)
    {v0 : V} (hv0 : v0 ∈ ActV g S)
    (hUniq : ∀ c1 ∈ Col3 g S, ∀ c2 ∈ Col3 g S, (∀ e ∈ Star g S v0, c1 e = c2 e) → ∀ e ∈ S, c1 e = c2 e) :
    ∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0 := by
  obtain ⟨c0, hc0⟩ := col3_nonempty_of_plain hPl
  intro ρ hRot
  have hAllEq : ∀ c ∈ Col3 g S, ColSgn g S ρ c = ColSgn g S ρ c0 := by
    intro c hc
    have hinj0 := col3_comp_rot_injective hCub hRot hc0 hv0
    have hinjc := col3_comp_rot_injective hCub hRot hc hv0
    let e0 : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i => c0 (ρ v0 i)) (Finite.injective_iff_bijective.mp hinj0)
    let ec : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun i => c (ρ v0 i)) (Finite.injective_iff_bijective.mp hinjc)
    let σ : Equiv.Perm (Fin 3) := ec * e0.symm
    have hAgree : ∀ e ∈ Star g S v0, permCol S σ c0 e = c e := by
      intro e he
      have heS : e ∈ S := (mem_star_iff.mp he).1
      rw [← hRot v0 hv0] at he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      simp only [permCol, heS, ↓reduceIte, σ, Equiv.Perm.mul_apply]
      have h1 : e0.symm (c0 (ρ v0 i)) = i := e0.symm_apply_apply i
      rw [h1]; rfl
    have hEqOnS := hUniq (permCol S σ c0) (permCol_mem σ hc0) c hc hAgree
    have hEqFun : permCol S σ c0 = c := by
      funext e
      by_cases he : e ∈ S
      · exact hEqOnS e he
      · rw [(Finset.mem_filter.mp (permCol_mem σ hc0)).2.1 e he, (Finset.mem_filter.mp hc).2.1 e he]
    rw [← hEqFun]
    exact permCol_colSgn hLoop hCub hRot σ hc0
  unfold SigSum
  rw [Finset.sum_congr rfl hAllEq, Finset.sum_const, nsmul_eq_mul]
  apply mul_ne_zero
  · exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨c0, hc0⟩).ne'
  · unfold ColSgn
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => triSgn_ne_zero _ _ _)

-- ============================================================================
-- Part 2: Order 2 (theta graph) and Simple order 4 (K4) and order 6 (K3,3 / Prism)
-- ============================================================================

lemma order2_bip_and_sig [Fintype E] {g : E → Sym2 V} (hLoop : Loop g)
    {S : Finset E} (hCub : Cubic g S) (hCard2 : (ActV g S).card = 2) :
    Bip g S ∧ ∃ ρ, Rot g S ρ ∧ SigSum g S ρ ≠ 0 := by
  obtain ⟨a, b, hab, hAct⟩ := Finset.card_eq_two.mp hCard2
  have hAllAB : ∀ e ∈ S, g e = s(a, b) := by
    intro e heS
    obtain ⟨x, y, hxy, hexy⟩ := sym2_not_isDiag_exists_ne (hLoop e)
    have hx : x ∈ ({a, b} : Finset V) := hAct ▸ mem_actV_iff.mpr ⟨e, heS, by rw [hexy]; exact Sym2.mem_mk_left x y⟩
    have hy : y ∈ ({a, b} : Finset V) := hAct ▸ mem_actV_iff.mpr ⟨e, heS, by rw [hexy]; exact Sym2.mem_mk_right x y⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hexy
    · exact hexy.trans Sym2.eq_swap
    · exact absurd rfl hxy
  have hBip : Bip g S := by
    refine ⟨fun v => decide (v = a), fun e heS u hu v hv huv => ?_⟩
    rw [hAllAB e heS, Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · simp [hab.symm]
    · simp [hab.symm]
    · exact absurd rfl huv
  have hStarA : Star g S a = S := by
    ext e; simp only [mem_star_iff, and_iff_left_iff_imp]
    intro heS; rw [hAllAB e heS]; exact Sym2.mem_mk_left a b
  have hStarB : Star g S b = S := by
    ext e; simp only [mem_star_iff, and_iff_left_iff_imp]
    intro heS; rw [hAllAB e heS]; exact Sym2.mem_mk_right a b
  have hScard : S.card = 3 := by
    rw [← hStarA]; exact hCub.2 a (hAct.symm ▸ by simp)
  let eqv : Fin 3 ≃ {e : E // e ∈ S} := (Finset.equivFinOfCardEq hScard).symm
  let ρ : V → Fin 3 → E := fun _ i => (eqv i).val
  have hRot : Rot g S ρ := by
    intro v hv
    have hImg : Finset.univ.image (fun i : Fin 3 => (eqv i).val) = S := by
      ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eqv i).property, fun he => ⟨eqv.symm ⟨e, he⟩, by simp⟩⟩
    rw [hAct, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · rw [hStarA]; exact hImg
    · rw [hStarB]; exact hImg
  have hColNe : (Col3 g S).Nonempty := by
    let c0 : E → Fin 3 := fun e => if he : e ∈ S then eqv.symm ⟨e, he⟩ else 0
    refine ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => by simp [c0, he], ?_⟩⟩
    intro e he f hf ⟨hef, _⟩ hEq
    simp only [c0, he, hf, ↓reduceDIte] at hEq
    exact hef (congrArg Subtype.val (eqv.symm.injective hEq))
  have hAll1 : ∀ c ∈ Col3 g S, ColSgn g S ρ c = 1 := by
    intro c _
    unfold ColSgn
    rw [hAct, Finset.prod_pair hab]
    exact triSgn_mul_self _ _ _
  refine ⟨hBip, ρ, hRot, ?_⟩
  unfold SigSum
  rw [Finset.sum_congr rfl hAll1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hColNe).ne'

-- Helper for simple multigraphs: unique edge between any two vertices, neighbor set of card 3
lemma simple_nbrs_card {g : E → Sym2 V} (hLoop : Loop g) {S : Finset E} (hCub : Cubic g S)
    (hSimp : ∀ e1 ∈ S, ∀ e2 ∈ S, e1 ≠ e2 → g e1 ≠ g e2)
    {v : V} (hv : v ∈ ActV g S) :
    ((ActV g S).filter (fun w => ∃ e ∈ S, g e = s(v, w))).card = 3 := by
  let N := (ActV g S).filter (fun w => ∃ e ∈ S, g e = s(v, w))
  have hOth : ∀ e ∈ Star g S v, ∃ w : V, w ≠ v ∧ g e = s(v, w) :=
    fun e he => sym2_other_endpoint (hLoop e) (mem_star_iff.mp he).2
  let f : E → V := fun e => if h : e ∈ Star g S v then (hOth e h).choose else v
  have hImg : (Star g S v).image f = N := by
    ext w
    simp only [Finset.mem_image, N, Finset.mem_filter]
    constructor
    · rintro ⟨e, he, rfl⟩
      simp only [f, he, ↓reduceDIte]
      set w0 := (hOth e he).choose
      have hspec : w0 ≠ v ∧ g e = s(v, w0) := (hOth e he).choose_spec
      have heS := (mem_star_iff.mp he).1
      have hw0mem : w0 ∈ g e := by rw [hspec.2]; exact Sym2.mem_mk_right v w0
      exact ⟨mem_actV_iff.mpr ⟨e, heS, hw0mem⟩, e, heS, hspec.2⟩
    · rintro ⟨_, e, heS, hge⟩
      have heStar : e ∈ Star g S v := mem_star_iff.mpr ⟨heS, by rw [hge]; exact Sym2.mem_mk_left v w⟩
      refine ⟨e, heStar, ?_⟩
      simp only [f, heStar, ↓reduceDIte]
      have hspec := (hOth e heStar).choose_spec
      have heq : s(v, (hOth e heStar).choose) = s(v, w) := hspec.2.symm.trans hge
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hInj : Set.InjOn f ((Star g S v : Finset E) : Set E) := by
    intro e1 h1 e2 h2 hEq
    have h1' : e1 ∈ Star g S v := h1
    have h2' : e2 ∈ Star g S v := h2
    simp only [f, h1', h2', ↓reduceDIte] at hEq
    by_contra hne
    have hge : g e1 = g e2 := by rw [(hOth e1 h1').choose_spec.2, (hOth e2 h2').choose_spec.2, hEq]
    exact hSimp e1 (mem_star_iff.mp h1').1 e2 (mem_star_iff.mp h2').1 hne hge
  change N.card = 3
  rw [← hImg, Finset.card_image_of_injOn hInj, hCub.2 v hv]

lemma simple_order4_sig [Fintype E] {g : E → Sym2 V} (hLoop : Loop g)
    {S : Finset E} (hCub : Cubic g S) (hPl : Plain g S 3)
    (hSimp : ∀ e1 ∈ S, ∀ e2 ∈ S, e1 ≠ e2 → g e1 ≠ g e2)
    (hCard4 : (ActV g S).card = 4) :
    ∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0 := by
  obtain ⟨e0, he0S⟩ := hCub.1
  obtain ⟨v0, _, _, he0⟩ := sym2_not_isDiag_exists_ne (hLoop e0)
  have hv0 : v0 ∈ ActV g S := mem_actV_iff.mpr ⟨e0, he0S, by rw [he0]; exact Sym2.mem_mk_left v0 _⟩
  let N := (ActV g S).filter (fun w => ∃ e ∈ S, g e = s(v0, w))
  have hNcard : N.card = 3 := simple_nbrs_card hLoop hCub hSimp hv0
  have hv0NotN : v0 ∉ N := by
    intro h
    obtain ⟨e, _, hge⟩ := (Finset.mem_filter.mp h).2
    exact hLoop e (by rw [hge]; simp)
  have hActEq : ActV g S = insert v0 N := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hv0
      · exact (Finset.mem_filter.mp hxN).1
    · rw [Finset.card_insert_of_notMem hv0NotN, hNcard, hCard4]
  apply unique_from_star_imp_sigSum_ne_zero hLoop hCub hPl hv0
  intro c1 hc1 c2 hc2 hAgree e heS
  by_cases hv0e : v0 ∈ g e
  · exact hAgree e (mem_star_iff.mpr ⟨heS, hv0e⟩)
  · obtain ⟨x, y, hxy, hexy⟩ := sym2_not_isDiag_exists_ne (hLoop e)
    have hxA : x ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, by rw [hexy]; exact Sym2.mem_mk_left x y⟩
    have hyA : y ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, by rw [hexy]; exact Sym2.mem_mk_right x y⟩
    have hxN : x ∈ N := by
      rw [hActEq, Finset.mem_insert] at hxA
      rcases hxA with rfl | hxN
      · exact absurd (by rw [hexy]; exact Sym2.mem_mk_left x y) hv0e
      · exact hxN
    have hyN : y ∈ N := by
      rw [hActEq, Finset.mem_insert] at hyA
      rcases hyA with rfl | hyN
      · exact absurd (by rw [hexy]; exact Sym2.mem_mk_right x y) hv0e
      · exact hyN
    obtain ⟨ex, hexS, hex⟩ := (Finset.mem_filter.mp hxN).2
    obtain ⟨ey, heyS, hey⟩ := (Finset.mem_filter.mp hyN).2
    have hexSt : ex ∈ Star g S v0 := mem_star_iff.mpr ⟨hexS, by rw [hex]; exact Sym2.mem_mk_left v0 x⟩
    have heySt : ey ∈ Star g S v0 := mem_star_iff.mpr ⟨heyS, by rw [hey]; exact Sym2.mem_mk_left v0 y⟩
    have hexyNe : ex ≠ ey := by
      intro h; subst h
      have := hex.symm.trans hey
      rcases Sym2.eq_iff.mp this with ⟨_, h'⟩ | ⟨h1, h2⟩
      · exact hxy h'
      · exact hxy (h2.trans h1)
    have heNex : e ≠ ex := fun h => hv0e (h ▸ (by rw [hex]; exact Sym2.mem_mk_left v0 x))
    have heNey : e ≠ ey := fun h => hv0e (h ▸ (by rw [hey]; exact Sym2.mem_mk_left v0 y))
    have hc1' := (Finset.mem_filter.mp hc1).2.2
    have hc2' := (Finset.mem_filter.mp hc2).2.2
    have hAdjXY : Adj g ex ey := ⟨hexyNe, v0, by rw [hex]; exact Sym2.mem_mk_left v0 x,
      by rw [hey]; exact Sym2.mem_mk_left v0 y⟩
    have hAdjEX : Adj g e ex := ⟨heNex, x, by rw [hexy]; exact Sym2.mem_mk_left x y,
      by rw [hex]; exact Sym2.mem_mk_right v0 x⟩
    have hAdjEY : Adj g e ey := ⟨heNey, y, by rw [hexy]; exact Sym2.mem_mk_right x y,
      by rw [hey]; exact Sym2.mem_mk_right v0 y⟩
    have hcolNe : c1 ex ≠ c1 ey := hc1' ex hexS ey heyS hAdjXY
    have hAgX : c1 ex = c2 ex := hAgree ex hexSt
    have hAgY : c1 ey = c2 ey := hAgree ey heySt
    exact fin3_unique_third (c1 ex) (c1 ey) (c1 e) (c2 e) hcolNe
      (hc1' e heS ex hexS hAdjEX) (hc1' e heS ey heyS hAdjEY)
      (hAgX ▸ hc2' e heS ex hexS hAdjEX) (hAgY ▸ hc2' e heS ey heyS hAdjEY)

lemma card_prism_sym2 {α : Type} (v0 a' b' d' x y : α)
    (h1 : v0 ≠ a') (h2 : v0 ≠ b') (h3 : v0 ≠ d') (h4 : v0 ≠ x) (h5 : v0 ≠ y)
    (h6 : a' ≠ b') (h7 : a' ≠ d') (h8 : a' ≠ x) (h9 : a' ≠ y)
    (h10 : b' ≠ d') (h11 : b' ≠ x) (h12 : b' ≠ y)
    (h13 : d' ≠ x) (h14 : d' ≠ y) (h15 : x ≠ y) :
    ({s(v0, a'), s(v0, b'), s(v0, d'), s(a', d'), s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} :
      Finset (Sym2 α)).card = 9 := by
  have hne : ∀ p q r s : α, (p ≠ r ∧ p ≠ s) ∨ (q ≠ r ∧ q ≠ s) → s(p, q) ≠ s(r, s) := by
    intro p q r s h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ha rfl
    · exact hb rfl
    · exact hb rfl
    · exact ha rfl
  have h1' : s(v0, a') ∉ ({s(v0, b'), s(v0, d'), s(a', d'), s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inr ⟨h1.symm, h6⟩), hne _ _ _ _ (Or.inr ⟨h1.symm, h7⟩),
      hne _ _ _ _ (Or.inl ⟨h1, h3⟩), hne _ _ _ _ (Or.inl ⟨h4, h1⟩),
      hne _ _ _ _ (Or.inl ⟨h5, h3⟩), hne _ _ _ _ (Or.inl ⟨h4, h2⟩),
      hne _ _ _ _ (Or.inl ⟨h5, h2⟩), hne _ _ _ _ (Or.inl ⟨h4, h5⟩)⟩
  have h2' : s(v0, b') ∉ ({s(v0, d'), s(a', d'), s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inr ⟨h2.symm, h10⟩), hne _ _ _ _ (Or.inl ⟨h1, h3⟩),
      hne _ _ _ _ (Or.inl ⟨h4, h1⟩), hne _ _ _ _ (Or.inl ⟨h5, h3⟩),
      hne _ _ _ _ (Or.inl ⟨h4, h2⟩), hne _ _ _ _ (Or.inl ⟨h5, h2⟩),
      hne _ _ _ _ (Or.inl ⟨h4, h5⟩)⟩
  have h3' : s(v0, d') ∉ ({s(a', d'), s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inl ⟨h1, h3⟩), hne _ _ _ _ (Or.inl ⟨h4, h1⟩),
      hne _ _ _ _ (Or.inl ⟨h5, h3⟩), hne _ _ _ _ (Or.inl ⟨h4, h2⟩),
      hne _ _ _ _ (Or.inl ⟨h5, h2⟩), hne _ _ _ _ (Or.inl ⟨h4, h5⟩)⟩
  have h4' : s(a', d') ∉ ({s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inr ⟨h13, h7.symm⟩), hne _ _ _ _ (Or.inl ⟨h9, h7⟩),
      hne _ _ _ _ (Or.inl ⟨h8, h6⟩), hne _ _ _ _ (Or.inl ⟨h9, h6⟩),
      hne _ _ _ _ (Or.inl ⟨h8, h9⟩)⟩
  have h5' : s(x, a') ∉ ({s(y, d'), s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inl ⟨h15, h13.symm⟩), hne _ _ _ _ (Or.inr ⟨h8, h6⟩),
      hne _ _ _ _ (Or.inl ⟨h15, h11.symm⟩), hne _ _ _ _ (Or.inr ⟨h8, h9⟩)⟩
  have h6' : s(y, d') ∉ ({s(x, b'), s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inl ⟨h15.symm, h12.symm⟩), hne _ _ _ _ (Or.inr ⟨h14, h10.symm⟩),
      hne _ _ _ _ (Or.inr ⟨h13, h14⟩)⟩
  have h7' : s(x, b') ∉ ({s(y, b'), s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne _ _ _ _ (Or.inl ⟨h15, h11.symm⟩), hne _ _ _ _ (Or.inr ⟨h11, h12⟩)⟩
  have h8' : s(y, b') ∉ ({s(x, y)} : Finset (Sym2 α)) := by
    simp only [Finset.mem_singleton]
    exact hne _ _ _ _ (Or.inr ⟨h11, h12⟩)
  rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
    Finset.card_insert_of_notMem h3', Finset.card_insert_of_notMem h4',
    Finset.card_insert_of_notMem h5', Finset.card_insert_of_notMem h6',
    Finset.card_insert_of_notMem h7', Finset.card_insert_of_notMem h8',
    Finset.card_singleton]

lemma simple_order6_bip_or_sig [Fintype E] {g : E → Sym2 V} (hLoop : Loop g)
    {S : Finset E} (hCub : Cubic g S) (hPl : Plain g S 3)
    (hSimp : ∀ e1 ∈ S, ∀ e2 ∈ S, e1 ≠ e2 → g e1 ≠ g e2)
    (hCard6 : (ActV g S).card = 6) :
    Bip g S ∨ ∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0 := by
  let Nbr : V → Finset V := fun u => (ActV g S).filter (fun w => ∃ e ∈ S, g e = s(u, w))
  have hNbrCard : ∀ u ∈ ActV g S, (Nbr u).card = 3 := fun u hu => simple_nbrs_card hLoop hCub hSimp hu
  have hNbrSym : ∀ u ∈ ActV g S, ∀ w ∈ ActV g S, w ∈ Nbr u ↔ u ∈ Nbr w := by
    intro u hu w hw
    simp only [Nbr, Finset.mem_filter, hu, hw, true_and]
    exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.trans Sym2.eq_swap⟩⟩
  have hNotSelf : ∀ u, u ∉ Nbr u := by
    intro u h; obtain ⟨e, _, hge⟩ := (Finset.mem_filter.mp h).2; exact hLoop e (by rw [hge]; simp)
  obtain ⟨e0, he0S⟩ := hCub.1
  obtain ⟨v0, _, _, he0⟩ := sym2_not_isDiag_exists_ne (hLoop e0)
  have hv0 : v0 ∈ ActV g S := mem_actV_iff.mpr ⟨e0, he0S, by rw [he0]; exact Sym2.mem_mk_left v0 _⟩
  let N := Nbr v0
  let R := ActV g S \ insert v0 N
  have hNsub : N ⊆ ActV g S := Finset.filter_subset _ _
  have hInsSub : insert v0 N ⊆ ActV g S := Finset.insert_subset hv0 hNsub
  have hInsCard : (insert v0 N).card = 4 := by
    rw [Finset.card_insert_of_notMem (hNotSelf v0), hNbrCard v0 hv0]
  have hRcard : R.card = 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hInsSub
    change R.card + (insert v0 N).card = (ActV g S).card at h
    omega
  have hNeV0 : ∀ z ∈ N, z ≠ v0 := fun z hz heq => by subst heq; exact hNotSelf z hz
  obtain ⟨x, y, hxy, hReq⟩ := Finset.card_eq_two.mp hRcard
  have hxR : x ∈ R := hReq.symm ▸ by simp
  have hyR : y ∈ R := hReq.symm ▸ by simp
  have hxA : x ∈ ActV g S := (Finset.mem_sdiff.mp hxR).1
  have hyA : y ∈ ActV g S := (Finset.mem_sdiff.mp hyR).1
  have hxNotIns : x ∉ insert v0 N := (Finset.mem_sdiff.mp hxR).2
  have hyNotIns : y ∉ insert v0 N := (Finset.mem_sdiff.mp hyR).2
  have hxnv0 : x ≠ v0 := fun h => hxNotIns (by simp [h])
  have hynv0 : y ≠ v0 := fun h => hyNotIns (by simp [h])
  have hxNotN : x ∉ N := fun h => hxNotIns (Finset.mem_insert_of_mem h)
  have hyNotN : y ∉ N := fun h => hyNotIns (Finset.mem_insert_of_mem h)
  have hv0NotNx : v0 ∉ Nbr x := fun h => hxNotN ((hNbrSym v0 hv0 x hxA).mpr h)
  have hv0NotNy : v0 ∉ Nbr y := fun h => hyNotN ((hNbrSym v0 hv0 y hyA).mpr h)
  have hActPart : ∀ w ∈ ActV g S, w = v0 ∨ w = x ∨ w = y ∨ w ∈ N := by
    intro w hwA
    by_cases h1 : w ∈ insert v0 N
    · rcases Finset.mem_insert.mp h1 with rfl | hN
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hN))
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hwA, h1⟩
      rw [hReq, Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  by_cases hxyEdge : y ∈ Nbr x
  · -- Case B: Triangular Prism!
    right
    let Nx := Nbr x ∩ N
    let Ny := Nbr y ∩ N
    have hNxSubN : Nx ⊆ N := Finset.inter_subset_right
    have hNySubN : Ny ⊆ N := Finset.inter_subset_right
    have hNbrxEq : Nbr x = insert y Nx := by
      ext w
      simp only [Finset.mem_insert, Nx, Finset.mem_inter]
      constructor
      · intro hw
        have hwA : w ∈ ActV g S := (Finset.mem_filter.mp hw).1
        rcases hActPart w hwA with h | h | h | hwN
        · rw [h] at hw; exact absurd hw hv0NotNx
        · rw [h] at hw; exact absurd hw (hNotSelf x)
        · exact Or.inl h
        · exact Or.inr ⟨hw, hwN⟩
      · rintro (rfl | ⟨hw, _⟩)
        · exact hxyEdge
        · exact hw
    have hNbryEq : Nbr y = insert x Ny := by
      ext w
      simp only [Finset.mem_insert, Ny, Finset.mem_inter]
      constructor
      · intro hw
        have hwA : w ∈ ActV g S := (Finset.mem_filter.mp hw).1
        rcases hActPart w hwA with h | h | h | hwN
        · rw [h] at hw; exact absurd hw hv0NotNy
        · exact Or.inl h
        · rw [h] at hw; exact absurd hw (hNotSelf y)
        · exact Or.inr ⟨hw, hwN⟩
      · rintro (h | ⟨hw, _⟩)
        · rw [h]; exact (hNbrSym x hxA y hyA).mp hxyEdge
        · exact hw
    have hNxCard : Nx.card = 2 := by
      have hyNotNx : y ∉ Nx := fun h => hyNotN (hNxSubN h)
      have h := hNbrCard x hxA
      rw [hNbrxEq, Finset.card_insert_of_notMem hyNotNx] at h; omega
    have hNyCard : Ny.card = 2 := by
      have hxNotNy : x ∉ Ny := fun h => hxNotN (hNySubN h)
      have h := hNbrCard y hyA
      rw [hNbryEq, Finset.card_insert_of_notMem hxNotNy] at h; omega
    have hNxNeNy : Nx ≠ Ny := by
      intro hEq
      have hSdiffCard : (N \ Nx).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hNxSubN
        have hN3 : N.card = 3 := hNbrCard v0 hv0
        omega
      obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hSdiffCard
      have hwMem : w ∈ N \ Nx := hwEq.symm ▸ by simp
      have hwN : w ∈ N := (Finset.mem_sdiff.mp hwMem).1
      have hwA : w ∈ ActV g S := hNsub hwN
      have hwNotNx : w ∉ Nx := (Finset.mem_sdiff.mp hwMem).2
      have hwNotNy : w ∉ Ny := hEq ▸ hwNotNx
      have hxNotNw : x ∉ Nbr w := fun h => hwNotNx (Finset.mem_inter.mpr ⟨(hNbrSym x hxA w hwA).mpr h, hwN⟩)
      have hyNotNw : y ∉ Nbr w := fun h => hwNotNy (Finset.mem_inter.mpr ⟨(hNbrSym y hyA w hwA).mpr h, hwN⟩)
      have hNwSub : Nbr w ⊆ insert v0 Nx := by
        intro z hz
        have hzA := (Finset.mem_filter.mp hz).1
        rcases hActPart z hzA with rfl | rfl | rfl | hzN
        · exact Finset.mem_insert_self _ _
        · exact absurd hz hxNotNw
        · exact absurd hz hyNotNw
        · by_cases hzw : z = w
          · subst hzw; exact absurd hz (hNotSelf z)
          · have hzNotDiff : z ∉ N \ Nx := by rw [hwEq, Finset.mem_singleton]; exact hzw
            have hzNx : z ∈ Nx := by
              by_contra h; exact hzNotDiff (Finset.mem_sdiff.mpr ⟨hzN, h⟩)
            exact Finset.mem_insert_of_mem hzNx
      have hNwEq : Nbr w = insert v0 Nx := by
        refine Finset.eq_of_subset_of_card_le hNwSub ?_
        rw [hNbrCard w hwA, Finset.card_insert_of_notMem (fun h => hNotSelf v0 (hNxSubN h)), hNxCard]
      obtain ⟨u, huNx⟩ := Finset.card_pos.mp (by rw [hNxCard]; omega : 0 < Nx.card)
      have huN : u ∈ N := hNxSubN huNx
      have huA : u ∈ ActV g S := hNsub huN
      have huNy : u ∈ Ny := hEq ▸ huNx
      have hFourSub : ({v0, x, y, w} : Finset V) ⊆ Nbr u := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h
        · rw [h]; exact (hNbrSym v0 hv0 u huA).mp huN
        · rw [h]; exact (hNbrSym x hxA u huA).mp (Finset.mem_inter.mp huNx).1
        · rw [h]; exact (hNbrSym y hyA u huA).mp (Finset.mem_inter.mp huNy).1
        · rw [h]; exact (hNbrSym w hwA u huA).mp (hNwEq.symm ▸ Finset.mem_insert_of_mem huNx)
      have hwnv0 : w ≠ v0 := hNeV0 w hwN
      have hwnx : w ≠ x := fun h => hxNotN (h ▸ hwN)
      have hwny : w ≠ y := fun h => hyNotN (h ▸ hwN)
      have hFourCard : ({v0, x, y, w} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hxnv0.symm, hynv0.symm, hwnv0.symm]),
          Finset.card_insert_of_notMem (by simp [hxy, hwnx.symm]),
          Finset.card_pair hwny.symm]
      have hLe := Finset.card_le_card hFourSub
      rw [hFourCard, hNbrCard u huA] at hLe; omega
    -- Extract a' ∈ Nx \ Ny, d' ∈ Ny \ Nx, b' ∈ Nx ∩ Ny
    have hDiffXY : (Nx \ Ny).card = 1 := by
      have hNe : (Nx \ Ny).Nonempty := Finset.sdiff_nonempty.mpr (fun h =>
        hNxNeNy (Finset.eq_of_subset_of_card_le h (by rw [hNxCard, hNyCard])))
      have hInterPos : 0 < (Nx ∩ Ny).card := by
        have hUn : (Nx ∪ Ny).card ≤ 3 := hNbrCard v0 hv0 ▸ Finset.card_le_card (Finset.union_subset hNxSubN hNySubN)
        have h := Finset.card_union_add_card_inter Nx Ny
        omega
      have hSD := Finset.card_sdiff_add_card_inter Nx Ny
      have hPos := Finset.card_pos.mpr hNe
      omega
    have hDiffYX : (Ny \ Nx).card = 1 := by
      have hInterCard : (Nx ∩ Ny).card = 1 := by
        have h := Finset.card_sdiff_add_card_inter Nx Ny
        omega
      have h := Finset.card_sdiff_add_card_inter Ny Nx
      rw [Finset.inter_comm] at h
      omega
    have hInterCard : (Nx ∩ Ny).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter Nx Ny; omega
    obtain ⟨a', ha'Eq⟩ := Finset.card_eq_one.mp hDiffXY
    obtain ⟨d', hd'Eq⟩ := Finset.card_eq_one.mp hDiffYX
    obtain ⟨b', hb'Eq⟩ := Finset.card_eq_one.mp hInterCard
    have ha'Mem : a' ∈ Nx \ Ny := ha'Eq.symm ▸ by simp
    have hd'Mem : d' ∈ Ny \ Nx := hd'Eq.symm ▸ by simp
    have hb'Mem : b' ∈ Nx ∩ Ny := hb'Eq.symm ▸ by simp
    have ha'Nx : a' ∈ Nx := (Finset.mem_sdiff.mp ha'Mem).1
    have ha'NotNy : a' ∉ Ny := (Finset.mem_sdiff.mp ha'Mem).2
    have hd'Ny : d' ∈ Ny := (Finset.mem_sdiff.mp hd'Mem).1
    have hd'NotNx : d' ∉ Nx := (Finset.mem_sdiff.mp hd'Mem).2
    have hb'Nx : b' ∈ Nx := (Finset.mem_inter.mp hb'Mem).1
    have hb'Ny : b' ∈ Ny := (Finset.mem_inter.mp hb'Mem).2
    have ha'N : a' ∈ N := hNxSubN ha'Nx
    have hb'N : b' ∈ N := hNxSubN hb'Nx
    have hd'N : d' ∈ N := hNySubN hd'Ny
    have ha'A : a' ∈ ActV g S := hNsub ha'N
    have hb'A : b' ∈ ActV g S := hNsub hb'N
    have hd'A : d' ∈ ActV g S := hNsub hd'N
    have ha'b' : a' ≠ b' := fun h => ha'NotNy (h ▸ hb'Ny)
    have ha'd' : a' ≠ d' := fun h => hd'NotNx (h ▸ ha'Nx)
    have hb'd' : b' ≠ d' := fun h => hd'NotNx (h ▸ hb'Nx)
    have hNEq : N = {a', b', d'} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [hNbrCard v0 hv0, Finset.card_insert_of_notMem (by simp [ha'b', ha'd']),
          Finset.card_pair hb'd']
    -- Identify all 9 edges of the triangular prism!
    obtain ⟨ev0a, hev0aS, hev0a⟩ := (Finset.mem_filter.mp ha'N).2
    obtain ⟨ev0b, hev0bS, hev0b⟩ := (Finset.mem_filter.mp hb'N).2
    obtain ⟨ev0d, hev0dS, hev0d⟩ := (Finset.mem_filter.mp hd'N).2
    obtain ⟨eax, heaxS, heax⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha'Nx).1).2
    obtain ⟨ebx, hebxS, hebx⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb'Nx).1).2
    obtain ⟨eby, hebyS, heby⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hb'Ny).1).2
    obtain ⟨edy, hedyS, hedy⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hd'Ny).1).2
    obtain ⟨exy, hexyS, hexy⟩ := (Finset.mem_filter.mp hxyEdge).2
    -- b' has neighbors {v0, x, y}, so a' is NOT adjacent to b', and a' is NOT adjacent to y, so a' MUST be adjacent to d'
    have hNbrB' : Nbr b' = {v0, x, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h
        · rw [h]; exact (hNbrSym v0 hv0 b' hb'A).mp hb'N
        · rw [h]; exact (hNbrSym x hxA b' hb'A).mp (Finset.mem_inter.mp hb'Nx).1
        · rw [h]; exact (hNbrSym y hyA b' hb'A).mp (Finset.mem_inter.mp hb'Ny).1
      · rw [hNbrCard b' hb'A, Finset.card_insert_of_notMem (by simp [hxnv0.symm, hynv0.symm]),
          Finset.card_pair hxy]
    have ha'NotNbrB' : a' ∉ Nbr b' := by
      rw [hNbrB']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hNeV0 a' ha'N, fun h => hxNotN (h ▸ ha'N), fun h => hyNotN (h ▸ ha'N)⟩
    have hNbrA' : Nbr a' = {v0, x, d'} := by
      have hSub : Nbr a' ⊆ {v0, x, d'} := by
        intro z hz
        have hzA := (Finset.mem_filter.mp hz).1
        rcases hActPart z hzA with h | h | h | hzN
        · simp [h]
        · simp [h]
        · rw [h] at hz; exact absurd (Finset.mem_inter.mpr ⟨(hNbrSym y hyA a' ha'A).mpr hz, ha'N⟩) ha'NotNy
        · rw [hNEq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with h | h | h
          · rw [h] at hz; exact absurd hz (hNotSelf a')
          · rw [h] at hz; exact absurd ((hNbrSym b' hb'A a' ha'A).mpr hz) ha'NotNbrB'
          · simp [h]
      refine Finset.eq_of_subset_of_card_le hSub ?_
      rw [hNbrCard a' ha'A]
      exact le_trans (Finset.card_insert_le _ _) (by
        have := Finset.card_insert_le x {d'}; simp at this ⊢; omega)
    have hd'NbrA' : d' ∈ Nbr a' := hNbrA'.symm ▸ by simp
    obtain ⟨ead, headS, head⟩ := (Finset.mem_filter.mp hd'NbrA').2
    -- Helper: any two colorings agreeing on Star g S v0 agree on all 9 edges, hence on all e ∈ S!
    apply unique_from_star_imp_sigSum_ne_zero hLoop hCub hPl hv0
    intro c1 hc1 c2 hc2 hAgree
    have hc1' := (Finset.mem_filter.mp hc1).2.2
    have hc2' := (Finset.mem_filter.mp hc2).2.2
    have hAgV0a : c1 ev0a = c2 ev0a := hAgree ev0a (mem_star_iff.mpr ⟨hev0aS, by rw [hev0a]; exact Sym2.mem_mk_left v0 a'⟩)
    have hAgV0b : c1 ev0b = c2 ev0b := hAgree ev0b (mem_star_iff.mpr ⟨hev0bS, by rw [hev0b]; exact Sym2.mem_mk_left v0 b'⟩)
    have hAgV0d : c1 ev0d = c2 ev0d := hAgree ev0d (mem_star_iff.mpr ⟨hev0dS, by rw [hev0d]; exact Sym2.mem_mk_left v0 d'⟩)
    -- Helper to force c1 f = c2 f from two known adjacent edges f1, f2 with distinct colors
    have hForce : ∀ f ∈ S, ∀ fa ∈ S, ∀ fb ∈ S,
        c1 fa = c2 fa → c1 fb = c2 fb → c1 fa ≠ c1 fb →
        Adj g f fa → Adj g f fb → c1 f = c2 f := by
      intro f hf fa hfa fb hfb hA hB hne h1 h2
      exact fin3_unique_third (c1 fa) (c1 fb) (c1 f) (c2 f) hne
        (hc1' f hf fa hfa h1) (hc1' f hf fb hfb h2)
        (hA ▸ hc2' f hf fa hfa h1) (hB ▸ hc2' f hf fb hfb h2)
    have hNeOfG : ∀ f1 f2 : E, g f1 ≠ g f2 → f1 ≠ f2 := fun _ _ h heq => h (heq ▸ rfl)
    have hv0na' : v0 ≠ a' := (hNeV0 a' ha'N).symm
    have hv0nb' : v0 ≠ b' := (hNeV0 b' hb'N).symm
    have hv0nd' : v0 ≠ d' := (hNeV0 d' hd'N).symm
    have hxna' : x ≠ a' := fun h => hxNotN (h ▸ ha'N)
    have hxnb' : x ≠ b' := fun h => hxNotN (h ▸ hb'N)
    have hxnd' : x ≠ d' := fun h => hxNotN (h ▸ hd'N)
    have hyna' : y ≠ a' := fun h => hyNotN (h ▸ ha'N)
    have hynb' : y ≠ b' := fun h => hyNotN (h ▸ hb'N)
    have hynd' : y ≠ d' := fun h => hyNotN (h ▸ hd'N)
    -- 1. ead forced by ev0a, ev0d
    have hAgAd : c1 ead = c2 ead := by
      have hneAD : ev0a ≠ ev0d := hNeOfG _ _ (by rw [hev0a, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, _⟩; exact ha'd' h'; exact hv0nd' h1)
      have hne1 : ead ≠ ev0a := hNeOfG _ _ (by rw [head, hev0a]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv0na'.symm h1; exact hv0nd'.symm h2)
      have hne2 : ead ≠ ev0d := hNeOfG _ _ (by rw [head, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv0na'.symm h1; exact hv0nd'.symm h2)
      exact hForce ead headS ev0a hev0aS ev0d hev0dS hAgV0a hAgV0d
        (hc1' ev0a hev0aS ev0d hev0dS ⟨hneAD, v0, by rw [hev0a]; exact Sym2.mem_mk_left _ _, by rw [hev0d]; exact Sym2.mem_mk_left _ _⟩)
        ⟨hne1, a', by rw [head]; exact Sym2.mem_mk_left _ _, by rw [hev0a]; exact Sym2.mem_mk_right _ _⟩
        ⟨hne2, d', by rw [head]; exact Sym2.mem_mk_right _ _, by rw [hev0d]; exact Sym2.mem_mk_right _ _⟩
    -- 2. eax forced by ev0a, ead at a'
    have hAgAx : c1 eax = c2 eax := by
      have hne1 : ev0a ≠ ead := hNeOfG _ _ (by rw [hev0a, head]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv0na' h1; exact hv0nd' h1)
      have hne2 : eax ≠ ev0a := hNeOfG _ _ (by rw [heax, hev0a]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxnv0 h1; exact hxna' h1)
      have hne3 : eax ≠ ead := hNeOfG _ _ (by rw [heax, head]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxna' h1; exact hxnd' h1)
      exact hForce eax heaxS ev0a hev0aS ead headS hAgV0a hAgAd
        (hc1' ev0a hev0aS ead headS ⟨hne1, a', by rw [hev0a]; exact Sym2.mem_mk_right _ _, by rw [head]; exact Sym2.mem_mk_left _ _⟩)
        ⟨hne2, a', by rw [heax]; exact Sym2.mem_mk_right _ _, by rw [hev0a]; exact Sym2.mem_mk_right _ _⟩
        ⟨hne3, a', by rw [heax]; exact Sym2.mem_mk_right _ _, by rw [head]; exact Sym2.mem_mk_left _ _⟩
    -- 3. edy forced by ev0d, ead at d'
    have hAgDy : c1 edy = c2 edy := by
      have hne1 : ev0d ≠ ead := hNeOfG _ _ (by rw [hev0d, head]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hv0na' h1; exact hv0nd' h1)
      have hne2 : edy ≠ ev0d := hNeOfG _ _ (by rw [hedy, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hynv0 h1; exact hynd' h1)
      have hne3 : edy ≠ ead := hNeOfG _ _ (by rw [hedy, head]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hyna' h1; exact hynd' h1)
      exact hForce edy hedyS ev0d hev0dS ead headS hAgV0d hAgAd
        (hc1' ev0d hev0dS ead headS ⟨hne1, d', by rw [hev0d]; exact Sym2.mem_mk_right _ _, by rw [head]; exact Sym2.mem_mk_right _ _⟩)
        ⟨hne2, d', by rw [hedy]; exact Sym2.mem_mk_right _ _, by rw [hev0d]; exact Sym2.mem_mk_right _ _⟩
        ⟨hne3, d', by rw [hedy]; exact Sym2.mem_mk_right _ _, by rw [head]; exact Sym2.mem_mk_right _ _⟩
    -- 4. ebx forced by ev0b, eax (note: c1 ev0b = c1 ead ≠ c1 eax!)
    have hColBv0NeAx : c1 ev0b ≠ c1 eax := by
      -- c1 ev0b = c1 ead because both avoid c1 ev0a and c1 ev0d!
      have hneAD : ev0a ≠ ev0d := hNeOfG _ _ (by rw [hev0a, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, _⟩; exact ha'd' h'; exact hv0nd' h1)
      have hneBA : ev0b ≠ ev0a := hNeOfG _ _ (by rw [hev0b, hev0a]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, _⟩; exact ha'b'.symm h'; exact hv0na' h1)
      have hneBD : ev0b ≠ ev0d := hNeOfG _ _ (by rw [hev0b, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h1, _⟩; exact hb'd' h'; exact hv0nd' h1)
      have hne1 : ead ≠ ev0a := hNeOfG _ _ (by rw [head, hev0a]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv0na'.symm h1; exact hv0nd'.symm h2)
      have hne2 : ead ≠ ev0d := hNeOfG _ _ (by rw [head, hev0d]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hv0na'.symm h1; exact hv0nd'.symm h2)
      have hEqBE : c1 ev0b = c1 ead := fin3_unique_third (c1 ev0a) (c1 ev0d) (c1 ev0b) (c1 ead)
        (hc1' ev0a hev0aS ev0d hev0dS ⟨hneAD, v0, by rw [hev0a]; exact Sym2.mem_mk_left _ _, by rw [hev0d]; exact Sym2.mem_mk_left _ _⟩)
        (hc1' ev0b hev0bS ev0a hev0aS ⟨hneBA, v0, by rw [hev0b]; exact Sym2.mem_mk_left _ _, by rw [hev0a]; exact Sym2.mem_mk_left _ _⟩)
        (hc1' ev0b hev0bS ev0d hev0dS ⟨hneBD, v0, by rw [hev0b]; exact Sym2.mem_mk_left _ _, by rw [hev0d]; exact Sym2.mem_mk_left _ _⟩)
        (hc1' ead headS ev0a hev0aS ⟨hne1, a', by rw [head]; exact Sym2.mem_mk_left _ _, by rw [hev0a]; exact Sym2.mem_mk_right _ _⟩)
        (hc1' ead headS ev0d hev0dS ⟨hne2, d', by rw [head]; exact Sym2.mem_mk_right _ _, by rw [hev0d]; exact Sym2.mem_mk_right _ _⟩)
      have hneEA : ead ≠ eax := hNeOfG _ _ (by rw [head, heax]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxna'.symm h1; exact hxnd'.symm h2)
      rw [hEqBE]
      exact hc1' ead headS eax heaxS ⟨hneEA, a', by rw [head]; exact Sym2.mem_mk_left _ _, by rw [heax]; exact Sym2.mem_mk_right _ _⟩
    have hAgBx : c1 ebx = c2 ebx := by
      have hne1 : ebx ≠ ev0b := hNeOfG _ _ (by rw [hebx, hev0b]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxnv0 h1; exact hxnb' h1)
      have hne2 : ebx ≠ eax := hNeOfG _ _ (by rw [hebx, heax]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact ha'b'.symm h2; exact hxna' h1)
      exact hForce ebx hebxS ev0b hev0bS eax heaxS hAgV0b hAgAx hColBv0NeAx
        ⟨hne1, b', by rw [hebx]; exact Sym2.mem_mk_right _ _, by rw [hev0b]; exact Sym2.mem_mk_right _ _⟩
        ⟨hne2, x, by rw [hebx]; exact Sym2.mem_mk_left _ _, by rw [heax]; exact Sym2.mem_mk_left _ _⟩
    -- 5. eby forced by ev0b, ebx at b'
    have hAgBy : c1 eby = c2 eby := by
      have hne1 : ev0b ≠ ebx := hNeOfG _ _ (by rw [hev0b, hebx]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hxnv0.symm h1; exact hxnb'.symm h2)
      have hne2 : eby ≠ ev0b := hNeOfG _ _ (by rw [heby, hev0b]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hynv0 h1; exact hynb' h1)
      have hne3 : eby ≠ ebx := hNeOfG _ _ (by rw [heby, hebx]; intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩; exact hxy.symm h1; exact hynb' h1)
      exact hForce eby hebyS ev0b hev0bS ebx hebxS hAgV0b hAgBx
        (hc1' ev0b hev0bS ebx hebxS ⟨hne1, b', by rw [hev0b]; exact Sym2.mem_mk_right _ _, by rw [hebx]; exact Sym2.mem_mk_right _ _⟩)
        ⟨hne2, b', by rw [heby]; exact Sym2.mem_mk_right _ _, by rw [hev0b]; exact Sym2.mem_mk_right _ _⟩
        ⟨hne3, b', by rw [heby]; exact Sym2.mem_mk_right _ _, by rw [hebx]; exact Sym2.mem_mk_right _ _⟩
    -- 6. exy forced by eax, ebx at x
    have hAgXy : c1 exy = c2 exy := by
      have hne1 : eax ≠ ebx := hNeOfG _ _ (by rw [heax, hebx]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact ha'b' h2; exact hxnb' h1)
      have hne2 : exy ≠ eax := hNeOfG _ _ (by rw [hexy, heax]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩; exact hyna' h2; exact hxy.symm h2)
      have hne3 : exy ≠ ebx := hNeOfG _ _ (by rw [hexy, hebx]; intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩; exact hynb' h2; exact hxy.symm h2)
      exact hForce exy hexyS eax heaxS ebx hebxS hAgAx hAgBx
        (hc1' eax heaxS ebx hebxS ⟨hne1, x, by rw [heax]; exact Sym2.mem_mk_left _ _, by rw [hebx]; exact Sym2.mem_mk_left _ _⟩)
        ⟨hne2, x, by rw [hexy]; exact Sym2.mem_mk_left _ _, by rw [heax]; exact Sym2.mem_mk_left _ _⟩
        ⟨hne3, x, by rw [hexy]; exact Sym2.mem_mk_left _ _, by rw [hebx]; exact Sym2.mem_mk_left _ _⟩
    -- Every edge e ∈ S must be one of these 9 edges (since 2 * S.card = 3 * 6 = 18 -> S.card = 9)!
    have hNineEq : S = {ev0a, ev0b, ev0d, ead, eax, edy, ebx, eby, exy} := by
      have hSub : ({ev0a, ev0b, ev0d, ead, eax, edy, ebx, eby, exy} : Finset E) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hScard : S.card = 9 := by
        have h := (handshaking hLoop hCub).1; omega
      have hListPairwise : ({ev0a, ev0b, ev0d, ead, eax, edy, ebx, eby, exy} : Finset E).card = 9 := by
        have hInjG : Set.InjOn g (({ev0a, ev0b, ev0d, ead, eax, edy, ebx, eby, exy} : Finset E) : Set E) :=
          fun f1 h1 f2 h2 heq => by_contra (fun hne => hSimp f1 (hSub h1) f2 (hSub h2) hne heq)
        rw [← Finset.card_image_of_injOn hInjG]
        have hImg : ({ev0a, ev0b, ev0d, ead, eax, edy, ebx, eby, exy} : Finset E).image g =
            {s(v0, a'), s(v0, b'), s(v0, d'), s(a', d'), s(x, a'), s(y, d'), s(x, b'), s(y, b'), s(x, y)} := by
          simp [hev0a, hev0b, hev0d, head, heax, hedy, hebx, heby, hexy]
        rw [hImg]
        exact card_prism_sym2 v0 a' b' d' x y hv0na' hv0nb' hv0nd' hxnv0.symm hynv0.symm
          ha'b' ha'd' hxna'.symm hyna'.symm hb'd' hxnb'.symm hynb'.symm hxnd'.symm hynd'.symm hxy
      exact (Finset.eq_of_subset_of_card_le hSub (by rw [hListPairwise, hScard])).symm
    intro e heS
    rw [hNineEq] at heS
    simp only [Finset.mem_insert, Finset.mem_singleton] at heS
    rcases heS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- Case A: K_{3,3} -> Bipartite with partition N vs {v0, x, y}!
    left
    have hNbrxSub : Nbr x ⊆ N := by
      intro w hw
      have hwA := (Finset.mem_filter.mp hw).1
      rcases hActPart w hwA with h | h | h | hwN
      · rw [h] at hw; exact absurd hw hv0NotNx
      · rw [h] at hw; exact absurd hw (hNotSelf x)
      · rw [h] at hw; exact absurd hw hxyEdge
      · exact hwN
    have hNbrySub : Nbr y ⊆ N := by
      intro w hw
      have hwA := (Finset.mem_filter.mp hw).1
      rcases hActPart w hwA with h | h | h | hwN
      · rw [h] at hw; exact absurd hw hv0NotNy
      · rw [h] at hw; exact absurd ((hNbrSym x hxA y hyA).mpr hw) hxyEdge
      · rw [h] at hw; exact absurd hw (hNotSelf y)
      · exact hwN
    have hNbrxEq : Nbr x = N := Finset.eq_of_subset_of_card_le hNbrxSub (by rw [hNbrCard x hxA, hNbrCard v0 hv0])
    have hNbryEq : Nbr y = N := Finset.eq_of_subset_of_card_le hNbrySub (by rw [hNbrCard y hyA, hNbrCard v0 hv0])
    have hNbrN : ∀ z ∈ N, Nbr z = {v0, x, y} := by
      intro z hzN
      have hzA := hNsub hzN
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h | h
        · rw [h]; exact (hNbrSym v0 hv0 z hzA).mp hzN
        · rw [h]; exact (hNbrSym x hxA z hzA).mp (hNbrxEq.symm ▸ hzN)
        · rw [h]; exact (hNbrSym y hyA z hzA).mp (hNbryEq.symm ▸ hzN)
      · rw [hNbrCard z hzA, Finset.card_insert_of_notMem (by simp [hxnv0.symm, hynv0.symm]), Finset.card_pair hxy]
    refine ⟨fun w => decide (w ∈ N), fun e heS u hu v hv huv => ?_⟩
    have hge : g e = s(u, v) := sym2_eq_mk_of_mem_ne huv hu hv
    have huA : u ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, hu⟩
    have hvA : v ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, hv⟩
    have hvNu : v ∈ Nbr u := Finset.mem_filter.mpr ⟨hvA, e, heS, hge⟩
    by_cases huN : u ∈ N
    · have hvIn : v ∈ ({v0, x, y} : Finset V) := hNbrN u huN ▸ hvNu
      have hvNotN : v ∉ N := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvIn
        rcases hvIn with h | h | h
        · rw [h]; exact hNotSelf v0
        · rw [h]; exact hxNotN
        · rw [h]; exact hyNotN
      simp [huN, hvNotN]
    · have hvN : v ∈ N := by
        rcases hActPart u huA with h | h | h | huN'
        · rw [h] at hvNu; exact hvNu
        · rw [h] at hvNu; exact hNbrxEq ▸ hvNu
        · rw [h] at hvNu; exact hNbryEq ▸ hvNu
        · exact absurd huN' huN
      simp [huN, hvN]

-- ============================================================================
-- Part 3: Main strong induction on |ActV g S| ≤ 6 using Split2
-- ============================================================================

lemma order_six_core [Fintype E]
    (hSplit2Mul : ∀ (g : E → Sym2 V) (S : Finset E) (g1 : E → Sym2 V) (S1 : Finset E)
        (g2 : E → Sym2 V) (S2 : Finset E),
      Loop g → Conn g S → NoBridge g S → Cubic g S → Split2 g S g1 S1 g2 S2 →
      Loop g1 ∧ Conn g1 S1 ∧ NoBridge g1 S1 ∧ Cubic g1 S1 ∧ (ActV g1 S1).card < (ActV g S).card ∧
      Loop g2 ∧ Conn g2 S2 ∧ NoBridge g2 S2 ∧ Cubic g2 S2 ∧ (ActV g2 S2).card < (ActV g S).card ∧
      3 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card ∧
      ∀ ρ ρ1 ρ2, Rot g S ρ → Rot g1 S1 ρ1 → Rot g2 S2 ρ2 →
        3 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1).natAbs * (SigSum g2 S2 ρ2).natAbs) :
    ∀ (n : ℕ), n ≤ 6 → ∀ (g : E → Sym2 V) (S : Finset E),
      Loop g → Conn g S → NoBridge g S → Cubic g S → Plain g S 3 → (ActV g S).card = n →
      Bip g S ∨ ∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn6 g S hLoop hConn hNoBridge hCub hPl hCard
    have hEven := (handshaking hLoop hCub).2
    have hGe2 : 2 ≤ (ActV g S).card := by
      obtain ⟨e0, he0S⟩ := hCub.1
      obtain ⟨a, b, hab, he0⟩ := sym2_not_isDiag_exists_ne (hLoop e0)
      have hSub : ({a, b} : Finset V) ⊆ ActV g S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_actV_iff.mpr ⟨e0, he0S, by rw [he0]; exact Sym2.mem_mk_left _ _⟩
        · exact mem_actV_iff.mpr ⟨e0, he0S, by rw [he0]; exact Sym2.mem_mk_right _ _⟩
      exact le_trans (by rw [Finset.card_pair hab]) (Finset.card_le_card hSub)
    by_cases hCard2 : (ActV g S).card = 2
    · exact Or.inl (order2_bip_and_sig hLoop hCub hCard2).1
    · -- Check if there is a parallel digon in S
      by_cases hDigon : ∃ e1 ∈ S, ∃ e2 ∈ S, e1 ≠ e2 ∧ g e1 = g e2
      · obtain ⟨e1, he1S, e2, he2S, he12, hge12⟩ := hDigon
        obtain ⟨a, b, hab, hge1⟩ := sym2_not_isDiag_exists_ne (hLoop e1)
        have hge2 : g e2 = s(a, b) := hge12.symm.trans hge1
        let W : Finset V := {a, b}
        have haA : a ∈ ActV g S := mem_actV_iff.mpr ⟨e1, he1S, by rw [hge1]; exact Sym2.mem_mk_left a b⟩
        have hbA : b ∈ ActV g S := mem_actV_iff.mpr ⟨e1, he1S, by rw [hge1]; exact Sym2.mem_mk_right a b⟩
        have hWsub : W ⊆ ActV g S := by
          intro x hx; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hWne : W.Nonempty := ⟨a, by simp [W]⟩
        have hWneq : W ≠ ActV g S := by
          intro h; rw [← h, Finset.card_pair hab] at hCard2; exact hCard2 rfl
        have hSubA : ({e1, e2} : Finset E) ⊆ Star g S a := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_star_iff.mpr ⟨he1S, by rw [hge1]; exact Sym2.mem_mk_left a b⟩
          · exact mem_star_iff.mpr ⟨he2S, by rw [hge2]; exact Sym2.mem_mk_left a b⟩
        have hSubB : ({e1, e2} : Finset E) ⊆ Star g S b := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_star_iff.mpr ⟨he1S, by rw [hge1]; exact Sym2.mem_mk_right a b⟩
          · exact mem_star_iff.mpr ⟨he2S, by rw [hge2]; exact Sym2.mem_mk_right a b⟩
        have hCardSA : (Star g S a \ {e1, e2}).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card hSubA
          have h3 := hCub.2 a haA
          rw [Finset.card_pair he12] at h; omega
        have hCardSB : (Star g S b \ {e1, e2}).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card hSubB
          have h3 := hCub.2 b hbA
          rw [Finset.card_pair he12] at h; omega
        obtain ⟨f1, hf1Eq⟩ := Finset.card_eq_one.mp hCardSA
        obtain ⟨f2, hf2Eq⟩ := Finset.card_eq_one.mp hCardSB
        have hf1Mem : f1 ∈ Star g S a \ {e1, e2} := hf1Eq.symm ▸ by simp
        have hf2Mem : f2 ∈ Star g S b \ {e1, e2} := hf2Eq.symm ▸ by simp
        have hf1St : f1 ∈ Star g S a := (Finset.mem_sdiff.mp hf1Mem).1
        have hf2St : f2 ∈ Star g S b := (Finset.mem_sdiff.mp hf2Mem).1
        have hf1Not12 : f1 ∉ ({e1, e2} : Finset E) := (Finset.mem_sdiff.mp hf1Mem).2
        have hf2Not12 : f2 ∉ ({e1, e2} : Finset E) := (Finset.mem_sdiff.mp hf2Mem).2
        have hStarA : Star g S a = {e1, e2, f1} := by
          ext x
          by_cases hx : x ∈ ({e1, e2} : Finset E)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact ⟨fun _ => Or.inl rfl, fun _ => hSubA (by simp)⟩
            · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hSubA (by simp)⟩
          · constructor
            · intro hxSt
              have : x ∈ Star g S a \ {e1, e2} := Finset.mem_sdiff.mpr ⟨hxSt, hx⟩
              rw [hf1Eq, Finset.mem_singleton] at this
              simp [this]
            · intro hxIn
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxIn
              rcases hxIn with rfl | rfl | rfl
              · exact absurd (Or.inl rfl) hx
              · exact absurd (Or.inr rfl) hx
              · exact hf1St
        have hStarB : Star g S b = {e1, e2, f2} := by
          ext x
          by_cases hx : x ∈ ({e1, e2} : Finset E)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact ⟨fun _ => Or.inl rfl, fun _ => hSubB (by simp)⟩
            · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hSubB (by simp)⟩
          · constructor
            · intro hxSt
              have : x ∈ Star g S b \ {e1, e2} := Finset.mem_sdiff.mpr ⟨hxSt, hx⟩
              rw [hf2Eq, Finset.mem_singleton] at this
              simp [this]
            · intro hxIn
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxIn
              rcases hxIn with rfl | rfl | rfl
              · exact absurd (Or.inl rfl) hx
              · exact absurd (Or.inr rfl) hx
              · exact hf2St
        obtain ⟨v1, hv1a, hf1g⟩ := sym2_other_endpoint (hLoop f1) (mem_star_iff.mp hf1St).2
        obtain ⟨v2, hv2b, hf2g⟩ := sym2_other_endpoint (hLoop f2) (mem_star_iff.mp hf2St).2
        have hv1NotW : v1 ∉ W := by
          intro hv1W
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv1W
          rcases hv1W with h | h
          · exact hv1a h
          · have hf1InB : f1 ∈ Star g S b := mem_star_iff.mpr ⟨(mem_star_iff.mp hf1St).1,
              by rw [hf1g, h]; exact Sym2.mem_mk_right a b⟩
            have hf1Eq2 : f1 = f2 := by
              rw [hStarB, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf1InB
              rcases hf1InB with rfl | rfl | rfl
              · exact absurd (by simp) hf1Not12
              · exact absurd (by simp) hf1Not12
              · rfl
            obtain ⟨ec, hecCut⟩ := hConn.2 W hWsub hWne hWneq
            have hec' := mem_cut_iff.mp hecCut
            obtain ⟨u, huW, hue⟩ := hec'.2.1
            obtain ⟨z, hzNotW, hze⟩ := hec'.2.2
            have hecIn : ec ∈ ({e1, e2, f1} : Finset E) := by
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at huW
              rcases huW with hu | hu
              · rw [hu] at hue; exact hStarA ▸ mem_star_iff.mpr ⟨hec'.1, hue⟩
              · rw [hu] at hue; rw [hf1Eq2]; exact hStarB ▸ mem_star_iff.mpr ⟨hec'.1, hue⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hecIn
            rcases hecIn with rfl | rfl | rfl
            · rw [hge1, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact hzNotW (by simp [W])
            · rw [hge2, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact hzNotW (by simp [W])
            · rw [hf1g, h, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact hzNotW (by simp [W])
        have hv2NotW : v2 ∉ W := by
          intro hv2W
          simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv2W
          rcases hv2W with h | h
          · have hf2InA : f2 ∈ Star g S a := mem_star_iff.mpr ⟨(mem_star_iff.mp hf2St).1,
              by rw [hf2g, h]; exact Sym2.mem_mk_right b a⟩
            rw [hStarA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf2InA
            rcases hf2InA with rfl | rfl | rfl
            · exact absurd (by simp) hf2Not12
            · exact absurd (by simp) hf2Not12
            · exact hv1NotW (by
                have heq : s(a, v1) = s(b, a) := hf1g.symm.trans (hf2g.trans (by rw [h]))
                rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd h1 hab
                · rw [h2]; simp [W])
          · exact hv2b h
        have hf12 : f1 ≠ f2 := by
          intro h; subst h
          have heq : s(a, v1) = s(b, v2) := hf1g.symm.trans hf2g
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab h1
          · exact hv2NotW (by rw [← h1]; simp [W])
        have hCutW : Cut g S W = {f1, f2} := by
          ext e
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro heCut
            have he' := mem_cut_iff.mp heCut
            obtain ⟨u, huW, hue⟩ := he'.2.1
            obtain ⟨z, hzNotW, hze⟩ := he'.2.2
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at huW
            rcases huW with hu | hu
            · rw [hu] at hue
              have hm : e ∈ Star g S a := mem_star_iff.mpr ⟨he'.1, hue⟩
              rw [hStarA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · rw [hge1, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact absurd (by simp [W]) hzNotW
              · rw [hge2, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact absurd (by simp [W]) hzNotW
              · exact Or.inl rfl
            · rw [hu] at hue
              have hm : e ∈ Star g S b := mem_star_iff.mpr ⟨he'.1, hue⟩
              rw [hStarB, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · rw [hge1, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact absurd (by simp [W]) hzNotW
              · rw [hge2, Sym2.mem_iff] at hze; rcases hze with rfl | rfl <;> exact absurd (by simp [W]) hzNotW
              · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact mem_cut_iff.mpr ⟨(mem_star_iff.mp hf1St).1,
                ⟨a, by simp [W], by rw [hf1g]; exact Sym2.mem_mk_left a v1⟩,
                ⟨v1, hv1NotW, by rw [hf1g]; exact Sym2.mem_mk_right a v1⟩⟩
            · exact mem_cut_iff.mpr ⟨(mem_star_iff.mp hf2St).1,
                ⟨b, by simp [W], by rw [hf2g]; exact Sym2.mem_mk_left b v2⟩,
                ⟨v2, hv2NotW, by rw [hf2g]; exact Sym2.mem_mk_right b v2⟩⟩
        have hv12 : v1 ≠ v2 := by
          intro h; subst h
          let W3 : Finset V := insert v1 W
          have hv1A : v1 ∈ ActV g S := mem_actV_iff.mpr ⟨f1, (mem_star_iff.mp hf1St).1,
            by rw [hf1g]; exact Sym2.mem_mk_right a v1⟩
          have hW3sub : W3 ⊆ ActV g S := Finset.insert_subset hv1A hWsub
          have hW3card : W3.card = 3 := by rw [Finset.card_insert_of_notMem hv1NotW, Finset.card_pair hab]
          have hW3neq : W3 ≠ ActV g S := by
            intro hEq; obtain ⟨m, hm⟩ := hEven; rw [← hEq, hW3card] at hm; omega
          have hSubV1 : ({f1, f2} : Finset E) ⊆ Star g S v1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_star_iff.mpr ⟨(mem_star_iff.mp hf1St).1, by rw [hf1g]; exact Sym2.mem_mk_right a v1⟩
            · exact mem_star_iff.mpr ⟨(mem_star_iff.mp hf2St).1, by rw [hf2g]; exact Sym2.mem_mk_right b v1⟩
          have hCardSV1 : (Star g S v1 \ {f1, f2}).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hSubV1
            have h3 := hCub.2 v1 hv1A
            rw [Finset.card_pair hf12] at h; omega
          obtain ⟨f3, hf3Eq⟩ := Finset.card_eq_one.mp hCardSV1
          have hCut3Sub : Cut g S W3 ⊆ {f3} := by
            intro e heCut
            have he' := mem_cut_iff.mp heCut
            obtain ⟨u, huW3, hue⟩ := he'.2.1
            obtain ⟨z, hzNotW3, hze⟩ := he'.2.2
            have hzNotW : z ∉ W := fun h => hzNotW3 (Finset.mem_insert_of_mem h)
            rcases Finset.mem_insert.mp huW3 with hu | huW
            · rw [hu] at hue
              have hm : e ∈ Star g S v1 := mem_star_iff.mpr ⟨he'.1, hue⟩
              have hNot12 : e ∉ ({f1, f2} : Finset E) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨?_, ?_⟩
                · intro h; subst h; rw [hf1g, Sym2.mem_iff] at hze
                  rcases hze with hz | hz
                  · exact hzNotW (by rw [hz]; simp [W])
                  · exact hzNotW3 (by rw [hz]; exact Finset.mem_insert_self v1 W)
                · intro h; subst h; rw [hf2g, Sym2.mem_iff] at hze
                  rcases hze with hz | hz
                  · exact hzNotW (by rw [hz]; simp [W])
                  · exact hzNotW3 (by rw [hz]; exact Finset.mem_insert_self v1 W)
              exact hf3Eq ▸ Finset.mem_sdiff.mpr ⟨hm, hNot12⟩
            · have heCutW : e ∈ Cut g S W := mem_cut_iff.mpr ⟨he'.1, ⟨u, huW, hue⟩, ⟨z, hzNotW, hze⟩⟩
              rw [hCutW, Finset.mem_insert, Finset.mem_singleton] at heCutW
              rcases heCutW with rfl | rfl
              · rw [hf1g, Sym2.mem_iff] at hze
                rcases hze with hz | hz
                · exact absurd (by rw [hz]; simp [W]) hzNotW
                · exact absurd (by rw [hz]; exact Finset.mem_insert_self v1 W) hzNotW3
              · rw [hf2g, Sym2.mem_iff] at hze
                rcases hze with hz | hz
                · exact absurd (by rw [hz]; simp [W]) hzNotW
                · exact absurd (by rw [hz]; exact Finset.mem_insert_self v1 W) hzNotW3
          have hCut3Ne := hConn.2 W3 hW3sub ⟨v1, Finset.mem_insert_self _ _⟩ hW3neq
          have hCut3Eq : Cut g S W3 = {f3} :=
            Finset.eq_of_subset_of_card_le hCut3Sub (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr hCut3Ne)
          exact hNoBridge W3 hW3sub (by rw [hCut3Eq, Finset.card_singleton])
        -- Invoke Split2!
        let g1 := Function.update g f1 s(a, b)
        let S1 := insert f1 (Ind g S W)
        let g2 := Function.update g f2 s(v1, v2)
        let S2 := insert f2 (Ind g S (ActV g S \ W))
        have hSp2 : Split2 g S g1 S1 g2 S2 :=
          ⟨W, hWsub, hWne, hWneq, f1, f2, hf12, hCutW, a, b, v1, v2,
            by simp [W], by simp [W], hv1NotW, hv2NotW, hab, hv12, hf1g, hf2g, rfl, rfl, rfl, rfl⟩
        have hRes := hSplit2Mul g S g1 S1 g2 S2 hLoop hConn hNoBridge hCub hSp2
        rcases hRes with ⟨hL1, _, _, hC1, _, hL2, hCo2, hNB2, hC2, hLt2, hCardMul, hSigMul⟩
        have hAct1Card : (ActV g1 S1).card = 2 := by
          have hEq : ActV g1 S1 = W := by
            ext x
            constructor
            · intro hx
              obtain ⟨e, heS1, hxe⟩ := mem_actV_iff.mp hx
              rcases Finset.mem_insert.mp heS1 with rfl | heInd
              · simp only [g1, Function.update_self, Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl <;> simp [W]
              · have hne1 : e ≠ f1 := fun h => hv1NotW ((mem_ind_iff.mp (h ▸ heInd)).2 v1
                  (by rw [hf1g]; exact Sym2.mem_mk_right a v1))
                simp only [g1, Function.update_of_ne hne1] at hxe
                exact (mem_ind_iff.mp heInd).2 x hxe
            · intro hxW
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hxW
              rcases hxW with hx | hx
              · rw [hx]; exact mem_actV_iff.mpr ⟨f1, Finset.mem_insert_self _ _, by simp only [g1, Function.update_self]; exact Sym2.mem_mk_left a b⟩
              · rw [hx]; exact mem_actV_iff.mpr ⟨f1, Finset.mem_insert_self _ _, by simp only [g1, Function.update_self]; exact Sym2.mem_mk_right a b⟩
          rw [hEq, Finset.card_pair hab]
        obtain ⟨_, ρ1, hRot1, hSig1Ne⟩ := order2_bip_and_sig hL1 hC1 hAct1Card
        have hPl2 : Plain g2 S2 3 := by
          have hPos : 0 < (Col3 g S).card := Finset.card_pos.mpr (col3_nonempty_of_plain hPl)
          have hPos2 : 0 < (Col3 g2 S2).card := by
            by_contra h0
            have hz : (Col3 g2 S2).card = 0 := by omega
            rw [hz, mul_zero] at hCardMul; omega
          exact plain_of_col3_nonempty (Finset.card_pos.mp hPos2)
        have hIH := ih (ActV g2 S2).card (hCard ▸ hLt2) (by omega) g2 S2 hL2 hCo2 hNB2 hC2 hPl2 rfl
        rcases hIH with hBip2 | hSig2
        · left
          obtain ⟨p2, hp2⟩ := hBip2
          have hp2v12 : p2 v1 ≠ p2 v2 :=
            hp2 f2 (Finset.mem_insert_self _ _) v1 (by simp only [g2, Function.update_self]; exact Sym2.mem_mk_left v1 v2)
              v2 (by simp only [g2, Function.update_self]; exact Sym2.mem_mk_right v1 v2) hv12
          let p : V → Bool := fun x => if x = a then !p2 v1 else if x = b then !p2 v2 else p2 x
          refine ⟨p, fun e heS u hu v hv huv => ?_⟩
          by_cases heInd2 : e ∈ Ind g S (ActV g S \ W)
          · have hne2 : e ≠ f2 := fun h => by
              have hb := (mem_ind_iff.mp (h ▸ heInd2)).2 b (by rw [hf2g]; exact Sym2.mem_mk_left b v2)
              exact (Finset.mem_sdiff.mp hb).2 (by simp [W])
            have huNotW : u ∉ W := (Finset.mem_sdiff.mp ((mem_ind_iff.mp heInd2).2 u hu)).2
            have hvNotW : v ∉ W := (Finset.mem_sdiff.mp ((mem_ind_iff.mp heInd2).2 v hv)).2
            have hua : u ≠ a := fun h => huNotW (by simp [W, h])
            have hub : u ≠ b := fun h => huNotW (by simp [W, h])
            have hva : v ≠ a := fun h => hvNotW (by simp [W, h])
            have hvb : v ≠ b := fun h => hvNotW (by simp [W, h])
            simp only [p, hua, hub, hva, hvb, ↓reduceIte]
            exact hp2 e (Finset.mem_insert_of_mem heInd2) u (by simp only [g2, Function.update_of_ne hne2]; exact hu)
              v (by simp only [g2, Function.update_of_ne hne2]; exact hv) huv
          · have heInAB : e = e1 ∨ e = e2 ∨ e = f1 ∨ e = f2 := by
              have hExW : ∃ w ∈ W, w ∈ g e := by
                by_contra hNoW
                push Not at hNoW
                apply heInd2
                exact mem_ind_iff.mpr ⟨heS, fun w hw =>
                  Finset.mem_sdiff.mpr ⟨mem_actV_iff.mpr ⟨e, heS, hw⟩, fun hwW => hNoW w hwW hw⟩⟩
              obtain ⟨w, hwW, hwe⟩ := hExW
              simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
              rcases hwW with hw | hw
              · rw [hw] at hwe
                have hm : e ∈ Star g S a := mem_star_iff.mpr ⟨heS, hwe⟩
                rw [hStarA, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · rw [hw] at hwe
                have hm : e ∈ Star g S b := mem_star_iff.mpr ⟨heS, hwe⟩
                rw [hStarB, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr rfl))
            have hv1a' : v1 ≠ a := fun h => hv1NotW (by simp [W, h])
            have hv1b' : v1 ≠ b := fun h => hv1NotW (by simp [W, h])
            have hv2a' : v2 ≠ a := fun h => hv2NotW (by simp [W, h])
            have hv2b' : v2 ≠ b := fun h => hv2NotW (by simp [W, h])
            rcases heInAB with rfl | rfl | rfl | rfl
            · rw [hge1, Sym2.mem_iff] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · simp [p, hab.symm, hp2v12]
              · simp [p, hab.symm, hp2v12.symm]
              · exact absurd rfl huv
            · rw [hge2, Sym2.mem_iff] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · simp [p, hab.symm, hp2v12]
              · simp [p, hab.symm, hp2v12.symm]
              · exact absurd rfl huv
            · rw [hf1g, Sym2.mem_iff] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · simp [p, hv1a', hv1b']
              · simp [p, hv1a', hv1b']
              · exact absurd rfl huv
            · rw [hf2g, Sym2.mem_iff] at hu hv
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · simp [p, hab.symm, hv2a', hv2b']
              · simp [p, hab.symm, hv2a', hv2b']
              · exact absurd rfl huv
        · right
          intro ρ hRot
          obtain ⟨ρ2, hRot2⟩ := exists_rot_of_cubic hC2
          have hSig2Ne := hSig2 ρ2 hRot2
          have hMul := hSigMul ρ ρ1 ρ2 hRot hRot1 hRot2
          intro h0
          rw [h0, Int.natAbs_zero, mul_zero] at hMul
          rcases Nat.mul_eq_zero.mp hMul.symm with h1 | h2
          · exact hSig1Ne (Int.natAbs_eq_zero.mp h1)
          · exact hSig2Ne (Int.natAbs_eq_zero.mp h2)
      · -- Simple multigraph with (ActV g S).card ∈ {4, 6}!
        push Not at hDigon
        have h4or6 : (ActV g S).card = 4 ∨ (ActV g S).card = 6 := by
          obtain ⟨m, hm⟩ := hEven; omega
        rcases h4or6 with hCard4 | hCard6
        · exact Or.inr (simple_order4_sig hLoop hCub hPl hDigon hCard4)
        · exact simple_order6_bip_or_sig hLoop hCub hPl hDigon hCard6

end

end CubicOrderSixAux

theorem Conjectures.ListEdgeColouring.CubicOrderSixMultigraphExhaustion : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let NoBridge : SetE → Prop := fun S => ∀ W ⊆ ActV S, (Cut S W).card ≠ 1
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    let Cubic : SetE → Prop := fun S => S.Nonempty ∧ ∀ v ∈ ActV S, (Star S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : SetE → Finset (E → Fin 3) := fun S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f)
    let Rot : SetE → (V → Fin 3 → E) → Prop := fun S ρ => ∀ v ∈ ActV S, Finset.univ.image (ρ v) = Star S v
    let ColSgn : SetE → (V → Fin 3 → E) → (E → Fin 3) → ℤ := fun S ρ c => ∏ v ∈ ActV S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let SigSum : SetE → (V → Fin 3 → E) → ℤ := fun S ρ => ∑ c ∈ Col3 S, ColSgn S ρ c
    (Loop → ∀ (S : SetE), Conn S → NoBridge S → Cubic S → Plain S 3 → (ActV S).card ≤ 6 →
      (Bip S ∨ ∀ ρ, Rot S ρ → SigSum S ρ ≠ 0) ∧ (∀ L, Exact S 3 L → Sol S L))) := by
  classical
  intro V E _ ends
  dsimp only
  intro hLoop S hConn hNoBridge hCub hPl hLe6
  -- Bridge all Finset predicates between classical and CubicOrderSixAux cleanly via ext
  have hActVEq : ∀ (g : E → Sym2 V) (T : Finset E),
      T.biUnion (fun e => (g e).toFinset) = CubicOrderSixAux.ActV g T := by
    intro g T; ext v; simp [CubicOrderSixAux.ActV, Sym2.mem_toFinset]
  have hStarEq : ∀ (g : E → Sym2 V) (T : Finset E) (v : V),
      T.filter (fun e => v ∈ g e) = CubicOrderSixAux.Star g T v := by
    intro g T v; ext e; simp [CubicOrderSixAux.Star]
  have hCutEq : ∀ (g : E → Sym2 V) (T : Finset E) (W : Finset V),
      T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e) = CubicOrderSixAux.Cut g T W := by
    intro g T W; ext e; simp [CubicOrderSixAux.Cut]
  have hIndEq : ∀ (g : E → Sym2 V) (T : Finset E) (W : Finset V),
      T.filter (fun e => ∀ v ∈ g e, v ∈ W) = CubicOrderSixAux.Ind g T W := by
    intro g T W; ext e; simp [CubicOrderSixAux.Ind]
  have hCol3Eq : ∀ (g : E → Sym2 V) (T : Finset E),
      Finset.univ.filter (fun c : E → Fin 3 =>
        (∀ e, e ∉ T → c e = 0) ∧ ∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f) → c e ≠ c f) =
      CubicOrderSixAux.Col3 g T := by
    intro g T; ext c; simp [CubicOrderSixAux.Col3, CubicOrderSixAux.Adj]
  have hSigEq : ∀ (g : E → Sym2 V) (T : Finset E) (ρ : V → Fin 3 → E),
      (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
          (∀ e, e ∉ T → c e = 0) ∧ ∀ e ∈ T, ∀ f ∈ T, (e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f) → c e ≠ c f),
        ∏ v ∈ T.biUnion (fun e => (g e).toFinset),
          if c (ρ v 0) + 1 = c (ρ v 1) ∧ c (ρ v 1) + 1 = c (ρ v 2) then (1 : ℤ) else -1) =
      CubicOrderSixAux.SigSum g T ρ := by
    intro g T ρ; rw [hCol3Eq g T, hActVEq g T]; rfl
  have hConnIff : ∀ (g : E → Sym2 V) (T : Finset E),
      (T.Nonempty ∧ ∀ W ⊆ T.biUnion (fun e => (g e).toFinset), W.Nonempty →
        W ≠ T.biUnion (fun e => (g e).toFinset) →
        (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).Nonempty) ↔
      CubicOrderSixAux.Conn g T := by
    intro g T; simp only [CubicOrderSixAux.Conn, hActVEq g T, hCutEq g T]
  have hNoBridgeIff : ∀ (g : E → Sym2 V) (T : Finset E),
      (∀ W ⊆ T.biUnion (fun e => (g e).toFinset),
        (T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)).card ≠ 1) ↔
      CubicOrderSixAux.NoBridge g T := by
    intro g T; simp only [CubicOrderSixAux.NoBridge, hActVEq g T, hCutEq g T]
  have hCubIff : ∀ (g : E → Sym2 V) (T : Finset E),
      (T.Nonempty ∧ ∀ v ∈ T.biUnion (fun e => (g e).toFinset), (T.filter (fun e => v ∈ g e)).card = 3) ↔
      CubicOrderSixAux.Cubic g T := by
    intro g T; simp only [CubicOrderSixAux.Cubic, hActVEq g T, hStarEq g T]
  have hRotIff : ∀ (g : E → Sym2 V) (T : Finset E) (ρ : V → Fin 3 → E),
      (∀ v ∈ T.biUnion (fun e => (g e).toFinset), Finset.univ.image (ρ v) = T.filter (fun e => v ∈ g e)) ↔
      CubicOrderSixAux.Rot g T ρ := by
    intro g T ρ; simp only [CubicOrderSixAux.Rot, hActVEq g T, hStarEq g T]
  -- Bridge Split2 from proved CubicCutSigmaMultiplicativity
  have hSplit2Mul : ∀ (g : E → Sym2 V) (T : Finset E) (g1 : E → Sym2 V) (S1 : Finset E)
      (g2 : E → Sym2 V) (S2 : Finset E),
      CubicOrderSixAux.Loop g → CubicOrderSixAux.Conn g T →
      CubicOrderSixAux.NoBridge g T → CubicOrderSixAux.Cubic g T →
      CubicOrderSixAux.Split2 g T g1 S1 g2 S2 →
      CubicOrderSixAux.Loop g1 ∧ CubicOrderSixAux.Conn g1 S1 ∧
      CubicOrderSixAux.NoBridge g1 S1 ∧ CubicOrderSixAux.Cubic g1 S1 ∧
      (CubicOrderSixAux.ActV g1 S1).card < (CubicOrderSixAux.ActV g T).card ∧
      CubicOrderSixAux.Loop g2 ∧ CubicOrderSixAux.Conn g2 S2 ∧
      CubicOrderSixAux.NoBridge g2 S2 ∧ CubicOrderSixAux.Cubic g2 S2 ∧
      (CubicOrderSixAux.ActV g2 S2).card < (CubicOrderSixAux.ActV g T).card ∧
      3 * (CubicOrderSixAux.Col3 g T).card =
        (CubicOrderSixAux.Col3 g1 S1).card * (CubicOrderSixAux.Col3 g2 S2).card ∧
      ∀ ρ ρ1 ρ2, CubicOrderSixAux.Rot g T ρ → CubicOrderSixAux.Rot g1 S1 ρ1 →
        CubicOrderSixAux.Rot g2 S2 ρ2 →
        3 * (CubicOrderSixAux.SigSum g T ρ).natAbs =
          (CubicOrderSixAux.SigSum g1 S1 ρ1).natAbs * (CubicOrderSixAux.SigSum g2 S2 ρ2).natAbs := by
    intro g T g1 S1 g2 S2 hL hCo hNB hCu hSp
    have hCCS := (Conjectures.ListEdgeColouring.CubicCutSigmaMultiplicativity V E).1
    dsimp only at hCCS
    have hSp' :
        ∃ W ⊆ T.biUnion (fun e => (g e).toFinset), W.Nonempty ∧
          W ≠ T.biUnion (fun e => (g e).toFinset) ∧
          ∃ f1 f2, f1 ≠ f2 ∧
            T.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e) = {f1, f2} ∧
            ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧
              g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
              g1 = Function.update g f1 s(u1, u2) ∧
              S1 = insert f1 (T.filter (fun e => ∀ v ∈ g e, v ∈ W)) ∧
              g2 = Function.update g f2 s(v1, v2) ∧
              S2 = insert f2 (T.filter (fun e => ∀ v ∈ g e, v ∈ T.biUnion (fun e => (g e).toFinset) \ W)) := by
      simp only [hActVEq g T, hCutEq g T, hIndEq g T]
      exact hSp
    have hRes := hCCS g T g1 S1 g2 S2 hL ((hConnIff g T).mpr hCo)
      ((hNoBridgeIff g T).mpr hNB) ((hCubIff g T).mpr hCu) hSp'
    rcases hRes with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩
    refine ⟨r1, (hConnIff g1 S1).mp r2, (hNoBridgeIff g1 S1).mp r3, (hCubIff g1 S1).mp r4,
      by rw [← hActVEq g1 S1, ← hActVEq g T]; exact r5,
      r6, (hConnIff g2 S2).mp r7, (hNoBridgeIff g2 S2).mp r8, (hCubIff g2 S2).mp r9,
      by rw [← hActVEq g2 S2, ← hActVEq g T]; exact r10,
      by rw [← hCol3Eq g T, ← hCol3Eq g1 S1, ← hCol3Eq g2 S2]; exact r11, ?_⟩
    intro ρ ρ1 ρ2 hR hR1 hR2
    have hM := r12 ρ ρ1 ρ2 ((hRotIff g T ρ).mpr hR) ((hRotIff g1 S1 ρ1).mpr hR1) ((hRotIff g2 S2 ρ2).mpr hR2)
    rw [← hSigEq g T ρ, ← hSigEq g1 S1 ρ1, ← hSigEq g2 S2 ρ2]
    exact hM
  have hCore := CubicOrderSixAux.order_six_core hSplit2Mul (CubicOrderSixAux.ActV ends S).card
    (by rw [← hActVEq ends S]; exact hLe6) ends S hLoop
    ((hConnIff ends S).mp hConn) ((hNoBridgeIff ends S).mp hNoBridge) ((hCubIff ends S).mp hCub) hPl rfl
  have hMain1 :
      (∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v) ∨
      ∀ ρ : V → Fin 3 → E, (∀ v ∈ S.biUnion (fun e => (ends e).toFinset), Finset.univ.image (ρ v) = S.filter (fun e => v ∈ ends e)) →
        (∑ c ∈ Finset.univ.filter (fun c : E → Fin 3 =>
            (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f) → c e ≠ c f),
          ∏ v ∈ S.biUnion (fun e => (ends e).toFinset),
            if c (ρ v 0) + 1 = c (ρ v 1) ∧ c (ρ v 1) + 1 = c (ρ v 2) then (1 : ℤ) else -1) ≠ 0 := by
    rcases hCore with hBip | hSig
    · exact Or.inl hBip
    · refine Or.inr (fun ρ hR => ?_)
      rw [hSigEq ends S ρ]
      exact hSig ρ ((hRotIff ends S ρ).mp hR)
  refine ⟨hMain1, ?_⟩
  intro L hExact
  rcases hMain1 with hBip | hSig
  · exact Conjectures.ListEdgeColouring.GalvinBipartiteMultigraphs V E ends hLoop S 3 L hBip hExact (Or.inl hPl)
  · obtain ⟨ρ, hRot'⟩ := CubicOrderSixAux.exists_rot_of_cubic ((hCubIff ends S).mp hCub)
    have hRot := (hRotIff ends S ρ).mpr hRot'
    exact Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination V E ends hLoop S L hCub hExact
      (Or.inl ⟨ρ, hRot, hSig ρ hRot⟩)
