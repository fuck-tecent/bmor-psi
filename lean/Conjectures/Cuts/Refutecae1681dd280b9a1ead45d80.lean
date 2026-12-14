import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Expansion
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Frequencies
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Graphs
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Letters
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Packing
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Sampling
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Selection
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Separation
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Supply

/-
A refutation of the first question of Erdős 611.

There are 32 sheets of rows and one sheet of resources. A label has a footprint on
the rows. In each controller context it offers at most one dyadic block. Uniform
expansion and a packing argument give simultaneous disjoint choices for a small test.
The two colors of each selected pair exclude every tested label that remains active.
In the other direction, the overlap estimate forces every maximal compatible family
to contain many rows. All constants are chosen before the height tends to infinity.
-/

open Finset
namespace E611

def HasPools : Prop :=
  ∀ β : ℝ, 0 < β → ∃ q : ℕ, 0 < q ∧
    ∀ {J m d : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
      (D : Device J m d L), LetterBound J L →
      Fintype.card (Ctx L) ≤ 2^height J m ∧
      ∃ P : Catalog D (q * 2^height J m), P.reliable β

theorem hasPools (hw : HasWeights) (hc : HasCellCount) (hp : HasCouples) : HasPools := by
  intro β hβ
  obtain ⟨K,hK,hcard⟩ := hc
  obtain ⟨q,hq,h⟩ := hp K β hK hβ
  refine ⟨q,hq,?_⟩
  intro J m d L _ _ D hb
  obtain ⟨hn,hv,hc⟩ := hcard hb
  refine ⟨hc,?_⟩
  obtain ⟨w,hw'⟩ := hw D
  let inst : ∀ s : Slot J m, Nonempty (Pos J s.1) :=
    fun s => ⟨⟨0,Nat.mul_pos (by decide) (unit_pos _ _)⟩⟩
  let N := 2^height J m
  have h₁ : (Fintype.card (Cell J L) : ℝ) ≤ K * N := by
    unfold N
    push_cast
    exact hn
  have h₂ : (∑ z : Cell J L, Real.sqrt (freq z)) ≤ K * Real.sqrt N := by
    unfold N
    push_cast
    exact hv
  have aux (e : Dir d) := h N (by unfold N; positivity) (Label J L) (Cell J L)
    (fun b => offers D (shade e b)) freq hit w (fun b => hw' _) h₁ h₂
  choose r link hrl using aux
  let P : Catalog D (q * N) := {
    draw := fun t => r (t.1,t.2.1) t.2.2
    link := link
    legal := fun e => (hrl e).1 }
  exact ⟨P, fun e => (hrl e).2⟩

def effort (d : ℕ) : ℕ := (32*d)^2 + 128*(32 * (1 + d*d))

def rate (A : ℕ) : ℕ := 128 + 2^A

def threshold (A : ℕ) : ℕ := 128 * (2 + 2^A)

theorem choose_beta (d R : ℕ) :
    ∃ β : ℝ, 0 < β ∧ 4 * 32 * (d:ℝ) * R * β ≤ 1 := by
  have h : 0 < 4 * 32 * (d:ℝ) * R + 1 := by positivity
  refine ⟨1 / (4 * 32 * (d:ℝ) * R + 1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ h]
  linarith

theorem dir_budget {d J : ℕ} (m : ℕ) (hj : 56*effort d ≤ J) :
    (Fintype.card (Dir d) : ℝ)^2 * budget J m ≤ 2^height J m := by
  have hd : Fintype.card (Dir d) = 32*d := by simp [Dir,Sheet]
  rw [hd,← Nat.cast_pow]
  exact budget_small _ _ _ ((Nat.mul_le_mul_left 56 (Nat.le_add_right _ _)).trans hj)

theorem ban_budget {d J m : ℕ} {L : Fin m → Type}
    (D : Device J m d L) (c : Ctx L) (hj : 56*effort d ≤ J) {Z : Finset (Row (height J m))}
    (hz : Z.card ≤ 32 * (1+d*d) * (marked D c).card) :
    128 * Z.card ≤ 2^height J m := by
  have h₁ : 56 * (128 * (32 * (1+d*d))) ≤ J :=
    (Nat.mul_le_mul_left 56 (Nat.le_add_left _ _)).trans hj
  have h₂ := budget_small _ _ m h₁
  have h₃ := (mul_le_mul_of_nonneg_left (marked_budget D c)
    (Nat.cast_nonneg (α := ℝ) (128 * (32 * (1+d*d))))).trans h₂
  have h₄ : 128 * (32 * (1+d*d)) * (marked D c).card ≤ 2^height J m := by
    exact_mod_cast h₃
  rw [mul_assoc] at h₄
  exact (Nat.mul_le_mul_left _ hz).trans h₄

theorem rate_patch {A H u : ℕ} (h : rate A * u ≤ 2^H) : u < 2^(H-A) := by
  by_contra! hu
  have hp : 2^H < rate A * 2^(H-A) := by
    calc
      2^H ≤ 2^(A+(H-A)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2^A * 2^(H-A) := pow_add _ _ _
      _ < rate A * 2^(H-A) := Nat.mul_lt_mul_of_pos_right (by unfold rate; omega) (by positivity)
  exact hp.not_ge ((Nat.mul_le_mul_left _ hu).trans h)

theorem threshold_big (A : ℕ) : 4 ≤ threshold A := by
  exact le_trans (by decide : 4 ≤ 128*2) (Nat.mul_le_mul_left 128 (Nat.le_add_right 2 (2^A)))

theorem fits {A H u y w z v n : ℕ} (ht : threshold A * n ≤ 2^H)
    (hu : rate A * u ≤ 2^H) (hy : y ≤ n) (hw : w ≤ 2*n) (hz : 128*z ≤ 2^H)
    (hv : v ≤ (w+z) + 2*u + 2^A*y) : 16*v ≤ 2^H := by
  have hp : 128*u ≤ 2^H := (Nat.mul_le_mul_right u (Nat.le_add_right 128 (2^A))).trans hu
  have hg := Nat.mul_le_mul_left (2^A) hy
  unfold threshold at ht
  rw [mul_assoc,add_mul] at ht
  omega

theorem graph_size {H d q : ℕ} {U : Type} (h : Nat.card U ≤ 2 * 2^H) :
    Nat.card (Token H d (q*2^H)) + Nat.card U ≤ (32*d*2*(1+q)+2) * 2^H := by
  rw [Nat.card_eq_fintype_card]
  simp only [Token,Ticket,Kind,Sheet,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_sum,card_bits]
  apply (Nat.add_le_add_left h _).trans
  exact le_of_eq (by ring)

end E611

open Finset

namespace E611

theorem Catalog.usable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
    [∀ i, Nonempty (L i)] {D : Device J m d L}
    (hp : HasPacking) (hpr : HasExtra) (hb : HasBan) (ha : HasAccess) (hs : HasSelection)
    (hj : 56 * effort d ≤ J) (hm : 0 < m)
    (p : Fin d → Equiv.Perm (Bits (height J m))) (hp₁ : ∀ i, Preserves (p i))
    (hp₂ : Expands p) (P : Catalog D M) {U : Type} (ctrl : U → Ctx L)
    (hctrl : ∀ X : Finset (Token (height J m) d M), X.card ≤ 2^height J m →
      ∀ Y : Finset U, 4 * Y.card ≤ 2^height J m →
        ∃ k : U, k ∉ Y ∧ rate (unitSize J 0) * (P.patch X (ctrl k)).card ≤ 2^height J m) :
    (P.board p ctrl).Usable (threshold (unitSize J 0)) := by
  let A := unitSize J 0
  let H := height J m
  have hA : 0 < A := unit_pos _ _
  have hH : 2*A ≤ H := by
    have := unit_gap J hm
    unfold H height
    change 0 < unitSize J 0 at hA
    unfold A
    omega
  refine ⟨ok_refl _ _, fun _ _ => ok_symm, fun _ _ _ => lights_host,
    fun S hS => coverage hS (dir_budget m hj),?_⟩
  intro n hn X hX Y hY
  have hbound : 4 * n ≤ 2^height J m := (Nat.mul_le_mul_right n (threshold_big _)).trans hn
  obtain ⟨k,hk,hu⟩ := hctrl X (by omega) Y ((Nat.mul_le_mul_left 4 hY).trans hbound)
  refine ⟨k,hk,?_⟩
  intro W hw
  obtain ⟨Z,hZ,hfree⟩ := hb D (ctrl k) hm p hp₁
  have hz' := ban_budget D (ctrl k) hj hZ
  obtain ⟨hholes,hgood⟩ := ha P X
  obtain ⟨S,hvalid,hdisj,hsub,hvol,havoid,htip,hmx⟩ :=
    hpr hA hH (W ∪ Z) (P.patch X (ctrl k)) (Catalog.holes X) (rate_patch hu)
  have hfit := fits hn hu (hholes.trans hX) hw hz' (hvol.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le W Z) _) _))
  obtain ⟨f,hf⟩ := hp p hp₁ hp₂ S (fun x hx => (hvalid x hx).1) hdisj hfit
  have hclean : ∀ x ∈ S, Clean D p (ctrl k) x := by
    intro x hx
    exact hfree x fun y hy hyz => hmx x hx y hy (hyz.trans subset_union_right)
  have hactive : ∀ x ∈ S, P.available X (ctrl k) x (f x) := by
    intro x hx
    apply hgood
    rcases (hvalid _ hx).2 with h|h
    · exact Or.inr ⟨h,fun e => havoid _ hx x h e (Subset.refl _)⟩
    · exact Or.inl ⟨h,htip x hx h⟩
  obtain ⟨R,hR,hRX,hr,hr',he⟩ := hs P p hp₁ X (ctrl k) S f hclean
    (fun x hx => (hvalid _ hx).1) hactive hdisj hf
  have hW : W ⊆ S.biUnion rows := subset_union_left.trans hsub
  exact ⟨R,hR,hRX,hr,hW.trans hr',fun r h => he r (hW h)⟩

theorem hasBoards (hx : HasExpander) (hp : HasPacking) (hd : HasDevice)
    (hpr : HasExtra) (hb : HasBan) (ha : HasAccess) (hs : HasSelection)
    (hpool : HasPools) (hc : HasControl) : HasBoards := by
  obtain ⟨d,hd₀,hp'⟩ := hx
  obtain ⟨J₀,hd'⟩ := hd d
  let J := J₀ + 56*effort d
  have hj : 56*effort d ≤ J := Nat.le_add_left _ _
  let R := rate (unitSize J 0)
  obtain ⟨β,hβ,hsmall⟩ := choose_beta d R
  obtain ⟨q,hq,hq'⟩ := hpool β hβ
  refine ⟨32*d*2*(1+q)+2,threshold (unitSize J 0),by omega,
    lt_of_lt_of_le (by decide) (threshold_big _),?_⟩
  intro M
  let m := M + 1
  let H := height J m
  have hm : 0 < m := Nat.succ_pos _
  have hH : M ≤ 2^H := by
    have hm' : M ≤ J+m := by unfold m; omega
    have hg : J+m < unitSize J m :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    exact ((hm'.trans hg.le).trans (unit_le_height J m)).trans (Nat.lt_two_pow_self : H < 2^H).le
  obtain ⟨L,hL,hL',⟨D⟩,hl⟩ := hd' J (Nat.le_add_right _ _) m
  let instL : ∀ i, Fintype (L i) := hL
  let instNE : ∀ i, Nonempty (L i) := hL'
  obtain ⟨hctx,P,hP⟩ := hq' D hl
  obtain ⟨U,fU,ctrl,hu,hctrl⟩ := hc P hctx R β (by unfold R rate; positivity) hβ hsmall hP
  obtain ⟨p,hp₁,hp₂⟩ := hp' H
  exact ⟨H,hH,Token H d (q*2^H), U, inferInstance, fU, P.board p ctrl,
    graph_size hu,P.usable hp hpr hb ha hs hj hm p hp₁ hp₂ ctrl hctrl⟩

end E611

theorem Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80 : ¬ ((
letI := Classical.propDecidable;
let tau {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset V, T.card = k ∧
    ∀ S : Finset V, 2 ≤ S.card → Maximal (fun U : Finset V => G.IsClique (U : Set V)) S →
      ∃ v ∈ S, v ∈ T};
∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
  (∀ S : Finset (Fin n), Maximal (fun U : Finset (Fin n) => G.IsClique (U : Set (Fin n))) S →
    c * (n : ℝ) ≤ (S.card : ℝ)) →
  (tau G : ℝ) ≤ ε * (n : ℝ)
)) := by
  exact E611.refutation (E611.board_examples (E611.hasBoards E611.hasExpander E611.hasPacking
    E611.hasDevice E611.hasExtra E611.hasBan E611.hasAccess (E611.hasSelection E611.safeUse)
    (E611.hasPools E611.hasWeights E611.hasCellCount (E611.hasCouples E611.hasSampler))
    E611.hasControl))
