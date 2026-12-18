import Mathlib
import Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination

namespace CubicCutSigma

open Finset

private def triSgnC (a b d : Fin 3) : ℤ :=
  if a + 1 = b ∧ b + 1 = d then 1 else -1

private lemma triSgnC_comp :
    ∀ f σ : Fin 3 → Fin 3,
      (∀ a b, f a = f b → a = b) →
      (∀ a b, σ a = σ b → a = b) →
      triSgnC (f (σ 0)) (f (σ 1)) (f (σ 2)) =
        triSgnC (σ 0) (σ 1) (σ 2) * triSgnC (f 0) (f 1) (f 2) := by
  decide

private lemma triSgnC_sq (a b d : Fin 3) : triSgnC a b d * triSgnC a b d = 1 := by
  revert a b d; decide

private lemma triSgnC_flip02 :
    ∀ a b d : Fin 3,
      a ≠ b → a ≠ d → b ≠ d →
      triSgnC (if a = 0 then 2 else if a = 2 then 0 else 1)
              (if b = 0 then 2 else if b = 2 then 0 else 1)
              (if d = 0 then 2 else if d = 2 then 0 else 1) =
        - triSgnC a b d := by
  decide

private lemma triSgnC_abs (a b d : Fin 3) : (triSgnC a b d).natAbs = 1 := by
  revert a b d; decide

section Main

open scoped Classical
noncomputable section

section Defs

variable {V E : Type} [Fintype E]

private abbrev Adj (g : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f

private abbrev Loop (g : E → Sym2 V) : Prop :=
  ∀ e, ¬ (g e).IsDiag

private abbrev Proper (g : E → Sym2 V) (S : Finset E) (c : E → ℕ) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f

private abbrev Sol (g : E → Sym2 V) (S : Finset E) (L : E → Finset ℕ) : Prop :=
  ∃ c, Proper g S c ∧ ∀ e ∈ S, c e ∈ L e

private abbrev Exact (S : Finset E) (k : ℕ) (L : E → Finset ℕ) : Prop :=
  ∀ e ∈ S, (L e).card = k

private abbrev Star (g : E → Sym2 V) (S : Finset E) (v : V) : Finset E :=
  S.filter (fun e => v ∈ g e)

private abbrev ActV (g : E → Sym2 V) (S : Finset E) : Finset V :=
  S.biUnion (fun e => (g e).toFinset)

private abbrev Cut (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset E :=
  S.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)

private abbrev Conn (g : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ W ⊆ ActV g S, W.Nonempty → W ≠ ActV g S → (Cut g S W).Nonempty

private abbrev NoBridge (g : E → Sym2 V) (S : Finset E) : Prop :=
  ∀ W ⊆ ActV g S, (Cut g S W).card ≠ 1

private abbrev Cubic (g : E → Sym2 V) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ v ∈ ActV g S, (Star g S v).card = 3

private abbrev TriSgn (a b d : Fin 3) : ℤ :=
  if a + 1 = b ∧ b + 1 = d then 1 else -1

private lemma triSgn_eq_triSgnC (a b d : Fin 3) : TriSgn a b d = triSgnC a b d := rfl

private abbrev Col3 (g : E → Sym2 V) (S : Finset E) : Finset (E → Fin 3) :=
  Finset.univ.filter (fun c =>
    (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f)

private abbrev Rot (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : Prop :=
  ∀ v ∈ ActV g S, Finset.univ.image (ρ v) = Star g S v

private abbrev ColSgn (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) (c : E → Fin 3) : ℤ :=
  ∏ v ∈ ActV g S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))

private abbrev SigSum (g : E → Sym2 V) (S : Finset E) (ρ : V → Fin 3 → E) : ℤ :=
  ∑ c ∈ Col3 g S, ColSgn g S ρ c

private abbrev Ind (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Finset E :=
  S.filter (fun e => ∀ v ∈ g e, v ∈ W)

private abbrev Cyc (g : E → Sym2 V) (S : Finset E) (W : Finset V) : Prop :=
  ∃ U ⊆ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ (Star g (Ind g S U) v).card

private abbrev C4EC (g : E → Sym2 V) (S : Finset E) : Prop :=
  Conn g S ∧ NoBridge g S ∧
    ∀ W ⊆ ActV g S, Cyc g S W → Cyc g S (ActV g S \ W) → 4 ≤ (Cut g S W).card

private abbrev Split2 (g : E → Sym2 V) (S : Finset E)
    (g1 : E → Sym2 V) (S1 : Finset E) (g2 : E → Sym2 V) (S2 : Finset E) : Prop :=
  ∃ W ⊆ ActV g S, W.Nonempty ∧ W ≠ ActV g S ∧ ∃ f1 f2, f1 ≠ f2 ∧ Cut g S W = {f1, f2} ∧
    ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧
      g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
      g1 = Function.update g f1 s(u1, u2) ∧ S1 = insert f1 (Ind g S W) ∧
      g2 = Function.update g f2 s(v1, v2) ∧ S2 = insert f2 (Ind g S (ActV g S \ W))

private abbrev Split3 (g : E → Sym2 V) (S : Finset E)
    (g1 : E → Sym2 V) (S1 : Finset E) (g2 : E → Sym2 V) (S2 : Finset E) : Prop :=
  (∀ U ⊆ ActV g S, U.Nonempty → U ≠ ActV g S → 3 ≤ (Cut g S U).card) ∧
  ∃ W ⊆ ActV g S, Cyc g S W ∧ Cyc g S (ActV g S \ W) ∧
    ∃ f0 f1 f2, ({f0, f1, f2} : Finset E).card = 3 ∧ Cut g S W = {f0, f1, f2} ∧
    ∃ u0 u1 u2 v0 v1 v2, ({u0, u1, u2} : Finset V) ⊆ W ∧ ({u0, u1, u2} : Finset V).card = 3 ∧
      Disjoint ({v0, v1, v2} : Finset V) W ∧ ({v0, v1, v2} : Finset V).card = 3 ∧
      g f0 = s(u0, v0) ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
      g1 = Function.update (Function.update g f1 s(u1, v0)) f2 s(u2, v0) ∧
      S1 = Ind g S W ∪ {f0, f1, f2} ∧
      g2 = Function.update (Function.update g f1 s(u0, v1)) f2 s(u0, v2) ∧
      S2 = Ind g S (ActV g S \ W) ∪ {f0, f1, f2}

private abbrev GoodBricks (g0 : E → Sym2 V) (S0 : Finset E) : Prop :=
  ∀ Q : (E → Sym2 V) → Finset E → Prop,
    (∀ g S, Loop g → C4EC g S → Cubic g S → (∃ ρ, Rot g S ρ ∧ SigSum g S ρ ≠ 0) → Q g S) →
    (∀ g S g1 S1 g2 S2, Loop g → Conn g S → NoBridge g S → Cubic g S →
      (Split2 g S g1 S1 g2 S2 ∨ Split3 g S g1 S1 g2 S2) → Q g1 S1 → Q g2 S2 → Q g S) →
    Q g0 S0

end Defs

section Basic

variable {V E : Type} [Fintype E]

private lemma sym2_toFinset_eq {a b : V} : (s(a, b) : Sym2 V).toFinset = {a, b} := by
  ext v
  simp [Sym2.mem_toFinset, Sym2.mem_iff]

private lemma sym2_card_two {z : Sym2 V} (hz : ¬ z.IsDiag) : z.toFinset.card = 2 := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hz
    rw [sym2_toFinset_eq, card_pair hab]

private lemma sym2_eq_of_mem {z : Sym2 V} {u v : V} (huv : u ≠ v) (hu : u ∈ z) (hv : v ∈ z) :
    z = s(u, v) := by
  induction z using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (huv rfl).elim

private lemma exists_other_endpoint {z : Sym2 V} (hz : ¬ z.IsDiag) {u : V} (hu : u ∈ z) :
    ∃! v, v ∈ z ∧ v ≠ u := by
  induction z using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hz
    simp only [Sym2.mem_iff] at hu ⊢
    rcases hu with rfl | rfl
    · refine ⟨b, ⟨Or.inr rfl, hab.symm⟩, ?_⟩
      rintro w ⟨rfl | rfl, hwu⟩
      · exact (hwu rfl).elim
      · rfl
    · refine ⟨a, ⟨Or.inl rfl, hab⟩, ?_⟩
      rintro w ⟨rfl | rfl, hwu⟩
      · rfl
      · exact (hwu rfl).elim

private lemma mem_actV_iff {g : E → Sym2 V} {S : Finset E} {v : V} :
    v ∈ ActV g S ↔ ∃ e ∈ S, v ∈ g e := by
  simp [ActV, Sym2.mem_toFinset]

private lemma mem_star_iff {g : E → Sym2 V} {S : Finset E} {v : V} {e : E} :
    e ∈ Star g S v ↔ e ∈ S ∧ v ∈ g e :=
  mem_filter

private lemma cut_sdiff {g : E → Sym2 V} {S : Finset E} {W : Finset V} (hW : W ⊆ ActV g S) :
    Cut g S (ActV g S \ W) = Cut g S W := by
  ext e
  simp only [Cut, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨he, ⟨u, ⟨_, huW⟩, hue⟩, v, hv, hve⟩
    have hvA : v ∈ ActV g S := mem_actV_iff.mpr ⟨e, he, hve⟩
    have hvW : v ∈ W := by_contra fun h => hv ⟨hvA, h⟩
    exact ⟨he, ⟨v, hvW, hve⟩, u, huW, hue⟩
  · rintro ⟨he, ⟨u, huW, hue⟩, v, hvW, hve⟩
    have hvA : v ∈ ActV g S := mem_actV_iff.mpr ⟨e, he, hve⟩
    exact ⟨he, ⟨v, ⟨hvA, hvW⟩, hve⟩, u, fun h => h.2 huW, hue⟩

private lemma ind_disjoint_cut {g : E → Sym2 V} {S : Finset E} {W : Finset V} :
    Disjoint (Ind g S W) (Cut g S W) := by
  rw [disjoint_left]
  intro e heI heC
  obtain ⟨_, _, v, hvW, hve⟩ := mem_filter.mp heC
  exact hvW ((mem_filter.mp heI).2 v hve)

private lemma mem_s_cases {g : E → Sym2 V} {S : Finset E} {W : Finset V} {e : E} (he : e ∈ S) :
    e ∈ Ind g S W ∨ e ∈ Cut g S W ∨ e ∈ Ind g S (ActV g S \ W) := by
  by_cases h1 : ∃ u ∈ W, u ∈ g e
  · by_cases h2 : ∃ v, v ∉ W ∧ v ∈ g e
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨he, h1, h2⟩))
    · refine Or.inl (mem_filter.mpr ⟨he, fun v hv => ?_⟩)
      by_contra hvW
      exact h2 ⟨v, hvW, hv⟩
  · refine Or.inr (Or.inr (mem_filter.mpr ⟨he, fun v hv => mem_sdiff.mpr ⟨?_, ?_⟩⟩))
    · exact mem_actV_iff.mpr ⟨e, he, hv⟩
    · intro hvW
      exact h1 ⟨v, hvW, hv⟩

private lemma cubic_handshake {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S) :
    3 * (ActV g S).card = 2 * S.card := by
  have h1 : ∑ v ∈ ActV g S, (Star g S v).card = 3 * (ActV g S).card := by
    rw [sum_congr rfl (fun v hv => hC.2 v hv), sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v ∈ ActV g S, (Star g S v).card =
      ∑ e ∈ S, ((g e).toFinset ∩ ActV g S).card := by
    calc ∑ v ∈ ActV g S, (Star g S v).card
        = ∑ v ∈ ActV g S, ∑ e ∈ S, (if v ∈ g e then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [Star, card_filter]
      _ = ∑ e ∈ S, ∑ v ∈ ActV g S, (if v ∈ g e then 1 else 0) := sum_comm
      _ = ∑ e ∈ S, ((g e).toFinset ∩ ActV g S).card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]
          congr 1; ext v; simp only [mem_filter, mem_inter, Sym2.mem_toFinset, and_comm]
  have h3 : ∑ e ∈ S, ((g e).toFinset ∩ ActV g S).card = 2 * S.card := by
    have sub : ∀ e ∈ S, (g e).toFinset ∩ ActV g S = (g e).toFinset := by
      intro e he
      rw [inter_eq_left]
      intro v hv
      exact mem_actV_iff.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
    rw [sum_congr rfl (fun e he => by rw [sub e he, sym2_card_two (hL e)])]
    rw [sum_const, smul_eq_mul, mul_comm]
  omega

private lemma cubic_even_actV {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S) :
    Even (ActV g S).card := by
  have h := cubic_handshake hL hC
  exact ⟨S.card / 3 + S.card - (S.card / 3 + S.card) + (ActV g S).card / 2, by omega⟩

private lemma col3_star_inj {g : E → Sym2 V} {S : Finset E} {c : E → Fin 3}
    (hc : c ∈ Col3 g S) (v : V) : Set.InjOn c (Star g S v) := by
  intro e he f hf hcef
  by_contra hef
  have hprop := (mem_filter.mp hc).2.2
  obtain ⟨heS, hve⟩ := mem_filter.mp he
  obtain ⟨hfS, hvf⟩ := mem_filter.mp hf
  exact hprop e heS f hfS ⟨hef, v, hve, hvf⟩ hcef

private lemma col3_star_image {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S)
    {c : E → Fin 3} (hc : c ∈ Col3 g S) {v : V} (hv : v ∈ ActV g S) :
    (Star g S v).image c = Finset.univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (col3_star_inj hc v), hC.2 v hv, Fintype.card_fin]

private lemma col3_star_unique_color {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S)
    {c : E → Fin 3} (hc : c ∈ Col3 g S) {v : V} (hv : v ∈ ActV g S) (k : Fin 3) :
    ∃! e, e ∈ Star g S v ∧ c e = k := by
  have hk : k ∈ (Star g S v).image c := by rw [col3_star_image hC hc hv]; exact mem_univ k
  obtain ⟨e, he, rfl⟩ := mem_image.mp hk
  exact ⟨e, ⟨he, rfl⟩, fun f ⟨hf, hfc⟩ => col3_star_inj hc v hf he hfc⟩

private lemma col3_cut_parity {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {c : E → Fin 3} (hc : c ∈ Col3 g S) {W : Finset V} (hW : W ⊆ ActV g S) (k : Fin 3) :
    ((Cut g S W).filter (fun e => c e = k)).card % 2 = W.card % 2 := by
  have hv_card : ∀ v ∈ W, ((Star g S v).filter (fun e => c e = k)).card = 1 := by
    intro v hv
    obtain ⟨e, ⟨heS, hek⟩, heu⟩ := col3_star_unique_color hC hc (hW hv) k
    rw [card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    rw [mem_filter, mem_singleton]
    exact ⟨fun hf => heu f hf, fun h => h ▸ ⟨heS, hek⟩⟩
  have hsum1 : ∑ v ∈ W, ((Star g S v).filter (fun e => c e = k)).card = W.card := by
    rw [sum_congr rfl hv_card, sum_const, smul_eq_mul, mul_one]
  have hsum2 : ∑ v ∈ W, ((Star g S v).filter (fun e => c e = k)).card =
      ∑ e ∈ S.filter (fun e => c e = k), ((g e).toFinset ∩ W).card := by
    calc ∑ v ∈ W, ((Star g S v).filter (fun e => c e = k)).card
        = ∑ v ∈ W, ∑ e ∈ S.filter (fun e => c e = k), (if v ∈ g e then 1 else 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [← card_filter]
          congr 1; ext e; simp only [Star, mem_filter]; tauto
      _ = ∑ e ∈ S.filter (fun e => c e = k), ∑ v ∈ W, (if v ∈ g e then 1 else 0) := sum_comm
      _ = ∑ e ∈ S.filter (fun e => c e = k), ((g e).toFinset ∩ W).card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]
          congr 1; ext v; simp only [mem_filter, mem_inter, Sym2.mem_toFinset, and_comm]
  have hedge : ∀ e ∈ S.filter (fun e => c e = k), ((g e).toFinset ∩ W).card =
      if e ∈ Ind g S W then 2 else if e ∈ Cut g S W then 1 else 0 := by
    intro e he
    have heS := (mem_filter.mp he).1
    rcases mem_s_cases (W := W) heS with hI | hCu | hO
    · rw [if_pos hI]
      have hsub : (g e).toFinset ⊆ W := fun v hv => (mem_filter.mp hI).2 v (Sym2.mem_toFinset.mp hv)
      rw [inter_eq_left.mpr hsub, sym2_card_two (hL e)]
    · have hnI : e ∉ Ind g S W := fun h => disjoint_left.mp ind_disjoint_cut h hCu
      rw [if_neg hnI, if_pos hCu]
      obtain ⟨_, ⟨u, huW, hue⟩, v, hvW, hve⟩ := mem_filter.mp hCu
      have huv : u ≠ v := fun h => hvW (h ▸ huW)
      have hge := sym2_eq_of_mem huv hue hve
      have hinter : (g e).toFinset ∩ W = {u} := by
        ext x
        simp only [hge, sym2_toFinset_eq, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hxW⟩
          · rfl
          · exact (hvW hxW).elim
        · rintro rfl
          exact ⟨Or.inl rfl, huW⟩
      rw [hinter, card_singleton]
    · have hnI : e ∉ Ind g S W := by
        intro hI
        obtain ⟨a, ha⟩ : ∃ a, a ∈ g e := ⟨(g e).out.1, Sym2.out_fst_mem (g e)⟩
        have ha1 : a ∈ W := (mem_filter.mp hI).2 a ha
        have ha2 : a ∉ W := (mem_sdiff.mp ((mem_filter.mp hO).2 a ha)).2
        exact ha2 ha1
      have hnC : e ∉ Cut g S W := by
        intro hC'
        obtain ⟨_, ⟨u, huW, hue⟩, _⟩ := mem_filter.mp hC'
        exact (mem_sdiff.mp ((mem_filter.mp hO).2 u hue)).2 huW
      rw [if_neg hnI, if_neg hnC]
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_inter] at hx
      exact (mem_sdiff.mp ((mem_filter.mp hO).2 x (Sym2.mem_toFinset.mp hx.1))).2 hx.2
  rw [← hsum1, hsum2, sum_congr rfl hedge]
  have hs1 : ∑ e ∈ S.filter (fun e => c e = k),
      (if e ∈ Ind g S W then (2 : ℕ) else if e ∈ Cut g S W then 1 else 0) =
      2 * ((Ind g S W).filter (fun e => c e = k)).card +
      ((Cut g S W).filter (fun e => c e = k)).card := by
    have hsplit : ∀ e, (if e ∈ Ind g S W then (2 : ℕ) else if e ∈ Cut g S W then 1 else 0) =
        (if e ∈ Ind g S W then 2 else 0) + (if e ∈ Cut g S W then 1 else 0) := by
      intro e
      by_cases hI : e ∈ Ind g S W
      · have hnC : e ∉ Cut g S W := fun h => disjoint_left.mp ind_disjoint_cut hI h
        simp [hI, hnC]
      · simp [hI]
    rw [sum_congr rfl (fun e _ => hsplit e), sum_add_distrib]
    have ha : ∑ e ∈ S.filter (fun e => c e = k), (if e ∈ Ind g S W then 2 else 0) =
        2 * ((Ind g S W).filter (fun e => c e = k)).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext e
      simp only [mem_filter, Ind]
      tauto
    have hb : ∑ e ∈ S.filter (fun e => c e = k), (if e ∈ Cut g S W then 1 else 0) =
        ((Cut g S W).filter (fun e => c e = k)).card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext e
      simp only [mem_filter, Cut]
      tauto
    rw [ha, hb]
  rw [hs1]
  omega

private lemma col3_cut2_eq {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {c : E → Fin 3} (hc : c ∈ Col3 g S) {W : Finset V} (hW : W ⊆ ActV g S)
    {f1 f2 : E} (hf : f1 ≠ f2) (hcut : Cut g S W = {f1, f2}) :
    c f1 = c f2 := by
  by_contra hne
  have h1 := col3_cut_parity hL hC hc hW (c f1)
  have h3 : ∃ k : Fin 3, k ≠ c f1 ∧ k ≠ c f2 := by
    have : (Finset.univ \ ({c f1, c f2} : Finset (Fin 3))).Nonempty := by
      rw [← card_pos]
      have hle : ({c f1, c f2} : Finset (Fin 3)).card ≤ 2 := card_le_two
      have hu : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
      have := card_sdiff_add_card_eq_card (subset_univ ({c f1, c f2} : Finset (Fin 3)))
      omega
    obtain ⟨k, hk⟩ := this
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hk1, hk2⟩ := h3
  have h2 := col3_cut_parity hL hC hc hW k
  have hc1 : ((Cut g S W).filter (fun e => c e = c f1)).card = 1 := by
    rw [hcut, card_eq_one]
    refine ⟨f1, ?_⟩
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, he⟩
      · rfl
      · exact (hne he.symm).elim
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  have hc2 : ((Cut g S W).filter (fun e => c e = k)).card = 0 := by
    rw [hcut, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    simp only [mem_filter, mem_insert, mem_singleton] at he
    rcases he with ⟨rfl | rfl, h⟩
    · exact hk1 h.symm
    · exact hk2 h.symm
  omega

private lemma col3_cut3_inj {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {c : E → Fin 3} (hc : c ∈ Col3 g S) {W : Finset V} (hW : W ⊆ ActV g S)
    {f0 f1 f2 : E} (hcard : ({f0, f1, f2} : Finset E).card = 3)
    (hcut : Cut g S W = {f0, f1, f2}) :
    c f0 ≠ c f1 ∧ c f0 ≠ c f2 ∧ c f1 ≠ c f2 := by
  have hsum : ∑ k : Fin 3, ((Cut g S W).filter (fun e => c e = k)).card = 3 := by
    rw [← card_biUnion]
    · rw [show (Finset.univ.biUnion fun k : Fin 3 => (Cut g S W).filter fun e => c e = k) =
          Cut g S W from by ext e; simp]
      rw [hcut, hcard]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro e ha hb
      exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hpar : ∀ k : Fin 3, ((Cut g S W).filter (fun e => c e = k)).card % 2 = W.card % 2 :=
    fun k => col3_cut_parity hL hC hc hW k
  have hpos : ∀ k : Fin 3, 1 ≤ ((Cut g S W).filter (fun e => c e = k)).card := by
    intro k
    by_contra hk0
    have hz : ((Cut g S W).filter (fun e => c e = k)).card = 0 := by omega
    have heven : ∀ j : Fin 3, ((Cut g S W).filter (fun e => c e = j)).card % 2 = 0 := by
      intro j
      rw [hpar j, ← hpar k, hz]
    have h0 := heven 0
    have h1 := heven 1
    have h2 := heven 2
    rw [Fin.sum_univ_three] at hsum
    omega
  have hmem : ∀ k : Fin 3, k ∈ ({f0, f1, f2} : Finset E).image c := by
    intro k
    have hne : ((Cut g S W).filter (fun e => c e = k)).Nonempty :=
      card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos k))
    obtain ⟨e, he⟩ := hne
    rw [hcut] at he
    exact mem_image.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have himg : ({f0, f1, f2} : Finset E).image c = Finset.univ :=
    eq_univ_iff_forall.mpr hmem
  have hinj : Set.InjOn c ({f0, f1, f2} : Finset E) := by
    apply injOn_of_card_image_eq
    rw [himg, card_univ, Fintype.card_fin, hcard]
  have h01 : f0 ≠ f1 := by
    intro h; rw [h] at hcard
    have : ({f1, f1, f2} : Finset E) = {f1, f2} := by ext x; simp
    rw [this] at hcard; have := card_le_two (a := f1) (b := f2); omega
  have h02 : f0 ≠ f2 := by
    intro h; rw [h] at hcard
    have : ({f2, f1, f2} : Finset E) = {f2, f1} := by ext x; simp [or_comm]
    rw [this] at hcard; have := card_le_two (a := f2) (b := f1); omega
  have h12 : f1 ≠ f2 := by
    intro h; rw [h] at hcard
    have : ({f0, f2, f2} : Finset E) = {f0, f2} := by ext x; simp
    rw [this] at hcard; have := card_le_two (a := f0) (b := f2); omega
  refine ⟨fun h => h01 (hinj (by simp) (by simp) h),
          fun h => h02 (hinj (by simp) (by simp) h),
          fun h => h12 (hinj (by simp) (by simp) h)⟩

private lemma rot_inj {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S)
    {ρ : V → Fin 3 → E} (hρ : Rot g S ρ) {v : V} (hv : v ∈ ActV g S) :
    Function.Injective (ρ v) := by
  rw [← Set.injOn_univ, ← coe_univ]
  apply injOn_of_card_image_eq
  rw [hρ v hv, hC.2 v hv, card_univ, Fintype.card_fin]

private lemma exists_rot {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S) :
    ∃ ρ, Rot g S ρ := by
  obtain ⟨e₀, _⟩ := hC.1
  have h : ∀ v : V, ∃ f : Fin 3 → E, v ∈ ActV g S → Finset.univ.image f = Star g S v := by
    intro v
    by_cases hv : v ∈ ActV g S
    · let e := (Star g S v).equivFinOfCardEq (hC.2 v hv)
      refine ⟨fun i => (e.symm i).1, fun _ => ?_⟩
      ext x
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
    · exact ⟨fun _ => e₀, fun h => (hv h).elim⟩
  choose ρ hρ using h
  exact ⟨ρ, hρ⟩

private lemma colSgn_rot_eq {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S)
    {ρ ρ' : V → Fin 3 → E} (hρ : Rot g S ρ) (hρ' : Rot g S ρ') :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ c ∈ Col3 g S, ColSgn g S ρ' c = s * ColSgn g S ρ c := by
  have hv_ex : ∀ v ∈ ActV g S, ∃ σ : Fin 3 → Fin 3,
      Function.Injective σ ∧ ∀ i, ρ' v i = ρ v (σ i) := by
    intro v hv
    have hsub : ∀ i : Fin 3, ∃ j : Fin 3, ρ v j = ρ' v i := by
      intro i
      have hi : ρ' v i ∈ Star g S v := by rw [← hρ' v hv]; exact mem_image_of_mem _ (mem_univ i)
      rw [← hρ v hv, mem_image] at hi
      obtain ⟨j, _, hj⟩ := hi
      exact ⟨j, hj⟩
    choose σ hσ using hsub
    refine ⟨σ, fun a b hab => ?_, fun i => (hσ i).symm⟩
    apply rot_inj hC hρ' hv
    rw [← hσ a, ← hσ b, hab]
  let sv : V → ℤ := fun v =>
    if hv : v ∈ ActV g S then
      triSgnC ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2)
    else 1
  refine ⟨∏ v ∈ ActV g S, sv v, ?_, ?_⟩
  · have hprod : ∀ T : Finset V, (∀ v ∈ T, sv v = 1 ∨ sv v = -1) →
        (∏ v ∈ T, sv v = 1 ∨ ∏ v ∈ T, sv v = -1) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => left; simp
      | @insert a T ha ih =>
        rw [prod_insert ha]
        rcases hT a (mem_insert_self a T) with ha1 | ha1 <;>
        rcases ih (fun x hx => hT x (mem_insert_of_mem hx)) with hT1 | hT1
        · left; rw [ha1, hT1, mul_one]
        · right; rw [ha1, hT1, one_mul]
        · right; rw [ha1, hT1, mul_one]
        · left; rw [ha1, hT1]; norm_num
    apply hprod
    intro v hv
    simp only [sv, dif_pos hv]
    have := triSgnC_sq ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2)
    have h1 : triSgnC ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2) = 1 ∨
              triSgnC ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2) = -1 := by
      have : (triSgnC ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2) - 1) *
             (triSgnC ((hv_ex v hv).choose 0) ((hv_ex v hv).choose 1) ((hv_ex v hv).choose 2) + 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
    exact h1
  · intro c hc
    simp only [ColSgn]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun v hv => ?_
    obtain ⟨hσinj, hσeq⟩ := (hv_ex v hv).choose_spec
    let σ := (hv_ex v hv).choose
    have hfinj : Function.Injective (fun i : Fin 3 => c (ρ v i)) := by
      intro a b hab
      apply rot_inj hC hρ hv
      have ha : ρ v a ∈ Star g S v := by rw [← hρ v hv]; exact mem_image_of_mem _ (mem_univ a)
      have hb : ρ v b ∈ Star g S v := by rw [← hρ v hv]; exact mem_image_of_mem _ (mem_univ b)
      exact col3_star_inj hc v ha hb hab
    simp only [sv, dif_pos hv, triSgn_eq_triSgnC]
    rw [hσeq 0, hσeq 1, hσeq 2]
    exact triSgnC_comp (fun i => c (ρ v i)) σ (fun a b h => hfinj h) (fun a b h => hσinj h)

private lemma rot_sigSum_natAbs {g : E → Sym2 V} {S : Finset E} (hC : Cubic g S)
    {ρ ρ' : V → Fin 3 → E} (hρ : Rot g S ρ) (hρ' : Rot g S ρ') :
    (SigSum g S ρ').natAbs = (SigSum g S ρ).natAbs := by
  obtain ⟨s, hs, hcol⟩ := colSgn_rot_eq hC hρ hρ'
  have hsig : SigSum g S ρ' = s * SigSum g S ρ := by
    simp only [SigSum]
    rw [sum_congr rfl hcol, ← mul_sum]
  rw [hsig, Int.natAbs_mul]
  rcases hs with rfl | rfl <;> simp

private lemma col3_perm_act {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {ρ : V → Fin 3 → E} (hρ : Rot g S ρ) (π : Equiv.Perm (Fin 3)) :
    (∀ c ∈ Col3 g S, (fun e => if e ∈ S then π (c e) else 0) ∈ Col3 g S) ∧
    (∀ c ∈ Col3 g S, ColSgn g S ρ (fun e => if e ∈ S then π (c e) else 0) = ColSgn g S ρ c) := by
  constructor
  · intro c hc
    rw [mem_filter] at hc ⊢
    refine ⟨mem_univ _, fun e he => if_neg he, fun e he f hf hadj => ?_⟩
    simp only [he, hf, ite_true]
    exact π.injective.ne (hc.2.2 e he f hf hadj)
  · intro c hc
    let sπ : ℤ := triSgnC (π 0) (π 1) (π 2)
    have hsπ_sq : sπ * sπ = 1 := triSgnC_sq (π 0) (π 1) (π 2)
    have hstep : ∀ v ∈ ActV g S,
        TriSgn (if ρ v 0 ∈ S then π (c (ρ v 0)) else 0)
               (if ρ v 1 ∈ S then π (c (ρ v 1)) else 0)
               (if ρ v 2 ∈ S then π (c (ρ v 2)) else 0) =
          sπ * TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
      intro v hv
      have hmem : ∀ i : Fin 3, ρ v i ∈ S := fun i =>
        (mem_star_iff.mp (by rw [← hρ v hv]; exact mem_image_of_mem _ (mem_univ i))).1
      rw [if_pos (hmem 0), if_pos (hmem 1), if_pos (hmem 2)]
      have hfinj : ∀ a b : Fin 3, c (ρ v a) = c (ρ v b) → a = b := by
        intro a b hab
        apply rot_inj hC hρ hv
        have ha : ρ v a ∈ Star g S v := by rw [← hρ v hv]; exact mem_image_of_mem _ (mem_univ a)
        have hb : ρ v b ∈ Star g S v := by rw [← hρ v hv]; exact mem_image_of_mem _ (mem_univ b)
        exact col3_star_inj hc v ha hb hab
      have hπ : ∀ a b : Fin 3, π a = π b → a = b := fun a b h => π.injective h
      have hcomp := triSgnC_comp π (fun i => c (ρ v i)) hπ hfinj
      simpa only [triSgn_eq_triSgnC, sπ, mul_comm] using hcomp
    simp only [ColSgn]
    rw [prod_congr rfl hstep, prod_mul_distrib, prod_const]
    obtain ⟨k, hk⟩ := cubic_even_actV hL hC
    have hpow : sπ ^ (ActV g S).card = 1 := by
      rw [hk, ← two_mul, pow_mul, show sπ ^ 2 = 1 from by rw [sq, hsπ_sq], one_pow]
    rw [hpow, one_mul]

private lemma col3_color_fiber {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {ρ : V → Fin 3 → E} (hρ : Rot g S ρ) {f : E} (hf : f ∈ S) (k : Fin 3) :
    3 * ((Col3 g S).filter (fun c => c f = k)).card = (Col3 g S).card ∧
    3 * (∑ c ∈ (Col3 g S).filter (fun c => c f = k), ColSgn g S ρ c) = SigSum g S ρ := by
  have heq : ∀ j : Fin 3,
      ((Col3 g S).filter (fun c => c f = j)).card =
        ((Col3 g S).filter (fun c => c f = k)).card ∧
      (∑ c ∈ (Col3 g S).filter (fun c => c f = j), ColSgn g S ρ c) =
        ∑ c ∈ (Col3 g S).filter (fun c => c f = k), ColSgn g S ρ c := by
    intro j
    let π := Equiv.swap k j
    let act : (E → Fin 3) → (E → Fin 3) := fun c e => if e ∈ S then π (c e) else 0
    let actInv : (E → Fin 3) → (E → Fin 3) := fun c e => if e ∈ S then π.symm (c e) else 0
    have h1 := col3_perm_act hL hC hρ π
    have h2 := col3_perm_act hL hC hρ π.symm
    have hbij : ∀ c ∈ (Col3 g S).filter (fun c => c f = k),
        act c ∈ (Col3 g S).filter (fun c => c f = j) := by
      intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨h1.1 c hc.1, by simp [act, hf, hc.2, π]⟩
    have hbijInv : ∀ c ∈ (Col3 g S).filter (fun c => c f = j),
        actInv c ∈ (Col3 g S).filter (fun c => c f = k) := by
      intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨h2.1 c hc.1, by simp [actInv, hf, hc.2, π]⟩
    have hli : ∀ c ∈ (Col3 g S).filter (fun c => c f = k), actInv (act c) = c := by
      intro c hc
      ext e
      by_cases he : e ∈ S
      · simp [act, actInv, he]
      · simp [actInv, he, (mem_filter.mp (mem_filter.mp hc).1).2.1 e he]
    have hri : ∀ c ∈ (Col3 g S).filter (fun c => c f = j), act (actInv c) = c := by
      intro c hc
      ext e
      by_cases he : e ∈ S
      · simp [act, actInv, he]
      · simp [act, he, (mem_filter.mp (mem_filter.mp hc).1).2.1 e he]
    constructor
    · exact Eq.symm (card_bij (fun c _ => act c) hbij
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun d hd => ⟨actInv d, hbijInv d hd, hri d hd⟩))
    · exact Eq.symm (sum_bij (fun c _ => act c) hbij
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun d hd => ⟨actInv d, hbijInv d hd, hri d hd⟩)
        (fun c hc => (h1.2 c (mem_filter.mp hc).1).symm))
  have hpart : (Col3 g S) = Finset.univ.biUnion (fun j : Fin 3 => (Col3 g S).filter (fun c => c f = j)) := by
    ext c; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3))
      (fun j => (Col3 g S).filter (fun c => c f = j)) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro c ha hb
    exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  constructor
  · conv_rhs => rw [hpart, card_biUnion hdisj]
    rw [sum_congr rfl (fun j _ => (heq j).1), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · simp only [SigSum]
    conv_rhs => rw [hpart, sum_biUnion hdisj]
    rw [sum_congr rfl (fun j _ => (heq j).2), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private lemma col3_triple_fiber {g : E → Sym2 V} {S : Finset E} (hL : Loop g) (hC : Cubic g S)
    {ρ : V → Fin 3 → E} (hρ : Rot g S ρ)
    {f0 f1 f2 : E} (hf0 : f0 ∈ S) (hf1 : f1 ∈ S) (hf2 : f2 ∈ S)
    (hinj : ∀ c ∈ Col3 g S, c f0 ≠ c f1 ∧ c f0 ≠ c f2 ∧ c f1 ≠ c f2)
    (τ : Equiv.Perm (Fin 3)) :
    6 * ((Col3 g S).filter (fun c => c f0 = τ 0 ∧ c f1 = τ 1 ∧ c f2 = τ 2)).card = (Col3 g S).card ∧
    6 * (∑ c ∈ (Col3 g S).filter (fun c => c f0 = τ 0 ∧ c f1 = τ 1 ∧ c f2 = τ 2), ColSgn g S ρ c) =
      SigSum g S ρ := by
  let fib : Equiv.Perm (Fin 3) → Finset (E → Fin 3) :=
    fun σ => (Col3 g S).filter (fun c => c f0 = σ 0 ∧ c f1 = σ 1 ∧ c f2 = σ 2)
  have heq : ∀ σ : Equiv.Perm (Fin 3),
      (fib σ).card = (fib τ).card ∧ (∑ c ∈ fib σ, ColSgn g S ρ c) = ∑ c ∈ fib τ, ColSgn g S ρ c := by
    intro σ
    let π := σ * τ⁻¹
    let act : (E → Fin 3) → (E → Fin 3) := fun c e => if e ∈ S then π (c e) else 0
    let actInv : (E → Fin 3) → (E → Fin 3) := fun c e => if e ∈ S then π⁻¹ (c e) else 0
    have h1 := col3_perm_act hL hC hρ π
    have h2 := col3_perm_act hL hC hρ π⁻¹
    have hbij : ∀ c ∈ fib τ, act c ∈ fib σ := by
      intro c hc
      obtain ⟨hc3, h0, h1', h2'⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1.1 c hc3, by simp [act, hf0, hf1, hf2, h0, h1', h2', π]⟩
    have hbijInv : ∀ c ∈ fib σ, actInv c ∈ fib τ := by
      intro c hc
      obtain ⟨hc3, h0, h1', h2'⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h2.1 c hc3, by simp [actInv, hf0, hf1, hf2, h0, h1', h2', π, mul_inv_rev]⟩
    have hli : ∀ c ∈ fib τ, actInv (act c) = c := by
      intro c hc
      ext e
      by_cases he : e ∈ S
      · simp [act, actInv, he]
      · simp [actInv, he, (mem_filter.mp (mem_filter.mp hc).1).2.1 e he]
    have hri : ∀ c ∈ fib σ, act (actInv c) = c := by
      intro c hc
      ext e
      by_cases he : e ∈ S
      · simp [act, actInv, he]
      · simp [act, he, (mem_filter.mp (mem_filter.mp hc).1).2.1 e he]
    constructor
    · exact Eq.symm (card_bij (fun c _ => act c) hbij
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun d hd => ⟨actInv d, hbijInv d hd, hri d hd⟩))
    · exact Eq.symm (sum_bij (fun c _ => act c) hbij
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun d hd => ⟨actInv d, hbijInv d hd, hri d hd⟩)
        (fun c hc => (h1.2 c (mem_filter.mp hc).1).symm))
  have hpart : Col3 g S = Finset.univ.biUnion fib := by
    ext c
    simp only [mem_biUnion, mem_univ, true_and, fib, mem_filter]
    constructor
    · intro hc
      obtain ⟨h01, h02, h12⟩ := hinj c (mem_filter.mpr ⟨mem_univ _, hc⟩)
      let p : Fin 3 → Fin 3 := ![c f0, c f1, c f2]
      have hpinj : Function.Injective p := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p] at hab <;> first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
      let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
      exact ⟨σ, hc, rfl, rfl, rfl⟩
    · rintro ⟨σ, hc, _⟩
      exact hc
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin 3))) fib := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro c ha hb
    obtain ⟨_, ha0, ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨_, hb0, hb1, hb2⟩ := mem_filter.mp hb
    apply hab
    refine Equiv.ext fun i => ?_
    fin_cases i
    · exact ha0.symm.trans hb0
    · exact ha1.symm.trans hb1
    · exact ha2.symm.trans hb2
  have hcard6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; norm_num
  constructor
  · conv_rhs => rw [hpart, card_biUnion hdisj]
    rw [sum_congr rfl (fun σ _ => (heq σ).1), sum_const, hcard6, smul_eq_mul]
  · simp only [SigSum]
    conv_rhs => rw [hpart, sum_biUnion hdisj]
    rw [sum_congr rfl (fun σ _ => (heq σ).2), sum_const, hcard6, nsmul_eq_mul]; dsimp only [fib]; norm_num

end Basic

section Split2Sec

variable {V E : Type} [Fintype E]

private lemma split2_half {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hConn : Conn g S) (hNB : NoBridge g S) (hCub : Cubic g S)
    {W : Finset V} (hWA : W ⊆ ActV g S) (hWne : W.Nonempty) (hWneq : W ≠ ActV g S)
    {f_keep f_drop : E} (hfne : f_keep ≠ f_drop) (hcut : Cut g S W = {f_keep, f_drop})
    {w1 w2 x1 x2 : V} (hw1 : w1 ∈ W) (hw2 : w2 ∈ W) (hx1 : x1 ∉ W) (hx2 : x2 ∉ W)
    (hwne : w1 ≠ w2)
    (hg1 : g f_keep = s(w1, x1)) (hg2 : g f_drop = s(w2, x2))
    {g' : E → Sym2 V} {S' : Finset E}
    (hg' : g' = Function.update g f_keep s(w1, w2))
    (hS' : S' = insert f_keep (Ind g S W)) :
    Loop g' ∧ Conn g' S' ∧ NoBridge g' S' ∧ Cubic g' S' ∧
    ActV g' S' = W ∧ (ActV g' S').card < (ActV g S).card ∧
    (∀ v ∈ W, Star g' S' v = if v = w2 then insert f_keep ((Star g S v).erase f_drop) else Star g S v) := by
  have hfkeep_S : f_keep ∈ S := by
    have : f_keep ∈ Cut g S W := by rw [hcut]; exact mem_insert_self _ _
    exact (mem_filter.mp this).1
  have hfdrop_S : f_drop ∈ S := by
    have : f_drop ∈ Cut g S W := by rw [hcut]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (mem_filter.mp this).1
  have hfdrop_not_S' : f_drop ∉ S' := by
    rw [hS', mem_insert]
    rintro (rfl | hI)
    · exact hfne rfl
    · exact hx2 ((mem_filter.mp hI).2 x2 (by rw [hg2]; simp))
  have hLoop' : Loop g' := by
    intro e
    rw [hg']
    by_cases he : e = f_keep
    · subst he; rw [Function.update_self, Sym2.mk_isDiag_iff]; exact hwne
    · rw [Function.update_of_ne he]; exact hL e
  have hStar' : ∀ v ∈ W,
      Star g' S' v = if v = w2 then insert f_keep ((Star g S v).erase f_drop) else Star g S v := by
    intro v hv
    ext e
    by_cases he1 : e = f_keep
    · subst e
      have hLHS : f_keep ∈ Star g' S' v ↔ v = w1 ∨ v = w2 := by
        simp [Star, hS', hg', Sym2.mem_iff]
      have hS_mem : f_keep ∈ Star g S v ↔ v = w1 := by
        simp only [Star, mem_filter, hg1, Sym2.mem_iff, hfkeep_S, true_and]
        exact ⟨fun h => h.elim id (fun h => (hx1 (h ▸ hv)).elim), Or.inl⟩
      split_ifs with hv2
      · subst v; simp [hLHS, hS_mem]
      · simp [hLHS, hS_mem, hv2]
    · by_cases he2 : e = f_drop
      · subst e
        have hLHS : f_drop ∉ Star g' S' v := fun h => hfdrop_not_S' (mem_filter.mp h).1
        have hS_mem : f_drop ∈ Star g S v ↔ v = w2 := by
          simp only [Star, mem_filter, hg2, Sym2.mem_iff, hfdrop_S, true_and]
          exact ⟨fun h => h.elim id (fun h => (hx2 (h ▸ hv)).elim), Or.inl⟩
        split_ifs with hv2
        · subst v; simp [hLHS, hfne.symm]
        · simp [hLHS, hS_mem, hv2]
      · have he_not_cut : e ∉ Cut g S W := by rw [hcut]; simp [he1, he2]
        have hge : g' e = g e := by rw [hg', Function.update_of_ne he1]
        have he_S' : e ∈ S' ↔ e ∈ Ind g S W := by rw [hS', mem_insert]; simp [he1]
        have hiff : e ∈ Star g' S' v ↔ e ∈ Star g S v := by
          simp only [Star, mem_filter, hge, he_S']
          constructor
          · rintro ⟨⟨heS, _⟩, hve⟩; exact ⟨heS, hve⟩
          · rintro ⟨heS, hve⟩
            refine ⟨⟨heS, fun u hue => ?_⟩, hve⟩
            by_contra huW
            exact he_not_cut (mem_filter.mpr ⟨heS, ⟨v, hv, hve⟩, u, huW, hue⟩)
        split_ifs <;> simp [hiff, he1, he2]
  have hActV' : ActV g' S' = W := by
    ext v
    constructor
    · intro hv
      obtain ⟨e, heS', hve⟩ := mem_actV_iff.mp hv
      rw [hS', mem_insert] at heS'
      rcases heS' with rfl | heI
      · rw [hg', Function.update_self, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl <;> assumption
      · have hne : e ≠ f_keep := by
          rintro rfl
          exact hx1 ((mem_filter.mp heI).2 x1 (by rw [hg1]; simp))
        rw [hg', Function.update_of_ne hne] at hve
        exact (mem_filter.mp heI).2 v hve
    · intro hv
      have hcard : (Star g' S' v).card = 3 := by
        rw [hStar' v hv]
        split_ifs with hv2
        · subst v
          have hf2_star : f_drop ∈ Star g S w2 := mem_filter.mpr ⟨hfdrop_S, by rw [hg2]; simp⟩
          have hf1_not : f_keep ∉ (Star g S w2).erase f_drop := by
            intro h
            have := (mem_erase.mp h).2
            have hmem : w2 ∈ g f_keep := (mem_filter.mp this).2
            rw [hg1, Sym2.mem_iff] at hmem
            rcases hmem with h | h
            · exact hwne h.symm
            · exact hx1 (h ▸ hv)
          rw [card_insert_of_notMem hf1_not, card_erase_of_mem hf2_star]
          have := hCub.2 w2 (hWA hv)
          omega
        · exact hCub.2 v (hWA hv)
      have hne : (Star g' S' v).Nonempty := card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      exact mem_actV_iff.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hCub' : Cubic g' S' := by
    refine ⟨⟨f_keep, by rw [hS']; exact mem_insert_self _ _⟩, fun v hv => ?_⟩
    rw [hActV'] at hv
    rw [hStar' v hv]
    split_ifs with hv2
    · subst v
      have hf2_star : f_drop ∈ Star g S w2 := mem_filter.mpr ⟨hfdrop_S, by rw [hg2]; simp⟩
      have hf1_not : f_keep ∉ (Star g S w2).erase f_drop := by
        intro h
        have hmem : w2 ∈ g f_keep := (mem_filter.mp (mem_erase.mp h).2).2
        rw [hg1, Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · exact hwne h.symm
        · exact hx1 (h ▸ hv)
      rw [card_insert_of_notMem hf1_not, card_erase_of_mem hf2_star, hCub.2 w2 (hWA hv)]
    · exact hCub.2 v (hWA hv)
  have hCut2 : ∀ U ⊆ W, U.Nonempty → U ≠ W → 2 ≤ (Cut g' S' U).card := by
    intro U hUW hUne hUneq
    let I := Cut g' S' U ∩ Ind g S W
    have hU_cut : 2 ≤ (Cut g S U).card := by
      have hUA : U ⊆ ActV g S := hUW.trans hWA
      have hUAneq : U ≠ ActV g S := fun h => hWneq (Subset.antisymm hWA (h ▸ hUW))
      have hne := hConn.2 U hUA hUne hUAneq
      have hnb := hNB U hUA
      have := hne.card_pos
      omega
    let B := U ∪ (ActV g S \ W)
    have hB_cut : 2 ≤ (Cut g S B).card := by
      have hBA : B ⊆ ActV g S := union_subset (hUW.trans hWA) sdiff_subset
      have hBne : B.Nonempty := by
        have : (ActV g S \ W).Nonempty := sdiff_nonempty.mpr (fun h => hWneq (Subset.antisymm hWA h))
        obtain ⟨x, hx⟩ := this
        exact ⟨x, mem_union_right _ hx⟩
      have hBneq : B ≠ ActV g S := by
        intro h
        have hWU : W \ U = ∅ := by
          ext x
          simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
          intro hxW
          have hxB : x ∈ B := by rw [h]; exact hWA hxW
          rcases mem_union.mp hxB with hxU | hxS
          · exact hxU
          · exact ((mem_sdiff.mp hxS).2 hxW).elim
        apply hUneq
        apply Subset.antisymm hUW
        intro x hxW
        by_contra hxU
        have : x ∈ W \ U := mem_sdiff.mpr ⟨hxW, hxU⟩
        rw [hWU] at this
        exact notMem_empty x this
      have hne := hConn.2 B hBA hBne hBneq
      have hnb := hNB B hBA
      have := hne.card_pos
      omega
    have hI_eq_U : Cut g S U ∩ Ind g S W = I := by
      ext e
      simp only [I, mem_inter, Cut, mem_filter]
      constructor
      · rintro ⟨⟨heS, ⟨u, huU, hue⟩, v, hvU, hve⟩, heI⟩
        have hne : e ≠ f_keep := by
          rintro rfl; exact hx1 (heI.2 x1 (by rw [hg1]; simp))
        have hge : g' e = g e := by rw [hg', Function.update_of_ne hne]
        have heS' : e ∈ S' := by rw [hS']; exact mem_insert_of_mem (mem_filter.mpr heI)
        exact ⟨⟨heS', ⟨u, huU, hge ▸ hue⟩, v, hvU, hge ▸ hve⟩, heI⟩
      · rintro ⟨⟨_, ⟨u, huU, hue⟩, v, hvU, hve⟩, heI⟩
        have hne : e ≠ f_keep := by
          rintro rfl; exact hx1 (heI.2 x1 (by rw [hg1]; simp))
        have hge : g' e = g e := by rw [hg', Function.update_of_ne hne]
        exact ⟨⟨heI.1, ⟨u, huU, hge.symm ▸ hue⟩, v, hvU, hge.symm ▸ hve⟩, heI⟩
    have hI_eq_B : Cut g S B ∩ Ind g S W = I := by
      rw [← hI_eq_U]
      ext e
      simp only [mem_inter, Cut, mem_filter]
      constructor
      · rintro ⟨⟨heS, ⟨u, huB, hue⟩, v, hvB, hve⟩, heI⟩
        have huW := heI.2 u hue
        have hvW := heI.2 v hve
        have huU : u ∈ U := by
          rcases mem_union.mp huB with h | h
          · exact h
          · exact ((mem_sdiff.mp h).2 huW).elim
        have hvU : v ∉ U := fun h => hvB (mem_union_left _ h)
        exact ⟨⟨heS, ⟨u, huU, hue⟩, v, hvU, hve⟩, heI⟩
      · rintro ⟨⟨heS, ⟨u, huU, hue⟩, v, hvU, hve⟩, heI⟩
        have hvW := heI.2 v hve
        have hvB : v ∉ B := by
          intro h
          rcases mem_union.mp h with h1 | h2
          · exact hvU h1
          · exact (mem_sdiff.mp h2).2 hvW
        exact ⟨⟨heS, ⟨u, mem_union_left _ huU, hue⟩, v, hvB, hve⟩, heI⟩
    have hsub_U : Cut g S U ⊆ I ∪ {f_keep, f_drop} := by
      intro e he
      have heS := (mem_filter.mp he).1
      rcases mem_s_cases (W := W) heS with hI' | hC' | hO'
      · exact mem_union_left _ (hI_eq_U ▸ mem_inter.mpr ⟨he, hI'⟩)
      · rw [hcut] at hC'; exact mem_union_right _ hC'
      · exfalso
        obtain ⟨_, ⟨u, huU, hue⟩, _⟩ := mem_filter.mp he
        exact (mem_sdiff.mp ((mem_filter.mp hO').2 u hue)).2 (hUW huU)
    have hsub_B : Cut g S B ⊆ I ∪ {f_keep, f_drop} := by
      intro e he
      have heS := (mem_filter.mp he).1
      rcases mem_s_cases (W := W) heS with hI' | hC' | hO'
      · exact mem_union_left _ (hI_eq_B ▸ mem_inter.mpr ⟨he, hI'⟩)
      · rw [hcut] at hC'; exact mem_union_right _ hC'
      · exfalso
        obtain ⟨_, _, v, hvB, hve⟩ := mem_filter.mp he
        exact hvB (mem_union_right _ ((mem_filter.mp hO').2 v hve))
    have hf1_U : f_keep ∈ Cut g S U ↔ w1 ∈ U := by
      simp only [Cut, mem_filter, hg1, Sym2.mem_iff, hfkeep_S, true_and]
      constructor
      · rintro ⟨⟨u, huU, rfl | rfl⟩, _⟩
        · exact huU
        · exact (hx1 (hUW huU)).elim
      · intro hw1U
        exact ⟨⟨w1, hw1U, Or.inl rfl⟩, x1, fun h => hx1 (hUW h), Or.inr rfl⟩
    have hf2_U : f_drop ∈ Cut g S U ↔ w2 ∈ U := by
      simp only [Cut, mem_filter, hg2, Sym2.mem_iff, hfdrop_S, true_and]
      constructor
      · rintro ⟨⟨u, huU, rfl | rfl⟩, _⟩
        · exact huU
        · exact (hx2 (hUW huU)).elim
      · intro hw2U
        exact ⟨⟨w2, hw2U, Or.inl rfl⟩, x2, fun h => hx2 (hUW h), Or.inr rfl⟩
    have hf1_B : f_keep ∈ Cut g S B ↔ w1 ∉ U := by
      have hx1A : x1 ∈ ActV g S := mem_actV_iff.mpr ⟨f_keep, hfkeep_S, by rw [hg1]; simp⟩
      have hx1B : x1 ∈ B := mem_union_right _ (mem_sdiff.mpr ⟨hx1A, hx1⟩)
      simp only [Cut, mem_filter, hg1, Sym2.mem_iff, hfkeep_S, true_and]
      constructor
      · rintro ⟨_, v, hvB, rfl | rfl⟩ hw1U
        · exact hvB (mem_union_left _ hw1U)
        · exact hvB hx1B
      · intro hw1U
        refine ⟨⟨x1, hx1B, Or.inr rfl⟩, w1, fun h => ?_, Or.inl rfl⟩
        rcases mem_union.mp h with h1 | h2
        · exact hw1U h1
        · exact (mem_sdiff.mp h2).2 hw1
    have hf2_B : f_drop ∈ Cut g S B ↔ w2 ∉ U := by
      have hx2A : x2 ∈ ActV g S := mem_actV_iff.mpr ⟨f_drop, hfdrop_S, by rw [hg2]; simp⟩
      have hx2B : x2 ∈ B := mem_union_right _ (mem_sdiff.mpr ⟨hx2A, hx2⟩)
      simp only [Cut, mem_filter, hg2, Sym2.mem_iff, hfdrop_S, true_and]
      constructor
      · rintro ⟨_, v, hvB, rfl | rfl⟩ hw2U
        · exact hvB (mem_union_left _ hw2U)
        · exact hvB hx2B
      · intro hw2U
        refine ⟨⟨x2, hx2B, Or.inr rfl⟩, w2, fun h => ?_, Or.inl rfl⟩
        rcases mem_union.mp h with h1 | h2
        · exact hw2U h1
        · exact (mem_sdiff.mp h2).2 hw2
    have hI_le : I.card ≤ (Cut g' S' U).card := card_le_card inter_subset_left
    have hf1_not_I : f_keep ∉ I := by
      intro h
      exact hx1 ((mem_filter.mp (mem_inter.mp h).2).2 x1 (by rw [hg1]; simp))
    by_cases hw1U : w1 ∈ U <;> by_cases hw2U : w2 ∈ U
    · have hsub : Cut g S B ⊆ I := by
        intro e he
        rcases mem_union.mp (hsub_B he) with h | h
        · exact h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact (hf1_B.mp he hw1U).elim
          · exact (hf2_B.mp he hw2U).elim
      exact hB_cut.trans ((card_le_card hsub).trans hI_le)
    · have hf1_cut' : f_keep ∈ Cut g' S' U := by
        refine mem_filter.mpr ⟨by rw [hS']; exact mem_insert_self _ _, ?_⟩
        rw [hg', Function.update_self]
        exact ⟨⟨w1, hw1U, by simp⟩, w2, hw2U, by simp⟩
      have hcard_cut : I.card + 1 ≤ (Cut g' S' U).card := by
        have hsub : insert f_keep I ⊆ Cut g' S' U := insert_subset_iff.mpr ⟨hf1_cut', inter_subset_left⟩
        rw [← card_insert_of_notMem hf1_not_I]
        exact card_le_card hsub
      have hsub : Cut g S U ⊆ insert f_keep I := by
        intro e he
        rcases mem_union.mp (hsub_U he) with h | h
        · exact mem_insert_of_mem h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact mem_insert_self _ _
          · exact (hw2U (hf2_U.mp he)).elim
      have := (card_le_card hsub).trans (card_insert_le f_keep I)
      omega
    · have hf1_cut' : f_keep ∈ Cut g' S' U := by
        refine mem_filter.mpr ⟨by rw [hS']; exact mem_insert_self _ _, ?_⟩
        rw [hg', Function.update_self]
        exact ⟨⟨w2, hw2U, by simp⟩, w1, hw1U, by simp⟩
      have hcard_cut : I.card + 1 ≤ (Cut g' S' U).card := by
        have hsub : insert f_keep I ⊆ Cut g' S' U := insert_subset_iff.mpr ⟨hf1_cut', inter_subset_left⟩
        rw [← card_insert_of_notMem hf1_not_I]
        exact card_le_card hsub
      have hsub : Cut g S B ⊆ insert f_keep I := by
        intro e he
        rcases mem_union.mp (hsub_B he) with h | h
        · exact mem_insert_of_mem h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact mem_insert_self _ _
          · exact (hf2_B.mp he hw2U).elim
      have := (card_le_card hsub).trans (card_insert_le f_keep I)
      omega
    · have hsub : Cut g S U ⊆ I := by
        intro e he
        rcases mem_union.mp (hsub_U he) with h | h
        · exact h
        · simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact (hw1U (hf1_U.mp he)).elim
          · exact (hw2U (hf2_U.mp he)).elim
      exact hU_cut.trans ((card_le_card hsub).trans hI_le)
  have hConn' : Conn g' S' := by
    refine ⟨⟨f_keep, by rw [hS']; exact mem_insert_self _ _⟩, fun U hUA hUne hUneq => ?_⟩
    rw [hActV'] at hUA hUneq
    exact card_pos.mp (by have := hCut2 U hUA hUne hUneq; omega)
  have hNB' : NoBridge g' S' := by
    intro U hUA
    rw [hActV'] at hUA
    by_cases hUne : U.Nonempty
    · by_cases hUneq : U = W
      · subst hUneq
        have hempty : Cut g' S' U = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heS', _, v, hvU, hve⟩ := mem_filter.mp he
          rw [hS', mem_insert] at heS'
          rcases heS' with rfl | heI
          · rw [hg', Function.update_self, Sym2.mem_iff] at hve
            rcases hve with rfl | rfl <;> exact hvU (by assumption)
          · have hne : e ≠ f_keep := by
              rintro rfl; exact hx1 ((mem_filter.mp heI).2 x1 (by rw [hg1]; simp))
            rw [hg', Function.update_of_ne hne] at hve
            exact hvU ((mem_filter.mp heI).2 v hve)
        rw [hempty, card_empty]; omega
      · have := hCut2 U hUA hUne hUneq; omega
    · rw [not_nonempty_iff_eq_empty.mp hUne]
      have hempty : Cut g' S' ∅ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨_, ⟨u, hu, _⟩, _⟩ := mem_filter.mp he
        exact notMem_empty u hu
      rw [hempty, card_empty]; omega
  have hlt : (ActV g' S').card < (ActV g S).card := by
    rw [hActV']
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hWA, hWneq⟩)
  exact ⟨hLoop', hConn', hNB', hCub', hActV', hlt, hStar'⟩

private lemma split2_main {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hConn : Conn g S) (hNB : NoBridge g S) (hCub : Cubic g S)
    {g1 : E → Sym2 V} {S1 : Finset E} {g2 : E → Sym2 V} {S2 : Finset E}
    (hSp : Split2 g S g1 S1 g2 S2) :
    Loop g1 ∧ Conn g1 S1 ∧ NoBridge g1 S1 ∧ Cubic g1 S1 ∧ (ActV g1 S1).card < (ActV g S).card ∧
    Loop g2 ∧ Conn g2 S2 ∧ NoBridge g2 S2 ∧ Cubic g2 S2 ∧ (ActV g2 S2).card < (ActV g S).card ∧
    3 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card ∧
    ∀ ρ ρ1 ρ2, Rot g S ρ → Rot g1 S1 ρ1 → Rot g2 S2 ρ2 →
      3 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1).natAbs * (SigSum g2 S2 ρ2).natAbs := by
  rcases hSp with ⟨W, hWA, hWne, hWneq, f1, f2, hfne, hcut, u1, u2, v1, v2,
    hu1, hu2, hv1, hv2, hune, hvne, hgf1, hgf2, hg1, hS1, hg2, hS2⟩
  have hside1 := split2_half hL hConn hNB hCub hWA hWne hWneq hfne hcut
    hu1 hu2 hv1 hv2 hune hgf1 hgf2 hg1 hS1
  have hW'A : ActV g S \ W ⊆ ActV g S := sdiff_subset
  have hW'ne : (ActV g S \ W).Nonempty := sdiff_nonempty.mpr (fun h => hWneq (Subset.antisymm hWA h))
  have hW'neq : ActV g S \ W ≠ ActV g S := by
    intro h
    obtain ⟨w, hw⟩ := hWne
    have : w ∈ ActV g S \ W := h.symm ▸ hWA hw
    exact (mem_sdiff.mp this).2 hw
  have hcut' : Cut g S (ActV g S \ W) = {f2, f1} := by
    rw [cut_sdiff hWA, hcut, pair_comm]
  have hf1_S : f1 ∈ S := (mem_filter.mp (hcut ▸ mem_insert_self f1 {f2})).1
  have hf2_S : f2 ∈ S := (mem_filter.mp (hcut ▸ mem_insert_of_mem (mem_singleton_self f2))).1
  have hv1A : v1 ∈ ActV g S \ W := mem_sdiff.mpr ⟨mem_actV_iff.mpr ⟨f1, hf1_S, by rw [hgf1]; simp⟩, hv1⟩
  have hv2A : v2 ∈ ActV g S \ W := mem_sdiff.mpr ⟨mem_actV_iff.mpr ⟨f2, hf2_S, by rw [hgf2]; simp⟩, hv2⟩
  have hu1n : u1 ∉ ActV g S \ W := fun h => (mem_sdiff.mp h).2 hu1
  have hu2n : u2 ∉ ActV g S \ W := fun h => (mem_sdiff.mp h).2 hu2
  have hgf1' : g f1 = s(v1, u1) := by rw [hgf1, Sym2.eq_swap]
  have hgf2' : g f2 = s(v2, u2) := by rw [hgf2, Sym2.eq_swap]
  have hg2' : g2 = Function.update g f2 s(v2, v1) := by rw [hg2, Sym2.eq_swap]
  have hside2 := split2_half hL hConn hNB hCub hW'A hW'ne hW'neq hfne.symm hcut'
    hv2A hv1A hu2n hu1n hvne.symm hgf2' hgf1' hg2' hS2
  rcases hside1 with ⟨hL1, hConn1, hNB1, hCub1, hActV1, hlt1, hStar1⟩
  rcases hside2 with ⟨hL2, hConn2, hNB2, hCub2, hActV2, hlt2, hStar2⟩
  have hS1S2_disj : Disjoint S1 S2 := by
    rw [disjoint_left]
    intro e he1 he2
    rw [hS1, mem_insert] at he1
    rw [hS2, mem_insert] at he2
    rcases he1 with rfl | hI1
    · rcases he2 with h | hI2
      · exact hfne h
      · exact (mem_sdiff.mp ((mem_filter.mp hI2).2 u1 (by rw [hgf1]; simp))).2 hu1
    · rcases he2 with rfl | hI2
      · exact hv2 ((mem_filter.mp hI1).2 v2 (by rw [hgf2]; simp))
      · obtain ⟨a, ha⟩ : ∃ a, a ∈ g e := ⟨(g e).out.1, Sym2.out_fst_mem (g e)⟩
        exact (mem_sdiff.mp ((mem_filter.mp hI2).2 a ha)).2 ((mem_filter.mp hI1).2 a ha)
  have hS1S2_union : S1 ∪ S2 = S := by
    ext e
    rw [mem_union, hS1, hS2, mem_insert, mem_insert]
    constructor
    · rintro ((rfl | hI1) | (rfl | hI2))
      · exact hf1_S
      · exact (mem_filter.mp hI1).1
      · exact hf2_S
      · exact (mem_filter.mp hI2).1
    · intro heS
      rcases mem_s_cases (W := W) heS with hI1 | hC | hI2
      · exact Or.inl (Or.inr hI1)
      · rw [hcut] at hC
        rcases mem_insert.mp hC with rfl | hC
        · exact Or.inl (Or.inl rfl)
        · rw [mem_singleton.mp hC]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hI2)
  have hS1_sub : S1 ⊆ S := hS1S2_union ▸ subset_union_left
  have hS2_sub : S2 ⊆ S := hS1S2_union ▸ subset_union_right
  have hf1_S1 : f1 ∈ S1 := by rw [hS1]; exact mem_insert_self _ _
  have hf2_S2 : f2 ∈ S2 := by rw [hS2]; exact mem_insert_self _ _
  let toPair : (E → Fin 3) → (E → Fin 3) × (E → Fin 3) :=
    fun c => (fun e => if e ∈ S1 then c e else 0, fun e => if e ∈ S2 then c e else 0)
  let ofPair : (E → Fin 3) × (E → Fin 3) → (E → Fin 3) :=
    fun p e => if e ∈ S1 then p.1 e else if e ∈ S2 then p.2 e else 0
  let pairSet := (Col3 g1 S1 ×ˢ Col3 g2 S2).filter (fun p => p.1 f1 = p.2 f2)
  have htoPair : ∀ c ∈ Col3 g S, toPair c ∈ pairSet := by
    intro c hc
    have hceq : c f1 = c f2 := col3_cut2_eq hL hCub hc hWA hfne hcut
    have hc1 : (toPair c).1 ∈ Col3 g1 S1 := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun e he => if_neg he, fun e heS1 f hfS1 ⟨hef, v, hve, hvf⟩ => ?_⟩
      simp only [toPair, heS1, hfS1, ite_true]
      have hvA1 : v ∈ ActV g1 S1 := mem_actV_iff.mpr ⟨e, heS1, hve⟩
      rw [hActV1] at hvA1
      have he_star1 : e ∈ Star g1 S1 v := mem_filter.mpr ⟨heS1, hve⟩
      have hf_star1 : f ∈ Star g1 S1 v := mem_filter.mpr ⟨hfS1, hvf⟩
      rw [hStar1 v hvA1] at he_star1 hf_star1
      split_ifs at he_star1 hf_star1 with hvu2
      · subst v
        rcases mem_insert.mp he_star1 with rfl | he_er <;> rcases mem_insert.mp hf_star1 with rfl | hf_er
        · exact (hef rfl).elim
        · have hfS : f ∈ Star g S u2 := (mem_erase.mp hf_er).2
          have hf2f : f2 ≠ f := (mem_erase.mp hf_er).1.symm
          rw [hceq]
          exact (mem_filter.mp hc).2.2 f2 hf2_S f (mem_filter.mp hfS).1
            ⟨hf2f, u2, by rw [hgf2]; simp, (mem_filter.mp hfS).2⟩
        · have heS : e ∈ Star g S u2 := (mem_erase.mp he_er).2
          have he2 : e ≠ f2 := (mem_erase.mp he_er).1
          rw [hceq]
          exact (mem_filter.mp hc).2.2 e (mem_filter.mp heS).1 f2 hf2_S
            ⟨he2, u2, (mem_filter.mp heS).2, by rw [hgf2]; simp⟩
        · have heS := (mem_erase.mp he_er).2
          have hfS := (mem_erase.mp hf_er).2
          exact (mem_filter.mp hc).2.2 e (mem_filter.mp heS).1 f (mem_filter.mp hfS).1
            ⟨hef, u2, (mem_filter.mp heS).2, (mem_filter.mp hfS).2⟩
      · exact (mem_filter.mp hc).2.2 e (mem_filter.mp he_star1).1 f (mem_filter.mp hf_star1).1
          ⟨hef, v, (mem_filter.mp he_star1).2, (mem_filter.mp hf_star1).2⟩
    have hc2 : (toPair c).2 ∈ Col3 g2 S2 := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun e he => if_neg he, fun e heS2 f hfS2 ⟨hef, v, hve, hvf⟩ => ?_⟩
      simp only [toPair, heS2, hfS2, ite_true]
      have hvA2 : v ∈ ActV g2 S2 := mem_actV_iff.mpr ⟨e, heS2, hve⟩
      rw [hActV2] at hvA2
      have he_star2 : e ∈ Star g2 S2 v := mem_filter.mpr ⟨heS2, hve⟩
      have hf_star2 : f ∈ Star g2 S2 v := mem_filter.mpr ⟨hfS2, hvf⟩
      rw [hStar2 v hvA2] at he_star2 hf_star2
      split_ifs at he_star2 hf_star2 with hvv1
      · subst v
        rcases mem_insert.mp he_star2 with rfl | he_er <;> rcases mem_insert.mp hf_star2 with rfl | hf_er
        · exact (hef rfl).elim
        · have hfS : f ∈ Star g S v1 := (mem_erase.mp hf_er).2
          have hf1f : f1 ≠ f := (mem_erase.mp hf_er).1.symm
          rw [← hceq]
          exact (mem_filter.mp hc).2.2 f1 hf1_S f (mem_filter.mp hfS).1
            ⟨hf1f, v1, by rw [hgf1]; simp, (mem_filter.mp hfS).2⟩
        · have heS : e ∈ Star g S v1 := (mem_erase.mp he_er).2
          have he1 : e ≠ f1 := (mem_erase.mp he_er).1
          rw [← hceq]
          exact (mem_filter.mp hc).2.2 e (mem_filter.mp heS).1 f1 hf1_S
            ⟨he1, v1, (mem_filter.mp heS).2, by rw [hgf1]; simp⟩
        · have heS := (mem_erase.mp he_er).2
          have hfS := (mem_erase.mp hf_er).2
          exact (mem_filter.mp hc).2.2 e (mem_filter.mp heS).1 f (mem_filter.mp hfS).1
            ⟨hef, v1, (mem_filter.mp heS).2, (mem_filter.mp hfS).2⟩
      · exact (mem_filter.mp hc).2.2 e (mem_filter.mp he_star2).1 f (mem_filter.mp hf_star2).1
          ⟨hef, v, (mem_filter.mp he_star2).2, (mem_filter.mp hf_star2).2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hc1, hc2⟩, by simp [toPair, hf1_S1, hf2_S2, hceq]⟩
  have hofPair : ∀ p ∈ pairSet, ofPair p ∈ Col3 g S := by
    intro p hp
    obtain ⟨hp12, hpeq⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    rw [mem_filter]
    refine ⟨mem_univ _, fun e he => ?_, fun e heS f hfS ⟨hef, v, hve, hvf⟩ => ?_⟩
    · have h1 : e ∉ S1 := fun h => he (hS1_sub h)
      have h2 : e ∉ S2 := fun h => he (hS2_sub h)
      simp [ofPair, h1, h2]
    · have hvA : v ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, hve⟩
      by_cases hvW : v ∈ W
      · have he_star : e ∈ Star g S v := mem_filter.mpr ⟨heS, hve⟩
        have hf_star : f ∈ Star g S v := mem_filter.mpr ⟨hfS, hvf⟩
        have hst := hStar1 v hvW
        by_cases hvu2 : v = u2
        · subst v
          rw [if_pos rfl] at hst
          have hmem1 : ∀ x, x ∈ Star g S u2 → x ≠ f2 → x ∈ Star g1 S1 u2 := by
            intro x hx hx2
            rw [hst]
            exact mem_insert_of_mem (mem_erase.mpr ⟨hx2, hx⟩)
          have hnotS1 : f2 ∉ S1 := by
            intro h
            rw [hS1, mem_insert] at h
            rcases h with h | h
            · exact hfne h.symm
            · exact hv2 ((mem_filter.mp h).2 v2 (by rw [hgf2]; simp))
          by_cases he2 : e = f2
          · subst e
            have hf2' : f ≠ f2 := hef.symm
            have hf_st1 := hmem1 f hf_star hf2'
            have hf_S1 : f ∈ S1 := (mem_filter.mp hf_st1).1
            have hf1' : f1 ≠ f := by
              rintro rfl
              have hmem : u2 ∈ g f1 := (mem_filter.mp hf_star).2
              rw [hgf1, Sym2.mem_iff] at hmem
              rcases hmem with h | h
              · exact hune h.symm
              · exact hv1 (h ▸ hu2)
            have hcol_ne := (mem_filter.mp hp1).2.2 f1 hf1_S1 f hf_S1
              ⟨hf1', u2, by rw [hg1, Function.update_self]; simp, (mem_filter.mp hf_st1).2⟩
            simp only [ofPair, if_neg hnotS1, if_pos hf2_S2, if_pos hf_S1]
            rw [← hpeq]
            exact hcol_ne
          · by_cases hf2' : f = f2
            · subst f
              have he_st1 := hmem1 e he_star he2
              have he_S1 : e ∈ S1 := (mem_filter.mp he_st1).1
              have he1' : e ≠ f1 := by
                intro h
                rw [h] at he_star
                have hmem : u2 ∈ g f1 := (mem_filter.mp he_star).2
                rw [hgf1, Sym2.mem_iff] at hmem
                rcases hmem with h' | h'
                · exact hune h'.symm
                · exact hv1 (h' ▸ hu2)
              have hcol_ne := (mem_filter.mp hp1).2.2 e he_S1 f1 hf1_S1
                ⟨he1', u2, (mem_filter.mp he_st1).2, by rw [hg1, Function.update_self]; simp⟩
              simp only [ofPair, if_pos he_S1, if_neg hnotS1, if_pos hf2_S2]
              rw [← hpeq]
              exact hcol_ne
            · have he_st1 := hmem1 e he_star he2
              have hf_st1 := hmem1 f hf_star hf2'
              have he_S1 := (mem_filter.mp he_st1).1
              have hf_S1 := (mem_filter.mp hf_st1).1
              simp only [ofPair, if_pos he_S1, if_pos hf_S1]
              exact (mem_filter.mp hp1).2.2 e he_S1 f hf_S1
                ⟨hef, u2, (mem_filter.mp he_st1).2, (mem_filter.mp hf_st1).2⟩
        · rw [if_neg hvu2] at hst
          have he_st1 : e ∈ Star g1 S1 v := hst.symm ▸ he_star
          have hf_st1 : f ∈ Star g1 S1 v := hst.symm ▸ hf_star
          have he_S1 := (mem_filter.mp he_st1).1
          have hf_S1 := (mem_filter.mp hf_st1).1
          simp only [ofPair, if_pos he_S1, if_pos hf_S1]
          exact (mem_filter.mp hp1).2.2 e he_S1 f hf_S1
            ⟨hef, v, (mem_filter.mp he_st1).2, (mem_filter.mp hf_st1).2⟩
      · have hvW' : v ∈ ActV g S \ W := mem_sdiff.mpr ⟨hvA, hvW⟩
        have he_star : e ∈ Star g S v := mem_filter.mpr ⟨heS, hve⟩
        have hf_star : f ∈ Star g S v := mem_filter.mpr ⟨hfS, hvf⟩
        have hst := hStar2 v hvW'
        have hnotS1_of_S2 : ∀ x, x ∈ S2 → x ∉ S1 := fun x hx2 hx1' =>
          disjoint_left.mp hS1S2_disj hx1' hx2
        by_cases hvv1 : v = v1
        · subst v
          rw [if_pos rfl] at hst
          have hmem2 : ∀ x, x ∈ Star g S v1 → x ≠ f1 → x ∈ Star g2 S2 v1 := by
            intro x hx hx1'
            rw [hst]
            exact mem_insert_of_mem (mem_erase.mpr ⟨hx1', hx⟩)
          have hnotS1_f1 : f1 ∉ S2 := fun h => disjoint_left.mp hS1S2_disj hf1_S1 h
          by_cases he1 : e = f1
          · subst e
            have hf1' : f ≠ f1 := hef.symm
            have hf_st2 := hmem2 f hf_star hf1'
            have hf_S2 : f ∈ S2 := (mem_filter.mp hf_st2).1
            have hf_notS1 := hnotS1_of_S2 f hf_S2
            have hf2' : f2 ≠ f := by
              rintro rfl
              have hmem : v1 ∈ g f2 := (mem_filter.mp hf_star).2
              rw [hgf2, Sym2.mem_iff] at hmem
              rcases hmem with h | h
              · exact hv1 (h.symm ▸ hu2)
              · exact hvne h
            have hcol_ne := (mem_filter.mp hp2).2.2 f2 hf2_S2 f hf_S2
              ⟨hf2', v1, by rw [hg2, Function.update_self]; simp, (mem_filter.mp hf_st2).2⟩
            simp only [ofPair, if_pos hf1_S1, if_neg hf_notS1, if_pos hf_S2]
            rw [hpeq]
            exact hcol_ne
          · by_cases hf1' : f = f1
            · subst f
              have he_st2 := hmem2 e he_star he1
              have he_S2 : e ∈ S2 := (mem_filter.mp he_st2).1
              have he_notS1 := hnotS1_of_S2 e he_S2
              have he2' : e ≠ f2 := by
                intro h
                rw [h] at he_star
                have hmem : v1 ∈ g f2 := (mem_filter.mp he_star).2
                rw [hgf2, Sym2.mem_iff] at hmem
                rcases hmem with h' | h'
                · exact hv1 (h'.symm ▸ hu2)
                · exact hvne h'
              have hcol_ne := (mem_filter.mp hp2).2.2 e he_S2 f2 hf2_S2
                ⟨he2', v1, (mem_filter.mp he_st2).2, by rw [hg2, Function.update_self]; simp⟩
              simp only [ofPair, if_neg he_notS1, if_pos he_S2, if_pos hf1_S1]
              rw [hpeq]
              exact hcol_ne
            · have he_st2 := hmem2 e he_star he1
              have hf_st2 := hmem2 f hf_star hf1'
              have he_S2 := (mem_filter.mp he_st2).1
              have hf_S2 := (mem_filter.mp hf_st2).1
              simp only [ofPair, if_neg (hnotS1_of_S2 e he_S2), if_pos he_S2,
                         if_neg (hnotS1_of_S2 f hf_S2), if_pos hf_S2]
              exact (mem_filter.mp hp2).2.2 e he_S2 f hf_S2
                ⟨hef, v1, (mem_filter.mp he_st2).2, (mem_filter.mp hf_st2).2⟩
        · rw [if_neg hvv1] at hst
          have he_st2 : e ∈ Star g2 S2 v := hst.symm ▸ he_star
          have hf_st2 : f ∈ Star g2 S2 v := hst.symm ▸ hf_star
          have he_S2 := (mem_filter.mp he_st2).1
          have hf_S2 := (mem_filter.mp hf_st2).1
          simp only [ofPair, if_neg (hnotS1_of_S2 e he_S2), if_pos he_S2,
                     if_neg (hnotS1_of_S2 f hf_S2), if_pos hf_S2]
          exact (mem_filter.mp hp2).2.2 e he_S2 f hf_S2
            ⟨hef, v, (mem_filter.mp he_st2).2, (mem_filter.mp hf_st2).2⟩
  have hli : ∀ c ∈ Col3 g S, ofPair (toPair c) = c := by
    intro c hc
    ext e
    by_cases he1 : e ∈ S1
    · simp [ofPair, toPair, he1]
    · by_cases he2 : e ∈ S2
      · simp [ofPair, toPair, he1, he2]
      · have heS : e ∉ S := fun h => by
          rw [← hS1S2_union, mem_union] at h
          exact h.elim he1 he2
        simp [ofPair, he1, he2, (mem_filter.mp hc).2.1 e heS]
  have hri : ∀ p ∈ pairSet, toPair (ofPair p) = p := by
    intro p hp
    obtain ⟨hp12, _⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    ext e
    · by_cases he1 : e ∈ S1
      · simp [toPair, ofPair, he1]
      · simp [toPair, he1, (mem_filter.mp hp1).2.1 e he1]
    · by_cases he2 : e ∈ S2
      · have he1 : e ∉ S1 := fun h => disjoint_left.mp hS1S2_disj h he2
        simp [toPair, ofPair, he1, he2]
      · simp [toPair, he2, (mem_filter.mp hp2).2.1 e he2]
  have hColCard : (Col3 g S).card = pairSet.card :=
    card_bij (fun c _ => toPair c) htoPair
      (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
      (fun p hp => ⟨ofPair p, hofPair p hp, hri p hp⟩)
  have hCol3Eq : 3 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card := by
    let F1 : Fin 3 → Finset (E → Fin 3) := fun k => (Col3 g1 S1).filter (fun c1 => c1 f1 = k)
    let F2 : Fin 3 → Finset (E → Fin 3) := fun k => (Col3 g2 S2).filter (fun c2 => c2 f2 = k)
    have hpart : pairSet = Finset.univ.biUnion (fun k : Fin 3 => F1 k ×ˢ F2 k) := by
      ext ⟨c1, c2⟩
      simp only [pairSet, F1, F2, mem_filter, mem_product, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨c1 f1, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
      · rintro ⟨k, ⟨h1, hk1⟩, ⟨h2, hk2⟩⟩
        exact ⟨⟨h1, h2⟩, hk1.trans hk2.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) (fun k => F1 k ×ˢ F2 k) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro ⟨c1, c2⟩ ha hb
      simp only [F1, mem_product, mem_filter] at ha hb
      exact hab (ha.1.2.symm.trans hb.1.2)
    have hpair_card : pairSet.card = ∑ k : Fin 3, (F1 k).card * (F2 k).card := by
      rw [hpart, card_biUnion hdisj]
      refine sum_congr rfl fun k _ => card_product _ _
    obtain ⟨ρ0, hρ0⟩ := exists_rot hCub
    obtain ⟨ρ1, hρ1⟩ := exists_rot hCub1
    obtain ⟨ρ2, hρ2⟩ := exists_rot hCub2
    rw [hColCard, hpair_card, mul_sum]
    have hterm : ∀ k : Fin 3, 3 * ((F1 k).card * (F2 k).card) = (Col3 g1 S1).card * (F2 k).card := by
      intro k
      rw [← mul_assoc, (col3_color_fiber hL1 hCub1 hρ1 hf1_S1 k).1]
    rw [sum_congr rfl (fun k _ => hterm k), ← mul_sum]
    have hF2_sum : ∑ k : Fin 3, (F2 k).card = (Col3 g2 S2).card := by
      rw [← card_biUnion]
      · congr 1
        ext c2
        simp [F2]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro c2 ha hb
        exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    rw [hF2_sum]
  refine ⟨hL1, hConn1, hNB1, hCub1, hlt1, hL2, hConn2, hNB2, hCub2, hlt2, hCol3Eq, ?_⟩
  intro ρ ρ1 ρ2 hρ hρ1 hρ2
  have hf2_u2 : f2 ∈ Star g S u2 := mem_filter.mpr ⟨hf2_S, by rw [hgf2]; simp⟩
  have hf1_v1 : f1 ∈ Star g S v1 := mem_filter.mpr ⟨hf1_S, by rw [hgf1]; simp⟩
  have hi2 : ∃ i2 : Fin 3, ρ u2 i2 = f2 := by
    have : f2 ∈ Finset.univ.image (ρ u2) := by rw [hρ u2 (hWA hu2)]; exact hf2_u2
    obtain ⟨i2, _, hi2⟩ := mem_image.mp this
    exact ⟨i2, hi2⟩
  have hi1 : ∃ i1 : Fin 3, ρ v1 i1 = f1 := by
    have : f1 ∈ Finset.univ.image (ρ v1) := by rw [hρ v1 (mem_sdiff.mp hv1A).1]; exact hf1_v1
    obtain ⟨i1, _, hi1⟩ := mem_image.mp this
    exact ⟨i1, hi1⟩
  obtain ⟨i2, hi2⟩ := hi2
  obtain ⟨i1, hi1⟩ := hi1
  let ρ1a : V → Fin 3 → E := fun v => if v = u2 then Function.update (ρ u2) i2 f1 else ρ v
  let ρ2a : V → Fin 3 → E := fun v => if v = v1 then Function.update (ρ v1) i1 f2 else ρ v
  have hρ1a : Rot g1 S1 ρ1a := by
    intro v hv
    rw [hActV1] at hv
    rw [hStar1 v hv]
    simp only [ρ1a]
    split_ifs with hvu2
    · subst v
      ext e
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i2
        · subst hj; rw [Function.update_self]; exact Or.inl rfl
        · rw [Function.update_of_ne hj]
          have hne : ρ u2 j ≠ f2 := by
            intro h
            apply hj
            exact rot_inj hCub hρ (hWA hu2) (h.trans hi2.symm)
          have hmem : ρ u2 j ∈ Star g S u2 := by
            rw [← hρ u2 (hWA hu2)]; exact mem_image_of_mem _ (mem_univ j)
          exact Or.inr ⟨hne, hmem⟩
      · rintro (rfl | ⟨hne, hmem⟩)
        · exact ⟨i2, Function.update_self _ _ _⟩
        · rw [← hρ u2 (hWA hu2), mem_image] at hmem
          obtain ⟨j, _, rfl⟩ := hmem
          have hj : j ≠ i2 := fun h => hne (by subst h; exact hi2)
          exact ⟨j, Function.update_of_ne hj _ _⟩
    · exact hρ v (hWA hv)
  have hρ2a : Rot g2 S2 ρ2a := by
    intro v hv
    rw [hActV2] at hv
    rw [hStar2 v hv]
    simp only [ρ2a]
    split_ifs with hvv1
    · subst v
      ext e
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = i1
        · subst hj; rw [Function.update_self]; exact Or.inl rfl
        · rw [Function.update_of_ne hj]
          have hne : ρ v1 j ≠ f1 := by
            intro h
            apply hj
            exact rot_inj hCub hρ (mem_sdiff.mp hv1A).1 (h.trans hi1.symm)
          have hmem : ρ v1 j ∈ Star g S v1 := by
            rw [← hρ v1 (mem_sdiff.mp hv1A).1]; exact mem_image_of_mem _ (mem_univ j)
          exact Or.inr ⟨hne, hmem⟩
      · rintro (rfl | ⟨hne, hmem⟩)
        · exact ⟨i1, Function.update_self _ _ _⟩
        · rw [← hρ v1 (mem_sdiff.mp hv1A).1, mem_image] at hmem
          obtain ⟨j, _, rfl⟩ := hmem
          have hj : j ≠ i1 := fun h => hne (by subst h; exact hi1)
          exact ⟨j, Function.update_of_ne hj _ _⟩
    · exact hρ v (mem_sdiff.mp hv).1
  have hsgn_mul : ∀ c ∈ Col3 g S,
      ColSgn g S ρ c = ColSgn g1 S1 ρ1a (toPair c).1 * ColSgn g2 S2 ρ2a (toPair c).2 := by
    intro c hc
    have hceq : c f1 = c f2 := col3_cut2_eq hL hCub hc hWA hfne hcut
    have hW_disj : Disjoint W (ActV g S \ W) := disjoint_sdiff_self_right
    have hW_union : W ∪ (ActV g S \ W) = ActV g S := union_sdiff_of_subset hWA
    simp only [ColSgn]
    rw [← hW_union, prod_union hW_disj, hActV1, hActV2]
    congr 1
    · refine prod_congr rfl fun v hv => ?_
      have hst : ∀ j : Fin 3, (toPair c).1 (ρ1a v j) = c (ρ v j) := by
        intro j
        have hmem1 : ρ1a v j ∈ S1 :=
          (mem_star_iff.mp (by rw [← hρ1a v (hActV1 ▸ hv)]; exact mem_image_of_mem _ (mem_univ j))).1
        simp only [toPair, if_pos hmem1, ρ1a]
        split_ifs with hvu2
        · subst v
          by_cases hj : j = i2
          · subst hj; rw [Function.update_self, hi2, hceq]
          · rw [Function.update_of_ne hj]
        · rfl
      rw [hst 0, hst 1, hst 2]
    · refine prod_congr rfl fun v hv => ?_
      have hst : ∀ j : Fin 3, (toPair c).2 (ρ2a v j) = c (ρ v j) := by
        intro j
        have hmem2 : ρ2a v j ∈ S2 :=
          (mem_star_iff.mp (by rw [← hρ2a v (hActV2 ▸ hv)]; exact mem_image_of_mem _ (mem_univ j))).1
        simp only [toPair, if_pos hmem2, ρ2a]
        split_ifs with hvv1
        · subst v
          by_cases hj : j = i1
          · subst hj; rw [Function.update_self, hi1, hceq]
          · rw [Function.update_of_ne hj]
        · rfl
      rw [hst 0, hst 1, hst 2]
  have hsig_eq : 3 * SigSum g S ρ = SigSum g1 S1 ρ1a * SigSum g2 S2 ρ2a := by
    have hsum1 : SigSum g S ρ =
        ∑ p ∈ pairSet, ColSgn g1 S1 ρ1a p.1 * ColSgn g2 S2 ρ2a p.2 := by
      simp only [SigSum]
      rw [sum_congr rfl hsgn_mul]
      exact sum_bij (fun c _ => toPair c) htoPair
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun p hp => ⟨ofPair p, hofPair p hp, hri p hp⟩)
        (fun _ _ => rfl)
    let F1 : Fin 3 → Finset (E → Fin 3) := fun k => (Col3 g1 S1).filter (fun c1 => c1 f1 = k)
    let F2 : Fin 3 → Finset (E → Fin 3) := fun k => (Col3 g2 S2).filter (fun c2 => c2 f2 = k)
    have hpart : pairSet = Finset.univ.biUnion (fun k : Fin 3 => F1 k ×ˢ F2 k) := by
      ext ⟨c1, c2⟩
      simp only [pairSet, F1, F2, mem_filter, mem_product, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, heq⟩
        exact ⟨c1 f1, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩
      · rintro ⟨k, ⟨h1, hk1⟩, ⟨h2, hk2⟩⟩
        exact ⟨⟨h1, h2⟩, hk1.trans hk2.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) (fun k => F1 k ×ˢ F2 k) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro ⟨c1, c2⟩ ha hb
      simp only [F1, mem_product, mem_filter] at ha hb
      exact hab (ha.1.2.symm.trans hb.1.2)
    rw [hsum1, hpart, sum_biUnion hdisj]
    have hprod_sum : ∀ k : Fin 3,
        ∑ p ∈ F1 k ×ˢ F2 k, ColSgn g1 S1 ρ1a p.1 * ColSgn g2 S2 ρ2a p.2 =
          (∑ c1 ∈ F1 k, ColSgn g1 S1 ρ1a c1) * (∑ c2 ∈ F2 k, ColSgn g2 S2 ρ2a c2) := by
      intro k
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun c1 _ => ?_
      dsimp only
      rw [← mul_sum]
    rw [sum_congr rfl (fun k _ => hprod_sum k), mul_sum]
    have hterm : ∀ k : Fin 3,
        3 * ((∑ c1 ∈ F1 k, ColSgn g1 S1 ρ1a c1) * (∑ c2 ∈ F2 k, ColSgn g2 S2 ρ2a c2)) =
          SigSum g1 S1 ρ1a * (∑ c2 ∈ F2 k, ColSgn g2 S2 ρ2a c2) := by
      intro k
      rw [← mul_assoc, (col3_color_fiber hL1 hCub1 hρ1a hf1_S1 k).2]
    rw [sum_congr rfl (fun k _ => hterm k), ← mul_sum]
    have hF2_sum : ∑ k : Fin 3, (∑ c2 ∈ F2 k, ColSgn g2 S2 ρ2a c2) = SigSum g2 S2 ρ2a := by
      rw [← sum_biUnion]
      · congr 1
        ext c2
        simp [F2]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro c2 ha hb
        exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    rw [hF2_sum]
  have hnat : 3 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1a).natAbs * (SigSum g2 S2 ρ2a).natAbs := by
    have := congrArg Int.natAbs hsig_eq
    simpa [Int.natAbs_mul] using this
  rw [hnat, rot_sigSum_natAbs hCub1 hρ1a hρ1, rot_sigSum_natAbs hCub2 hρ2a hρ2]

end Split2Sec

section Split3Sec

variable {V E : Type} [Fintype E]

private lemma card3_ne {α : Type} {a b d : α} (h : ({a, b, d} : Finset α).card = 3) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  have h01 : a ≠ b := by
    intro h'; subst h'
    have : ({a, a, d} : Finset α) = {a, d} := by ext x; simp
    rw [this] at h; have := card_le_two (a := a) (b := d); omega
  have h02 : a ≠ d := by
    intro h'; subst h'
    have : ({a, b, a} : Finset α) = {a, b} := by ext x; simp; tauto
    rw [this] at h; have := card_le_two (a := a) (b := b); omega
  have h12 : b ≠ d := by
    intro h'; subst h'
    have : ({a, b, b} : Finset α) = {a, b} := by ext x; simp
    rw [this] at h; have := card_le_two (a := a) (b := b); omega
  exact ⟨h01, h02, h12⟩

private lemma split3_half {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hCub : Cubic g S)
    (h3cut : ∀ U ⊆ ActV g S, U.Nonempty → U ≠ ActV g S → 3 ≤ (Cut g S U).card)
    {W : Finset V} (hWA : W ⊆ ActV g S)
    {f0 f1 f2 : E} (hfcard : ({f0, f1, f2} : Finset E).card = 3) (hcut : Cut g S W = {f0, f1, f2})
    {w0 w1 w2 x0 x1 x2 : V}
    (hwsub : ({w0, w1, w2} : Finset V) ⊆ W) (hwcard : ({w0, w1, w2} : Finset V).card = 3)
    (hxdisj : Disjoint ({x0, x1, x2} : Finset V) W) (hxcard : ({x0, x1, x2} : Finset V).card = 3)
    (hgf0 : g f0 = s(w0, x0)) (hgf1 : g f1 = s(w1, x1)) (hgf2 : g f2 = s(w2, x2))
    {g' : E → Sym2 V} {S' : Finset E}
    (hg' : g' = Function.update (Function.update g f1 s(w1, x0)) f2 s(w2, x0))
    (hS' : S' = Ind g S W ∪ {f0, f1, f2}) :
    Loop g' ∧ Conn g' S' ∧ NoBridge g' S' ∧ Cubic g' S' ∧
    ActV g' S' = insert x0 W ∧ (ActV g' S').card < (ActV g S).card ∧
    Star g' S' x0 = {f0, f1, f2} ∧ (∀ v ∈ W, Star g' S' v = Star g S v) := by
  obtain ⟨hf01, hf02, hf12⟩ := card3_ne hfcard
  obtain ⟨hw01, hw02, hw12⟩ := card3_ne hwcard
  obtain ⟨hx01, hx02, hx12⟩ := card3_ne hxcard
  have hw0 : w0 ∈ W := hwsub (by simp)
  have hw1 : w1 ∈ W := hwsub (by simp)
  have hw2 : w2 ∈ W := hwsub (by simp)
  have hx0 : x0 ∉ W := disjoint_left.mp hxdisj (by simp)
  have hx1 : x1 ∉ W := disjoint_left.mp hxdisj (by simp)
  have hx2 : x2 ∉ W := disjoint_left.mp hxdisj (by simp)
  have hf0_S : f0 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f0 ∈ Cut g S W)).1
  have hf1_S : f1 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f1 ∈ Cut g S W)).1
  have hf2_S : f2 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f2 ∈ Cut g S W)).1
  have hx1A : x1 ∈ ActV g S := mem_actV_iff.mpr ⟨f1, hf1_S, by rw [hgf1]; simp⟩
  have hLoop' : Loop g' := by
    intro e
    rw [hg']
    by_cases he2 : e = f2
    · subst he2; rw [Function.update_self, Sym2.mk_isDiag_iff]; exact fun h => hx0 (h ▸ hw2)
    · rw [Function.update_of_ne he2]
      by_cases he1 : e = f1
      · subst he1; rw [Function.update_self, Sym2.mk_isDiag_iff]; exact fun h => hx0 (h ▸ hw1)
      · rw [Function.update_of_ne he1]; exact hL e
  have hgf'0 : g' f0 = s(w0, x0) := by
    rw [hg', Function.update_of_ne hf02, Function.update_of_ne hf01, hgf0]
  have hgf'1 : g' f1 = s(w1, x0) := by
    rw [hg', Function.update_of_ne hf12, Function.update_self]
  have hgf'2 : g' f2 = s(w2, x0) := by
    rw [hg', Function.update_self]
  have hStar'_x0 : Star g' S' x0 = {f0, f1, f2} := by
    ext e
    simp only [Star, mem_filter, hS', mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨heI | h3, hxe⟩
      · exfalso
        have hne1 : e ≠ f1 := by rintro rfl; exact hx1 (heI.2 x1 (by rw [hgf1]; simp))
        have hne2 : e ≠ f2 := by rintro rfl; exact hx2 (heI.2 x2 (by rw [hgf2]; simp))
        have hge : g' e = g e := by rw [hg', Function.update_of_ne hne2, Function.update_of_ne hne1]
        exact hx0 (heI.2 x0 (hge ▸ hxe))
      · exact h3
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [hgf'0]; simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hgf'1]; simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [hgf'2]; simp⟩
  have hStar'_W : ∀ v ∈ W, Star g' S' v = Star g S v := by
    intro v hv
    ext e
    by_cases he0 : e = f0
    · subst e; simp [Star, hS', hgf'0, hgf0, hf0_S]
    · by_cases he1 : e = f1
      · subst e
        have h1 : v ∈ g' f1 ↔ v = w1 := by
          rw [hgf'1, Sym2.mem_iff]; exact ⟨fun h => h.elim id (fun h => (hx0 (h ▸ hv)).elim), Or.inl⟩
        have h2 : v ∈ g f1 ↔ v = w1 := by
          rw [hgf1, Sym2.mem_iff]; exact ⟨fun h => h.elim id (fun h => (hx1 (h ▸ hv)).elim), Or.inl⟩
        simp [Star, hS', h1, h2, hf1_S]
      · by_cases he2 : e = f2
        · subst e
          have h1 : v ∈ g' f2 ↔ v = w2 := by
            rw [hgf'2, Sym2.mem_iff]; exact ⟨fun h => h.elim id (fun h => (hx0 (h ▸ hv)).elim), Or.inl⟩
          have h2 : v ∈ g f2 ↔ v = w2 := by
            rw [hgf2, Sym2.mem_iff]; exact ⟨fun h => h.elim id (fun h => (hx2 (h ▸ hv)).elim), Or.inl⟩
          simp [Star, hS', h1, h2, hf2_S]
        · have he_not_cut : e ∉ Cut g S W := by rw [hcut]; simp [he0, he1, he2]
          have hge : g' e = g e := by rw [hg', Function.update_of_ne he2, Function.update_of_ne he1]
          simp only [Star, mem_filter, hS', mem_union, mem_insert, mem_singleton, he0, he1, he2,
                     or_self, or_false, hge]
          constructor
          · rintro ⟨heI, hve⟩; exact ⟨heI.1, hve⟩
          · rintro ⟨heS, hve⟩
            refine ⟨⟨heS, fun u hue => ?_⟩, hve⟩
            by_contra huW
            exact he_not_cut (mem_filter.mpr ⟨heS, ⟨v, hv, hve⟩, u, huW, hue⟩)
  have hActV' : ActV g' S' = insert x0 W := by
    ext v
    constructor
    · intro hv
      obtain ⟨e, heS', hve⟩ := mem_actV_iff.mp hv
      rw [hS', mem_union, mem_insert, mem_insert, mem_singleton] at heS'
      rcases heS' with heI | (rfl | rfl | rfl)
      · have hne1 : e ≠ f1 := by rintro rfl; exact hx1 ((mem_filter.mp heI).2 x1 (by rw [hgf1]; simp))
        have hne2 : e ≠ f2 := by rintro rfl; exact hx2 ((mem_filter.mp heI).2 x2 (by rw [hgf2]; simp))
        have hge : g' e = g e := by rw [hg', Function.update_of_ne hne2, Function.update_of_ne hne1]
        exact mem_insert_of_mem ((mem_filter.mp heI).2 v (hge ▸ hve))
      · rw [hgf'0, Sym2.mem_iff] at hve; rcases hve with rfl | rfl<;> [exact mem_insert_of_mem hw0; exact mem_insert_self _ _]
      · rw [hgf'1, Sym2.mem_iff] at hve; rcases hve with rfl | rfl<;> [exact mem_insert_of_mem hw1; exact mem_insert_self _ _]
      · rw [hgf'2, Sym2.mem_iff] at hve; rcases hve with rfl | rfl<;> [exact mem_insert_of_mem hw2; exact mem_insert_self _ _]
    · intro hv
      rcases mem_insert.mp hv with rfl | hvW
      · exact mem_actV_iff.mpr ⟨f0, by rw [hS']; simp, by rw [hgf'0]; simp⟩
      · have hne : (Star g' S' v).Nonempty := by
          rw [hStar'_W v hvW, ← card_pos, hCub.2 v (hWA hvW)]
          omega
        obtain ⟨e, he⟩ := hne
        exact mem_actV_iff.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  have hCub' : Cubic g' S' := by
    refine ⟨⟨f0, by rw [hS']; simp⟩, fun v hv => ?_⟩
    rw [hActV', mem_insert] at hv
    rcases hv with rfl | hvW
    · rw [hStar'_x0, hfcard]
    · rw [hStar'_W v hvW, hCub.2 v (hWA hvW)]
  have hCut2 : ∀ U ⊆ insert x0 W, U.Nonempty → U ≠ insert x0 W → 2 ≤ (Cut g' S' U).card := by
    suffices haux : ∀ U ⊆ insert x0 W, x0 ∉ U → U.Nonempty → 2 ≤ (Cut g' S' U).card by
      intro U hUA hUne hUneq
      by_cases hx0U : x0 ∈ U
      · let U' := insert x0 W \ U
        have hU'A : U' ⊆ insert x0 W := sdiff_subset
        have hx0U' : x0 ∉ U' := fun h => (mem_sdiff.mp h).2 hx0U
        have hU'ne : U'.Nonempty := sdiff_nonempty.mpr (fun h => hUneq (Subset.antisymm hUA h))
        have hcut_eq : Cut g' S' U' = Cut g' S' U := by
          have := cut_sdiff (g := g') (S := S') (W := U) (hActV' ▸ hUA)
          rwa [hActV'] at this
        rw [← hcut_eq]
        exact haux U' hU'A hx0U' hU'ne
      · exact haux U hUA hx0U hUne
    intro U hUA hx0U hUne
    have hUW : U ⊆ W := fun u hu => by
      rcases mem_insert.mp (hUA hu) with rfl | huW
      · exact (hx0U hu).elim
      · exact huW
    by_cases hUeq : U = W
    · subst U
      have hcut_eq : Cut g' S' W = {f0, f1, f2} := by
        ext e
        simp only [Cut, mem_filter, hS', mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨heI | h3, ⟨u, huW, hue⟩, v, hvW, hve⟩
          · exfalso
            have hne1 : e ≠ f1 := by rintro rfl; exact hx1 (heI.2 x1 (by rw [hgf1]; simp))
            have hne2 : e ≠ f2 := by rintro rfl; exact hx2 (heI.2 x2 (by rw [hgf2]; simp))
            have hge : g' e = g e := by rw [hg', Function.update_of_ne hne2, Function.update_of_ne hne1]
            exact hvW (heI.2 v (hge ▸ hve))
          · exact h3
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), ⟨w0, hw0, by rw [hgf'0]; simp⟩, x0, hx0, by rw [hgf'0]; simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ⟨w1, hw1, by rw [hgf'1]; simp⟩, x0, hx0, by rw [hgf'1]; simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ⟨w2, hw2, by rw [hgf'2]; simp⟩, x0, hx0, by rw [hgf'2]; simp⟩
      rw [hcut_eq, hfcard]; omega
    · have hcut_eq : Cut g' S' U = Cut g S U := by
        have hx1U : x1 ∉ U := fun h => hx1 (hUW h)
        have hx2U : x2 ∉ U := fun h => hx2 (hUW h)
        ext e
        by_cases he0 : e = f0
        · subst e; simp [Cut, hS', hgf'0, hgf0, hf0_S]
        · by_cases he1 : e = f1
          · subst e
            have h1 : ((∃ u ∈ U, u ∈ g' f1) ∧ ∃ v, v ∉ U ∧ v ∈ g' f1) ↔ w1 ∈ U := by
              constructor
              · rintro ⟨⟨u, huU, hue⟩, _⟩
                rw [hgf'1, Sym2.mem_iff] at hue
                rcases hue with rfl | rfl<;> [exact huU; exact (hx0U huU).elim]
              · intro hw1U; exact ⟨⟨w1, hw1U, by rw [hgf'1]; simp⟩, x0, hx0U, by rw [hgf'1]; simp⟩
            have h2 : ((∃ u ∈ U, u ∈ g f1) ∧ ∃ v, v ∉ U ∧ v ∈ g f1) ↔ w1 ∈ U := by
              constructor
              · rintro ⟨⟨u, huU, hue⟩, _⟩
                rw [hgf1, Sym2.mem_iff] at hue
                rcases hue with rfl | rfl<;> [exact huU; exact (hx1U huU).elim]
              · intro hw1U; exact ⟨⟨w1, hw1U, by rw [hgf1]; simp⟩, x1, hx1U, by rw [hgf1]; simp⟩
            simp [Cut, hS', h1, h2, hf1_S]
          · by_cases he2 : e = f2
            · subst e
              have h1 : ((∃ u ∈ U, u ∈ g' f2) ∧ ∃ v, v ∉ U ∧ v ∈ g' f2) ↔ w2 ∈ U := by
                constructor
                · rintro ⟨⟨u, huU, hue⟩, _⟩
                  rw [hgf'2, Sym2.mem_iff] at hue
                  rcases hue with rfl | rfl<;> [exact huU; exact (hx0U huU).elim]
                · intro hw2U; exact ⟨⟨w2, hw2U, by rw [hgf'2]; simp⟩, x0, hx0U, by rw [hgf'2]; simp⟩
              have h2 : ((∃ u ∈ U, u ∈ g f2) ∧ ∃ v, v ∉ U ∧ v ∈ g f2) ↔ w2 ∈ U := by
                constructor
                · rintro ⟨⟨u, huU, hue⟩, _⟩
                  rw [hgf2, Sym2.mem_iff] at hue
                  rcases hue with rfl | rfl<;> [exact huU; exact (hx2U huU).elim]
                · intro hw2U; exact ⟨⟨w2, hw2U, by rw [hgf2]; simp⟩, x2, hx2U, by rw [hgf2]; simp⟩
              simp [Cut, hS', h1, h2, hf2_S]
            · have he_not_cut : e ∉ Cut g S W := by rw [hcut]; simp [he0, he1, he2]
              have hge : g' e = g e := by rw [hg', Function.update_of_ne he2, Function.update_of_ne he1]
              simp only [Cut, mem_filter, hS', mem_union, mem_insert, mem_singleton, he0, he1, he2,
                         or_self, or_false, hge]
              constructor
              · rintro ⟨heI, h1, h2⟩; exact ⟨heI.1, h1, h2⟩
              · rintro ⟨heS, ⟨u, huU, hue⟩, v, hvU, hve⟩
                refine ⟨⟨heS, fun y hy => ?_⟩, ⟨u, huU, hue⟩, v, hvU, hve⟩
                by_contra hyW
                exact he_not_cut (mem_filter.mpr ⟨heS, ⟨u, hUW huU, hue⟩, y, hyW, hy⟩)
      have hUA' : U ⊆ ActV g S := hUW.trans hWA
      have hUneq' : U ≠ ActV g S := by
        intro h
        apply hx1
        have : x1 ∈ U := h.symm ▸ hx1A
        exact hUW this
      rw [hcut_eq]
      exact Nat.le_trans (by decide) (h3cut U hUA' hUne hUneq')
  have hConn' : Conn g' S' := by
    refine ⟨⟨f0, by rw [hS']; simp⟩, fun U hUA hUne hUneq => ?_⟩
    rw [hActV'] at hUA hUneq
    exact card_pos.mp (by have := hCut2 U hUA hUne hUneq; omega)
  have hNB' : NoBridge g' S' := by
    intro U hUA
    rw [hActV'] at hUA
    by_cases hUne : U.Nonempty
    · by_cases hUneq : U = insert x0 W
      · subst hUneq
        rw [← hActV']
        have hempty : Cut g' S' (ActV g' S') = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heS', _, v, hvA, hve⟩ := mem_filter.mp he
          exact hvA (mem_actV_iff.mpr ⟨e, heS', hve⟩)
        rw [hempty, card_empty]; omega
      · have := hCut2 U hUA hUne hUneq; omega
    · rw [not_nonempty_iff_eq_empty.mp hUne]
      have hempty : Cut g' S' ∅ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨_, ⟨u, hu, _⟩, _⟩ := mem_filter.mp he
        exact notMem_empty u hu
      rw [hempty, card_empty]; omega
  have hlt : (ActV g' S').card < (ActV g S).card := by
    rw [hActV']
    have hx0A : x0 ∈ ActV g S := mem_actV_iff.mpr ⟨f0, hf0_S, by rw [hgf0]; simp⟩
    have hsub : insert x0 W ⊆ ActV g S := insert_subset hx0A hWA
    have hne : insert x0 W ≠ ActV g S := by
      intro h
      have : x1 ∈ insert x0 W := h.symm ▸ hx1A
      rcases mem_insert.mp this with h1 | h2
      · exact hx01 h1.symm
      · exact hx1 h2
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact ⟨hLoop', hConn', hNB', hCub', hActV', hlt, hStar'_x0, hStar'_W⟩

private lemma split3_main {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hCub : Cubic g S)
    {g1 : E → Sym2 V} {S1 : Finset E} {g2 : E → Sym2 V} {S2 : Finset E}
    (hSp : Split3 g S g1 S1 g2 S2) :
    Loop g1 ∧ Conn g1 S1 ∧ NoBridge g1 S1 ∧ Cubic g1 S1 ∧ (ActV g1 S1).card < (ActV g S).card ∧
    Loop g2 ∧ Conn g2 S2 ∧ NoBridge g2 S2 ∧ Cubic g2 S2 ∧ (ActV g2 S2).card < (ActV g S).card ∧
    6 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card ∧
    ∀ ρ ρ1 ρ2, Rot g S ρ → Rot g1 S1 ρ1 → Rot g2 S2 ρ2 →
      6 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1).natAbs * (SigSum g2 S2 ρ2).natAbs := by
  rcases hSp with ⟨h3cut, W, hWA, _, _, f0, f1, f2, hfcard, hcut,
    u0, u1, u2, v0, v1, v2, husub, hucard, hvdisj, hvcard,
    hgf0, hgf1, hgf2, hg1, hS1, hg2, hS2⟩
  obtain ⟨hf01, hf02, hf12⟩ := card3_ne hfcard
  have hf0_S : f0 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f0 ∈ Cut g S W)).1
  have hf1_S : f1 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f1 ∈ Cut g S W)).1
  have hf2_S : f2 ∈ S := (mem_filter.mp (by rw [hcut]; simp : f2 ∈ Cut g S W)).1
  have hu0 : u0 ∈ W := husub (by simp)
  have hu1 : u1 ∈ W := husub (by simp)
  have hu2 : u2 ∈ W := husub (by simp)
  have hv0 : v0 ∉ W := disjoint_left.mp hvdisj (by simp)
  have hv1 : v1 ∉ W := disjoint_left.mp hvdisj (by simp)
  have hv2 : v2 ∉ W := disjoint_left.mp hvdisj (by simp)
  have hside1 := split3_half hL hCub h3cut hWA hfcard hcut husub hucard hvdisj hvcard
    hgf0 hgf1 hgf2 hg1 hS1
  have hW'A : ActV g S \ W ⊆ ActV g S := sdiff_subset
  have hcut' : Cut g S (ActV g S \ W) = {f0, f1, f2} := by rw [cut_sdiff hWA, hcut]
  have hvsub' : ({v0, v1, v2} : Finset V) ⊆ ActV g S \ W := by
    intro v hv
    refine mem_sdiff.mpr ⟨?_, disjoint_left.mp hvdisj hv⟩
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_actV_iff.mpr ⟨f0, hf0_S, by rw [hgf0]; simp⟩
    · exact mem_actV_iff.mpr ⟨f1, hf1_S, by rw [hgf1]; simp⟩
    · exact mem_actV_iff.mpr ⟨f2, hf2_S, by rw [hgf2]; simp⟩
  have hudisj' : Disjoint ({u0, u1, u2} : Finset V) (ActV g S \ W) := by
    rw [disjoint_left]
    intro u hu1' hu2'
    exact (mem_sdiff.mp hu2').2 (husub hu1')
  have hgf0' : g f0 = s(v0, u0) := by rw [hgf0, Sym2.eq_swap]
  have hgf1' : g f1 = s(v1, u1) := by rw [hgf1, Sym2.eq_swap]
  have hgf2' : g f2 = s(v2, u2) := by rw [hgf2, Sym2.eq_swap]
  have hg2' : g2 = Function.update (Function.update g f1 s(v1, u0)) f2 s(v2, u0) := by
    rw [hg2, Sym2.eq_swap (a := u0) (b := v2)]
    congr 2
    exact Sym2.eq_swap
  have hside2 := split3_half hL hCub h3cut hW'A hfcard hcut' hvsub' hvcard hudisj' hucard
    hgf0' hgf1' hgf2' hg2' hS2
  rcases hside1 with ⟨hL1, hConn1, hNB1, hCub1, hActV1, hlt1, hStar1_v0, hStar1_W⟩
  rcases hside2 with ⟨hL2, hConn2, hNB2, hCub2, hActV2, hlt2, hStar2_u0, hStar2_W⟩
  have hS1S2_inter : S1 ∩ S2 = {f0, f1, f2} := by
    ext e
    rw [mem_inter, hS1, hS2, mem_union, mem_union]
    constructor
    · rintro ⟨hI1 | h3, hI2 | h3'⟩
      · exfalso
        obtain ⟨a, ha⟩ : ∃ a, a ∈ g e := ⟨(g e).out.1, Sym2.out_fst_mem (g e)⟩
        exact (mem_sdiff.mp ((mem_filter.mp hI2).2 a ha)).2 ((mem_filter.mp hI1).2 a ha)
      · exact h3'
      · exact h3
      · exact h3
    · intro h3
      exact ⟨Or.inr h3, Or.inr h3⟩
  have hS1S2_union : S1 ∪ S2 = S := by
    ext e
    rw [mem_union, hS1, hS2]
    constructor
    · intro h
      rcases h with h | h <;> rw [mem_union] at h
      · rcases h with hI | h3
        · exact (mem_filter.mp hI).1
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl <;> assumption
      · rcases h with hI | h3
        · exact (mem_filter.mp hI).1
        · simp only [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl | rfl <;> assumption
    · intro heS
      rcases mem_s_cases (W := W) heS with hI1 | hC | hI2
      · exact Or.inl (mem_union_left _ hI1)
      · rw [hcut] at hC; exact Or.inl (mem_union_right _ hC)
      · exact Or.inr (mem_union_left _ hI2)
  have hS1_sub : S1 ⊆ S := hS1S2_union ▸ subset_union_left
  have hS2_sub : S2 ⊆ S := hS1S2_union ▸ subset_union_right
  have hf0_S1 : f0 ∈ S1 := by rw [hS1]; simp
  have hf1_S1 : f1 ∈ S1 := by rw [hS1]; simp
  have hf2_S1 : f2 ∈ S1 := by rw [hS1]; simp
  have hf0_S2 : f0 ∈ S2 := by rw [hS2]; simp
  have hf1_S2 : f1 ∈ S2 := by rw [hS2]; simp
  have hf2_S2 : f2 ∈ S2 := by rw [hS2]; simp
  have hinj1 : ∀ c1 ∈ Col3 g1 S1, c1 f0 ≠ c1 f1 ∧ c1 f0 ≠ c1 f2 ∧ c1 f1 ≠ c1 f2 := by
    intro c1 hc1
    have hst : ∀ x ∈ ({f0, f1, f2} : Finset E), x ∈ Star g1 S1 v0 := fun x hx => by
      rw [hStar1_v0]; exact hx
    have h01 := col3_star_inj hc1 v0
    refine ⟨fun h => hf01 (h01 (hst f0 (by simp)) (hst f1 (by simp)) h),
            fun h => hf02 (h01 (hst f0 (by simp)) (hst f2 (by simp)) h),
            fun h => hf12 (h01 (hst f1 (by simp)) (hst f2 (by simp)) h)⟩
  have hinj2 : ∀ c2 ∈ Col3 g2 S2, c2 f0 ≠ c2 f1 ∧ c2 f0 ≠ c2 f2 ∧ c2 f1 ≠ c2 f2 := by
    intro c2 hc2
    have hst : ∀ x ∈ ({f0, f1, f2} : Finset E), x ∈ Star g2 S2 u0 := fun x hx => by
      rw [hStar2_u0]; exact hx
    have h01 := col3_star_inj hc2 u0
    refine ⟨fun h => hf01 (h01 (hst f0 (by simp)) (hst f1 (by simp)) h),
            fun h => hf02 (h01 (hst f0 (by simp)) (hst f2 (by simp)) h),
            fun h => hf12 (h01 (hst f1 (by simp)) (hst f2 (by simp)) h)⟩
  let toPair : (E → Fin 3) → (E → Fin 3) × (E → Fin 3) :=
    fun c => (fun e => if e ∈ S1 then c e else 0, fun e => if e ∈ S2 then c e else 0)
  let ofPair : (E → Fin 3) × (E → Fin 3) → (E → Fin 3) :=
    fun p e => if e ∈ S1 then p.1 e else if e ∈ S2 then p.2 e else 0
  let pairSet := (Col3 g1 S1 ×ˢ Col3 g2 S2).filter
    (fun p => p.1 f0 = p.2 f0 ∧ p.1 f1 = p.2 f1 ∧ p.1 f2 = p.2 f2)
  have htoPair : ∀ c ∈ Col3 g S, toPair c ∈ pairSet := by
    intro c hc
    obtain ⟨hc01, hc02, hc12⟩ := col3_cut3_inj hL hCub hc hWA hfcard hcut
    have hc1 : (toPair c).1 ∈ Col3 g1 S1 := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun e he => if_neg he, fun e heS1 f hfS1 ⟨hef, v, hve, hvf⟩ => ?_⟩
      simp only [toPair, heS1, hfS1, ite_true]
      have hvA1 : v ∈ ActV g1 S1 := mem_actV_iff.mpr ⟨e, heS1, hve⟩
      rw [hActV1, mem_insert] at hvA1
      have he_st : e ∈ Star g1 S1 v := mem_filter.mpr ⟨heS1, hve⟩
      have hf_st : f ∈ Star g1 S1 v := mem_filter.mpr ⟨hfS1, hvf⟩
      rcases hvA1 with rfl | hvW
      · rw [hStar1_v0] at he_st hf_st
        simp only [mem_insert, mem_singleton] at he_st hf_st
        rcases he_st with rfl | rfl | rfl <;> rcases hf_st with rfl | rfl | rfl
        · exact (hef rfl).elim
        · exact hc01
        · exact hc02
        · exact hc01.symm
        · exact (hef rfl).elim
        · exact hc12
        · exact hc02.symm
        · exact hc12.symm
        · exact (hef rfl).elim
      · rw [hStar1_W v hvW] at he_st hf_st
        exact (mem_filter.mp hc).2.2 e (mem_filter.mp he_st).1 f (mem_filter.mp hf_st).1
          ⟨hef, v, (mem_filter.mp he_st).2, (mem_filter.mp hf_st).2⟩
    have hc2 : (toPair c).2 ∈ Col3 g2 S2 := by
      rw [mem_filter]
      refine ⟨mem_univ _, fun e he => if_neg he, fun e heS2 f hfS2 ⟨hef, v, hve, hvf⟩ => ?_⟩
      simp only [toPair, heS2, hfS2, ite_true]
      have hvA2 : v ∈ ActV g2 S2 := mem_actV_iff.mpr ⟨e, heS2, hve⟩
      rw [hActV2, mem_insert] at hvA2
      have he_st : e ∈ Star g2 S2 v := mem_filter.mpr ⟨heS2, hve⟩
      have hf_st : f ∈ Star g2 S2 v := mem_filter.mpr ⟨hfS2, hvf⟩
      rcases hvA2 with rfl | hvW'
      · rw [hStar2_u0] at he_st hf_st
        simp only [mem_insert, mem_singleton] at he_st hf_st
        rcases he_st with rfl | rfl | rfl <;> rcases hf_st with rfl | rfl | rfl
        · exact (hef rfl).elim
        · exact hc01
        · exact hc02
        · exact hc01.symm
        · exact (hef rfl).elim
        · exact hc12
        · exact hc02.symm
        · exact hc12.symm
        · exact (hef rfl).elim
      · rw [hStar2_W v hvW'] at he_st hf_st
        exact (mem_filter.mp hc).2.2 e (mem_filter.mp he_st).1 f (mem_filter.mp hf_st).1
          ⟨hef, v, (mem_filter.mp he_st).2, (mem_filter.mp hf_st).2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hc1, hc2⟩,
      by simp [toPair, hf0_S1, hf0_S2, hf1_S1, hf1_S2, hf2_S1, hf2_S2]⟩
  have hofPair : ∀ p ∈ pairSet, ofPair p ∈ Col3 g S := by
    intro p hp
    obtain ⟨hp12, hpeq0, hpeq1, hpeq2⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    have hagree : ∀ x ∈ S1, x ∈ S2 → p.1 x = p.2 x := by
      intro x hx1 hx2
      have hx : x ∈ S1 ∩ S2 := mem_inter.mpr ⟨hx1, hx2⟩
      rw [hS1S2_inter] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rw [mem_filter]
    refine ⟨mem_univ _, fun e he => ?_, fun e heS f hfS ⟨hef, v, hve, hvf⟩ => ?_⟩
    · have h1 : e ∉ S1 := fun h => he (hS1_sub h)
      have h2 : e ∉ S2 := fun h => he (hS2_sub h)
      simp [ofPair, h1, h2]
    · have hvA : v ∈ ActV g S := mem_actV_iff.mpr ⟨e, heS, hve⟩
      have he_st : e ∈ Star g S v := mem_filter.mpr ⟨heS, hve⟩
      have hf_st : f ∈ Star g S v := mem_filter.mpr ⟨hfS, hvf⟩
      by_cases hvW : v ∈ W
      · have he_st1 : e ∈ Star g1 S1 v := (hStar1_W v hvW).symm ▸ he_st
        have hf_st1 : f ∈ Star g1 S1 v := (hStar1_W v hvW).symm ▸ hf_st
        have he_S1 := (mem_filter.mp he_st1).1
        have hf_S1 := (mem_filter.mp hf_st1).1
        simp only [ofPair, if_pos he_S1, if_pos hf_S1]
        exact (mem_filter.mp hp1).2.2 e he_S1 f hf_S1
          ⟨hef, v, (mem_filter.mp he_st1).2, (mem_filter.mp hf_st1).2⟩
      · have hvW' : v ∈ ActV g S \ W := mem_sdiff.mpr ⟨hvA, hvW⟩
        have he_st2 : e ∈ Star g2 S2 v := (hStar2_W v hvW').symm ▸ he_st
        have hf_st2 : f ∈ Star g2 S2 v := (hStar2_W v hvW').symm ▸ hf_st
        have he_S2 := (mem_filter.mp he_st2).1
        have hf_S2 := (mem_filter.mp hf_st2).1
        have he_eq : ofPair p e = p.2 e := by
          by_cases he1 : e ∈ S1
          · simp [ofPair, he1, hagree e he1 he_S2]
          · simp [ofPair, he1, he_S2]
        have hf_eq : ofPair p f = p.2 f := by
          by_cases hf1' : f ∈ S1
          · simp [ofPair, hf1', hagree f hf1' hf_S2]
          · simp [ofPair, hf1', hf_S2]
        rw [he_eq, hf_eq]
        exact (mem_filter.mp hp2).2.2 e he_S2 f hf_S2
          ⟨hef, v, (mem_filter.mp he_st2).2, (mem_filter.mp hf_st2).2⟩
  have hli : ∀ c ∈ Col3 g S, ofPair (toPair c) = c := by
    intro c hc
    ext e
    by_cases he1 : e ∈ S1
    · simp [ofPair, toPair, he1]
    · by_cases he2 : e ∈ S2
      · simp [ofPair, toPair, he1, he2]
      · have heS : e ∉ S := fun h => by
          rw [← hS1S2_union, mem_union] at h; exact h.elim he1 he2
        simp [ofPair, he1, he2, (mem_filter.mp hc).2.1 e heS]
  have hri : ∀ p ∈ pairSet, toPair (ofPair p) = p := by
    intro p hp
    obtain ⟨hp12, hpeq0, hpeq1, hpeq2⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    have hagree : ∀ x ∈ S1, x ∈ S2 → p.1 x = p.2 x := by
      intro x hx1 hx2
      have hx : x ∈ S1 ∩ S2 := mem_inter.mpr ⟨hx1, hx2⟩
      rw [hS1S2_inter] at hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    ext e
    · by_cases he1 : e ∈ S1
      · simp [toPair, ofPair, he1]
      · simp [toPair, he1, (mem_filter.mp hp1).2.1 e he1]
    · by_cases he2 : e ∈ S2
      · by_cases he1 : e ∈ S1
        · simp [toPair, ofPair, he1, he2, hagree e he1 he2]
        · simp [toPair, ofPair, he1, he2]
      · simp [toPair, he2, (mem_filter.mp hp2).2.1 e he2]
  have hColCard : (Col3 g S).card = pairSet.card :=
    card_bij (fun c _ => toPair c) htoPair
      (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
      (fun p hp => ⟨ofPair p, hofPair p hp, hri p hp⟩)
  let F1 : Equiv.Perm (Fin 3) → Finset (E → Fin 3) :=
    fun τ => (Col3 g1 S1).filter (fun c1 => c1 f0 = τ 0 ∧ c1 f1 = τ 1 ∧ c1 f2 = τ 2)
  let F2 : Equiv.Perm (Fin 3) → Finset (E → Fin 3) :=
    fun τ => (Col3 g2 S2).filter (fun c2 => c2 f0 = τ 0 ∧ c2 f1 = τ 1 ∧ c2 f2 = τ 2)
  have hpart : pairSet = Finset.univ.biUnion (fun τ : Equiv.Perm (Fin 3) => F1 τ ×ˢ F2 τ) := by
    ext ⟨c1, c2⟩
    simp only [pairSet, F1, F2, mem_filter, mem_product, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq0, heq1, heq2⟩
      obtain ⟨h01, h02, h12⟩ := hinj1 c1 (mem_filter.mpr ⟨mem_univ _, h1⟩)
      let p : Fin 3 → Fin 3 := ![c1 f0, c1 f1, c1 f2]
      have hpinj : Function.Injective p := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p] at hab <;> first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
      let τ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
      exact ⟨τ, ⟨h1, rfl, rfl, rfl⟩, ⟨h2, heq0.symm, heq1.symm, heq2.symm⟩⟩
    · rintro ⟨τ, ⟨h1, a0, a1, a2⟩, ⟨h2, b0, b1, b2⟩⟩
      exact ⟨⟨h1, h2⟩, a0.trans b0.symm, a1.trans b1.symm, a2.trans b2.symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin 3))) (fun τ => F1 τ ×ˢ F2 τ) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro ⟨c1, c2⟩ ha hb
    simp only [F1, mem_product, mem_filter] at ha hb
    apply hab; refine Equiv.ext fun i => ?_; fin_cases i
    · exact ha.1.2.1.symm.trans hb.1.2.1
    · exact ha.1.2.2.1.symm.trans hb.1.2.2.1
    · exact ha.1.2.2.2.symm.trans hb.1.2.2.2
  have hCol3Eq : 6 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card := by
    have hpair_card : pairSet.card = ∑ τ : Equiv.Perm (Fin 3), (F1 τ).card * (F2 τ).card := by
      rw [hpart, card_biUnion hdisj]
      refine sum_congr rfl fun τ _ => card_product _ _
    obtain ⟨ρ1, hρ1⟩ := exists_rot hCub1
    obtain ⟨ρ2, hρ2⟩ := exists_rot hCub2
    rw [hColCard, hpair_card, mul_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin 3),
        6 * ((F1 τ).card * (F2 τ).card) = (Col3 g1 S1).card * (F2 τ).card := by
      intro τ
      rw [← mul_assoc, (col3_triple_fiber hL1 hCub1 hρ1 hf0_S1 hf1_S1 hf2_S1 hinj1 τ).1]
    rw [sum_congr rfl (fun τ _ => hterm τ), ← mul_sum]
    have hF2_sum : ∑ τ : Equiv.Perm (Fin 3), (F2 τ).card = (Col3 g2 S2).card := by
      rw [← card_biUnion]
      · congr 1
        ext c2
        simp only [F2, mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨τ, h2, _⟩; exact h2
        · intro h2
          obtain ⟨h01, h02, h12⟩ := hinj2 c2 (mem_filter.mpr ⟨mem_univ _, h2⟩)
          let p : Fin 3 → Fin 3 := ![c2 f0, c2 f1, c2 f2]
          have hpinj : Function.Injective p := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [p] at hab <;> first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
          exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj), h2, rfl, rfl, rfl⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro c2 ha hb
        simp only [F2, mem_filter] at ha hb
        apply hab; refine Equiv.ext fun i => ?_; fin_cases i
        · exact ha.2.1.symm.trans hb.2.1
        · exact ha.2.2.1.symm.trans hb.2.2.1
        · exact ha.2.2.2.symm.trans hb.2.2.2
    rw [hF2_sum]
  refine ⟨hL1, hConn1, hNB1, hCub1, hlt1, hL2, hConn2, hNB2, hCub2, hlt2, hCol3Eq, ?_⟩
  intro ρ ρ1 ρ2 hρ hρ1 hρ2
  let triple : Fin 3 → E := ![f0, f1, f2]
  let ρ1a : V → Fin 3 → E := fun v => if v = v0 then triple else ρ v
  let ρ2a : V → Fin 3 → E := fun v => if v = u0 then triple else ρ v
  have htriple_img : Finset.univ.image triple = {f0, f1, f2} := by
    ext e; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [triple]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hρ1a : Rot g1 S1 ρ1a := by
    intro v hv
    rw [hActV1, mem_insert] at hv
    rcases hv with rfl | hvW
    · simp only [ρ1a, if_pos rfl, htriple_img, hStar1_v0]
    · have hne : v ≠ v0 := fun h => hv0 (h ▸ hvW)
      simp only [ρ1a, if_neg hne, hStar1_W v hvW]
      exact hρ v (hWA hvW)
  have hρ2a : Rot g2 S2 ρ2a := by
    intro v hv
    rw [hActV2, mem_insert] at hv
    rcases hv with rfl | hvW'
    · simp only [ρ2a, if_pos rfl, htriple_img, hStar2_u0]
    · have hne : v ≠ u0 := fun h => (mem_sdiff.mp hvW').2 (h ▸ hu0)
      simp only [ρ2a, if_neg hne, hStar2_W v hvW']
      exact hρ v (mem_sdiff.mp hvW').1
  have hsgn_mul : ∀ c ∈ Col3 g S,
      ColSgn g S ρ c = ColSgn g1 S1 ρ1a (toPair c).1 * ColSgn g2 S2 ρ2a (toPair c).2 := by
    intro c hc
    have hW_disj : Disjoint W (ActV g S \ W) := disjoint_sdiff_self_right
    have hW_union : W ∪ (ActV g S \ W) = ActV g S := union_sdiff_of_subset hWA
    simp only [ColSgn]
    rw [← hW_union, prod_union hW_disj, hActV1, hActV2,
        prod_insert hv0, prod_insert (fun h => (mem_sdiff.mp h).2 hu0)]
    have hp1 : ∏ v ∈ W, TriSgn ((toPair c).1 (ρ1a v 0)) ((toPair c).1 (ρ1a v 1)) ((toPair c).1 (ρ1a v 2)) =
        ∏ v ∈ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
      refine prod_congr rfl fun v hv => ?_
      have hne : v ≠ v0 := fun h => hv0 (h ▸ hv)
      have hst : ∀ j : Fin 3, (toPair c).1 (ρ1a v j) = c (ρ v j) := by
        intro j
        have hmem1 : ρ1a v j ∈ S1 :=
          (mem_star_iff.mp (by rw [← hρ1a v (hActV1 ▸ mem_insert_of_mem hv)]; exact mem_image_of_mem _ (mem_univ j))).1
        simp only [ρ1a, if_neg hne] at hmem1 ⊢; simp only [toPair, hmem1, ite_true]
      rw [hst 0, hst 1, hst 2]
    have hp2 : ∏ v ∈ ActV g S \ W, TriSgn ((toPair c).2 (ρ2a v 0)) ((toPair c).2 (ρ2a v 1)) ((toPair c).2 (ρ2a v 2)) =
        ∏ v ∈ ActV g S \ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2)) := by
      refine prod_congr rfl fun v hv => ?_
      have hne : v ≠ u0 := fun h => (mem_sdiff.mp hv).2 (h ▸ hu0)
      have hst : ∀ j : Fin 3, (toPair c).2 (ρ2a v j) = c (ρ v j) := by
        intro j
        have hmem2 : ρ2a v j ∈ S2 :=
          (mem_star_iff.mp (by rw [← hρ2a v (hActV2 ▸ mem_insert_of_mem hv)]; exact mem_image_of_mem _ (mem_univ j))).1
        simp only [ρ2a, if_neg hne] at hmem2 ⊢; simp only [toPair, hmem2, ite_true]
      rw [hst 0, hst 1, hst 2]
    have hsq : TriSgn ((toPair c).1 (ρ1a v0 0)) ((toPair c).1 (ρ1a v0 1)) ((toPair c).1 (ρ1a v0 2)) *
        TriSgn ((toPair c).2 (ρ2a u0 0)) ((toPair c).2 (ρ2a u0 1)) ((toPair c).2 (ρ2a u0 2)) = 1 := by
      have ht0 : triple 0 = f0 := rfl
      have ht1 : triple 1 = f1 := rfl
      have ht2 : triple 2 = f2 := rfl
      simp only [ρ1a, ρ2a, ite_true, ht0, ht1, ht2, toPair, hf0_S1, hf1_S1, hf2_S1,
        hf0_S2, hf1_S2, hf2_S2, triSgn_eq_triSgnC]
      exact triSgnC_sq (c f0) (c f1) (c f2)
    rw [hp1, hp2]
    calc (∏ v ∈ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))) *
          ∏ v ∈ ActV g S \ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
        = (∏ v ∈ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))) *
          (∏ v ∈ ActV g S \ W, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))) * 1 := (mul_one _).symm
      _ = _ := by rw [← hsq]; ring
  have hsig_eq : 6 * SigSum g S ρ = SigSum g1 S1 ρ1a * SigSum g2 S2 ρ2a := by
    have hsum1 : SigSum g S ρ =
        ∑ p ∈ pairSet, ColSgn g1 S1 ρ1a p.1 * ColSgn g2 S2 ρ2a p.2 := by
      simp only [SigSum]
      rw [sum_congr rfl hsgn_mul]
      exact sum_bij (fun c _ => toPair c) htoPair
        (fun a ha b hb hab => by rw [← hli a ha, ← hli b hb, hab])
        (fun p hp => ⟨ofPair p, hofPair p hp, hri p hp⟩)
        (fun _ _ => rfl)
    rw [hsum1, hpart, sum_biUnion hdisj]
    have hprod_sum : ∀ τ : Equiv.Perm (Fin 3),
        ∑ p ∈ F1 τ ×ˢ F2 τ, ColSgn g1 S1 ρ1a p.1 * ColSgn g2 S2 ρ2a p.2 =
          (∑ c1 ∈ F1 τ, ColSgn g1 S1 ρ1a c1) * (∑ c2 ∈ F2 τ, ColSgn g2 S2 ρ2a c2) := by
      intro τ
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun c1 _ => ?_
      dsimp only
      rw [← mul_sum]
    rw [sum_congr rfl (fun τ _ => hprod_sum τ), mul_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin 3),
        6 * ((∑ c1 ∈ F1 τ, ColSgn g1 S1 ρ1a c1) * (∑ c2 ∈ F2 τ, ColSgn g2 S2 ρ2a c2)) =
          SigSum g1 S1 ρ1a * (∑ c2 ∈ F2 τ, ColSgn g2 S2 ρ2a c2) := by
      intro τ
      rw [← mul_assoc, (col3_triple_fiber hL1 hCub1 hρ1a hf0_S1 hf1_S1 hf2_S1 hinj1 τ).2]
    rw [sum_congr rfl (fun τ _ => hterm τ), ← mul_sum]
    have hF2_sum : ∑ τ : Equiv.Perm (Fin 3), (∑ c2 ∈ F2 τ, ColSgn g2 S2 ρ2a c2) = SigSum g2 S2 ρ2a := by
      rw [← sum_biUnion]
      · congr 1
        ext c2
        simp only [F2, mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · rintro ⟨τ, h2, _⟩; exact h2
        · intro h2
          obtain ⟨h01, h02, h12⟩ := hinj2 c2 (mem_filter.mpr ⟨mem_univ _, h2⟩)
          let p : Fin 3 → Fin 3 := ![c2 f0, c2 f1, c2 f2]
          have hpinj : Function.Injective p := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [p] at hab <;> first | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
          exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj), h2, rfl, rfl, rfl⟩
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro c2 ha hb
        simp only [F2, mem_filter] at ha hb
        apply hab; refine Equiv.ext fun i => ?_; fin_cases i
        · exact ha.2.1.symm.trans hb.2.1
        · exact ha.2.2.1.symm.trans hb.2.2.1
        · exact ha.2.2.2.symm.trans hb.2.2.2
    rw [hF2_sum]
  have hnat : 6 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1a).natAbs * (SigSum g2 S2 ρ2a).natAbs := by
    have := congrArg Int.natAbs hsig_eq
    simpa [Int.natAbs_mul] using this
  rw [hnat, rot_sigSum_natAbs hCub1 hρ1a hρ1, rot_sigSum_natAbs hCub2 hρ2a hρ2]

end Split3Sec

section ScheimSec

variable {V E : Type} [Fintype E]

private lemma goodBricks_sigSum_ne_zero {g0 : E → Sym2 V} {S0 : Finset E}
    (hL0 : Loop g0) (hConn0 : Conn g0 S0) (hNB0 : NoBridge g0 S0) (hCub0 : Cubic g0 S0)
    (hGB : GoodBricks g0 S0) :
    ∀ ρ, Rot g0 S0 ρ → SigSum g0 S0 ρ ≠ 0 := by
  let Q : (E → Sym2 V) → Finset E → Prop := fun g S =>
    Loop g → Conn g S → NoBridge g S → Cubic g S → ∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0
  have hQ : Q g0 S0 := by
    apply hGB Q
    · intro g S _ _ hCub ⟨ρ0, hρ0, hsig0⟩ _ _ _ _ ρ hρ hsig
      have hnat := rot_sigSum_natAbs hCub hρ0 hρ
      rw [hsig, Int.natAbs_zero] at hnat
      exact hsig0 (Int.natAbs_eq_zero.mp hnat.symm)
    · intro g S g1 S1 g2 S2 hL hConn hNB hCub hSp hQ1 hQ2 _ _ _ _ ρ hρ
      rcases hSp with hSp2 | hSp3
      · obtain ⟨hL1, hConn1, hNB1, hCub1, _, hL2, hConn2, hNB2, hCub2, _, _, hsig⟩ :=
          split2_main hL hConn hNB hCub hSp2
        obtain ⟨ρ1, hρ1⟩ := exists_rot hCub1
        obtain ⟨ρ2, hρ2⟩ := exists_rot hCub2
        have hs1 : SigSum g1 S1 ρ1 ≠ 0 := hQ1 hL1 hConn1 hNB1 hCub1 ρ1 hρ1
        have hs2 : SigSum g2 S2 ρ2 ≠ 0 := hQ2 hL2 hConn2 hNB2 hCub2 ρ2 hρ2
        have hmul := hsig ρ ρ1 ρ2 hρ hρ1 hρ2
        intro h0
        rw [h0, Int.natAbs_zero, mul_zero] at hmul
        rcases mul_eq_zero.mp hmul.symm with h | h
        · exact hs1 (Int.natAbs_eq_zero.mp h)
        · exact hs2 (Int.natAbs_eq_zero.mp h)
      · obtain ⟨hL1, hConn1, hNB1, hCub1, _, hL2, hConn2, hNB2, hCub2, _, _, hsig⟩ :=
          split3_main hL hCub hSp3
        obtain ⟨ρ1, hρ1⟩ := exists_rot hCub1
        obtain ⟨ρ2, hρ2⟩ := exists_rot hCub2
        have hs1 : SigSum g1 S1 ρ1 ≠ 0 := hQ1 hL1 hConn1 hNB1 hCub1 ρ1 hρ1
        have hs2 : SigSum g2 S2 ρ2 ≠ 0 := hQ2 hL2 hConn2 hNB2 hCub2 ρ2 hρ2
        have hmul := hsig ρ ρ1 ρ2 hρ hρ1 hρ2
        intro h0
        rw [h0, Int.natAbs_zero, mul_zero] at hmul
        rcases mul_eq_zero.mp hmul.symm with h | h
        · exact hs1 (Int.natAbs_eq_zero.mp h)
        · exact hs2 (Int.natAbs_eq_zero.mp h)
  exact hQ hL0 hConn0 hNB0 hCub0


private lemma goodBricks_sol {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hConn : Conn g S) (hNB : NoBridge g S) (hCub : Cubic g S)
    (hGB : GoodBricks g S) (L : E → Finset ℕ) (hEx : Exact S 3 L) :
    Sol g S L := by
  obtain ⟨ρ, hρ⟩ := exists_rot hCub
  have hsig := goodBricks_sigSum_ne_zero hL hConn hNB hCub hGB ρ hρ
  exact Conjectures.ListEdgeColouring.NonzeroSigmaAlonTarsiElimination V E g hL S L hCub hEx (Or.inl ⟨ρ, hρ, hsig⟩)

private lemma goodBricks_main {g : E → Sym2 V} {S : Finset E}
    (hL : Loop g) (hConn : Conn g S) (hNB : NoBridge g S) (hCub : Cubic g S)
    (hGB : GoodBricks g S) :
    (∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0) ∧ ∀ L, Exact S 3 L → Sol g S L :=
  ⟨goodBricks_sigSum_ne_zero hL hConn hNB hCub hGB, fun L hEx => goodBricks_sol hL hConn hNB hCub hGB L hEx⟩

end ScheimSec


end

end Main

end CubicCutSigma

theorem Conjectures.ListEdgeColouring.CubicCutSigmaMultiplicativity : (by
  classical
  exact ∀ (V E : Type) [Fintype E],
    let SetE := Finset E
    let Lists := E → Finset ℕ
    let G := E → Sym2 V
    let R := V → Fin 3 → E
    let Loop : G → Prop := fun g => ∀ e, ¬ (g e).IsDiag
    let Adj : G → E → E → Prop := fun g e f => e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f
    let Proper : G → SetE → (E → ℕ) → Prop := fun g S c => ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f
    let Sol : G → SetE → Lists → Prop := fun g S L => ∃ c, Proper g S c ∧ ∀ e ∈ S, c e ∈ L e
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : G → SetE → V → SetE := fun g S v => S.filter (fun e => v ∈ g e)
    let ActV : G → SetE → Finset V := fun g S => S.biUnion (fun e => (g e).toFinset)
    let Cut : G → SetE → Finset V → SetE := fun g S W => S.filter (fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e)
    let Conn : G → SetE → Prop := fun g S => S.Nonempty ∧ ∀ W ⊆ ActV g S, W.Nonempty → W ≠ ActV g S → (Cut g S W).Nonempty
    let NoBridge : G → SetE → Prop := fun g S => ∀ W ⊆ ActV g S, (Cut g S W).card ≠ 1
    let Cubic : G → SetE → Prop := fun g S => S.Nonempty ∧ ∀ v ∈ ActV g S, (Star g S v).card = 3
    let TriSgn : Fin 3 → Fin 3 → Fin 3 → ℤ := fun a b d => if a + 1 = b ∧ b + 1 = d then 1 else -1
    let Col3 : G → SetE → Finset (E → Fin 3) := fun g S => Finset.univ.filter (fun c => (∀ e, e ∉ S → c e = 0) ∧ ∀ e ∈ S, ∀ f ∈ S, Adj g e f → c e ≠ c f)
    let Rot : G → SetE → R → Prop := fun g S ρ => ∀ v ∈ ActV g S, Finset.univ.image (ρ v) = Star g S v
    let SigSum : G → SetE → R → ℤ := fun g S ρ => ∑ c ∈ Col3 g S, ∏ v ∈ ActV g S, TriSgn (c (ρ v 0)) (c (ρ v 1)) (c (ρ v 2))
    let Ind : G → SetE → Finset V → SetE := fun g S W => S.filter (fun e => ∀ v ∈ g e, v ∈ W)
    let Cyc : G → SetE → Finset V → Prop := fun g S W => ∃ U ⊆ W, U.Nonempty ∧ ∀ v ∈ U, 2 ≤ (Star g (Ind g S U) v).card
    let C4EC : G → SetE → Prop := fun g S => Conn g S ∧ NoBridge g S ∧ ∀ W ⊆ ActV g S, Cyc g S W → Cyc g S (ActV g S \ W) → 4 ≤ (Cut g S W).card
    let Split2 : G → SetE → G → SetE → G → SetE → Prop := fun g S g1 S1 g2 S2 =>
      ∃ W ⊆ ActV g S, W.Nonempty ∧ W ≠ ActV g S ∧ ∃ f1 f2, f1 ≠ f2 ∧ Cut g S W = {f1, f2} ∧
        ∃ u1 u2 v1 v2, u1 ∈ W ∧ u2 ∈ W ∧ v1 ∉ W ∧ v2 ∉ W ∧ u1 ≠ u2 ∧ v1 ≠ v2 ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
          g1 = Function.update g f1 s(u1, u2) ∧ S1 = insert f1 (Ind g S W) ∧
          g2 = Function.update g f2 s(v1, v2) ∧ S2 = insert f2 (Ind g S (ActV g S \ W))
    let Split3 : G → SetE → G → SetE → G → SetE → Prop := fun g S g1 S1 g2 S2 =>
      (∀ U ⊆ ActV g S, U.Nonempty → U ≠ ActV g S → 3 ≤ (Cut g S U).card) ∧
      ∃ W ⊆ ActV g S, Cyc g S W ∧ Cyc g S (ActV g S \ W) ∧ ∃ f0 f1 f2, ({f0, f1, f2} : SetE).card = 3 ∧ Cut g S W = {f0, f1, f2} ∧
        ∃ u0 u1 u2 v0 v1 v2, ({u0, u1, u2} : Finset V) ⊆ W ∧ ({u0, u1, u2} : Finset V).card = 3 ∧
          Disjoint ({v0, v1, v2} : Finset V) W ∧ ({v0, v1, v2} : Finset V).card = 3 ∧
          g f0 = s(u0, v0) ∧ g f1 = s(u1, v1) ∧ g f2 = s(u2, v2) ∧
          g1 = Function.update (Function.update g f1 s(u1, v0)) f2 s(u2, v0) ∧ S1 = Ind g S W ∪ {f0, f1, f2} ∧
          g2 = Function.update (Function.update g f1 s(u0, v1)) f2 s(u0, v2) ∧ S2 = Ind g S (ActV g S \ W) ∪ {f0, f1, f2}
    let GoodBricks : G → SetE → Prop := fun g0 S0 =>
      ∀ Q : G → SetE → Prop,
        (∀ g S, Loop g → C4EC g S → Cubic g S → (∃ ρ, Rot g S ρ ∧ SigSum g S ρ ≠ 0) → Q g S) →
        (∀ g S g1 S1 g2 S2, Loop g → Conn g S → NoBridge g S → Cubic g S → (Split2 g S g1 S1 g2 S2 ∨ Split3 g S g1 S1 g2 S2) → Q g1 S1 → Q g2 S2 → Q g S) →
        Q g0 S0
    ((∀ g S g1 S1 g2 S2, Loop g → Conn g S → NoBridge g S → Cubic g S → Split2 g S g1 S1 g2 S2 →
      Loop g1 ∧ Conn g1 S1 ∧ NoBridge g1 S1 ∧ Cubic g1 S1 ∧ (ActV g1 S1).card < (ActV g S).card ∧
      Loop g2 ∧ Conn g2 S2 ∧ NoBridge g2 S2 ∧ Cubic g2 S2 ∧ (ActV g2 S2).card < (ActV g S).card ∧
      3 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card ∧
      ∀ ρ ρ1 ρ2, Rot g S ρ → Rot g1 S1 ρ1 → Rot g2 S2 ρ2 →
        3 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1).natAbs * (SigSum g2 S2 ρ2).natAbs) ∧
    (∀ g S g1 S1 g2 S2, Loop g → Conn g S → NoBridge g S → Cubic g S → Split3 g S g1 S1 g2 S2 →
      Loop g1 ∧ Conn g1 S1 ∧ NoBridge g1 S1 ∧ Cubic g1 S1 ∧ (ActV g1 S1).card < (ActV g S).card ∧
      Loop g2 ∧ Conn g2 S2 ∧ NoBridge g2 S2 ∧ Cubic g2 S2 ∧ (ActV g2 S2).card < (ActV g S).card ∧
      6 * (Col3 g S).card = (Col3 g1 S1).card * (Col3 g2 S2).card ∧
      ∀ ρ ρ1 ρ2, Rot g S ρ → Rot g1 S1 ρ1 → Rot g2 S2 ρ2 →
        6 * (SigSum g S ρ).natAbs = (SigSum g1 S1 ρ1).natAbs * (SigSum g2 S2 ρ2).natAbs) ∧
    (∀ g S, Loop g → Conn g S → NoBridge g S → Cubic g S → GoodBricks g S →
      (∀ ρ, Rot g S ρ → SigSum g S ρ ≠ 0) ∧ ∀ L, Exact S 3 L → Sol g S L))) := by
  classical
  intro V E _
  refine ⟨fun g S g1 S1 g2 S2 hL hConn hNB hCub hSp => CubicCutSigma.split2_main hL hConn hNB hCub hSp,
          fun g S g1 S1 g2 S2 hL _ _ hCub hSp => CubicCutSigma.split3_main hL hCub hSp,
          fun g S hL hConn hNB hCub hGB => CubicCutSigma.goodBricks_main hL hConn hNB hCub hGB⟩
