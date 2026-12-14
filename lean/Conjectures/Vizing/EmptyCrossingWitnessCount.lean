import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open scoped Classical
private noncomputable def gqN {V : Type} [Fintype V] (G : SimpleGraph V) (g : V) :=
  Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
private noncomputable def gqCol {V W : Type} [Fintype V] (D : Finset (V × W)) (h : W) :=
  Finset.univ.filter (fun g : V => (g,h) ∈ D)
private noncomputable def gqRow {V W : Type} [Fintype W] (D : Finset (V × W)) (g : V) :=
  Finset.univ.filter (fun h : W => (g,h) ∈ D)
private noncomputable def gqCnt {V W : Type} (D : Finset (V × W)) (P : Finset V) (Q : Finset W) : ℝ :=
  ((D.filter (fun z => z.1 ∈ P ∧ z.2 ∈ Q)).card : ℝ)
private noncomputable def gqU {V W : Type} [Fintype V] (G : SimpleGraph V)
    (D : Finset (V × W)) (h : W) :=
  Finset.univ \ (gqCol D h).biUnion (gqN G)

private theorem gqDouble {V W : Type} (D : Finset (V × W)) (P : Finset V) (Q : Finset W) :
    gqCnt D P Q = ∑ g ∈ P, ∑ h ∈ Q, if (g,h) ∈ D then (1 : ℝ) else 0 := by
  have heq : (D.filter (fun z => z.1 ∈ P ∧ z.2 ∈ Q)) =
      (P ×ˢ Q).filter (fun z => z ∈ D) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_product, and_comm]
  unfold gqCnt
  rw [heq, ← Finset.sum_boole, Finset.sum_product]

private theorem gqByRow {V W : Type} [Fintype W] (D : Finset (V × W)) (P : Finset V)
    (Q : Finset W) : gqCnt D P Q = ∑ g ∈ P, (((gqRow D g) ∩ Q).card : ℝ) := by
  rw [gqDouble]
  refine Finset.sum_congr rfl fun g _ => ?_
  have heq : Q.filter (fun h => (g,h) ∈ D) = (gqRow D g) ∩ Q := by
    ext h
    simp [gqRow, and_comm]
  rw [Finset.sum_boole, heq]

private theorem gqByCol {V W : Type} [Fintype V] (D : Finset (V × W)) (P : Finset V)
    (Q : Finset W) : gqCnt D P Q = ∑ h ∈ Q, (((gqCol D h) ∩ P).card : ℝ) := by
  rw [gqDouble, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  have heq : P.filter (fun g => (g,h) ∈ D) = (gqCol D h) ∩ P := by
    ext g
    simp [gqCol, and_comm]
  rw [Finset.sum_boole, heq]



-- Merge pairs of uncovered vertices whenever a single centre covers both.
set_option maxHeartbeats 1800000 in
private theorem gqPack {V : Type} [Fintype V] (G : SimpleGraph V) (X : Finset V) (k u : ℕ)
    (hk : ∀ S : Finset V, (∀ x : V, ∃ g ∈ S, g = x ∨ G.Adj g x) → k ≤ S.card)
    (hu : ∀ P : Finset V, (∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (gqN G g) (gqN G x)) →
      P.card ≤ u) :
    let U := Finset.univ \ X.biUnion (gqN G)
    k ≤ X.card + U.card ∧ 2*k ≤ 2*X.card + U.card + u := by
  classical
  intro U
  have fill (S : Finset V) : ∃ T : Finset V, 2*T.card ≤ S.card + u ∧
      ∀ y ∈ S, ∃ g ∈ T, g = y ∨ G.Adj g y := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ gqN G a, z ∈ gqN G b
      · obtain ⟨a, ha, b, hb, ne, z, hza, hzb⟩ := h
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨ne.symm, hb⟩
        have ht : (S.erase a).erase b ⊂ S :=
          ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
            fun hh => (Finset.notMem_erase _ _) (hh hb)⟩
        obtain ⟨T, hc, hT⟩ := ih _ ht
        refine ⟨insert z T, ?_, ?_⟩
        · have h₁ := Finset.card_erase_add_one ha
          have h₂ := Finset.card_erase_add_one hb'
          have h₃ := Finset.card_insert_le z T
          omega
        intro y hy
        by_cases ya : y = a
        · subst y
          exact ⟨z, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hza).2⟩
        by_cases yb : y = b
        · subst y
          exact ⟨z, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hzb).2⟩
        obtain ⟨g, hg, hon⟩ := hT y (Finset.mem_erase.mpr
          ⟨yb, Finset.mem_erase.mpr ⟨ya, hy⟩⟩)
        exact ⟨g, Finset.mem_insert_of_mem hg, hon⟩
      · have hS := hu S (fun a ha b hb ne => Finset.disjoint_left.mpr
          fun z hza hzb => h ⟨a, ha, b, hb, ne, z, hza, hzb⟩)
        exact ⟨S, by omega, fun y hy => ⟨y, hy, Or.inl rfl⟩⟩
  have useCover (T : Finset V) (ht : ∀ y ∈ U, ∃ g ∈ T, g = y ∨ G.Adj g y) :
      k ≤ X.card + T.card := by
    refine (hk (X ∪ T) ?_).trans (Finset.card_union_le _ _)
    intro y
    by_cases h : y ∈ X.biUnion (gqN G)
    · obtain ⟨g, hg, hy⟩ := Finset.mem_biUnion.mp h
      exact ⟨g, Finset.mem_union_left _ hg,
        (Finset.mem_filter.mp hy).2.imp Eq.symm (fun ha => ha.symm)⟩
    · obtain ⟨g, hg, hon⟩ := ht y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact ⟨g, Finset.mem_union_right _ hg, hon⟩
  obtain ⟨T, hc, ht⟩ := fill U
  have h := useCover T ht
  exact ⟨useCover U (fun y hy => ⟨y, hy, Or.inl rfl⟩), by omega⟩

private theorem gqCover {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hd : ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) (h : W) :
    (gqCol D h).card + (gqU G D h).card ≤ ((gqN H h).biUnion (gqCol D)).card := by
  have hn : h ∈ gqN H h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have un (x : V) (hx : x ∈ gqU G D h) (a : V) (ha : a ∈ gqCol D h)
      (he : x = a ∨ G.Adj x a) : False :=
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  have hdj : Disjoint (gqCol D h) (gqU G D h) :=
    Finset.disjoint_left.mpr fun x hx hy => un x hy x hx (Or.inl rfl)
  rw [← Finset.card_union_of_disjoint hdj]
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_biUnion.mpr
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨h, hn, hx⟩
  obtain ⟨⟨a,j⟩, ha, he | he⟩ := hd (x,h)
  · rw [he] at ha
    exact ⟨h, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  change G.Adj a x ∧ j = h ∨ H.Adj j h ∧ a = x at he
  rcases he with ⟨hg, hj⟩ | ⟨hj, hg⟩
  · subst j
    exact (un x hx a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (Or.inr hg.symm)).elim
  · subst a
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩


set_option maxHeartbeats 1800000 in
private theorem gqShell {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (D : Finset (V × W)) (P : Finset V) (Q : Finset W)
    (hd : ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) :
    gqCnt D P (Q.biUnion (gqN H) \ Q) ≤ ∑ h ∈ Q,
      ((∑ j ∈ (gqN H h).erase h, ((gqCol D j).card : ℝ)) -
        ((gqU G D h).card : ℝ) + (((gqU G D h) ∩ P).card : ℝ)) := by
  classical
  let S (h : W) := (gqN H h).erase h
  let F (h : W) := D.filter (fun z => z.1 ∈ P ∧ z.2 ∈ S h)
  have hs : D.filter (fun z => z.1 ∈ P ∧ z.2 ∈ Q.biUnion (gqN H) \ Q) ⊆ Q.biUnion F := by
    intro z hz
    obtain ⟨hzD, hp, hq⟩ := Finset.mem_filter.mp hz
    obtain ⟨hU, hn⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨h, hh, hj⟩ := Finset.mem_biUnion.mp hU
    have hne : z.2 ≠ h := fun e => hn (e.symm ▸ hh)
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr
      ⟨hzD, hp, Finset.mem_erase.mpr ⟨hne, hj⟩⟩⟩
  refine le_trans (b := ∑ h ∈ Q, gqCnt D P (S h)) ?_ ?_
  · have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
    change _ ≤ ∑ h ∈ Q, ((F h).card : ℝ)
    unfold gqCnt
    exact_mod_cast hc
  refine Finset.sum_le_sum fun h _ => ?_
  have cov : gqU G D h \ P ⊆ (S h).biUnion (fun j => gqCol D j \ P) := by
    intro x hx
    obtain ⟨hxU, hxp⟩ := Finset.mem_sdiff.mp hx
    have exc : ∀ a, (a,h) ∈ D → x = a ∨ G.Adj x a → False := by
      intro a ha hx'
      exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩⟩)
    obtain ⟨⟨a,j⟩, hy, he | ha⟩ := hd (x,h)
    · cases he
      exact (exc x hy (Or.inl rfl)).elim
    · change G.Adj a x ∧ j = h ∨ H.Adj j h ∧ a = x at ha
      rcases ha with ⟨hg,rfl⟩ | ⟨hj,rfl⟩
      · exact (exc a hy (Or.inr hg.symm)).elim
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr
          ⟨hj.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj⟩⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, hxp⟩⟩
  have hc := (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have hsum : (∑ j ∈ S h, (gqCol D j \ P).card) + (∑ j ∈ S h, (gqCol D j ∩ P).card) =
      ∑ j ∈ S h, (gqCol D j).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.card_sdiff_add_card_inter _ _
  have hnat : (∑ j ∈ S h, (gqCol D j ∩ P).card) + (gqU G D h).card ≤
      (∑ j ∈ S h, (gqCol D j).card) + (gqU G D h ∩ P).card := by
    have ht := Finset.card_sdiff_add_card_inter (gqU G D h) P
    omega
  rw [gqByCol, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact_mod_cast hnat

set_option maxHeartbeats 1800000 in
private theorem gqRows {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (D : Finset (V × W)) (P : Finset V) (Q : Finset W) :
    gqCnt D P Q + gqCnt D (P.biUnion (gqN G) \ P) Q ≤ ∑ g ∈ P,
      ((∑ i ∈ gqN G g, ((gqRow D i).card : ℝ)) -
        (((gqN G g).biUnion (gqRow D)).card : ℝ) +
        ((((gqN G g).biUnion (gqRow D)) ∩ Q).card : ℝ)) := by
  let f (i : V) : ℝ := (((gqRow D i) ∩ Q).card : ℝ)
  have hsum (T : Finset V) :
      ∑ i ∈ T.biUnion (gqN G), f i ≤ ∑ g ∈ T, ∑ i ∈ gqN G g, f i := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hn : 0 ≤ ∑ i ∈ gqN G a ∩ T.biUnion (gqN G), f i :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      calc
        _ ≤ _ := le_add_of_nonneg_right hn
        _ = _ := Finset.sum_union_inter
        _ ≤ _ := add_le_add le_rfl ih
  have hsub : P ⊆ P.biUnion (gqN G) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [gqN]⟩
  rw [gqByRow, gqByRow, add_comm, Finset.sum_sdiff hsub]
  refine (hsum P).trans (Finset.sum_le_sum ?_)
  intro g _
  have hcov : (gqN G g).biUnion (gqRow D) \ Q ⊆
      (gqN G g).biUnion (fun i => gqRow D i \ Q) := by
    intro w hw
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨i,hi,hw'⟩ := Finset.mem_biUnion.mp h1
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hw',h2⟩⟩
  have hle := (Nat.cast_le (α := ℝ)).mpr
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
  have hid (X : Finset W) :
      ((X \ Q).card : ℝ) = (X.card : ℝ) - ((X ∩ Q).card : ℝ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
  simp only [Nat.cast_sum, hid, Finset.sum_sub_distrib] at hle
  dsimp only [f]
  linarith


-- A crossing is either an uncovered row or a column met by the closed row block.
private theorem gqCross {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (D : Finset (V × W)) (P : Finset V) (Q : Finset W) :
    (∑ h ∈ Q, (((gqU G D h) ∩ P).card : ℝ)) +
      (∑ g ∈ P, ((((gqN G g).biUnion (gqRow D)) ∩ Q).card : ℝ)) =
        (P.card : ℝ) * (Q.card : ℝ) := by
  let R := fun (g : V) (h : W) => h ∈ (gqN G g).biUnion (gqRow D)
  have equiv (g : V) (h : W) : g ∈ gqU G D h ↔ ¬R g h := by
    have e : g ∈ (gqCol D h).biUnion (gqN G) ↔ R g h := by
      simp only [R, gqN, gqCol, gqRow, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x,hx,rfl|he⟩
        · exact ⟨_, Or.inl rfl,hx⟩
        · exact ⟨x, Or.inr he.symm,hx⟩
      · rintro ⟨x,rfl|he,hx⟩
        · exact ⟨_,hx, Or.inl rfl⟩
        · exact ⟨x,hx, Or.inr he.symm⟩
    simp only [gqU, Finset.mem_sdiff, Finset.mem_univ, true_and,e]
  have c1 (h : W) : (((gqU G D h) ∩ P).card : ℝ) =
      ∑ g ∈ P, if R g h then (0 : ℝ) else 1 := by
    have e : gqU G D h ∩ P = P.filter (fun g => ¬R g h) := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_filter, equiv, and_comm]
    rw [e]
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun g _ => by by_cases hx : R g h <;> simp [hx]
  have c2 (g : V) : ((((gqN G g).biUnion (gqRow D)) ∩ Q).card : ℝ) =
      ∑ h ∈ Q, if R g h then (1 : ℝ) else 0 := by
    have e : (gqN G g).biUnion (gqRow D) ∩ Q = Q.filter (R g) := by
      ext h
      simp only [Finset.mem_inter, Finset.mem_filter, R, and_comm]
    rw [e, Finset.sum_boole]
  simp only [c1,c2]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _g ∈ P, ∑ _h ∈ Q, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by by_cases he : R g h <;> simp [he]
    _ = _ := by simp


set_option maxHeartbeats 1800000 in
theorem Conjectures.Vizing.EmptyCrossingWitnessCount : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    let A := fun h : W => Finset.univ.filter (fun g : V => (g,h) ∈ D)
    let T := fun g : V => Finset.univ.filter (fun h : W => (g,h) ∈ D)
    let x := fun h : W => ((A h).card : ℝ)
    let y := fun g : V => ((T g).card : ℝ)
    let U := fun h : W => Finset.univ \ (A h).biUnion NG
    let E := fun h : W => (∑ j ∈ NH h, x j) - (k : ℝ)
    let J := fun h : W => E h + x h - (k : ℝ) + (u : ℝ)
    let Est := fun g : V => (∑ i ∈ NG g, y i) - (l : ℝ)
    let Sst := fun g : V => 2 * Est g + y g - (l : ℝ) + (v : ℝ)
    let b₀ := fun h : W => ∑ j ∈ (NH h).erase h, x j
    let ξ := fun h : W => (∑ j ∈ NH h, x j) - (((NH h).biUnion A).card : ℝ)
    ∀ (P : Finset V) (Q : Finset W),
    packG P → P.card = u → packH Q → Q.card = v →
    let B := Q.biUnion NH \ Q
    let B' := P.biUnion NG \ P
    let μ := fun h : W => b₀ h - ((U h).card : ℝ)
    let ξ' := fun g : V => (∑ i ∈ NG g, y i) - (((NG g).biUnion T).card : ℝ)
    let cnt := fun (S : Finset V) (R : Finset W) =>
      ((D.filter (fun z => z.1 ∈ S ∧ z.2 ∈ R)).card : ℝ)
    (∀ h ∈ Q, ξ h ≤ μ h ∧ μ h ≤ min (E h) (J h)) ∧
      cnt P Q + cnt P B + cnt B' Q - (u : ℝ)*(v : ℝ) ≤
        (∑ h ∈ Q, μ h) + ∑ g ∈ P, ξ' g) := by
  classical
  intro V W _ _ _ _ G H D hd NG NH covG covH packG packH k l u v hk hl hu hv n M d p q t A T x y U E J Est Sst b₀ ξ P Q hP hp hQ hq B B' μ ξ' cnt
  have dom (S : Finset V) (h : ∀ x : V, ∃ g ∈ S, g = x ∨ G.Adj g x) : k ≤ S.card :=
    hk.2 ⟨S, rfl, fun x _ => h x⟩
  have cap (S : Finset V) (h : ∀ g ∈ S, ∀ x ∈ S, g ≠ x → Disjoint (gqN G g) (gqN G x)) :
      S.card ≤ u := hu.2 ⟨S,rfl,h⟩
  constructor
  · intro h _
    have he : (∑ j ∈ NH h, x j) = b₀ h + x h :=
      (Finset.sum_erase_add _ x (show h ∈ NH h from Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)).symm
    have hcover : x h + ((U h).card : ℝ) ≤ (((NH h).biUnion A).card : ℝ) := by
      change ((A h).card : ℝ) + _ ≤ _
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (gqCover G H D hd h)
    have pack := gqPack G (A h) k u dom cap
    have e1 : k ≤ (A h).card + (U h).card := pack.1
    have e2 : 2*k ≤ 2*(A h).card + (U h).card + u := pack.2
    have s1 : (k:ℝ) ≤ x h + (U h).card := by dsimp only [x]; exact_mod_cast e1
    have s2 : 2*(k:ℝ) ≤ 2*x h + (U h).card + u := by dsimp only [x]; exact_mod_cast e2
    dsimp only [ξ, μ, E, J]
    refine ⟨?_, le_min ?_ ?_⟩ <;> linarith only [hcover, he, s1, s2]
  · have shell : cnt P B ≤ (∑ h ∈ Q, μ h) + (∑ h ∈ Q, ((U h ∩ P).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact gqShell G H D P Q hd
    have row : cnt P Q + cnt B' Q ≤ (∑ g ∈ P, ξ' g) + (∑ g ∈ P, ((((NG g).biUnion T) ∩ Q).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact gqRows G D P Q
    have cr : (∑ h ∈ Q, ((U h ∩ P).card : ℝ)) +
        (∑ g ∈ P, ((((NG g).biUnion T) ∩ Q).card : ℝ)) = (u:ℝ) * (v:ℝ) := by
      rw [← hp, ← hq]
      exact gqCross G D P Q
    linarith only [shell, row, cr]
