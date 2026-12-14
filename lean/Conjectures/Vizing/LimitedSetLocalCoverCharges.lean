import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Max
open scoped Classical
private noncomputable def gqN {V : Type} [Fintype V] (G : SimpleGraph V) (g : V) :=
  Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)

private noncomputable def gtRow {V W : Type} [Fintype W] (D : Finset (V × W)) (g : V) :=
  Finset.univ.filter (fun h : W => (g,h) ∈ D)
private def gtCov {V : Type} (G : SimpleGraph V) (S T : Finset V) :=
  ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
private def gtDom {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :=
  IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ gtCov G S Finset.univ} k
private def gtPack {V : Type} [Fintype V] (G : SimpleGraph V) (P : Finset V) :=
  ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (gqN G g) (gqN G x)
private def gtMax {V : Type} [Fintype V] (G : SimpleGraph V) (u : ℕ) :=
  IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧ gtPack G P} u
private def gtLim {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (i : ℕ) :=
  ∀ g : V, (S ∩ gqN G g).card ≤ i


set_option maxHeartbeats 1800000 in
private theorem gtStep {W : Type} [Fintype W] (H : SimpleGraph W) (U : Finset W) (i : ℕ) :
    ∃ S R : Finset W, gtCov H S (U \ R) ∧ R ⊆ U ∧ gtLim H R i ∧
      (i+1)*S.card + R.card ≤ U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases lim : gtLim H U i
    · exact ⟨∅, U, by simp [gtCov], Finset.Subset.refl _, lim, by simp⟩
    unfold gtLim at lim
    obtain ⟨g, hg⟩ := not_forall.mp lim
    have eq := Finset.card_inter_add_card_sdiff U (gqN H g)
    have sub : U \ gqN H g ⊂ U :=
      ⟨Finset.sdiff_subset, fun h => by have := Finset.card_le_card h; omega⟩
    obtain ⟨S, R, cov, subR, limR, count⟩ := ih _ sub
    refine ⟨insert g S, R, ?_, subR.trans sub.1, limR, ?_⟩
    · intro x hx
      obtain ⟨hU, hR⟩ := Finset.mem_sdiff.mp hx
      by_cases h : x ∈ gqN H g
      · exact ⟨g, Finset.mem_insert_self _ _,
          (Finset.mem_filter.mp h).2.imp Eq.symm (fun a => a.symm)⟩
      obtain ⟨y, hy, hxy⟩ := cov x
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hU, h⟩, hR⟩)
      exact ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
    · have ht := Nat.mul_le_mul_left (i+1) (Finset.card_insert_le g S)
      rw [Nat.mul_add, Nat.mul_one] at ht
      omega

private theorem gtPackBound {W : Type} [Fintype W] (H : SimpleGraph W) (v : ℕ)
    (hv : gtMax H v) (S : Finset W) (hs : gtLim H S 1) : (S.card:ℝ) ≤ v := by
  apply Nat.cast_le.mpr
  refine hv.2 ⟨S, rfl, ?_⟩
  intro x hx y hy hne
  refine Finset.disjoint_left.mpr fun z hzx hzy => hne ?_
  have rev (a : W) (h : z ∈ gqN H a) : a ∈ gqN H z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.imp
      Eq.symm (fun e => e.symm)⟩
  exact Finset.card_le_one.mp (hs z) x (Finset.mem_inter.mpr ⟨hx,rev x hzx⟩)
    y (Finset.mem_inter.mpr ⟨hy,rev y hzy⟩)

-- An additive bound for the cost of covering any residual set.
private def gtCost {W : Type} [Fintype W] (H : SimpleGraph W) (i : ℕ) (B : ℝ) :=
  ∀ U : Finset W, ∃ X : Finset W, gtCov H X U ∧ (i:ℝ) * X.card ≤ U.card + B

private theorem gtStart {W : Type} [Fintype W] (H : SimpleGraph W) :
    gtCost H 1 0 := by
  intro U
  exact ⟨U, fun y hy => ⟨y, hy, Or.inl rfl⟩, by simp⟩

set_option maxHeartbeats 1800000 in
private theorem gtAdvance {W : Type} [Fintype W] (H : SimpleGraph W) (i : ℕ) (hi : 0 < i)
    (B M : ℝ) (h : gtCost H i B) (cap : ∀ R : Finset W, gtLim H R i → (R.card:ℝ) ≤ M) :
    gtCost H (i+1) ((M + ((i:ℝ)+1)*B)/i) := by
  intro U
  obtain ⟨S, R, hS, _, hr, hb⟩ := gtStep H U i
  obtain ⟨X, hX, hx⟩ := h R
  refine ⟨S ∪ X, ?_, ?_⟩
  · intro y hy
    by_cases he : y ∈ R
    · obtain ⟨x, ha, he⟩ := hX y he
      exact ⟨x, Finset.mem_union_right _ ha, he⟩
    · obtain ⟨x, ha, he⟩ := hS y (Finset.mem_sdiff.mpr ⟨hy,he⟩)
      exact ⟨x, Finset.mem_union_left _ ha, he⟩
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have h1 : ((i:ℝ)+1) * S.card + R.card ≤ U.card := by exact_mod_cast hb
  have h2 : ((S ∪ X).card:ℝ) ≤ S.card + (X.card:ℝ) := by
    exact_mod_cast Finset.card_union_le S X
  rw [Nat.cast_add, Nat.cast_one, ← sub_le_iff_le_add', le_div_iff₀ hi']
  linarith only [cap R hr, mul_le_mul_of_nonneg_left h1 hi'.le,
    mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ i+1 by positivity),
    mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (i:ℝ)*(i+1) by positivity)]

private theorem gtConclude {W : Type} [Fintype W] (H : SimpleGraph W) (T : Finset W)
    (l : ℕ) (hl : gtDom H l) (N : ℝ)
    (hc : (T.card:ℝ) + (Finset.univ \ T.biUnion (gqN H)).card ≤ N)
    (c : ℕ) (B : ℝ) (hb : gtCost H (c+1) B) :
    (c:ℝ)*l - B ≤ N - l + (c:ℝ)*T.card := by
  obtain ⟨X, hX, hx⟩ := hb (Finset.univ \ T.biUnion (gqN H))
  have hm : l ≤ T.card + X.card := by
    refine (hl.2 ⟨T ∪ X,rfl,?_⟩).trans (Finset.card_union_le _ _)
    intro y hy
    by_cases h : y ∈ T.biUnion (gqN H)
    · obtain ⟨g, hg, he⟩ := Finset.mem_biUnion.mp h
      exact ⟨g, Finset.mem_union_left _ hg,
        (Finset.mem_filter.mp he).2.imp Eq.symm (fun h => h.symm)⟩
    · obtain ⟨g, hg, he⟩ := hX y (Finset.mem_sdiff.mpr ⟨hy,h⟩)
      exact ⟨g, Finset.mem_union_right _ hg, he⟩
  have hm' : (l:ℝ) ≤ T.card + (X.card:ℝ) := by exact_mod_cast hm
  rw [Nat.cast_add, Nat.cast_one] at hx
  linarith only [hc, hx, mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ (c:ℝ)+1 by positivity)]


-- Extend the occupied columns of a row by isolated columns until they dominate.
private theorem gtExtend {W : Type} [Fintype W] (H : SimpleGraph W) (T : Finset W) :
    ∃ S : Finset W, T ⊆ S ∧ gtCov H S Finset.univ ∧
      ∀ i ∈ S, ∀ j ∈ S, H.Adj j i → i ∈ T := by
  let F := Finset.univ.filter fun S : Finset W =>
    T ⊆ S ∧ ∀ i ∈ S, ∀ j ∈ S, H.Adj j i → i ∈ T
  have hF : F.Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, fun _ hi _ _ _ => hi⟩⟩
  obtain ⟨S, hs, hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨ht, hn⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨S, ht, ?_, hn⟩
  intro i _
  by_contra hi
  have ha (j : W) (hj : j ∈ S) (he : H.Adj j i) : False :=
    hi ⟨j, hj, Or.inr he⟩
  have his : i ∉ S := fun h => hi ⟨i, h, Or.inl rfl⟩
  have hin : insert i S ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans (Finset.subset_insert _ _), ?_⟩
    intro a hA b hB hab
    rcases Finset.mem_insert.mp hA with rfl | haS
    · rcases Finset.mem_insert.mp hB with rfl | hbS
      · exact (hab.ne rfl).elim
      · exact (ha _ hbS hab).elim
    rcases Finset.mem_insert.mp hB with rfl | hbS
    · exact (ha _ haS hab.symm).elim
    exact hn _ haS _ hbS hab
  have hle := hmax _ hin
  rw [Finset.card_insert_of_notMem his] at hle
  omega

-- Reserve one witness per selected column, using the row itself at every nonisolated column.
set_option maxHeartbeats 1800000 in
private theorem gtReserve {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (D : Finset (V × W))
    (hd : ∀ x, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x)
    (l : ℕ) (hl : gtDom H l) (g : V) :
    ∃ R : Finset (V × W), R ⊆ D ∧ l ≤ R.card ∧ (∀ z ∈ R, z.1 ∈ gqN G g) ∧
      ∀ h : W, ∃ x : V, ∀ z ∈ R, ∀ t : V, (z = (t,h) ∨ (G.boxProd H).Adj z (t,h)) →
        x = t ∨ G.Adj x t := by
  obtain ⟨S, ht, hcov, hs⟩ := gtExtend H (gtRow D g)
  have chooseX (i : W) : ∃ x : V, (i ∈ S → (x,i) ∈ D) ∧ (x = g ∨ G.Adj x g) ∧
      (∀ j ∈ S, H.Adj j i → x = g) := by
    by_cases hi : i ∈ S
    · by_cases hrow : i ∈ gtRow D g
      · exact ⟨g, fun _ => (Finset.mem_filter.mp hrow).2, Or.inl rfl, fun _ _ _ => rfl⟩
      have hno (j : W) (hj : j ∈ S) (he : H.Adj j i) : False := hrow (hs i hi j hj he)
      obtain ⟨⟨x,j⟩, hD, he | he⟩ := hd (g,i)
      · rw [he] at hD
        exact (hrow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)).elim
      change G.Adj x g ∧ j = i ∨ H.Adj j i ∧ x = g at he
      rcases he with ⟨hg,rfl⟩ | ⟨he,rfl⟩
      · exact ⟨x, fun _ => hD, Or.inr hg, fun a ha had => (hno a ha had).elim⟩
      · exact (hno j (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩)) he).elim
    exact ⟨g, fun h => (hi h).elim, Or.inl rfl, fun _ _ _ => rfl⟩
  choose f hf using chooseX
  refine ⟨S.image (fun i => (f i,i)), ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (hf i).1 hi
  · rw [Finset.card_image_of_injective _ (fun a b he => congrArg Prod.snd he)]
    exact hl.2 ⟨S, rfl, hcov⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf i).2.1⟩
  · intro h
    refine ⟨f h, ?_⟩
    intro z hz t he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rcases he with he | he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl rfl
    change G.Adj (f i) t ∧ i = h ∨ H.Adj i h ∧ f i = t at he
    rcases he with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · exact Or.inr he
    rw [(hf h).2.2 i hi he]
    exact (hf i).2.1.imp Eq.symm (fun h' => h'.symm)


-- Remove the disjoint reservations and compensate for each one by a single vertex.
set_option maxHeartbeats 1800000 in
private theorem gtRemove {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (D : Finset (V × W))
    (hd : ∀ x, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) (k l u : ℕ)
    (hk : gtDom G k) (hl : gtDom H l) (hu : gtMax G u) :
    ∃ E : Finset (V × W), E.card + u*l ≤ D.card ∧
      ∀ h : W, k ≤ u + (E.filter (fun z => z.2 ∈ gqN H h)).card := by
  obtain ⟨P, hp, pack⟩ := hu.1
  let R := fun g => (gtReserve G H D hd l hl g).choose
  have hr := fun g => (gtReserve G H D hd l hl g).choose_spec
  have hsub : P.biUnion R ⊆ D := Finset.biUnion_subset.mpr fun g _ => (hr g).1
  have hpair : (P : Set V).PairwiseDisjoint R := by
    intro g hg i hi hne
    exact Finset.disjoint_left.mpr fun z hz hz' =>
      Finset.disjoint_left.mp (pack g hg i hi hne) ((hr g).2.2.1 z hz) ((hr i).2.2.1 z hz')
  let E := D \ P.biUnion R
  refine ⟨E, ?_, ?_⟩
  · have hcard : u*l ≤ (P.biUnion R).card := by
      rw [Finset.card_biUnion hpair, ← hp, ← Finset.sum_const_nat (f := fun _ => l) (by intros; rfl)]
      exact Finset.sum_le_sum fun g _ => (hr g).2.1
    exact (Nat.add_le_add_left hcard E.card).trans_eq (Finset.card_sdiff_add_card_eq_card hsub)
  intro h
  let x := fun g => ((hr g).2.2.2 h).choose
  let B := E.filter (fun z => z.2 ∈ gqN H h)
  have hcov : gtCov G (P.image x ∪ B.image Prod.fst) Finset.univ := by
    intro t _
    obtain ⟨z, hz, hzt⟩ := hd (t,h)
    by_cases ha : z ∈ P.biUnion R
    · obtain ⟨g, hg, hgr⟩ := Finset.mem_biUnion.mp ha
      exact ⟨x g, Finset.mem_union_left _ (Finset.mem_image_of_mem x hg),
        ((hr g).2.2.2 h).choose_spec z hgr t hzt⟩
    · have he : z ∈ E := Finset.mem_sdiff.mpr ⟨hz,ha⟩
      have hn : (z.2 = h ∨ H.Adj z.2 h) ∧ (z.1 = t ∨ G.Adj z.1 t) := by
        rcases hzt with rfl | hzt
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        rcases SimpleGraph.boxProd_adj.mp hzt with ⟨h1,h2⟩ | ⟨h2,h1⟩
        · exact ⟨Or.inl h2, Or.inr h1⟩
        · exact ⟨Or.inr h2, Or.inl h1⟩
      have hb : z ∈ B := Finset.mem_filter.mpr
        ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.1⟩⟩
      exact ⟨z.1, Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.fst hb), hn.2⟩
  have hmin : k ≤ (P.image x ∪ B.image Prod.fst).card := hk.2 ⟨_,rfl,hcov⟩
  rw [← hp]
  exact hmin.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))


set_option maxHeartbeats 1800000 in
private theorem gtLimited {V W : Type} [Fintype W] (H : SimpleGraph W) (D E : Finset (V × W))
    (k l u : ℕ) (hk : 0 < (k:ℝ)) (hl : 0 < (l:ℝ)) (he : E.card + u*l ≤ D.card)
    (hh : ∀ h : W, k ≤ u + (E.filter (fun z => z.2 ∈ gqN H h)).card)
    (hp : (u:ℝ)/k < 1) (i : ℕ) (S : Finset W) (hS : gtLim H S i) :
    (S.card:ℝ) ≤ (i:ℝ) * (((D.card:ℝ)/((k:ℝ)*l) - (u:ℝ)/k) / (1-(u:ℝ)/k)) * l := by
  have per (z : V × W) : (∑ h ∈ S, if z.2 ∈ gqN H h then (1:ℕ) else 0) ≤ i := by
    have e : S.filter (fun h => z.2 ∈ gqN H h) = S ∩ gqN H z.2 := by
      ext h
      simp only [gqN, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      exact and_congr_right fun _ => or_congr eq_comm (H.adj_comm _ _)
    rw [Finset.sum_boole, e]
    exact hS _
  have aux : S.card * k ≤ S.card * u + E.card * i := by
    have hsum := Finset.sum_le_sum (s := S) fun h _ => hh h
    rw [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    refine hsum.trans (Nat.add_le_add_left ?_ _)
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const, smul_eq_mul] using
      (Finset.sum_le_sum (s := E) fun z _ => per z)
  have haux : (S.card:ℝ) * k ≤ S.card * (u:ℝ) + (E.card:ℝ) * i := by exact_mod_cast aux
  have he' : (E.card:ℝ) + u * (l:ℝ) ≤ D.card := by exact_mod_cast he
  have hie := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) i)
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hp)]
  field_simp
  linarith only [haux, hie]


private theorem gtCover {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hd : ∀ x, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) (g : V) :
    let T := gtRow D g
    let U := Finset.univ \ T.biUnion (gqN H)
    (T.card:ℝ) + U.card ≤ ∑ i ∈ gqN G g, ((gtRow D i).card:ℝ) := by
  intro T U
  have hn : g ∈ gqN G g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have un (x : W) (hx : x ∈ U) (a : W) (ha : a ∈ T)
      (he : x = a ∨ H.Adj x a) : False :=
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  have hdj : Disjoint T U :=
    Finset.disjoint_left.mpr fun x hx hy => un x hy x hx (Or.inl rfl)
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdj, ← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le)
  intro x hx
  apply Finset.mem_biUnion.mpr
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨g, hn, hx⟩
  obtain ⟨⟨i,a⟩, ha, he | he⟩ := hd (g,x)
  · rw [he] at ha
    exact ⟨g, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  change G.Adj i g ∧ a = x ∨ H.Adj a x ∧ i = g at he
  rcases he with ⟨hi, he⟩ | ⟨he, hi⟩
  · subst a
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  · subst i
    exact (un x hx a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) (Or.inr he.symm)).elim

private theorem gtDomPos {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    (hk : gtDom G k) : 0 < (k:ℝ) := by
  obtain ⟨S, he, hS⟩ := hk.1
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨a, ha, _⟩ := hS x (Finset.mem_univ _)
  rw [← he]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)

set_option maxHeartbeats 1800000 in
theorem Conjectures.Vizing.LimitedSetLocalCoverCharges : (by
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
    let σ := fun (c : ℕ) (p q L : ℝ) =>
      if c = 1 then 1 - q else if c = 2 then 2 - 3*q/2 - L/2
      else if c = 3 then 3 - 2*q - 2*L/3 - (d-p)/(1-p)
      else 4 - 5*q/2 - 5*L/6 - 9*(d-p)/(4*(1-p))
    ∀ L : ℝ, (∀ S : Finset W, (∀ h : W, (S ∩ NH h).card ≤ 2) →
      (S.card : ℝ) ≤ L * (l : ℝ)) →
    ∀ (g : V) (c : ℕ), 1 ≤ c → c ≤ 4 → (c ≤ 2 ∨ p < 1) →
      σ c p q L * (l : ℝ) ≤ Est g + (c : ℝ) * y g) := by
  classical
  intro V W _ _ _ _ G H D hd NG NH covG covH packG packH k l u v hk hl hu hv
    n M d p q t A T x y U E J Est Sst σ L hL g c h1 h4 hp
  have hk' := gtDomPos G k hk
  have hl' := gtDomPos H l hl
  have hq : q * l = (v:ℝ) := div_mul_cancel₀ _ hl'.ne'
  have bound (j : ℕ) (B : ℝ) (hB : gtCost H (j+1) B) :
      (j:ℝ)*l - B ≤ Est g + (j:ℝ)*y g :=
    gtConclude H (T g) l hl _ (gtCover G H D hd g) j B hB
  have cost2 := gtAdvance H 1 (by decide) _ _ (gtStart H) (gtPackBound H v hv)
  have cost3 := gtAdvance H 2 (by decide) _ (L*l) cost2 hL
  by_cases h : c ≤ 2
  · rcases (show c = 1 ∨ c = 2 by omega) with rfl | rfl
    · have e := bound 1 _ cost2
      norm_num [σ] at e ⊢
      linarith only [e,hq]
    · have e := bound 2 _ cost3
      norm_num [σ] at e ⊢
      linarith only [e,hq]
  have hlt := hp.resolve_left h
  obtain ⟨E',he,hh⟩ := gtRemove G H D hd k l u hk hl hu
  have lim (i : ℕ) (R : Finset W) (hR : gtLim H R i) :
      (R.card:ℝ) ≤ (i:ℝ) * ((d-p)/(1-p)) * l :=
    gtLimited H D E' k l u hk' hl' he hh hlt i R hR
  have cost4 := gtAdvance H 3 (by decide) _ _ cost3 (lim 3)
  have cost5 := gtAdvance H 4 (by decide) _ _ cost4 (lim 4)
  rcases (show c = 3 ∨ c = 4 by omega) with rfl | rfl
  · have e := bound 3 _ cost4
    norm_num [σ] at e ⊢
    linarith only [e,hq]
  · have e := bound 4 _ cost5
    have ratio : 9*(d-p)/(4*(1-p)) = 9/4*((d-p)/(1-p)) := by rw [div_mul_div_comm]
    norm_num [σ,ratio] at e ⊢
    linarith only [e,hq]
