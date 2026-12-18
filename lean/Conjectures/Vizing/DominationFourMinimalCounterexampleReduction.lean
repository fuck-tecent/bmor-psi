import Mathlib
import Conjectures.Vizing.TwelveVertexRankFourAllPartners
import Conjectures.Vizing.ThirteenVertexFourAllPartners
import Conjectures.Vizing.OneCenterPackingDeficitTable
import Conjectures.Vizing.DominationThreeAllPartners
import Conjectures.Vizing.OreHallPerfectMatchingElimination
import Conjectures.Vizing.FractionalCliqueCoverElimination
import Conjectures.Vizing.LightColumnFibreProjectionTransfer
import Conjectures.Vizing.ThreeOutsideClosedNeighborhood

open Finset

namespace VizingReduction

abbrev Cov {A : Type} (K : SimpleGraph A) (S T : Finset A) : Prop :=
  ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v

abbrev MinD {A : Type} [Fintype A] (K : SimpleGraph A) (k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ Cov K S Finset.univ} k

variable {A : Type} [Fintype A]

lemma cov_mono {G K : SimpleGraph A} (h : G ≤ K) {S T : Finset A}
    (hd : Cov G S T) : Cov K S T := by
  intro v hv
  obtain ⟨u, hu, hrel⟩ := hd v hv
  exact ⟨u, hu, hrel.imp_right (fun hrel => h hrel)⟩

lemma min_exists (G : SimpleGraph A) : ∃ g, MinD G g := by
  classical
  have ex : ∃ k : ℕ, ∃ S : Finset A, S.card = k ∧ Cov G S univ :=
    ⟨_, univ, rfl, fun v _ => ⟨v, mem_univ _, Or.inl rfl⟩⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

lemma min_unique {G : SimpleGraph A} {g k : ℕ} (hg : MinD G g)
    (hk : MinD G k) : g = k := Nat.le_antisymm (hg.2 hk.1) (hk.2 hg.1)

lemma min_mono {G K : SimpleGraph A} {g k : ℕ} (h : G ≤ K)
    (hg : MinD G g) (hk : MinD K k) : k ≤ g := by
  obtain ⟨S, hSc, hS⟩ := hg.1
  exact hk.2 ⟨S, hSc, cov_mono h hS⟩

lemma cov_iso {B : Type} [Fintype B] [DecidableEq B] {G : SimpleGraph A} {K : SimpleGraph B}
    (e : G ≃g K) {S : Finset A} (hS : Cov G S univ) : Cov K (S.image e) univ := by
  classical
  intro v _
  obtain ⟨u, hu, hrel⟩ := hS (e.symm v) (mem_univ _)
  refine ⟨e u, mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
  rcases hrel with hrel | hrel
  · exact Or.inl (by rw [hrel]; exact e.apply_symm_apply v)
  · exact Or.inr (by simpa using e.map_adj_iff.mpr hrel)

lemma min_iso {B : Type} [Fintype B] {G : SimpleGraph A} {K : SimpleGraph B}
    (e : G ≃g K) {g : ℕ} (hg : MinD G g) : MinD K g := by
  classical
  constructor
  · obtain ⟨S, hSc, hS⟩ := hg.1
    refine ⟨S.image e, ?_, cov_iso e hS⟩
    rw [card_image_of_injective _ e.injective, hSc]
  · rintro k ⟨S, rfl, hS⟩
    have hlow := hg.2 ⟨S.image e.symm, rfl, cov_iso e.symm hS⟩
    simpa only [card_image_of_injective _ e.symm.injective] using hlow

def box_iso {B C E : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    {K : SimpleGraph C} {J : SimpleGraph E} (e : G ≃g K) (f : H ≃g J) :
    G.boxProd H ≃g K.boxProd J where
  toEquiv := e.toEquiv.prodCongr f.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [Equiv.prodCongr_apply, SimpleGraph.boxProd_adj]
    exact or_congr (and_congr e.map_adj_iff (f.injective.eq_iff))
      (and_congr f.map_adj_iff (e.injective.eq_iff))

lemma box_mono {B : Type} {G K : SimpleGraph A} {H J : SimpleGraph B}
    (hG : G ≤ K) (hH : H ≤ J) : G.boxProd H ≤ K.boxProd J := by
  rintro u v (⟨h, he⟩ | ⟨h, he⟩)
  · exact Or.inl ⟨hG h, he⟩
  · exact Or.inr ⟨hH h, he⟩

abbrev ProdBound (G : SimpleGraph A) (g : ℕ) : Prop :=
  ∀ (B : Type) [Fintype B] (H : SimpleGraph B) (h : ℕ) (D : Finset (A × B)),
    MinD H h → Cov (G.boxProd H) D univ → g * h ≤ D.card

lemma bound_of_le {G K : SimpleGraph A} {g : ℕ} (hGK : G ≤ K)
    (hb : ProdBound K g) : ProdBound G g := by
  intro B _ H h D hh hd
  exact hb B H h D hh (cov_mono (box_mono hGK le_rfl) hd)

abbrev Bad {B : Type} [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B) (h : ℕ) : Prop :=
  MinD G 4 ∧ MinD H h ∧ ∃ D : Finset (A × B), Cov (G.boxProd H) D univ ∧ D.card < 4 * h

abbrev FullFour : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : SimpleGraph A) (H : SimpleGraph B) (h : ℕ),
    MinD G 4 → MinD H h → ∀ D : Finset (A × B), Cov (G.boxProd H) D univ → 4 * h ≤ D.card

lemma counterexample_fin {B : Type} [Fintype B] (G : SimpleGraph A) (H : SimpleGraph B)
    (g h : ℕ) (D : Finset (A × B)) (hg : MinD G g) (hh : MinD H h)
    (hD : Cov (G.boxProd H) D univ) (hlt : D.card < g * h) :
    ∃ (K : SimpleGraph (Fin (Fintype.card A))) (J : SimpleGraph (Fin (Fintype.card B)))
      (E : Finset (Fin (Fintype.card A) × Fin (Fintype.card B))),
      MinD K g ∧ MinD J h ∧ Cov (K.boxProd J) E univ ∧ E.card < g * h := by
  classical
  let K := G.comap (Fintype.equivFin A).symm
  let J := H.comap (Fintype.equivFin B).symm
  let e : G ≃g K := (SimpleGraph.Iso.comap (Fintype.equivFin A).symm G).symm
  let f : H ≃g J := (SimpleGraph.Iso.comap (Fintype.equivFin B).symm H).symm
  refine ⟨K, J, D.image (box_iso e f), min_iso e hg, min_iso f hh,
    cov_iso (box_iso e f) hD, ?_⟩
  simpa only [card_image_of_injective _ (box_iso e f).injective] using hlt

lemma counterexample_exists (hf : ¬ FullFour) :
    ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (h : ℕ), Bad G H h := by
  classical
  by_contra hno
  apply hf
  intro V W _ _ _ _ G H h hg hh D hd
  by_contra hbound
  obtain ⟨K, J, E, hg', hh', hd', hlt⟩ := counterexample_fin G H 4 h D hg hh hd
    (Nat.lt_of_not_ge hbound)
  exact hno ⟨_, _, K, J, h, hg', hh', E, hd', hlt⟩

lemma bad_iff_not_bound {G : SimpleGraph A} (hg : MinD G 4) :
    (∃ (m : ℕ) (H : SimpleGraph (Fin m)) (h : ℕ), Bad G H h) ↔ ¬ ProdBound G 4 := by
  classical
  constructor
  · rintro ⟨m, H, h, _, hh, D, hd, hlt⟩ hb
    exact (not_le_of_gt hlt) (hb (Fin m) H h D hh hd)
  · intro hb
    by_contra hn
    apply hb
    intro B _ H h D hh hd
    by_contra hbound
    let J := H.comap (Fintype.equivFin B).symm
    let e : H ≃g J := (SimpleGraph.Iso.comap (Fintype.equivFin B).symm H).symm
    let f := box_iso (SimpleGraph.Iso.refl : G ≃g G) e
    have hJ := min_iso e hh
    have hE := cov_iso f hd
    have hcard : (D.image f).card = D.card := card_image_of_injective _ f.injective
    exact hn ⟨Fintype.card B, J, h, hg, hJ, D.image f, hE, by omega⟩

lemma bad_partner_fin {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    {h : ℕ} (hb : Bad G H h) :
    ∃ J : SimpleGraph (Fin (Fintype.card B)), Bad G J h := by
  classical
  obtain ⟨hg, hh, D, hd, hlt⟩ := hb
  let J := H.comap (Fintype.equivFin B).symm
  let e : H ≃g J := (SimpleGraph.Iso.comap (Fintype.equivFin B).symm H).symm
  let f := box_iso (SimpleGraph.Iso.refl : G ≃g G) e
  refine ⟨J, hg, min_iso e hh, D.image f, cov_iso f hd, ?_⟩
  simpa only [card_image_of_injective _ f.injective] using hlt

lemma good_smaller_partner {G : SimpleGraph A} {m : ℕ}
    (hmin : ∀ k : ℕ, k < m → ∀ (K : SimpleGraph (Fin k)) (j : ℕ), ¬ Bad G K j)
    {B : Type} [Fintype B] (H : SimpleGraph B) (h : ℕ) (hg : MinD G 4) (hh : MinD H h)
    (hcard : Fintype.card B < m) (D : Finset (A × B)) (hd : Cov (G.boxProd H) D univ) :
    4 * h ≤ D.card := by
  by_contra hbound
  obtain ⟨K, hK⟩ := bad_partner_fin ⟨hg, hh, D, hd, Nat.lt_of_not_ge hbound⟩
  exact hmin (Fintype.card B) hcard K h hK

lemma minimal_left (hf : ¬ FullFour) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), MinD G 4 ∧ ¬ ProdBound G 4 ∧
      (∀ (k : ℕ), k < n → ∀ K : SimpleGraph (Fin k), MinD K 4 → ProdBound K 4) := by
  classical
  have ex : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), MinD G 4 ∧ ¬ ProdBound G 4 := by
    obtain ⟨n, m, G, H, h, hg, hh, D, hd, hlt⟩ := counterexample_exists hf
    exact ⟨n, G, hg, (bad_iff_not_bound hg).mp ⟨m, H, h, hg, hh, D, hd, hlt⟩⟩
  obtain ⟨G, hg, hbad⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, G, hg, hbad, ?_⟩
  intro k hk K hK
  by_contra hKb
  exact Nat.find_min ex hk ⟨K, hK, hKb⟩

lemma minimal_partner {G : SimpleGraph A} (hg : MinD G 4) (hb : ¬ ProdBound G 4) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (h : ℕ), Bad G H h ∧
      (∀ (k : ℕ), k < m → ∀ (K : SimpleGraph (Fin k)) (j : ℕ), ¬ Bad G K j) := by
  classical
  have ex := (bad_iff_not_bound hg).mpr hb
  obtain ⟨H, h, hbad⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, H, h, hbad, ?_⟩
  intro k hk K j hj
  exact Nat.find_min ex hk ⟨K, j, hj⟩

lemma min_nonempty {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) (hp : 0 < g) :
    Nonempty A := by
  obtain ⟨S, hSc, _⟩ := hg.1
  obtain ⟨a, _⟩ := card_pos.mp (hSc.symm ▸ hp)
  exact ⟨a⟩

lemma min_pos [Nonempty A] {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) : 0 < g := by
  classical
  obtain ⟨S, hSc, hS⟩ := hg.1
  by_contra h
  have hz : S = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨u, hu, _⟩ := hS (Classical.choice (inferInstance : Nonempty A)) (mem_univ _)
  simpa [hz] using hu

lemma bound_one {G : SimpleGraph A} (hg : MinD G 1) : ProdBound G 1 := by
  classical
  obtain ⟨a⟩ := min_nonempty hg (by omega)
  intro B _ H h D hh hd
  have hcov : Cov H (D.image Prod.snd) univ := by
    intro b _
    obtain ⟨⟨x, y⟩, hxy, hrel⟩ := hd (a, b) (mem_univ _)
    refine ⟨y, mem_image.mpr ⟨(x, y), hxy, rfl⟩, ?_⟩
    rcases hrel with hrel | ⟨_, hrel⟩ | ⟨hrel, _⟩
    · exact Or.inl (congrArg Prod.snd hrel)
    · exact Or.inl hrel
    · exact Or.inr hrel
  have hlow := hh.2 ⟨D.image Prod.snd, rfl, hcov⟩
  simpa using hlow.trans card_image_le

lemma bound_packing {G : SimpleGraph A} {g : ℕ} (hg : MinD G g)
    (hp : 2 ≤ g) (P : Finset A) (hPcard : P.card + 1 = g)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ¬ ∃ z : A, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) : ProdBound G g := by
  classical
  have hpack : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ z : A,
      (u = z ∨ G.Adj u z) → ¬ (v = z ∨ G.Adj v z) := by
    intro u hu v hv hne z hzu hzv
    exact hP u hu v hv hne ⟨z, hzu, hzv⟩
  have hres := Conjectures.Vizing.OneCenterPackingDeficitTable A G
    (min_nonempty hg (by omega)) P g hg hpack hPcard
  intro B _ H h D hh hd
  exact hres.2.2 B H D (fun z => hd z (mem_univ _)) h
    (by simpa only [MinD, Cov, mem_univ, true_implies] using hh)

lemma bound_two {G : SimpleGraph A} (hg : MinD G 2) : ProdBound G 2 := by
  classical
  obtain ⟨a⟩ := min_nonempty hg (by omega)
  apply bound_packing hg (by omega) {a} (by simp)
  intro u hu v hv hne
  simp only [mem_singleton] at hu hv
  exact (hne (hu.trans hv.symm)).elim

lemma bound_small
    (hthree : ∀ (B : Type) [Fintype B] (K : SimpleGraph B), MinD K 3 → ProdBound K 3)
    {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) (hle : g ≤ 3) : ProdBound G g := by
  interval_cases g
  · intro B _ H h D _ _
    simp
  · exact bound_one hg
  · exact bound_two hg
  · exact hthree A G hg

lemma bound_three {G : SimpleGraph A} (hg : MinD G 3) : ProdBound G 3 := by
  intro B _ H h D hh hd
  exact Conjectures.Vizing.DominationThreeAllPartners A B G H h hg hh D hd

lemma real_small {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) (hle : g ≤ 3) : ProdBound G g :=
  bound_small (fun _ _ _ => bound_three) hg hle

abbrev Pack (G : SimpleGraph A) (P : Finset A) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    ¬ ∃ z : A, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)

lemma pack_subset {G : SimpleGraph A} {P Q : Finset A} (hPQ : Q ⊆ P) (hp : Pack G P) :
    Pack G Q := fun u hu v hv hne => hp u (hPQ hu) v (hPQ hv) hne

lemma packing_elimination {G : SimpleGraph A} {g : ℕ} (hg : MinD G g) (hgp : 2 ≤ g)
    (hb : ¬ ProdBound G g) (P : Finset A) (hp : Pack G P) : P.card + 2 ≤ g := by
  classical
  by_contra hle
  have hcard : g - 1 ≤ P.card := by omega
  obtain ⟨Q, hQP, hQc⟩ := exists_subset_card_eq hcard
  exact hb (bound_packing hg hgp Q (by omega) (pack_subset hQP hp))

abbrev FracLe (G : SimpleGraph A) (g : ℕ) : Prop := by
  classical
  exact ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * g ∧
    (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj x y) ∧
    ∀ x : A, a ≤ (univ.filter (fun i => x ∈ C i)).card

lemma fractional_elimination [Nonempty A] {G : SimpleGraph A} {g : ℕ}
    (hg : MinD G g) (hb : ¬ ProdBound G g) : ¬ FracLe G g := by
  classical
  rintro ⟨a, n, C, ha, hn, hc, hC⟩
  apply hb
  intro B _ H h D hh hd
  exact Conjectures.Vizing.FractionalCliqueCoverElimination A G g a n C hg ha hn hc hC
    B H h D hh hd

lemma order_floor [Nonempty A] {G : SimpleGraph A} {g : ℕ} (hg : MinD G g)
    (hgp : 2 ≤ g) (hcon : G.Connected) (hb : ¬ ProdBound G g) :
    2 * g + 1 ≤ Fintype.card A := by
  classical
  have hcard : g ≤ Fintype.card A := hg.2 ⟨univ, rfl, fun v _ => ⟨v, mem_univ _, Or.inl rfl⟩⟩
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hno : ∀ v : A, ∃ u : A, G.Adj v u := hcon.preconnected.exists_adj_of_nontrivial
  have hOre := Conjectures.Vizing.OreHallPerfectMatchingElimination A G g hg hno
  by_contra hle
  have he : Fintype.card A = 2 * g := by omega
  apply hb
  exact (hOre.2 he).2

noncomputable def N (G : SimpleGraph A) (v : A) : Finset A := by
  classical
  exact univ.filter (fun u => u = v ∨ G.Adj u v)

lemma exterior_four {G : SimpleGraph A} (hg : MinD G 4) (hb : ¬ ProdBound G 4)
    (x : A) : (by classical exact 4 ≤ (univ \ N G x).card) := by
  classical
  let R : Finset A := univ.filter (fun z => z ≠ x ∧ ¬ G.Adj x z)
  have hR : R = univ \ N G x := by
    ext z
    simp only [R, N, mem_filter, mem_univ, true_and, mem_sdiff, not_or,
      SimpleGraph.adj_comm]
  have hcov : Cov G (insert x R) univ := by
    intro z _
    by_cases he : z = x
    · exact ⟨x, mem_insert_self _ _, Or.inl he.symm⟩
    by_cases had : G.Adj x z
    · exact ⟨x, mem_insert_self _ _, Or.inr had⟩
    exact ⟨z, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, he, had⟩), Or.inl rfl⟩
  have hlow := hg.2 ⟨insert x R, rfl, hcov⟩
  have hup := card_insert_le x R
  have hne : R.card ≠ 3 := by
    intro hc
    apply hb
    intro B _ H h D hh hd
    exact Conjectures.Vizing.ThreeOutsideClosedNeighborhood A G
      (by simpa only [MinD, Cov, mem_univ, true_implies] using hg) ⟨x, hc⟩ B H h
      (by simpa only [MinD, Cov, mem_univ, true_implies] using hh) D
      (fun z => hd z (mem_univ _))
  rw [← hR]
  omega

abbrev HasQuot (G : SimpleGraph A) (k : ℕ) : Prop := by
  classical
  exact ∃ m : ℕ, m < Fintype.card A ∧ ∃ (F : SimpleGraph (Fin m)) (f : A → Fin m),
    MinD F k ∧ Function.Surjective f ∧
    ∀ X : Finset A, X.card < k → ∀ v : Fin m,
      (∀ x : A, f x = v → ∃ u ∈ X, u = x ∨ G.Adj u x) →
      ∃ u ∈ X.image f, u = v ∨ F.Adj u v

lemma quotient_elimination {n : ℕ} {G : SimpleGraph (Fin n)}
    (hb : ¬ ProdBound G 4)
    (hsmall : ∀ k : ℕ, k < n → ∀ K : SimpleGraph (Fin k), MinD K 4 → ProdBound K 4) :
    ¬ HasQuot G 4 := by
  classical
  rintro ⟨m, hm, F, f, hF, hf, hp⟩
  have hFb := hsmall m (by simpa using hm) F hF
  have hr := Conjectures.Vizing.LightColumnFibreProjectionTransfer (Fin n) (Fin m)
    G F 4 f (by omega) hF
    (by simpa only [ProdBound, MinD, Cov, mem_univ, true_implies] using hFb)
    ⟨hf, by
      intro X hX v hx
      change ∀ x : Fin n, f x = v → ∃ u ∈ X, u = x ∨ G.Adj u x at hx
      obtain ⟨u, hu, hrel⟩ := hp X hX v hx
      exact ⟨u, by simpa only [mem_image] using hu, hrel⟩⟩
  apply hb
  simpa only [ProdBound, MinD, Cov, mem_univ, true_implies] using hr.2

lemma cov_sum_left {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    (S : Finset (A ⊕ B)) (hd : Cov (G.sum H) S univ) : Cov G S.toLeft univ := by
  classical
  intro a _
  obtain ⟨u, hu, hrel⟩ := hd (Sum.inl a) (mem_univ _)
  rcases u with u | u
  · refine ⟨u, mem_toLeft.mpr hu, ?_⟩
    simpa using hrel
  · simp at hrel

lemma cov_sum_right {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    (S : Finset (A ⊕ B)) (hd : Cov (G.sum H) S univ) : Cov H S.toRight univ := by
  classical
  intro a _
  obtain ⟨u, hu, hrel⟩ := hd (Sum.inr a) (mem_univ _)
  rcases u with u | u
  · simp at hrel
  · refine ⟨u, mem_toRight.mpr hu, ?_⟩
    simpa using hrel

lemma min_sum {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    {g h : ℕ} (hg : MinD G g) (hh : MinD H h) : MinD (G.sum H) (g + h) := by
  classical
  constructor
  · obtain ⟨S, hSc, hS⟩ := hg.1
    obtain ⟨T, hTc, hT⟩ := hh.1
    refine ⟨S.disjSum T, by simp [hSc, hTc], ?_⟩
    intro z _
    rcases z with a | b
    · obtain ⟨u, hu, hrel⟩ := hS a (mem_univ _)
      exact ⟨Sum.inl u, by simp [hu], by simpa using hrel⟩
    · obtain ⟨u, hu, hrel⟩ := hT b (mem_univ _)
      exact ⟨Sum.inr u, by simp [hu], by simpa using hrel⟩
  · rintro k ⟨S, rfl, hS⟩
    have hleft := hg.2 ⟨S.toLeft, rfl, cov_sum_left S hS⟩
    have hright := hh.2 ⟨S.toRight, rfl, cov_sum_right S hS⟩
    have he := S.card_toLeft_add_card_toRight
    omega

lemma bound_sum {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    {g h : ℕ} (hg : ProdBound G g) (hh : ProdBound H h) : ProdBound (G.sum H) (g + h) := by
  classical
  intro C _ K k D hk hd
  let e := SimpleGraph.Iso.sumBoxProdDistrib G H K
  let E := D.image e
  have hE : Cov ((G.boxProd K).sum (H.boxProd K)) E univ := cov_iso e hd
  have hl := hg C K k E.toLeft hk (cov_sum_left E hE)
  have hr := hh C K k E.toRight hk (cov_sum_right E hE)
  have he := E.card_toLeft_add_card_toRight
  have hcard : E.card = D.card := card_image_of_injective _ e.injective
  rw [Nat.add_mul]
  omega

lemma bound_iso {B : Type} [Fintype B] {G : SimpleGraph A} {K : SimpleGraph B}
    (e : G ≃g K) {g : ℕ} (hg : ProdBound G g) : ProdBound K g := by
  classical
  intro C _ H h D hh hd
  let f := box_iso e.symm (SimpleGraph.Iso.refl : H ≃g H)
  have hbound := hg C H h (D.image f) hh (cov_iso f hd)
  simpa only [card_image_of_injective _ f.injective] using hbound

noncomputable def split_iso (G : SimpleGraph A) (S : Set A)
    (hcross : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) :
    (G.induce S).sum (G.induce Sᶜ) ≃g G := by
  classical
  refine ⟨Equiv.Set.sumCompl S, ?_⟩
  rintro (u | u) (v | v)
  · simp
  · simpa using hcross u.1 u.2 v.1 v.2
  · simpa using fun h => hcross v.1 v.2 u.1 u.2 h.symm
  · simp

lemma disconnected_split [Nonempty A] {G : SimpleGraph A} (hG : ¬ G.Connected) :
    ∃ S : Set A, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v := by
  classical
  let a := Classical.choice (inferInstance : Nonempty A)
  have hb : ∃ b : A, ¬ G.Reachable a b := by
    by_contra h
    push Not at h
    exact hG (G.connected_iff_exists_forall_reachable.mpr ⟨a, h⟩)
  obtain ⟨b, hb⟩ := hb
  refine ⟨{v | G.Reachable a v}, ⟨a, SimpleGraph.Reachable.refl _⟩, ⟨b, hb⟩, ?_⟩
  exact fun u hu v hv had => hv (hu.trans had.reachable)

lemma connected_four
    (hthree : ∀ (B : Type) [Fintype B] (K : SimpleGraph B), MinD K 3 → ProdBound K 3)
    {G : SimpleGraph A} (hg : MinD G 4) (hbad : ¬ ProdBound G 4) : G.Connected := by
  classical
  letI : Nonempty A := min_nonempty hg (by omega)
  by_contra hG
  obtain ⟨S, hS, hT, hcross⟩ := disconnected_split hG
  letI : Nonempty S := hS.to_subtype
  letI : Nonempty (Sᶜ : Set A) := hT.to_subtype
  obtain ⟨g, hgm⟩ := min_exists (G.induce S)
  obtain ⟨h, hhm⟩ := min_exists (G.induce Sᶜ)
  have hp := min_pos hgm
  have hq := min_pos hhm
  let e := split_iso G S hcross
  have hsum := min_iso e (min_sum hgm hhm)
  have he : g + h = 4 := min_unique hsum hg
  have hleft : ProdBound (G.induce S) g := bound_small hthree hgm (by omega)
  have hright : ProdBound (G.induce Sᶜ) h := bound_small hthree hhm (by omega)
  have hb := bound_iso e (bound_sum hleft hright)
  exact hbad (he ▸ hb)

lemma connected_partner {G : SimpleGraph A} {m : ℕ} {H : SimpleGraph (Fin m)} {h : ℕ}
    (hb : Bad G H h)
    (hmin : ∀ k : ℕ, k < m → ∀ (K : SimpleGraph (Fin k)) (j : ℕ), ¬ Bad G K j) :
    H.Connected := by
  classical
  obtain ⟨hg, hh, D, hd, hlt⟩ := hb
  have hp : 0 < h := by omega
  letI : Nonempty (Fin m) := min_nonempty hh hp
  by_contra hH
  obtain ⟨S, hS, hT, hcross⟩ := disconnected_split hH
  obtain ⟨g, hgm⟩ := min_exists (H.induce S)
  obtain ⟨k, hkm⟩ := min_exists (H.induce Sᶜ)
  let e := split_iso H S hcross
  have hsum := min_iso e (min_sum hgm hkm)
  have he : g + k = h := min_unique hsum hh
  have hSc : Fintype.card S < m := by
    obtain ⟨x, hx⟩ := hT
    simpa using (Fintype.card_subtype_lt (p := fun x => x ∈ S) hx)
  have hTc : Fintype.card (Sᶜ : Set (Fin m)) < m := by
    obtain ⟨x, hx⟩ := hS
    have hnot : x ∉ Sᶜ := fun hn => hn hx
    exact (Fintype.card_subtype_lt (p := fun x => x ∈ Sᶜ) hnot).trans_eq (Fintype.card_fin m)
  let f := (box_iso (SimpleGraph.Iso.refl : G ≃g G) e.symm).trans
    (SimpleGraph.Iso.boxProdSumDistrib G (H.induce S) (H.induce Sᶜ))
  let E := D.image f
  have hE : Cov ((G.boxProd (H.induce S)).sum (G.boxProd (H.induce Sᶜ))) E univ := cov_iso f hd
  have hl := good_smaller_partner hmin (H.induce S) g hg hgm hSc E.toLeft (cov_sum_left E hE)
  have hr := good_smaller_partner hmin (H.induce Sᶜ) k hg hkm hTc E.toRight (cov_sum_right E hE)
  have hcard : E.card = D.card := card_image_of_injective _ f.injective
  have hparts := E.card_toLeft_add_card_toRight
  omega

lemma swapped_bad {B : Type} [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
    {g h : ℕ} (hg : MinD G g) (hh : MinD H h) (D : Finset (A × B))
    (hd : Cov (G.boxProd H) D univ) (hlt : D.card < g * h) : ¬ ProdBound H h := by
  classical
  intro hb
  let e := SimpleGraph.boxProdComm G H
  have hbound := hb A G g (D.image e) hg (cov_iso e hd)
  rw [card_image_of_injective _ e.injective, Nat.mul_comm h g] at hbound
  exact (not_le_of_gt hlt) hbound

abbrev Critical {B : Type} [Fintype B] (G : SimpleGraph B) (g : ℕ) : Prop :=
  ∀ u v : B, u ≠ v → ¬ G.Adj u v → MinD (G ⊔ SimpleGraph.edge u v) (g - 1)

abbrev Canonical : Prop := by
  classical
  exact ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (h : ℕ)
      (D : Finset (Fin n × Fin m)),
    MinD G 4 ∧ MinD H h ∧ Cov (G.boxProd H) D univ ∧ D.card < 4 * h ∧
    G.Connected ∧ Critical G 4 ∧
    (∀ P : Finset (Fin n), Pack G P → P.card ≤ 2) ∧ ¬ FracLe G 4 ∧
    (∀ x : Fin n, 4 ≤ (univ \ N G x).card) ∧
    9 ≤ n ∧ n ≠ 12 ∧ n ≠ 13 ∧ ¬ HasQuot G 4 ∧
    H.Connected ∧ Critical H h ∧ 4 ≤ h ∧
    (∀ Q : Finset (Fin m), Pack H Q → Q.card + 2 ≤ h) ∧ ¬ FracLe H h ∧ 2 * h + 1 ≤ m

lemma one_edge_cover {G : SimpleGraph A} {u v : A} (S : Finset A)
    (hS : Cov (G ⊔ SimpleGraph.edge u v) S univ) :
    ∃ T : Finset A, Cov G T univ ∧ T.card ≤ S.card + 1 := by
  classical
  by_cases hu : u ∈ S
  · refine ⟨insert v S, ?_, card_insert_le _ _⟩
    intro x hx
    by_cases hvx : x = v
    · exact ⟨v, mem_insert_self _ _, Or.inl hvx.symm⟩
    by_cases hux : x = u
    · exact ⟨u, mem_insert_of_mem hu, Or.inl hux.symm⟩
    obtain ⟨w, hw, hrel⟩ := hS x hx
    refine ⟨w, mem_insert_of_mem hw, ?_⟩
    rcases hrel with hrel | hrel
    · exact Or.inl hrel
    rcases hrel with hrel | hrel
    · exact Or.inr hrel
    rcases (SimpleGraph.edge_adj _ _ _ _).mp hrel with ⟨hrel, _⟩
    rcases hrel with ⟨_, h⟩ | ⟨_, h⟩
    · exact (hvx h).elim
    · exact (hux h).elim
  · refine ⟨insert u S, ?_, card_insert_le _ _⟩
    intro x hx
    by_cases hux : x = u
    · exact ⟨u, mem_insert_self _ _, Or.inl hux.symm⟩
    obtain ⟨w, hw, hrel⟩ := hS x hx
    refine ⟨w, mem_insert_of_mem hw, ?_⟩
    rcases hrel with hrel | hrel
    · exact Or.inl hrel
    rcases hrel with hrel | hrel
    · exact Or.inr hrel
    rcases (SimpleGraph.edge_adj _ _ _ _).mp hrel with ⟨hrel, _⟩
    rcases hrel with ⟨rfl, _⟩ | ⟨_, h⟩
    · exact (hu hw).elim
    · exact (hux h).elim

lemma one_edge_min {G : SimpleGraph A} {g k : ℕ} (hg : MinD G g)
    (u v : A) (hk : MinD (G ⊔ SimpleGraph.edge u v) k) : g ≤ k + 1 := by
  obtain ⟨S, hSc, hS⟩ := hk.1
  obtain ⟨T, hT, hTc⟩ := one_edge_cover S hS
  have := hg.2 ⟨T, rfl, hT⟩
  omega

lemma saturate (G : SimpleGraph A) (g : ℕ) (hg : MinD G g) :
    ∃ K : SimpleGraph A, G ≤ K ∧ MinD K g ∧
      ∀ u v : A, u ≠ v → ¬ K.Adj u v → MinD (K ⊔ SimpleGraph.edge u v) (g - 1) := by
  classical
  let S : Set (SimpleGraph A) := {K | G ≤ K ∧ MinD K g}
  obtain ⟨K, hK, hmax⟩ := S.toFinite.exists_maximal ⟨G, le_rfl, hg⟩
  refine ⟨K, hK.1, hK.2, ?_⟩
  intro u v huv hno
  obtain ⟨k, hk⟩ := min_exists (K ⊔ SimpleGraph.edge u v)
  have hup : k ≤ g := min_mono le_sup_left hK.2 hk
  have hlow : g ≤ k + 1 := one_edge_min hK.2 u v hk
  have hne : k ≠ g := by
    intro he
    subst k
    have hS : K ⊔ SimpleGraph.edge u v ∈ S := ⟨hK.1.trans le_sup_left, hk⟩
    have hle : K ⊔ SimpleGraph.edge u v ≤ K := hmax hS le_sup_left
    have had : (K ⊔ SimpleGraph.edge u v).Adj u v :=
      Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
    exact hno (hle had)
  have he : k = g - 1 := by omega
  exact he ▸ hk

lemma canonical
    (h12 : ∀ (B : Type) [Fintype B] (K : SimpleGraph B),
      Fintype.card B = 12 → MinD K 4 → ProdBound K 4)
    (h13 : ∀ (B : Type) [Fintype B] (K : SimpleGraph B),
      Fintype.card B = 13 → MinD K 4 → ProdBound K 4)
    (hf : ¬ FullFour) : Canonical := by
  classical
  obtain ⟨n, G₀, hg₀, hb₀, hsmall⟩ := minimal_left hf
  obtain ⟨G, hleG, hg, hcritG⟩ := saturate G₀ 4 hg₀
  have hbG : ¬ ProdBound G 4 := fun hb => hb₀ (bound_of_le hleG hb)
  have hconG : G.Connected := connected_four (fun _ _ _ => bound_three) hg hbG
  letI : Nonempty (Fin n) := min_nonempty hg (by omega)
  obtain ⟨m, H₀, h, hbH₀, hminH⟩ := minimal_partner hg hbG
  obtain ⟨_, hh₀, D, hd₀, hlt⟩ := hbH₀
  obtain ⟨H, hleH, hh, hcritH⟩ := saturate H₀ h hh₀
  have hd : Cov (G.boxProd H) D univ := cov_mono (box_mono le_rfl hleH) hd₀
  have hconH : H.Connected := connected_partner ⟨hg, hh, D, hd, hlt⟩ hminH
  have hbH : ¬ ProdBound H h := swapped_bad hg hh D hd hlt
  have hh4 : 4 ≤ h := by
    by_contra hlow
    exact hbH (real_small hh (by omega))
  letI : Nonempty (Fin m) := min_nonempty hh (by omega)
  have hn : 9 ≤ n := by
    simpa using order_floor hg (by omega) hconG hbG
  have hnot12 : n ≠ 12 := fun he => hbG (h12 (Fin n) G (by simpa using he) hg)
  have hnot13 : n ≠ 13 := fun he => hbG (h13 (Fin n) G (by simpa using he) hg)
  have hm : 2 * h + 1 ≤ m := by
    simpa using order_floor hh (by omega) hconH hbH
  refine ⟨n, m, G, H, h, D, hg, hh, hd, hlt, hconG, hcritG, ?_,
    fractional_elimination hg hbG, ?_, hn, hnot12, hnot13,
    quotient_elimination hbG hsmall, hconH, hcritH, hh4, ?_,
    fractional_elimination hh hbH, hm⟩
  · intro P hp
    have hc := packing_elimination hg (by omega) hbG P hp
    omega
  · intro x
    have hx := exterior_four hg hbG x
    convert hx using 1 <;> congr 1
    ext y
    simp only [mem_sdiff]
  · intro Q hQ
    exact packing_elimination hh (by omega) hbH Q hQ


end VizingReduction

theorem Conjectures.Vizing.DominationFourMinimalCounterexampleReduction : (by
  classical
  exact
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
      fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
    let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
      fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
    let crit : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∀ u v : A, u ≠ v → ¬ K.Adj u v →
        minD (K ⊔ SimpleGraph.edge u v) Finset.univ (k - 1)
    let fracLe : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∃ (a n : ℕ) (C : Fin n → Finset A), 0 < a ∧ n ≤ a * k ∧
        (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → K.Adj x y) ∧
        ∀ x : A, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card
    let hasQuot : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
      fun {A} _ K k => ∃ (m : ℕ), m < Fintype.card A ∧
        ∃ (F : SimpleGraph (Fin m)) (f : A → Fin m),
          minD F Finset.univ k ∧ Function.Surjective f ∧
          ∀ X : Finset A, X.card < k → ∀ v : Fin m,
            (∀ x : A, f x = v → ∃ u ∈ X, u = x ∨ K.Adj u x) →
            ∃ u ∈ X.image f, u = v ∨ F.Adj u v
    ¬ (∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
        (G : SimpleGraph V) (H : SimpleGraph W) (h : ℕ),
        minD G Finset.univ 4 → minD H Finset.univ h →
        ∀ D : Finset (V × W), cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card) →
    ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (h : ℕ)
        (D : Finset (Fin n × Fin m)),
      minD G Finset.univ 4 ∧ minD H Finset.univ h ∧
      cov (G.boxProd H) D Finset.univ ∧ D.card < 4 * h ∧
      G.Connected ∧ crit G 4 ∧
      (∀ P : Finset (Fin n), pack G P → P.card ≤ 2) ∧
      ¬ fracLe G 4 ∧
      (∀ x : Fin n, 4 ≤ (Finset.univ \ N G x).card) ∧
      9 ≤ n ∧ n ≠ 12 ∧ n ≠ 13 ∧ ¬ hasQuot G 4 ∧
      H.Connected ∧ crit H h ∧ 4 ≤ h ∧
      (∀ Q : Finset (Fin m), pack H Q → Q.card + 2 ≤ h) ∧
      ¬ fracLe H h ∧ 2 * h + 1 ≤ m) := by
  classical
  change ¬ VizingReduction.FullFour → VizingReduction.Canonical
  apply VizingReduction.canonical
  · intro B _ K ho hg W _ H h D hh hd
    exact Conjectures.Vizing.TwelveVertexRankFourAllPartners B K ho hg W H D (fun z => hd z (Finset.mem_univ _)) h
      (by simpa only [VizingReduction.MinD, VizingReduction.Cov, Finset.mem_univ, true_implies] using hh)
  · intro B _ K ho hg W _ H h D hh hd
    exact Conjectures.Vizing.ThirteenVertexFourAllPartners B K
      (by simpa only [VizingReduction.MinD, VizingReduction.Cov, Finset.mem_univ, true_implies] using hg)
      ho W H h
      (by simpa only [VizingReduction.MinD, VizingReduction.Cov, Finset.mem_univ, true_implies] using hh)
      D (fun z => hd z (Finset.mem_univ _))
