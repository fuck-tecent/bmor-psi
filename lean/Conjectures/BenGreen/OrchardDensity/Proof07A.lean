import Conjectures.BenGreen.OrchardDensity.Proof06E

noncomputable section
section
section SourceStraight
open Filter Topology Finset EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
variable {F : Family} {L a δ : ℝ} {S : Patches L a δ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def GraphPatch.Straight (P : GraphPatch F L a) : Prop :=
  ∀ i ∈ P.labels, ∀ x : ℝ, |x| ≤ 1 →
    P.slope i x = P.slope i 0 ∧ P.graph i x = P.slope i 0 * x + P.graph i 0
variable {Site Label : Type*} [Fintype Site] [Fintype Label]
    {atRole : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {m h : Label → ℝ}
namespace Blowup
variable (B : Blowup S atRole X m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def newX (B : Blowup S atRole X m) (n : ℕ) (e : Site) :=
  magnify (B.origin n) (B.scale n) ((S.patch n).loc (B.z e n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def newM (B : Blowup S atRole X m) (n : ℕ) (i : Label) :=
  (S.patch n).slope (B.i i n) 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def newH (B : Blowup S atRole X m) (n : ℕ) (i : Label) :=
  ((S.patch n).graph (B.i i n) 0 + B.newM n i * (B.origin n).1 - (B.origin n).2) / B.scale n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype Label] in
theorem realized (hs : ∀ n, (S.patch n).Straight) :
    ∀ᶠ n in U, Incident atRole (B.newX n) (B.newM n) (B.newH n) := by
  apply eventually_all.mpr
  intro e
  apply eventually_all.mpr
  intro r
  filter_upwards [B.site e,B.through e r] with n he ht
  obtain ⟨hl,hh⟩ := (S.patch n).through _ he r
  rw [ht] at hl hh
  rw [(hs n _ hl _ ((S.patch n).horiz _ he)).2] at hh
  simp only [newX,magnify,newH,newM,← hh]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype Label] [Fintype Site] in
theorem newM_limit (hs : ∀ n, (S.patch n).Straight)
    (hu : ∀ i, ∃ e r, atRole e r = i) (i : Label) :
    Tendsto (fun n => B.newM n i) U (𝓝 (m i)) := by
  obtain ⟨e,r,rfl⟩ := hu i
  apply (B.slope e r).congr'
  filter_upwards [B.site e,B.label (atRole e r)] with n he hl
  exact (hs n _ hl _ ((S.patch n).horiz _ he)).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype Label] in
theorem newH_limit (hs : ∀ n, (S.patch n).Straight)
    (hu : ∀ i, ∃ e r, atRole e r = i) (hi : Incident atRole X m h) (i : Label) :
    Tendsto (fun n => B.newH n i) U (𝓝 (h i)) := by
  obtain ⟨e,r,rfl⟩ := hu i
  rw [show h (atRole e r) = (X e).2 - m (atRole e r) * (X e).1 by linarith only [hi e r]]
  apply ((B.locY e).sub ((B.newM_limit hs hu _).mul (B.locX e))).congr'
  filter_upwards [B.realized hs] with n hn
  change (B.newX n e).2 - _ * (B.newX n e).1 = _
  rw [hn e r,add_sub_cancel_left]
end Blowup
end OrchardTriple.FiniteRank
end
end SourceStraight
section SourceDuality
open Finset EuclideanGeometry Filter
open scoped Classical
noncomputable section
namespace OrchardTriple.Plane
variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {a b c d z : (EuclideanSpace ℝ (Fin 2))} {t u v : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slope (t : ℝ) (a : (EuclideanSpace ℝ (Fin 2))) : ℝ := a 0 + t * a 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_eq (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slope_eq (hh : slope t a = slope t b) (hy : a 1 = b 1) : a = b :=
  point_eq (by rwa [slope,slope,hy,add_left_inj] at hh) hy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem generic (P : Finset (EuclideanSpace ℝ (Fin 2))) : ∃ t : ℝ, Set.InjOn (slope t) ↑P := by
  let D := (P ×ˢ P).image (fun z => (z.2 0 - z.1 0) / (z.1 1 - z.2 1))
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset D
  refine ⟨t,?_⟩
  intro a ha b hb h
  by_cases e : a 1 = b 1
  · exact slope_eq h e
  apply False.elim
  apply ht
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr e)).mpr
  unfold slope at h
  dsimp
  linarith only [h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem collinear (h : IsLine L) : Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
  collinear_iff_finrank_le_one.mpr (by rw [← AffineSubspace.direction_eq_vectorSpan]; exact le_of_eq h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem line_eq (h : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hn : a ≠ b) :
    L = line[ℝ,a,b] := by
  apply le_antisymm
  · intro p hp
    exact (collinear h).mem_affineSpan_of_mem_of_ne ha hb hp hn
  · apply affineSpan_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact ha
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hb
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem isLine_join (hn : a ≠ b) : IsLine line[ℝ,a,b] := by
  rw [IsLine,direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hn)
end OrchardTriple.Plane
end
end SourceDuality
section
open EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.Count
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pointsOn (P : Finset (EuclideanSpace ℝ (Fin 2))) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.filter (· ∈ L)).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def maxCollinear (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  sSup {m | ∃ L, IsLine L ∧ m ≤ pointsOn P L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem le_maxCollinear_iff (P : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) :
    m ≤ maxCollinear P ↔ ∃ L, IsLine L ∧ m ≤ pointsOn P L := by
  let S : Set ℕ := {n | ∃ L, IsLine L ∧ n ≤ pointsOn P L}
  have hb : BddAbove S := by
    refine ⟨P.card, ?_⟩
    rintro n ⟨L, -, hn⟩
    exact hn.trans (Finset.card_filter_le _ _)
  have he : S.Nonempty := by
    obtain ⟨a,b,hab⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin 2))
    exact ⟨0,_,Plane.isLine_join hab,Nat.zero_le _⟩
  constructor
  · intro hm
    obtain ⟨L,hL,hc⟩ := Nat.sSup_mem he hb
    exact ⟨L,hL,hm.trans hc⟩
  · exact fun h => le_csSup hb h
end OrchardTriple.Count
end
end
section SourcePopular
open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def links (X Y Z : Finset G) := (X ×ˢ Y).filter fun z => z.1 + z.2 ∈ Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def near (X Z : Finset G) (y : G) := X.filter fun x => x+y ∈ Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def common (Y Z : Finset G) (x u : G) := Y.filter fun y => x+y ∈ Z ∧ u+y ∈ Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def poor (Y Z : Finset G) (γ : ℝ) (x u : G) : Prop :=
  ((common Y Z x u).card : ℝ) < γ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badPairs (Y Z : Finset G) (γ : ℝ) (B : Finset G) :=
  (B ×ˢ B).filter fun z => poor Y Z γ z.1 z.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem poor_flip {x u : G} : poor Y Z γ x u ↔ poor Y Z γ u x := by
  have he : common Y Z x u = common Y Z u x := by simp [common,and_comm]
  rw [poor,he,poor]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem links_sum (X Y Z : Finset G) :
    ∑ y ∈ Y, ((near X Z y).card : ℝ) = (links X Y Z).card := by
  have he : ∑ y ∈ Y, (near X Z y).card = (links X Y Z).card := by
    unfold near links
    simp only [card_filter,sum_product]
    exact sum_comm
  exact_mod_cast he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem poor_sum (X Y Z : Finset G) (hγ : 0 ≤ γ) :
    ∑ y ∈ Y, ((badPairs Y Z γ (near X Z y)).card : ℝ) ≤ γ * (X.card:ℝ)^2 := by
  let W (y : G) := (X ×ˢ X).filter fun z =>
    y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2
  have hw (y) (hy : y ∈ Y) : badPairs Y Z γ (near X Z y) = W y := by
    ext z
    simp only [badPairs,near,W,mem_filter,mem_product,common,hy]
    tauto
  have hs : ∑ y ∈ Y, (W y).card = ∑ z ∈ X ×ˢ X,
      (Y.filter fun y => y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2).card := by
    unfold W
    simp only [card_filter]
    exact sum_comm
  have he : ∑ y ∈ Y, ((badPairs Y Z γ (near X Z y)).card : ℝ) =
      ∑ z ∈ X ×ˢ X, ((Y.filter fun y => y ∈ common Y Z z.1 z.2 ∧ poor Y Z γ z.1 z.2).card : ℝ) := by
    simp_rw [← Nat.cast_sum]
    rw [← hs]
    congr 1
    exact sum_congr rfl fun y hy => congrArg card (hw y hy)
  rw [he]
  refine le_trans (sum_le_sum (g := fun _ => γ) ?_) ?_
  · intro z _
    by_cases h : poor Y Z γ z.1 z.2
    · exact le_trans (Nat.cast_le.mpr (card_le_card (fun i hi => (mem_filter.mp hi).2.1)))
        (le_of_lt h)
    · simpa [h] using hγ
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem good_near {η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ) (ht : γ < ε*η)
    (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hd : 2*ε*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ B ⊆ X, ε*n ≤ B.card ∧ ((badPairs Y Z (γ*n) B).card:ℝ) ≤ η*(n:ℝ)^2 := by
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : (X.card:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
  have hb (y : G) (_ : y ∈ Y) :
      η*n*((near X Z y).card:ℝ) ≤ η*ε*(n:ℝ)^2 +
        ((badPairs Y Z (γ*n) (near X Z y)).card:ℝ) := by
    have hs : near X Z y ⊆ X := filter_subset _ _
    rcases lt_or_ge ((near X Z y).card:ℝ) (ε*n) with hl | hl
    · have h' := mul_le_mul_of_nonneg_left hl.le (show 0 ≤ η*(n:ℝ) by positivity)
      nlinarith
    · have h' := mul_le_mul_of_nonneg_left
        (show ((near X Z y).card:ℝ) ≤ n by exact_mod_cast (card_le_card hs).trans hx)
        (show 0 ≤ η*(n:ℝ) by positivity)
      linarith [h (near X Z y) hs hl,show 0 ≤ η*ε*(n:ℝ)^2 by positivity]
  have hs := sum_le_sum hb
  rw [← mul_sum,links_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have ha := mul_le_mul_of_nonneg_left hd (show 0 ≤ η*(n:ℝ) by positivity)
  have hc := (poor_sum X Y Z (show 0 ≤ γ*n by positivity)).trans
    (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have he := mul_le_mul_of_nonneg_right (show (Y.card:ℝ) ≤ n by exact_mod_cast hy)
    (show 0 ≤ η*ε*(n:ℝ)^2 by positivity)
  have hf := mul_lt_mul_of_pos_right ht (show 0 < (n:ℝ)^3 by positivity)
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def partners (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x : G) :=
  B.filter (poor Y Z γ x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def clean (Y Z : Finset G) (γ : ℝ) (B : Finset G) :=
  B.filter fun x => ((partners Y Z γ B x).card:ℝ) ≤ B.card/4
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem clean_card (hc : ((badPairs Y Z γ B).card:ℝ) ≤ (B.card:ℝ)^2 / 16) :
    (B.card:ℝ)/2 ≤ (clean Y Z γ B).card := by
  have he : ∑ x ∈ B, (partners Y Z γ B x).card = (badPairs Y Z γ B).card := by
    simp only [partners,badPairs,card_filter,sum_product]
  have hh (x : G) (hx : x ∈ B) :
      (B.card:ℝ) / 4 ≤ (partners Y Z γ B x).card +
        (if x ∈ clean Y Z γ B then (B.card:ℝ)/4 else 0) := by
    split_ifs with h
    · linarith
    · simp [clean,hx] at h
      linarith
  have hs := sum_le_sum hh
  have ht : B.filter (· ∈ clean Y Z γ B) = clean Y Z γ B := by ext; simp [clean]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum,he,
    ← sum_filter,ht,sum_const,nsmul_eq_mul] at hs
  by_contra! h
  have hb : (0:ℝ) < B.card := by linarith
  nlinarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def bridges (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x u : G) :=
  B \ (partners Y Z γ B x ∪ partners Y Z γ B u)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bridges_card {x u : G} (hx : x ∈ clean Y Z γ B) (hu : u ∈ clean Y Z γ B) :
    (B.card:ℝ)/2 ≤ (bridges Y Z γ B x u).card := by
  let S := partners Y Z γ B x
  let T := partners Y Z γ B u
  have hs : B.card ≤ (B \ (S ∪ T)).card + (S.card + T.card) := by
    calc
      _ ≤ ((B \ (S ∪ T)) ∪ (S ∪ T)).card :=
        card_le_card (by intro a ha; simp [ha])
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have ht : (B.card:ℝ) ≤ (bridges Y Z γ B x u).card +
      (((partners Y Z γ B x).card:ℝ) + (partners Y Z γ B u).card) := by exact_mod_cast hs
  linarith [(mem_filter.mp hx).2,(mem_filter.mp hu).2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem popular (hδ : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hd : δ*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ B ⊆ X, (δ/4)*n ≤ (clean Y Z (((δ/4)^3/4)*n) B).card ∧ (δ/4)*n ≤ (B.card:ℝ)/2 := by
  let r := δ/4
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨B,hB,hb,hc⟩ := good_near (ε := 2*r) (η := r^2/4) (γ := r^3/4)
    (by positivity) (by positivity) (by positivity) (by nlinarith [show 0 < r^3 by positivity])
    hn hx hy (by unfold r; linarith :
      2*(2*r)*(n:ℝ)^2 ≤ (links X Y Z).card)
  have he : r^2/4*(n:ℝ)^2 ≤ (B.card:ℝ)^2/16 := by
    have := pow_le_pow_left₀ (by positivity) hb 2
    linarith
  have hl : r*n ≤ (B.card:ℝ)/2 := by linarith
  exact ⟨B,hB,hl.trans (clean_card (hc.trans he)),hl⟩
end OrchardTriple.Additive
end
end SourcePopular
section SourceDifference
open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def paths (Y Z : Finset G) (γ : ℝ) (B : Finset G) (x u : G) :=
  (bridges Y Z γ B x u).sigma
    (fun z => common Y Z x z ×ˢ common Y Z u z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem paths_card (hγ : 0 ≤ γ) {x u : G} (hx : x ∈ clean Y Z γ B)
    (hu : u ∈ clean Y Z γ B) :
    (B.card:ℝ)/2*γ^2 ≤ (paths Y Z γ B x u).card := by
  rw [paths,card_sigma,Nat.cast_sum]
  refine le_trans (mul_le_mul_of_nonneg_right (bridges_card hx hu) (sq_nonneg γ)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hb,hp⟩ := mem_sdiff.mp hz
  have ht : γ ≤ ((common Y Z x z).card:ℝ) := le_of_not_gt (fun h =>
    hp (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,h⟩))))
  have ht' : γ ≤ ((common Y Z u z).card:ℝ) := le_of_not_gt (fun h =>
    hp (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hb,h⟩))))
  rw [card_product,Nat.cast_mul,sq]
  exact mul_le_mul ht ht' hγ (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def delta (t : G × G × G × G) := t.1 - t.2.1 + t.2.2.1 - t.2.2.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pack (x u : G) (q : Σ _ : G, G × G) : G × G × G × G :=
  (x + q.2.1, q.1 + q.2.1, q.1 + q.2.2, u + q.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq G] in
theorem pack_inj (x u : G) : Function.Injective (pack x u) := by
  rintro ⟨z,y,v⟩ ⟨z',y',v'⟩ h
  simp only [pack,Prod.mk.injEq,add_right_inj] at h
  obtain ⟨rfl,hz,_,rfl⟩ := h
  rw [add_right_cancel hz]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pack_into {x u : G} :
    (paths Y Z γ B x u).card ≤
      ((Z ×ˢ Z ×ˢ Z ×ˢ Z).filter fun t => delta t = x-u).card := by
  refine card_le_card_of_injOn (pack x u) ?_ (pack_inj x u).injOn
  rintro ⟨z,y,v⟩ h
  obtain ⟨_,hp⟩ := mem_sigma.mp h
  obtain ⟨hy,hv⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := (mem_filter.mp hy).2
  obtain ⟨hc,hd⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_product.mpr ⟨hd,hc⟩⟩⟩,
    by simp only [delta,pack]; abel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem differences_card (hγ : 0 ≤ γ) (he : A = clean Y Z γ B) :
    ((A-A).card:ℝ) * ((B.card:ℝ)/2*γ^2) ≤ (Z.card:ℝ)^4 := by
  let T := Z ×ˢ Z ×ˢ Z ×ˢ Z
  have hs : ∑ d ∈ A-A, (T.filter fun t => delta t = d).card ≤ T.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun d => ((T.filter fun t => delta t = d).card:ℝ)) ?_) ?_
  · intro d hd
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_sub.mp hd
    rw [he] at hx hu
    exact (paths_card hγ hx hu).trans (Nat.cast_le.mpr pack_into)
  · rw [← Nat.cast_sum]
    refine le_trans (Nat.cast_le.mpr hs) ?_
    unfold T
    simp only [card_product,Nat.cast_mul]
    exact le_of_eq (by ring)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem difference_growth (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hn : 0 < n)
    (hz : Z.card ≤ n) (ha : r*n ≤ (A.card:ℝ)) (hb : r*n ≤ (B.card:ℝ)/2)
    (he : A = clean Y Z (s*n) B) :
    ((A-A).card:ℝ) ≤ (1/(r^2*s^2))*(A.card:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj : (Z.card:ℝ)^4 ≤ (n:ℝ)^4 := by gcongr
  have hg := differences_card (by positivity) he
  have hu : ((A-A).card:ℝ)*(r*n*(s*n)^2) ≤ (n:ℝ)^4 :=
    le_trans (by gcongr) (hg.trans hj)
  apply le_of_mul_le_mul_right _ (show 0 < r*n*(s*n)^2 by positivity)
  refine hu.trans ?_
  calc
    _ = (1/(r^2*s^2)*(r*n))*(r*n*(s*n)^2) := by field_simp
    _ ≤ _ := by gcongr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def growth (δ : ℝ) := max 1 (1/((δ/4)^2*((δ/4)^3/4)^2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_growth (hδ : 0 < δ) (hn : 0 < n) (hx : X.card ≤ n) (hy : Y.card ≤ n)
    (hz : Z.card ≤ n) (hd : δ*(n:ℝ)^2 ≤ (links X Y Z).card) :
    ∃ A ⊆ X, (δ/4)*n ≤ (A.card:ℝ) ∧ ((A-A).card:ℝ) ≤ growth δ*A.card := by
  obtain ⟨B,hB,ha,hb⟩ := popular hδ hn hx hy hd
  refine ⟨_,(filter_subset _ _).trans hB,ha,?_⟩
  exact (difference_growth (δ/4) ((δ/4)^3/4) (by positivity) (by positivity) hn hz ha hb rfl).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
end OrchardTriple.Additive
end
end SourceDifference
section SourceMultiples
open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem difference_cover (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (l : ℕ) (j : Fin l) :
    ∃ F : Finset G, F.card ≤ ⌈K^l⌉₊ ∧ ∀ x : A, ∃ t : F, j.val • x.val - t.val ∈ A-A := by
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hr := (div_le_iff₀ hn).mpr h
  have hp := NNRat.cast_mono (K := ℝ) (pluennecke_ruzsa_inequality_nsmul_sub ha A (j.val+1))
  push_cast at hp
  have he : (((j.val • A)+A).card:ℝ) ≤ K^l*A.card := by
    rw [← succ_nsmul]
    exact hp.trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hr _).trans (pow_le_pow_right₀ hK j.isLt))
        hn.le)
  obtain ⟨F,_,hf,hs⟩ := ruzsa_covering_add ha he
  refine ⟨F,Nat.cast_le.mp (hf.trans (Nat.le_ceil _)),?_⟩
  intro x
  obtain ⟨t,ht,u,hu,hu'⟩ := mem_add.mp (hs (nsmul_mem_nsmul x.property))
  exact ⟨⟨t,ht⟩,by simp only [← hu',add_sub_cancel_left]; exact hu⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_diff {x y t : G} (hx : x-t ∈ A-A) (hy : y-t ∈ A-A) :
    x-y ∈ (2:ℕ) • A - (2:ℕ) • A := by
  obtain ⟨a,ha,b,hb,hx⟩ := mem_sub.mp hx
  obtain ⟨c,hc,d,hd,hy⟩ := mem_sub.mp hy
  rw [two_nsmul]
  refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,ha,_,hd,rfl⟩,_,mem_add.mpr ⟨_,hc,_,hb,rfl⟩,?_⟩
  calc
    _ = (a-b) - (c-d) := by abel
    _ = x-y := by rw [hx,hy]; abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem progression (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (l : ℕ) (hl : ⌈K^l⌉₊ ^ l < A.card) :
    ∃ d : G, d ≠ 0 ∧ ∀ j < l, j • d ∈ (2:ℕ) • A - (2:ℕ) • A := by
  choose F hf ht using difference_cover ha hK h l
  choose f hmem using ht
  have hc : Fintype.card ((j : Fin l) → ↥(F j)) < Fintype.card A := by
    rw [Fintype.card_pi,Fintype.card_coe]
    simp_rw [Fintype.card_coe]
    refine lt_of_le_of_lt ?_ hl
    have := prod_le_prod' (s := (univ : Finset (Fin l))) (fun j _ => hf j)
    simpa using this
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : A => fun j => f j x) hc
  refine ⟨x.val-y.val,sub_ne_zero.mpr (fun h => hne (Subtype.ext h)),?_⟩
  intro i hi
  let j : Fin l := ⟨i,hi⟩
  have hxy : f j x = f j y := congrFun he j
  have hy := hmem j y
  rw [← hxy] at hy
  rw [smul_sub]
  exact pair_diff (hmem j x) hy
end OrchardTriple.Additive
end
end SourceMultiples
section SourceRestriction
open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {X Y Z A B : Finset G} {n k : ℕ} {ε γ δ K : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Thin (A : Finset G) (k : ℕ) :=
  ∀ x d : G, d ≠ 0 → ∀ S : Finset ℕ, (∀ j ∈ S, x - j • d ∈ A) → S.card ≤ k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq G] in
theorem Thin.mono (h : Thin X k) (ha : A ⊆ X) : Thin A k :=
  fun x d hd S hs => h x d hd S (fun j hj => ha (hs j hj))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fibre_card (ha : Thin A k) (l : ℕ) {d : G} (hd : d ≠ 0) (x : G) :
    ((A ×ˢ range l).filter (fun t => t.1 + t.2 • d = x)).card ≤ k := by
  let T := (A ×ˢ range l).filter (fun t => t.1 + t.2 • d = x)
  have he : Set.InjOn Prod.snd (T : Set (G × ℕ)) := by
    rintro ⟨a,j⟩ h ⟨b,i⟩ h' (hij : j = i)
    subst i
    have hu : a + j • d = x := (mem_filter.mp h).2
    have hv : b + j • d = x := (mem_filter.mp h').2
    exact Prod.ext (add_right_cancel (hu.trans hv.symm)) rfl
  change T.card ≤ k
  rw [← card_image_of_injOn he]
  refine ha x d hd _ ?_
  intro j hj
  obtain ⟨⟨a,i⟩,ht,rfl⟩ := mem_image.mp hj
  have hx : a + i • d = x := (mem_filter.mp ht).2
  rw [← hx,add_sub_cancel_right]
  exact (mem_product.mp (mem_filter.mp ht).1).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem add_progression (ha : Thin A k) {d : G} (hd : d ≠ 0) {l : ℕ}
    (hp : ∀ j < l, j • d ∈ (2:ℕ) • A - (2:ℕ) • A) :
    A.card * l ≤ k * ((3:ℕ) • A - (2:ℕ) • A).card := by
  have ht (t : G × ℕ) (ht : t ∈ A ×ˢ range l) :
      t.1 + t.2 • d ∈ (3:ℕ) • A - (2:ℕ) • A := by
    obtain ⟨ha,hj⟩ := mem_product.mp ht
    obtain ⟨u,hu,v,hv,he⟩ := mem_sub.mp (hp _ (mem_range.mp hj))
    rw [show (3:ℕ) • A = (2:ℕ) • A + A from succ_nsmul A 2]
    exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hu,_,ha,rfl⟩,_,hv,by rw [← he]; abel⟩
  have hh := card_le_mul_card_image_of_maps_to ht k (fun x _ => fibre_card ha l hd x)
  simpa only [card_product,card_range] using hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bounded (ha : A.Nonempty) (hK : 1 ≤ K) (h : ((A-A).card:ℝ) ≤ K*A.card)
    (ht : Thin A k) {l : ℕ} (hl : (k:ℝ)*K^5 < l) :
    A.card ≤ ⌈K^l⌉₊ ^ l := by
  by_contra! hsize
  obtain ⟨d,hd,hp⟩ := progression ha hK h l hsize
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have hh : (A.card:ℝ)*l ≤ (k:ℝ)*((3:ℕ) • A - (2:ℕ) • A).card :=
    by exact_mod_cast add_progression ht hd hp
  have hg := NNRat.cast_mono (K := ℝ)
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A 3 2)
  push_cast at hg
  have hu : (((3:ℕ) • A - (2:ℕ) • A).card:ℝ) ≤ K^5 * A.card :=
    hg.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn).mpr h) 5) hn.le)
  linarith [hh.trans (mul_le_mul_of_nonneg_left hu (by positivity)),
    mul_lt_mul_of_pos_left hl hn]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem restriction (k : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (X Y Z : Finset G),
      X.card ≤ n → Y.card ≤ n → Z.card ≤ n → Thin X k →
      ((links X Y Z).card:ℝ) < δ*(n:ℝ)^2 := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((k:ℝ)*(growth δ)^5)
  let b := ⌈(growth δ)^l⌉₊ ^ l
  obtain ⟨N,hN⟩ := exists_nat_gt ((b:ℝ)/(δ/4))
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  intro n hn G _ _ X Y Z hx hy hz ht
  by_contra! h
  have hn' : 0 < n := by omega
  obtain ⟨A,hA,hlo,hhi⟩ := small_growth hδ hn' hx hy hz h
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  have ha : A.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0 < δ/4*n by positivity).trans_le hlo))
  have hs : A.card ≤ b := bounded ha (le_max_left _ _) hhi (ht.mono hA) hl
  have hn0 : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hc := (div_lt_iff₀ (by positivity)).mp (hN.trans_le hn0)
  linarith [show (A.card:ℝ) ≤ b by exact_mod_cast hs]
end OrchardTriple.Additive
end
end SourceRestriction
section SourcePencils
open Finset Filter EuclideanGeometry OrchardTriple.Count
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Homogeneous
open OrchardTriple.Additive
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev V := ℝ × (EuclideanSpace ℝ (Fin 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def point (x : V) : (EuclideanSpace ℝ (Fin 2)) := x.1⁻¹ • x.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def represent (w : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) : V := (w,w • p)
variable {a b c d : V} {s t : ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))} {X : Finset V} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_rep (hs : s ≠ 0) (p : (EuclideanSpace ℝ (Fin 2))) : point (represent s p) = p := by
  simp [point,represent,smul_smul,hs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem point_mem (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) (hc : c.1 ≠ 0)
    (he : c = s • a + t • b) : point c ∈ line[ℝ,point a,point b] := by
  have he₁ : c.1 = s*a.1 + t*b.1 := by rw [he]; rfl
  have he₂ : c.2 = s • a.2 + t • b.2 := by rw [he]; rfl
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t*b.1/c.1,?_⟩
  have h₁ : (1-t*b.1/c.1)*a.1⁻¹ = c.1⁻¹*s := by field_simp; linarith
  have h₂ : (t*b.1/c.1)*b.1⁻¹ = c.1⁻¹*t := by field_simp
  rw [AffineMap.lineMap_apply_module,point,point,point,he₂,smul_add]
  simp only [smul_smul,h₁,h₂]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem same_progression (x d : V) {i j : ℕ} (hne : i ≠ j) (l : ℕ) :
    ∃ s t : ℝ, x-l • d = s • (x-i • d) + t • (x-j • d) := by
  let t := ((l:ℝ)-i)/((j:ℝ)-i)
  have he : t*((j:ℝ)-i) = (l:ℝ)-i :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast hne.symm))
  refine ⟨1-t,t,?_⟩
  have ht : (l:ℝ) = (1-t)*i + t*j := by linarith
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  rw [ht]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Represents (P : Finset (EuclideanSpace ℝ (Fin 2))) (X : Finset V) : Prop where
  regular : ∀ x ∈ X, x.1 ≠ 0
  hit : ∀ x ∈ X, point x ∈ P
  inj : Set.InjOn point ↑X
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Represents.thin (h : Represents P X) (hk : maxCollinear P ≤ k) :
    Thin X (k+1) := by
  intro x d hd S hs
  rcases le_or_gt S.card 1 with hm | hm
  · omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hm
  let f (l : ℕ) : V := x-l • d
  let g (l : ℕ) := point (f l)
  have hinj : Set.InjOn g ↑S := by
    intro i hi j hj he
    have hu := sub_right_inj.mp (h.inj (hs i hi) (hs j hj) he)
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_left_inj hd] at hu
    exact_mod_cast hu
  let L := line[ℝ,g i,g j]
  have hl : IsLine L :=
    Plane.isLine_join (fun he => hij (hinj hi hj he))
  have hm : S.card ≤ pointsOn P L := by
    unfold pointsOn
    refine card_le_card_of_injOn g ?_ hinj
    intro l hl
    obtain ⟨s,t,he⟩ := same_progression x d hij l
    exact mem_filter.mpr ⟨h.hit _ (hs _ hl),point_mem (h.regular _ (hs _ hi))
      (h.regular _ (hs _ hj)) (h.regular _ (hs _ hl)) he⟩
  exact ((le_maxCollinear_iff _ _).mpr ⟨L,hl,hm⟩).trans (hk.trans (Nat.le_succ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reps (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) :=
  (P.filter (fun p => w p ≠ 0)).image (fun p => represent (w p) p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem represents (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) : Represents P (reps P w) := by
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hp).2
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [point_rep (mem_filter.mp hp).2]
    exact (mem_filter.mp hp).1
  · intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [point_rep (mem_filter.mp hp).2,point_rep (mem_filter.mp hq).2] at he
    rw [he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reps_card (P : Finset (EuclideanSpace ℝ (Fin 2))) (w : (EuclideanSpace ℝ (Fin 2)) → ℝ) : (reps P w).card ≤ P.card :=
  card_image_le.trans (card_filter_le _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reps_mem {p : (EuclideanSpace ℝ (Fin 2))} {w : (EuclideanSpace ℝ (Fin 2)) → ℝ} (hp : p ∈ P) (hw : w p ≠ 0) :
    represent (w p) p ∈ reps P w :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hw⟩,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rep_smul (t : ℝ) (s : ℝ) (p : (EuclideanSpace ℝ (Fin 2))) :
    t • represent s p = represent (t*s) p := by
  simp [represent,Prod.smul_mk,smul_smul]
end OrchardTriple.Homogeneous
end
end SourcePencils
section SourceWeights
open Finset Filter EuclideanGeometry OrchardTriple.Count
open scoped Classical Pointwise
noncomputable section
namespace OrchardTriple.Homogeneous
open OrchardTriple.Additive
variable {ι : Type*} {x y z : ι → V} {E : Finset ι} {t u : ℝ} {k n : ℕ} {δ : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def compatible (x y z : ι → V) (e : ι) (q : ℝ × ℝ) :=
  q.1 ≠ 0 ∧ x e + q.1 • y e = q.2 • z e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_subset {D : Finset ι} {q : ℝ × ℝ} (hd : D ⊆ E)
    (hi : Set.InjOn (fun e => (x e,y e)) ↑E)
    (he : ∀ e ∈ D, compatible x y z e q) :
    D.card ≤ (links (E.image x) ((E.image y).image (q.1 • ·))
      ((E.image z).image (q.2 • ·))).card := by
  refine card_le_card_of_injOn (fun e => (x e,q.1 • y e)) ?_ ?_
  · intro e hu
    have hh := hd hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem x hh,
      mem_image_of_mem _ (mem_image_of_mem y hh)⟩,
      (he e hu).2.symm ▸ (mem_image_of_mem _ (mem_image_of_mem z hh))⟩
  · intro e hu e' hu' heq
    have hh : q.1 • y e = q.1 • y e' := congrArg Prod.snd heq
    have hx : x e = x e' := congrArg Prod.fst heq
    exact hi (hd hu) (hd hu') (Prod.ext hx
      (smul_right_injective V (he _ hu).1 hh))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_coefficients (k : ℕ) (hδ : 0 < δ) (F : Finset (ℝ × ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} (E : Finset ι) (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (x y z : ι → V), (E.image x).card ≤ n → (E.image y).card ≤ n →
      (E.image z).card ≤ n → Represents P (E.image x) → maxCollinear P ≤ k →
      Set.InjOn (fun e => (x e,y e)) ↑E → (∀ e ∈ E, ∃ q ∈ F, compatible x y z e q) →
      (E.card:ℝ) < δ*(n:ℝ)^2 := by
  let η := δ / (F.card+1:ℝ)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [restriction (k+1) hη,eventually_gt_atTop 0] with n hn hn'
  intro ι E P x y z hx hy hz hp hk hi hh
  let D (q : ℝ × ℝ) := E.filter (fun e => compatible x y z e q)
  have hD (q : ℝ × ℝ) (_ : q ∈ F) : ((D q).card:ℝ) ≤ η*(n:ℝ)^2 := by
    have h' := count_subset (D := D q) (q := q) (z := z) (filter_subset _ _) hi
      (fun e he => (mem_filter.mp he).2)
    exact (Nat.cast_le.mpr h').trans ((hn (E.image x) _ _ hx
      (card_image_le.trans hy) (card_image_le.trans hz) (hp.thin hk)).le)
  have he : E ⊆ F.biUnion D := by
    intro e he
    obtain ⟨q,hq,hu⟩ := hh _ he
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨he,hu⟩⟩
  have hc : (E.card:ℝ) ≤ ∑ q ∈ F, ((D q).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)
  have hb := hc.trans (sum_le_sum hD)
  rw [sum_const,nsmul_eq_mul] at hb
  have hh' : η * (F.card+1:ℝ) = δ := div_mul_cancel₀ _ (by positivity)
  have hl := congrArg (fun r : ℝ => r*(n:ℝ)^2) hh'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  linarith [show 0 < η*(n:ℝ)^2 by positivity]
end OrchardTriple.Homogeneous
end
end SourceWeights
section SourceReal
open Finset Filter EuclideanGeometry OrchardTriple.Count
open scoped Classical
noncomputable section
namespace OrchardTriple
open Homogeneous FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def RepresentsLabels (L : Finset (EuclideanSpace ℝ (Fin 2))) (m h : (EuclideanSpace ℝ (Fin 2)) → ℝ) :=
  ∃ x y z : V, ∀ i ∈ L, ∃ t : ℝ, t ≠ 0 ∧ represent t i = x + m i • y + h i • z
variable {F : Family} {k : ℕ} {a L δ : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure FiniteRank.GraphPatch.Real (P : GraphPatch F L a) (k : ℕ) : Prop where
  straight : P.Straight
  cap : maxCollinear F.points ≤ k
  projects : RepresentsLabels P.labels (fun i => P.slope i 0) (fun i => P.graph i 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FiniteRank.Patches.Real (S : Patches L a δ) (k : ℕ) :=
  ∀ n : ℕ, (S.patch n).Real k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem collinear_le {P R : Finset (EuclideanSpace ℝ (Fin 2))} (h : R ⊆ P) :
    maxCollinear R ≤ maxCollinear P := by
  obtain ⟨L,hl,hh⟩ := (le_maxCollinear_iff R _).mp (le_refl _)
  exact (le_maxCollinear_iff P _).mpr ⟨L,hl,hh.trans (card_le_card (filter_subset_filter _ h))⟩
end OrchardTriple
end
end SourceReal
section SourceEmbedding
open Finset Filter EuclideanGeometry OrchardTriple.Count
open scoped Classical
noncomputable section
namespace OrchardTriple
open Homogeneous FiniteRank
namespace FiniteRank
open Arrays
variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Model (A : Site → Fin 3 → Label) (m : Label → ℝ) (k : ℕ) (R : Label → V) : Prop where
  regular : ∀ i, (R i).1 ≠ 0
  faithful : Function.Injective (point ∘ R)
  bound : ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), maxCollinear P ≤ k ∧ ∀ i, point (R i) ∈ P
  pairs : ∀ i j : Fin 3, i ≠ j → Function.Injective fun e => (A e i,A e j)
  linear : ∀ e r, R (A e r) =
    (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem GraphPatch.unique_pair {P : GraphPatch F L a} (hp : P.Straight)
    {e f : (EuclideanSpace ℝ (Fin 2))} (he : e ∈ F.centers) (hf : f ∈ F.centers)
    {i j : Fin 3} (hi : i ≠ j) (hu : port F i e = port F i f) (hv : port F j e = port F j f) :
    e = f := by
  have hh (z) (hz : z ∈ F.centers) (i : Fin 3) :
      (P.loc z).2 = P.slope (port F i z) 0 * (P.loc z).1 + P.graph (port F i z) 0 := by
    obtain ⟨hl,ht⟩ := P.through z hz i
    exact ht.symm.trans (hp _ hl _ (P.horiz _ hz)).2
  have h₁ := hh e he i
  have h₂ := hh e he j
  rw [hu] at h₁
  rw [hv] at h₂
  have ht := P.pos.trans_le (P.transverse f hf f hf i j hi)
  rw [(hp _ (P.through f hf i).1 _ (P.horiz _ hf)).1,
      (hp _ (P.through f hf j).1 _ (P.horiz _ hf)).1] at ht
  have hx : (P.loc e).1 = (P.loc f).1 := by
    apply mul_left_cancel₀ (abs_pos.mp ht)
    linear_combination -h₁ + h₂ + hh f hf i - hh f hf j
  exact P.inj he hf (Prod.ext hx (by rw [h₁,hx,hh f hf i]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Blowup.unique_pair (B : Blowup S A X m) (hs : ∀ n, (S.patch n).Straight)
    {i j : Fin 3} (hi : i ≠ j) : Function.Injective fun e => (A e i,A e j) := by
  intro e f heq
  by_contra hn
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    ((B.sepSite e f hn).and ((B.site e).and ((B.site f).and ((B.through e i).and
      ((B.through e j).and ((B.through f i).and (B.through f j))))))).exists
  apply h₀
  exact GraphPatch.unique_pair (hs n) h₁ h₂ hi
    (by rw [h₃,h₅,show A e i = A f i from congrArg Prod.fst heq])
    (by rw [h₄,h₆,show A e j = A f j from congrArg Prod.snd heq])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem combo (ht : ∀ e, Function.Injective (m ∘ A e)) (x y z : V)
    {u v w : Label → ℝ} (hu : u ∈ redrawings A m) (hv : v ∈ redrawings A m)
    (hw : w ∈ redrawings A m)
    (hr : ∀ i, R i = u i • x + v i • y + w i • z) (e : Site) (r : Fin 3) :
    R (A e r) = (1-weight A m e r) • R (A e 0) + weight A m e r • R (A e 1) := by
  rw [hr,hr,hr,weight_eq ht hu,weight_eq ht hv,weight_eq ht hw]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Blowup.frame_coefs (B : Blowup S A X m) (n : ℕ)
    (hb : Liftable A m (B.newM n) (B.newH n)) (x y z : V)
    (f : Label → V)
    (hf : ∀ l, f l = x + (S.patch n).slope (B.i l n) 0 • y +
      (S.patch n).graph (B.i l n) 0 • z) :
    ∃ b ∈ redrawings A m, (∀ l, b l ≠ 0) ∧
      B.newM n*b ∈ redrawings A m ∧ B.newH n*b ∈ redrawings A m ∧ ∀ l, b l • f l =
      b l • (x + (B.origin n).2 • z) +
      (B.newM n*b) l • (y - (B.origin n).1 • z) +
      (B.newH n*b) l • (B.scale n • z) := by
  obtain ⟨u,hu,hn,hm,hh⟩ := hb
  refine ⟨u,hu,hn,hm,hh,?_⟩
  intro l
  have he : (S.patch n).graph (B.i l n) 0 =
      B.newH n l * B.scale n - B.newM n l * (B.origin n).1 + (B.origin n).2 := by
    rw [newH,div_mul_cancel₀ _ (B.positive _).ne',newM]
    ring
  rw [hf,he,Pi.mul_apply,Pi.mul_apply,show (S.patch n).slope (B.i l n) 0 = B.newM n l from rfl]
  module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Blowup.model [Fintype Site] [Fintype Label] (B : Blowup S A X m)
    (hr : S.Real k) (hu : ∀ i, ∃ e r, A e r = i) (hi : Incident A X m h)
    (hg : GeneratedOne A X m h) (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∃ R : Label → V, Model A m k R := by
  have hs : ∀ n, (S.patch n).Straight := fun n => (hr n).straight
  have hl := exact_projection hi hg B.newX B.newM B.newH B.loc
    (B.newM_limit hs hu) (B.newH_limit hs hu hi) (B.realized hs)
  have he : ∀ᶠ n in U, Function.Injective (fun i => B.i i n) := by
    have hh (i j) : ∀ᶠ n in U, B.i i n = B.i j n → i = j := by
      by_cases h : i = j
      · exact .of_forall fun _ _ => h
      · exact (B.sepLabel i j h).mono fun _ hn he => (hn he).elim
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with n hn
    exact fun i j => hn i j
  obtain ⟨n,hL,hj,hl⟩ := (hl.and (he.and (eventually_all.mpr B.label))).exists
  obtain ⟨x,y,z,hh⟩ := (hr n).projects
  choose t hn he using (fun i => hh _ (hl i))
  let f (i : Label) := represent (t i) (B.i i n)
  obtain ⟨b,hb,hb',hm,hh',hb''⟩ := B.frame_coefs n hL x y z f he
  let R (i : Label) := b i • f i
  have hp (i : Label) : point (R i) = B.i i n := by
    unfold R f
    rw [rep_smul,
      point_rep (mul_ne_zero (hb' _) (hn _))]
  refine ⟨R,fun i => mul_ne_zero (hb' _) (hn _),?_,⟨(S.fam n).points,(hr n).cap,?_⟩,
    fun _ _ he => B.unique_pair hs he,combo ht _ _ _ hb hm hh' hb''⟩
  · intro i j h
    apply hj
    exact (hp i).symm.trans (h.trans (hp j))
  · intro i
    rw [hp]
    exact (S.patch n).subset (hl i)
end FiniteRank
end OrchardTriple
end
end SourceEmbedding
section SourceAtom
open Finset Filter EuclideanGeometry OrchardTriple.Count
open scoped Classical
noncomputable section
namespace OrchardTriple
open Homogeneous FiniteRank
namespace FiniteRank
open Arrays
variable {F : Family} {k : ℕ} {a L δ : ℝ} {S : Patches L a δ}
    {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {R : Label → V}
namespace Infinity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Exactly (A : Site → Fin 3 → Label) (y : Label → ℝ) (w : Fin 3) (e : Site) : Prop :=
  y (A e w) = 0 ∧ ∀ j, j ≠ w → y (A e j) ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaled (R : Label → V) (y : Label → ℝ) (a : Label) := (y a)⁻¹ • R a
variable {E : Finset Site} {P : Finset (EuclideanSpace ℝ (Fin 2))} {y : Label → ℝ} {w : Fin 3} {r : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_point {i : Label} (hy : y i ≠ 0) : point (scaled R y i) = point (R i) :=
  by simp [point,scaled,smul_smul,hy]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_inj (hR : Model A m k R) {i j : Label} (hi : y i ≠ 0) (hj : y j ≠ 0)
    (he : scaled R y i = scaled R y j) : i = j :=
  hR.faithful (show point (R i) = point (R j) by
    rw [← scaled_point hi,← scaled_point hj,he])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem scaled_rep (hR : Model A m k R) (hp : ∀ i, point (R i) ∈ P)
    {f : Site → Label} (hy : ∀ e ∈ E, y (f e) ≠ 0) :
    Represents P (E.image (scaled R y ∘ f)) := by
  constructor
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mul_ne_zero (inv_ne_zero (hy e he)) (hR.regular _)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    rw [Function.comp_apply,scaled_point (hy e he)]
    exact hp _
  · intro x hx z hz he
    obtain ⟨e,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hv,rfl⟩ := mem_image.mp hz
    simp only [Function.comp_apply,scaled_point (hy _ hu),scaled_point (hy _ hv)] at he
    exact congrArg (scaled R y) (hR.faithful he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem image_bound [Fintype Label] (E : Finset Site) (g : Label → V) (f : Site → Label) :
    (E.image (g ∘ f)).card ≤ Fintype.card Label := by
  rw [← image_image]
  exact card_image_le.trans (card_le_univ _)
end Infinity
end FiniteRank
end OrchardTriple
end
end SourceAtom
end
section
noncomputable section
section
namespace RC.Net
open Finset Metric
open scoped Classical
variable {V : Type*} [NormedAddCommGroup V]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Separated {A : Type} (P : Finset A) (v : A → V) (r : A → ℝ) :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → r i ≤ dist (v i) (v j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Packing (V : Type*) [NormedAddCommGroup V] (D : ℝ) (K : ℕ) :=
  ∀ {A : Type} (P : Finset A) (v : A → V) (r : A → ℝ) (x : V) (t : ℝ),
    0 ≤ t → Separated P v r →
    (∀ i ∈ P, 0 < r i ∧ t ≤ r i ∧ dist (v i) x ≤ r i + D*t) → P.card ≤ K
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] {D : ℝ} (hd : 0 ≤ D) : ∃ K : ℕ, Packing V D K := by
  let δ := (1+D)⁻¹
  have he : 0 < δ := by unfold δ; positivity
  obtain ⟨B,_,hb,hB⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : V) 1) (half_pos he)
  refine ⟨hb.toFinset.card, ?_⟩
  intro A P v r x t ht hsep h
  let R (i : A) := r i + D*t
  have hr (i) (hi : i ∈ P) : 0 < R i := add_pos_of_pos_of_nonneg (h i hi).1 (mul_nonneg hd ht)
  let w (i : A) := (R i)⁻¹ • (v i-x)
  have hw (i) (hi : i ∈ P) : ‖w i‖ ≤ 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i hi)),
        inv_mul_le_iff₀ (hr i hi), mul_one, ← dist_eq_norm]
    exact (h i hi).2.2
  have hx (i) (hi : i ∈ P) : R i • w i = v i-x :=
    smul_inv_smul₀ (hr i hi).ne' _
  have bound (i) (hi : i ∈ P) (j) (hj : j ∈ P) (hne : i ≠ j) (hle : R j ≤ R i) :
      δ ≤ dist (w i) (w j) := by
    have hh : v i-v j = (R i-R j) • w i + R j • (w i-w j) := by
      rw [sub_smul,smul_sub,hx i hi,hx j hj]; abel
    have hab := hsep i hi j hj hne
    rw [dist_eq_norm, hh] at hab
    have ha := hab.trans (norm_add_le _ _)
    rw [norm_smul (R j) (w i-w j),norm_smul (R i-R j) (w i),Real.norm_eq_abs (R j),Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (hr j hj), ←dist_eq_norm] at ha
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hle) (hw i hi)
    have h₂ : r j ≤ R j * dist (w i) (w j) := by unfold R at ha h₁ ⊢; linarith
    have h₃ : R j ≤ (1+D)*r j := by
      unfold R; nlinarith only [mul_le_mul_of_nonneg_left (h j hj).2.1 hd]
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+D)).mpr
    apply le_of_mul_le_mul_left _ (hr j hj)
    nlinarith only [h₃, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+D)]
  have covers (i) (hi : i ∈ P) : ∃ y ∈ hb.toFinset, dist (w i) y < δ/2 := by
    have hm : w i ∈ closedBall (0 : V) 1 := by simpa [mem_closedBall] using hw i hi
    simpa [Set.mem_iUnion] using hB hm
  choose! f hf hf' using covers
  refine card_le_card_of_injOn f hf ?_
  intro i hi j hj heq
  by_contra hn
  have hlt : dist (w i) (w j) < δ := by
    have h₁ := hf' i hi
    rw [heq] at h₁
    linarith [hf' j hj, dist_triangle_right (w i) (w j) (f j)]
  rcases le_total (R j) (R i) with hle | hle
  · exact hlt.not_ge (bound i hi j hj hn hle)
  · rw [dist_comm] at hlt
    exact hlt.not_ge (bound j hj i hi (Ne.symm hn) hle)
variable {A : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem radius (P : Finset A) (v : A → V) (hv : Set.InjOn v ↑P)
    {M : ℕ} (hm : 2 ≤ M) (hp : M ≤ P.card) (i : A) (hi : i ∈ P) :
    ∃ r : ℝ, 0 < r ∧ M ≤ (P.filter fun a => dist (v a) (v i) ≤ r).card ∧
      (P.filter fun a => dist (v a) (v i) < r).card < M := by
  let d a := dist (v a) (v i)
  let S := P.filter fun a => M ≤ (P.filter fun b => d b ≤ d a).card
  obtain ⟨j,hj,hmax⟩ := P.exists_max_image d ⟨i,hi⟩
  have hj' : j ∈ S := mem_filter.mpr ⟨hj,hp.trans (card_le_card fun a ha =>
    mem_filter.mpr ⟨ha,hmax a ha⟩)⟩
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image d ⟨j,hj'⟩
  have hb := (mem_filter.mp hk).2
  have hpos : 0 < d k := by
    by_contra! h
    have hs : P.filter (fun a => d a ≤ d k) ⊆ {i} := by
      intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_singleton.mpr (hv ha hi (dist_le_zero.mp (he.trans h)))
    have hh := hb.trans (card_le_card hs)
    rw [card_singleton] at hh
    omega
  refine ⟨d k,hpos,hb,?_⟩
  by_contra! h
  let T := P.filter fun a => d a < d k
  obtain ⟨l,hl,hmax'⟩ := T.exists_max_image d (card_pos.mp (lt_of_lt_of_le (by omega : 0 < M) h))
  have hl' : l ∈ S := mem_filter.mpr ⟨(mem_filter.mp hl).1,h.trans (card_le_card
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,hmax' a ha⟩)⟩
  exact (mem_filter.mp hl).2.not_ge (hmin l hl')
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem grab (P : Finset A) (v : A → V) (r : A → ℝ)
    (hr : ∀ i ∈ P, 0 < r i) :
    ∃ T ⊆ P, Separated T v r ∧ ∀ i ∈ P, ∃ j ∈ T, dist (v i) (v j) < r j := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with hP|hP
    · subst P; exact ⟨∅,by simp [Separated]⟩
    obtain ⟨i,hi,hmax⟩ := P.exists_max_image r hP
    let Q := P.filter fun j => r i ≤ dist (v j) (v i)
    have hq : Q ⊂ P := ⟨filter_subset _ _,fun h => (hr i hi).not_ge
      ((mem_filter.mp (h hi)).2.trans (dist_self _).le)⟩
    obtain ⟨T,ht,hs,hc⟩ := ih Q hq (fun j hj => hr j (hq.1 hj))
    refine ⟨insert i T,insert_subset hi (ht.trans hq.1),?_,?_⟩
    · intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (hn rfl).elim
      · rw [dist_comm]; exact (mem_filter.mp (ht hb')).2
      · exact (hmax _ (hq.1 (ht ha'))).trans (mem_filter.mp (ht ha')).2
      · exact hs a ha' b hb' hn
    · intro a ha
      rcases lt_or_ge (dist (v a) (v i)) (r i) with h|h
      · exact ⟨i,mem_insert_self _ _,h⟩
      obtain ⟨j,hj,hl⟩ := hc a (mem_filter.mpr ⟨ha,h⟩)
      exact ⟨j,mem_insert_of_mem hj,hl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Cover (P : Finset A) (v : A → V) (M K : ℕ) where
  T : Finset A
  r : A → ℝ
  c : A → A
  count : M * T.card ≤ K * P.card
  sep : Separated T v r
  pos : ∀ i ∈ T, 0 < r i
  center : ∀ i ∈ P, c i ∈ T
  near : ∀ i ∈ P, dist (v i) (v (c i)) < r (c i)
  cap : ∀ j ∈ T, (P.filter fun i => c i = j).card ≤ M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover {D : ℝ} {M K : ℕ} (H : Packing V D K) (P : Finset A)
    (v : A → V) (hv : Set.InjOn v ↑P) (hm : 2 ≤ M) (hp : M ≤ P.card) :
    Nonempty (Cover P v M K) := by
  choose! r hr hm' hm'' using radius P v hv hm hp
  obtain ⟨T,ht,hs,hcover⟩ := grab P v r hr
  let _ : Nonempty A := ⟨(card_pos.mp (by omega : 0 < P.card)).choose⟩
  choose! c hc hc' using hcover
  have pos (i) (hi : i ∈ T) := hr i (ht hi)
  refine ⟨⟨T,r,c,?_,hs,pos,hc,hc',?_⟩⟩
  · have one (a : A) : (T.filter fun i => dist (v a) (v i) ≤ r i).card ≤ K := by
      apply H _ v r (v a) 0 le_rfl
      · exact fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      · intro i hi
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        exact ⟨pos i hi,(pos i hi).le,by rw [mul_zero,add_zero,dist_comm]; exact h⟩
    calc
      _ = ∑ _i ∈ T, M := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ T, (P.filter fun a => dist (v a) (v i) ≤ r i).card :=
        sum_le_sum fun i hi => hm' i (ht hi)
      _ = ∑ a ∈ P, (T.filter fun i => dist (v a) (v i) ≤ r i).card := by
        simp_rw [card_filter]; rw [sum_comm]
      _ ≤ ∑ _a ∈ P, K := sum_le_sum fun a _ => one a
      _ = _ := by simp [Nat.mul_comm]
  · intro j hj
    apply le_trans _ (hm'' j (ht hj)).le
    apply card_le_card
    intro i hi
    obtain ⟨hi',rfl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',hc' i hi'⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Bound (p : V → V → V → Prop) (b : ℕ) :=
  ∀ x y z u v w, p x y z → p u v w →
    dist x u ≤ (b:ℝ) * (dist y v + dist z w) ∧
    dist y v ≤ (b:ℝ) * (dist z w + dist x u) ∧
    dist z w ≤ (b:ℝ) * (dist x u + dist y v)
namespace Cover
variable {P : Finset A} {v : A → V} {M K b : ℕ} (C : Cover P v M K) {B : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def boxes (S : Finset B) (x y z : B → A) : Finset (A × A × A) :=
  (S.filter fun i => max (C.r (C.c (y i))) (C.r (C.c (z i))) ≤ C.r (C.c (x i))).image
    fun i => (C.c (x i),C.c (y i),C.c (z i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem close {a e j : A} (ha : a ∈ P) (he : e ∈ P) (h : C.c a = j) (h' : C.c e = j) :
    dist (v a) (v e) ≤ 2 * C.r j := by
  have ha' := C.near a ha
  have he' := C.near e he
  rw [h] at ha'
  rw [h'] at he'
  linarith [dist_triangle_right (v a) (v e) (v j)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_boxes (H : Packing V (4*b) K) (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    (h : ∀ i ∈ S, ∀ j ∈ S,
      dist (v (x i)) (v (x j)) ≤ (b:ℝ) * (dist (v (y i)) (v (y j)) + dist (v (z i)) (v (z j)))) :
    (C.boxes S x y z).card ≤ K * C.T.card^2 := by
  rw [sq,←card_product]
  apply card_le_mul_card_image_of_maps_to (f:=Prod.snd) _ K
  · intro j _
    let U := (C.boxes S x y z).filter fun a => a.2 = j
    rcases U.eq_empty_or_nonempty with hu|hu
    · change U.card ≤ K; simp [hu]
    have prop (q) (hq : q ∈ U) :
        ∃ i ∈ S, C.c (x i) = q.1 ∧ C.c (y i) = j.1 ∧ C.c (z i) = j.2 ∧
          max (C.r j.1) (C.r j.2) ≤ C.r q.1 := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      rw [← h₂]
      exact ⟨i,(mem_filter.mp hi).1,rfl,rfl,rfl,(mem_filter.mp hi).2⟩
    have mem (q) (hq : q ∈ U) : q.1 ∈ C.T := by
      obtain ⟨i,hi,he,_⟩ := prop q hq
      rw [← he]; exact C.center _ (hx _ hi)
    obtain ⟨q,hq⟩ := hu
    obtain ⟨i,hi,_,h₁,h₂,_⟩ := prop q hq
    have hp : 0 ≤ max (C.r j.1) (C.r j.2) :=
      le_max_of_le_left (by rw [← h₁]; exact (C.pos _ (C.center _ (hy _ hi))).le)
    apply H U (fun q => v q.1) (fun q => C.r q.1) (v (x i)) _ hp
    · intro a ha e he hn
      apply C.sep _ (mem _ ha) _ (mem _ he)
      intro heq
      exact hn (Prod.ext heq ((mem_filter.mp ha).2.trans (mem_filter.mp he).2.symm))
    · intro a ha
      obtain ⟨l,hl,hx',hy',hz',hle⟩ := prop a ha
      refine ⟨C.pos _ (mem _ ha),hle,?_⟩
      apply le_trans (dist_triangle _ (v (x l)) _)
      apply add_le_add
      · rw [dist_comm,← hx']; exact (C.near _ (hx _ hl)).le
      · apply le_trans (h l hl i hi)
        rw [mul_comm 4,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith [C.close (hy _ hl) (hy _ hi) hy' h₁, C.close (hz _ hl) (hz _ hi) hz' h₂,
          le_max_left (C.r j.1) (C.r j.2),le_max_right (C.r j.1) (C.r j.2)]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨C.center _ (hy i (mem_filter.mp hi).1),C.center _ (hz i (mem_filter.mp hi).1)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ordered (H : Packing V (4*b) K) (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    {p : V → V → V → Prop} (hp : Bound p b)
    (h : ∀ i ∈ S, p (v (x i)) (v (y i)) (v (z i))) :
    (S.image fun i => (C.c (x i),C.c (y i),C.c (z i))).card ≤ 3*K*C.T.card^2 := by
  let f : A × A × A → A × A × A := fun ⟨a,b,c⟩ => (c,a,b)
  have hc := C.count_boxes H S x y z hx hy hz fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).1
  have hd := C.count_boxes H S y z x hy hz hx fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).2.1
  have he := C.count_boxes H S z x y hz hx hy fun i hi j hj =>
    (hp _ _ _ _ _ _ (h i hi) (h j hj)).2.2
  let U := (C.boxes S y z x).image f
  let W := (C.boxes S z x y).image (f ∘ f)
  have hu : U.card ≤ K*C.T.card^2 := card_image_le.trans hd
  have hw : W.card ≤ K*C.T.card^2 := card_image_le.trans he
  apply le_trans (b := ((C.boxes S x y z ∪ U) ∪ W).card)
  · apply card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    by_cases h₁ : max (C.r (C.c (y i))) (C.r (C.c (z i))) ≤ C.r (C.c (x i))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h₁⟩)))))
    rcases le_total (C.r (C.c (z i))) (C.r (C.c (y i))) with h₂|h₂
    · rw [max_eq_left h₂,not_le] at h₁
      have hB : (C.c (y i),C.c (z i),C.c (x i)) ∈ C.boxes S y z x :=
        mem_image_of_mem _ (mem_filter.mpr ⟨hi,max_le_iff.mpr ⟨h₂,h₁.le⟩⟩)
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem f hB))))
    · rw [max_eq_right h₂,not_le] at h₁
      have hB : (C.c (z i),C.c (x i),C.c (y i)) ∈ C.boxes S z x y :=
        mem_image_of_mem _ (mem_filter.mpr ⟨hi,max_le_iff.mpr ⟨h₁.le,h₂⟩⟩)
      exact mem_union.mpr (.inr (mem_image_of_mem (f ∘ f) hB))
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add_right (card_union_le _ _) _).trans
    linarith
end Cover
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem partition {b M K n : ℕ} (H : Packing V (4*b) K) (hm : 2 ≤ M) (hn : M ≤ n)
    (P : Finset A) (v : A → V) (hv : Set.InjOn v ↑P) (hp : P.card ≤ n)
    {B : Type} (S : Finset B) (x y z : B → A)
    (hx : ∀ i ∈ S, x i ∈ P) (hy : ∀ i ∈ S, y i ∈ P) (hz : ∀ i ∈ S, z i ∈ P)
    {p : V → V → V → Prop} (hq : Bound p b)
    (h : ∀ i ∈ S, p (v (x i)) (v (y i)) (v (z i))) :
    ∃ code : A → ℕ × ℕ, (∀ a, (P.filter fun i => code i = a).card ≤ M) ∧
      M^2 * (S.image fun i => (code (x i),code (y i),code (z i))).card ≤
        (3*K^3+1)*n^2 := by
  by_cases hm' : M ≤ P.card
  · obtain ⟨C⟩ := cover H P v hv hm hm'
    let e := Fintype.equivFin C.T
    let j (a) : ℕ × ℕ := if ha : a ∈ C.T then ((e ⟨a,ha⟩).val,0) else (0,0)
    have hj : Set.InjOn j ↑C.T := by
      intro a ha d hd he
      simp only [j,dif_pos (show a∈C.T from ha),dif_pos (show d∈C.T from hd),Prod.mk.injEq,
        and_true] at he
      exact congrArg Subtype.val (e.injective (Fin.ext he))
    refine ⟨j ∘ C.c,?_,?_⟩
    · intro a
      rcases (P.filter fun i => (j ∘ C.c) i = a).eq_empty_or_nonempty with h₀|h₀
      · rw [h₀,card_empty]; exact Nat.zero_le _
      obtain ⟨d,hd⟩ := h₀
      obtain ⟨hd,hj'⟩ := mem_filter.mp hd
      apply le_trans _ (C.cap _ (C.center d hd))
      apply card_le_card
      intro i hi
      obtain ⟨hi,hj''⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hj (C.center _ hi) (C.center _ hd) (hj''.trans hj'.symm)⟩
    · let f : A × A × A → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := fun ⟨a,d,e⟩ => (j a,j d,j e)
      have hc := C.ordered H S x y z hx hy hz hq h
      have hh := (card_image_le (f:=f)).trans hc
      rw [image_image] at hh
      apply (Nat.mul_le_mul_left (M^2) hh).trans
      calc
        _ = 3*K*(M*C.T.card)^2 := by ring
        _ ≤ 3*K*(K*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (C.count.trans (Nat.mul_le_mul_left K hp)) _)
        _ = (3*K^3)*n^2 := by ring
        _ ≤ _ := by gcongr; omega
  · let code (_ : A) := ((0,0) : ℕ × ℕ)
    refine ⟨code,fun a => (card_filter_le _ _).trans (by omega),?_⟩
    have hc : (S.image fun i => (code (x i),code (y i),code (z i))).card ≤ 1 :=
      card_le_one.mpr (by intro a ha d hd; simp [code] at ha hd; grind)
    apply (Nat.mul_le_mul_left (M^2) hc).trans
    rw [mul_one]
    exact (Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
end RC.Net
end
section
namespace RC.Net
open Filter Topology
open scoped Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inv {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  have hi : Function.Injective L := fun x y h' => mul_right_cancel₀ h
    ((he x).symm.trans (h'.trans (he y)))
  have hs : Function.Surjective L := fun y => ⟨y / L 1, by rw [he, div_mul_cancel₀ _ h]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩
variable {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem root {S : Set T} (u : T → E × ℝ) (hu : ∀ i ∈ S, ContinuousAt u i)
    (a : T) (ha : a ∈ S) (q : Polynomial ℝ) (hn : q ≠ 0) (F : E × ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ F) (hz : ∀ i ∈ S, F (u i) = 0)
    (hm : ∀ t, F ((u a).1,t) = q.eval t) :
    ∃ i ∈ S, ∃ g : E → ℝ, ContDiffAt ℝ 1 g ((u i).1) ∧
      ∀ᶠ j in 𝓝 i, j ∈ S → g ((u j).1) = (u j).2 := by
  let G (x : E × ℝ) := fderiv ℝ F x (0,1)
  by_cases h : ∃ i ∈ S, G (u i) ≠ 0
  · obtain ⟨i,hi,hnz⟩ := h
    have hc : ContDiffAt ℝ 1 F (u i) := (hf.of_le le_top).contDiffAt
    have he : (fderiv ℝ F (u i) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := inv hnz
    refine ⟨i,hi,_,hc.contDiffAt_implicitFunction one_ne_zero he,?_⟩
    filter_upwards [(hu i hi).eventually (hc.eventually_apply_eq_iff_implicitFunction one_ne_zero he)]
      with j hj hj'
    exact hj.mp ((hz _ hj').trans (hz _ hi).symm)
  · push Not at h
    have hh : q.natDegree ≠ 0 := by
      intro hd
      have he := (hm (u a).2).symm.trans (hz _ ha)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C] at he
      exact hn ((Polynomial.eq_C_of_natDegree_eq_zero hd).trans (by rw [he,map_zero]))
    have hg : ContDiff ℝ ⊤ G := (hf.fderiv_right le_top).clm_apply contDiff_const
    refine root u hu a ha _ (mt Polynomial.derivative_eq_zero.mp hh) G hg h ?_
    intro t
    have hl := ((hf.differentiable (by simp)) ((u a).1,t)).hasFDerivAt
    have hk := hl.comp_hasDerivAt t ((hasDerivAt_const t (u a).1).prodMk (hasDerivAt_id t))
    refine hk.unique ?_
    change HasDerivAt (fun z => F ((u a).1,z)) _ _
    simp_rw [hm]
    exact q.hasDerivAt t
termination_by q.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt hh
variable {σ : Type}
open MvPolynomial
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Ev (σ : Type) := σ → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def line (x y : Ev σ) (t : ℝ) := x + t • (y - x)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def coeff (j : σ) (x y z : Ev σ) := (z j - x j) / (y j - x j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Triple (p : MvPolynomial σ ℝ) (j : σ) (x y z : Ev σ) : Prop :=
  x j ≠ y j ∧ y j ≠ z j ∧ z j ≠ x j ∧
  eval x p = 0 ∧ eval y p = 0 ∧ eval z p = 0 ∧
  z = line x y (coeff j x y z) ∧ ∃ t, eval (line x y t) p ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Height (j : σ) (x y z : Ev σ) (u v w : ℝ) :=
  w = u + coeff j x y z * (v-u)
variable {j : σ} {x y z : Ev σ} {p : MvPolynomial σ ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Triple.next (h : Triple p j x y z) {u v w : ℝ} (hs : Height j x y z u v w) :
    Height j y z x v w u := by
  obtain ⟨h₁,h₂,_⟩ := h
  unfold Height at hs ⊢
  rw [hs]
  unfold coeff
  have hn := sub_ne_zero.mpr h₁.symm
  have hm := sub_ne_zero.mpr h₂.symm
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Triple.cyc (h : Triple p j x y z) : Triple p j y z x := by
  have h' := h
  obtain ⟨hx,hy,hz,h₁,h₂,h₃,he,t,ht⟩ := h'
  have hj (i : σ) : Height j x y z (x i) (y i) (z i) := congrFun he i
  refine ⟨hy,hz,hx,h₂,h₃,h₁,funext (fun i => h.next (hj i)),?_⟩
  let s := (t-1)*(y j - x j)/(z j-y j)
  have he' : line y z s = line x y t := by
    funext i
    change y i + s * (z i-y i) = x i + t * (y i-x i)
    rw [show z i = _ from hj i]
    unfold coeff s
    have hu := sub_ne_zero.mpr hx.symm
    have hv := sub_ne_zero.mpr hy.symm
    field_simp
    ring
  exact ⟨s,by rw [he']; exact ht⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def travel (p : MvPolynomial σ ℝ) (w : (Ev σ × Ev σ) × ℝ) :=
  eval (line w.1.1 w.1.2 w.2) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pull (p : MvPolynomial σ ℝ) (x y : Ev σ) :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem travel_cd [Fintype σ] (p : MvPolynomial σ ℝ) : ContDiff ℝ ⊤ (travel p) := by
  unfold travel
  induction p using induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add q r h k => simp only [map_add]; exact h.add k
  | mul_X q i h =>
    simp only [map_mul,eval_X]
    apply h.mul
    simp only [line,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pull_eval (p : MvPolynomial σ ℝ) (x y : Ev σ) (t : ℝ) :
    travel p ((x,y),t) = (pull p x y).eval t := by
  unfold travel pull
  induction p using induction_on with
  | C a => simp
  | add q r h k => simp only [map_add,Polynomial.eval_add,h,k]
  | mul_X q i h =>
    simp only [map_mul,Polynomial.eval_mul,h,eval_X,eval₂Hom_X']
    simp [line]
variable [Fintype σ] {S : Set T} {X Y Z : T → Ev σ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pad (σ : Type) := Ev σ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Good (S : Set T) (X Y Z : T → Ev σ) (j : σ) (W : Set ℝ) (b : ℕ) :=
  ∀ i ∈ S, ∀ k ∈ S, ∀ a ∈ W, ∀ c ∈ W, ∀ d ∈ W, ∀ e ∈ W, ∀ f g : ℝ,
    Height j (X i) (Y i) (Z i) a c f → Height j (X k) (Y k) (Z k) d e g →
    dist (Z i,f) (Z k,g) ≤ (b:ℝ) * (dist (X i,a) (X k,d) + dist (Y i,c) (Y k,e))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem one (hS : S.Nonempty) (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    (h : ∀ i ∈ S, Triple p j (X i) (Y i) (Z i)) :
    ∃ U : Set T, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∃ W ∈ 𝓝 (0:ℝ), ∃ b, Good (S ∩ U) X Y Z j W b := by
  obtain ⟨m,hm⟩ := hS
  let u := fun i => ((X i,Y i), coeff j (X i) (Y i) (Z i))
  have hu : ∀ i ∈ S, ContinuousAt u i := by
    intro i hi
    have hn := sub_ne_zero.mpr (h i hi).1.symm
    unfold u coeff
    fun_prop (disch := assumption)
  have he : ∀ i ∈ S, travel p (u i) = 0 := by
    intro i hi
    obtain ⟨_,_,_,_,_,hp,hl,_⟩ := h i hi
    unfold u travel
    rw [← hl,hp]
  have hq : pull p (X m) (Y m) ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,t,ht⟩ := h m hm
    intro hq
    exact ht ((pull_eval _ _ _ _).trans (by rw [hq,Polynomial.eval_zero]))
  obtain ⟨i,hi,g,hg,heq⟩ := root u hu m hm _ hq _ (travel_cd p) he (pull_eval _ _ _)
  let A (t : T) (w : ℝ × ℝ) : Pad σ × Pad σ := ((X t,w.1),(Y t,w.2))
  let D (v : Pad σ × Pad σ) := v.1 + (g (v.1.1,v.2.1)) • (v.2-v.1)
  have hc : ContDiffAt ℝ 1 D (A i (0,0)) := by
    have hl : ContDiffAt ℝ 1 (fun v : Pad σ × Pad σ => g (v.1.1,v.2.1)) (A i (0,0)) :=
      hg.comp _ (f := fun v : Pad σ × Pad σ => (v.1.1,v.2.1)) (by fun_prop)
    exact contDiffAt_fst.add (hl.smul (contDiffAt_snd.sub contDiffAt_fst))
  obtain ⟨K,B,hB,hk⟩ := hc.exists_lipschitzOnWith
  obtain ⟨b,hb⟩ := exists_nat_ge (K:ℝ)
  have hh : Continuous (Function.uncurry A) := by
    unfold Function.uncurry A
    fun_prop
  obtain ⟨R,hR,V,hV,hV'⟩ := mem_nhds_prod_iff.mp
    (hh.continuousAt (x := (i,(0,0))).preimage_mem_nhds hB)
  obtain ⟨V₁,h₁,V₂,h₂,hV''⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨U,hU,ho,hi'⟩ := mem_nhds_iff.mp (inter_mem hR heq)
  refine ⟨U,ho,⟨i,hi,hi'⟩,_,inter_mem h₁ h₂,b,?_⟩
  have ha (k) (hk : k ∈ S ∩ U) (x y) (hx : x ∈ V₁ ∩ V₂) (hy : y ∈ V₁ ∩ V₂) :
      A k (x,y) ∈ B := hV' (a := (k,(x,y))) ⟨(hU hk.2).1,hV'' ⟨hx.1,hy.2⟩⟩
  have hd (k) (hk : k ∈ S ∩ U) (x y z) (hh : Height j (X k) (Y k) (Z k) x y z) :
      D (A k (x,y)) = (Z k,z) := by
    have ht : g (X k,Y k) = coeff j (X k) (Y k) (Z k) := (hU hk.2).2 hk.1
    unfold D A
    rw [ht]
    exact Prod.ext (h k hk.1).2.2.2.2.2.2.1.symm hh.symm
  intro r hr s hs a ha' c hc d hd' e he f g hf hg
  have hl := hk.dist_le_mul _ (ha _ hr _ _ ha' hc) _ (ha _ hs _ _ hd' he)
  rw [hd _ hr _ _ _ hf,hd _ hs _ _ _ hg] at hl
  refine hl.trans (mul_le_mul hb ?_ dist_nonneg (by positivity))
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem chart (hS : S.Nonempty) (hx : Continuous X) (hy : Continuous Y) (hz : Continuous Z)
    (h : ∀ i ∈ S, Triple p j (X i) (Y i) (Z i)) :
    ∃ U : Set T, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∃ W ∈ 𝓝 (0:ℝ),
    ∃ (b : ℕ) (r : Pad σ → Pad σ → Pad σ → Prop), Bound r b ∧
      ∀ i ∈ S ∩ U, ∀ a ∈ W, ∀ c ∈ W, ∀ f ∈ W, Height j (X i) (Y i) (Z i) a c f →
        r (X i,a) (Y i,c) (Z i,f) := by
  obtain ⟨U,hu,h₁,A,ha,l,hl⟩ := one hS hx hy hz h
  obtain ⟨V,hv,h₂,B,hb,m,hm⟩ := one h₁ hy hz hx fun i hi => (h i hi.1).cyc
  obtain ⟨W,hw,h₃,C,hc,n,hn⟩ := one h₂ hz hx hy fun i hi => (h i hi.1.1).cyc.cyc
  let S' := S ∩ (U ∩ V ∩ W)
  let A' := A ∩ B ∩ C
  let r (x y z : Pad σ) := ∃ i ∈ S', ∃ a ∈ A', ∃ c ∈ A', ∃ f ∈ A',
    Height j (X i) (Y i) (Z i) a c f ∧ x = (X i,a) ∧ y = (Y i,c) ∧ z = (Z i,f)
  refine ⟨_,(hu.inter hv).inter hw,?_,_,inter_mem (inter_mem ha hb) hc,l+m+n,r,?_,
    fun i hi a ha c hc f hf ht => ⟨i,hi,a,ha,c,hc,f,hf,ht,rfl,rfl,rfl⟩⟩
  · obtain ⟨i,⟨⟨hi,hiu⟩,hiv⟩,hiw⟩ := h₃
    exact ⟨i,hi,⟨hiu,hiv⟩,hiw⟩
  · intro x y z u v w hxyz huvw
    obtain ⟨i,⟨hi,⟨hiu,hiv⟩,hiw⟩,a,ha,c,hc,f,hf,ht,rfl,rfl,rfl⟩ := hxyz
    obtain ⟨k,⟨hk,⟨hku,hkv⟩,hkw⟩,d,hd,e,he,g,hg,hs,rfl,rfl,rfl⟩ := huvw
    have hu' := hl i ⟨hi,hiu⟩ k ⟨hk,hku⟩ a ha.1.1 c hc.1.1 d hd.1.1 e he.1.1 f g ht hs
    have ht' := (h i hi).next ht
    have hs' := (h k hk).next hs
    have hv' := hm i ⟨⟨hi,hiu⟩,hiv⟩ k ⟨⟨hk,hku⟩,hkv⟩ c hc.1.2 f hf.1.2 e he.1.2 g hg.1.2 a d ht' hs'
    have hw' := hn i ⟨⟨⟨hi,hiu⟩,hiv⟩,hiw⟩ k ⟨⟨⟨hk,hku⟩,hkv⟩,hkw⟩ f hf.2 a ha.2 g hg.2 d hd.2 c e
      ((h i hi).cyc.next ht') ((h k hk).cyc.next hs')
    exact ⟨hv'.trans (by gcongr; omega),hw'.trans (by gcongr; omega),hu'.trans (by gcongr; omega)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem shrink {A : Type*} (P : Finset A) (v : A → ℝ) {W : Set ℝ} (h : W ∈ 𝓝 (0:ℝ)) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ i ∈ P, t * v i ∈ W := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ P, t * v i ∈ W := by
    refine (eventually_all_finset P).mpr fun i hi => ?_
    have hl := (continuous_id.mul (continuous_const (y := v i))).tendsto (0:ℝ)
    exact hl.eventually (show ∀ᶠ z in 𝓝 ((0:ℝ) * v i), z ∈ W by simpa using h)
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
end RC.Net
end
end
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def energy (v : E → ℝ) := ∑ i, v i ^ 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scale (v : E → ℝ) := (Real.sqrt (energy v))⁻¹
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def radial (v : E → ℝ) : E → ℝ := fun i => scale v * v i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shrink (u : E → ℝ) : Matrix E E ℝ :=
  1 + replicateCol Unit (fun i => -(u i / 2)) * replicateRow Unit u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma dot_diag (v : E → ℝ) : v ⬝ᵥ v = energy v := by simp [dotProduct,energy,sq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma energy_pos (nz : v ≠ 0) : 0 < energy v := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp nz
  exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
    (single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma normalized (nz : v ≠ 0) : energy (radial v) = 1 := by
  have h := energy_pos nz
  unfold energy radial scale
  rw [show ∑ i, ((Real.sqrt (energy v))⁻¹ * v i) ^ 2 =
      (Real.sqrt (energy v))⁻¹ ^ 2 * energy v by simp only [energy,mul_pow,←mul_sum]]
  rw [inv_pow, Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shrink_det (hu : energy u = 1) : (shrink u).det = 1/2 := by
  rw [shrink,det_one_add_replicateCol_mul_replicateRow]
  have e : (u ⬝ᵥ fun i => -(u i / 2)) = -(energy u/2) := by
    simp only [dotProduct,energy,mul_neg,←mul_div_assoc,sum_div,sum_neg_distrib,sq]
  rw [e,hu]
  norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shrink_vec (u v : E → ℝ) (i : E) :
    (shrink u *ᵥ v) i = v i - u i / 2 * (u ⬝ᵥ v) := by
  rw [shrink,add_mulVec,one_mulVec,Pi.add_apply,mulVec,dotProduct]
  simp [Matrix.mul_apply, dotProduct, mul_assoc,←mul_sum, sub_eq_add_neg]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma shrink_energy (hu : energy u = 1) (v : E → ℝ) :
    energy (shrink u *ᵥ v) = energy v - 3/4 * (u ⬝ᵥ v)^2 := by
  let a := u ⬝ᵥ v
  have e (i : E) : ((shrink u *ᵥ v) i)^2 =
      v i ^ 2 - (u i*v i)*a + u i ^ 2 * (a^2/4) := by rw [shrink_vec];unfold a;ring
  rw [energy]
  simp only [e,sum_add_distrib,sum_sub_distrib,←sum_mul]
  change energy v - a*a + energy u * (a^2/4) = _
  rw [hu]
  unfold a
  ring
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def score (M : Matrix E E ℝ) :=
  Real.log M.det + ∑ i, Real.log (scale (M.col i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma regular_col (h : M.det ≠ 0) (j : E) : M.col j ≠ 0 := by
  intro e
  exact h (det_eq_zero_of_column_eq_zero j fun i => congr_fun e i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma col_of_product (B M : Matrix E E ℝ) (i : E) : (B*M).col i = B *ᵥ M.col i := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma unit_entry (nv : v ≠ 0) (i : E) : |radial v i| ≤ 1 := by
  have e : (radial v i)^2 ≤ 1 :=
    (single_le_sum (f := fun j => (radial v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq
      (normalized nv)
  nlinarith only [sq_abs (radial v i),e]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem score_le (h : M.det ≠ 0) :
    score M ≤ Real.log ((Fintype.card E).factorial : ℝ) := by
  let a (i : E) := scale (M.col i)
  let N : Matrix E E ℝ := of fun i j => a j * M i j
  have small (i j : E) : |N i j| ≤ 1 := unit_entry (regular_col h j) i
  have b : |N.det| ≤ (Fintype.card E).factorial := by
    have t := Matrix.det_le (abv := AbsoluteValue.abs) (A := N) (x := (1:ℝ)) small
    rw [one_pow,nsmul_eq_mul,mul_one] at t
    exact t
  have fac : N.det = (∏ i, a i) * M.det := det_mul_row a M
  have nz (i : E) (_ : i ∈ (univ : Finset E)) : a i ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (energy_pos (regular_col h i))).ne'
  have pos : 0 < |N.det| := abs_pos.mpr (fac.symm ▸ mul_ne_zero (prod_ne_zero_iff.mpr nz) h)
  have e := Real.log_le_log pos b
  rw [Real.log_abs,fac,Real.log_mul (prod_ne_zero_iff.mpr nz) h,Real.log_prod nz,add_comm] at e
  exact e
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [DecidableEq E] in
lemma normalized_dot (u v : E → ℝ) : u ⬝ᵥ radial v = scale v * (u ⬝ᵥ v) := by
  simp only [dotProduct, radial,mul_left_comm (u _) (scale v),←mul_sum]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma invertible_vec (b : B.det ≠ 0) (nv : v ≠ 0) : B *ᵥ v ≠ 0 := by
  have m := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr b))
  exact fun eq => nv (m (eq.trans B.mulVec_zero.symm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma gain (hu : energy u = 1) (nv : v ≠ 0) :
    (3/8:ℝ)*(u ⬝ᵥ radial v)^2 ≤ Real.log (scale (shrink u *ᵥ v)) - Real.log (scale v) := by
  have d : (shrink u).det ≠ 0 := (shrink_det hu).symm ▸ (by norm_num : (1:ℝ)/2 ≠ 0)
  have a := energy_pos nv
  have b := energy_pos (invertible_vec d nv)
  have g := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at g
  rw [normalized_dot,mul_pow,scale,inv_pow,Real.sq_sqrt a.le,Real.log_inv,
    Real.log_sqrt a.le,scale,Real.log_inv,Real.log_sqrt b.le]
  have eq : energy (shrink u *ᵥ v) / energy v =
      1 - 3/4 * (energy v)⁻¹ * (u ⬝ᵥ v)^2 := by
    rw [shrink_energy hu,sub_div,div_self a.ne']
    ring
  linarith only [g,eq]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pressure (u : E → ℝ) (M : Matrix E E ℝ) :=
  ∑ i, (u ⬝ᵥ radial (M.col i))^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma compress (hu : energy u = 1) (m : M.det ≠ 0) :
    (3/8:ℝ)*pressure u M ≤ score (shrink u * M) - score M + 1 := by
  have h := sum_le_sum (s := univ) (fun i _ => gain hu (regular_col m i))
  simp only [←col_of_product,sum_sub_distrib,←mul_sum] at h
  have z : -1 ≤ Real.log ((1:ℝ)/2) := by
    rw [one_div, Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold pressure score
  rw [det_mul,shrink_det hu,Real.log_mul (by norm_num) m]
  linarith only [z,h]
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
variable {F : Finset (Matrix E E ℝ)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def admissible (F : Finset (Matrix E E ℝ)) := ∀ M ∈ F, M.det ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def objective (F : Finset (Matrix E E ℝ)) (B : Matrix E E ℝ) := ∑ M ∈ F, score (B*M)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma almost_best (ok : admissible F) :
    ∃ B : Matrix E E ℝ, B.det ≠ 0 ∧
      ∀ D : Matrix E E ℝ, D.det ≠ 0 → objective F D ≤ objective F B + 1 := by
  let A := {z | ∃ D : Matrix E E ℝ, D.det ≠ 0 ∧ z = objective F D}
  have non : A.Nonempty := ⟨_,1,by simp,rfl⟩
  have top : BddAbove A := by
    refine ⟨∑ _M ∈ F, Real.log ((Fintype.card E).factorial : ℝ),?_⟩
    rintro _ ⟨D,nd,rfl⟩
    exact sum_le_sum (fun M h => score_le (by rw [det_mul];exact mul_ne_zero nd (ok M h)))
  obtain ⟨_,⟨D,nd,rfl⟩,h⟩ :=
    exists_lt_of_lt_csSup non (sub_lt_self (sSup A) zero_lt_one)
  exact ⟨D,nd,fun B nb => (le_csSup top ⟨B,nb,rfl⟩).trans (sub_lt_iff_lt_add.mp h).le⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem balance (ok : admissible F) :
    ∃ B : Matrix E E ℝ, B.det ≠ 0 ∧
      ∀ u : E → ℝ, energy u = 1 → ∑ M ∈ F, pressure u (B*M) ≤ 4*(F.card+1:ℝ) := by
  obtain ⟨D,nd,best⟩ := almost_best ok
  refine ⟨D,nd,?_⟩
  intro u hu
  have top := best (shrink u * D) (by rw [det_mul,shrink_det hu];exact mul_ne_zero (by norm_num) nd)
  have gain' := sum_le_sum (s := F) fun M h =>
    compress (M := D*M) hu (by rw [det_mul];exact mul_ne_zero nd (ok M h))
  simp only [←mul_assoc,←mul_sum,sum_add_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,mul_one] at gain'
  unfold objective at top
  linarith only [gain',top,show 0 ≤ (F.card:ℝ) by positivity]
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
variable {F : Finset (Matrix E E ℝ)}
open Module
variable {α : Type} {A R X Y : Finset α} {f : α → E → ℝ} {m D n t J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dimOn {E α : Type} (A : Finset α) (f : α → E → ℝ) :=
  finrank ℝ (Submodule.span ℝ (f '' (A : Set α)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype E] [DecidableEq E] in
lemma independent_part (A : Finset α) (f : α → E → ℝ) :
    ∃ X ⊆ A, LinearIndepOn ℝ f X ∧ X.card = dimOn A f := by
  have h := linearIndepOn_empty ℝ f
  have s := Set.empty_subset (A : Set α)
  have b := h.extend_subset s
  have c := A.finite_toSet.subset b
  refine ⟨c.toFinset,?_,?_,?_⟩
  · intro x hx
    exact b (c.mem_toFinset.mp hx)
  · rw [c.coe_toFinset]
    exact h.linearIndepOn_extend s
  unfold dimOn
  have ee : Submodule.span ℝ (f '' (A : Set α)) = Submodule.span ℝ (f '' (c.toFinset : Set α)) := by
    rw [c.coe_toFinset,h.span_image_extend_eq_span_image s]
  rw [ee, Set.image_eq_range]
  have i : LinearIndepOn ℝ f (c.toFinset : Set α) := by
    rw [c.coe_toFinset]
    exact h.linearIndepOn_extend s
  rw [finrank_span_eq_card i]
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def carries {E α : Type} (F : Finset (Matrix E E ℝ)) (A : Finset α) (f : α → E → ℝ) :=
  ∀ a ∈ A, ∃ M ∈ F, ∃ i, M.col i = f a
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma one_basis (A : Finset α) (f : α → E → ℝ) :
    ∃ X ⊆ A, X.card = dimOn A f ∧
      ∃ M : Matrix E E ℝ, M.det ≠ 0 ∧ ∀ x ∈ X, ∃ i, M.col i = f x := by
  obtain ⟨Y,h,i,v⟩ := independent_part A f
  let j := i.id_image
  let b := Basis.extend j
  let e := b.indexEquiv (Pi.basisFun ℝ E)
  let p := b.reindex e
  let M : Matrix E E ℝ := of fun r s => p s r
  have nd : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det M).mp
    (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℝ M.col from p.linearIndependent)))
  refine ⟨Y,h,v,M,nd,?_⟩
  intro x hx
  let z := (⟨f x,Basis.subset_extend j ⟨x,hx,rfl⟩⟩ : j.extend (Set.subset_univ _))
  refine ⟨e z,?_⟩
  change b.reindex e (e z) = f x
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]
  exact Basis.extend_apply_self j z
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
variable {F : Finset (Matrix E E ℝ)}
open Module
variable {α : Type} {A R X Y : Finset α} {f : α → E → ℝ} {m D n t J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Wide {α E : Type} (n J D : ℕ) (A : Finset α) (f : α → E → ℝ) :=
  ∀ R ⊆ A, n ≤ J*R.card → n ≤ D*dimOn R f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cover_step (np : 0 < n) (h : Wide n J D A f) (s : R ⊆ A) :
    ∃ X ⊆ R, J*(R \ X).card < n ∧
      ∃ F : Finset (Matrix E E ℝ), admissible F ∧ carries F X f ∧ F.card*n ≤ D*R.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
  by_cases small : J*R.card < n
  · exact ⟨∅,empty_subset _,by simpa using small,∅,by simp [admissible],
      by simp [carries],by simp⟩
  obtain ⟨Y,y,b,M,nd,v⟩ := one_basis R f
  have lb : n ≤ D*Y.card := b.symm ▸ h R s (le_of_not_gt small)
  have c := card_sdiff_add_card_eq_card y
  have yp : 0 < Y.card := Nat.pos_of_ne_zero fun z => (by rw [z,mul_zero] at lb;omega)
  have strict : R \ Y ⊂ R := ssubset_iff_of_subset (sdiff_subset (s := R) (t := Y)) |>.mpr
    (by obtain ⟨a,ha⟩ := card_pos.mp yp;exact ⟨a,y ha,fun k => (mem_sdiff.mp k).2 ha⟩)
  obtain ⟨Z,z,e,F,ok,cov,price⟩ := ih _ strict (Subset.trans sdiff_subset s)
  refine ⟨Y ∪ Z,union_subset y (Subset.trans z sdiff_subset),?_,insert M F,?_,?_,?_⟩
  · rw [sdiff_union_distrib,←Finset.sdiff_sdiff_left']
    exact e
  · intro N hn
    rcases mem_insert.mp hn with rfl|jn
    · exact nd
    exact ok _ jn
  · intro a ha
    rcases mem_union.mp ha with p|q
    · exact ⟨M,mem_insert_self ..,v a p⟩
    obtain ⟨N,hn,r⟩ := cov a q
    exact ⟨N,mem_insert_of_mem hn,r⟩
  · calc
      _ ≤ (F.card+1)*n := Nat.mul_le_mul_right n (card_insert_le ..)
      _ ≤ D*(R \ Y).card + D*Y.card := by rw [add_mul,one_mul];exact Nat.add_le_add price lb
      _ = D*R.card := by rw [←mul_add,c]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem basis_cover (np : 0 < n) (sz : A.card ≤ n) (h : Wide n J D A f) :
    ∃ X ⊆ A, J*(A \ X).card < n ∧
      ∃ F : Finset (Matrix E E ℝ), admissible F ∧ carries F X f ∧ F.card ≤ D := by
  obtain ⟨X,sub,exc,F,ok,c,price⟩ := cover_step np h (Subset.refl A)
  exact ⟨X,sub,exc,F,ok,c,Nat.le_of_mul_le_mul_right (price.trans (Nat.mul_le_mul_left _ sz)) np⟩
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Matrix
variable {E : Type} [Fintype E] [DecidableEq E]
  {u v : E → ℝ} {B M : Matrix E E ℝ}
variable {F : Finset (Matrix E E ℝ)}
open Module
variable {α : Type} {A R X Y : Finset α} {f : α → E → ℝ} {m D n t J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma charge {α β : Type} {S : Finset α} {T : Finset β} (g : α → ℝ)
    (j : β → α) (h : S ⊆ T.image j) (nn : ∀ a, 0 ≤ g a) :
    (∑ a ∈ S, g a) ≤ ∑ b ∈ T, g (j b) := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun a _ _ => nn a)).trans ?_
  have e : ∑ a ∈ T.image j, ∑ b ∈ T with j b = a, g (j b) = ∑ b ∈ T, g (j b) :=
    sum_fiberwise_of_maps_to (fun _ hb => mem_image_of_mem j hb) _
  refine le_trans ?_ e.le
  apply sum_le_sum
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact single_le_sum (f := fun b => g (j b)) (fun _ _ => nn _)
    (mem_filter.mpr ⟨hb,rfl⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rating (B : Matrix E E ℝ) (v w : E → ℝ) :=
  radial (B *ᵥ v) ⬝ᵥ radial (B *ᵥ w)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Budget (D : ℕ) (A : Finset α) (k : α → α → ℝ) : Prop where
  symm : ∀ a b, k a b = k b a
  diag : ∀ a ∈ A, k a a = 1
  unit : ∀ a ∈ A, ∀ b ∈ A, (k a b)^2 ≤ 1
  row : ∀ a ∈ A, ∑ b ∈ A, (k a b)^2 ≤ D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma column_cost {μ ν τ : Type} [Fintype ν]
    {T : Finset μ} {R : Finset α} {p : α → τ}
    (col : μ → ν → τ) (c : ∀ a ∈ R, ∃ M ∈ T, ∃ i, col M i = p a)
    (i : Set.InjOn p R) (g : τ → ℝ) (nn : ∀ v, 0 ≤ g v) :
    ∑ b ∈ R, g (p b) ≤ ∑ M ∈ T, ∑ i, g (col M i) := by
  let j (z : μ × ν) := col z.1 z.2
  have s : R.image p ⊆ (T ×ˢ univ).image j := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨M,hm,l,e⟩ := c b hb
    exact mem_image.mpr ⟨(M,l),mem_product.mpr ⟨hm,mem_univ _⟩,e⟩
  rw [←sum_image i]
  have tt : ∑ b ∈ T ×ˢ univ, g (j b) = ∑ M ∈ T, ∑ i, g (col M i) :=
    sum_product T univ (fun z => g (j z))
  exact (charge g j s nn).trans_eq tt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem correlate (ok : admissible F) (fd : F.card ≤ D)
    (c : carries F X f) (i : Set.InjOn f X) :
    ∃ B : Matrix E E ℝ, Budget (4*(D+1)) X fun a b => rating B (f a) (f b) := by
  obtain ⟨L,nd,q⟩ := balance ok
  have nz (a) (ha : a ∈ X) : L *ᵥ f a ≠ 0 := by
    obtain ⟨M,hm,j,e⟩ := c a ha
    rw [←e]
    exact invertible_vec nd (regular_col (ok M hm) j)
  refine ⟨L,?_⟩
  constructor
  · intro a b
    unfold rating
    exact dotProduct_comm _ _
  · intro a ha
    unfold rating
    rw [dot_diag,normalized (nz a ha)]
  · intro a ha b hb
    let p := radial (L *ᵥ f a)
    let r := radial (L *ᵥ f b)
    have e : (p ⬝ᵥ r)^2 ≤ energy p * energy r := sum_mul_sq_le_sq_mul_sq univ p r
    rw [show energy p = 1 from normalized (nz a ha),
      show energy r = 1 from normalized (nz b hb),one_mul] at e
    exact e
  intro a ha
  unfold rating
  let w := radial (L *ᵥ f a)
  have up := q w (normalized (nz a ha))
  have h : 4*(F.card+1:ℝ) ≤ (↑(4*(D+1):ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.add_le_add_right fd 1)
  simp only [pressure,col_of_product] at up
  let g (v : E → ℝ) := (w ⬝ᵥ radial (L *ᵥ v))^2
  exact (column_cost (T := F) Matrix.col c i g fun _ => sq_nonneg _).trans (up.trans h)
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def strong (D : ℕ) (k : α → α → ℝ) (a b : α) : Prop :=
  1 ≤ 2*(D:ℝ)*(k a b)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def friends (D : ℕ) (A : Finset α) (k : α → α → ℝ) (a : α) :=
  A.filter fun b => strong D k a b
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Budget.friends (b : Budget D A k) {a : α} (ha : a ∈ A) :
    (Metric.friends D A k a).card ≤ 2*D*D := by
  let V := Metric.friends D A k a
  have h := sum_le_sum (s := V) (f := fun _ => (1:ℝ))
    (g := fun c => 2*(D:ℝ)*(k a c)^2) (fun c hc => (mem_filter.mp hc).2)
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at h
  have p := sum_le_sum_of_subset_of_nonneg (show V ⊆ A from filter_subset ..)
    (f := fun c => (k a c)^2) (fun _ _ _ => sq_nonneg _)
  have t := h.trans (mul_le_mul_of_nonneg_left (p.trans (b.row a ha)) (by positivity))
  exact_mod_cast t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Budget.reflexive (b : Budget D A k) (dp : 0 < D) {a : α} (ha : a ∈ A) :
    strong D k a a := by
  have t : (1 : ℝ) ≤ D := by exact_mod_cast dp
  unfold strong
  rw [b.diag a ha]
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Budget.flip (b : Budget D A k) {a c : α} (e : strong D k a c) : strong D k c a := by
  unfold strong at *
  rw [b.symm]
  exact e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Budget.transfer (b : Budget D A k) (mem : ∀ i ∈ T, x i ∈ A)
    (inj : Set.InjOn x T) (ti : r ∈ T) :
    ∑ j ∈ T, (k (x r) (x j))^2 ≤ D := by
  have s : T.image x ⊆ A := image_subset_iff.mpr mem
  rw [←sum_image (f := fun b => (k (x r) b)^2) inj]
  exact (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => sq_nonneg _)).trans (b.row _ (mem r ti))
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section
variable {X R : Type} [Fintype X] [Fintype R] {A : X → R → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def solutions (A : X → R → ℝ) : Submodule ℝ (EuclideanSpace ℝ X) := {
  carrier := {x | ∀ r, ∑ j, A j r * x j = 0},
  zero_mem' := by simp,
  smul_mem' := by
    intro c x hx r
    change ∑ j, A j r * (c*x j) = 0
    simp only [mul_left_comm (A _ _) c,←mul_sum,hx r,mul_zero], add_mem' := by
    intro x y hx hy r
    change ∑ j, A j r * (x j + y j) = 0
    simp only [mul_add,sum_add_distrib,hx r,hy r,zero_add] }
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def gramError (A : X → R → ℝ) (i j : X) :=
  (if i = j then (1:ℝ) else 0) - ∑ r, A i r * A j r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma fixed (x : solutions A) (i : X) : ∑ j, gramError A i j * x.val j = x.val i := by
  have e : ∀ r, ∑ j, A j r * x.val j = 0 := x.property
  simp only [gramError,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,e,mul_zero,sum_const_zero,sub_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
omit [Fintype R] in
lemma l2_square (x : EuclideanSpace ℝ X) : ‖x‖^2 = ∑ i, (x i)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kernel_le (A : X → R → ℝ) :
    (finrank ℝ (solutions A) : ℝ) ≤ ∑ i, ∑ j, gramError A i j ^ 2 := by
  let b := stdOrthonormalBasis ℝ (solutions A)
  let v := (solutions A).subtypeₗᵢ ∘ b
  have ort : Orthonormal ℝ v := ((solutions A).subtypeₗᵢ.orthonormal_comp_iff).mpr b.orthonormal
  have one (k) : ∑ i, (v k i)^2 = 1 := by rw [←l2_square,ort.norm_eq_one,one_pow]
  have low (i) : (∑ k, (v k i)^2) ≤ ∑ j, gramError A i j ^2 := by
    let u : EuclideanSpace ℝ X := WithLp.toLp 2 (gramError A i)
    have a (k) : inner ℝ (v k) u = v k i := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      exact (sum_congr rfl (fun j _ => mul_comm _ _)).trans (fixed (b k) i)
    have z := ort.sum_inner_products_le (s := univ) u
    rw [l2_square u] at z
    simp only [a,Real.norm_eq_abs,sq_abs] at z
    exact z
  refine le_trans ?_ (sum_le_sum (fun i _ => low i))
  rw [sum_comm]
  simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]
end
end OrchardRoots.Balance
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module RealInnerProductSpace
variable {R : Type} [Fintype R] {M : Submodule ℝ (EuclideanSpace ℝ R)} {A : R → R → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_rank (C : ℝ) (h : ∀ i, WithLp.toLp 2 (A i) ∈ M) (d : ∀ i, A i i = 1) :
    2*C*(Fintype.card R : ℝ) ≤ (∑ i, ∑ j, A i j ^ 2) + C^2 * finrank ℝ M := by
  let b := stdOrthonormalBasis ℝ M
  let a (i : R) : M := ⟨WithLp.toLp 2 (A i),h i⟩
  let c (i : R) := b.repr (a i)
  have one (k) : ∑ i, ((b k).val i)^2 = 1 := by
    rw [←Balance.l2_square,←Submodule.coe_norm,b.orthonormal.norm_eq_one,one_pow]
  have amt (i : R) : (∑ k, (c i k)^2) = ∑ j, A i j ^ 2 := by
    rw [←Balance.l2_square]
    unfold c
    rw [LinearIsometryEquiv.norm_map,Submodule.coe_norm,Balance.l2_square]
  have val (i : R) : ∑ k, c i k * (b k).val i = 1 := by
    let g : M →ₗ[ℝ] ℝ := (LinearMap.proj i).comp
      ((WithLp.linearEquiv 2 ℝ (R → ℝ)).toLinearMap.comp M.subtype)
    have z := congrArg g (b.sum_repr (a i))
    rw [map_sum] at z
    simp only [map_smul,smul_eq_mul] at z
    exact z.trans (d i)
  have each (i : R) : 2*C ≤ (∑ j, A i j ^ 2) + C^2*(∑ k, ((b k).val i)^2) := by
    have z := sum_le_sum (s := univ) (fun k _ =>
      show 2*C*(c i k*(b k).val i) ≤ (c i k)^2+C^2*((b k).val i)^2 by
        nlinarith only [sq_nonneg (c i k - C*(b k).val i)])
    rw [←mul_sum,val,mul_one,sum_add_distrib,amt,←mul_sum] at z
    exact z
  have z := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_add_distrib,←mul_sum _ _ (C^2),sum_comm (f := fun i k => ((b k).val i)^2)] at z
  simpa only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    mul_comm _ (2*C)] using z
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Reads (v : ι → E → ℝ) (k : ι → ι → ℝ) :=
  ∃ (w : ι → ℝ) (u : ι → E → ℝ), ∀ i j, k i j = w i * (u j ⬝ᵥ v i)
variable {v : ι → E → ℝ} {k : ι → ι → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Reads.energy (r : Reads v k) (d : ∀ a ∈ R, k a a = 1) (C : ℝ) :
    2*C*(R.card:ℝ) ≤ (∑ i ∈ R, ∑ j ∈ R, (k i j)^2) + C^2 * dimOn R v := by
  obtain ⟨w,u,e⟩ := r
  let L : (E → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun a j => u j ⬝ᵥ a
      map_add' := fun a b => funext (fun _ => dotProduct_add _ _ _)
      map_smul' := fun c a => funext (fun _ => dotProduct_smul _ _ _) }
  let F := (WithLp.linearEquiv 2 ℝ (R → ℝ)).symm.toLinearMap.comp L
  let M := (Submodule.span ℝ (v '' (R : Set ι))).map F
  let a (i j : R) := k i j
  have h (i : R) : WithLp.toLp 2 (a i) ∈ M := by
    have b : WithLp.toLp 2 (a i) = w i • F (v i) := by
      apply (WithLp.linearEquiv 2 ℝ (R → ℝ)).injective
      funext j
      exact e i j
    rw [b]
    exact M.smul_mem _ (Submodule.mem_map_of_mem
      (Submodule.subset_span (Set.mem_image_of_mem v i.property)))
  have z := energy_rank C h fun i => d i i.property
  rw [Fintype.card_coe] at z
  have eq : (∑ i, ∑ j, (a i j)^2) = ∑ i ∈ R, ∑ j ∈ R, (k i j)^2 := by
    rw [←sum_coe_sort R]
    exact sum_congr rfl fun i _ => sum_coe_sort R (fun j => (k i j)^2)
  rw [eq] at z
  exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Submodule.finrank_map_le F _)) (sq_nonneg _)) _)
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
open Matrix
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pairVector {E G : Type} (p : E → ℝ) (q : G → ℝ) : E × G → ℝ :=
  fun i => p i.1 * q i.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pair_dot (p v : E → ℝ) (q w : G → ℝ) :
    pairVector p q ⬝ᵥ pairVector v w = (p ⬝ᵥ v) * (q ⬝ᵥ w) := by
  simp only [dotProduct,Fintype.sum_prod_type,pairVector,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Reads.pair {k h : ι → ι → ℝ} {v : ι → E → ℝ} {w : ι → G → ℝ}
    (r : Reads v k) (s : Reads w h) :
    Reads (fun a => pairVector (v a) (w a)) fun a b => k a b*h a b := by
  obtain ⟨d,b,e⟩ := r
  obtain ⟨t,c,u⟩ := s
  refine ⟨fun i => d i*t i,fun j => pairVector (b j) (c j),?_⟩
  intro a l
  dsimp only
  rw [e,u,pair_dot]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma reads_rating (B : Matrix E E ℝ) (p : ι → E → ℝ) :
    Reads p (fun a b => rating B (p a) (p b)) := by
  refine ⟨fun i => scale (B *ᵥ p i),fun j => radial (B *ᵥ p j) ᵥ* B,?_⟩
  intro i j
  dsimp only
  rw [rating,dotProduct_comm,normalized_dot,dotProduct_mulVec]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def joint {E G α ι : Type} (f : α → E → ℝ) (g : α → G → ℝ) (x z : ι → α) :=
  fun a => pairVector (f (x a)) (g (z a))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Reads.pull {k : α → α → ℝ} (r : Reads f k) (x : ι → α) :
    Reads (f ∘ x) (fun a b => k (x a) (x b)) := by
  obtain ⟨d,b,e⟩ := r
  exact ⟨d ∘ x,b ∘ x,fun i j => e (x i) (x j)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Wide.kernel (np : 0 < n) (sz : A.card ≤ n)
    (h : Wide n J D A f) (inj : Set.InjOn f A) :
    ∃ X ⊆ A, J*(A \ X).card < n ∧
      ∃ k : α → α → ℝ, Budget (4*(D+1)) X k ∧ Reads f k := by
  obtain ⟨V,v,exc,F,ok,c,fd⟩ := basis_cover np sz h
  obtain ⟨B,b⟩ := correlate ok fd c (inj.mono v)
  exact ⟨V,v,exc,_,b,reads_rating B f⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem product_energy {k h : α → α → ℝ} (r : Reads f k) (s : Reads g h)
    (d : ∀ i ∈ R, k (x i) (x i) = 1) (e : ∀ i ∈ R, h (z i) (z i) = 1) (C : ℝ) :
    2*C*(R.card:ℝ) ≤ (∑ i ∈ R, ∑ j ∈ R, (k (x i) (x j))^2 * (h (z i) (z j))^2) +
      C^2 * dimOn R (joint f g x z) := by
  have t := ((r.pull x).pair (s.pull z)).energy (R := R) (fun i hi =>
    by rw [d i hi,e i hi,one_mul]) C
  simp only [mul_pow] at t
  exact t
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def together (D : ℕ) (k h : α → α → ℝ) (x z : ι → α) (r s : ι) :=
  strong D k (x r) (x s) ∧ strong D h (z r) (z s)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def links (D : ℕ) (k h : α → α → ℝ) (x z : ι → α) (R : Finset ι) (r : ι) :=
  R.filter fun s => together D k h x z r s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure OnBlock (D : ℕ) (k h : α → α → ℝ) (x z : ι → α) (R : Finset ι) : Prop where
  left : ∀ i ∈ R, ∑ j ∈ R, (k (x i) (x j))^2 ≤ D
  right : ∀ i ∈ R, ∑ j ∈ R, (h (z i) (z j))^2 ≤ D
  diag : ∀ i ∈ R, k (x i) (x i) = 1 ∧ h (z i) (z i) = 1
  one : ∀ i ∈ R, ∀ j ∈ R, (k (x i) (x j))^2 ≤ 1 ∧ (h (z i) (z j))^2 ≤ 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma OnBlock.one_entry (b : OnBlock D k h x z R) (tr : r ∈ R) (ts : s ∈ R) :
    2*(D:ℝ)*((k (x r) (x s))^2 * (h (z r) (z s))^2) ≤
      (if together D k h x z r s then 2*(D:ℝ) else 0) +
        (k (x r) (x s))^2 + (h (z r) (z s))^2 := by
  by_cases p : together D k h x z r s
  · rw [if_pos p]
    obtain ⟨a,c⟩ := b.one r tr s ts
    have e : (k (x r) (x s))^2 * (h (z r) (z s))^2 ≤ 1 := by
      simpa using mul_le_mul a c (sq_nonneg _) zero_le_one
    exact (mul_le_of_le_one_right (by positivity) e).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))
  rw [if_neg p,zero_add]
  unfold together strong at p
  by_cases t : 1 ≤ 2*(D:ℝ)*(k (x r) (x s))^2
  · have e := le_of_not_ge (fun q => p ⟨t,q⟩)
    rw [mul_comm ((k _ _)^2),←mul_assoc]
    exact (mul_le_of_le_one_left (sq_nonneg _) e).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [←mul_assoc]
  exact (mul_le_of_le_one_left (sq_nonneg _) (le_of_not_ge t)).trans
    (le_add_of_nonneg_left (sq_nonneg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma OnBlock.heavy (b : OnBlock D k h x z R) (dp : 0 < D) (tr : r ∈ R)
    (no : (links D k h x z R r).card < m) :
    ∑ s ∈ R, (k (x r) (x s))^2 * (h (z r) (z s))^2 ≤ m := by
  have p : 0 < 2*(D:ℝ) := by positivity
  have t := sum_le_sum (s := R) fun s hs => b.one_entry tr hs
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ p
  refine t.trans ?_
  have e : ((links D k h x z R r).card : ℝ) + 1 ≤ m := by exact_mod_cast no
  have z' := mul_le_mul_of_nonneg_left e p.le
  unfold links at z'
  linarith only [z',b.left r tr,b.right r tr]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem OnBlock.rank (b : OnBlock D k h x z R) (dp : 0 < D)
    (l : Reads f k) (j : Reads g h) (mp : 0 < m)
    (no : ∀ i ∈ R, (links D k h x z R i).card < m) :
    R.card ≤ m * dimOn R (joint f g x z) := by
  have q := product_energy l j (x := x) (z := z)
    (fun i hi => (b.diag i hi).1) (fun i hi => (b.diag i hi).2) m
  have t := sum_le_sum (s := R) fun i hi => b.heavy dp hi (no i hi)
  rw [sum_const,nsmul_eq_mul] at t
  have w : (R.card : ℝ) ≤ m * dimOn R (joint f g x z) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
    nlinarith only [q,t]
  exact_mod_cast w
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Unique (A : Finset α) (T : Finset ι) (x y z : ι → α) : Prop where
  first : ∀ i ∈ T, x i ∈ A
  middle : ∀ i ∈ T, y i ∈ A
  last : ∀ i ∈ T, z i ∈ A
  left : ∀ i ∈ T, ∀ j ∈ T, x i = x j → y i = y j → i = j
  right : ∀ i ∈ T, ∀ j ∈ T, z i = z j → y i = y j → i = j
  ends : ∀ i ∈ T, ∀ j ∈ T, x i = x j → z i = z j → i = j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Unique.sub (d : Unique A T x y z) (q : R ⊆ T) :
    Unique A R x y z :=
  ⟨fun _ h => d.first _ (q h),fun _ h => d.middle _ (q h),fun _ h => d.last _ (q h),
    fun _ h _ e => d.left _ (q h) _ (q e),fun _ h _ e => d.right _ (q h) _ (q e),
    fun _ h _ e => d.ends _ (q h) _ (q e)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Unique.flip (d : Unique A T x y z) : Unique A T z y x :=
  ⟨d.last,d.middle,d.first,d.right,d.left,fun i u j v a b => d.ends i u j v b a⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def pencil (T : Finset ι) (y : ι → α) (p : α) := T.filter fun a => y a = p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pencil_mono (y : ι → α) (p : α) (s : R ⊆ T) : pencil R y p ⊆ pencil T y p :=
  filter_subset_filter _ s
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Unique.inside (d : Unique A T x y z) (p : α) :
    Set.InjOn x (Metric.pencil T y p) := by
  intro a ha b hb e
  obtain ⟨a',pa⟩ := mem_filter.mp ha
  obtain ⟨b',pb⟩ := mem_filter.mp hb
  exact d.left a a' b b' e (pa.trans pb.symm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Unique.at_pivot (d : Unique A T x y z) (p : α)
    (b : Budget D X k) (c : Budget D Z h)
    (a : ∀ i ∈ T, x i ∈ X) (e : ∀ i ∈ T, z i ∈ Z) :
    OnBlock D k h x z (pencil T y p) := by
  have u (i) (hi : i ∈ pencil T y p) := a i (mem_filter.mp hi).1
  have v (i) (hi : i ∈ pencil T y p) := e i (mem_filter.mp hi).1
  exact ⟨fun _ hi => b.transfer u (d.inside p) hi,fun _ hi => c.transfer v (d.flip.inside p) hi,
    fun _ hi => ⟨b.diag _ (u _ hi),c.diag _ (v _ hi)⟩,
    fun _ hi _ hj => ⟨b.unit _ (u _ hi) _ (u _ hj),c.unit _ (v _ hi) _ (v _ hj)⟩⟩
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def total {ι α E : Type} (A : Finset α) (T : Finset ι) (y : ι → α) (v : ι → E → ℝ) :=
  ∑ p ∈ A, dimOn (pencil T y p) v
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def crowded (m D : ℕ) (k h : α → α → ℝ) (x y z : ι → α) (T : Finset ι) :=
  T.filter fun i => m ≤ (links D k h x z (pencil T y (y i)) i).card
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dim_mono (v : ι → E → ℝ) (s : U ⊆ T) : dimOn U v ≤ dimOn T v :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono s))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma total_mono (A : Finset α) (y : ι → α) (v : ι → E → ℝ) (s : U ⊆ T) :
    total A U y v ≤ total A T y v :=
  sum_le_sum fun p _ => dim_mono v (pencil_mono y p s)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem total_lower (d : Unique A T x y z)
    (b : Budget D X k) (c : Budget D Z h) (dp : 0 < D)
    (a : ∀ i ∈ T, x i ∈ X) (e : ∀ i ∈ T, z i ∈ Z)
    (l : Reads f k) (j : Reads g h) (mp : 0 < m) :
    T.card ≤ m * total A T y (joint f g x z) + (crowded m D k h x y z T).card := by
  let V := crowded m D k h x y z T
  let W := T \ V
  have sub : W ⊆ T := sdiff_subset
  have per (p : α) (_ : p ∈ A) :
      (pencil W y p).card ≤ m * dimOn (pencil T y p) (joint f g x z) := by
    refine le_trans ?_ (Nat.mul_le_mul_left m
      (dim_mono (joint f g x z) (pencil_mono y p sub)))
    refine ((d.sub sub).at_pivot p b c (fun i hi => a i (sub hi))
      (fun i hi => e i (sub hi))).rank dp l j mp ?_
    intro i hi
    obtain ⟨wi,eq⟩ := mem_filter.mp hi
    obtain ⟨t,nv⟩ := mem_sdiff.mp wi
    rw [←eq]
    by_contra! many
    apply nv
    exact mem_filter.mpr ⟨t,many.trans
      (card_le_card (filter_subset_filter _ (pencil_mono y (y i) sub)))⟩
  have cov : Set.MapsTo y W A := fun _ h => d.middle _ (sub h)
  have sz := card_eq_sum_card_fiberwise cov
  have eq : W.card + V.card = T.card := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [←eq]
  refine Nat.add_le_add_right ?_ _
  rw [sz,total,mul_sum]
  exact sum_le_sum per
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Key (D : ℕ) := Fin (2*D*D + 1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Arrow (D : ℕ) := Key D × Key D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Budget.keys (b : Budget D A k) :
    ∃ c : α → α → Key D, ∀ a ∈ A, Set.InjOn (c a) (Metric.friends D A k a) := by
  have e (a : α) : ∃ d : α → Key D,
      a ∈ A → Set.InjOn d (Metric.friends D A k a) := by
    by_cases ha : a ∈ A
    · let W := Metric.friends D A k a
      have w : W.card ≤ 2*D*D+1 := le_trans (b.friends ha) (Nat.le_succ _)
      obtain ⟨t⟩ : Nonempty (↥W ↪ Key D) :=
        Function.Embedding.nonempty_of_card_le (by simpa using w)
      refine ⟨fun p => if g : p ∈ W then t ⟨p,g⟩ else 0,?_⟩
      intro _ p hp q hq eq
      change p ∈ W at hp
      change q ∈ W at hq
      dsimp only at eq
      rw [dif_pos hp,dif_pos hq] at eq
      exact congrArg Subtype.val (t.injective eq)
    exact ⟨fun _ => 0,fun g => (ha g).elim⟩
  choose c p using e
  exact ⟨c,p⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Budget.labels (b : Budget D A k) :
    ∃ c : α → α → Arrow D, ∀ a ∈ A, ∀ b ∈ A, ∀ u ∈ A, ∀ v ∈ A,
      strong D k a u → strong D k b v → c a u = c b v → (a = b ↔ u = v) := by
  obtain ⟨f,s⟩ := b.keys
  refine ⟨fun a u => (f a u,f u a),?_⟩
  intro a ha d hd u hu v hv e t eq
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  constructor
  · rintro rfl
    exact s a ha (mem_filter.mpr ⟨hu,e⟩) (mem_filter.mpr ⟨hv,t⟩) l
  rintro rfl
  exact s u hu (mem_filter.mpr ⟨ha,b.flip e⟩) (mem_filter.mpr ⟨hd,b.flip t⟩) r
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Aligned (T U : Finset ι) (x y z : ι → α) (w : Fin m → ι → ι) : Prop where
  sub : U ⊆ T
  mem : ∀ i, ∀ a ∈ U, w i a ∈ T
  pivot : ∀ a ∈ U, ∀ i, y (w i a) = y a
  diff : ∀ a ∈ U, Function.Injective (fun i => w i a)
  fst : ∀ i, ∀ a ∈ U, ∀ b ∈ U, x a = x b ↔ x (w i a) = x (w i b)
  snd : ∀ i, ∀ a ∈ U, ∀ b ∈ U, z a = z b ↔ z (w i a) = z (w i b)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Palette (D m : ℕ) := Fin m → Arrow D × Arrow D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma match_rows (b : Budget D X k) (c : Budget D Z h)
    (a : ∀ i ∈ T, x i ∈ X) (e : ∀ i ∈ T, z i ∈ Z)
    (np : 0 < n) (mass : n^2 ≤ C*(crowded m D k h x y z T).card) :
    ∃ U ⊆ T, n^2 ≤ C * Fintype.card (Palette D m) * U.card ∧
      ∃ w : Fin m → ι → ι, Aligned T U x y z w := by
  let R := crowded m D k h x y z T
  have rt : R ⊆ T := filter_subset ..
  obtain ⟨r₀,_⟩ := Motion.dense_nonempty np mass
  let _ : Nonempty ι := ⟨r₀⟩
  let L (r : ι) := links D k h x z (pencil T y (y r)) r
  have can (r) (hr : r ∈ R) : ∃ u : Fin m → ι, Function.Injective u ∧ ∀ j, u j ∈ L r := by
    have t : m ≤ (L r).card := (mem_filter.mp hr).2
    obtain ⟨i⟩ : Nonempty (Fin m ↪ ↥(L r)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using t)
    exact ⟨fun j => i j,Subtype.val_injective.comp i.injective,fun j => (i j).property⟩
  choose! g gg using can
  let w (i : Fin m) (r : ι) := g r i
  have ok (r) (hr : r ∈ R) (i) :
      (w i r ∈ T ∧ y (w i r) = y r) ∧ together D k h x z r (w i r) := by
    obtain ⟨hz,p⟩ := mem_filter.mp ((gg _ hr).2 i)
    exact ⟨mem_filter.mp hz,p⟩
  obtain ⟨u,hu⟩ := b.labels
  obtain ⟨v,hv⟩ := c.labels
  let col (r : ι) : Palette D m := fun i =>
    (u (x r) (x (w i r)),v (z r) (z (w i r)))
  obtain ⟨q,W,sub,size,same⟩ := Motion.color col np mass
  refine ⟨W,sub.trans rt,size,w,sub.trans rt,fun i r hr => (ok r (sub hr) i).1.1,
    fun r hr i => (ok r (sub hr) i).1.2,fun r hr => (gg _ (sub hr)).1,?_,?_⟩
  · intro i r hr s hs
    have p := ok r (sub hr) i
    have t := ok s (sub hs) i
    exact hu _ (a _ (rt (sub hr))) _ (a _ (rt (sub hs))) _ (a _ p.1.1) _ (a _ t.1.1)
      p.2.1 t.2.1 (congrArg Prod.fst (congrFun ((same _ hr).trans (same _ hs).symm) i))
  intro i r hr s hs
  have p := ok r (sub hr) i
  have t := ok s (sub hs) i
  exact hv _ (e _ (rt (sub hr))) _ (e _ (rt (sub hs))) _ (e _ p.1.1) _ (e _ t.1.1)
    p.2.2 t.2.2 (congrArg Prod.snd (congrFun ((same _ hr).trans (same _ hs).symm) i))
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def shaped (T : Finset ι) (x z : ι → α) (X Z : Finset α) :=
  T.filter fun i => x i ∈ X ∧ z i ∈ Z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Unique.erase (d : Unique A T x y z) (V : Finset α) :
    (T.filter (fun a => x a ∈ V)).card ≤ V.card*A.card := by
  rw [←card_product]
  refine card_le_card_of_injOn (fun a => (x a,y a)) ?_ ?_
  · intro i hi
    obtain ⟨t,e⟩ := mem_filter.mp hi
    exact mem_product.mpr ⟨e,d.middle _ t⟩
  intro i hi j hj e
  exact d.left _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
    (Prod.mk.inj e).1 (Prod.mk.inj e).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem trim_active (d : Unique A T x y z)
    (first : ∀ a ∈ T, x a ∈ B) (last : ∀ a ∈ T, z a ∈ B)
    (b : J*(B \ X).card < A.card) (c : J*(B \ Z).card < A.card) :
    J*T.card ≤ J*(shaped T x z X Z).card + 2*A.card^2 := by
  let V := T.filter fun a => x a ∈ B \ X
  let W := T.filter fun a => z a ∈ B \ Z
  have sub : T ⊆ shaped T x z X Z ∪ (V ∪ W) := by
    intro i hi
    by_cases t : x i ∈ X
    · by_cases q : z i ∈ Z
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,t,q⟩)
      exact mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨last _ hi,q⟩⟩))
    exact mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨first _ hi,t⟩⟩))
  have v : J*V.card ≤ A.card^2 := by
    refine (Nat.mul_le_mul_left J (d.erase (B \ X))).trans ?_
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ b.le
  have w : J*W.card ≤ A.card^2 := by
    refine (Nat.mul_le_mul_left J (d.flip.erase (B \ Z))).trans ?_
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul_right _ c.le
  have t := Nat.mul_le_mul_left J ((card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)))
  rw [mul_add,mul_add] at t
  omega
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Module
variable {E G α ι : Type} [Fintype E] [Fintype G] {R : Finset ι} {A X : Finset α}
  {x y z : ι → α} {f : α → E → ℝ} {g : α → G → ℝ} {n D J K : ℕ}
variable {T U : Finset ι} {h k : α → α → ℝ} {p : α} {r s l : ι} {m C : ℕ}
variable {W Y Z B : Finset α} {P Q V : Finset ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def price (D m C : ℕ) := 4*C * Fintype.card (Palette (4*(D+1)) m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma price_pos (D m : ℕ) (cp : 0 < C) : 0 < price D m C := by
  unfold price
  exact Nat.mul_pos (by positivity) Fintype.card_pos
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem active_alt (d : Unique A T x y z)
    (subB : B ⊆ A) (first : ∀ a ∈ T, x a ∈ B) (last : ∀ a ∈ T, z a ∈ B)
    (np : 0 < A.card) (mp : 0 < m) (mass : A.card^2 ≤ C*T.card)
    (fi : Set.InjOn f B) (gi : Set.InjOn g B)
    (fw : Wide A.card (8*C) D B f) (gw : Wide A.card (8*C) D B g)
    (low : 2*C*m * total A T y (joint f g x z) < A.card^2) :
    ∃ U ⊆ T, A.card^2 ≤ price D m C * U.card ∧
      ∃ w : Fin m → ι → ι, Aligned T U x y z w := by
  obtain ⟨L,_,small,k,b,l⟩ := fw.kernel np (card_le_card subB) fi
  obtain ⟨R,_,few,h,c,r⟩ := gw.kernel np (card_le_card subB) gi
  let V := shaped T x z L R
  have sub : V ⊆ T := filter_subset ..
  have a (i) (hi : i ∈ V) : x i ∈ L := (mem_filter.mp hi).2.1
  have e (i) (hi : i ∈ V) : z i ∈ R := (mem_filter.mp hi).2.2
  let W := crowded m (4*(D+1)) k h x y z V
  have count : V.card ≤ m * total A T y (joint f g x z) + W.card :=
    (total_lower (d.sub sub) b c (by positivity) a e l r mp).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left m (total_mono A y (joint f g x z) sub)) _)
  have size : A.card^2 ≤ 4*C*W.card := by
    have t : 8*C*T.card ≤ 8*C*V.card + 2*A.card^2 := trim_active d first last small few
    nlinarith only [t,mass,low,Nat.mul_le_mul_left (8*C) count]
  obtain ⟨U,s,q,w,o⟩ := match_rows b c a e np size
  exact ⟨U,s.trans sub,q,w,s.trans sub,fun i a ha => sub (o.mem i a ha),
    o.pivot,o.diff,o.fst,o.snd⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_alt (d : Unique A T x y z)
    (np : 0 < A.card) (mp : 0 < m) (mass : A.card^2 ≤ C*T.card)
    (fi : Set.InjOn f A) (gi : Set.InjOn g A)
    (fw : Wide A.card (8*C) D A f) (gw : Wide A.card (8*C) D A g)
    (low : 2*C*m * total A T y (joint f g x z) < A.card^2) :
    ∃ U ⊆ T, A.card^2 ≤ price D m C * U.card ∧
      ∃ w : Fin m → ι → ι, Aligned T U x y z w :=
  active_alt d Subset.rfl d.first d.last np mp mass fi gi fw gw low
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem aligned_sparse (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → avoids A A.card K 3 →
      Table A S x z y s → C*S.card < A.card^2 := by
  obtain ⟨d,B,K,N,bp,kp,left⟩ := endpoint ι k (C*k) i j l ij il jl hk (by positivity) m
  obtain ⟨d',B',K',N',_,kp',right⟩ := endpoint ι k B i j l ij il jl hk bp m
  obtain ⟨J,M,_,finish⟩ := no_guides k (max d d') (B'*27) hk
  refine ⟨max (max K K') J,max (max N N') M,by omega,?_⟩
  intro I A S x z y s big cap av o
  by_contra! mass
  have h := capped_of_green cap
  obtain ⟨U,us,le,rev⟩ := thin_reverse h o ij
  have mU : A.card^2 ≤ C*k*U.card :=
    mass.trans ((Nat.mul_le_mul_left _ le).trans_eq (mul_assoc ..).symm)
  obtain ⟨F,df,V,vu,mV,r⟩ :=
    left (by omega) le_rfl h (weaken av (by omega)) (o.sub us) mU
  have hV := o.sub (vu.trans us)
  have revV : ReverseUnique V z y :=
    fun a ha b hb => rev a (vu ha) b (vu hb)
  obtain ⟨G,dg,W,wv,mW,t⟩ :=
    right (by omega) le_rfl h (weaken av (by omega)) (reverse_table hV revV) mV
  have revW : ReverseUnique W z y :=
    fun a ha b hb => revV a (wv ha) b (wv hb)
  obtain ⟨T,tw,mt,L,planar,size,eq⟩ := slot_table cap (hV.sub wv) revW ij
  have mL : A.card^2 ≤ B'*27*L.T.card := by
    rw [size,mul_assoc]
    exact mW.trans (Nat.mul_le_mul_left _ mt)
  refine finish (by omega) planar (weaken av (by omega)) Subset.rfl mL
    (df.trans (le_max_left ..)) (dg.trans (le_max_right ..)) ?_
  intro u hu
  rw [eq] at hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨r _ (wv (tw ha)),t _ (tw ha)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem table_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {A : Finset P} {S : Finset I}
      {x z : I → Fin (k+3) → P} {y : I → P} {s : I → Fin (k+3) → ℝ},
      N ≤ A.card → Green69.AtMostOnLine k A → Table A S x z y s →
      δ*(A.card:ℝ)^2 ≤ S.card → ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,hc,fromReal⟩ := reciprocal_budget δ hd
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨K,N,kp,sparse⟩ := aligned_sparse (Fin (k+3)) k C i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk hc (by simp)
  refine ⟨(K:ℝ)⁻¹,by positivity,N,?_⟩
  intro I A S x z y s big cap o mass
  exact capture_of_failure kp fun av => (sparse big cap av o).not_ge (fromReal _ _ mass)
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Metric
open Finset
open scoped Classical
noncomputable section
open Motion Green69 OMA.R_Green69_green_69_R1_H2_R1
variable {E G : Type} [Fintype E] [Fintype G] {A : Finset P} {T U : Finset Line}
  {p : Marks} {f : P → E → ℝ} {g : P → G → ℝ} {n C D K m : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slot (p : Marks) (i : Fin 3) (l : Line) := p l i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma from_marked (o : Marked A T p) :
    Unique A T (slot p 1) (slot p 0) (slot p 2) :=
  ⟨fun _ h => ((o _ h).2.1 1).1,fun _ h => ((o _ h).2.1 0).1,
    fun _ h => ((o _ h).2.1 2).1,
    fun u hu v hv a b => marked_pair_unique o 0 u hu v hv b a,
    marked_pair_unique o 2,marked_pair_unique o 1⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Aligned.slots {w : Fin m → Line → Line}
    (d : Aligned T U (slot p 1) (slot p 0) (slot p 2) w) (i : Fin m) :
    parallelLists T U p 0 (w i) := by
  refine ⟨fun a ha => ⟨d.mem i a ha,d.pivot a ha i⟩,?_⟩
  intro j a ha b hb
  fin_cases j
  · change slot p 0 _ = slot p 0 _ ↔ slot p 0 _ = slot p 0 _
    rw [d.pivot a ha i,d.pivot b hb i]
  · exact (d.fst i a ha b hb).symm
  exact (d.snd i a ha b hb).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem green_rank (k C D : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {E G : Type} [Fintype E] [Fintype G]
      {A : Finset P} {T : Finset Line} {p : Marks} {f : P → E → ℝ} {g : P → G → ℝ},
      N ≤ A.card → AtMostOnLine k A → Marked A T p → A.card^2 ≤ C*T.card →
      Set.InjOn f A → Set.InjOn g A → Wide A.card (8*C) D A f → Wide A.card (8*C) D A g →
      2*C*(k+3)*total A T (slot p 0) (joint f g (slot p 1) (slot p 2)) < A.card^2 →
      ∃ V ⊆ A, c*A.card ≤ V.card ∧ OnCubic V := by
  let L := price D (k+3) C
  have lp : (0:ℝ) < L := by exact_mod_cast price_pos D (k+3) cp
  obtain ⟨c,pos,N,get⟩ := Cross.table_cubic k kp (L:ℝ)⁻¹ (by positivity)
  refine ⟨c,pos,N+1,?_⟩
  intro E G _ _ A T p f g big cap o mass fi gi fw gw low
  obtain ⟨U,sub,high,w,d⟩ := rank_alt (from_marked o) (by omega)
    (by positivity) mass fi gi fw gw low
  obtain ⟨x,z,y,s,t⟩ := joins_to_table (0 : Fin (k+3)) o sub w d.slots d.diff
  refine get (by omega) cap t ?_
  rw [inv_mul_le_iff₀ lp]
  exact_mod_cast high
end
end OrchardRoots.Metric
end
section
namespace OrchardRoots.Net
open Finset
open scoped Classical
noncomputable section
open OrchardRoots.Metric
variable {α β ι : Type} {A : Finset α} {T U : Finset ι} {x y z : ι → α}
    {b : α → β} {m D K M C n k B : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weight (b : α → β) (x y : α) : ℝ := if b y = b x then 1 else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def small (A : Finset α) (b : α → β) (D : ℕ) :=
  ∀ a, (A.filter fun i => b i = a).card ≤ D
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma budget (h : small A b D) : Budget D A (weight b) := by
  refine ⟨fun a c => ?_,fun a _ => ?_,fun a _ c _ => ?_,fun a _ => ?_⟩
  · simp [weight,eq_comm]
  · simp [weight]
  · unfold weight
    split <;> norm_num
  simpa [weight,ite_pow,← sum_filter] using Nat.cast_le (α := ℝ) |>.mpr (h (b a))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma strong_of (hd : 0 < D) {u v : α} (q : b u = b v) :
    strong D (weight b) u v := by
  have : (1:ℝ) ≤ D := by exact_mod_cast hd
  rw [strong,weight,if_pos q.symm]
  linarith

end
end OrchardRoots.Net
end
end
