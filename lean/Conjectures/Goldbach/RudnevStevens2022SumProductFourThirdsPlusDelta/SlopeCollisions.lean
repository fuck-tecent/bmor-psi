import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.Slopes

namespace RudnevStevens

noncomputable section

open Finset

def slopeVector (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, r * p.1 + s * p.2)

def slopeSums (X Y : Finset ℝ) (r s : ℝ) : Finset (ℝ × ℝ) :=
  (X ×ˢ Y).image (slopeVector r s)

def slopeCoordinates (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.2 - s * p.1) / (r - s), (p.2 - r * p.1) / (s - r))

theorem slopeCoordinates_slopeVector {r s : ℝ} (hrs : r ≠ s) (p : ℝ × ℝ) :
    slopeCoordinates r s (slopeVector r s p) = p := by
  ext <;> dsimp [slopeCoordinates, slopeVector] <;>
    field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm] <;> ring

theorem slopeVector_slopeCoordinates {r s : ℝ} (hrs : r ≠ s) (p : ℝ × ℝ) :
    slopeVector r s (slopeCoordinates r s p) = p := by
  ext <;> dsimp [slopeCoordinates, slopeVector] <;>
    field_simp [sub_ne_zero.mpr hrs, sub_ne_zero.mpr hrs.symm] <;> ring

theorem slopeSums_swap (X Y : Finset ℝ) (r s : ℝ) :
    slopeSums X Y r s = slopeSums Y X s r := by
  ext p
  constructor <;> intro h
  · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(y,x), mem_product.mpr ⟨(mem_product.mp hxy).2,
      (mem_product.mp hxy).1⟩, Prod.ext (add_comm _ _) (add_comm _ _)⟩
  · obtain ⟨⟨y,x⟩, hyx, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨(mem_product.mp hyx).2,
      (mem_product.mp hyx).1⟩, Prod.ext (add_comm _ _) (add_comm _ _)⟩

def slopeTriples (X Y Z : Finset ℝ) (a b : ℝ) : Finset ((ℝ × ℝ) × ℝ) :=
  ((X ×ˢ Y) ×ˢ Z).filter (fun p => p.2 = a * p.1.1 + b * p.1.2)

def collisionTriple (r s t u : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (slopeCoordinates r s p, (slopeCoordinates t u p).1)

theorem collisionTriple_injective {r s t u : ℝ} (hrs : r ≠ s) :
    Function.Injective (collisionTriple r s t u) := by
  intro p q hpq
  have h := congrArg (fun z : (ℝ × ℝ) × ℝ => slopeVector r s z.1) hpq
  simpa only [collisionTriple, slopeVector_slopeCoordinates hrs] using h

theorem collisionTriple_mem {X Y Z W : Finset ℝ} {r s t u : ℝ}
    (hrs : r ≠ s) (htu : t ≠ u) {p : ℝ × ℝ}
    (hp : p ∈ slopeSums X Y r s ∩ slopeSums Z W t u) :
    collisionTriple r s t u p ∈ slopeTriples X Y Z ((r-u)/(t-u)) ((s-u)/(t-u)) := by
  obtain ⟨hrs', htu'⟩ := mem_inter.mp hp
  obtain ⟨⟨x,y⟩, hxy, hfirst⟩ := mem_image.mp hrs'
  obtain ⟨⟨z,w⟩, hzw, hsecond⟩ := mem_image.mp htu'
  have hcoords₁ : slopeCoordinates r s p = (x,y) := hfirst ▸ slopeCoordinates_slopeVector hrs _
  have hcoords₂ : slopeCoordinates t u p = (z,w) := hsecond ▸ slopeCoordinates_slopeVector htu _
  have h := hfirst.trans hsecond.symm
  have hx : x + y = z + w := congrArg Prod.fst h
  have hy : r*x + s*y = t*z + u*w := congrArg Prod.snd h
  simp only [collisionTriple, hcoords₁, hcoords₂, slopeTriples, mem_filter, mem_product]
  refine ⟨⟨mem_product.mp hxy, (mem_product.mp hzw).1⟩, ?_⟩
  field_simp [sub_ne_zero.mpr htu]
  linear_combination u * hx - hy

theorem slopeCollision_card_le (X Y Z W : Finset ℝ) {r s t u : ℝ}
    (hrs : r ≠ s) (htu : t ≠ u) :
    (slopeSums X Y r s ∩ slopeSums Z W t u).card ≤
      (slopeTriples X Y Z ((r-u)/(t-u)) ((s-u)/(t-u))).card :=
  card_le_card_of_injOn (collisionTriple r s t u)
    (fun _ hp => collisionTriple_mem hrs htu hp) (collisionTriple_injective hrs).injOn

theorem slopeCollision_nondegenerate (F : ℝ → Finset ℝ) {r s t u : ℝ}
    (hrs : r ≠ s) (htu : t ≠ u)
    (hdiff : ¬ ((r = t ∧ s = u) ∨ (r = u ∧ s = t))) :
    ∃ v w : ℝ, ((v,w) = (t,u) ∨ (v,w) = (u,t)) ∧
      (r-w)/(v-w) ≠ 0 ∧ (s-w)/(v-w) ≠ 0 ∧
      (slopeSums (F r) (F s) r s ∩ slopeSums (F t) (F u) t u).card ≤
        (slopeTriples (F r) (F s) (F v) ((r-w)/(v-w)) ((s-w)/(v-w))).card := by
  by_cases hu : r ≠ u ∧ s ≠ u
  · exact ⟨t,u,Or.inl rfl,div_ne_zero (sub_ne_zero.mpr hu.1) (sub_ne_zero.mpr htu),
      div_ne_zero (sub_ne_zero.mpr hu.2) (sub_ne_zero.mpr htu), slopeCollision_card_le _ _ _ _ hrs htu⟩
  · have ht : r ≠ t ∧ s ≠ t := by grind
    refine ⟨u,t,Or.inr rfl,div_ne_zero (sub_ne_zero.mpr ht.1) (sub_ne_zero.mpr htu.symm),
      div_ne_zero (sub_ne_zero.mpr ht.2) (sub_ne_zero.mpr htu.symm), ?_⟩
    rw [slopeSums_swap (F t) (F u)]
    exact slopeCollision_card_le _ _ _ _ hrs htu.symm

def representationDegree (R S : Finset ℝ) (z : ℝ) : ℕ :=
  (R.filter fun y => z+y ∈ S).card

theorem slopeTriples_card_le_degree_sum (X Y Z : Finset ℝ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (slopeTriples X Y Z a b).card ≤
      ∑ z ∈ Z, representationDegree (Y.image (fun y => -b*y)) (X.image (fun x => a*x)) z := by
  classical
  have hmaps : ∀ p ∈ slopeTriples X Y Z a b, p.2 ∈ Z := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun z _ => card_le_card_of_injOn (fun p : (ℝ × ℝ) × ℝ => -b * p.1.2) ?_ ?_
  · rintro ⟨⟨x,y⟩,w⟩ hp
    rcases mem_filter.mp hp with ⟨hp, hw⟩
    rcases mem_filter.mp hp with ⟨hp,hEq⟩
    rcases mem_product.mp hp with ⟨hp, _⟩
    rcases mem_product.mp hp with ⟨hx,hy⟩
    change w = z at hw
    subst w
    change z = a*x + b*y at hEq
    exact mem_filter.mpr ⟨mem_image_of_mem _ hy, mem_image.mpr ⟨x, hx, by linarith⟩⟩
  · rintro ⟨⟨x,y⟩,w⟩ hp ⟨⟨x',y'⟩,w'⟩ hp' heq
    rcases mem_filter.mp hp with ⟨hp, hw⟩
    rcases mem_filter.mp hp' with ⟨hp', hw'⟩
    change w = z at hw
    change w' = z at hw'
    change -b * y = -b * y' at heq
    have hy := mul_left_cancel₀ (neg_ne_zero.mpr hb) heq
    have hx1 : w = a*x + b*y := (mem_filter.mp hp).2
    have hx2 : w' = a*x' + b*y' := (mem_filter.mp hp').2
    have hx : x = x' := mul_left_cancel₀ ha (by rw [hy] at hx1; linarith)
    exact Prod.ext (Prod.ext hx hy) (hw.trans hw'.symm)

theorem exists_degree_shell (Z R S : Finset ℝ) :
    ∃ (Q : Finset ℝ) (j : ℕ), Q ⊆ Z ∧ j ≤ Nat.log 2 R.card ∧
      (∀ z ∈ Q, 2^j ≤ representationDegree R S z ∧
        representationDegree R S z < 2 * 2^j) ∧
      ∑ z ∈ Z, representationDegree R S z ≤
        (Nat.log 2 R.card + 1) * (2 * 2^j * Q.card) := by
  classical
  let d := representationDegree R S
  let T := Z.filter fun z => d z ≠ 0
  let K := range (Nat.log 2 R.card + 1)
  let bins := fun j => T.filter (fun z => Nat.log 2 (d z) = j)
  let W := fun j => ∑ z ∈ bins j, d z
  have hd : ∀ z, d z ≤ R.card := fun _ => card_filter_le _ _
  have hm : ∀ z ∈ T, Nat.log 2 (d z) ∈ K := by
    intro z _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone (hd z)))
  have hsum : ∑ j ∈ K, W j = ∑ z ∈ Z, d z := by
    rw [show ∑ j ∈ K, W j = ∑ z ∈ T, d z from sum_fiberwise_of_maps_to hm d]
    simp only [T, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hz <;> simp_all
  have hK : K.Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image K W hK
  have hband : ∀ z ∈ bins j, 2^j ≤ d z ∧ d z < 2*2^j := by
    intro z hz
    rcases mem_filter.mp hz with ⟨hz,hlog⟩
    rw [← hlog]
    exact ⟨Nat.pow_log_le_self 2 (mem_filter.mp hz).2, by
      simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d z)⟩
  refine ⟨bins j, j, fun z hz => (mem_filter.mp (mem_filter.mp hz).1).1,
    Nat.le_of_lt_succ (mem_range.mp hj), hband, ?_⟩
  have hjle : W j ≤ 2 * 2 ^ j * (bins j).card := by
    calc W j ≤ ∑ _z ∈ bins j, 2*2^j := sum_le_sum (fun z hz => (hband z hz).2.le)
         _ = _ := by simp [Nat.mul_comm]
  calc ∑ z ∈ Z, d z = ∑ i ∈ K, W i := hsum.symm
       _ ≤ ∑ _i ∈ K, W j := sum_le_sum hmax
       _ = (Nat.log 2 R.card + 1) * W j := by simp [K]
       _ ≤ _ := Nat.mul_le_mul_left _ hjle

theorem slopeCollision_degree_shell (F : ℝ → Finset ℝ) {r s t u : ℝ}
    (hrs : r ≠ s) (htu : t ≠ u)
    (hdiff : ¬ ((r = t ∧ s = u) ∨ (r = u ∧ s = t))) :
    ∃ (v w : ℝ) (Q R S : Finset ℝ) (j : ℕ),
      ((v,w) = (t,u) ∨ (v,w) = (u,t)) ∧ Q ⊆ F v ∧
      R.card = (F s).card ∧ S.card = (F r).card ∧ j ≤ Nat.log 2 R.card ∧
      (∀ z ∈ Q, 2^j ≤ representationDegree R S z ∧ representationDegree R S z < 2*2^j) ∧
      (slopeSums (F r) (F s) r s ∩ slopeSums (F t) (F u) t u).card ≤
        (Nat.log 2 R.card + 1) * (2 * 2^j * Q.card) := by
  classical
  obtain ⟨v,w,hvw,ha,hb,hc⟩ := slopeCollision_nondegenerate F hrs htu hdiff
  let R := (F s).image (fun y => -((s-w)/(v-w))*y)
  let S := (F r).image (fun x => ((r-w)/(v-w))*x)
  have hcount := slopeTriples_card_le_degree_sum (F r) (F s) (F v) ha hb
  obtain ⟨Q,j,hQ,hj,hdeg,hsum⟩ := exists_degree_shell (F v) R S
  refine ⟨v,w,Q,R,S,j,hvw,hQ,?_,?_,hj,hdeg,hc.trans (hcount.trans hsum)⟩
  · exact card_image_of_injective _ (mul_right_injective₀ (neg_ne_zero.mpr hb))
  · exact card_image_of_injective _ (mul_right_injective₀ ha)

theorem slopeSums_card (X Y : Finset ℝ) {r s : ℝ} (hrs : r ≠ s) :
    (slopeSums X Y r s).card = X.card * Y.card := by
  rw [slopeSums, card_image_of_injective, card_product]
  exact Function.LeftInverse.injective (slopeCoordinates_slopeVector hrs)

theorem sum_card_le_card_biUnion_add_overlap {ι β : Type*} [DecidableEq β]
    (I : Finset ι) (B : ι → Finset β) (m : ℕ)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (B i ∩ B j).card ≤ m) :
    ∑ i ∈ I, (B i).card ≤ (I.biUnion B).card + I.card ^ 2 * m := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hold := ih (fun j hj k hk => h _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))
    have hnew : (B i ∩ I.biUnion B).card ≤ I.card * m := by
      rw [inter_biUnion]
      calc (I.biUnion (fun j => B i ∩ B j)).card ≤ ∑ j ∈ I, (B i ∩ B j).card := card_biUnion_le
           _ ≤ ∑ _j ∈ I, m := sum_le_sum (fun j hj =>
             h _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) (fun hij => hi (hij ▸ hj)))
           _ = _ := by simp
    have hu := card_union_add_card_inter (B i) (I.biUnion B)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi]
    have hdiff : I.card^2*m + I.card*m ≤ (I.card+1)^2*m := by nlinarith
    omega

def orderedSlopePairs (B : Finset ℝ) : Finset (ℝ × ℝ) :=
  (B ×ˢ B).filter fun p => p.1 < p.2

def bunchVectors (F : ℝ → Finset ℝ) (B : Finset ℝ) : Finset (ℝ × ℝ) :=
  (orderedSlopePairs B).biUnion fun p => slopeSums (F p.1) (F p.2) p.1 p.2

theorem exists_large_slope_collision (F : ℝ → Finset ℝ) (B : Finset ℝ) {τ m : ℕ}
    (hτ : ∀ r ∈ B, τ ≤ (F r).card)
    (h : (bunchVectors F B).card + (orderedSlopePairs B).card^2 * m <
      (orderedSlopePairs B).card * τ^2) :
    ∃ r ∈ B, ∃ s ∈ B, ∃ t ∈ B, ∃ u ∈ B, r < s ∧ t < u ∧ (r,s) ≠ (t,u) ∧
      m < (slopeSums (F r) (F s) r s ∩ slopeSums (F t) (F u) t u).card := by
  classical
  let I := orderedSlopePairs B
  let G := fun p : ℝ × ℝ => slopeSums (F p.1) (F p.2) p.1 p.2
  have hmem {p : ℝ × ℝ} (hp : p ∈ I) : p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 :=
    ⟨(mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2⟩
  have hlow : I.card * τ^2 ≤ ∑ p ∈ I, (G p).card := by
    calc I.card * τ^2 = ∑ _p ∈ I, τ^2 := by simp
         _ ≤ _ := by
           refine sum_le_sum (fun p hp => ?_)
           obtain ⟨h₁,h₂,h₃⟩ := hmem hp
           dsimp [G]
           rw [slopeSums_card _ _ h₃.ne, sq]
           exact Nat.mul_le_mul (hτ _ h₁) (hτ _ h₂)
  by_contra! hn
  have hsmall : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (G i ∩ G j).card ≤ m := by
    rintro ⟨r,s⟩ hrs ⟨t,u⟩ htu hne
    obtain ⟨hr,hs,hlt⟩ := hmem hrs
    obtain ⟨ht,hu,hlt'⟩ := hmem htu
    exact hn r hr s hs t ht u hu hlt hlt' hne
  exact (not_lt_of_ge (hlow.trans (sum_card_le_card_biUnion_add_overlap I G m hsmall))) h

def slopeFiber (A : Finset ℝ) (r : ℝ) : Finset ℝ :=
  A.filter fun x => r*x ∈ A

def pairSumset (A : Finset ℝ) : Finset ℝ :=
  (A ×ˢ A).image fun p => p.1+p.2

theorem bunchVectors_ratio {F : ℝ → Finset ℝ} {B : Finset ℝ}
    (hpos : ∀ r ∈ B, ∀ x ∈ F r, 0 < x) {p : ℝ × ℝ} (hp : p ∈ bunchVectors F B) :
    ∃ r ∈ B, ∃ s ∈ B, r < p.2 / p.1 ∧ p.2 / p.1 < s := by
  obtain ⟨⟨r,s⟩, hpair, hp⟩ := mem_biUnion.mp hp
  rcases mem_filter.mp hpair with ⟨hrs,hrs'⟩
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hx' := hpos r hr x hx
  have hy' := hpos s hs y hy
  have hrs'' : r < s := hrs'
  change ∃ r' ∈ B, ∃ s' ∈ B, r' < (r*x+s*y)/(x+y) ∧ (r*x+s*y)/(x+y) < s'
  refine ⟨r,hr,s,hs,(lt_div_iff₀ (add_pos hx' hy')).mpr ?_,(div_lt_iff₀ (add_pos hx' hy')).mpr ?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hrs'') hy']
  · nlinarith [mul_pos (sub_pos.mpr hrs'') hx']

theorem bunchVectors_disjoint {F : ℝ → Finset ℝ} {B C : Finset ℝ}
    (hpos : ∀ r, ∀ x ∈ F r, 0 < x) (hsep : ∀ r ∈ B, ∀ s ∈ C, r ≤ s) :
    Disjoint (bunchVectors F B) (bunchVectors F C) := by
  refine disjoint_left.mpr fun p hB hC => ?_
  obtain ⟨_,_,r,hr,_,hpr⟩ := bunchVectors_ratio (fun t _ => hpos t) hB
  obtain ⟨s,hs,_,_,hsp,_⟩ := bunchVectors_ratio (fun t _ => hpos t) hC
  exact (not_lt_of_ge (hsep r hr s hs)) (hsp.trans hpr)

theorem bunchVectors_subset_pairSumset (A B : Finset ℝ) :
    bunchVectors (slopeFiber A) B ⊆ pairSumset A ×ˢ pairSumset A := by
  intro p hp
  obtain ⟨⟨r,s⟩, _, hp⟩ := mem_biUnion.mp hp
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact mem_product.mpr ⟨mem_image.mpr ⟨(x,y),
    mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,rfl⟩,
    mem_image.mpr ⟨(r*x,s*y),mem_product.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,rfl⟩⟩

theorem sum_bunchVectors_card_le {A : Finset ℝ} (hpos : ∀ x ∈ A, 0 < x)
    (blocks : Finset (Finset ℝ))
    (hsep : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      (∀ r ∈ B, ∀ s ∈ C, r ≤ s) ∨ (∀ s ∈ C, ∀ r ∈ B, s ≤ r)) :
    ∑ B ∈ blocks, (bunchVectors (slopeFiber A) B).card ≤ (pairSumset A).card^2 := by
  classical
  have hp : ∀ r, ∀ x ∈ slopeFiber A r, 0 < x :=
    fun _ x hx => hpos x (mem_filter.mp hx).1
  have hd : (blocks : Set (Finset ℝ)).PairwiseDisjoint (bunchVectors (slopeFiber A)) := by
    intro B hB C hC hBC
    rcases hsep B hB C hC hBC with h | h
    · exact bunchVectors_disjoint hp h
    · exact (bunchVectors_disjoint hp h).symm
  rw [← card_biUnion hd, sq, ← card_product]
  exact card_le_card (biUnion_subset.mpr (fun B _ => bunchVectors_subset_pairSumset A B))

theorem exists_block_with_large_collision {A : Finset ℝ} (hpos : ∀ x ∈ A, 0 < x)
    (blocks : Finset (Finset ℝ)) {τ m : ℕ}
    (hsep : ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
      (∀ r ∈ B, ∀ s ∈ C, r ≤ s) ∨ (∀ s ∈ C, ∀ r ∈ B, s ≤ r))
    (hτ : ∀ B ∈ blocks, ∀ r ∈ B, τ ≤ (slopeFiber A r).card)
    (h : (pairSumset A).card^2 + (∑ B ∈ blocks, (orderedSlopePairs B).card^2 * m) <
      ∑ B ∈ blocks, (orderedSlopePairs B).card * τ^2) :
    ∃ B ∈ blocks, ∃ r ∈ B, ∃ s ∈ B, ∃ t ∈ B, ∃ u ∈ B,
      r < s ∧ t < u ∧ (r,s) ≠ (t,u) ∧
      m < (slopeSums (slopeFiber A r) (slopeFiber A s) r s ∩
        slopeSums (slopeFiber A t) (slopeFiber A u) t u).card := by
  classical
  have hblock : ∃ B ∈ blocks, (bunchVectors (slopeFiber A) B).card +
      (orderedSlopePairs B).card^2 * m < (orderedSlopePairs B).card * τ^2 := by
    by_contra! hn
    have hs := sum_le_sum hn
    rw [sum_add_distrib] at hs
    have hmax := sum_bunchVectors_card_le hpos blocks hsep
    omega
  obtain ⟨B,hB,hineq⟩ := hblock
  exact ⟨B,hB,exists_large_slope_collision _ B (hτ B hB) hineq⟩

theorem orderedSlopePairs_card (B : Finset ℝ) :
    (orderedSlopePairs B).card = B.card.choose 2 := card_product_filter_lt

theorem exists_consecutive_blocks (D : Finset ℝ) {k : ℕ} (hk : 0 < k) :
    ∃ blocks : Finset (Finset ℝ), blocks.card = D.card / k ∧
      (∀ B ∈ blocks, B ⊆ D ∧ B.card = k) ∧
      ∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C →
        (∀ r ∈ B, ∀ s ∈ C, r ≤ s) ∨ (∀ s ∈ C, ∀ r ∈ B, s ≤ r) := by
  classical
  let e := D.orderEmbOfFin rfl
  let idx (i : Fin (D.card / k)) (j : Fin k) : Fin D.card :=
    ⟨i.val * k + j.val, by
      have h₁ := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
      have h₂ := Nat.div_mul_le_self D.card k
      have h₃ := j.isLt
      rw [Nat.succ_mul] at h₁
      omega⟩
  let B (i : Fin (D.card / k)) := (univ : Finset (Fin k)).image fun j => e (idx i j)
  have hcard : ∀ i, (B i).card = k := by
    intro i
    have hinj : Function.Injective (fun j : Fin k => e (idx i j)) := by
      intro j l h
      have h' := congrArg Fin.val (e.injective h)
      exact Fin.ext (Nat.add_left_cancel h')
    change ((univ : Finset (Fin k)).image _).card = _
    rw [card_image_of_injective _ hinj]
    simp
  have hlt : ∀ i i' : Fin (D.card / k), i < i' → ∀ r ∈ B i, ∀ s ∈ B i', r < s := by
    intro i i' hii' r hr s hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    obtain ⟨l,_,rfl⟩ := mem_image.mp hs
    refine e.strictMono ?_
    change i.val*k+j.val < i'.val*k+l.val
    have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (show i.val < i'.val from hii'))
    rw [Nat.succ_mul] at hmul
    have hj := j.isLt
    omega
  have hinj : Function.Injective B := by
    intro i i' hEq
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (B i).card from (hcard i).symm ▸ hk)
    have hr' : r ∈ B i' := hEq ▸ hr
    rcases lt_trichotomy i i' with h | h | h
    · exact False.elim ((lt_irrefl _) (hlt _ _ h r hr r hr'))
    · exact h
    · exact False.elim ((lt_irrefl _) (hlt _ _ h r hr' r hr))
  refine ⟨univ.image B, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simp
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    refine ⟨?_, hcard i⟩
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact D.orderEmbOfFin_mem rfl _
  · intro b hb c hc hbc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨i',_,rfl⟩ := mem_image.mp hc
    rcases lt_or_gt_of_ne (fun h => hbc (congrArg B h)) with h | h
    · exact Or.inl fun r hr s hs => (hlt _ _ h r hr s hs).le
    · exact Or.inr fun r hr s hs => (hlt _ _ h r hr s hs).le

theorem large_collision_of_numeric_bound {A D : Finset ℝ} {k τ m : ℕ}
    (hk : 0 < k) (hpos : ∀ x ∈ A, 0 < x) (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card)
    (h : (pairSumset A).card^2 + (D.card / k) * ((k.choose 2)^2 * m) <
      (D.card / k) * (k.choose 2 * τ^2)) :
    ∃ r ∈ D, ∃ s ∈ D, ∃ t ∈ D, ∃ u ∈ D, r < s ∧ t < u ∧ (r,s) ≠ (t,u) ∧
      m < (slopeSums (slopeFiber A r) (slopeFiber A s) r s ∩
        slopeSums (slopeFiber A t) (slopeFiber A u) t u).card := by
  classical
  obtain ⟨blocks,hnum,hblocks,hsep⟩ := exists_consecutive_blocks D hk
  have cards : ∀ B ∈ blocks, (orderedSlopePairs B).card = k.choose 2 :=
    fun B hB => (orderedSlopePairs_card B).trans (congrArg (fun n : ℕ => n.choose 2) (hblocks B hB).2)
  have scale (f : ℕ → ℕ) : (∑ B ∈ blocks, f (orderedSlopePairs B).card) =
      (D.card / k) * f (k.choose 2) := by
    calc _ = ∑ _B ∈ blocks, f (k.choose 2) :=
           sum_congr rfl (fun B hB => congrArg f (cards _ hB))
         _ = _ := by simp [hnum]
  obtain ⟨B,hB,r,hr,s,hs,t,ht,u,hu,hcol⟩ := exists_block_with_large_collision hpos blocks hsep
    (fun b hb v hv => hτ v ((hblocks b hb).1 hv))
    (show (pairSumset A).card^2 + (∑ B ∈ blocks, (orderedSlopePairs B).card ^ 2 * m) <
      ∑ B ∈ blocks, (orderedSlopePairs B).card * τ ^ 2 by
        rwa [scale (fun n => n^2*m), scale (fun n => n*τ^2)])
  have hb := (hblocks B hB).1
  exact ⟨r,hb hr,s,hb hs,t,hb ht,u,hb hu,hcol⟩

theorem block_count_inequality {s d k τ m a : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hs : s ≤ 2*d) (hbudget : 64*a^2 < s*k*τ^2) (hsmall : 2*k^2*m ≤ τ^2) :
    a^2 + (d/k) * ((k.choose 2)^2*m) < (d/k) * (k.choose 2*τ^2) := by
  have hkp : 0 < k := by omega
  have hj : 0 < d/k := Nat.div_pos hd hkp
  have hrem := Nat.mod_lt d hkp
  have hdiv := Nat.mod_add_div d k
  have hdk : d ≤ 2*(d/k)*k := by
    have h1 := Nat.mul_le_mul_left k (show 1 ≤ d/k by omega)
    rw [Nat.mul_one] at h1
    rw [Nat.mul_comm k (d/k)] at hdiv h1
    rw [Nat.mul_assoc]
    omega
  have hkpred : k - 1 + 1 = k := by omega
  have hkfull : k^2 = k*(k-1)+k := by
    calc k^2 = k*((k-1)+1) := by rw [hkpred, sq]
         _ = _ := by ring
  have hchoose : k^2 ≤ 8 * k.choose 2 := by
    rw [Nat.choose_two_right]
    have hprod : k ≤ k*(k-1) := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega))
    omega
  have hchoose' : k.choose 2 ≤ k^2 := by rw [Nat.choose_two_right]; omega
  have hsk : s*k ≤ 32*(d/k)*k.choose 2 := by
    calc s*k ≤ (2*d)*k := Nat.mul_le_mul_right _ hs
         _ ≤ (2*(2*(d/k)*k))*k := by gcongr
         _ = (4*(d/k))*k^2 := by ring
         _ ≤ (4*(d/k))*(8*k.choose 2) := Nat.mul_le_mul_left _ hchoose
         _ = _ := by ring
  have hmain := Nat.mul_le_mul_right (τ^2) hsk
  have hscale : s*k*τ^2 ≤ 32*((d/k)*(k.choose 2*τ^2)) := by
    convert hmain using 1
    ring
  have hterm : 2*(k.choose 2)*m ≤ τ^2 := by
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hchoose')).trans hsmall
  have hdebit : 2*((d/k)*((k.choose 2)^2*m)) ≤ (d/k)*(k.choose 2*τ^2) := by
    calc 2*((d/k)*((k.choose 2)^2*m)) = ((d/k)*(k.choose 2))*(2*(k.choose 2)*m) := by ring
         _ ≤ ((d/k)*(k.choose 2))*(τ^2) := Nat.mul_le_mul_left _ hterm
         _ = _ := by ring
  omega

def HasCollisionShell (A : Finset ℝ) (v : ℝ) (τ m : ℕ) : Prop :=
  ∃ (Q R S : Finset ℝ) (j : ℕ), Q ⊆ slopeFiber A v ∧
    R.card < 2*τ ∧ S.card < 2*τ ∧ j ≤ Nat.log 2 R.card ∧
    (∀ z ∈ Q, 2^j ≤ representationDegree R S z ∧ representationDegree R S z < 2*2^j) ∧
    m < (Nat.log 2 R.card + 1) * (2 * 2^j * Q.card)

theorem many_slopes_have_collision_shell {A D : Finset ℝ} {k τ m : ℕ}
    (hk : 2 ≤ k) (hpos : ∀ x ∈ A, 0 < x) (hkD : 2*k ≤ D.card)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card ∧ (slopeFiber A r).card < 2*τ)
    (hbudget : 64*(pairSumset A).card^2 < D.card*k*τ^2) (hsmall : 2*k^2*m ≤ τ^2) :
    ∃ G ⊆ D, D.card ≤ 2*G.card ∧ ∀ v ∈ G, HasCollisionShell A v τ m := by
  classical
  let G := D.filter fun v => HasCollisionShell A v τ m
  let bad := D.filter fun v => ¬ HasCollisionShell A v τ m
  have hcard : G.card + bad.card = D.card := card_filter_add_card_filter_not _
  refine ⟨G,filter_subset _ _,?_,fun v hv => (mem_filter.mp hv).2⟩
  by_contra! hfew
  have hbad : D.card ≤ 2*bad.card := by omega
  have hnum := block_count_inequality hk (show k ≤ bad.card by omega) hbad hbudget hsmall
  obtain ⟨r,hr,s,hs,t,ht,u,hu,hrs,htu,hne,hcol⟩ := large_collision_of_numeric_bound
    (D := bad) (by omega : 0 < k) hpos
    (fun v hv => (hτ v (mem_filter.mp hv).1).1) hnum
  have hdiff : ¬ ((r=t ∧ s=u) ∨ (r=u ∧ s=t)) := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hne rfl
    · exact (not_lt_of_ge hrs.le) htu
  obtain ⟨v,w,Q,R,S,j,hvw,hQ,hR,hS,hj,hdeg,hshell⟩ :=
    slopeCollision_degree_shell (slopeFiber A) hrs.ne htu.ne hdiff
  have hv : v ∈ bad := by rcases hvw with h | h <;> cases h <;> assumption
  apply (mem_filter.mp hv).2
  refine ⟨Q,R,S,j,hQ,hR.symm ▸ (hτ _ (mem_filter.mp hs).1).2,
    hS.symm ▸ (hτ _ (mem_filter.mp hr).1).2,hj,hdeg,hcol.trans_le hshell⟩

def collisionBlockLength (A D : Finset ℝ) (τ : ℕ) : ℕ :=
  64*(pairSumset A).card^2 / (D.card*τ^2) + 2

theorem regularized_slope_collisions {A D : Finset ℝ} {τ : ℕ}
    (hpos : ∀ x ∈ A, 0 < x) (ht : 0 < τ)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card ∧ (slopeFiber A r).card < 2*τ)
    (hD : 2 * collisionBlockLength A D τ ≤ D.card) :
    ∃ G ⊆ D, D.card ≤ 2*G.card ∧ ∀ v ∈ G, ∃ (Q R S : Finset ℝ) (j : ℕ),
      Q ⊆ slopeFiber A v ∧ R.card < 2*τ ∧ S.card < 2*τ ∧ j ≤ Nat.log 2 R.card ∧
      (∀ z ∈ Q, 2^j ≤ representationDegree R S z ∧ representationDegree R S z < 2*2^j) ∧
      τ^2 < 4*(collisionBlockLength A D τ)^2 * (Nat.log 2 R.card + 1) * 2^j * Q.card := by
  classical
  let k := collisionBlockLength A D τ
  let m := τ^2 / (2*k^2)
  have hk : 2 ≤ k := Nat.le_add_left _ _
  have hden : 0 < D.card*τ^2 := by
    have : 2*k ≤ D.card := hD
    exact Nat.mul_pos (by omega) (by positivity)
  have hbudget : 64*(pairSumset A).card^2 < D.card*k*τ^2 := by
    have hlt := (Nat.div_lt_iff_lt_mul hden).mp
      (show 64*(pairSumset A).card^2 / (D.card*τ^2) < k by
        dsimp only [k,collisionBlockLength]; omega)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hlt
  have hm : 2*k^2*m ≤ τ^2 := Nat.mul_div_le _ _
  obtain ⟨G,hGD,hG,h⟩ := many_slopes_have_collision_shell hk hpos hD hτ hbudget hm
  refine ⟨G,hGD,hG,?_⟩
  intro v hv
  obtain ⟨Q,R,S,j,hQ,hR,hS,hj,hdeg,hc⟩ := h v hv
  refine ⟨Q,R,S,j,hQ,hR,hS,hj,hdeg,?_⟩
  have hp : 0 < 2*k^2 := by positivity
  have hlt := (Nat.div_lt_iff_lt_mul hp).mp hc
  change τ^2 < 4*k^2*(Nat.log 2 R.card+1)*2^j*Q.card
  convert hlt using 1
  ring

def slopeRatioPairs (X : Finset ℝ) (v : ℝ) : Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter (fun p => p.1 / p.2 = v)

theorem mixedEnergy_ratio_formula (X Y V : Finset ℝ)
    (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0)
    (hV : ∀ x ∈ X, ∀ x' ∈ X, x/x' ∈ V) :
    X.mulEnergy Y = ∑ v ∈ V, (slopeRatioPairs X v).card * (slopeRatioPairs Y v).card := by
  classical
  let E := ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun p => p.1.1*p.2.1 = p.1.2*p.2.2)
  have hmap : ∀ p ∈ E, p.1.1 / p.1.2 ∈ V := by
    intro p hp
    have hmem := mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1
    exact hV _ hmem.1 _ hmem.2
  change E.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_product]
  apply card_equiv (Equiv.prodCongr (Equiv.refl (ℝ × ℝ)) (Equiv.prodComm ℝ ℝ))
  rintro ⟨⟨a,b⟩,c,d⟩
  simp only [E, mem_filter, mem_product, slopeRatioPairs, Equiv.prodCongr_apply,
    Equiv.refl_apply, Equiv.prodComm_apply, Prod.map_apply, Prod.swap]
  constructor
  · rintro ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩,hv⟩
    refine ⟨⟨⟨ha,hb⟩,hv⟩,⟨hd,hc⟩,?_⟩
    rw [← hv,div_eq_div_iff (hY _ hc) (hX _ hb)]
    linarith
  · rintro ⟨⟨⟨ha,hb⟩,hv⟩,⟨hd,hc⟩,hu⟩
    have h := (div_eq_div_iff (hX _ hb) (hY _ hc)).mp (hv.trans hu.symm)
    exact ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,by linarith⟩,hv⟩

theorem mixedEnergy_sq_le_self (X Y : Finset ℝ)
    (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) :
    (X.mulEnergy Y)^2 ≤ X.mulEnergy X * Y.mulEnergy Y := by
  classical
  let V := ((X ∪ Y) ×ˢ (X ∪ Y)).image (fun p => p.1/p.2)
  have hVX : ∀ x ∈ X, ∀ x' ∈ X, x/x' ∈ V :=
    fun x hx x' hx' => mem_image.mpr ⟨(x,x'),mem_product.mpr ⟨mem_union_left _ hx,mem_union_left _ hx'⟩,rfl⟩
  have hVY : ∀ y ∈ Y, ∀ y' ∈ Y, y/y' ∈ V :=
    fun y hy y' hy' => mem_image.mpr ⟨(y,y'),mem_product.mpr ⟨mem_union_right _ hy,mem_union_right _ hy'⟩,rfl⟩
  rw [mixedEnergy_ratio_formula X Y V hX hY hVX, mixedEnergy_ratio_formula X X V hX hX hVX,
    mixedEnergy_ratio_formula Y Y V hY hY hVY]
  simpa only [← sq] using sum_mul_sq_le_sq_mul_sq (R := ℕ) V
    (fun v => (slopeRatioPairs X v).card) (fun v => (slopeRatioPairs Y v).card)

open scoped Pointwise

theorem card_productSet_fourth (X Y : Finset ℝ)
    (hX : ∀ x ∈ X, x ≠ 0) (hY : ∀ y ∈ Y, y ≠ 0) :
    X.card^4*Y.card^4 ≤ (X*Y).card^2*(X.mulEnergy X)*(Y.mulEnergy Y) := by
  have h := le_card_mul_mul_mulEnergy X Y
  calc _ = (X.card^2 * Y.card^2)^2 := by ring
       _ ≤ ((X*Y).card * X.mulEnergy Y)^2 := Nat.pow_le_pow_left h 2
       _ = (X*Y).card^2 * (X.mulEnergy Y)^2 := mul_pow _ _ _
       _ ≤ (X*Y).card^2 * ((X.mulEnergy X)*(Y.mulEnergy Y)) :=
         Nat.mul_le_mul_left _ (mixedEnergy_sq_le_self X Y hX hY)
       _ = _ := by ring

theorem representationDegree_eq_pairs (R S : Finset ℝ) (z : ℝ) :
    representationDegree R S z = ((S ×ˢ R).filter (fun p => p.1-p.2=z)).card := by
  classical
  refine card_bij (fun y _ => (z+y,y)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hy).2,(mem_filter.mp hy).1⟩,by ring⟩
  · intro x _ y _ h
    exact congrArg Prod.snd h
  · rintro ⟨s,r⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hs,hr⟩ := mem_product.mp hm
    change s-r=z at he
    have hz : z+r=s := by linarith
    exact ⟨r,mem_filter.mpr ⟨hr,hz.symm ▸ hs⟩,Prod.ext hz rfl⟩

theorem fiberEnergy_product_algebra {n q τ k L d P E F σ C : ℝ}
    (hn : 0 ≤ n) (hq : 0 < q) (hτ : 0 < τ) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hP : 0 ≤ P) (hE : 0 ≤ E) (hF : 0 ≤ F) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hshell : τ^2 ≤ 4*k^2*L*σ*q)
    (hself : E ≤ 16*d*τ^2*L) (hfiber : σ^4*F ≤ C*(2*τ)^6*L)
    (hproducts : n^4*q^4 ≤ P^2*E*F) :
    n^4 ≤ 262144*C*d*L^6*k^8*P^2 := by
  have hshell4 : τ^8 ≤ (4*k^2*L*σ*q)^4 := by
    calc τ^8 = (τ^2)^4 := by ring
         _ ≤ _ := pow_le_pow_left₀ (sq_nonneg τ) hshell _
  refine le_of_mul_le_mul_right (a := q^4*σ^4*τ^8) ?_ (by positivity)
  calc n^4*(q^4*σ^4*τ^8) = (n^4*q^4)*σ^4*τ^8 := by ring
       _ ≤ (P^2*E*F)*σ^4*τ^8 := by gcongr
       _ = P^2*E*(σ^4*F)*τ^8 := by ring
       _ ≤ P^2*(16*d*τ^2*L)*(C*(2*τ)^6*L)*(4*k^2*L*σ*q)^4 := by gcongr
       _ = (262144*C*d*L^6*k^8*P^2)*(q^4*σ^4*τ^8) := by ring

def incidenceEnergyBound (C : ℝ) : Prop :=
  ∀ (Q S R : Finset ℝ) (T m : ℕ), (∀ a ∈ Q, a ≠ 0) → S.card ≤ m → R.card ≤ m →
    1 ≤ m → (∀ a ∈ Q, T ≤ ((S ×ˢ R).filter (fun p => p.1-p.2=a)).card) →
    (T : ℝ)^4 * (Q.mulEnergy Q : ℝ) ≤ C*(m : ℝ)^6 * max 1 (Real.log m)

theorem popular_fiber_product {A D : Finset ℝ} {τ : ℕ} {C L : ℝ}
    (hpos : ∀ x ∈ A, 0 < x) (ht : 0 < τ)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card ∧ (slopeFiber A r).card < 2*τ)
    (hD : 2 * collisionBlockLength A D τ ≤ D.card)
    (hC : 0 ≤ C) (hinc : incidenceEnergyBound C)
    (hlog : ((Nat.log 2 (2*τ) + 1 : ℕ) : ℝ) ≤ L)
    (hlog' : max 1 (Real.log ((2*τ : ℕ) : ℝ)) ≤ L)
    (hE : (A.mulEnergy A : ℝ) ≤ 16*(D.card : ℝ)*(τ : ℝ)^2*L) :
    ∃ G ⊆ D, D.card ≤ 2*G.card ∧ ∀ v ∈ G,
      (A.card : ℝ)^4 ≤ 262144*C*(D.card : ℝ)*L^6*((collisionBlockLength A D τ : ℕ) : ℝ)^8*
        (((A * slopeFiber A v).card : ℝ)^2) := by
  classical
  obtain ⟨G,hGD,hG,hreg⟩ := regularized_slope_collisions hpos ht hτ hD
  refine ⟨G,hGD,hG,?_⟩
  intro v hv
  obtain ⟨Q,R,S,j,hQ,hR,hS,hj,hband,hlarge⟩ := hreg v hv
  have hQ0 : ∀ q ∈ Q, q ≠ 0 := fun q hq => (hpos _ (mem_filter.mp (hQ hq)).1).ne'
  have hA0 : ∀ x ∈ A, x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hQpos : 0 < Q.card := by
    by_contra! hbad
    have hzero : Q.card = 0 := by omega
    simp [hzero] at hlarge
  have hself := hinc Q S R (2^j) (2*τ) hQ0 hS.le hR.le (by omega)
    (fun q hq => (representationDegree_eq_pairs R S q) ▸ (hband q hq).1)
  have hself' : ((2^j : ℕ) : ℝ)^4 * (Q.mulEnergy Q : ℝ) ≤ C*(2*(τ : ℝ))^6*L := by
    calc _ ≤ C*((2*τ : ℕ) : ℝ)^6 * max 1 (Real.log ((2*τ : ℕ) : ℝ)) := hself
         _ ≤ C*((2*τ : ℕ) : ℝ)^6 * L := by gcongr
         _ = _ := by push_cast; ring
  have hlogR : ((Nat.log 2 R.card + 1 : ℕ) : ℝ) ≤ L :=
    le_trans (by exact_mod_cast Nat.add_le_add_right (Nat.log_monotone hR.le) 1) hlog
  have hcast : (τ : ℝ)^2 ≤ 4*((collisionBlockLength A D τ : ℕ) : ℝ)^2 *
      ((Nat.log 2 R.card + 1 : ℕ) : ℝ) * ((2^j : ℕ) : ℝ) * (Q.card : ℝ) := by
    exact_mod_cast hlarge.le
  have hshell : (τ : ℝ)^2 ≤ 4*((collisionBlockLength A D τ : ℕ) : ℝ)^2 *
      L * ((2^j : ℕ) : ℝ) * (Q.card : ℝ) := hcast.trans (by gcongr)
  have hmul : (A*Q).card ≤ (A*slopeFiber A v).card := card_le_card (Finset.mul_subset_mul_left hQ)
  have hprod : (A.card : ℝ)^4*(Q.card : ℝ)^4 ≤
      (((A*slopeFiber A v).card : ℝ)^2)*(A.mulEnergy A : ℝ)*(Q.mulEnergy Q : ℝ) := by
    exact_mod_cast (card_productSet_fourth A Q hA0 hQ0).trans <|
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmul 2))
  exact fiberEnergy_product_algebra (by positivity) (by exact_mod_cast hQpos) (by exact_mod_cast ht)
    (by positivity) (le_trans (by positivity) hlog) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hC hshell hE hself' hprod

theorem slope_layer_mass_le {A D : Finset ℝ} {τ : ℕ} (hpos : ∀ x ∈ A, 0 < x)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card) :
    D.card * τ^2 ≤ 4*(pairSumset A).card^2 := by
  classical
  by_cases h2 : 2 ≤ D.card
  · obtain ⟨bs,hnum,hblocks,hsep⟩ := exists_consecutive_blocks D (by decide : 0 < 2)
    have hblock : ∀ B ∈ bs, τ^2 ≤ (bunchVectors (slopeFiber A) B).card := by
      intro B hB
      have hc : (orderedSlopePairs B).card = 1 := by rw [orderedSlopePairs_card, (hblocks B hB).2]; rfl
      obtain ⟨⟨r,s⟩,hrs⟩ := card_pos.mp (show 0 < (orderedSlopePairs B).card by omega)
      obtain ⟨hrs',hord⟩ := mem_filter.mp hrs
      obtain ⟨hr,hs⟩ := mem_product.mp hrs'
      have hh : slopeSums (slopeFiber A r) (slopeFiber A s) r s ⊆ bunchVectors (slopeFiber A) B :=
        fun p hp => mem_biUnion.mpr ⟨(r,s),hrs,hp⟩
      calc τ^2 ≤ (slopeFiber A r).card*(slopeFiber A s).card := by
             rw [sq]; exact Nat.mul_le_mul (hτ _ ((hblocks B hB).1 hr)) (hτ _ ((hblocks B hB).1 hs))
           _ = _ := (slopeSums_card _ _ (show r < s from hord).ne).symm
           _ ≤ _ := card_le_card hh
    have hb : (D.card/2)*τ^2 ≤ (pairSumset A).card^2 := by
      have h := (sum_le_sum hblock).trans (sum_bunchVectors_card_le hpos bs hsep)
      simpa [hnum] using h
    calc D.card*τ^2 ≤ (4*(D.card/2))*τ^2 := Nat.mul_le_mul_right _ (by omega)
         _ = 4*((D.card/2)*τ^2) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ hb
  · by_cases hne : D.Nonempty
    · obtain ⟨r,hr⟩ := hne
      have hA : τ ≤ A.card := (hτ _ hr).trans (card_filter_le _ _)
      have hs : A.card ≤ (pairSumset A).card := by
        by_cases hA' : A.Nonempty
        · obtain ⟨a,ha⟩ := hA'
          exact card_le_card_of_injOn (fun x : ℝ => x+a)
            (fun x hx => mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hx,ha⟩,rfl⟩) (by intro x _ y _ h; linarith)
        · simp [not_nonempty_iff_eq_empty.mp hA']
      have hd : D.card = 1 := by have := card_pos.mpr ⟨r,hr⟩; omega
      have ht := Nat.pow_le_pow_left (hA.trans hs) 2
      rw [hd,one_mul]
      omega
    · simp [not_nonempty_iff_eq_empty.mp hne]

theorem uniform_popular_fiber_product {A D : Finset ℝ} {τ : ℕ} {C L : ℝ}
    (hpos : ∀ x ∈ A, 0 < x) (ht : 0 < τ)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card ∧ (slopeFiber A r).card < 2*τ)
    (hC : 0 ≤ C) (hinc : incidenceEnergyBound C) (hL : 1 ≤ L)
    (hlog : ((Nat.log 2 (2*τ) + 1 : ℕ) : ℝ) ≤ L)
    (hlog' : max 1 (Real.log ((2*τ : ℕ) : ℝ)) ≤ L)
    (hE : (A.mulEnergy A : ℝ) ≤ 16*(D.card : ℝ)*(τ : ℝ)^2*L) :
    ∃ G ⊆ D, D.card ≤ 2*G.card ∧ ∀ v ∈ G,
      (A.card : ℝ)^4 ≤ (262144*C+512)*(D.card : ℝ)*L^6*((collisionBlockLength A D τ : ℕ) : ℝ)^8*
        (((A * slopeFiber A v).card : ℝ)^2) := by
  classical
  let k := collisionBlockLength A D τ
  have hk : (2 : ℕ) ≤ k := Nat.le_add_left _ _
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hL0 : 0 ≤ L := by linarith
  by_cases hD : 2*k ≤ D.card
  · obtain ⟨G,hGD,hG,h⟩ := popular_fiber_product hpos ht hτ hD hC hinc hlog hlog' hE
    refine ⟨G,hGD,hG,fun v hv => (h v hv).trans ?_⟩
    gcongr
    linarith
  · refine ⟨D,Subset.rfl,by omega,?_⟩
    intro v hv
    have hF : slopeFiber A v ⊆ A := filter_subset _ _
    have hbase := (le_card_mul_mul_mulEnergy A (slopeFiber A v)).trans
      (Nat.mul_le_mul_left _ (mulEnergy_mono_right hF))
    have hbr : (A.card : ℝ)^2*(τ : ℝ)^2 ≤ ((A*slopeFiber A v).card : ℝ)*(A.mulEnergy A : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left (A.card^2) (Nat.pow_le_pow_left (hτ v hv).1 2)).trans hbase
    have htpos : 0 < (τ : ℝ)^2 := by positivity
    have hred : (A.card : ℝ)^2 ≤ 16*((A*slopeFiber A v).card : ℝ)*(D.card : ℝ)*L := by
      refine le_of_mul_le_mul_right (a := (τ : ℝ)^2) ?_ htpos
      calc _ ≤ _ := hbr
           _ ≤ ((A*slopeFiber A v).card : ℝ) * (16*(D.card : ℝ)*(τ : ℝ)^2*L) := by gcongr
           _ = _ := by ring
    have hD' : (D.card : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast (show D.card ≤ 2*k by omega)
    have hkpow : (k : ℝ) ≤ (k : ℝ)^8 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hkr (by decide : 1 ≤ 8))
    have hLpow : L^2 ≤ L^6 := pow_le_pow_right₀ hL (by decide)
    calc (A.card : ℝ)^4 = ((A.card : ℝ)^2)^2 := by ring
         _ ≤ (16*((A*slopeFiber A v).card : ℝ)*(D.card : ℝ)*L)^2 :=
           pow_le_pow_left₀ (sq_nonneg _) hred _
         _ = 256*(D.card : ℝ)*L^2*(D.card : ℝ)*((A*slopeFiber A v).card : ℝ)^2 := by ring
         _ ≤ 256*(D.card : ℝ)*L^6*(2*(k : ℝ)^8)*((A*slopeFiber A v).card : ℝ)^2 := by
           gcongr
           exact hD'.trans (mul_le_mul_of_nonneg_left hkpow (by norm_num))
         _ = 512*(D.card : ℝ)*L^6*(k : ℝ)^8*((A*slopeFiber A v).card : ℝ)^2 := by ring
         _ ≤ _ := by dsimp only [k]; gcongr; linarith

theorem collision_block_mass (A D : Finset ℝ) (τ : ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hτ : ∀ r ∈ D, τ ≤ (slopeFiber A r).card) :
    collisionBlockLength A D τ * (D.card*τ^2) ≤ 72*(pairSumset A).card^2 := by
  have hm := slope_layer_mass_le hpos hτ
  have hf := Nat.div_mul_le_self (64*(pairSumset A).card^2) (D.card*τ^2)
  rw [collisionBlockLength,Nat.add_mul]
  omega

theorem popular_fiber_eliminate {n V U L k d T K : ℝ}
    (hn : 0 ≤ n) (hV : 0 ≤ V) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hprod : n^4 ≤ K*d*(8*L)^6*k^8*T^2)
    (hkbound : k*n^4 ≤ 1152*V*L*U^2) :
    n^36 ≤ (K*8^6*1152^8)*T^2*d*V^8*U^16*L^14 := by
  calc n^36 = n^4*(n^4)^8 := by ring
       _ ≤ (K*d*(8*L)^6*k^8*T^2)*(n^4)^8 := by gcongr
       _ = K*d*(8*L)^6*T^2*(k*n^4)^8 := by ring
       _ ≤ K*d*(8*L)^6*T^2*(1152*V*L*U^2)^8 := by gcongr
       _ = _ := by ring

theorem slope_log_absorption {n τ : ℕ} (hn : 2 ≤ n) (ht : 0 < τ) (htn : τ ≤ n) :
    ((Nat.log 2 (2*τ)+1 : ℕ) : ℝ) ≤ 8*max 1 (Real.log n) ∧
      max 1 (Real.log ((2*τ : ℕ) : ℝ)) ≤ 8*max 1 (Real.log n) := by
  let L : ℝ := max 1 (Real.log n)
  have hL : 1 ≤ L := le_max_left _ _
  have hnlog : Real.log n ≤ L := le_max_right _ _
  have htpos : 0 < (τ : ℝ) := by exact_mod_cast ht
  have hlogτ : Real.log (τ : ℝ) ≤ L :=
    (Real.log_le_log htpos (by exact_mod_cast htn)).trans hnlog
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsum : Real.log ((2*τ : ℕ) : ℝ) ≤ 2*L := by
    push_cast
    rw [Real.log_mul (by norm_num) htpos.ne']
    linarith [Real.log_two_lt_d9]
  have hs : (2 : ℝ)^((Nat.log 2 (2*τ) : ℕ) : ℝ) ≤ ((2*τ : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*τ ≠ 0 by positivity))
  have hb := Real.log_le_log (by positivity) hs
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hb
  have hnon : 0 ≤ ((Nat.log 2 (2*τ) : ℕ) : ℝ) := by positivity
  constructor
  · push_cast
    change _ ≤ 8*L
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hlog2)]
  · apply max_le
    · change _ ≤ 8*L; linarith
    · change _ ≤ 8*L; linarith

open Slopes

theorem slopeFiber_card_eq_mult (A : Finset ℝ) (v : ℝ) (hpos : ∀ a ∈ A, 0<a) :
    (slopeFiber A v).card = multiplicity A v := by
  classical
  refine card_bij (fun x _ => (x,v*x)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hvx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hvx⟩,(div_eq_iff (hpos _ hx).ne').mpr rfl⟩
  · intro x _ y _ he
    exact congrArg Prod.fst he
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have hv : b=v*a := (div_eq_iff (hpos _ ha).ne').mp he
    exact ⟨a,mem_filter.mpr ⟨ha,hv ▸ hb⟩,Prod.ext rfl hv.symm⟩

theorem energy_eq_slope_mult (A : Finset ℝ) (hpos : ∀ a ∈ A, 0<a) :
    (A.mulEnergy A : ℝ) = ∑ v ∈ ratios A, (multiplicity A v : ℝ)^2 := by
  classical
  have hA0 : ∀ x ∈ A, x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hratio : ∀ x ∈ A, ∀ y ∈ A, x/y ∈ ratios A :=
    fun x hx y hy => mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,rfl⟩
  have hpair : ∀ v, (slopeRatioPairs A v).card = multiplicity A v := by
    intro v
    apply card_equiv (Equiv.prodComm ℝ ℝ)
    rintro ⟨x,y⟩
    simp only [slopeRatioPairs,mem_filter,mem_product,product_eq_sprod,
      Equiv.prodComm_apply,Prod.swap]
    tauto
  rw [mixedEnergy_ratio_formula A A (ratios A) hA0 hA0 hratio,Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [hpair,Nat.cast_mul,sq]

theorem popular_slope_estimate_of_incidence {C : ℝ} (hC : 0 < C) (hinc : incidenceEnergyBound C) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ A : Finset ℝ, 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
      ∀ j ≤ Nat.log 2 A.card, (layer A j).Nonempty →
        (∑ lam ∈ ratios A, (multiplicity A lam : ℝ)^2) ≤
          16 * Real.log A.card * ((layer A j).card : ℝ) * ((2^j : ℕ) : ℝ)^2 →
        ∃ G : Finset ℝ, G ⊆ layer A j ∧ (layer A j).card ≤ 64 * G.card ∧
          ∃ T : ℝ, 1 ≤ T ∧ (∀ lam ∈ G, T ≤ ((slopeProducts A lam).card : ℝ)) ∧
            (A.card : ℝ)^36 ≤ CP*T^2*((layer A j).card : ℝ)*
              ((products A).card : ℝ)^8*((sums A).card : ℝ)^16*
              (max 1 (Real.log A.card))^14 := by
  classical
  let K := 262144*C+512
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*8^6*1152^8,by positivity,?_⟩
  intro A hn hp j hj hne hweight
  let τ : ℕ := 2^j
  let D := layer A j
  let L : ℝ := max 1 (Real.log A.card)
  let k := collisionBlockLength A D τ
  have hL : 1 ≤ L := le_max_left _ _
  have hnlog : Real.log A.card ≤ L := le_max_right _ _
  have ht : 0 < τ := pow_pos (by decide) _
  have htD : ∀ v ∈ D, τ ≤ (slopeFiber A v).card ∧ (slopeFiber A v).card < 2*τ := by
    intro v hv
    have hh := (mem_filter.mp hv).2
    simpa only [slopeFiber_card_eq_mult A v hp,τ,pow_succ'] using hh
  have htA : τ ≤ A.card := by
    obtain ⟨v,hv⟩ := hne
    exact (htD v hv).1.trans (card_filter_le _ _)
  have hlogs := slope_log_absorption hn ht htA
  have hE : (A.mulEnergy A : ℝ) ≤ 16*L*(D.card : ℝ)*(τ : ℝ)^2 := by
    rw [energy_eq_slope_mult A hp]
    exact hweight.trans (by gcongr)
  have hE8 : (A.mulEnergy A : ℝ) ≤ 16*(D.card : ℝ)*(τ : ℝ)^2*(8*L) := by
    apply hE.trans
    calc _ = 16*(D.card : ℝ)*(τ : ℝ)^2*L := by ring
         _ ≤ _ := by gcongr; linarith
  obtain ⟨G,hGD,hG,hall⟩ := uniform_popular_fiber_product hp ht htD hC.le hinc
    (show 1 ≤ 8*L by linarith) hlogs.1 hlogs.2 hE8
  have hgne : G.Nonempty := card_pos.mp (by
    have hD : 0 < D.card := card_pos.mpr hne
    omega)
  have hP (v : ℝ) : A * slopeFiber A v = slopeProducts A v := by
    rw [Finset.mul_def]
    rfl
  obtain ⟨v,hv,hmin⟩ := exists_min_image G (fun t => (slopeProducts A t).card) hgne
  let T : ℝ := (slopeProducts A v).card
  have hFn : (slopeFiber A v).Nonempty := card_pos.mp ((ht.trans_le (htD v (hGD hv)).1))
  have hAn : A.Nonempty := card_pos.mp (by omega)
  have hpop : 1 ≤ T := by
    have hprod : (A * slopeFiber A v).Nonempty := hAn.mul hFn
    rw [hP] at hprod
    dsimp only [T]
    exact_mod_cast (show 1 ≤ (slopeProducts A v).card from card_pos.mpr hprod)
  refine ⟨G,hGD,show D.card ≤ 64*G.card by omega,T,hpop,fun lam hlam => ?_,?_⟩
  · dsimp only [T]
    exact_mod_cast hmin lam hlam
  have hU : sums A = pairSumset A := rfl
  have hV : A*A = products A := by rw [Finset.mul_def]; rfl
  have hnE : (A.card : ℝ)^4 ≤ ((products A).card : ℝ)*(A.mulEnergy A : ℝ) := by
    have hh := le_card_mul_mul_mulEnergy A A
    rw [hV] at hh
    exact_mod_cast (show A.card^4 ≤ _ by convert hh using 1; ring)
  have hbound : (k : ℝ) * ((D.card : ℝ)*(τ : ℝ)^2) ≤ 72*((sums A).card : ℝ)^2 := by
    rw [hU]
    exact_mod_cast collision_block_mass A D τ hp (fun r hr => (htD r hr).1)
  have hk : (k : ℝ)*(A.card : ℝ)^4 ≤ 1152*((products A).card : ℝ)*L*((sums A).card : ℝ)^2 := by
    calc _ ≤ (k : ℝ)*(((products A).card : ℝ)*(16*L*(D.card : ℝ)*(τ : ℝ)^2)) := by
             gcongr; exact hnE.trans (by gcongr)
         _ = 16*((products A).card : ℝ)*L*((k : ℝ)*((D.card : ℝ)*(τ : ℝ)^2)) := by ring
         _ ≤ 16*((products A).card : ℝ)*L*(72*((sums A).card : ℝ)^2) := by gcongr
         _ = _ := by ring
  have hred := hall v hv
  rw [hP] at hred
  exact popular_fiber_eliminate (by positivity) (by positivity) (by positivity)
    (le_trans (by norm_num) hL) (by positivity) (by positivity) hK.le hred hk

end

end RudnevStevens
