import Mathlib

namespace ProofMesh.Node_p837_seed_interval_from_sparse_v1
section ProofMeshHelpers
/- Proof module: PairCoreLite. -/
section PMCombined0

namespace P837Pair

abbrev VPair (V : Type*) := {p : Finset V // p.card = 2}

variable {V : Type*} [DecidableEq V]

def pairEmbedding (t : Finset V) : ↥(t.powersetCard 2) ↪ VPair V :=
  ⟨fun x => ⟨x.val, (Finset.mem_powersetCard.mp x.property).2⟩,
    fun x y h => Subtype.ext (congrArg (fun p : VPair V => p.val) h)⟩

def pairEdge (t : Finset V) : Finset (VPair V) :=
  (t.powersetCard 2).attach.map (pairEmbedding t)

theorem mem_pairEdge (p : VPair V) (t : Finset V) :
    p ∈ pairEdge t ↔ p.val ⊆ t := by
  unfold pairEdge
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    have hx' : x.val = p.val := congrArg (fun p : VPair V => p.val) hx
    rw [← hx']
    exact (Finset.mem_powersetCard.mp x.property).1
  · intro h
    let x : ↥(t.powersetCard 2) := ⟨p.val, Finset.mem_powersetCard.mpr ⟨h,p.property⟩⟩
    exact Finset.mem_map.mpr ⟨x,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem card_pairEdge (t : Finset V) :
    (pairEdge t).card = t.card.choose 2 := by
  simp [pairEdge, Finset.card_powersetCard]

theorem triple_eq_of_two_pairs {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3)
    {p q : VPair V} (hp : p.val ⊆ t) (hq : q.val ⊆ t)
    (hp' : p.val ⊆ u) (hq' : q.val ⊆ u) (hpq : p ≠ q) : t = u := by
  have hpu : p.val ⊆ p.val ∪ q.val := Finset.subset_union_left
  have hqu : q.val ⊆ p.val ∪ q.val := Finset.subset_union_right
  have hne : p.val ≠ p.val ∪ q.val := by
    intro he
    have hh : q.val ⊆ p.val := by rwa [← he] at hqu
    apply hpq
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le hh (by rw [p.property,q.property])).symm
  have hlt : p.val.card < (p.val ∪ q.val).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hpu,hne⟩)
  have hcard : 3 ≤ (p.val ∪ q.val).card := by rw [p.property] at hlt; omega
  have he₁ : p.val ∪ q.val = t :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hp hq) (by simpa only [ht] using hcard)
  have he₂ : p.val ∪ q.val = u :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hp' hq') (by simpa only [hu] using hcard)
  exact he₁.symm.trans he₂

theorem pairEdge_linear {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3) (hne : t ≠ u) :
    (pairEdge t ∩ pairEdge u).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra hpq
  exact hne (triple_eq_of_two_pairs ht hu
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hp).1)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hq).1)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hp).2)
    ((mem_pairEdge _ _).mp (Finset.mem_inter.mp hq).2) hpq)

theorem pairEdge_inj {t u : Finset V} (ht : t.card = 3) (hu : u.card = 3)
    (h : pairEdge t = pairEdge u) : t = u := by
  by_contra hne
  have hlin := pairEdge_linear ht hu hne
  rw [←h,Finset.inter_self,card_pairEdge,ht] at hlin
  norm_num at hlin

def host (T : Finset (Finset V)) : Finset (Finset (VPair V)) := T.image pairEdge

theorem host_uniform (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) :
    ∀ e ∈ host T, e.card = 3 := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  rw [card_pairEdge,hT t ht]
  decide

theorem host_linear (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) :
    ∀ e ∈ host T, ∀ f ∈ host T, e ≠ f → (e∩f).card ≤ 1 := by
  intro e he f hf hne
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hf
  exact pairEdge_linear (hT t ht) (hT u hu) (fun h => hne (congrArg pairEdge h))

def pairDegree (T : Finset (Finset V)) (p : VPair V) : ℕ :=
  (T.filter (fun t => p.val ⊆ t)).card

theorem degree_identity (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) (p : VPair V) :
    ((host T).filter (fun e => p ∈ e)).card = pairDegree T p := by
  have he : (host T).filter (fun e => p ∈ e) = (T.filter (fun t => p.val ⊆ t)).image pairEdge := by
    ext e
    simp only [host,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hp⟩
      exact ⟨t,⟨ht,(mem_pairEdge _ _).mp hp⟩,rfl⟩
    · rintro ⟨t,⟨ht,hp⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,(mem_pairEdge _ _).mpr hp⟩
  rw [he]
  apply Finset.card_image_of_injOn
  intro t ht u hu hh
  have ht' : t ∈ T.filter (fun t => p.val ⊆ t) := ht
  have hu' : u ∈ T.filter (fun t => p.val ⊆ t) := hu
  exact pairEdge_inj (hT t (Finset.mem_filter.mp ht').1) (hT u (Finset.mem_filter.mp hu').1) hh

def decode (T : Finset (Finset V)) (M : Finset (Finset (VPair V))) : Finset (Finset V) :=
  T.filter (fun t => pairEdge t ∈ M)

theorem host_decode (T : Finset (Finset V)) (M : Finset (Finset (VPair V))) (hM : M ⊆ host T) :
    host (decode T M) = M := by
  ext e
  constructor
  · intro he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ht).2
  · intro he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hM he)
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩,rfl⟩

theorem decode_card (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M : Finset (Finset (VPair V))) (hM : M ⊆ host T) :
    (decode T M).card = M.card := by
  have hcard : (host (decode T M)).card = (decode T M).card := by
    apply Finset.card_image_of_injOn
    intro t ht u hu hh
    have ht' : t ∈ decode T M := ht
    have hu' : u ∈ decode T M := hu
    exact pairEdge_inj (hT t (Finset.mem_filter.mp ht').1) (hT u (Finset.mem_filter.mp hu').1) hh
  simpa only [host_decode T M hM] using hcard.symm

def Matching (M : Finset (Finset (VPair V))) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem decode_degree_le_one (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M : Finset (Finset (VPair V))) (h : Matching M) (p : VPair V) :
    pairDegree (decode T M) p ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨htd,htp⟩ := Finset.mem_filter.mp ht
  obtain ⟨hud,hup⟩ := Finset.mem_filter.mp hu
  obtain ⟨htT,htM⟩ := Finset.mem_filter.mp htd
  obtain ⟨huT,huM⟩ := Finset.mem_filter.mp hud
  by_contra hne
  have he : pairEdge t ≠ pairEdge u := fun heq => hne (pairEdge_inj (hT t htT) (hT u huT) heq)
  exact (Finset.disjoint_left.mp (h _ htM _ huM he)) ((mem_pairEdge _ _).mpr htp) ((mem_pairEdge _ _).mpr hup)

theorem decoded_union (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (M N : Finset (Finset (VPair V))) (hM : M ⊆ host T) (hN : N ⊆ host T)
    (hm : Matching M) (hn : Matching N) (hdis : Disjoint M N) :
    let U := decode T M ∪ decode T N
    U ⊆ T ∧ U.card = M.card + N.card ∧ ∀ p, pairDegree U p ≤ 2 := by
  have hd : Disjoint (decode T M) (decode T N) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    exact (Finset.disjoint_left.mp hdis) (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
  refine ⟨Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd,decode_card T hT M hM,decode_card T hT N hN]
  · intro p
    have h₁ := decode_degree_le_one T hT M hm p
    have h₂ := decode_degree_le_one T hT N hn p
    unfold pairDegree at h₁ h₂ ⊢
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    · omega
    · exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

end P837Pair


end PMCombined0

/- Proof module: SparseCoverVerified. -/
section PMCombined1

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def bits (Q : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  Q.filter (fun e => e ⊆ S)

def sparse (Q : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → (bits Q S).card ≤ S.card-2

def covered (Q : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ p : P837Pair.VPair V, p.val ⊆ S → ∃ e ∈ bits Q S, p.val ⊆ e

theorem three_pack_card (e : Finset V) (he : e.card = 3) :
    (P837Pair.pairEdge e).card = 3 := by rw [P837Pair.card_pairEdge,he]; decide

theorem covered_sparse_support {Q : Finset (Finset V)}
    (hQ : ∀ e ∈ Q, e.card = 3) (hSparse : sparse Q)
    (S : Finset V) (hCov : covered Q S) (hSize : 2 ≤ S.card) :
    S.card = 3 := by
  let T := bits Q S
  have hT (e : Finset V) (he : e ∈ T) : e.card = 3 :=
    hQ e (Finset.mem_filter.mp he).1
  have hsub (e : Finset V) (he : e ∈ T) : e ⊆ S :=
    (Finset.mem_filter.mp he).2
  have hPairs : P837Pair.pairEdge S = T.biUnion P837Pair.pairEdge := by
    ext p
    simp only [P837Pair.mem_pairEdge,Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨e,he,hp⟩ := hCov p h
      exact ⟨e,he,hp⟩
    · rintro ⟨e,he,hp⟩
      exact hp.trans (hsub e he)
  have hsum : ∑ e ∈ T,(P837Pair.pairEdge e).card = 3*T.card := by
    calc
      _ = ∑ _e ∈ T,(3:ℕ) := Finset.sum_congr rfl (fun e he => three_pack_card e (hT e he))
      _ = _ := by simp [mul_comm]
  have hbound : S.card.choose 2 ≤ 3*T.card := by
    rw [←P837Pair.card_pairEdge,hPairs,←hsum]
    exact Finset.card_biUnion_le
  have hSparse' : T.card ≤ S.card-2 := hSparse S hSize
  have hbound' : S.card.choose 2 ≤ 3*(S.card-2) := hbound.trans (Nat.mul_le_mul_left 3 hSparse')
  have hB : ((S.card.choose 2 : ℕ):ℝ) ≤ 3*((S.card:ℝ)-2) := by
    have hh : ((S.card.choose 2 : ℕ):ℝ) ≤ (3*(S.card-2):ℕ) := by exact_mod_cast hbound'
    push_cast [Nat.cast_sub hSize] at hh
    exact hh
  rw [Nat.cast_choose_two] at hB
  have hSizeR : (2:ℝ) ≤ S.card := by exact_mod_cast hSize
  have hupper : S.card ≤ 4 := by
    by_contra! hn
    have hn' : (4:ℝ) < S.card := by exact_mod_cast hn
    have hm := mul_pos (show 0 < (S.card:ℝ)-3 by linarith only [hn']) (sub_pos.mpr hn')
    nlinarith only [hB,hm]
  have hlower : 3 ≤ S.card := by
    by_contra! hh
    have he : S.card = 2 := by omega
    rw [he] at hbound'
    norm_num at hbound'
  by_contra! hne
  have hS₄ : S.card = 4 := by omega
  have hm : T.card = 2 := by
    have hC : S.card.choose 2 = 6 := by rw [hS₄]; decide
    rw [hC] at hbound
    rw [hS₄] at hSparse'
    omega
  obtain ⟨e,f,hef,hEf⟩ := Finset.card_eq_two.mp hm
  have hE : e ∈ T := by rw [hEf]; simp
  have hF : f ∈ T := by rw [hEf]; simp
  have hE₃ := hT e hE
  have hF₃ := hT f hF
  have hsubEF : e ∪ f ⊆ S := Finset.union_subset (hsub _ hE) (hsub _ hF)
  have hu := Finset.card_le_card hsubEF
  have hEq := Finset.card_union_add_card_inter e f
  have hI : 2 ≤ (e∩f).card := by omega
  obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq hI
  let p : P837Pair.VPair V := ⟨R,hRc⟩
  have hp : p ∈ P837Pair.pairEdge e ∩ P837Pair.pairEdge f := by
    exact Finset.mem_inter.mpr ⟨(P837Pair.mem_pairEdge _ _).mpr
      (hR.trans Finset.inter_subset_left),(P837Pair.mem_pairEdge _ _).mpr
      (hR.trans Finset.inter_subset_right)⟩
  have hi : 0 < (P837Pair.pairEdge e ∩ P837Pair.pairEdge f).card :=
    Finset.card_pos.mpr ⟨p,hp⟩
  have hQ := Finset.card_union_add_card_inter (P837Pair.pairEdge e) (P837Pair.pairEdge f)
  rw [three_pack_card e hE₃,three_pack_card f hF₃] at hQ
  have heq : P837Pair.pairEdge S = P837Pair.pairEdge e ∪ P837Pair.pairEdge f := by
    rw [hPairs,hEf]
    simp
  rw [←heq,P837Pair.card_pairEdge,hS₄] at hQ
  change 6 + _ = 3 + 3 at hQ
  omega

theorem three_cubic_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x+y+z=1) : 24*x*y*z+x^3+y^3+z^3 ≤ 1 := by
  have h₁ := mul_nonneg hx (sq_nonneg (y-z))
  have h₂ := mul_nonneg hy (sq_nonneg (x-z))
  have h₃ := mul_nonneg hz (sq_nonneg (x-y))
  have hh : 24*x*y*z+x^3+y^3+z^3 ≤ (x+y+z)^3 := by
    nlinarith only [h₁,h₂,h₃]
  simpa only [hsum,one_pow] using hh

theorem three_product_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x+y+z=1) : x*y*z ≤ 1/27 := by
  have hm : x^(1/3:ℝ)*y^(1/3:ℝ)*z^(1/3:ℝ) ≤ (1/3:ℝ)*x+(1/3:ℝ)*y+(1/3:ℝ)*z :=
    Real.geom_mean_le_arith_mean3_weighted (by norm_num) (by norm_num) (by norm_num) hx hy hz (by norm_num)
  have hm' : x^(1/3:ℝ)*y^(1/3:ℝ)*z^(1/3:ℝ) ≤ 1/3 := by
    linarith only [hm,hsum]
  have hq := pow_le_pow_left₀ (show 0 ≤ x^(1/3:ℝ)*y^(1/3:ℝ)*z^(1/3:ℝ) by positivity) hm' 3
  have hp (u : ℝ) (hu : 0 ≤ u) : (u^(1/3:ℝ))^3 = u := by
    rw [←Real.rpow_mul_natCast hu]
    norm_num
  rw [mul_pow,mul_pow,hp x hx,hp y hy,hp z hz] at hq
  norm_num at hq ⊢
  exact hq

end P837LocalSparse

end PMCombined1

/- Proof module: SparseTransferVerified. -/
section PMCombined2

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def support (w : V → ℝ) : Finset V := Finset.univ.filter (fun i => 0 < w i)

noncomputable def lag (Q : Finset (Finset V)) (w : V → ℝ) : ℝ :=
  ∑ e ∈ Q, ∏ i ∈ e,w i

noncomputable def cubes (w : V → ℝ) : ℝ := ∑ i : V,w i^3

noncomputable def obj (Q : Finset (Finset V)) (A B : ℝ) (w : V → ℝ) : ℝ :=
  A*lag Q w+B*cubes w

def transfer (w : V → ℝ) (x y : V) (i : V) : ℝ :=
  if i=x then w x+w y else if i=y then 0 else w i

theorem transfer_nonneg (w : V → ℝ) (hw : ∀ i,0 ≤ w i) (x y i : V) :
    0 ≤ transfer w x y i := by
  unfold transfer
  split_ifs
  · exact add_nonneg (hw x) (hw y)
  · rfl
  · exact hw i

theorem transfer_sum (w : V → ℝ) (x y : V) (hxy : x≠y) :
    (∑ i : V,transfer w x y i) = ∑ i : V,w i := by
  let S := ((Finset.univ : Finset V).erase x).erase y
  have hx : x ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hy : y ∈ (Finset.univ : Finset V).erase x := Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ _⟩
  have he (g : V→ℝ) : (∑ i : V,g i) = g x+g y+∑ i ∈ S,g i := by
    rw [←Finset.add_sum_erase _ g hx,←Finset.add_sum_erase _ g hy]
    simp only [S]
    ring
  rw [he (transfer w x y),he w]
  have hh : (∑ i ∈ S,transfer w x y i) = ∑ i ∈ S,w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hiy := (Finset.mem_erase.mp hi).1
    have hix := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [transfer,hix,hiy]
  rw [hh]
  simp [transfer,hxy.symm]

theorem transfer_support (w : V → ℝ) (hw : ∀ i,0 ≤ w i) (x y : V)
    (hxy : x≠y) (hx : 0 < w x) :
    support (transfer w x y) = (support w).erase y := by
  ext i
  simp only [support,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and]
  by_cases hix : i=x
  · subst i
    have hsum : 0 < w x+w y := add_pos_of_pos_of_nonneg hx (hw y)
    simp [transfer,hxy,hx,hsum]
  · by_cases hiy : i=y
    · subst i; simp [transfer,hix]
    · simp [transfer,hix,hiy]

theorem transfer_obj_le (Q : Finset (Finset V)) (A B : ℝ) (hB : 0 ≤ B)
    (w : V→ℝ) (hw : ∀ i,0 ≤ w i)
    (x y : V) (hxy : x≠y) (hx : 0 < w x) (hy : 0 < w y)
    (hAbsent : ∀ e∈bits Q (support w), ¬ (x∈e ∧ y∈e)) :
    obj Q A B w ≤ max (obj Q A B (transfer w x y)) (obj Q A B (transfer w y x)) := by
  classical
  let l := transfer w x y
  let r := transfer w y x
  let h := w x+w y
  let a := w x/h
  let b := w y/h
  have hh : 0 < h := add_pos hx hy
  have ha : 0 ≤ a := div_nonneg hx.le hh.le
  have hb : 0 ≤ b := div_nonneg hy.le hh.le
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [←add_div]
    exact div_self hh.ne'
  have hlin (i : V) : w i = a*l i+b*r i := by
    by_cases hix : i=x
    · subst i
      simp [l,r,transfer,hxy,a,h,hh.ne']
    · by_cases hiy : i=y
      · subst i
        simp [l,r,transfer,hxy.symm,b,h,add_comm,hh.ne']
      · simp only [l,r,transfer,hix,hiy,if_false]
        rw [←add_mul,hab,one_mul]
  have hRest (i : V) (hix : i≠x) (hiy : i≠y) :
      l i=w i ∧ r i=w i := by simp [l,r,transfer,hix,hiy]
  have hprod (e : Finset V) (he : e∈Q) :
      (∏ i∈e,w i) = a*(∏ i∈e,l i)+b*(∏ i∈e,r i) := by
    by_cases heS : e⊆support w
    · have he' : e ∈ bits Q (support w) := Finset.mem_filter.mpr ⟨he,heS⟩
      have hNot := hAbsent e he'
      by_cases hxe : x∈e
      · have hye : y∉e := fun hh => hNot ⟨hxe,hh⟩
        rw [←Finset.mul_prod_erase e w hxe,←Finset.mul_prod_erase e l hxe,
          ←Finset.mul_prod_erase e r hxe]
        have htail (i : V) (hi : i∈e.erase x) :=
          hRest i (Finset.mem_erase.mp hi).1 (fun hi' => hye (hi' ▸ (Finset.mem_erase.mp hi).2))
        rw [Finset.prod_congr rfl (fun i hi=> (htail i hi).1),
          Finset.prod_congr rfl (fun i hi=> (htail i hi).2)]
        rw [hlin x]
        ring
      · by_cases hye : y∈e
        · rw [←Finset.mul_prod_erase e w hye,←Finset.mul_prod_erase e l hye,
            ←Finset.mul_prod_erase e r hye]
          have htail (i : V) (hi : i∈e.erase y) :=
            hRest i (fun hi' => hxe (hi' ▸ (Finset.mem_erase.mp hi).2)) (Finset.mem_erase.mp hi).1
          rw [Finset.prod_congr rfl (fun i hi=> (htail i hi).1),
            Finset.prod_congr rfl (fun i hi=> (htail i hi).2)]
          rw [hlin y]
          ring
        · have htail (i : V) (hi : i∈e) :=
            hRest i (fun hi' => hxe (hi' ▸ hi)) (fun hi' => hye (hi' ▸ hi))
          rw [Finset.prod_congr rfl (fun i hi=> (htail i hi).1),
            Finset.prod_congr rfl (fun i hi=> (htail i hi).2),←add_mul,hab,one_mul]
    · have hex : ∃ i ∈ e,i∉support w := by
        by_contra! hsub
        exact heS hsub
      obtain ⟨i,hi,his⟩ := hex
      have hzero : w i=0 := le_antisymm (by simpa [support] using his) (hw i)
      have hix : i≠x := by intro hix; subst i; linarith only [hzero,hx]
      have hiy : i≠y := by intro hiy; subst i; linarith only [hzero,hy]
      obtain ⟨hl,hr⟩ := hRest i hix hiy
      rw [Finset.prod_eq_zero hi hzero, Finset.prod_eq_zero hi (hl.trans hzero),
        Finset.prod_eq_zero hi (hr.trans hzero)]
      ring
  have hlag : lag Q w=a*lag Q l+b*lag Q r := by
    unfold lag
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e he=> hprod e he)
  have hcubes : cubes w ≤ a*cubes l+b*cubes r := by
    unfold cubes
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hl0 : 0 ≤ l i := transfer_nonneg w hw x y i
    have hr0 : 0 ≤ r i := transfer_nonneg w hw y x i
    have hc := (convexOn_pow (𝕜 := ℝ) 3).2
      (show l i ∈ Set.Ici 0 from hl0) (show r i ∈ Set.Ici 0 from hr0) ha hb hab
    simpa only [smul_eq_mul,←hlin i] using hc
  let M := max (obj Q A B l) (obj Q A B r)
  calc
    obj Q A B w ≤ a * obj Q A B l+b*obj Q A B r := by
      unfold obj
      rw [hlag]
      have hc := mul_le_mul_of_nonneg_left hcubes hB
      nlinarith only [hc]
    _ ≤ a*M+b*M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = _ := by rw [←add_mul,hab,one_mul]

theorem exists_paircovered_ge (Q : Finset (Finset V)) (A B : ℝ) (hB : 0 ≤ B)
    (w : V→ℝ) (hw₀ : ∀ i,0 ≤ w i) (hw₁ : ∑ i : V,w i=1) :
    ∃ z : V→ℝ,(∀ i,0 ≤ z i) ∧ (∑ i : V,z i=1) ∧
      covered Q (support z) ∧ obj Q A B w ≤ obj Q A B z := by
  classical
  let F := fun n : ℕ => ∀ w : V→ℝ, (support w).card=n →
      (∀ i,0 ≤ w i) → (∑ i : V,w i=1) →
      ∃ z : V→ℝ,(∀ i,0 ≤ z i) ∧ (∑ i : V,z i=1) ∧
        covered Q (support z) ∧ obj Q A B w ≤ obj Q A B z
  have hAll (n : ℕ) : F n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu hu₀ hu₁
      by_cases hCov : covered Q (support u)
      · exact ⟨u,hu₀,hu₁,hCov,le_rfl⟩
      have hBad : ∃ p : P837Pair.VPair V, p.val ⊆ support u ∧ ∀ e∈bits Q (support u), ¬p.val⊆e := by
        unfold covered at hCov
        push_neg at hCov
        exact hCov
      obtain ⟨p,hps,hp⟩ := hBad
      obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp p.property
      have hxS : x∈support u := hps (by simp [he])
      have hyS : y∈support u := hps (by simp [he])
      have hx : 0 < u x := (Finset.mem_filter.mp hxS).2
      have hy : 0 < u y := (Finset.mem_filter.mp hyS).2
      have habsent : ∀ e∈bits Q (support u), ¬(x∈e ∧ y∈e) := by
        intro e he' hmem
        apply hp e he'
        rw [he]
        exact Finset.insert_subset_iff.mpr ⟨hmem.1,Finset.singleton_subset_iff.mpr hmem.2⟩
      let l := transfer u x y
      let r := transfer u y x
      have hl : (support l).card < n := by
        rw [transfer_support u hu₀ x y hxy hx,Finset.card_erase_of_mem hyS,hu]
        have hpos := Finset.card_pos.mpr ⟨y,hyS⟩
        omega
      have hr : (support r).card < n := by
        rw [transfer_support u hu₀ y x hxy.symm hy,Finset.card_erase_of_mem hxS,hu]
        have hpos := Finset.card_pos.mpr ⟨x,hxS⟩
        omega
      have hmax := transfer_obj_le Q A B hB u hu₀ x y hxy hx hy habsent
      by_cases hlr : obj Q A B l ≤ obj Q A B r
      · rw [max_eq_right hlr] at hmax
        obtain ⟨z,hz₀,hz₁,hzc,hzr⟩ := ih _ hr r rfl (transfer_nonneg u hu₀ y x)
          ((transfer_sum u y x hxy.symm).trans hu₁)
        exact ⟨z,hz₀,hz₁,hzc,hmax.trans hzr⟩
      · rw [max_eq_left (le_of_not_ge hlr)] at hmax
        obtain ⟨z,hz₀,hz₁,hzc,hzl⟩ := ih _ hl l rfl (transfer_nonneg u hu₀ x y)
          ((transfer_sum u x y hxy).trans hu₁)
        exact ⟨z,hz₀,hz₁,hzc,hmax.trans hzl⟩
  exact hAll _ w rfl hw₀ hw₁

end P837LocalSparse

end PMCombined2

/- Proof module: LocalSparseScalarVerified. -/
section PMCombined3

namespace P837LocalSparse

noncomputable def tau (r : ℝ) : ℝ := (1-r-(1-r)*Real.sqrt (1-r))/2
noncomputable def ell (b r lam c : ℝ) : ℝ :=
  3*(1-b)*b^2*(1-r) + b^3*(6*lam+(4/9:ℝ)*c)

theorem star_bound (x : ℝ) (hx : 0 ≤ x) :
    3*x^2*(1-x) ≤ 4/9 := by
  have hmul : 0 ≤ (x-2/3)^2*(3*x+1) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hx])
  nlinarith only [hmul]

theorem cubic_chord₁ (x : ℝ) (h₁ : 1/2 ≤ x) (h₂ : x ≤ 3/4) :
    x^3 ≤ (19/20:ℝ)*x^2-9/80 := by
  have hmul : 0 ≤ (3/4-x)*(x-1/2)*(x+3/10) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)) (by linarith only [h₁])
  nlinarith only [hmul]

theorem cubic_chord₂ (x : ℝ) (h₁ : 2/3 ≤ x) (h₂ : x ≤ 7/8) :
    x^3 ≤ (1033/888:ℝ)*x^2-49/222 := by
  have hmul : 0 ≤ (7/8-x)*(x-2/3)*(x+14/37) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)) (by linarith only [h₁])
  nlinarith only [hmul]

theorem intermediate_gap (r : ℝ) (hr₁ : 1/4 ≤ r) (hr₂ : r ≤ 5/9) :
    (1+2*r*Real.sqrt r)/27 < tau r := by
  let x := Real.sqrt r
  let y := Real.sqrt (1-r)
  have hr0 : 0 ≤ r := by linarith only [hr₁]
  have hr0' : 0 ≤ 1-r := by linarith only [hr₂]
  have hx : x^2 = r := Real.sq_sqrt hr0
  have hy : y^2 = 1-r := Real.sq_sqrt hr0'
  have hx₁ : (1/2:ℝ) ≤ x := by
    exact (Real.le_sqrt (by norm_num : 0 ≤ (1/2:ℝ)) hr0).2 (by nlinarith only [hr₁])
  have hx₂ : x ≤ (3/4:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hr₂]⟩
  have hy₁ : (2/3:ℝ) ≤ y := by
    exact (Real.le_sqrt (by norm_num : 0 ≤ (2/3:ℝ)) hr0').2 (by nlinarith only [hr₂])
  have hy₂ : y ≤ (7/8:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hr₁]⟩
  have hcx := cubic_chord₁ x hx₁ hx₂
  have hcy := cubic_chord₂ y hy₁ hy₂
  rw [hx] at hcx
  rw [hy] at hcy
  change (1+2*r*x)/27 < (1-r-(1-r)*y)/2
  rw [show 2*r*x = 2*x^3 by rw [←hx]; ring, ←show y^3 = (1-r)*y by rw [pow_succ,hy]]
  nlinarith only [hcx,hcy,hr₁]

def q (s : ℝ) : ℝ := 225*s^5+225*s^4-481*s^3+665*s^2-968*s+424

theorem q_pos (s : ℝ) (hs : 433/500 ≤ s) : 0 < q s := by
  let v := s-(433/500:ℝ)
  have hv : 0 ≤ v := sub_nonneg.mpr hs
  have he : q s = (10224354671037/1250000000000:ℝ)+
      (159423725289/500000000:ℝ)*v+(944545933/500000:ℝ)*v^2+
      (1985801/1000:ℝ)*v^3+(4797/4:ℝ)*v^4+225*v^5 := by
    dsimp [q,v]
    ring
  rw [he]
  positivity

theorem low_gap (r s Y : ℝ) (hr : 0 < r) (hquarter : r ≤ 1/4)
    (hs₀ : 0 ≤ s) (hs : s^2 = 1-r) :
    let A := (1-s)*(2-s)/2
    let B := (3*s-2)/4
    r*s*Y < ((2*Y^2+12)/5)*A + 2*B - (2/9:ℝ)*r := by
  dsimp
  have hs₁ : s < 1 := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ s+1 by linarith only [hs₀])
    nlinarith only [hs,hr,hp]
  have hsr : (433/500:ℝ) ≤ s := by
    by_contra! hh
    have hp := mul_pos (sub_pos.mpr hh) (show (0:ℝ) < 433/500+s by linarith only [hs₀])
    nlinarith only [hs,hquarter,hp]
  let A := (1-s)*(2-s)/2
  let B := (3*s-2)/4
  have hA : 0 < A := by
    dsimp [A]; exact div_pos (mul_pos (sub_pos.mpr hs₁) (by linarith only [hs₁])) (by norm_num)
  let G := ((2*Y^2+12)/5)*A + 2*B - (2/9:ℝ)*r - r*s*Y
  have hr': r = 1-s^2 := by linarith only [hs]
  have he : 8*A*G = (4*A*Y-5*r*s)^2/5 + (1-s)*q s/45 := by
    dsimp [G,A,B,q]
    rw [hr']
    ring
  have hq := q_pos s hsr
  have hR : 0 < (4*A*Y-5*r*s)^2/5 + (1-s)*q s/45 := by
    have hP : 0 < (1-s)*q s := mul_pos (sub_pos.mpr hs₁) hq
    have hP' := div_pos hP (by norm_num : (0:ℝ) < 45)
    have hS : 0 ≤ (4*A*Y-5*r*s)^2/5 := by positivity
    linarith only [hP',hS]
  have hG : 0 < G := by
    by_contra! hn
    have hnon : 8*A*G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    rw [he] at hnon
    exact (not_le_of_gt hR) hnon
  exact sub_pos.mp hG

theorem low_multipliers_impossible (N r s D : ℝ)
    (hN : 5 ≤ N) (hr : 0 < r) (hquarter : r ≤ 1/4)
    (hs₀ : 0 ≤ s) (hs : s^2 = 1-r)
    (hD₁ : N*((1-s)*(2-s)/2)+2*((3*s-2)/4)-(2/9:ℝ)*r ≤ D)
    (hD₂ : D ≤ r*s*Real.sqrt ((5*N-12)/2)) : False := by
  let Y := Real.sqrt ((5*N-12)/2)
  have hY : Y^2 = (5*N-12)/2 := Real.sq_sqrt (by linarith only [hN])
  have hN' : (2*Y^2+12)/5 = N := by rw [hY]; ring
  have hg := low_gap r s Y hr hquarter hs₀ hs
  dsimp only at hg
  rw [hN'] at hg
  have hh : D ≤ r*s*Y := hD₂
  exact (not_lt_of_ge (hD₁.trans hh)) hg

theorem normalized_cone_bound (b r lam c : ℝ)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hcc : c ≤ 1) (h24 : 24*lam+c ≤ 1)
    (h27 : lam ≤ 1/27) (hcube : c ≤ r*Real.sqrt r)
    (hlow : r < 1/4 → lam+(2/27:ℝ)*c ≤ tau r) :
    ell b r lam c ≤ 4/9 := by
  have hb₀' : 0 ≤ 1-b := sub_nonneg.mpr hb₁
  have hbr : 0 ≤ b^3 := pow_nonneg hb₀ _
  by_cases hh : (5/9:ℝ) ≤ r
  · have hboth : 6*lam + (4/9:ℝ)*c ≤ 4/9 := by linarith only [h24,hcc]
    have hbcap : 3*(1-b)*b^2*(1-r) ≤ 3*(1-b)*b^2*(4/9) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh]) (by positivity)
    have hcb : 0 ≤ (1-b)^2*(1+2*b) := by positivity
    unfold ell
    calc
      _ ≤ 3*(1-b)*b^2*(4/9) + b^3*(4/9) :=
        by
          have hh2 := mul_le_mul_of_nonneg_left hboth hbr
          linarith only [hbcap, hh2]
      _ ≤ _ := by nlinarith only [hcb]
  · have hr₂ : r ≤ 5/9 := (lt_of_not_ge hh).le
    have hg : lam+(2/27:ℝ)*c ≤ tau r := by
      by_cases hm : r < 1/4
      · exact hlow hm
      · have hm' : 1/4 ≤ r := le_of_not_gt hm
        have h := intermediate_gap r hm' hr₂
        linarith only [h,h27,hcube]
    let s := Real.sqrt (1-r)
    have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
    have hs₁ : s ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hr₀]⟩
    have hs : s^2 = 1-r := Real.sq_sqrt (sub_nonneg.mpr hr₁)
    have htc : 6*lam+(4/9:ℝ)*c ≤ 3*(1-r)*(1-s) := by
      change lam+(2/27:ℝ)*c ≤ (1-r-(1-r)*s)/2 at hg
      nlinarith only [hg]
    unfold ell
    calc
      _ ≤ 3*(1-b)*b^2*(1-r)+b^3*(3*(1-r)*(1-s)) :=
        by
          have hh2 := mul_le_mul_of_nonneg_left htc hbr
          linarith only [hh2]
      _ = 3*(b*s)^2*(1-b*s) := by rw [←hs]; ring
      _ ≤ _ := star_bound (b*s) (mul_nonneg hb₀ hs₀)

end P837LocalSparse

end PMCombined3

/- Proof module: SparseBasicVerified. -/
section PMCombined4

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem support_pow_sum (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (k : ℕ) (hk : k≠0) :
    (∑ i : V,w i^k) = ∑ i ∈ support w,w i^k := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi his
  have hzero : w i=0 := le_antisymm (by simpa [support] using his) (hw i)
  simp [hzero,hk]

theorem restrict_lag (Q : Finset (Finset V)) (w : V→ℝ) (hw : ∀ i,0 ≤ w i) :
    lag Q w = lag (bits Q (support w)) w := by
  unfold lag
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hnot
  have hsub : ¬e⊆support w := fun h => hnot (Finset.mem_filter.mpr ⟨he,h⟩)
  have hbad : ∃ i∈e,i∉support w := by by_contra! hc; exact hsub hc
  obtain ⟨i,hi,his⟩ := hbad
  have hzero : w i=0 := le_antisymm (by simpa [support] using his) (hw i)
  exact Finset.prod_eq_zero hi hzero

theorem simplex_coordinate_le_one (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) (i : V) :
    w i ≤ 1 := by
  rw [←hs]
  exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i)

theorem simplex_cubes_le_one (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) :
    cubes w ≤ 1 := by
  unfold cubes
  rw [←hs]
  exact Finset.sum_le_sum (fun i _ =>
    pow_le_of_le_one (hw i) (simplex_coordinate_le_one w hw hs i) (by omega))

noncomputable def rho (w : V→ℝ) : ℝ := ∑ i : V,w i^2

theorem simplex_rho_bounds (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) :
    0 < rho w ∧ rho w ≤ 1 ∧ cubes w ≤ rho w*Real.sqrt (rho w) := by
  have hn : ∀ i : V, w i^2 ≤ rho w :=
    fun i => Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i)
  have hr : 0 < rho w := by
    by_contra! hh
    have hz : ∀ i,w i=0 := by
      intro i
      have hi := hn i
      have hsq := sq_nonneg (w i)
      nlinarith only [hi,hh,hsq]
    simp [hz] at hs
  refine ⟨hr,?_,?_⟩
  · unfold rho
    rw [←hs]
    exact Finset.sum_le_sum (fun i _ =>
      pow_le_of_le_one (hw i) (simplex_coordinate_le_one w hw hs i) (by omega))
  · unfold cubes
    rw [rho, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hle : w i ≤ Real.sqrt (rho w) := (Real.le_sqrt (hw i) hr.le).2 (hn i)
    calc
      _ = (w i)^2*w i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

theorem paircovered_base (Q : Finset (Finset V)) (hQ : ∀ e ∈ Q,e.card=3)
    (hSparse : sparse Q) (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1)
    (hCov : covered Q (support w)) :
    lag Q w ≤ 1/27 ∧ 24*lag Q w+cubes w ≤ 1 := by
  classical
  let S := support w
  let T := bits Q S
  have hlag : lag Q w=lag T w := restrict_lag Q w hw
  by_cases hsize : 2 ≤ S.card
  · have hc : S.card=3 := covered_sparse_support hQ hSparse S hCov hsize
    have hT {e : Finset V} (he : e∈T) : e=S :=
      Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp he).2
        (by rw [hc,hQ e (Finset.mem_filter.mp he).1])
    have hTsub : T ⊆ {S} := fun e he => Finset.mem_singleton.mpr (hT he)
    have hprod : lag T w ≤ ∏ i ∈ S,w i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun e _ _ => Finset.prod_nonneg (fun i _ => hw i))
        |>.trans_eq (Finset.sum_singleton _ _)
    obtain ⟨x,y,z,hxy,hxz,hyz,hS⟩ := Finset.card_eq_three.mp hc
    have hsum : w x+w y+w z=1 := by
      have hh := support_pow_sum w hw 1 one_ne_zero
      simp only [pow_one] at hh
      rw [hs] at hh
      change 1 = ∑ i ∈ S,w i at hh
      rw [hS] at hh
      simp [Finset.sum_insert,hxy,hxz,hyz] at hh
      linarith only [hh]
    have hprod' : lag Q w ≤ w x*w y*w z := by
      rw [hlag]
      rw [hS] at hprod
      simpa [Finset.prod_insert,hxy,hxz,hyz,mul_assoc] using hprod
    have hcubes : cubes w=w x^3+w y^3+w z^3 := by
      unfold cubes
      rw [support_pow_sum w hw 3 (by decide)]
      change (∑ i ∈ S,w i^3) = _
      rw [hS]
      simp [Finset.sum_insert,hxy,hxz,hyz,add_assoc]
    refine ⟨hprod'.trans (three_product_bound _ _ _ (hw _) (hw _) (hw _) hsum),?_⟩
    rw [hcubes]
    have hh := three_cubic_bound _ _ _ (hw x) (hw y) (hw z) hsum
    nlinarith only [hh,hprod']
  · have hEmpty : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hs' := Finset.card_le_card (Finset.mem_filter.mp he).2
      have ht := hQ e (Finset.mem_filter.mp he).1
      omega
    rw [hlag,hEmpty]
    constructor
    · norm_num [lag]
    · simpa [lag] using simplex_cubes_le_one w hw hs

theorem basic_sparse_moments (Q : Finset (Finset V)) (hQ : ∀ e ∈ Q,e.card=3)
    (hSparse : sparse Q) (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) :
    lag Q w ≤ 1/27 ∧ 24*lag Q w+cubes w ≤ 1 := by
  constructor
  · obtain ⟨z,hz,hzs,hCov,hobj⟩ := exists_paircovered_ge Q 1 0 (by norm_num) w hw hs
    have hh : lag Q w ≤ lag Q z := by simpa [obj] using hobj
    exact hh.trans (paircovered_base Q hQ hSparse z hz hzs hCov).1
  · obtain ⟨z,hz,hzs,hCov,hobj⟩ := exists_paircovered_ge Q 24 1 (by norm_num) w hw hs
    have hh : 24*lag Q w+cubes w ≤ 24*lag Q z+cubes z := by simpa [obj] using hobj
    exact hh.trans (paircovered_base Q hQ hSparse z hz hzs hCov).2

end P837LocalSparse

end PMCombined4

/- Proof module: SparseDirectionVerified. -/
section PMCombined5

namespace P837LocalSparse

open scoped BigOperators Topology
open Filter

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def aff (w u : V→ℝ) (t : ℝ) (i : V) : ℝ :=
  w i + t*(u i-w i)

noncomputable def linkSum (Q : Finset (Finset V)) (w : V→ℝ) : ℝ :=
  ∑ e ∈ Q, ∑ i ∈ e, ∏ j ∈ e.erase i,w j

noncomputable def phi (Q : Finset (Finset V)) (w : V→ℝ) : ℝ :=
  lag Q w + (2/27:ℝ)*cubes w - tau (rho w)

theorem derivative_prod {I : Type*} [DecidableEq I] (S : Finset I)
    (f : I→ℝ→ℝ) (d : I→ℝ)
    (h : ∀ i ∈ S, HasDerivAt (f i) (d i) 0) :
    HasDerivAt (fun t => ∏ i ∈ S,f i t) (∑ i ∈ S,d i * ∏ j ∈ S.erase i,f j 0) 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using (hasDerivAt_const (x := (0:ℝ)) (c := (1:ℝ)))
  | insert i S hi ih =>
    have hd := (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert hd using 1
    · funext t
      simp [Finset.prod_insert,hi]
    · rw [Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := fun hh => hi (hh.symm ▸ hj)
      rw [Finset.erase_insert_of_ne hij]
      rw [Finset.prod_insert (fun hm => hi (Finset.mem_erase.mp hm).2)]
      ring

theorem derivative_aff (w u : V→ℝ) (i : V) :
    HasDerivAt (fun t => aff w u t i) (u i-w i) 0 := by
  have h := (hasDerivAt_const (x := (0:ℝ)) (c := w i)).add
    ((hasDerivAt_id (0:ℝ)).mul_const (u i-w i))
  convert h using 1
  · funext t; rfl
  · ring

theorem derivative_lag_toward_constant (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (w u : V→ℝ) (c : ℝ) (hu : ∀ e∈Q,∀ i∈e,u i=c) :
    HasDerivAt (fun t => lag Q (aff w u t)) (c*linkSum Q w-3*lag Q w) 0 := by
  unfold lag linkSum
  have h := HasDerivAt.fun_sum (u := Q)
    (fun e _ => derivative_prod e (fun i t => aff w u t i) (fun i=>u i-w i)
      (fun i _ => derivative_aff w u i))
  convert h using 1
  simp only [aff,zero_mul,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum]
  have hterm (i : V) (hi : i∈e) :
      (u i-w i)*(∏ j ∈ e.erase i,w j) =
        c*(∏ j∈e.erase i,w j) - ∏ j∈e,w j := by
    rw [hu e he i hi,←Finset.mul_prod_erase e w hi]
    ring
  rw [Finset.sum_congr rfl hterm,Finset.sum_sub_distrib]
  congr 1
  simp [Finset.sum_const,nsmul_eq_mul,hQ e he]

theorem derivative_rho_toward_constant (w u : V→ℝ) (c : ℝ)
    (h0 : ∀ i,w i=0 ∨ u i=c) (hs : ∑ i : V,w i=1) :
    HasDerivAt (fun t => rho (aff w u t)) (2*c-2*rho w) 0 := by
  unfold rho
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset V))
    (fun i _ => (derivative_aff w u i).pow 2)
  convert h using 1
  simp only [aff,zero_mul,add_zero]
  rw [show 2*c = 2*c*(∑ i : V,w i) by rw [hs,mul_one],Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases h0 i with hj | hj <;> simp [hj] <;> ring

theorem derivative_cubes_toward_constant (w u : V→ℝ) (c : ℝ)
    (h0 : ∀ i,w i=0 ∨ u i=c) :
    HasDerivAt (fun t => cubes (aff w u t)) (3*c*rho w-3*cubes w) 0 := by
  unfold rho cubes
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset V))
    (fun i _ => (derivative_aff w u i).pow 3)
  convert h using 1
  simp only [aff,zero_mul,add_zero]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases h0 i with hj | hj <;> simp [hj] <;> ring

theorem derivative_tau {f : ℝ→ℝ} {r' : ℝ}
    (hf : HasDerivAt f r' 0) (hr : f 0 < 1) :
    HasDerivAt (fun t => tau (f t)) (((3*Real.sqrt (1-f 0)-2)/4)*r') 0 := by
  have h1 := (hasDerivAt_const (x := (0:ℝ)) (c := (1:ℝ))).sub hf
  have hs : 0 < 1-f 0 := sub_pos.mpr hr
  have hs2 : (Real.sqrt (1-f 0))^2=1-f 0 := Real.sq_sqrt hs.le
  have hs0 : 0 < Real.sqrt (1-f 0) := Real.sqrt_pos.2 hs
  have hd := (h1.sub (h1.mul (h1.sqrt hs.ne'))).div_const (2:ℝ)
  convert hd using 1
  · funext t
    rfl
  · let s := Real.sqrt (1-f 0)
    simp only [Pi.sub_apply,zero_sub]
    change ((3*s-2)/4)*r' = (-r' - ((-r')*s + (1-f 0)*((-r')/(2*s))))/2
    have hsq : s^2=1-f 0 := hs2
    rw [←hsq]
    field_simp [hs0.ne'] <;> ring

theorem derivative_phi_toward_constant (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (w u : V→ℝ) (c : ℝ)
    (hu : ∀ e∈Q,∀ i∈e,u i=c) (h0 : ∀ i,w i=0 ∨ u i=c) (hs : ∑ i : V,w i=1)
    (hr : rho w < 1) :
    let B := (3*Real.sqrt (1-rho w)-2)/4
    HasDerivAt (fun t => phi Q (aff w u t))
      (c*linkSum Q w-3*lag Q w+(2/27:ℝ)*(3*c*rho w-3*cubes w)-B*(2*c-2*rho w)) 0 := by
  have hl := derivative_lag_toward_constant Q hQ w u c hu
  have hc := derivative_cubes_toward_constant w u c h0
  have hρ := derivative_rho_toward_constant w u c h0 hs
  have hρ0 : rho (aff w u (0:ℝ))=rho w := by simp [rho,aff]
  have ht := derivative_tau hρ (by rw [hρ0]; exact hr)
  rw [hρ0] at ht
  exact (hl.add (hc.const_mul _)).sub ht

theorem directional_stationarity (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (w u : V→ℝ) (N : ℝ) (hN : 0 < N)
    (hu : ∀ e∈Q,∀ i∈e,u i=N⁻¹) (h0 : ∀ i,w i=0 ∨ u i=N⁻¹) (hs : ∑ i : V,w i=1)
    (hr₀ : 0 ≤ rho w) (hr : rho w < 1)
    (hMax : IsLocalMax (fun t => phi Q (aff w u t)) 0) :
    let r := rho w
    let s := Real.sqrt (1-r)
    let A := (1-s)*(2-s)/2
    let B := (3*s-2)/4
    linkSum Q w = N*(3*phi Q w+A)+2*B-(2/9:ℝ)*r := by
  have hd := derivative_phi_toward_constant Q hQ w u N⁻¹ hu h0 hs hr
  have hder := hMax.hasDerivAt_eq_zero hd
  change _ = (0:ℝ) at hder
  dsimp only
  have hsq : (Real.sqrt (1-rho w))^2 = 1-rho w := Real.sq_sqrt (by linarith only [hr])
  have hident : (1-Real.sqrt (1-rho w))*(2-Real.sqrt (1-rho w))/2 =
      3*tau (rho w)-2*rho w*((3*Real.sqrt (1-rho w)-2)/4) := by
    unfold tau
    nlinarith only [hsq]
  rw [hident]
  unfold phi
  field_simp [hN.ne'] at hder
  nlinarith only [hder]

end P837LocalSparse

end PMCombined5

/- Proof module: SparseLowMaxVerified. -/
section PMCombined6

namespace P837LocalSparse

open scoped BigOperators Topology
open Filter

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem support_zero (w : V→ℝ) (hw : ∀ i,0 ≤ w i) {i : V} (hi : i∉support w) :
    w i=0 := le_antisymm (by simpa [support] using hi) (hw i)

theorem support_sum (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (k : ℕ) (hk : k≠0) :
    (∑ i∈support w,w i^k) = ∑ i : V,w i^k := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [support_zero w hw hi,hk]

theorem small_rho_large_support (w : V→ℝ) (hw : ∀ i,0 ≤ w i)
    (hs : ∑ i : V,w i=1) (hr : rho w < 1/4) : 5 ≤ (support w).card := by
  have hsum : (∑ i∈support w,w i)=1 := by
    simpa only [pow_one,hs] using support_sum w hw 1 one_ne_zero
  have hsum₂ : (∑ i∈support w,w i^2)=rho w := support_sum w hw 2 (by decide)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (support w) (fun _ : V => (1:ℝ)) w
  simp only [one_mul,one_pow,hsum,Finset.sum_const,nsmul_eq_mul,mul_one,hsum₂] at hc
  by_contra! hbad
  have hbound : ((support w).card:ℝ) ≤ 4 := by exact_mod_cast (show (support w).card ≤ 4 by omega)
  have hr0 : 0 ≤ rho w := by unfold rho; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hprod := mul_le_mul_of_nonneg_right hbound hr0
  nlinarith only [hc,hr,hprod]

noncomputable def quarters (V : Type*) [Fintype V] : Set (V→ℝ) :=
  {w | (∀ i,0 ≤ w i) ∧ (∑ i : V,w i=1) ∧ rho w ≤ 1/4}

theorem compact_quarters : IsCompact (quarters V) := by
  let B : Set (V→ℝ) := Set.Icc (fun _=>0) (fun _=>1)
  have hB : IsCompact B := isCompact_Icc
  have hcoeff : IsClosed {w : V→ℝ | ∀ i,0 ≤ w i} := by
    have he : {w : V→ℝ | ∀ i,0 ≤ w i} = ⋂ i : V,{w | 0 ≤ w i} := by ext w; simp
    rw [he]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have hsum : IsClosed {w : V→ℝ | (∑ i : V,w i)=1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hr : IsClosed {w : V→ℝ | rho w ≤ 1/4} :=
    isClosed_le (by unfold rho; fun_prop) continuous_const
  apply hB.of_isClosed_subset (show IsClosed (quarters V) from hcoeff.inter (hsum.inter hr))
  intro w hw
  exact ⟨hw.1,simplex_coordinate_le_one w hw.1 hw.2.1⟩

theorem phi_continuous (Q : Finset (Finset V)) : Continuous (phi Q) := by
  unfold phi lag cubes tau rho
  fun_prop

theorem lag_eq_bits (Q : Finset (Finset V)) (S : Finset V) (v : V→ℝ)
    (hv : ∀ i∉S,v i=0) : lag Q v=lag (bits Q S) v := by
  unfold lag
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he h
  have hn : ¬e⊆S := fun hh => h (Finset.mem_filter.mpr ⟨he,hh⟩)
  have hx : ∃ i∈e,i∉S := by by_contra! hh; exact hn hh
  obtain ⟨i,hi,his⟩ := hx
  exact Finset.prod_eq_zero hi (hv i his)

theorem uniform_sum (S : Finset V) (hS : S.Nonempty) :
    (∑ i : V,if i∈S then (((S.card:ℝ)⁻¹)) else 0)=1 := by
  classical
  have hs : (S.card:ℝ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hS))
  rw [←Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul,hs]

theorem aff_eventually_quarters (w : V→ℝ) (hw : ∀ i,0 ≤ w i)
    (hs : ∑ i : V,w i=1) (hr : rho w < 1/4)
    (u : V→ℝ) (hu : ∑ i : V,u i=1) (hu0 : ∀ i∉support w,u i=0) :
    ∀ᶠ t in 𝓝 (0:ℝ), aff w u t∈quarters V := by
  have heq : ∀ t : ℝ,(∑ i : V,aff w u t i)=1 := by
    intro t
    simp only [aff,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hs,hu,sub_self,mul_zero,add_zero]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i,0 ≤ aff w u t i := by
    have hs' : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i∈(Finset.univ : Finset V),0 ≤ aff w u t i := by
      apply (Filter.eventually_all_finset _).2
      intro i hi
      by_cases h : i∈support w
      · have hpos : 0 < aff w u 0 i := by
          have h' := (Finset.mem_filter.mp h).2
          simpa [aff] using h'
        have hc : ContinuousAt (fun t => aff w u t i) (0:ℝ) := by unfold aff; fun_prop
        exact (hc.eventually_const_lt hpos).mono (fun _ ht => ht.le)
      · exact Filter.Eventually.of_forall (fun t => by simp [aff,support_zero w hw h,hu0 i h])
    simpa using hs'
  have hr' : rho (aff w u 0) < (1/4:ℝ) := by simpa [rho,aff] using hr
  have hContR : ContinuousAt (fun t=>rho (aff w u t)) (0:ℝ) := by unfold rho aff; fun_prop
  have hR := hContR.eventually_lt_const hr'
  filter_upwards [hn,hR] with t ht hr
  exact ⟨ht,heq t,hr.le⟩

theorem exists_bad_low_stationary (Q : Finset (Finset V))
    (hQ : ∀ e∈Q,e.card=3) (hSparse : sparse Q)
    (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1)
    (hr : rho w ≤ 1/4) (hphi : 0 ≤ phi Q w) :
    ∃ z : V→ℝ, (∀ i,0 ≤ z i) ∧ (∑ i : V,z i=1) ∧
      0 < rho z ∧ rho z < 1/4 ∧ 5 ≤ (support z).card ∧
      let S := support z
      let r := rho z
      let s := Real.sqrt (1-r)
      let A := (1-s)*(2-s)/2
      let B := (3*s-2)/4
      (S.card:ℝ)*A+2*B-(2/9:ℝ)*r ≤ linkSum (bits Q S) z := by
  classical
  obtain ⟨z,hz,hzmax⟩ := (compact_quarters (V:=V)).exists_isMaxOn
    ⟨w,hw,hs,hr⟩ (phi_continuous Q).continuousOn
  have hPz : 0 ≤ phi Q z := hphi.trans (hzmax (show w∈quarters V from ⟨hw,hs,hr⟩))
  obtain ⟨hz₀,hzs,hzR⟩ := hz
  obtain ⟨hL,hC⟩ := basic_sparse_moments Q hQ hSparse z hz₀ hzs
  obtain ⟨hrz,hrz',hC'⟩ := simplex_rho_bounds z hz₀ hzs
  have hrstrict : rho z < 1/4 := by
    by_contra! hh
    have hgap := intermediate_gap (rho z) hh (by linarith only [hzR])
    unfold phi at hPz
    linarith only [hgap,hL,hC',hPz]
  have hN := small_rho_large_support z hz₀ hzs hrstrict
  let S := support z
  let T := bits Q S
  let N : ℝ := S.card
  have hcard : 0 < S.card := by dsimp [S]; omega
  have hN0 : 0 < N := Nat.cast_pos.mpr hcard
  let u := fun i : V=>if i∈S then N⁻¹ else 0
  have hus : (∑ i : V,u i)=1 := uniform_sum S (Finset.card_pos.mp hcard)
  have hu0 : ∀ i∉S, u i=0 := fun i hi => if_neg hi
  have hzeq t : phi Q (aff z u t)=phi T (aff z u t) := by
    have hx : ∀ i∉S, aff z u t i=0 := by
      intro i hi
      simp [aff,hu0 i hi,support_zero z hz₀ hi]
    unfold phi
    rw [lag_eq_bits Q S _ hx]
  have hloc : IsLocalMax (fun t => phi T (aff z u t)) 0 := by
    have hAff0 : aff z u (0:ℝ)=z := by funext i; simp [aff]
    change ∀ᶠ t in 𝓝 (0:ℝ), phi T (aff z u t) ≤ phi T (aff z u 0)
    filter_upwards [aff_eventually_quarters z hz₀ hzs hrstrict u hus hu0] with t ht
    rw [←hzeq,←hzeq,hAff0]
    exact hzmax ht
  have hTC : ∀ e∈T,e.card=3 := fun e he => hQ e (Finset.mem_filter.mp he).1
  have huC : ∀ e∈T,∀ i∈e,u i=N⁻¹ := by
    intro e he i hi
    exact if_pos ((Finset.mem_filter.mp he).2 hi)
  have huZ : ∀ i,z i=0 ∨ u i=N⁻¹ := by
    intro i
    by_cases hi : i∈S
    · exact Or.inr (if_pos hi)
    · exact Or.inl (support_zero z hz₀ hi)
  have hPz' : 0 ≤ phi T z := by
    have h0 := hzeq (0:ℝ)
    have hAff0 : aff z u (0:ℝ)=z := by funext i; simp [aff]
    rw [hAff0] at h0
    exact hPz.trans_eq h0
  have hstat := directional_stationarity T hTC z u N hN0 huC huZ hzs hrz.le (by linarith only [hrstrict]) hloc
  refine ⟨z,hz₀,hzs,hrz,hrstrict,hN,?_⟩
  dsimp only
  dsimp only at hstat
  have hp := mul_nonneg hN0.le hPz'
  nlinarith only [hstat,hp]

end P837LocalSparse

end PMCombined6

/- Proof module: SparseForestVerified. -/
section PMCombined7

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def codegTwo (Q : Finset (Finset V)) : Prop :=
  ∀ p : P837Pair.VPair V, (Q.filter (fun e => p.val⊆e)).card ≤ 2

def overlapGraph (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3) : SimpleGraph ↥Q where
  Adj e f := (e.val∩f.val).card=2
  symm := ⟨fun e f h => by simpa only [Finset.inter_comm f.val e.val] using h⟩
  loopless := ⟨fun e h => by rw [Finset.inter_self,hQ e e.property] at h; omega⟩

def span {Q : Finset (Finset V)} {G : SimpleGraph ↥Q}
    {e f : ↥Q} (p : G.Walk e f) : Finset V :=
  p.support.toFinset.biUnion Subtype.val

theorem subset_span {Q : Finset (Finset V)} {G : SimpleGraph ↥Q}
    {e f g : ↥Q} (p : G.Walk e f) (h : g∈p.support) : g.val⊆span p := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr h,hv⟩

theorem span_card_walk (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    {e f : ↥Q} (p : (overlapGraph Q hQ).Walk e f) :
    (span p).card ≤ p.length+3 := by
  induction p with
  | @nil a =>
    simpa [span] using (hQ a.val a.property).le
  | @cons a b c h p ih =>
    have hh : (a.val∩b.val).card=2 := h
    have hb : b.val⊆span p := subset_span p p.start_mem_support
    have hsub : a.val∩b.val ⊆ a.val∩span p :=
      Finset.inter_subset_inter (fun _ h => h) hb
    have hc := Finset.card_le_card hsub
    have hsum := Finset.card_union_add_card_inter a.val (span p)
    have ha := hQ _ a.property
    change (span (SimpleGraph.Walk.cons h p)).card ≤ p.length+1+3
    have he : span (SimpleGraph.Walk.cons h p) = a.val∪span p := by
      simp [span,SimpleGraph.Walk.support_cons]
    rw [he]
    omega

theorem no_equal_inter (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (hC : codegTwo Q) {a b c : ↥Q} (hab : (overlapGraph Q hQ).Adj a b)
    (hac : (overlapGraph Q hQ).Adj a c) (hbc : b≠c) :
    a.val∩b.val ≠ a.val∩c.val := by
  intro he
  have hab₂ : (a.val∩b.val).card=2 := hab
  let p : P837Pair.VPair V := ⟨a.val∩b.val,hab₂⟩
  let D : Finset (Finset V) := {a.val,b.val,c.val}
  have hneAB : a.val≠b.val := by
    intro hh
    rw [hh,Finset.inter_self,hQ b b.property] at hab₂
    omega
  have hneAC : a.val≠c.val := by
    intro hh
    have hac₂ : (a.val∩c.val).card=2 := hac
    rw [hh,Finset.inter_self,hQ c c.property] at hac₂
    omega
  have hneBC : b.val≠c.val := fun hh => hbc (Subtype.ext hh)
  have hD : D.card=3 := by simp [D,Finset.card_insert_of_notMem,hneAB,hneAC,hneBC]
  have hsub : D⊆Q.filter (fun e => p.val⊆e) := by
    intro e he'
    have hcases : e=a.val ∨ e=b.val ∨ e=c.val := by simpa [D] using he'
    rcases hcases with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨a.property,Finset.inter_subset_left⟩
    · exact Finset.mem_filter.mpr ⟨b.property,Finset.inter_subset_right⟩
    · exact Finset.mem_filter.mpr ⟨c.property,by change a.val∩b.val⊆c.val; rw [he]; exact Finset.inter_subset_right⟩
  have hh := (Finset.card_le_card hsub).trans (hC p)
  omega

theorem union_two_distinct_pairs {a U P R : Finset V}
    (ha : a.card=3) (hP : P.card=2) (hR : R.card=2) (hne : P≠R)
    (hPa : P⊆a) (hRa : R⊆a) (hPU : P⊆U) (hRU : R⊆U) : a⊆U := by
  have hx : P ≠ P∪R := by
    intro hh
    have hsub : R⊆P := by rw [hh]; exact Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hP,hR])).symm
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(Finset.subset_union_left : P⊆P∪R),hx⟩)
  have hEq : P∪R=a := Finset.eq_of_subset_of_card_le (Finset.union_subset hPa hRa) (by omega)
  rw [←hEq]
  exact Finset.union_subset hPU hRU

theorem overlap_acyclic (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (hS : sparse Q) (hC : codegTwo Q) : (overlapGraph Q hQ).IsAcyclic := by
  let G := overlapGraph Q hQ
  intro a path hc
  let tail := path.tail
  let p := tail.dropLast
  let U := span p
  have hl : 3 ≤ path.length :=
    (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).2
  have htL : tail.length=path.length-1 := SimpleGraph.Walk.length_tail _
  have htN : ¬ tail.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hpL : p.length+1=tail.length := SimpleGraph.Walk.length_dropLast_add_one htN
  have hpN : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hpPath : p.IsPath := hc.isPath_tail.dropLast
  have hne : path.snd≠tail.penultimate := fun hh => hpN (hpPath.nil_iff_eq.mpr hh)
  have hb : path.snd.val⊆U := subset_span p p.start_mem_support
  have hz : tail.penultimate.val⊆U := subset_span p p.end_mem_support
  have hAb : G.Adj a path.snd := path.adj_snd hc.not_nil
  have hAz : G.Adj a tail.penultimate := (tail.adj_penultimate htN).symm
  have haU : a.val⊆U := union_two_distinct_pairs (hQ a.val a.property) hAb hAz
    (no_equal_inter Q hQ hC hAb hAz hne) Finset.inter_subset_left
    Finset.inter_subset_left (Finset.inter_subset_right.trans hb) (Finset.inter_subset_right.trans hz)
  have hU₂ : 2 ≤ U.card := by
    have hB := Finset.card_le_card hb
    rw [hQ _ path.snd.property] at hB
    omega
  let L := path.support.tail
  have hLeq : L=p.support++[a] := by
    exact (path.support_tail_of_not_nil hc.not_nil).symm.trans (tail.support_dropLast_concat htN).symm
  have hLen : L.length=path.length := by simp [L,SimpleGraph.Walk.length_support]
  have hNodup : L.Nodup := hc.support_nodup
  have hLcard : L.toFinset.card=path.length := by
    rw [List.toFinset_card_of_nodup hNodup,hLen]
  have hsub : L.toFinset.image (fun x : ↥Q=>x.val) ⊆ bits Q U := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have hv' := List.mem_toFinset.mp hv
    rw [hLeq,List.mem_append,List.mem_singleton] at hv'
    refine Finset.mem_filter.mpr ⟨v.property,?_⟩
    rcases hv' with hv'|rfl
    · exact subset_span p hv'
    · exact haU
  have hCcard : (L.toFinset.image (fun x : ↥Q=>x.val)).card=path.length := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,hLcard]
  have hbound := (Finset.card_le_card hsub).trans (hS U hU₂)
  rw [hCcard] at hbound
  have huCard : U.card ≤ p.length+3 := span_card_walk Q hQ p
  omega

end P837LocalSparse

end PMCombined7

/- Proof module: SparsePairSumsVerified. -/
section PMCombined8

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairWeight (p : P837Pair.VPair V) (w : V→ℝ) : ℝ :=
  ∏ i ∈ p.val,w i

theorem link_per_edge (e : Finset V) (hE : e.card=3) (w : V→ℝ) :
    (∑ i ∈ e,∏ j∈e.erase i,w j) = ∑ p ∈ P837Pair.pairEdge e,pairWeight p w := by
  classical
  let f (i : V) (hi : i ∈ e) : P837Pair.VPair V :=
    ⟨e.erase i, by rw [Finset.card_erase_of_mem hi,hE]⟩
  apply Finset.sum_bij f
  · intro i hi
    exact (P837Pair.mem_pairEdge _ _).mpr (Finset.erase_subset _ _)
  · intro i hi j hj he
    have hval : e.erase i=e.erase j := congrArg Subtype.val he
    by_contra hne
    have hm : j∈e.erase i := Finset.mem_erase.mpr ⟨(fun hh => hne hh.symm),hj⟩
    rw [hval] at hm
    exact Finset.notMem_erase _ _ hm
  · intro p hp
    have hsub := (P837Pair.mem_pairEdge _ _).mp hp
    have hpos : 0 < (e \ p.val).card := by
      rw [Finset.card_sdiff_of_subset hsub,hE,p.property]
      decide
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨hie,hip⟩ := Finset.mem_sdiff.mp hi
    refine ⟨i,hie,Subtype.ext ?_⟩
    have hh : p.val⊆e.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hip (h ▸ hj),hsub hj⟩
    exact (Finset.eq_of_subset_of_card_le hh
      (by rw [Finset.card_erase_of_mem hie,hE,p.property])).symm
  · intro i hi
    rfl

theorem link_as_pair_sum (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3) (w : V→ℝ) :
    linkSum Q w = ∑ p : P837Pair.VPair V, (P837Pair.pairDegree Q p:ℝ)*pairWeight p w := by
  classical
  unfold linkSum
  have hper (e : Finset V) (he : e∈Q) :
      (∑ i ∈ e,∏ j∈e.erase i,w j) =
        ∑ p : P837Pair.VPair V, if p.val⊆e then pairWeight p w else 0 := by
    rw [link_per_edge e (hQ e he) w,←Finset.sum_filter]
    congr 1
    ext p
    simp [P837Pair.mem_pairEdge]
  calc
    _ = ∑ e∈Q,∑ p : P837Pair.VPair V, if p.val⊆e then pairWeight p w else 0 :=
      Finset.sum_congr rfl hper
    _ = ∑ p : P837Pair.VPair V, ∑ e∈Q, if p.val⊆e then pairWeight p w else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [←Finset.sum_filter]
      simp [P837Pair.pairDegree,Finset.sum_const,nsmul_eq_mul]

theorem sum_codegrees (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3) :
    (∑ p : P837Pair.VPair V, P837Pair.pairDegree Q p) = 3*Q.card := by
  classical
  have hh := link_as_pair_sum Q hQ (fun _ => (1:ℝ))
  have hq (e : Finset V) (he : e∈Q) :
      (∑ i∈e, ∏ j∈e.erase i,(1:ℝ)) = (3:ℝ) := by simp [hQ e he]
  unfold linkSum pairWeight at hh
  rw [Finset.sum_congr rfl hq] at hh
  simp only [Finset.prod_const_one,mul_one,Finset.sum_const,nsmul_eq_mul] at hh
  have hh' : (∑ p : P837Pair.VPair V,(P837Pair.pairDegree Q p:ℝ)) = 3*(Q.card:ℝ) := by
    rw [←hh,mul_comm]
  exact_mod_cast hh'

theorem paired_square_list (S : Finset V) (a : V→ℝ) :
    2*(∑ p ∈ S.powersetCard 2,∏ i∈p,a i) =
      (∑ i∈S,a i)^2 - ∑ i∈S,(a i)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset V).card < 2)]
    simp
  | insert x S hx ih =>
    have hdis : Disjoint (S.powersetCard 2) ((S.powersetCard 1).image (insert x)) := by
      apply Finset.disjoint_left.mpr
      intro p hp hpi
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hpi
      exact hx ((Finset.mem_powersetCard.mp hp).1 (Finset.mem_insert_self _ _))
    have hinj : Set.InjOn (insert x) (↑(S.powersetCard 1):Set (Finset V)) := by
      intro p hp q hq he
      have hp' : x∉p := fun h=>hx ((Finset.mem_powersetCard.mp hp).1 h)
      have hq' : x∉q := fun h=>hx ((Finset.mem_powersetCard.mp hq).1 h)
      have hh := congrArg (fun r : Finset V=>r.erase x) he
      simpa [Finset.erase_insert,hp',hq'] using hh
    have hterm : (∑ p ∈ (S.powersetCard 1).image (insert x), ∏ i∈p,a i) =
        a x*(∑ i∈S,a i) := by
      rw [Finset.sum_image hinj,Finset.powersetCard_one,Finset.sum_map,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      change (∏ j∈insert x {i},a j) = a x*a i
      rw [Finset.prod_insert (by simpa only [Finset.mem_singleton] using (fun h : x=i=>hx (h ▸ hi)))]
      simp
    rw [show (2:ℕ)=1+1 by decide,Finset.powersetCard_succ_insert hx,Finset.sum_union hdis,hterm,
      Finset.sum_insert hx,Finset.sum_insert hx]
    norm_num only [Nat.reduceAdd] at *
    nlinarith only [ih]

theorem pair_square_sum (w : V→ℝ) :
    2*(∑ p : P837Pair.VPair V,(pairWeight p w)^2) = (rho w)^2-(∑ i : V,w i^4) := by
  classical
  let f : P837Pair.VPair V ↪ Finset V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Finset.univ : Finset (P837Pair.VPair V)).map f =
      (Finset.univ : Finset V).powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,q.property⟩
    · intro hp
      exact Finset.mem_map.mpr ⟨⟨p,(Finset.mem_powersetCard.mp hp).2⟩,Finset.mem_univ _,rfl⟩
  have hh := paired_square_list (Finset.univ : Finset V) (fun i => (w i)^2)
  rw [←he,Finset.sum_map] at hh
  simp only [Finset.prod_pow] at hh
  have hh' : ∀ i : V, (w i^2)^2 = w i^4 := fun i => by ring
  simpa only [f,Function.Embedding.coeFn_mk,pairWeight,rho,hh'] using hh

theorem fourth_moment_lower (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) :
    (rho w)^3 ≤ ∑ i : V,w i^4 := by
  have hh := (convexOn_pow (𝕜:=ℝ) 3).map_sum_le
    (t := (Finset.univ : Finset V)) (w := w) (p := w)
    (fun i _=>hw i) hs (fun i _=>show w i∈Set.Ici 0 from hw i)
  simp only [smul_eq_mul] at hh
  unfold rho
  have h1 : (∑ i : V,w i*w i) = ∑ i : V,w i^2 :=
    Finset.sum_congr rfl (fun i _=>by ring)
  have h2 : (∑ i : V,w i*w i^3) = ∑ i : V,w i^4 :=
    Finset.sum_congr rfl (fun i _=>by ring)
  rwa [h1,h2] at hh

end P837LocalSparse

end PMCombined8

/- Proof module: SparseCodegSquaresVerified. -/
section PMCombined9

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def doublePairs (Q : Finset (Finset V)) : Finset (P837Pair.VPair V) :=
  Finset.univ.filter (fun p => P837Pair.pairDegree Q p=2)

theorem double_pair_witness (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (p : P837Pair.VPair V) (hp : p∈doublePairs Q) :
    ∃ e f : ↥Q,e≠f ∧ p.val=e.val∩f.val := by
  have hd : (Q.filter (fun e => p.val⊆e)).card=2 := (Finset.mem_filter.mp hp).2
  obtain ⟨e,f,hef,heq⟩ := Finset.card_eq_two.mp hd
  have he : e∈Q.filter (fun e => p.val⊆e) := by rw [heq]; simp
  have hf : f∈Q.filter (fun e => p.val⊆e) := by rw [heq]; simp
  obtain ⟨heQ,hep⟩ := Finset.mem_filter.mp he
  obtain ⟨hfQ,hfp⟩ := Finset.mem_filter.mp hf
  refine ⟨⟨e,heQ⟩,⟨f,hfQ⟩,fun h=>hef (congrArg Subtype.val h),?_⟩
  change p.val = e∩f
  have hI : e∩f ≠ e := by
    intro hh
    have hh' : e⊆f := by rw [←hh]; exact Finset.inter_subset_right
    exact hef (Finset.eq_of_subset_of_card_le hh' (by rw [hQ e heQ,hQ f hfQ]))
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(Finset.inter_subset_left : e∩f⊆e),hI⟩)
  have he3 := hQ e heQ
  have hp2 := p.property
  exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hep hfp) (by omega)

theorem double_pairs_bound (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (hS : sparse Q) (hC : codegTwo Q) (hNE : Q.Nonempty) :
    (doublePairs Q).card+1 ≤ Q.card := by
  classical
  let G := overlapGraph Q hQ
  let D := doublePairs Q
  let a (p : ↥D) : ↥Q := Classical.choose (double_pair_witness Q hQ p.val p.property)
  let b (p : ↥D) : ↥Q :=
    Classical.choose (Classical.choose_spec (double_pair_witness Q hQ p.val p.property))
  have he (p : ↥D) : p.val.val=(a p).val∩(b p).val :=
    (Classical.choose_spec (Classical.choose_spec (double_pair_witness Q hQ p.val p.property))).2
  let f (p : ↥D) : ↥G.edgeSet :=
    ⟨s(a p,b p), G.mem_edgeSet.mpr (show ((a p).val∩(b p).val).card=2 from
      by rw [←he p]; exact p.val.property)⟩
  have hinj : Function.Injective f := by
    intro p q h
    have hh : s(a p,b p)=s(a q,b q) := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    rw [he p,he q]
    rcases Sym2.eq_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩
    · rw [ha,hb]
    · rw [ha,hb,Finset.inter_comm]
  have hcard := Nat.card_le_card_of_injective f hinj
  have hD : Nat.card ↥D = D.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hD] at hcard
  letI : Nonempty ↥Q := ⟨⟨hNE.choose,hNE.choose_spec⟩⟩
  have hforest : G.IsAcyclic := overlap_acyclic Q hQ hS hC
  have hforest' := hforest.ncard_edgeSet_add_one_le_card
  have hQcard : Nat.card ↥Q = Q.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  change Nat.card ↥G.edgeSet + 1 ≤ Nat.card ↥Q at hforest'
  rw [hQcard] at hforest'
  exact (Nat.add_le_add_right hcard 1).trans hforest'

theorem sum_codegree_squares (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (hC : codegTwo Q) :
    (∑ p : P837Pair.VPair V,(P837Pair.pairDegree Q p)^2) =
      3*Q.card+2*(doublePairs Q).card := by
  classical
  have hp (p : P837Pair.VPair V) : (P837Pair.pairDegree Q p)^2 =
      P837Pair.pairDegree Q p + if P837Pair.pairDegree Q p=2 then 2 else 0 := by
    have hb : P837Pair.pairDegree Q p ≤ 2 := hC p
    interval_cases hh : P837Pair.pairDegree Q p <;> norm_num [hh]
  rw [Finset.sum_congr rfl (fun p _ => hp p),Finset.sum_add_distrib,sum_codegrees Q hQ,←Finset.sum_filter]
  simp [doublePairs,nsmul_eq_mul,mul_comm,add_comm,add_left_comm]

theorem link_weight_upper (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (hS : sparse Q) (hC : codegTwo Q) (N : ℕ) (hN : 5 ≤ N) (hM : Q.card ≤ N-2)
    (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1) :
    linkSum Q w ≤ rho w*Real.sqrt (1-rho w)*Real.sqrt ((5*(N:ℝ)-12)/2) := by
  classical
  obtain ⟨hr0,hr1,_⟩ := simplex_rho_bounds w hw hs
  have hNR : (5:ℝ) ≤ N := by exact_mod_cast hN
  have hcoeff : 0 ≤ 5*(N:ℝ)-12 := by linarith only [hNR]
  have hc : (∑ p : P837Pair.VPair V,(P837Pair.pairDegree Q p:ℝ)^2) ≤ 5*(N:ℝ)-12 := by
    by_cases hne : Q.Nonempty
    · have hd := double_pairs_bound Q hQ hS hC hne
      have hnat := sum_codegree_squares Q hQ hC
      have hb : (∑ p : P837Pair.VPair V,(P837Pair.pairDegree Q p)^2) +12 ≤ 5*N := by omega
      have he : (∑ p : P837Pair.VPair V,(P837Pair.pairDegree Q p:ℝ)^2)+12 ≤ 5*(N:ℝ) := by exact_mod_cast hb
      linarith only [he]
    · have he : Q=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [he,P837Pair.pairDegree] using hcoeff
  have hCauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (P837Pair.VPair V))
    (fun p => (P837Pair.pairDegree Q p:ℝ)) (fun p => pairWeight p w)
  rw [←link_as_pair_sum Q hQ w] at hCauchy
  have hp := pair_square_sum w
  have hfourth := fourth_moment_lower w hw hs
  have hpos : 0 ≤ (∑p : P837Pair.VPair V,(pairWeight p w)^2) :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hkey : (linkSum Q w)^2 ≤ (5*(N:ℝ)-12)*((rho w)^2-(rho w)^3)/2 := by
    calc
      _ ≤ _ := hCauchy
      _ ≤ (5*(N:ℝ)-12)*(∑p : P837Pair.VPair V,(pairWeight p w)^2) :=
        mul_le_mul_of_nonneg_right hc hpos
      _ = (5*(N:ℝ)-12)*((rho w)^2-(∑ i : V,w i^4))/2 := by nlinarith only [congrArg (fun q => (5*(N:ℝ)-12)*q) hp]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfourth _) hcoeff
  have hR : (rho w*Real.sqrt (1-rho w)*Real.sqrt ((5*(N:ℝ)-12)/2))^2 =
      (5*(N:ℝ)-12)*((rho w)^2-(rho w)^3)/2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hr1),Real.sq_sqrt (by linarith only [hcoeff])]
    ring
  have hL0 : 0 ≤ linkSum Q w := by
    unfold linkSum
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun i _ => hw i)))
  have hR0 : 0 ≤ rho w*Real.sqrt (1-rho w)*Real.sqrt ((5*(N:ℝ)-12)/2) := by positivity
  exact (sq_le_sq₀ hL0 hR0).1 (hkey.trans_eq hR.symm)

end P837LocalSparse

end PMCombined9

/- Proof module: LocalSparseConeVerified. -/
section PMCombined10

namespace P837LocalSparse
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem restrict_rank (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (S : Finset V) : ∀ e∈bits Q S,e.card=3 := by
  intro e he
  exact hQ e (Finset.mem_filter.mp he).1

theorem restrict_sparse (Q : Finset (Finset V)) (hS : sparse Q) (S : Finset V) :
    sparse (bits Q S) := by
  intro A hA
  have hsub : bits (bits Q S) A ⊆ bits Q A := by
    intro e he
    obtain ⟨he,heA⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,heA⟩
  exact (Finset.card_le_card hsub).trans (hS A hA)

theorem restrict_codeg (Q : Finset (Finset V)) (hC : codegTwo Q) (S : Finset V) :
    codegTwo (bits Q S) := by
  intro p
  have hsub : ((bits Q S).filter (fun e => p.val⊆e)) ⊆ Q.filter (fun e => p.val⊆e) := by
    intro e he
    obtain ⟨he,heP⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,heP⟩
  exact (Finset.card_le_card hsub).trans (hC p)

theorem sparse_normalized_cone_bound (Q : Finset (Finset V))
    (hQ : ∀ e∈Q,e.card=3) (hS : sparse Q) (hC : codegTwo Q)
    (w : V→ℝ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i : V,w i=1)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    ell b (rho w) (lag Q w) (cubes w) ≤ 4/9 := by
  obtain ⟨hr₀,hr₁,hcub⟩ := simplex_rho_bounds w hw hs
  obtain ⟨hlag,h24⟩ := basic_sparse_moments Q hQ hS w hw hs
  have hc := simplex_cubes_le_one w hw hs
  apply normalized_cone_bound b (rho w) (lag Q w) (cubes w) hb₀ hb₁ hr₀.le hr₁ hc h24 hlag hcub
  intro hlow
  by_contra! hbad
  have hp : 0 ≤ phi Q w := by unfold phi; linarith only [hbad]
  obtain ⟨z,hz,hzS,hR₀,hR₁,hN,hD⟩ :=
    exists_bad_low_stationary Q hQ hS w hw hs hlow.le hp
  let S := support z
  let N := S.card
  let T := bits Q S
  have hN' : (5:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hM : T.card ≤ N-2 := hS S (by dsimp [S]; omega)
  have hU := link_weight_upper T (restrict_rank Q hQ S) (restrict_sparse Q hS S)
    (restrict_codeg Q hC S) N hN hM z hz hzS
  exact low_multipliers_impossible (N:ℝ) (rho z) (Real.sqrt (1-rho z))
    (linkSum T z) hN' hR₀ hR₁.le (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by linarith only [hR₁])) hD hU

noncomputable def coneValue (Q : Finset (Finset V)) (β : V→ℝ) (a : ℝ) (y : V→ℝ) : ℝ :=
  3*a*((∑ i : V,y i)^2 - ∑ i : V,y i^2) + 6*lag Q y + ∑ i : V,β i*y i^3

theorem lag_scale (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (b : ℝ) (w : V→ℝ) :
    lag Q (fun i=>b*w i)=b^3*lag Q w := by
  unfold lag
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.prod_mul_distrib,Finset.prod_const,hQ e he]

theorem cone_scale (Q : Finset (Finset V)) (hQ : ∀ e∈Q,e.card=3)
    (w : V→ℝ) (hs : ∑ i : V,w i=1) (b : ℝ) :
    coneValue Q (fun _=>(4/9:ℝ)) (1-b) (fun i=>b*w i) =
       ell b (rho w) (lag Q w) (cubes w) := by
  have hmass : (∑ i : V,b*w i)=b := by rw [←Finset.mul_sum,hs,mul_one]
  have hr : (∑ i : V,(b*w i)^2)=b^2*rho w := by
    unfold rho
    rw [Finset.mul_sum]
    simp [mul_pow]
  have hc : (∑ i : V,(4/9:ℝ)*(b*w i)^3) = (4/9:ℝ)*b^3*cubes w := by
    unfold cubes
    rw [Finset.mul_sum]
    simp [mul_pow,mul_assoc]
  rw [coneValue,hmass,hr,lag_scale Q hQ,hc]
  unfold ell
  ring

theorem sparse_cone_bound (Q : Finset (Finset V))
    (hQ : ∀ e∈Q,e.card=3) (hS : sparse Q) (hC : codegTwo Q)
    (β : V→ℝ) (M a : ℝ) (y : V→ℝ)
    (hM : 4/9 ≤ M) (hβ : ∀ i,β i ≤ M)
    (ha : 0 ≤ a) (hy : ∀ i,0 ≤ y i) (hmass : a+∑ i : V,y i=1) :
    coneValue Q β a y ≤ M := by
  classical
  let b := ∑ i : V,y i
  have hb₀ : 0 ≤ b := Finset.sum_nonneg (fun i _=>hy i)
  have hb₁ : b ≤ 1 := by change a+b=1 at hmass; linarith only [ha,hmass]
  have hcap (i : V) : y i ≤ b :=
    Finset.single_le_sum (fun j _=>hy j) (Finset.mem_univ i)
  by_cases hb : b=0
  · have hz (i : V) : y i=0 := le_antisymm ((hcap i).trans hb.le) (hy i)
    have hzero : lag Q y=0 := by
      have he : y=(fun i=>0*y i) := by funext i; simp [hz]
      calc
        lag Q y = lag Q (fun i=>0*y i) := congrArg (lag Q) he
        _ = 0 := by rw [lag_scale Q hQ (0:ℝ) y]; norm_num
    unfold coneValue
    simpa [hz,hzero] using (show 0 ≤ M by linarith only [hM])
  · have hb' := lt_of_le_of_ne hb₀ (Ne.symm hb)
    let w := fun i=>y i/b
    have hw : ∀ i,0 ≤ w i := fun i=>div_nonneg (hy i) hb₀
    have hs : (∑ i : V,w i)=1 := by
      dsimp [w]
      rw [←Finset.sum_div]
      exact div_self hb
    have ha' : a=1-b := by change a+b=1 at hmass; linarith only [hmass]
    have hyw : y=(fun i=>b*w i) := by
      funext i
      dsimp [w]
      field_simp [hb]
    have hUniform : coneValue Q (fun _=>(4/9:ℝ)) a y ≤ 4/9 := by
      rw [ha',hyw,cone_scale Q hQ w hs]
      exact sparse_normalized_cone_bound Q hQ hS hC w hw hs b hb₀ hb₁
    have hYcube : (∑ i : V,y i^3) ≤ 1 :=
      (Finset.sum_le_sum (fun i _=>pow_le_of_le_one (hy i) ((hcap i).trans hb₁) (by decide : (3:ℕ)≠0))).trans hb₁
    have hComp : (∑ i : V,β i*y i^3) ≤
        (∑ i : V,(4/9:ℝ)*y i^3)+(M-4/9)*(∑ i : V,y i^3) := by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_right (hβ i) (pow_nonneg (hy i) 3)
      nlinarith only [h]
    have hCost := mul_le_mul_of_nonneg_left hYcube (sub_nonneg.mpr hM)
    unfold coneValue at hUniform ⊢
    nlinarith only [hUniform,hComp,hCost]

end P837LocalSparse

end PMCombined10

/- Proof module: ConeStationaryV2. -/
section PMCombined11

namespace P837SparseCone
open Filter Finset
open scoped BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def coneMass (y : V→ℝ) : ℝ := (∑ i, y i)^2 - ∑ i, (y i)^2

noncomputable def bottom (T : Finset (Finset V)) (q y : V→ℝ) : ℝ :=
  6 * (∑ e ∈ T, ∏ i ∈ e, y i) + ∑ i, q i * (y i)^3

noncomputable def objective (T : Finset (Finset V)) (q : V→ℝ) (a : ℝ) (y : V→ℝ) : ℝ :=
  3*a*coneMass y + bottom T q y

def Feasible (a : ℝ) (y : V→ℝ) : Prop := 0 ≤ a ∧ (∀ i, 0 ≤ y i) ∧ a+(∑ i,y i)=1

lemma cubic_local_max_linear_zero (P A B C : ℝ)
    (hm : IsLocalMax (fun t : ℝ => P + A*t + B*t^2 + C*t^3) 0) : A=0 := by
  have h₁ : HasDerivAt (fun t : ℝ => A*t) A 0 := hasDerivAt_const_mul A
  have h₂ := (hasDerivAt_pow 2 (0:ℝ)).const_mul B
  have h₃ := (hasDerivAt_pow 3 (0:ℝ)).const_mul C
  have h := (((hasDerivAt_const (0:ℝ) P).fun_add h₁).fun_add h₂).fun_add h₃
  have hd : HasDerivAt (fun t : ℝ => P + A*t + B*t^2 + C*t^3) A 0 := by
    simpa using h
  exact hm.hasDerivAt_eq_zero hd

lemma ray_mass (y : V→ℝ) (t : ℝ) :
    coneMass (fun i => t*y i) = t^2*coneMass y := by
  unfold coneMass
  simp only [mul_pow,← Finset.mul_sum]
  ring

lemma ray_bottom (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3) (q y : V→ℝ) (t : ℝ) :
    bottom T q (fun i => t*y i) = t^3*bottom T q y := by
  have he : (∑ e∈T, ∏ i∈e, (t*y i)) = ∑ e∈T, t^3*(∏ i∈e,y i) := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.prod_mul_distrib,Finset.prod_const,hT e he]
  have hf : (∑ i,q i*(t*y i)^3) = t^3*(∑ i,q i*(y i)^3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold bottom
  rw [he,← Finset.mul_sum,hf]
  ring

theorem apex_equation (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3) (q y : V→ℝ) (a : ℝ)
    (hy : Feasible a y) (ha : 0 < a)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y' ≤ objective T q a y) :
    objective T q a y = coneMass y := by
  let b := ∑ i,y i
  let C := coneMass y
  let X := bottom T q y
  have hab : a+b=1 := hy.2.2
  let f := fun t : ℝ => (3*a*C+X) + (3*(2*a-b)*C+3*X)*t +
      (3*(a-2*b)*C+3*X)*t^2 + (X-3*b*C)*t^3
  have hid (t : ℝ) : objective T q (a-t*b) (fun i => (1+t)*y i) = f t := by
    unfold objective f
    rw [ray_mass y,ray_bottom T hT q y]
    change 3*(a-t*b)*((1+t)^2*C)+(1+t)^3*X = _
    ring
  have hcont : Continuous (fun t : ℝ => a-t*b) := by fun_prop
  have hV1 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < a-t*b :=
    hcont.continuousAt.eventually_const_lt (by simpa using ha)
  have hV2 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (1:ℝ)+t := by
    have hc : Continuous (fun t : ℝ => 1+t) := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by norm_num)
  have hm : IsLocalMax f 0 := by
    filter_upwards [hV1,hV2] with t htA htB
    have hFeas : Feasible (a-t*b) (fun i => (1+t)*y i) := by
      refine ⟨htA.le,fun i => mul_nonneg htB.le (hy.2.1 i),?_⟩
      rw [← Finset.mul_sum]
      change a-t*b+(1+t)*b=1
      linarith only [hab]
    have h := hmax _ _ hFeas
    rw [hid] at h
    have h0 : f 0 = objective T q a y := by simp [f,objective,C,X]
    simpa only [h0] using h
  have hh : 3*(2*a-b)*C+3*X=0 := cubic_local_max_linear_zero _ _ _ _ hm
  change 3*a*C+X=C
  nlinarith only [hh,congrArg (fun v : ℝ => v*C) hab]

end P837SparseCone

end PMCombined11

/- Proof module: Weighted. -/
section PMCombined12

namespace P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def linkThird (T : Finset (Finset V)) (p : VPair V) : Finset V :=
  Finset.univ.filter fun i => i ∉ p.val ∧ insert i p.val ∈ T

theorem card_linkThird (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (p : VPair V) : (linkThird T p).card = pairDegree T p := by
  classical
  unfold pairDegree
  have he : (linkThird T p).image (fun i => insert i p.val) =
      T.filter (fun t => p.val ⊆ t) := by
    ext t
    simp only [Finset.mem_image, linkThird, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi, hT⟩, rfl⟩
      exact ⟨hT, Finset.subset_insert _ _⟩
    · intro ht
      obtain ⟨i, hiT, hip⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show p.val.card < t.card by rw [p.property,hT t ht.1]; decide)
      have hsub : insert i p.val ⊆ t := Finset.insert_subset hiT ht.2
      have heq : insert i p.val = t := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hip, p.property, hT t ht.1])
      exact ⟨i, ⟨hip, heq ▸ ht.1⟩, heq⟩
  rw [← he]
  symm
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have hjp := (Finset.mem_filter.mp hj).2.1
  change insert i p.val = insert j p.val at hij
  have hm : i ∈ insert j p.val := hij ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_insert.mp hm).resolve_right (fun h => ((Finset.mem_filter.mp hi).2.1) h)

def linkWeight (T : Finset (Finset V)) (z : V → ℝ) (i : V) : ℝ :=
  ∑ p : VPair V, if i ∈ linkThird T p then ∏ j ∈ p.val, z j else 0

theorem sum_linkWeight (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (z : V → ℝ) :
    (∑ i, linkWeight T z i) = ∑ p : VPair V, (pairDegree T p : ℝ) * ∏ j ∈ p.val, z j := by
  classical
  simp only [linkWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter]
  simp [linkThird, ← card_linkThird T hT p, linkThird]

theorem sum_pairDegree (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3) :
    (∑ p : VPair V, pairDegree T p) = 3*T.card := by
  classical
  simp only [pairDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ t ∈ T, (pairEdge t).card := by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [Finset.card_eq_sum_ones]
      have hf : (Finset.univ.filter fun p : VPair V => p.val ⊆ t) = pairEdge t := by
        ext p
        simp [mem_pairEdge]
      rw [← hf, Finset.sum_filter]
    _ = ∑ _t ∈ T, 3 := Finset.sum_congr rfl (fun t ht => by rw [card_pairEdge, hT t ht]; decide)
    _ = _ := by simp [mul_comm]

theorem sum_pairDegree_sq (T : Finset (Finset V)) (hT : ∀ t ∈ T, t.card = 3)
    (hD : ∀ p, pairDegree T p ≤ 2) :
    (∑ p : VPair V, (pairDegree T p)^2) ≤ 6*T.card := by
  calc
    _ ≤ ∑ p : VPair V, 2*pairDegree T p :=
      Finset.sum_le_sum fun p _ => by
        rw [pow_two, mul_comm 2]
        exact Nat.mul_le_mul_left _ (hD p)
    _ = _ := by rw [← Finset.mul_sum, sum_pairDegree T hT]; omega

end P837Pair

end PMCombined12

/- Proof module: DerivativeBridge. -/
section PMCombined13

namespace P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem erase_product_eq_linkWeight (T : Finset (Finset V))
    (hT : ∀ t ∈ T, t.card = 3) (z : V → ℝ) (i : V) :
    (∑ e ∈ T.filter (fun e => i ∈ e), ∏ j ∈ e.erase i, z j) = linkWeight T z i := by
  classical
  rw [linkWeight, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (p : VPair V) _ => insert i p.val)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2.2,
      Finset.mem_insert_self _ _⟩
  · intro p hp q hq he
    have hpi := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2.1
    have hqi := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2.1
    have h := congrArg (Finset.erase · i) he
    exact Subtype.ext (by simpa [Finset.erase_insert, hpi, hqi] using h)
  · intro t ht
    obtain ⟨htT, hit⟩ := Finset.mem_filter.mp ht
    let q : VPair V := ⟨t.erase i, by rw [Finset.card_erase_of_mem hit, hT t htT]⟩
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · change i ∉ t.erase i ∧ insert i (t.erase i) ∈ T
      exact ⟨Finset.notMem_erase _ _, by simpa [Finset.insert_erase hit] using htT⟩
    · exact Finset.insert_erase hit
  · intro p hp
    have hpi := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2.1
    rw [Finset.erase_insert hpi]

end P837Pair
end PMCombined13

/- Proof module: ConeBottomStationaryV2. -/
section PMCombined14

namespace P837SparseCone
open Filter Finset
open scoped BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def kick (y : V→ℝ) (i : V) (t : ℝ) (j : V) : ℝ :=
  y j + if j=i then t else 0

@[local simp] lemma kick_self (y : V→ℝ) (i : V) (t : ℝ) : kick y i t i = y i+t := by
  simp [kick]

lemma kick_of_ne (y : V→ℝ) {i j : V} (t : ℝ) (h : j≠i) : kick y i t j = y j := by
  simp [kick,h]

lemma sum_kick_map (F : V→ℝ→ℝ) (y : V→ℝ) (i : V) (t : ℝ) :
    (∑ j, F j (kick y i t j)) = (∑ j, F j (y j)) + (F i (y i+t)-F i (y i)) := by
  have he : ∀ j : V, F j (kick y i t j) = F j (y j) +
      (if j=i then F i (y i+t)-F i (y i) else 0) := by
    intro j
    by_cases hj : j=i
    · subst j
      rw [kick_self,if_pos rfl]
      ring
    · rw [kick_of_ne y t hj,if_neg hj,add_zero]
  simp [he,Finset.sum_add_distrib]

lemma sum_kick (y : V→ℝ) (i : V) (t : ℝ) :
    (∑ j,kick y i t j) = (∑ j,y j)+t := by
  have hh := sum_kick_map (fun _ v=>v) y i t
  linarith only [hh]

lemma coneMass_kick (y : V→ℝ) (i : V) (t : ℝ) :
    coneMass (kick y i t) = coneMass y + 2*t*((∑ j,y j)-y i) := by
  have hsq := sum_kick_map (fun _ v=>v^2) y i t
  unfold coneMass
  rw [sum_kick,hsq]
  ring

lemma prod_kick (e : Finset V) (y : V→ℝ) (i : V) (t : ℝ) :
    (∏ j ∈ e,kick y i t j) = (∏ j ∈ e,y j) +
      if i ∈ e then t*(∏ j ∈ e.erase i,y j) else 0 := by
  by_cases hi : i ∈ e
  · have hrest : (∏ j ∈ e.erase i, kick y i t j) = (∏ j ∈ e.erase i, y j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact kick_of_ne y t (Finset.ne_of_mem_erase hj)
    rw [if_pos hi]
    calc
      _ = kick y i t i * (∏ j ∈ e.erase i, kick y i t j) := (Finset.mul_prod_erase _ _ hi).symm
      _ = (y i+t)*(∏ j ∈ e.erase i,y j) := by rw [kick_self,hrest]
      _ = _ := by rw [← Finset.mul_prod_erase _ _ hi]; ring
  · rw [if_neg hi,add_zero]
    apply Finset.prod_congr rfl
    intro j hj
    apply kick_of_ne
    rintro rfl
    exact hi hj

lemma edge_sum_kick (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3) (y : V→ℝ) (i : V) (t : ℝ) :
    (∑ e∈T, ∏ j∈e,kick y i t j) = (∑ e∈T, ∏ j∈e,y j) + t*P837Pair.linkWeight T y i := by
  rw [← P837Pair.erase_product_eq_linkWeight T hT y i, Finset.mul_sum,Finset.sum_filter]
  simp only [prod_kick,Finset.sum_add_distrib]

theorem bottom_equation (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3) (q y : V→ℝ) (a : ℝ)
    (hy : Feasible a y) (ha : 0 < a) (i : V) (hi : 0 < y i)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y' ≤ objective T q a y) :
    2*a*((∑ j, y j)-y i)+2*P837Pair.linkWeight T y i+q i*(y i)^2 = objective T q a y := by
  let b := ∑ j,y j
  let C := coneMass y
  let D := P837Pair.linkWeight T y i
  let Y := y i
  let Q := q i
  let P := objective T q a y
  let f := fun t : ℝ => P+(-3*C+6*a*(b-Y)+6*D+3*Q*Y^2)*t+
    (-6*(b-Y)+3*Q*Y)*t^2+Q*t^3
  have hid (t : ℝ) : objective T q (a-t) (kick y i t) = f t := by
    unfold f P objective bottom
    rw [coneMass_kick,edge_sum_kick T hT,sum_kick_map (fun j v => q j*v^3) y i]
    dsimp only [b,C,D,Y,Q]
    ring
  have hAcont : Continuous (fun t:ℝ => a-t) := by fun_prop
  have hYcont : Continuous (fun t:ℝ => y i+t) := by fun_prop
  have hA : ∀ᶠ t in 𝓝 (0:ℝ), 0 < a-t :=
    hAcont.continuousAt.eventually_const_lt (by simpa using ha)
  have hY : ∀ᶠ t in 𝓝 (0:ℝ), 0 < y i+t :=
    hYcont.continuousAt.eventually_const_lt (by simpa using hi)
  have hm : IsLocalMax f 0 := by
    filter_upwards [hA,hY] with t hAt hYt
    have hfeas : Feasible (a-t) (kick y i t) := by
      refine ⟨hAt.le,?_ ,?_⟩
      · intro j
        by_cases hj : j=i
        · subst j
          simpa only [kick_self] using hYt.le
        · simpa only [kick_of_ne y t hj] using hy.2.1 j
      · rw [sum_kick]
        linarith only [hy.2.2]
    have hh := hmax _ _ hfeas
    rw [hid] at hh
    have h0 : f 0 = P := by simp [f]
    simpa only [h0] using hh
  have hderiv : -3*C+6*a*(b-Y)+6*D+3*Q*Y^2=0 :=
    cubic_local_max_linear_zero _ _ _ _ hm
  have hApex : P=C := apex_equation T hT q y a hy ha hmax
  change 2*a*(b-Y)+2*D+Q*Y^2=P
  nlinarith only [hderiv,hApex]

end P837SparseCone

end PMCombined14

/- Proof module: SparseOptimizerScalarV2. -/
section PMCombined15

namespace P837SparseOptimizer

theorem apex_zero_impossible {N p ρ D B : ℝ} (hN : 200 < N) (hp : (4/9:ℝ) < p)
    (hρ : 0 ≤ ρ) (hD : D ≤ 1-ρ) (hB : B ≤ (4/9:ℝ)*ρ) (hEq : N*p=2*D+B) : False := by
  have hNp : (4/9:ℝ)*N < N*p := by
    simpa only [mul_comm p N] using (mul_lt_mul_of_pos_right hp (show 0 < N by linarith only [hN]))
  nlinarith only [hN,hρ,hD,hB,hEq,hNp]

theorem bounds (N n L b ρ h D B E z : ℝ)
    (hN : 200 < N) (hn : 0 < n) (hL : 0 < L) (hb0 : 0 < b) (hρ : 0 < ρ) (hz : 0 ≤ z)
    (hp : (4/9:ℝ) < b^2*(1-ρ)) (hh : h=3-2/b)
    (hD : D ≤ 1-ρ) (hB : B ≤ (4/9:ℝ)*ρ)
    (hstat : (1-h)*(N-1)+2*D+B=N*(1-ρ))
    (hWeighted : h*(1-ρ) ≤ 2*ρ)
    (hCoord : (1-h)*z ≤ 3*ρ-h)
    (hCS : D^2 ≤ 3*E*ρ^2)
    (hSparse : N ≤ n/(100*L) → E ≤ N^2/13) :
    (2/3:ℝ) < b ∧ (N+1/9)*ρ < 2 ∧ (3/2:ℝ)*ρ < h ∧ z < 2*ρ ∧ n/(100*L) < N ∧ z < 400*L/n := by
  have hNpos : 0 < N := by linarith only [hN]
  have hr : 0 < 1-ρ := by
    by_contra! hr
    have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hr
    linarith only [hp,hz]
  have hc : 0 ≤ 1-ρ/2 := by linarith only [hr]
  have hsq : (2/3:ℝ)^2 < (b*(1-ρ/2))^2 := by
    have hx : 1-ρ ≤ (1-ρ/2)^2 := by nlinarith only [sq_nonneg ρ]
    have he := mul_le_mul_of_nonneg_left hx (sq_nonneg b)
    nlinarith only [hp,he]
  have hprod : (2/3:ℝ) < b*(1-ρ/2) := by
    by_contra! hc'
    have hle := pow_le_pow_left₀ (mul_nonneg hb0.le hc) hc' 2
    linarith only [hle,hsq]
  have hb : (2/3:ℝ) < b := by
    have he := mul_le_mul_of_nonneg_left (show 1-ρ/2 ≤ 1 by linarith only [hρ]) hb0.le
    rw [mul_one] at he
    exact hprod.trans_le he
  have hLower : (3/2:ℝ)*ρ < h := by
    have hd : 2/b < 3*(1-ρ/2) := (div_lt_iff₀ hb0).mpr (by nlinarith only [hprod])
    linarith only [hh,hd]
  have hn1 : 0 < N-1 := by linarith only [hN]
  have hNmul := mul_lt_mul_of_pos_right hLower hn1
  have hNr : (N+1/9)*ρ < 2 := by
    nlinarith only [hD,hB,hstat,hNmul]
  have hNr' : N*ρ < 2 := by
    nlinarith only [hNr,hρ]
  have hρsmall : ρ < (1/100:ℝ) := by
    have hx := mul_le_mul_of_nonneg_right (show (200:ℝ) ≤ N by linarith only [hN]) hρ.le
    linarith only [hNr',hx]
  have hhPos : 0 < h := by linarith only [hLower,hρ]
  have hSmall : h < (2/99:ℝ) := by
    have hx := mul_le_mul_of_nonneg_left (show (99/100:ℝ) ≤ 1-ρ by linarith only [hρsmall]) hhPos.le
    linarith only [hx,hWeighted,hρsmall]
  have hZ : z < 2*ρ := by
    have hx := mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ 1-h by linarith only [hSmall]) hz
    linarith only [hx,hCoord,hLower]
  have hHighD : (49/100:ℝ)*N*ρ < D := by
    have hBN : h+B < (1/25:ℝ) := by linarith only [hSmall,hB,hρsmall]
    have hx := mul_lt_mul_of_pos_left hLower hNpos
    nlinarith only [hNr',hBN,hstat,hx]
  have hoc : n/(100*L) < N := by
    by_contra! hno
    have hSM := hSparse hno
    have hPos : 0 ≤ (49/100:ℝ)*N*ρ := by positivity
    have hSqD : ((49/100:ℝ)*N*ρ)^2 < D^2 := pow_lt_pow_left₀ hHighD hPos (by decide)
    have hEd := mul_le_mul_of_nonneg_right hSM (show 0 ≤ (3:ℝ)*ρ^2 by positivity)
    have hP : 0 < N^2*ρ^2 := by positivity
    nlinarith only [hSqD,hEd,hCS,hP]
  have hZ1 : 2*ρ < 4/N := (lt_div_iff₀ hNpos).mpr (by nlinarith only [hNr'])
  have hZ2 : 4/N < 400*L/n := (div_lt_div_iff₀ hNpos hn).mpr (by
    have hx := (div_lt_iff₀ (show 0 < 100*L by positivity)).mp hoc
    nlinarith only [hx])
  exact ⟨hb,hNr,hLower,hZ,hoc,hZ.trans (hZ1.trans hZ2)⟩

end P837SparseOptimizer

end PMCombined15

/- Proof module: ConeNormalizedV2. -/
section PMCombined16

namespace P837SparseCone
open Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma linkWeight_ray (T : Finset (Finset V)) (z : V→ℝ) (t : ℝ) (i : V) :
    P837Pair.linkWeight T (fun j => t*z j) i = t^2*P837Pair.linkWeight T z i := by
  unfold P837Pair.linkWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : i ∈ P837Pair.linkThird T p
  · simp only [if_pos hp,Finset.prod_mul_distrib,Finset.prod_const,p.property]
  · simp only [if_neg hp,mul_zero]

theorem normalized_equations (T : Finset (Finset V)) (hT : ∀ e∈T,e.card=3)
    (q y : V→ℝ) (a : ℝ) (hy : Feasible a y) (ha : 0 < a)
    (hb : 0<∑ i,y i)
    (hmax : ∀ a' (y' : V→ℝ), Feasible a' y' → objective T q a' y' ≤ objective T q a y) :
    let b := ∑ i,y i
    let z := fun i => y i/b
    let ρ := ∑ i,(z i)^2
    let h := 1-2*a/b
    (∀ i, 0 ≤ z i) ∧ (∑ i,z i)=1 ∧ h=3-2/b ∧
      objective T q a y=b^2*(1-ρ) ∧
      ∀ i,0 < y i → (1-h)*(1-z i)+2*P837Pair.linkWeight T z i+q i*(z i)^2=1-ρ := by
  dsimp only
  let b := ∑ i,y i
  let z := fun i => y i/b
  let ρ := ∑ i,(z i)^2
  let h := 1-2*a/b
  change (∀ i,0 ≤ z i) ∧ (∑ i,z i)=1 ∧ h=3-2/b ∧
    objective T q a y=b^2*(1-ρ) ∧
      ∀ i,0 < y i → (1-h)*(1-z i)+2*P837Pair.linkWeight T z i+q i*(z i)^2=1-ρ
  change 0 < b at hb
  have hab : a+b=1 := hy.2.2
  have hz (i : V) : 0 ≤ z i := div_nonneg (hy.2.1 i) hb.le
  have hzsum : (∑ i,z i)=1 := by
    simp only [z,div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hb.ne'
  have he : y = fun i => b*z i := by
    funext i
    dsimp [z]
    field_simp [hb.ne']
  have hh : h=3-2/b := by
    change 1-2*a/b=3-2/b
    field_simp [hb.ne']
    linarith only [hab]
  have hp : objective T q a y=b^2*(1-ρ) := by
    rw [apex_equation T hT q y a hy ha hmax,he,ray_mass]
    unfold coneMass
    rw [hzsum]
    simp only [one_pow,ρ]
  refine ⟨hz,hzsum,hh,hp,?_⟩
  intro i hi
  have hbot := bottom_equation T hT q y a hy ha i hi hmax
  have hlink : P837Pair.linkWeight T y i=b^2*P837Pair.linkWeight T z i := by
    nth_rw 1 [he]
    exact linkWeight_ray T z b i
  have hyi : y i=b*z i := congrFun he i
  have hb2 : b^2≠0 := pow_ne_zero _ hb.ne'
  calc
    _ = (2*a*(b-y i)+2*P837Pair.linkWeight T y i+q i*(y i)^2)/b^2 := by
      rw [hlink,hyi]
      dsimp only [h]
      field_simp [hb.ne']
      ring
    _ = objective T q a y/b^2 := by rw [← hbot]
    _ = 1-ρ := by rw [hp,mul_div_cancel_left₀ _ hb2]

end P837SparseCone

end PMCombined16

/- Proof module: LinkBound. -/
section PMCombined17

namespace P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def incidentLinks (T : Finset (Finset V)) (i j : V) : Finset (VPair V) :=
  Finset.univ.filter fun p => i ∈ linkThird T p ∧ j ∈ p.val

theorem incidentLinks_le (T : Finset (Finset V))
    (hD : ∀ p, pairDegree T p ≤ 2) (i j : V) :
    (incidentLinks T i j).card ≤ 2 := by
  by_cases hij : i = j
  · subst j
    have h : incidentLinks T i i = ∅ := by ext p; simp [incidentLinks, linkThird]; tauto
    simp [h]
  · let q : VPair V := ⟨{i,j}, by simp [hij]⟩
    apply le_trans _ (hD q)
    unfold pairDegree
    apply Finset.card_le_card_of_injOn (fun p : VPair V => insert i p.val)
    · intro p hp
      change p ∈ incidentLinks T i j at hp
      have ⟨hi,hj⟩ := (Finset.mem_filter.mp hp).2
      have ht := (Finset.mem_filter.mp hi).2.2
      change insert i p.val ∈ T.filter (fun t => q.val ⊆ t)
      exact Finset.mem_filter.mpr ⟨ht, by simp [q,hj]⟩
    · intro p hp q hq he
      change p ∈ incidentLinks T i j at hp
      change q ∈ incidentLinks T i j at hq
      have hpi := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2.1
      have hqi := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2.1).2.1
      have h := congrArg (Finset.erase · i) he
      exact Subtype.ext (by simpa [Finset.erase_insert, hpi,hqi] using h)

theorem pair_product_le (z : V → ℝ) (p : VPair V) :
    (∏ j ∈ p.val, z j) ≤ (∑ j ∈ p.val, z j ^ 2) / 2 := by
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp p.property
  rw [he]
  simp [hxy]
  nlinarith [sq_nonneg (z x-z y)]

theorem linkWeight_le_sum_sq (T : Finset (Finset V)) (hD : ∀ p, pairDegree T p ≤ 2)
    (z : V → ℝ) (i : V) :
    linkWeight T z i ≤ (∑ j, z j ^ 2) - z i ^ 2 := by
  classical
  unfold linkWeight
  have hs :
      (∑ p : VPair V, if i ∈ linkThird T p then ∏ j ∈ p.val, z j else 0) ≤
      ∑ p : VPair V, (if i ∈ linkThird T p then (∑ j ∈ p.val, z j ^ 2) / 2 else 0) :=
    Finset.sum_le_sum fun p _ => by
      split_ifs
      · exact pair_product_le z p
      · rfl
  apply hs.trans
  have hsimp (p : VPair V) :
      (if i ∈ linkThird T p then (∑ j ∈ p.val, z j ^ 2) / 2 else 0) =
      ∑ j : V, if i ∈ linkThird T p ∧ j ∈ p.val then z j ^ 2 / 2 else 0 := by
    by_cases hi : i ∈ linkThird T p
    · rw [if_pos hi, Finset.sum_div]
      simp only [hi, true_and]
      rw [← Finset.sum_filter]
      simp
    · simp [hi]
  simp_rw [hsimp]
  rw [Finset.sum_comm]
  have hterm (j : V) :
      (∑ p : VPair V, if i ∈ linkThird T p ∧ j ∈ p.val then z j ^ 2 / 2 else 0) ≤
      if j = i then 0 else z j ^ 2 := by
    by_cases hij : j = i
    · subst j
      have hz : (∑ p : VPair V, if i ∈ linkThird T p ∧ i ∈ p.val then z i ^ 2 / 2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        exact if_neg (fun h => (Finset.mem_filter.mp h.1).2.1 h.2)
      rw [hz]
      simp
    · rw [if_neg hij, ← Finset.sum_filter]
      change (∑ p ∈ incidentLinks T i j, z j ^ 2 / 2) ≤ z j ^ 2
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((incidentLinks T i j).card : ℝ) ≤ 2 := by exact_mod_cast incidentLinks_le T hD i j
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (z j))]
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_erase_add Finset.univ (fun j => if j = i then 0 else z j^2) (Finset.mem_univ i)]
  simp only [ite_true, add_zero]
  rw [← Finset.sum_erase_add Finset.univ (fun j => z j^2) (Finset.mem_univ i)]
  rw [add_sub_cancel_right]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Finset.ne_of_mem_erase hj)]

end P837Pair
end PMCombined17

/- Proof module: ConeSupport. -/
section PMCombined18

namespace P837SparseCone
open Finset P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def posSupport (z : V→ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun i => 0 < z i)

def inducedEdges (T : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  T.filter (fun e => e ⊆ S)

lemma mem_posSupport (z : V→ℝ) (i : V) : i∈posSupport z ↔ 0 < z i := by
  classical
  simp [posSupport]

lemma posSupport_vanish (z : V→ℝ) (hz : ∀ i,0 ≤ z i) (i : V) (hi : i∉posSupport z) : z i=0 :=
  le_antisymm (le_of_not_gt (fun hj => hi ((mem_posSupport z i).2 hj))) (hz i)

lemma support_sum (z f : V→ℝ) (hf : ∀ i, i∉posSupport z → f i=0) :
    ∑ i∈posSupport z,f i = ∑ i,f i := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  exact hf i hi

lemma link_induced_eq_on_support (T : Finset (Finset V)) (z : V→ℝ) (hz : ∀ i,0 ≤ z i)
    (i : V) (hi : i∈posSupport z) :
    linkWeight (inducedEdges T (posSupport z)) z i = linkWeight T z i := by
  classical
  unfold linkWeight
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.val ⊆ posSupport z
  · have he : i∈linkThird (inducedEdges T (posSupport z)) p ↔ i∈linkThird T p := by
      simp only [linkThird,mem_filter,mem_univ,true_and,inducedEdges]
      constructor
      · rintro ⟨hn,ht,_⟩
        exact ⟨hn,ht⟩
      · rintro ⟨hn,ht⟩
        exact ⟨hn,ht,Finset.insert_subset hi hp⟩
    simp only [he]
  · obtain ⟨j,hjp,hjs⟩ := Finset.not_subset.mp hp
    have hv : (∏ k∈p.val,z k)=0 := Finset.prod_eq_zero hjp (posSupport_vanish z hz j hjs)
    simp [hv]

lemma link_induced_zero_off_support (T : Finset (Finset V)) (z : V→ℝ)
    (i : V) (hi : i∉posSupport z) : linkWeight (inducedEdges T (posSupport z)) z i=0 := by
  classical
  unfold linkWeight
  apply Finset.sum_eq_zero
  intro p _
  have hn : i∉linkThird (inducedEdges T (posSupport z)) p := by
    simp only [linkThird,mem_filter,mem_univ,true_and,inducedEdges]
    rintro ⟨_,_,h⟩
    exact hi (h (Finset.mem_insert_self i p.val))
  rw [if_neg hn]

end P837SparseCone

end PMCombined18

/- Proof module: Moments. -/
section PMCombined19

namespace P837Pair
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem twice_sum_pair_product (z : V → ℝ) :
    2 * (∑ p : VPair V, ∏ j ∈ p.val, z j) =
      (∑ j, z j)^2 - ∑ j, z j^2 := by
  classical
  let O := (Finset.univ : Finset (V × V)).filter (fun ij => ij.1 ≠ ij.2)
  let F := (Finset.univ : Finset (VPair V)).sigma (fun p => p.val)
  have hb : (∑ ij ∈ O, z ij.1 * z ij.2) =
      ∑ u ∈ F, ∏ j ∈ u.1.val, z j := by
    let mk (ij : V × V) (h : ij ∈ O) : Sigma (fun _ : VPair V => V) :=
      ⟨⟨{ij.1,ij.2}, by
        have hn := (Finset.mem_filter.mp h).2
        simp [hn]⟩, ij.1⟩
    apply Finset.sum_bij mk
    · intro ij h
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self _ _⟩
    · intro ij hi kl hk he
      have h₁ := congrArg (fun x : Sigma (fun _ : VPair V => V) => x.2) he
      change ij.1 = kl.1 at h₁
      have hs := congrArg (fun x : Sigma (fun _ : VPair V => V) => x.1.val) he
      change ({ij.1,ij.2} : Finset V) = {kl.1,kl.2} at hs
      have hn := (Finset.mem_filter.mp hi).2
      have hm : ij.2 ∈ ({kl.1,kl.2} : Finset V) := by rw [← hs]; simp
      refine Prod.ext h₁ ?_
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left (fun hh => hn (h₁.trans hh.symm)))
    · rintro ⟨p,i⟩ h
      have hi := (Finset.mem_sigma.mp h).2
      change i ∈ p.val at hi
      obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp p.property
      rw [he] at hi
      rcases Finset.mem_insert.mp hi with hx | hy
      · subst i
        refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy⟩,?_⟩
        exact Sigma.ext (Subtype.ext he.symm) (by rfl)
      · have hh := Finset.mem_singleton.mp hy
        subst i
        refine ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy.symm⟩,?_⟩
        exact Sigma.ext (Subtype.ext ((Finset.pair_comm y x).trans he.symm)) (by rfl)
    · intro ij hi
      have hn := (Finset.mem_filter.mp hi).2
      change z ij.1 * z ij.2 = ∏ j ∈ ({ij.1,ij.2} : Finset V), z j
      simp [hn]
  have hf : (∑ u ∈ F, ∏ j ∈ u.1.val, z j) = 2 * (∑ p : VPair V, ∏ j ∈ p.val,z j) := by
    unfold F
    rw [Finset.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp [p.property,nsmul_eq_mul]
  rw [← hf, ← hb]
  unfold O
  rw [Finset.sum_filter]
  have H : (∑ ij : V × V, if ij.1 ≠ ij.2 then z ij.1 * z ij.2 else 0) +
      (∑ ij : V × V, if ij.1 = ij.2 then z ij.1 * z ij.2 else 0) =
      ∑ ij : V × V, z ij.1*z ij.2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    by_cases h : ij.1=ij.2 <;> simp [h]
  have S : (∑ ij : V × V, if ij.1 = ij.2 then z ij.1 * z ij.2 else 0) =
      ∑ j, z j^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun j : V => i = j) = {i} := by
      ext j
      simp [eq_comm]
    simp [hf,pow_two]
  have P : (∑ ij : V × V, z ij.1*z ij.2) = (∑ j,z j)^2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    congr 1
    ext i
    rw [Finset.mul_sum]
  linarith

theorem sum_linkWeight_sq_le (T : Finset (Finset V)) (hT : ∀ t ∈ T,t.card=3)
    (hD : ∀ p, pairDegree T p ≤ 2) (z : V → ℝ) :
    (∑ i, linkWeight T z i)^2 ≤ 3 * (T.card : ℝ) * (∑ j,z j^2)^2 := by
  rw [sum_linkWeight T hT]
  let w (p : VPair V) := ∏ j ∈ p.val,z j
  have hd : (∑ p : VPair V, (pairDegree T p : ℝ)^2) ≤ 6*(T.card : ℝ) := by
    exact_mod_cast sum_pairDegree_sq T hT hD
  have hp (p : VPair V) : w p ^ 2 = ∏ j ∈ p.val,z j^2 := by
    simp [w, Finset.prod_pow]
  have hw := twice_sum_pair_product (fun j => z j^2)
  simp only [← hp] at hw
  have hw' : (∑ p : VPair V, w p ^ 2) ≤ (∑ j,z j^2)^2/2 := by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset V))
      (f := fun j => (z j^2)^2) (fun j _ => sq_nonneg (z j^2))]
  have hn : 0 ≤ ∑ p : VPair V,w p^2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  calc
    _ ≤ (∑ p : VPair V,(pairDegree T p : ℝ)^2) * ∑ p : VPair V,w p^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (6*(T.card : ℝ))*((∑ j,z j^2)^2/2) := mul_le_mul hd hw' hn (by positivity)
    _ = _ := by ring

end P837Pair
end PMCombined19
end ProofMeshHelpers
end ProofMesh.Node_p837_seed_interval_from_sparse_v1
