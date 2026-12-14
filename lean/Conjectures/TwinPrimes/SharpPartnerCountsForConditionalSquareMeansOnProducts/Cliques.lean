import Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts.Decomposition

namespace PartnerCounts
open Finset
noncomputable section

variable {m K : ℕ}

open scoped Classical

def pg_clique (G : Fin m → Fin m → Prop) (T : Finset (Fin m)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G i j

def pg_cliques (G : Fin m → Fin m → Prop) :=
  (univ : Finset (Fin m)).powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j)

def pg_N (G : Fin m → Fin m → Prop) (i : Fin m) := univ.filter (G i)

def pg_aut (G : Fin m → Fin m → Prop) (f : Equiv.Perm (Fin m)) :=
  ∀ i j, (G i j ↔ G (f i) (f j))

lemma pg_mem (T : Finset (Fin m)) : T ∈ (univ : Finset (Fin m)).powerset :=
  mem_powerset.mpr (subset_univ T)

lemma pg_le (a : Finset (Fin m) → ℝ) (ha : ∀ T, 0 ≤ a T) {S T : Finset (Fin m)}
    (hst : S ⊆ T) : a T ≤ val a S := by
  have h : ∀ U ∈ (univ : Finset (Fin m)).powerset, 0 ≤ if S ⊆ U then a U else 0 :=
    fun U _ => by split <;> simp [ha]
  simpa only [val,ite_eq_left hst] using single_le_sum h (pg_mem T)

lemma pg_support (G : Fin m → Fin m → Prop) (a : Finset (Fin m) → ℝ)
    (ha : feasible K 0 a) (hz : ∀ i j, i ≠ j → ¬G i j → val a {i,j}=0)
    (T : Finset (Fin m)) (ht : 0 < a T) :
    pg_clique G T ∧ T.card ≤ min (K-1) ((pg_cliques G).sup Finset.card) := by
  have hc : pg_clique G T := by
    intro i hi j hj hij
    by_contra hn
    have hsub : ({i,j} : Finset (Fin m)) ⊆ T :=
      insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    exact ht.not_ge ((pg_le a ha.1 hsub).trans (hz i j hij hn).le)
  refine ⟨hc,le_min ?_ (le_sup (f := Finset.card) (mem_filter.mpr ⟨pg_mem T,hc⟩))⟩
  by_contra! h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show K ≤ T.card by omega)
  exact ht.not_ge ((pg_le a ha.1 hS).trans (ha.2.2 S hs))

lemma pg_total (G : Fin m → Fin m → Prop) (hir : ∀ i, ¬G i i)
    (a : Finset (Fin m) → ℝ) (ha : ∀ T, 0 ≤ a T)
    (hs : ∀ T, 0 < a T → pg_clique G T) (i : Fin m) :
    (∑ j ∈ pg_N G i, val a {i,j}) =
      ∑ T ∈ (univ : Finset (Fin m)).powerset,
        ((T.card : ℝ)-1) * (if i ∈ T then a T else 0) := by
  unfold val
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rcases (ha T).eq_or_lt with h0|h0
  · simp [← h0]
  by_cases hi : i ∈ T
  · have hf : (pg_N G i).filter (fun j => j ∈ T) = T.erase i := by
      ext j
      simp only [pg_N,mem_filter,mem_univ,true_and,mem_erase]
      constructor
      · rintro ⟨hg,hj⟩
        exact ⟨fun e => hir i (e ▸ hg),hj⟩
      · rintro ⟨hne,hj⟩
        exact ⟨hs T h0 i hi j hj hne.symm,hj⟩
    simp only [insert_subset_iff,singleton_subset_iff,hi,true_and,↓reduceIte]
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
  · simp [insert_subset_iff,hi]

lemma pg_upper (G : Fin m → Fin m → Prop) (hir : ∀ i, ¬G i i)
    (a : Finset (Fin m) → ℝ) (ha : ∀ T, 0 ≤ a T) (s : ℕ)
    (hs : ∀ T, 0 < a T → pg_clique G T ∧ T.card ≤ s) (i : Fin m) :
    (∑ j ∈ pg_N G i, val a {i,j}) ≤ ((s:ℝ)-1) * val a {i} ∧
    ((∑ j ∈ pg_N G i, val a {i,j}) = ((s:ℝ)-1) * val a {i} ↔
      ∀ T, i ∈ T → 0 < a T → T.card = s) := by
  rw [pg_total G hir a ha (fun T h => (hs T h).1) i]
  simp only [val,singleton_subset_iff,mul_sum]
  have hle : ∀ T ∈ (univ : Finset (Fin m)).powerset,
      ((T.card:ℝ)-1) * (if i ∈ T then a T else 0) ≤
      ((s:ℝ)-1) * (if i ∈ T then a T else 0) := by
    intro T _
    rcases (ha T).eq_or_lt with h0|h0
    · simp [← h0]
    split
    · exact mul_le_mul_of_nonneg_right (by have hh := (hs T h0).2; exact sub_le_sub_right (Nat.cast_le.mpr hh) 1) h0.le
    · simp
  refine ⟨sum_le_sum hle,?_⟩
  rw [sum_eq_sum_iff_of_le hle]
  constructor
  · intro he T hi ht
    have he' := he T (pg_mem T)
    rw [ite_eq_left hi] at he'
    have h : (T.card:ℝ) = (s:ℝ) := by linarith only [mul_right_cancel₀ ht.ne' he']
    exact_mod_cast h
  · intro he T _
    rcases (ha T).eq_or_lt with h0|h0
    · simp [← h0]
    by_cases hi : i ∈ T
    · rw [he T hi h0]
    · simp [hi]

lemma pg_degree (G : Fin m → Fin m → Prop)
    (hv : ∀ i j, ∃ f, pg_aut G f ∧ f i=j) (i : Fin m) :
    (pg_N G i).card = univ.sup (fun j => (pg_N G j).card) := by
  apply le_antisymm (le_sup (f := fun j => (pg_N G j).card) (mem_univ i))
  refine Finset.sup_le fun j _ => le_of_eq ?_
  obtain ⟨f,hf,he⟩ := hv j i
  rw [← he]
  exact card_bijective f f.bijective fun u => by simp [pg_N,hf j u]

lemma pg_auto_val (G : Fin m → Fin m → Prop) (s : ℕ) (c : ℝ)
    (f : Equiv.Perm (Fin m)) (hf : pg_aut G f)
    (S : Finset (Fin m)) :
    val (fun T => if pg_clique G T ∧ T.card = s then c else 0) S =
    val (fun T => if pg_clique G T ∧ T.card = s then c else 0) (S.map f.toEmbedding) := by
  have hP : (univ : Finset (Fin m)).powerset = univ := by ext; simp
  unfold val
  rw [hP]
  refine Fintype.sum_equiv (Equiv.finsetCongr f) _ _ fun T => ?_
  have hc : pg_clique G (T.map f.toEmbedding) ↔ pg_clique G T := by
    constructor
    · intro h i hi j hj hij
      exact (hf i j).mpr (h _ (mem_map_of_mem _ hi) _ (mem_map_of_mem _ hj)
        (fun he => hij (f.injective he)))
    · intro h i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
      exact (hf x y).mp (h x hx y hy fun he => hij (congrArg f he))
  simp only [Equiv.finsetCongr_apply,map_subset_map,hc,card_map]

lemma pg_lower (G : Fin m → Fin m → Prop) (a : Finset (Fin m) → ℝ)
    (x : ℝ) (hx : ∀ i j, G i j → x ≤ val a {i,j}) (i : Fin m) (d : ℕ)
    (hd : (pg_N G i).card = d) :
    (d:ℝ)*x ≤ (∑ j ∈ pg_N G i, val a {i,j}) ∧
    ((d:ℝ)*x = (∑ j ∈ pg_N G i, val a {i,j}) → ∀ j, G i j → val a {i,j} = x) := by
  have hw : ∀ j ∈ pg_N G i, x ≤ val a {i,j} :=
    fun j hj => hx i j (mem_filter.mp hj).2
  have hh : (∑ _j ∈ pg_N G i, x) = (d:ℝ)*x := by rw [sum_const,hd,nsmul_eq_mul]
  rw [← hh]
  refine ⟨sum_le_sum hw,?_⟩
  intro he j hj
  exact ((sum_eq_sum_iff_of_le hw).mp he j (mem_filter.mpr ⟨mem_univ j,hj⟩)).symm

lemma pg_vanish (a : Finset (Fin m) → ℝ) (ha : ∀ T, 0 ≤ a T)
    (S : Finset (Fin m)) (h : ∀ T, S ⊆ T → 0 < a T → False) : val a S = 0 := by
  refine sum_eq_zero fun T _ => ?_
  split
  · next hst => exact le_antisymm (le_of_not_gt (h T hst)) (ha T)
  · rfl

lemma pg_witness (G : Fin m → Fin m → Prop)
    (hv : ∀ i j, ∃ f, pg_aut G f ∧ f i=j)
    (he : ∀ i j u v, G i j → G u v → ∃ f, pg_aut G f ∧ ((f i=u ∧ f j=v) ∨ (f i=v ∧ f j=u)))
    (s : ℕ) (hs : 2 ≤ s) (hsk : s < K) (hc : s ≤ (pg_cliques G).sup Finset.card)
    (hne : (pg_cliques G).Nonempty) :
    ∃ a : Finset (Fin m) → ℝ, feasible K 0 a ∧
      (∀ i j, i ≠ j → ¬G i j → val a {i,j}=0) ∧
      (∀ T, 0 < a T → T.card=s) ∧ (∀ i, val a {i}=1) ∧
      ∀ i j u v, G i j → G u v → val a {i,j} = val a {u,v} := by
  obtain ⟨T,hT,hn⟩ := exists_mem_eq_sup _ hne Finset.card
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (hc.trans_eq hn)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have hcl : pg_clique G S := by
    intro u hu v hv' huv
    exact (mem_filter.mp hT).2 u (hS hu) v (hS hv') huv
  let W := fun (c : ℝ) (T : Finset (Fin m)) => if pg_clique G T ∧ T.card = s then c else 0
  have h1 : ∀ U, 0 ≤ W 1 U := fun U => by unfold W; split <;> norm_num
  let c := val (W 1) {i}
  have hc' : 0 < c := by
    have hpos : 0 < W 1 S := by simp [W,hcl,hcard]
    exact hpos.trans_le (pg_le (W 1) h1 (singleton_subset_iff.mpr hi))
  let a := W (1/c)
  have ha : ∀ U, 0 ≤ a U := by
    intro U
    unfold a W
    split
    · exact (one_div_pos.mpr hc').le
    · exact le_rfl
  have hw : ∀ U, 0 < a U → pg_clique G U ∧ U.card=s := by
    intro U h
    by_contra h'
    simp [a,W,h'] at h
  have hp : val a {i} = 1 := by
    have hh : val a {i} = val (W 1) {i} / c := by
      unfold val
      rw [sum_div]
      refine sum_congr rfl fun U _ => ?_
      unfold a W
      split_ifs <;> simp
    exact hh.trans (div_self hc'.ne')
  have hval : ∀ j, val a {j} = 1 := by
    intro j
    obtain ⟨f,hf,rfl⟩ := hv i j
    have h : val a {i} = val a (({i} : Finset (Fin m)).map f.toEmbedding) :=
      pg_auto_val G s (1/c) f hf _
    simpa using h.symm.trans hp
  refine ⟨a,⟨ha,fun j => (hval j).le,?_⟩,?_,fun U h => (hw U h).2,hval,?_⟩
  · intro U hU
    apply le_of_eq
    refine pg_vanish a ha U fun V huv hV => ?_
    have := card_le_card huv
    have := (hw V hV).2
    omega
  · intro j k hjk hg
    refine pg_vanish a ha {j,k} fun U hU hpos => ?_
    exact hg ((hw U hpos).1 j (hU (by simp)) k (hU (by simp)) hjk)
  · intro j k u v hjk huv
    obtain ⟨f,hf,hij⟩ := he j k u v hjk huv
    have h : val a {j,k} = val a (({j,k} : Finset (Fin m)).map f.toEmbedding) :=
      pg_auto_val G s (1/c) f hf _
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using h
    · simpa [Finset.pair_comm] using h

lemma pg_tight (G : Fin m → Fin m → Prop) (hir : ∀ i, ¬G i i)
    (a : Finset (Fin m) → ℝ) (ha : feasible K 0 a)
    (s d : ℕ) (hs : 2 ≤ s) (hd : ∀ i, (pg_N G i).card = d)
    (hcl : ∀ T, 0 < a T → pg_clique G T ∧ T.card ≤ s)
    (B : ℝ) (hB : (d:ℝ)*B=(s:ℝ)-1)
    (hx : ∀ i j, G i j → B ≤ val a {i,j}) :
    (∀ T : Finset (Fin m), T.Nonempty → 0 < a T → T.card=s) ∧
      (∀ i, val a {i}=1) ∧ ∀ i j, G i j → val a {i,j}=B := by
  have hs' : 0 < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s by omega))
  have sat (i : Fin m) : val a {i}=1 ∧
      (∀ T, i ∈ T → 0 < a T → T.card=s) ∧ ∀ j, G i j → val a {i,j}=B := by
    obtain ⟨hl,hel⟩ := pg_lower G a B hx i d (hd i)
    obtain ⟨hu,heu⟩ := pg_upper G hir a ha.1 s hcl i
    have hlim := mul_le_of_le_one_right hs'.le (ha.2.1 i)
    have he : (d:ℝ)*B = ∑ j ∈ pg_N G i, val a {i,j} :=
      le_antisymm hl ((hu.trans hlim).trans hB.ge)
    have hi : (∑ j ∈ pg_N G i, val a {i,j}) = ((s:ℝ)-1)*val a {i} :=
      le_antisymm hu ((hlim.trans hB.ge).trans hl)
    refine ⟨?_,heu.mp hi,hel he⟩
    apply mul_left_cancel₀ hs'.ne'
    rw [mul_one,← hi,← he,hB]
  refine ⟨?_,fun i => (sat i).1,fun i => (sat i).2.2⟩
  rintro T ⟨i,hi⟩ ht
  exact (sat i).2.1 T hi ht

lemma pg_optimal (G : Fin m → Fin m → Prop) (hir : ∀ i, ¬G i i)
    (a : Finset (Fin m) → ℝ) (ha : feasible K 0 a)
    (s d : ℕ) (hd : ∀ i, (pg_N G i).card = d) (hd' : 0 < (d:ℝ))
    (hcl : ∀ T, 0 < a T → pg_clique G T ∧ T.card ≤ s)
    (hcard : ∀ T, 0 < a T → T.card=s) (hv : ∀ i, val a {i}=1)
    (he : ∀ i j u v, G i j → G u v → val a {i,j} = val a {u,v}) :
    ∀ i j, G i j → val a {i,j} = ((s:ℝ)-1)/d := by
  intro i j hij
  have hsum := (pg_upper G hir a ha.1 s hcl i).2.mpr (fun T _ => hcard T)
  rw [hv,mul_one] at hsum
  apply (eq_div_iff hd'.ne').mpr
  calc
    _ = (∑ _k ∈ pg_N G i, val a {i,j}) := by rw [sum_const,nsmul_eq_mul,hd,mul_comm]
    _ = ∑ k ∈ pg_N G i, val a {i,k} :=
      sum_congr rfl fun k hk => he i j i k hij (mem_filter.mp hk).2
    _ = _ := hsum

theorem graph (hK : 3 ≤ K) (_hKm : K ≤ m) : (by
  classical
  exact
    ∀ G : Fin m → Fin m → Prop, (∀ i, ¬G i i) → (∀ i j, G i j → G j i) → (∃ i j, G i j) →
    let aut := fun f : Equiv.Perm (Fin m) => ∀ i j, (G i j ↔ G (f i) (f j))
    (∀ i j, ∃ f, aut f ∧ f i=j) →
    (∀ i j u v, G i j → G u v → ∃ f, aut f ∧ ((f i=u ∧ f j=v) ∨ (f i=v ∧ f j=u))) →
    let C := (univ : Finset (Fin m)).powerset.filter (fun S => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j)
    let s := min (K-1) (C.sup Finset.card)
    let Δ := (univ : Finset (Fin m)).sup (fun i => ((univ : Finset (Fin m)).filter (G i)).card)
    let B := ((s:ℝ)-1)/Δ
    let ok := fun a => feasible K 0 a ∧ ∀ i j, i ≠ j → ¬G i j → val a {i,j}=0
    IsGreatest {x : ℝ | ∃ a, ok a ∧ ∀ i j, G i j → x ≤ val a {i,j}} B ∧
    ∀ a, ok a → ((∀ i j, G i j → B ≤ val a {i,j}) ↔
     ((∀ T : Finset (Fin m), T.Nonempty → 0 < a T → T.card=s) ∧ (∀ i, val a {i}=1) ∧ ∀ i j, G i j → val a {i,j}=B))) := by
  intro G hir hsym hE aut hv he C s Δ B ok
  obtain ⟨i,j,hij⟩ := hE
  have hne : i ≠ j := by
    intro h
    exact hir j (h ▸ hij)
  have hpair : ({i,j} : Finset (Fin m)) ∈ pg_cliques G := by
    refine mem_filter.mpr ⟨pg_mem _,?_⟩
    intro u hu v hv' huv
    simp only [mem_insert,mem_singleton] at hu hv'
    rcases hu with rfl|rfl <;> rcases hv' with rfl|rfl
    · exact (huv rfl).elim
    · exact hij
    · exact hsym _ _ hij
    · exact (huv rfl).elim
  have hc : 2 ≤ (pg_cliques G).sup Finset.card := by
    simpa [hne] using (le_sup (f := Finset.card) hpair)
  have hs : 2 ≤ s := le_min (by omega : 2 ≤ K-1) hc
  have hsk : s < K := lt_of_le_of_lt (min_le_left _ _) (by omega : K-1 < K)
  have hd : ∀ u, (pg_N G u).card = Δ := pg_degree G hv
  have hdn : 0 < Δ := by
    rw [← hd i]
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,hij⟩⟩
  have hd' : 0 < (Δ:ℝ) := by exact_mod_cast hdn
  have hB : (Δ:ℝ)*B = (s:ℝ)-1 := mul_div_cancel₀ _ hd'.ne'
  have hcl (a : Finset (Fin m) → ℝ) (h : ok a) :
      ∀ T, 0 < a T → pg_clique G T ∧ T.card ≤ s := pg_support G a h.1 h.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨a,ha,hz,hcard,hval,hedges⟩ := pg_witness (K := K) G hv he s hs hsk
      (min_le_right _ _) ⟨_,hpair⟩
    have hok : ok a := ⟨ha,hz⟩
    have ha' := pg_optimal G hir a ha s Δ hd hd' (hcl a hok) hcard hval hedges
    exact ⟨a,hok,fun u v huv => (ha' u v huv).ge⟩
  · rintro x ⟨a,h,hx⟩
    have hl := (pg_lower G a x hx i Δ (hd i)).1
    have hu := (pg_upper G hir a h.1.1 s (hcl a h) i).1
    have hs' : 0 ≤ (s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ s by omega))
    apply le_of_mul_le_mul_left _ hd'
    rw [hB]
    exact hl.trans (hu.trans (mul_le_of_le_one_right hs' (h.1.2.1 i)))
  · intro a h
    exact ⟨pg_tight G hir a h.1 s Δ hs hd (hcl a h) B hB,
      fun h u v huv => (h.2.2 u v huv).ge⟩

end
end PartnerCounts
