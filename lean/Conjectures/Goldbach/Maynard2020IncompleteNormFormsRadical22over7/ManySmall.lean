import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Minorant

noncomputable section
open Finset
namespace RadicalSieve

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {L : ℝ} {A T : Finset ι}

def edge (A : Finset ι) (w : ι → ℝ) (L : ℝ) (x : ι) : Finset (Finset ι) :=
  (A.erase x).powerset.filter fun T => mass w T < L ∧ L ≤ mass w (insert x T)

theorem edge_sum {x : ι} (hx : x ∈ A) (hp : 0 ≤ w x) :
    alt w L A = ∑ T ∈ edge A w L x, sign T := by
  unfold alt low edge
  rw [sum_filter, split_at hx, sum_filter]
  refine sum_congr rfl ?_
  intro T ht
  have hn : x ∉ T := fun h => notMem_erase _ _ (mem_powerset.mp ht h)
  have he : mass w (insert x T) = w x + mass w T := sum_insert hn
  rw [sign_insert hn]
  by_cases h : mass w T < L
  · by_cases h' : mass w (insert x T) < L
    · simp [h,h',not_le.mpr h']
    · simp [h,h',le_of_not_gt h']
  · have hm : ¬ mass w (insert x T) < L := by linarith
    simp [h,hm]

theorem edge_mid {x : ι} (hx : x ∈ A) (hu : w x < L)
    (hb : 3*L ≤ mass w A) (ht : T ∈ edge A w L x) : insert x T ∈ mid w L A := by
  obtain ⟨hh,hl,hh'⟩ := mem_filter.mp ht
  have he : T ⊆ A.erase x := mem_powerset.mp hh
  have h : insert x T ⊆ A := insert_subset hx (he.trans (erase_subset x A))
  refine mem_mid.mpr ⟨h,hh',?_⟩
  have hn : x ∉ T := fun e => notMem_erase _ _ (he e)
  have hmass : mass w (insert x T) = w x + mass w T := sum_insert hn
  linarith [mass_sdiff w h]


variable {x z : ι} {U V : Finset ι}

theorem edge_sub (h : T ∈ edge A w L x) : T ⊆ A :=
  (mem_powerset.mp (mem_filter.mp h).1).trans (erase_subset x A)

theorem edge_not (h : T ∈ edge A w L x) : x ∉ T :=
  fun e => notMem_erase _ _ (mem_powerset.mp (mem_filter.mp h).1 e)

theorem move_edge (h : T ∈ edge A w L x) (hs : T ⊆ U) :
    T ∈ edge U w L x :=
  mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr ⟨hs,edge_not h⟩),(mem_filter.mp h).2⟩

theorem edge_mass (h : T ∈ edge A w L x) :
    mass w T < L ∧ L ≤ w x + mass w T := by
  have he : mass w (insert x T) = w x + mass w T := sum_insert (edge_not h)
  exact ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.trans_eq he⟩

theorem edge_equal (hw : ∀ y ∈ A, 0 ≤ w y) (hm : ∀ y ∈ A, w x ≤ w y)
    (ht : T ∈ edge A w L x) (hv : V ∈ edge U w L x) (hvt : V ⊆ T) : V = T := by
  by_contra hne
  obtain ⟨y,hyt,hyv⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hvt,hne⟩)
  have ht' := edge_sub ht
  have hmy := mass_mono (w:=w) (A:=T) (fun y hy => hw y (ht' hy)) (insert_subset hyt hvt)
  have he : mass w (insert y V) = w y + mass w V := sum_insert hyv
  linarith only [hmy,he,hm y (ht' hyt),(edge_mass ht).1,(edge_mass hv).2]

def earns (w : ι → ℝ) (L : ℝ) (x : ι) (U : Finset ι) : Prop :=
  x ∈ U ∧ 4 ≤ U.card ∧ ∀ V ∈ edge U w L x, sign V = 1

open scoped Classical in
def credit (w : ι → ℝ) (L : ℝ) (x : ι) (U T : Finset ι) : ℝ :=
  if earns w L x U ∧ T ∈ edge U w L x then 1 else 0

theorem credit_nonneg (w : ι → ℝ) (L : ℝ) (x : ι) (U T : Finset ι) :
    0 ≤ credit w L x U T := by unfold credit; split <;> norm_num

theorem credit_bound (hw : ∀ y ∈ A, 0 ≤ w y) (hs : ∀ y ∈ A, w y < L)
    (x : ι) (hu : U ⊆ A) :
    (∑ T ∈ edge A w L x, credit w L x U T) ≤ charge w L U := by
  classical
  by_cases he : earns w L x U
  · obtain ⟨hx,hc,hall⟩ := he
    have hsub : edge U w L x ⊆ edge A w L x :=
      fun _ hv => move_edge hv ((edge_sub hv).trans hu)
    have hfilter : (edge A w L x).filter (fun T => earns w L x U ∧ T ∈ edge U w L x) =
        edge U w L x := by
      ext T
      exact ⟨fun h => (mem_filter.mp h).2.2,fun h =>
        mem_filter.mpr ⟨hsub h,⟨hx,hc,hall⟩,h⟩⟩
    rw [charge,if_pos ⟨hc,fun y hy => hs y (hu hy)⟩]
    apply le_trans _ (le_max_right ..)
    rw [edge_sum hx (hw x (hu hx))]
    unfold credit
    rw [← sum_filter,hfilter]
    exact sum_le_sum fun T h => (hall T h).ge
  have hz : (∑ T ∈ edge A w L x, credit w L x U T) = 0 :=
    sum_eq_zero fun _ _ => if_neg (fun h => he h.1)
  rw [hz]
  exact charge_nonneg ..

theorem earns_insert (hw : ∀ y ∈ A, 0 ≤ w y) (hm : ∀ y ∈ A, w x ≤ w y)
    (ht : T ∈ edge A w L x) (hp : sign T = 1) (hc : 3 ≤ T.card) :
    earns w L x (insert x T) := by
  refine ⟨mem_insert_self ..,by rw [card_insert_of_notMem (edge_not ht)]; omega,?_⟩
  intro V hv
  have hv' := mem_powerset.mp (mem_filter.mp hv).1
  rw [erase_insert (edge_not ht)] at hv'
  rwa [edge_equal hw hm ht hv hv']

theorem earns_add (hw : ∀ y ∈ A, 0 ≤ w y) (hm : ∀ y ∈ A, w x ≤ w y)
    (ht : T ∈ edge A w L x) (hp : sign T = 1) (hc : T.card = 2)
    (hz : z ∉ insert x T) (hzA : z ∈ A) (hsmall : w x + w z < L) :
    earns w L x (insert z (insert x T)) := by
  have hx := edge_not ht
  have hzt : z ∉ T := fun h => hz (mem_insert_of_mem h)
  refine ⟨mem_insert_of_mem (mem_insert_self ..),?_,?_⟩
  · rw [card_insert_of_notMem hz,card_insert_of_notMem hx,hc]
  intro V hv
  have hv' : V ⊆ insert z T := by
    intro y hy
    rcases mem_insert.mp (edge_sub hv hy) with h|h
    · exact mem_insert.mpr (Or.inl h)
    rcases mem_insert.mp h with rfl|h
    · exact (edge_not hv hy).elim
    exact mem_insert_of_mem h
  by_cases h : V ⊆ T
  · rwa [edge_equal hw hm ht hv h]
  have hzv : z ∈ V := by
    by_contra hzv
    exact h (fun y hy => (mem_insert.mp (hv' hy)).resolve_left (fun e => hzv (e ▸ hy)))
  have hc₁ : V.card < (insert z T).card := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hv',?_⟩
    intro e
    have he : mass w (insert z T) = w z + mass w T := sum_insert hzt
    have he' := (edge_mass hv).1
    rw [e] at he'
    linarith only [(edge_mass ht).2,he',he,hm z hzA]
  rw [card_insert_of_notMem hzt,hc] at hc₁
  have hn := card_pos.mpr (show V.Nonempty from ⟨z,hzv⟩)
  have h₂ : V.card ≠ 1 := by
    intro e
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hzv)
      (show V.card ≤ ({z}:Finset ι).card by simp [e])
    have hv'' := (edge_mass hv).2
    rw [←he,mass,sum_singleton] at hv''
    exact hsmall.not_ge hv''
  rw [sign,show V.card = 2 by omega]
  norm_num

theorem find_credit (hA : 7 ≤ A.card) (hb : 3*L ≤ mass w A) (hu : mass w A < 7*L/2)
    (hw : ∀ y ∈ A, 0 ≤ w y) (hs : ∀ y ∈ A, w y < L)
    (hx : x ∈ A) (hm : ∀ y ∈ A, w x ≤ w y) (ht : T ∈ edge A w L x)
    (hp : sign T = 1) :
    ∃ U ∈ mid w L A, earns w L x U ∧ T ∈ edge U w L x := by
  have hmid := edge_mid hx (hs x hx) hb ht
  have hti : T ⊆ insert x T := subset_insert _ _
  by_cases h3 : 3 ≤ T.card
  · exact ⟨_,hmid,earns_insert hw hm ht hp h3,move_edge ht hti⟩
  have hc : T.card = 2 := by
    have h₀ : T.card ≠ 0 := by
      intro e
      have h := (edge_mass ht).2
      rw [card_eq_zero.mp e,mass,sum_empty,add_zero] at h
      exact (hs x hx).not_ge h
    have h₁ : T.card ≠ 1 := by intro e; norm_num [sign,e] at hp
    omega
  let S := insert x T
  let R := A \ S
  have hS : S ⊆ A := (mem_mid.mp hmid).1
  have hR : R ⊆ A := sdiff_subset
  have hsc : S.card = 3 := by rw [show S = insert x T from rfl,card_insert_of_notMem (edge_not ht),hc]
  have hrc : 4 ≤ R.card := by unfold R; rw [card_sdiff_of_subset hS,hsc]; omega
  obtain ⟨z,hz,hmin⟩ := exists_min_image R w (card_pos.mp (by omega))
  have hza := hR hz
  have hzs : z ∉ S := (mem_sdiff.mp hz).2
  have lower (U : Finset ι) (u : ι) (hU : ∀ y ∈ U, w u ≤ w y) :
      (U.card:ℝ)*w u ≤ mass w U := by
    simpa only [mass,sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=U) (f:=fun _ => w u) (g:=w) hU)
  have h₁ : 7*w x ≤ mass w A := (mul_le_mul_of_nonneg_right
    (show (7:ℝ) ≤ A.card by exact_mod_cast hA) (hw x hx)).trans (lower A x hm)
  have h₂ : 4*w z ≤ mass w R := (mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ R.card by exact_mod_cast hrc) (hw z hza)).trans (lower R z hmin)
  have h₃ := lower S x (fun y hy => hm y (hS hy))
  rw [hsc] at h₃
  norm_num at h₃
  have he : mass w R + mass w S = mass w A := mass_sdiff w hS
  have hsmall : w x + w z < L := by linarith
  have hT : T ⊆ insert z S := hti.trans (subset_insert ..)
  refine ⟨insert z S,?_,earns_add hw hm ht hp hc hzs hza hsmall,move_edge ht hT⟩
  have hsub := insert_subset hza hS
  have htot := mass_sdiff w hsub
  have hu' : mass w (insert z S) = w z + mass w S := sum_insert hzs
  have hsize : mass w S = w x + mass w T := sum_insert (edge_not ht)
  have hl : L ≤ mass w S := (mem_mid.mp hmid).2.1
  exact mem_mid.mpr ⟨hsub,by linarith [hw z hza],by linarith [(edge_mass ht).1]⟩

theorem many_small (hA : 7 ≤ A.card) (hb : 3*L ≤ mass w A) (hu : mass w A < 7*L/2)
    (hw : ∀ y ∈ A, 0 ≤ w y) (hs : ∀ y ∈ A, w y < L) :
    alt w L A ≤ ∑ U ∈ mid w L A, charge w L U := by
  obtain ⟨x,hx,hm⟩ := exists_min_image A w (card_pos.mp (by omega))
  rw [edge_sum hx (hw x hx)]
  calc
    _ ≤ ∑ T ∈ edge A w L x, ∑ U ∈ mid w L A, credit w L x U T := by
      apply sum_le_sum
      intro T ht
      rcases sign_unit T with hp|hp
      · obtain ⟨U,hU,he⟩ := find_credit hA hb hu hw hs hx hm ht hp
        refine le_trans ?_ (single_le_sum (f:=fun V => credit w L x V T)
          (fun _ _ => credit_nonneg ..) hU)
        rw [hp,credit,if_pos he]
      rw [hp]
      exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (sum_nonneg fun _ _ => credit_nonneg ..)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun _ h => credit_bound hw hs x (mem_mid.mp h).1


end RadicalSieve
end
