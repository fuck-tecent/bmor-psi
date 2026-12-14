import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Minorant

noncomputable section
open Finset
namespace RadicalSieve

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {L : ℝ} {A T : Finset ι}

theorem ekr_pairs (A : Finset ι) (ha : A.card = 5) (P : Finset (Finset ι))
    (hp : ∀ T ∈ P, T ⊆ A ∧ T.card = 2)
    (hdis : ∀ T ∈ P, ∀ U ∈ P, ¬ Disjoint T U) : P.card ≤ 4 := by
  let e : Fin A.card ↪ ι := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (univ : Finset (Finset (Fin A.card))).filter fun T => T.map e ∈ P
  have hB : (B : Set (Finset (Fin A.card))).Intersecting := by
    intro T ht U hu hd
    exact hdis _ (mem_filter.mp ht).2 _ (mem_filter.mp hu).2 ((disjoint_map e).mpr hd)
  have h₂ : Set.Sized 2 (B : Set (Finset (Fin A.card))) := by
    intro T ht
    simpa only [card_map] using (hp _ (mem_filter.mp ht).2).2
  have he := erdos_ko_rado hB h₂ (by omega)
  have hm : P ⊆ B.image (fun T => T.map e) := by
    intro T ht
    let S := univ.filter fun i => e i ∈ T
    have eq : S.map e = T := by
      ext y
      constructor
      · intro hy
        obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
        exact (mem_filter.mp hz).2
      · intro hy
        let v : ↥A := ⟨y,(hp T ht).1 hy⟩
        have hv : e (A.equivFin v) = y :=
          congrArg Subtype.val (A.equivFin.symm_apply_apply v)
        exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ hy⟩,hv⟩
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩
  exact (card_le_card hm).trans (card_image_le.trans (he.trans (by rw [ha]; decide)))

theorem small_sum {S : Finset ι} (hs : ∀ x ∈ S, w x < L) :
    mass w S ≤ (S.card:ℝ) * L := by
  simpa only [mass, sum_const, nsmul_eq_mul] using
    (sum_le_sum (s:=S) (f:=w) (g:=fun _ => L) (fun x hx => (hs x hx).le))

theorem singleton_low (hL : 0 < L) (hs : ∀ x ∈ A, w x < L) :
    (low w L A).filter (fun T => T.card = 1) = A.image (fun x => {x}) := by
  ext T
  constructor
  · intro h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    obtain ⟨x,rfl⟩ := card_eq_one.mp he
    exact mem_image.mpr ⟨x,(mem_low.mp ht).1 (mem_singleton_self _),rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_low.mpr ⟨singleton_subset_iff.mpr hx,by simpa [mass] using hs x hx⟩,card_singleton _⟩

theorem alt_of_two (hL : 0 < L) (hs : ∀ x ∈ A, w x < L)
    (hsmall : ∀ T ∈ low w L A, T.card ≤ 2) :
    alt w L A = 1 - (A.card:ℝ) + ((low w L A).filter (fun T => T.card = 2)).card := by
  let B := low w L A
  have he : B.filter (fun T => T = ∅) = {∅} := by
    ext T
    simp only [mem_filter, mem_singleton]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨mem_low.mpr ⟨empty_subset _,by simpa [mass] using hL⟩,rfl⟩
  have h₁ : (B.filter (fun T => T.card = 1)).card = A.card := by
    rw [show B = low w L A from rfl, singleton_low hL hs, card_image_of_injective]
    intro x y h
    simpa using h
  have hh : alt w L A = ∑ T ∈ B, ((if T = ∅ then (1:ℝ) else 0) -
      (if T.card = 1 then (1:ℝ) else 0) + (if T.card = 2 then (1:ℝ) else 0)) := by
    refine sum_congr rfl ?_
    intro T ht
    have h := hsmall T ht
    rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with h₀|h₀|h₀
    · rw [card_eq_zero.mp h₀]
      simp [sign]
    · have hn : T ≠ ∅ := by intro e; rw [e,card_empty] at h₀; omega
      norm_num [sign,hn,h₀]
    · have hn : T ≠ ∅ := by intro e; rw [e,card_empty] at h₀; omega
      norm_num [sign,hn,h₀]
  rw [hh,sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← sum_filter,
      he,sum_singleton,sum_const,h₁,sum_const]
  simp [B]

theorem five_small (hc : A.card = 5) (hb : 3*L ≤ mass w A) (hL : 0 < L)
    (hs : ∀ x ∈ A, w x < L) : alt w L A ≤ 0 := by
  have hcard : ∀ T ∈ low w L A, T.card ≤ 2 := by
    intro T ht
    obtain ⟨ha,hm⟩ := mem_low.mp ht
    by_contra! h
    have hc' : (A \ T).card ≤ 2 := by rw [card_sdiff_of_subset ha]; omega
    have hc'' : ((A \ T).card:ℝ) ≤ 2 := by exact_mod_cast hc'
    have hupper := (small_sum (S:=A \ T) fun x hx => hs x (mem_sdiff.mp hx).1).trans
      (mul_le_mul_of_nonneg_right hc'' hL.le)
    linarith [mass_sdiff w ha]
  let P := (low w L A).filter fun T => T.card = 2
  have hP : ∀ T ∈ P, T ⊆ A ∧ T.card = 2 :=
    fun _ ht => ⟨(mem_low.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have hd : ∀ T ∈ P, ∀ U ∈ P, ¬ Disjoint T U := by
    intro T ht U hu htu
    obtain ⟨hT,hTm⟩ := mem_low.mp (mem_filter.mp ht).1
    obtain ⟨hU,hUm⟩ := mem_low.mp (mem_filter.mp hu).1
    have sub := union_subset hT hU
    have ht' : (A \ (T ∪ U)).card = 1 := by
      rw [card_sdiff_of_subset sub,card_union_of_disjoint htu,(hP T ht).2,(hP U hu).2,hc]
    have he := small_sum (S:=A \ (T ∪ U)) fun x hx => hs x (mem_sdiff.mp hx).1
    rw [ht',Nat.cast_one,one_mul] at he
    have hm : mass w (T ∪ U) = mass w T + mass w U := sum_union htu
    linarith [mass_sdiff w sub]
  rw [alt_of_two hL hs hcard,hc]
  change 1 - ((5:ℕ):ℝ) + (P.card:ℝ) ≤ 0
  norm_num
  exact ekr_pairs A hc P hP hd

end RadicalSieve
end
