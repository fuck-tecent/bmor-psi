import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack010

section PartTailPacking

open Finset TwinSwitch.Sieve
open scoped Classical

namespace Chen1715.Tail

private theorem above_insert_of_le {P : Finset ℝ} {x y : ℝ} (h : y ≤ x) :
    above (insert x P) y = insert x (above P y) := by
  simp [above, Finset.filter_insert, h]

private theorem prefix_insert_le {P : Finset ℝ} {D : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (h : RosserSupport P D) {x : ℝ} (hx : x ∈ P) :
    mass (above P x) + x ≤ D := by
  have hh := h.gapBound hP x hx
  have he : mass (below P x) + mass (above P x) = mass P := by
    simpa only [mass, below, above, not_lt, id_eq] using
      Finset.sum_filter_add_sum_filter_not P (fun y => y < x) id
  linarith only [he, hh]

private theorem mass_insert {x : ℝ} {P : Finset ℝ} (h : x ∉ P) :
    mass (insert x P) = x + mass P := Finset.sum_insert h

private theorem mass_union {P Q : Finset ℝ} (h : Disjoint P Q) :
    mass (P ∪ Q) = mass P + mass Q := Finset.sum_union h

private theorem split_two {P : Finset ℝ} {D A B u v : ℝ}
    (hAB : D ≤ A + B) (hu : u ≤ A) (hv : v ≤ B)
    (hP : ∀ x ∈ P, u + v + mass (above P x) + x ≤ D) :
    ∃ Q R : Finset ℝ, Q ∪ R = P ∧ Disjoint Q R ∧
      u + mass Q ≤ A ∧ v + mass R ≤ B := by
  induction P using Finset.induction_on_max generalizing u v with
  | empty =>
    exact ⟨∅, ∅, by simp, by simp, by simpa using hu, by simpa using hv⟩
  | insert x P hmax ih =>
    have hx : x ∉ P := fun hh => lt_irrefl x (hmax x hh)
    have h₀ : u + v + x + x ≤ D := by
      have he : above (insert x P) x = {x} := by
        rw [above_insert_of_le le_rfl]
        have he : above P x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          have hy := mem_filter.mp hy
          exact (hmax y hy.1).not_ge hy.2
        simp [he]
      have hh := hP x (mem_insert_self _ _)
      rw [he] at hh
      simpa only [mass, sum_singleton] using hh
    have hrest (y : ℝ) (hy : y ∈ P) :
        u + v + x + mass (above P y) + y ≤ D := by
      have hh := hP y (mem_insert_of_mem hy)
      have hx' : x ∉ above P y := fun ha => hx (mem_filter.mp ha).1
      rw [above_insert_of_le (hmax y hy).le, mass_insert hx'] at hh
      linarith only [hh]
    by_cases hqa : u + x ≤ A
    · obtain ⟨Q, R, he, hd, hQ, hR⟩ :=
        ih hqa hv (fun y hy => by linarith only [hrest y hy])
      have hxQ : x ∉ Q := fun h => hx (he ▸ mem_union_left R h)
      have hxR : x ∉ R := fun h => hx (he ▸ mem_union_right Q h)
      refine ⟨insert x Q, R, ?_, ?_, ?_, hR⟩
      · rw [insert_union, he]
      · simpa [disjoint_insert_left, hxR] using hd
      · rw [mass_insert hxQ]; linarith only [hQ]
    · have hrb : v + x ≤ B := by linarith only [hqa, h₀, hAB]
      obtain ⟨Q, R, he, hd, hQ, hR⟩ :=
        ih hu hrb (fun y hy => by linarith only [hrest y hy])
      have hxQ : x ∉ Q := fun h => hx (he ▸ mem_union_left R h)
      have hxR : x ∉ R := fun h => hx (he ▸ mem_union_right Q h)
      refine ⟨Q, insert x R, ?_, ?_, hQ, ?_⟩
      · rw [union_insert, he]
      · simpa [disjoint_insert_right, hxQ] using hd
      · rw [mass_insert hxR]; linarith only [hR]

theorem rosser_split_two {P : Finset ℝ} {D A B : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (h : RosserSupport P D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : D ≤ A + B) :
    ∃ Q R : Finset ℝ, Q ∪ R = P ∧ Disjoint Q R ∧ mass Q ≤ A ∧ mass R ≤ B := by
  obtain ⟨Q, R, he, hd, hQ, hR⟩ :=
    split_two (P := P) hAB hA hB (fun x hx => by simpa using prefix_insert_le hP h hx)
  exact ⟨Q, R, he, hd, by simpa using hQ, by simpa using hR⟩

private theorem bounded_subset {P : Finset ℝ} {c w : ℝ}
    (hw : 0 ≤ w) (hc : 2*w ≤ c)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x ≤ c) (hm : w ≤ mass P) :
    ∃ R ⊆ P, w ≤ mass R ∧ mass R ≤ c := by
  by_cases hx : ∃ x ∈ P, w ≤ x
  · obtain ⟨x, hx, hxw⟩ := hx
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simpa using hxw, by simpa using (hP x hx).2⟩
  · have hg : GapBound P w := by
      intro x hxp
      have hlt : x < w := by
        by_contra! hge
        exact hx ⟨x,hxp,hge⟩
      have hn : 0 ≤ mass (below P x) := sum_nonneg fun y hy => (hP y (mem_filter.mp hy).1).1
      linarith only [hlt, hn]
    obtain ⟨R,hR,hlo,hhi⟩ :=
      exists_mass_in_Icc hw (fun x hx => (hP x hx).1) hg hw hm
    exact ⟨R,hR,hlo,by linarith only [hhi,hc]⟩

private theorem above_filter_min {P H : Finset ℝ} {C : ℝ}
    (hH : H = P.filter fun x => C < x) (hne : H.Nonempty) :
    above P (H.min' hne) = H := by
  let x := H.min' hne
  have hxH : x ∈ H := min'_mem H hne
  have hx : C < x := (mem_filter.mp (hH ▸ hxH)).2
  ext y
  simp only [above, mem_filter]
  exact ⟨fun hy => hH ▸ mem_filter.mpr ⟨hy.1,hx.trans_le hy.2⟩,
    fun hy => ⟨(mem_filter.mp (hH ▸ hy)).1, min'_le H y hy⟩⟩

private theorem above_remove_min {P H : Finset ℝ} {x : ℝ}
    (he : above P x = H)
    (hne : (H.erase x).Nonempty) :
    above P ((H.erase x).min' hne) = H.erase x := by
  let y := (H.erase x).min' hne
  have hy : y ∈ H.erase x := min'_mem _ _
  have hxy : x < y := lt_of_le_of_ne
    (mem_filter.mp (he ▸ (mem_erase.mp hy).2)).2 (mem_erase.mp hy).1.symm
  ext z
  simp only [above, mem_filter, mem_erase]
  constructor
  · rintro ⟨hz,hyz⟩
    exact ⟨(hxy.trans_le hyz).ne', he ▸ mem_filter.mpr ⟨hz,hxy.le.trans hyz⟩⟩
  · rintro ⟨hz,hzH⟩
    exact ⟨(mem_filter.mp (he ▸ hzH)).1, min'_le _ _ (mem_erase.mpr ⟨hz,hzH⟩)⟩

private theorem above_max_bound {P : Finset ℝ} {D : ℝ} (h : RosserSupport P D)
    {x : ℝ} (hx : x ∈ P) : x ≤ D/3 := by
  let y := P.max' ⟨x,hx⟩
  have hy : y ∈ P := max'_mem _ _
  have he : above P y = {y} := by
    ext z
    simp only [above, mem_filter, mem_singleton]
    constructor
    · intro hz
      exact (le_max' _ _ hz.1).antisymm hz.2
    · rintro rfl
      exact ⟨hy, le_rfl⟩
  have hy' := h y hy (by rw [he,card_singleton]; decide)
  simp only [he, mass, sum_singleton] at hy'
  linarith only [hy',le_max' _ _ hx]

private theorem odd_prefix_min_bound {P H : Finset ℝ} {D x : ℝ}
    (h : RosserSupport P D) (he : above P x = H) (hx : x ∈ H)
    (ho : Odd H.card) :
    ((H.card : ℝ) + 2) * x ≤ D := by
  have hx' : x ∈ P := (mem_filter.mp (he ▸ hx)).1
  have hs := h x hx' (he ▸ ho)
  rw [he] at hs
  have hc : (H.card : ℝ) * x ≤ mass H := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => (mem_filter.mp (he ▸ hy)).2
  linarith only [hc,hs]

private theorem ncard_heavy {P : Finset ℝ} {D C : ℝ} {k : ℕ}
    (h : RosserSupport P D) (hk : Odd k) (hc : 0 ≤ C)
    (hDC : D ≤ ((k : ℝ)+2)*C) :
    (P.filter fun x => C < x).card < k := by
  let H := P.filter fun x => C < x
  by_contra! hn
  change k ≤ H.card at hn
  have hne : H.Nonempty := card_pos.mp (hk.pos.trans_le hn)
  let x := H.min' hne
  have hx : x ∈ H := min'_mem _ _
  have hxC : C < x := (mem_filter.mp hx).2
  have he : above P x = H := above_filter_min rfl hne
  rcases Nat.even_or_odd H.card with heven | hodd
  · have hlt : k < H.card := lt_of_le_of_ne hn fun hh => (Nat.not_even_iff_odd.mpr hk) (hh ▸ heven)
    have hcard : (H.erase x).card = H.card - 1 := card_erase_of_mem hx
    have hge : k ≤ (H.erase x).card := by omega
    have hne' : (H.erase x).Nonempty := card_pos.mp (hk.pos.trans_le hge)
    let y := (H.erase x).min' hne'
    have hy : y ∈ H.erase x := min'_mem _ _
    have hyC : C < y := (mem_filter.mp (mem_erase.mp hy).2).2
    have he' := above_remove_min he hne'
    have ho : Odd (H.erase x).card := by
      obtain ⟨m,hm⟩ := heven
      exact ⟨m-1, by omega⟩
    have hnum := odd_prefix_min_bound h he' hy ho
    have hge' : (k : ℝ) ≤ (H.erase x).card := by exact_mod_cast hge
    nlinarith only [hnum, hDC,
      mul_le_mul_of_nonneg_right hge' (show 0 ≤ y by linarith only [hc, hyC]),
      mul_lt_mul_of_pos_left hyC (show 0 < (k:ℝ)+2 by positivity)]
  · have hnum := odd_prefix_min_bound h he hx hodd
    have hn' : (k:ℝ) ≤ H.card := by exact_mod_cast hn
    nlinarith only [hnum, hDC,
      mul_le_mul_of_nonneg_right hn' (show 0 ≤ x by linarith only [hc, hxC]),
      mul_lt_mul_of_pos_left hxC (show 0 < (k:ℝ)+2 by positivity)]

private theorem heavy_seed {P : Finset ℝ} {D A B R C : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (h : RosserSupport P D)
    (hA : 2*D/3 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAR : D ≤ A+R)
    (hbig : D/5 ≤ C ∨ D/7 ≤ C ∧ R/2 ≤ C ∧ D/5 ≤ B) :
    ∃ Q S : Finset ℝ, Q ∪ S = (P.filter fun x => C < x) ∧ Disjoint Q S ∧
      mass Q ≤ A ∧ mass S ≤ B := by
  let H := P.filter fun x => C < x
  have hmax (y : ℝ) (hy : y ∈ H) : y ≤ D/3 := above_max_bound h (mem_filter.mp hy).1
  by_cases hsmall : H.card ≤ 2
  · refine ⟨H,∅,by simp [H],by simp,?_,by simpa using hB⟩
    have hh : mass H ≤ (H.card : ℝ) * (D/3) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hmax
    have hn : (H.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have := mul_le_mul_of_nonneg_right hn (by linarith only [hD] : 0 ≤ D/3)
    linarith only [hh,this,hA]
  have h₃ : 3 ≤ H.card := by omega
  have hne : H.Nonempty := card_pos.mp (by omega)
  rcases hbig with hdc | ⟨hdc,hRC,hDB⟩
  · have hn := ncard_heavy h (by decide : Odd 3) hC (by push_cast; linarith only [hdc])
    change H.card < 3 at hn
    omega
  have hc := ncard_heavy h (by decide : Odd 5) hC (by push_cast; linarith only [hdc])
  change H.card < 5 at hc
  let x := H.min' hne
  have hx : x ∈ H := min'_mem _ _
  have hxC : C < x := (mem_filter.mp hx).2
  have he : above P x = H := above_filter_min rfl hne
  by_cases hcard : H.card = 3
  · refine ⟨H, ∅, by simp [H], by simp, ?_, by simpa using hB⟩
    have hR := h x (mem_filter.mp hx).1 (by rw [he, hcard]; decide)
    rw [he] at hR
    linarith only [hR, hxC, hRC, hAR]
  have hcard₄ : H.card = 4 := by omega
  let K := H.erase x
  have hcard₃ : K.card = 3 := by
    dsimp [K]
    rw [card_erase_of_mem hx,hcard₄]
  have hK : K.Nonempty := card_pos.mp (by omega)
  let y := K.min' hK
  have hy : y ∈ K := min'_mem _ _
  have he' : above P y = K := above_remove_min he hK
  have hxy := min'_le H y (mem_erase.mp hy).2
  have hR := h y (mem_filter.mp (mem_erase.mp hy).2).1 (by rw [he',hcard₃]; decide)
  rw [he'] at hR
  have hyD := odd_prefix_min_bound h he' hy (by rw [hcard₃]; decide)
  rw [hcard₃] at hyD
  refine ⟨K,{x},?_,?_,?_,?_⟩
  · rw [union_singleton, insert_erase hx]
  · exact disjoint_singleton_right.mpr (notMem_erase _ _)
  · linarith only [hR,hxy,hxC,hRC,hAR]
  · simp only [mass,sum_singleton]
    push_cast at hyD
    linarith only [hyD,hxy,hDB]

theorem rosser_split_three {P : Finset ℝ} {D A B R C : ℝ}
    (hP : ∀ x ∈ P, 0 ≤ x) (h : RosserSupport P D)
    (hA : 2*D/3 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hAR : D ≤ A+R) (hBR : B ≤ R) (hRC : 2*(R-B) ≤ C)
    (hbig : D/5 ≤ C ∨ D/7 ≤ C ∧ R/2 ≤ C ∧ D/5 ≤ B) :
    ∃ Q₁ R₁ S₁ : Finset ℝ, Q₁ ∪ (R₁ ∪ S₁) = P ∧
      Disjoint Q₁ (R₁ ∪ S₁) ∧ Disjoint R₁ S₁ ∧
      mass Q₁ ≤ A ∧ mass S₁ ≤ B ∧ mass R₁ + mass S₁ ≤ R ∧ mass R₁ ≤ C := by
  let H := P.filter fun x => C < x
  let L := P \ H
  obtain ⟨Q₀,S₀,hH,hd,hQ₀,hS₀⟩ := heavy_seed hP h hA hB hC hD hAR hbig
  change Q₀ ∪ S₀ = H at hH
  have hQ₀H : Q₀ ⊆ H := fun x hx => hH ▸ mem_union_left S₀ hx
  have hS₀H : S₀ ⊆ H := fun x hx => hH ▸ mem_union_right Q₀ hx
  have hLH : Disjoint L H := sdiff_disjoint
  have hbound (x : ℝ) (hx : x ∈ L) :
      mass Q₀ + mass S₀ + mass (above L x) + x ≤ D := by
    have hxC : x ≤ C := by
      by_contra! hn
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    have he : above P x = H ∪ above L x := by
      ext y
      simp only [above, H, L, mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hy,hxy⟩
        by_cases hyC : C < y
        · exact Or.inl ⟨hy,hyC⟩
        · exact Or.inr ⟨⟨hy,fun h => hyC h.2⟩,hxy⟩
      · rintro (⟨hy,hyC⟩ | ⟨⟨hy,_⟩,hxy⟩)
        · exact ⟨hy,hxC.trans hyC.le⟩
        · exact ⟨hy,hxy⟩
    have hd' : Disjoint H (above L x) := hLH.symm.mono_right (filter_subset _ _)
    have hros := prefix_insert_le hP h (mem_sdiff.mp hx).1
    rw [he, mass_union hd', ← hH, mass_union hd] at hros
    exact hros
  obtain ⟨Q,V,hQV,hdQV,hQ,hV⟩ := split_two hAR hQ₀ (hS₀.trans hBR) hbound
  have hQL : Q ⊆ L := fun x hx => hQV ▸ mem_union_left V hx
  have hVL : V ⊆ L := fun x hx => hQV ▸ mem_union_right Q hx
  have hVsmall (x : ℝ) (hx : x ∈ V) : 0 ≤ x ∧ x ≤ C := by
    have hxL := mem_sdiff.mp (hVL hx)
    exact ⟨hP x hxL.1, le_of_not_gt fun hxC => hxL.2 (mem_filter.mpr ⟨hxL.1,hxC⟩)⟩
  let w := max 0 (mass S₀ + mass V - B)
  have hV₀ : 0 ≤ mass V := sum_nonneg fun x hx => (hVsmall x hx).1
  have hw : 0 ≤ w := le_max_left _ _
  have hwC : 2*w ≤ C := by
    dsimp [w]
    rcases le_or_gt (mass S₀ + mass V - B) 0 with hn | hp
    · rw [max_eq_left hn]; linarith only [hC]
    · rw [max_eq_right hp.le]; linarith only [hV,hRC]
  have hwV : w ≤ mass V := max_le hV₀ (by linarith only [hS₀])
  obtain ⟨W,hWV,hwW,hWC⟩ := bounded_subset hw hwC hVsmall hwV
  have hS₀V : Disjoint S₀ V := hLH.symm.mono hS₀H hVL
  have hQ₀Q : Disjoint Q₀ Q := hLH.symm.mono hQ₀H hQL
  have hS₀diff : Disjoint S₀ (V \ W) := hS₀V.mono_right sdiff_subset
  have hm := Finset.sum_sdiff (f := fun x : ℝ => x) hWV
  refine ⟨Q₀ ∪ Q,W,S₀ ∪ (V \ W),?_,?_,?_,?_,?_,?_,hWC⟩
  · ext x
    have hP' : P = H ∪ L := by
      rw [union_comm, sdiff_union_of_subset (filter_subset _ _)]
    have hWV' := @hWV x
    have hh := Finset.ext_iff.mp hH x
    have hv := Finset.ext_iff.mp hQV x
    rw [hP']
    simp only [mem_union, mem_sdiff] at hh hv ⊢
    tauto
  · apply disjoint_left.mpr
    intro x hx hxV
    rcases mem_union.mp hx with hxQ₀ | hxQ
    · rcases mem_union.mp hxV with hxW | hxS
      · exact (disjoint_left.mp (hLH.symm.mono hQ₀H hVL)) hxQ₀ (hWV hxW)
      · rcases mem_union.mp hxS with hxS₀ | hxV'
        · exact disjoint_left.mp hd hxQ₀ hxS₀
        · exact (disjoint_left.mp (hLH.symm.mono hQ₀H hVL)) hxQ₀ (mem_sdiff.mp hxV').1
    · rcases mem_union.mp hxV with hxW | hxS
      · exact disjoint_left.mp hdQV hxQ (hWV hxW)
      · rcases mem_union.mp hxS with hxS₀ | hxV'
        · exact (disjoint_left.mp (hLH.mono hQL hS₀H)) hxQ hxS₀
        · exact disjoint_left.mp hdQV hxQ (mem_sdiff.mp hxV').1
  · exact disjoint_union_right.mpr ⟨hS₀V.symm.mono_left hWV, disjoint_sdiff⟩
  · rw [mass_union hQ₀Q]; exact hQ
  · rw [mass_union hS₀diff]
    have hw' : mass S₀ + mass V - B ≤ w := le_max_right _ _
    change mass (V \ W) + mass W = mass V at hm
    linarith only [hm,hw',hwW]
  · rw [mass_union hS₀diff]
    change mass (V \ W) + mass W = mass V at hm
    linarith only [hm,hV]

end Chen1715.Tail

end PartTailPacking

section PartTailBox

open Finset Dyadic2k.RI TwinSwitch TwinSwitch.Sieve
open scoped BigOperators Classical

namespace Chen1715.Tail

noncomputable section

 
def HasPacking (t θ : ℝ) : Prop :=
  ∀ P : Finset ℝ, (∀ x ∈ P, 0 ≤ x) → RosserSupport P θ →
    ∃ A B C : Finset ℝ, A ∪ (B ∪ C) = P ∧ Disjoint A (B ∪ C) ∧ Disjoint B C ∧
      AnalyticShape tailSlack t (mass A) (mass B) (mass C) ∧
      t + mass A + tailSlack/50 ≤ 9839/10000

private theorem primeExp_nonneg {X : ℝ} {p : ℕ} (hX : 1 < X) (hp : 0 < p) :
    0 ≤ primeExp X p := by
  apply div_nonneg (Real.log_nonneg _) (Real.log_pos hX).le
  exact_mod_cast hp

private theorem primeExp_sum {X : ℝ} (hX : 1 < X) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    mass (P.image (primeExp X)) = primeExp X (P.prod id) := by
  classical
  have hinj := (primeExp_strict hX).injOn.mono (show (P : Set ℕ) ⊆ Set.Ioi 0 from hP)
  unfold mass
  rw [Finset.sum_image hinj]
  simp only [primeExp, ← Finset.sum_div, Nat.cast_prod, id_eq]
  congr 1
  exact (Real.log_prod fun p hp => by exact_mod_cast (hP p hp).ne').symm

private theorem primeExp_le_iff {X a : ℝ} {n : ℕ} (hX : 1 < X) (hn : 0 < n) :
    primeExp X n ≤ a ↔ (n : ℝ) ≤ X ^ a := by
  unfold primeExp
  rw [div_le_iff₀ (Real.log_pos hX), ← Real.log_rpow (by linarith : 0 < X)]
  exact Real.log_le_log_iff (by exact_mod_cast hn) (by positivity)

private theorem finset_log_column {X : ℝ} (hX : 1 < X) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) (A : Finset ℝ) (hA : A ⊆ P.image (primeExp X)) :
    let Q := P.filter (fun p => primeExp X p ∈ A)
    Q.image (primeExp X) = A ∧
    ((Q.prod id : ℕ) : ℝ) ≤ X ^ (mass A) := by
  classical
  intro Q
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have he : Q.image (primeExp X) = A := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hp).2
    · intro hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hA hy)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hy⟩, rfl⟩
  refine ⟨he, ?_⟩
  have hh := primeExp_sum hX Q hQ
  rw [he] at hh
  exact (primeExp_le_iff hX (Finset.prod_pos hQ)).mp hh.symm.le

private theorem cutBox_product_bound {r : ℕ} {P : Finset ℕ} {j : Fin r → ℕ} {cut : ℝ}
    {x : Fin r → ℕ} (hx : x ∈ Fintype.piFinset (cutPrimeBox P j cut))
    (hpos : ∀ p ∈ P, 0 < p) (S : Finset (Fin r)) :
    (∏ i ∈ S, binEnd (j i)) ≤ 2 ^ S.card * ∏ i ∈ S, x i := by
  have hx' (i : Fin r) := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)
  calc
    _ ≤ ∏ i ∈ S, 2 * x i := by
      apply Finset.prod_le_prod
      intro i _
      have hb := Finset.mem_filter.mp (hx' i).1
      have hxp := hpos _ hb.1
      have hj : Nat.log 2 (x i) = j i := hb.2
      unfold binEnd
      rw [← hj, pow_succ, mul_comm (2 ^ Nat.log 2 (x i))]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hxp.ne')
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem prunedBox_exact {r X D : ℕ} {P : Finset ℕ} (j : Fin r → ℕ) (cut : ℝ)
    (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X) (hP : ∀ p ∈ P, 0 < p ∧ p ≤ X) (n : ℕ) :
    prunedBoxCount P j D cut n = maskedPrimeBox (cutPrimeBox P j cut)
      (rowCutoff X D (rosserGridScale X r)) (rowCoordinate X (rosserGridScale X r) true) n := by
  classical
  unfold prunedBoxCount maskedPrimeBox
  apply Finset.sum_congr rfl
  intro x hx
  have hxm (i : Fin r) : x i ∈ P :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).1
  have hgrid : (r + 4) * D ≤ rosserGridScale X r := by unfold rosserGridScale; gcongr; omega
  have he := rosser_rows_iff (by omega : 0 < X) hD hgrid true x (fun k => hP _ (hxm k))
  by_cases hcut : tupleRosserCut D true x
  · rw [prod_eq_one (fun k _ => ite_eq_left (he.mp hcut k)), one_mul]
    by_cases hn : n = ∏ i, x i <;> simp [hcut, hn, eq_comm]
  · obtain ⟨k, hk⟩ := not_forall.mp (fun hs => hcut (he.mpr hs))
    rw [prod_eq_zero (mem_univ k) (ite_eq_right hk), zero_mul]
    simp [hcut]

theorem wide_prime_partition {X t : ℝ} {D : ℕ} {θ : ℝ} {P : Finset ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ θ)
    (hpack : HasPacking t θ)
    (hP : ∀ p ∈ P, 0 < p) (hR : BuchstabSwitching.DPlus (D : ℝ) P) :
    ∃ (A B C : Finset ℕ) (q r s : ℝ), A ∪ (B ∪ C) = P ∧
      Disjoint A (B ∪ C) ∧ Disjoint B C ∧ AnalyticShape tailSlack t q r s ∧ t + q + tailSlack/50 ≤ 9839/10000 ∧
      ((A.prod id : ℕ) : ℝ) ≤ X ^ q ∧ ((B.prod id : ℕ) : ℝ) ≤ X ^ r ∧
      ((C.prod id : ℕ) : ℝ) ≤ X ^ s := by
  classical
  let M := P.image (primeExp X)
  obtain ⟨hpos, hm, hr⟩ := prime_rosser_support hX hD hDa hP hR
  obtain ⟨A, B, C, hU, hAB, hBC, hg, htq⟩ := hpack M hpos hr
  have hmA : A ⊆ M := fun x hx => hU ▸ Finset.mem_union_left _ hx
  have hmB : B ⊆ M := fun x hx => hU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hx)
  have hmC : C ⊆ M := fun x hx => hU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have ha := (finset_log_column hX hP A hmA).2
  have hb := (finset_log_column hX hP B hmB).2
  have hc := (finset_log_column hX hP C hmC).2
  refine ⟨P.filter (fun p => primeExp X p ∈ A), P.filter (fun p => primeExp X p ∈ B),
    P.filter (fun p => primeExp X p ∈ C), mass A, mass B, mass C,
    ?_, ?_, ?_, hg, htq, ha, hb, hc⟩
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hx | hx | hx) <;> exact hx.1
    · intro hx
      have hx' : primeExp X x ∈ A ∪ (B ∪ C) := by rw [hU]; exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_union.mp hx' with hA | hBC'
      · exact Or.inl ⟨hx, hA⟩
      rcases Finset.mem_union.mp hBC' with hB | hC
      · exact Or.inr (Or.inl ⟨hx, hB⟩)
      · exact Or.inr (Or.inr ⟨hx, hC⟩)
  · rw [Finset.disjoint_left] at hAB ⊢
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hAB hx' (Finset.mem_union_left _ (Finset.mem_filter.mp hy).2)
    · exact hAB hx' (Finset.mem_union_right _ (Finset.mem_filter.mp hy).2)
  · rw [Finset.disjoint_left] at hBC ⊢
    exact fun x hx hy => hBC (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

private theorem legal_scale_shift {t q r s : ℝ}
    (h : AnalyticShape tailSlack t q r s) :
    AnalyticShape (tailSlack / 2) t (q + tailSlack/100) (r + tailSlack/100) (s + tailSlack/100) := by
  have hδ : 0 < tailSlack := by norm_num [tailSlack]
  obtain ⟨hq, hr, hs, h₁, h₂, h₃, h₄⟩ := h
  constructor <;> linarith

private theorem column_cushion {X a : ℝ} {p B : ℕ}
    (hX : 1 < X) (hp : (p : ℝ) ≤ X ^ a) (hB : (B : ℝ) ≤ X ^ (tailSlack / 100)) :
    B * p ≤ ⌊X ^ (a + tailSlack / 100)⌋₊ := by
  apply Nat.le_floor
  push_cast
  rw [Real.rpow_add (by positivity : 0 < X)]
  simpa only [mul_comm] using mul_le_mul hB hp (Nat.cast_nonneg _) (by positivity)

theorem wide_cut_box_ranges {r D seedSize : ℕ} {X t cut : ℝ} {θ : ℝ}
    {P : Finset ℕ} {j : Fin r → ℕ} {x : Fin r → ℕ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDa : (D : ℝ) ≤ X ^ θ)
    (hpack : HasPacking t θ)
    (hP : ∀ p ∈ P, p.Prime) (hx : x ∈ Fintype.piFinset (cutPrimeBox P j cut))
    (hxlegal : tupleRosserCut D true x)
    (hseed : ((seedSize * 2^r : ℕ) : ℝ) ≤ X ^ (tailSlack/100)) (hseedpos : 1 ≤ seedSize) :
    ∃ (L R S : Finset (Fin r)) (q a b : ℝ),
      L ∪ (R ∪ S) = univ ∧ Disjoint L (R ∪ S) ∧ Disjoint R S ∧
      AnalyticShape (tailSlack/2) t q a b ∧ t + q + (tailSlack/2)/100 ≤ 9839/10000 ∧
      seedSize * (∏ v ∈ L, binEnd (j v)) ≤ ⌊X^q⌋₊ ∧
      (∏ v ∈ R, binEnd (j v)) ≤ ⌊X^a⌋₊ ∧
      (∏ v ∈ S, binEnd (j v)) ≤ ⌊X^b⌋₊ := by
  classical
  have hm (k : Fin r) : x k ∈ P :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx k)).1).1
  have hp (k : Fin r) : (x k).Prime := hP _ (hm k)
  have hPP : ∀ p ∈ tuplePrimes x, 0 < p := by
    intro p h
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact (hp k).pos
  have hDP : BuchstabSwitching.DPlus (D : ℝ) (tuplePrimes x) := by
    apply (WeakChen17693.DPlus_iff_upperRosser D hD _).mpr
    have hh := (tuple_rosser_admissibility true hxlegal.1 hp).mp hxlegal
    simpa only [tuplePrimes, Finset.prod_image hxlegal.1.injective.injOn, id_eq, ite_true] using hh
  obtain ⟨A, B, C, q, a, b, hU, hLR, hRS, hshape, htq, hA, hB, hC⟩ :=
    wide_prime_partition hX hD hDa hpack hPP hDP
  let L := univ.filter fun k => x k ∈ A
  let R := univ.filter fun k => x k ∈ B
  let S := univ.filter fun k => x k ∈ C
  have hL : L.image x = A := by
    ext p
    simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_left _ hp'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hR : R.image x = B := by
    ext p
    simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hp')
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hS : S.image x = C := by
    ext p
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hp'
      have hh : p ∈ tuplePrimes x := hU ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hp')
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨k, hp', rfl⟩
  have hPprod (D₀ : Finset (Fin r)) : ((∏ v ∈ D₀, x v : ℕ) : ℝ) =
      (((D₀.image x).prod id : ℕ) : ℝ) := by
    rw [Finset.prod_image hxlegal.1.injective.injOn]
    rfl
  have hbound (I : Finset (Fin r)) :
      (∏ v ∈ I, binEnd (j v)) ≤ 2^r * ∏ v ∈ I, x v := by
    refine (cutBox_product_bound hx (fun _ h => (hP _ h).pos) I).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by
      simpa using Finset.card_le_univ I))
  have hseed' : (((2^r : ℕ)) : ℝ) ≤ X ^ (tailSlack / 100) := by
    exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (2^r) (by omega : 0 < seedSize)) hseed
  refine ⟨L,R,S,q+tailSlack/100,a+tailSlack/100,b+tailSlack/100, ?_, ?_, ?_,
    legal_scale_shift hshape, (by linarith [show 0 ≤ tailSlack by norm_num [tailSlack]]), ?_, ?_, ?_⟩
  · ext k
    have hk : x k ∈ A ∪ (B ∪ C) := hU.symm ▸ Finset.mem_image_of_mem x (mem_univ k)
    simpa [L, R, S] using hk
  · rw [Finset.disjoint_left] at hLR ⊢
    intro k hk hh
    rcases Finset.mem_union.mp hh with hk' | hk'
    · exact hLR (Finset.mem_filter.mp hk).2 (Finset.mem_union_left _ (Finset.mem_filter.mp hk').2)
    · exact hLR (Finset.mem_filter.mp hk).2 (Finset.mem_union_right _ (Finset.mem_filter.mp hk').2)
  · rw [Finset.disjoint_left] at hRS ⊢
    exact fun k hk hk' => hRS (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hk').2
  · refine (Nat.mul_le_mul_left seedSize (hbound L)).trans ?_
    rw [← mul_assoc]
    exact column_cushion hX (by rw [hPprod, hL]; exact hA) hseed
  · exact (hbound R).trans (column_cushion hX (by rw [hPprod, hR]; exact hB) hseed')
  · exact (hbound S).trans (column_cushion hX (by rw [hPprod, hS]; exact hC) hseed')

theorem wide_pruned_box_complex {r X D seedSize K : ℕ} {P : Finset ℕ} (j : Fin r → ℕ)
    {t cut : ℝ} {θ : ℝ} (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hDa : (D : ℝ) ≤ (X : ℝ)^θ) (hpack : HasPacking t θ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X)
    (hseedSize : ((seedSize * 2^r : ℕ) : ℝ) ≤ (X : ℝ)^(tailSlack/100)) (hseedpos : 1 ≤ seedSize)
    (hbox : ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x)
    (seed : ArithmeticFunction ℂ) (hseed : ∀ n, seedSize < n → seed n = 0)
    (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ)^K) :
    let Ω := RosserRow r → ZMod (rosserGridModulus X r)
    ∃ (q a b : ℝ) (W : Ω → ℂ) (α β γ : Ω → ArithmeticFunction ℂ),
      AnalyticShape (tailSlack/2) t q a b ∧ t + q + (tailSlack/2)/100 ≤ 9839/10000 ∧
      (∑ j, ‖W j‖) ≤ (3 + 2 * Real.log (rosserGridModulus X r)) ^ Fintype.card (RosserRow r) ∧
      (∀ j n, ‖α j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1) ∧
        ‖β j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1) ∧
        ‖γ j n‖ ≤ (n.divisors.card : ℝ) ^ (K + r + 1)) ∧
      (∀ j n, (⌊(X : ℝ)^q⌋₊ < n → α j n = 0) ∧
        (⌊(X : ℝ)^a⌋₊ < n → β j n = 0) ∧ (⌊(X : ℝ)^b⌋₊ < n → γ j n = 0)) ∧
      (∀ j n p, p.Prime → p ∣ n → (β j n ≠ 0 ∨ γ j n ≠ 0) → p ∈ P) ∧
      ∀ n, (∑ d ∈ n.divisors, seed d * prunedBoxCount P j D cut (n / d)) =
        ∑ j, W j * (α j * β j * γ j) n := by
  classical
  intro Ω
  obtain ⟨x, hx, hxlegal⟩ := hbox
  obtain ⟨L, R, S, q, a, b, hU, hLR, hRS, hshape, htq, hl, hr, hs⟩ :=
    wide_cut_box_ranges (by exact_mod_cast hX) hD hDa hpack (fun p hp => (hP p hp).1)
      hx hxlegal hseedSize hseedpos
  let U := rosserGridScale X r
  have hgrid := rosser_grid_size (r := r) hX hD hDX true
  have hP₀ (i : Fin r) (p : ℕ) (hp : p ∈ cutPrimeBox P j cut i) : p.Prime ∧ p ≤ X :=
    hP p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hB (i : Fin r) (p : ℕ) (hp : p ∈ cutPrimeBox P j cut i) : p.Prime ∧ p ≤ binEnd (j i) := by
    refine ⟨(hP₀ i p hp).1, ?_⟩
    have hb : Nat.log 2 p = j i := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    unfold binEnd
    rw [← hb]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p).le
  obtain ⟨W, α, β, γ, hw, hbound, hsupport, hrough, heq⟩ :=
    masked_prime_box_trilinear (cutPrimeBox P j cut) (rowCutoff X D U) (rowCoordinate X U true)
      (fun i => binEnd (j i)) seed L R S hU hLR hRS hB hseed hseedBound hl hr hs hgrid.1
      (fun y hy => hgrid.2 y (fun v =>
        let h := hP₀ v (y v) (Fintype.mem_piFinset.mp hy v)
        ⟨h.1.pos, h.2⟩))
  refine ⟨q, a, b, W, α, β, γ, hshape, htq, hw, hbound, hsupport, ?_, ?_⟩
  · intro k n p hp hpd hn
    obtain ⟨i, hi⟩ := hrough k n p hp hpd hn
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  · intro n
    simp only [prunedBox_exact j cut hX hD hDX (fun p hp => ⟨(hP p hp).1.pos, (hP p hp).2⟩)]
    exact heq n

end
end Chen1715.Tail

end PartTailBox

section PartTailPolicy

open Finset TwinSwitch TwinSwitch.Sieve
open scoped Classical

namespace Chen1715.Tail

section Policy

variable {K : Type*} [Field K] [LinearOrder K]

def policySlack : K := 1 / 40000000
def shortCap (a b : K) : K := min (a - policySlack) (9839/10000 - b - policySlack/50)
def thirdCap (b : K) : K := 1 - 2*b - policySlack
def firstBudget (a b : K) : K := 2 - b - shortCap a b - 2*policySlack
def secondBudget (a b : K) : K := 4 - 4*b - 2*shortCap a b - 4*policySlack

def secondOnly (a b : K) : K := min (firstBudget a b/8) (secondBudget a b/10)
def thirdOnly (a b : K) : K := min (thirdCap b) (min (firstBudget a b/7) (secondBudget a b/9))

def jointBudget (a b : K) : K :=
  min ((firstBudget a b + 2*thirdCap b)/9) ((secondBudget a b + 2*thirdCap b)/11)

def afterTwo (a b : K) : K :=
  min (jointBudget a b)
    (min ((5*firstBudget a b-shortCap a b)/36) ((5*secondBudget a b-shortCap a b)/46))

def afterFour (a b : K) : K :=
  min (jointBudget a b)
    (min (min ((7*firstBudget a b-shortCap a b)/50) ((7*secondBudget a b-shortCap a b)/64))
      (min (min (2*firstBudget a b/15) (2*secondBudget a b/19)) (5*thirdCap b-shortCap a b)))

def policyLevel (a b : K) : K :=
  max (max (shortCap a b + secondOnly a b) (shortCap a b + thirdOnly a b))
    (max (if thirdCap b ≤ afterTwo a b then shortCap a b + afterTwo a b else 0)
      (if thirdCap b ≤ afterFour a b then shortCap a b + afterFour a b else 0))

end Policy

private theorem shape_of_caps {a b t R C q r s : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hq : q ≤ shortCap a b) (hs : s ≤ thirdCap b) (hrs : r+s ≤ R) (hr : r ≤ C)
    (hF : 7*R+C ≤ firstBudget a b) (hG : 9*R+C ≤ secondBudget a b) :
    AnalyticShape tailSlack t q r s ∧ t+q+tailSlack/50 ≤ 9839/10000 := by
  have he : (policySlack : ℝ) = tailSlack := rfl
  have hqa := hq.trans (min_le_left (a-(policySlack:ℝ)) (9839/10000-b-policySlack/50))
  have hqb := hq.trans (min_le_right (a-(policySlack:ℝ)) (9839/10000-b-policySlack/50))
  simp only [firstBudget, secondBudget, thirdCap, he] at hF hG hs
  rw [he] at hqa hqb
  exact ⟨⟨hq0,hr0,hs0,by linarith only [hqa,hat],by linarith only [hs,htb],
      by linarith only [hF,htb,hq,hrs,hr],by linarith only [hG,htb,hq,hrs,hr]⟩,
    by linarith only [hqb,htb]⟩

private theorem secondOnly_pack {a b t D : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 ≤ shortCap a b) (hb : 0 ≤ thirdCap b)
    (hF : 0 ≤ firstBudget a b) (hG : 0 ≤ secondBudget a b)
    (h : D ≤ shortCap a b + secondOnly a b) : HasPacking t D := by
  intro P hP hR
  obtain ⟨Q,R,he,hd,hQ,hR'⟩ := rosser_split_two hP hR ha
    (show 0 ≤ secondOnly a b from le_min (by linarith only [hF]) (by linarith only [hG])) h
  have hRf : secondOnly a b ≤ firstBudget a b / 8 := min_le_left .. 
  have hRg : secondOnly a b ≤ secondBudget a b / 10 := min_le_right ..
  have hshape := shape_of_caps (r := mass R) (s := 0) hat htb
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_left R hx))
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_right Q hx))
    le_rfl hQ hb (by simpa using hR') hR'
    (by linarith only [hRf]) (by linarith only [hRg])
  refine ⟨Q,R,∅,by simpa using he,by simpa using hd,by simp,?_⟩
  simpa only [mass, sum_empty] using hshape

private theorem thirdOnly_pack {a b t D : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 ≤ shortCap a b) (hb : 0 ≤ thirdCap b)
    (hF : 0 ≤ firstBudget a b) (hG : 0 ≤ secondBudget a b)
    (h : D ≤ shortCap a b + thirdOnly a b) : HasPacking t D := by
  intro P hP hR
  have hV : 0 ≤ thirdOnly a b := le_min hb (le_min (by linarith only [hF]) (by linarith only [hG]))
  obtain ⟨Q,S,he,hd,hQ,hS⟩ := rosser_split_two hP hR ha hV h
  have hSb : thirdOnly a b ≤ thirdCap b := min_le_left ..
  have hSf : thirdOnly a b ≤ firstBudget a b / 7 := (min_le_right _ _).trans (min_le_left _ _)
  have hSg : thirdOnly a b ≤ secondBudget a b / 9 := (min_le_right _ _).trans (min_le_right _ _)
  have hshape := shape_of_caps (r := 0) (s := mass S) (C := 0) hat htb
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_left S hx))
    le_rfl (sum_nonneg fun x hx => hP x (he ▸ mem_union_right Q hx))
    hQ (hS.trans hSb) (by simpa using hS) le_rfl
    (by linarith only [hSf]) (by linarith only [hSg])
  refine ⟨Q,∅,S,by simpa using he,by simpa using hd,by simp,?_⟩
  simpa only [mass, sum_empty] using hshape

private theorem joint_pack {a b t R : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hB : 0 ≤ thirdCap b) (hR : thirdCap b ≤ R)
    (hA : 0 ≤ shortCap a b) (hD : 2*(shortCap a b + R)/3 ≤ shortCap a b)
    (hj : R ≤ jointBudget a b)
    (hbig : (shortCap a b + R)/5 ≤
                min (firstBudget a b - 7*R) (secondBudget a b - 9*R) ∨
      (shortCap a b + R)/7 ≤ min (firstBudget a b - 7*R) (secondBudget a b - 9*R) ∧
        R/2 ≤ min (firstBudget a b - 7*R) (secondBudget a b - 9*R) ∧
        (shortCap a b + R)/5 ≤ thirdCap b) :
    HasPacking t (shortCap a b + R) := by
  intro P hP h
  let C := min (firstBudget a b - 7*R) (secondBudget a b - 9*R)
  have hCf : C ≤ firstBudget a b - 7*R := min_le_left ..
  have hCg : C ≤ secondBudget a b - 9*R := min_le_right ..
  have hjF := hj.trans (min_le_left _ _)
  have hjG := hj.trans (min_le_right _ _)
  have hC : 2*(R-thirdCap b) ≤ C := le_min (by linarith only [hjF]) (by linarith only [hjG])
  obtain ⟨Q,J,S,he,hd,hd',hQ,hS,hJS,hJ⟩ := rosser_split_three hP h hD hB
    (by linarith only [hC,hR]) (add_nonneg hA (hB.trans hR)) le_rfl hR hC hbig
  have hshape := shape_of_caps hat htb
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_left (J∪S) hx))
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_right Q (mem_union_left S hx)))
    (sum_nonneg fun x hx => hP x (he ▸ mem_union_right Q (mem_union_right J hx)))
    hQ hS hJS hJ (by linarith only [hCf]) (by linarith only [hCg])
  exact ⟨Q,J,S,he,hd,hd',hshape⟩

private theorem packing_max {t x y : ℝ} (hx : HasPacking t x) (hy : HasPacking t y) :
    HasPacking t (max x y) := by
  rcases le_total x y with h | h <;> simp [max_eq_left, max_eq_right, h, hx, hy]

theorem policy_packs {a b t : ℝ} (ha : 41697/100000 ≤ a) (hb : b ≤ 99999997/200000000)
    (hat : a ≤ t) (htb : t ≤ b) (hLev : policyLevel a b ≤ 62/100) :
    HasPacking t (policyLevel a b) := by
  have heps : (policySlack : ℝ) = 1/40000000 := rfl
  have hAlo : (4169/10000:ℝ) ≤ shortCap a b := by
    unfold shortCap
    rw [heps]
    exact le_min (by linarith only [ha]) (by linarith only [hb])
  have hAhi : shortCap a b ≤ a := by
    unfold shortCap
    rw [heps]
    exact (min_le_left _ _).trans (by linarith)
  have hA : 0 ≤ shortCap a b := by linarith only [hAlo]
  have hB : 0 ≤ thirdCap b := by unfold thirdCap; rw [heps]; linarith only [hb]
  have hF : 0 ≤ firstBudget a b := by
    unfold firstBudget; rw [heps]; linarith only [hAhi,hat,htb,hb]
  have hG : 0 ≤ secondBudget a b := by
    unfold secondBudget; rw [heps]; linarith only [hAhi,hat,htb,hb]
  have hD (D : ℝ) (h : D ≤ policyLevel a b) : 2*D/3 ≤ shortCap a b := by
    linarith only [h,hLev,hAlo]
  unfold policyLevel
  apply packing_max
  · exact packing_max (secondOnly_pack hat htb hA hB hF hG le_rfl)
      (thirdOnly_pack hat htb hA hB hF hG le_rfl)
  apply packing_max
  · split
    · rename_i hR
      have hr : shortCap a b + afterTwo a b ≤ policyLevel a b := by
        unfold policyLevel
        rw [if_pos hR]
        exact (le_max_left _ _).trans (le_max_right _ _)
      have hj : afterTwo a b ≤ jointBudget a b := min_le_left ..
      have h₁ : afterTwo a b ≤ (5*firstBudget a b-shortCap a b)/36 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h₂ : afterTwo a b ≤ (5*secondBudget a b-shortCap a b)/46 :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact joint_pack hat htb hB hR hA (hD _ hr) hj
        (Or.inl (le_min (by linarith only [h₁]) (by linarith only [h₂])))
    · exact secondOnly_pack hat htb hA hB hF hG (add_nonneg hA
        (le_min (by linarith only [hF]) (by linarith only [hG])))
  · split
    · rename_i hR
      have hr : shortCap a b + afterFour a b ≤ policyLevel a b := by
        unfold policyLevel
        rw [if_pos hR]
        exact (le_max_right _ _).trans (le_max_right _ _)
      have hj : afterFour a b ≤ jointBudget a b := min_le_left ..
      have h₀ : afterFour a b ≤ min ((7*firstBudget a b-shortCap a b)/50)
                                    ((7*secondBudget a b-shortCap a b)/64) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h₁ := h₀.trans (min_le_left _ _)
      have h₂ := h₀.trans (min_le_right _ _)
      have h₃ : afterFour a b ≤ min (2*firstBudget a b/15) (2*secondBudget a b/19) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have h₄ := h₃.trans (min_le_left _ _)
      have h₅ := h₃.trans (min_le_right _ _)
      have h₆ : afterFour a b ≤ 5*thirdCap b-shortCap a b :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      exact joint_pack hat htb hB hR hA (hD _ hr) hj
        (Or.inr ⟨le_min (by linarith only [h₁]) (by linarith only [h₂]),
          le_min (by linarith only [h₄]) (by linarith only [h₅]), by linarith only [h₆]⟩)
    · exact secondOnly_pack hat htb hA hB hF hG (add_nonneg hA
        (le_min (by linarith only [hF]) (by linarith only [hG])))

end Chen1715.Tail

end PartTailPolicy
