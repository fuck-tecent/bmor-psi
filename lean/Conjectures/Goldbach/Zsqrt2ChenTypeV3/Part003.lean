import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part002

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce)
open scoped Classical BigOperators

noncomputable def charCellSum {d : GZ} (χ : MulChar (GMod d) ℂ) (A : Finset GZ) : ℂ :=
  ∑ n ∈ A, χ (reduce d n)

noncomputable def charCellEnergy {d : GZ} (J : Finset (MulChar (GMod d) ℂ))
    (A : Finset GZ) : ℝ :=
  (∑ χ ∈ J, ‖charCellSum χ A‖^2) / (Nat.card (GMod d)ˣ : ℝ)

private theorem charCellSum_eq_residueSum {d : GZ} [Fintype (GMod d)] (χ : MulChar (GMod d) ℂ)
    (A : Finset GZ) : charCellSum χ A = residueSum χ⁻¹ (fun a => (fiberCount A a : ℂ)) := by
  unfold residueSum charCellSum
  rw [←Finset.sum_fiberwise A (reduce d)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [inv_inv]
  unfold fiberCount
  have h : ∑ n ∈ A with reduce d n = a, χ (reduce d n) =
       ∑ _n ∈ A with reduce d _n = a, χ a :=
    Finset.sum_congr rfl (fun n hn => by rw [(Finset.mem_filter.mp hn).2])
  rw [h,Finset.sum_const,nsmul_eq_mul,mul_comm]

private theorem sum_fiberCount {d : GZ} [Fintype (GMod d)] (A : Finset GZ) :
    ∑ a : GMod d, (fiberCount A a : ℝ) = A.card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := reduce d) (s := A)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  exact_mod_cast h.symm

private theorem invFinset_comparison {d : GZ} [Fintype (GMod d)] (J : Finset (MulChar (GMod d) ℂ))
    (A : Finset GZ) :
    ∑ χ ∈ J, ‖charCellSum χ A‖^2 =
      ∑ ψ ∈ J.map ((Equiv.inv (MulChar (GMod d) ℂ)).toEmbedding),
        ‖residueSum ψ (fun a => (fiberCount A a : ℂ))‖^2 := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro χ _
  rw [charCellSum_eq_residueSum]
  rfl


theorem small_box_character_energy {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0) (hs : W*H < (Nat.card (GMod d) : ℝ))
    (J : Finset (MulChar (GMod d) ℂ)) :
    charCellEnergy J (cellPoints htr hnm L V hW hH) ≤ (cellPoints htr hnm L V hW hH).card := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  let A := cellPoints htr hnm L V hW hH
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm hd
  have hcard : (Nat.card (GMod d) : ℝ) = σ r q*σ s q := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_of_pos (mul_pos hrq hsq)]
  have harea : W/σ r q*(H/σ s q) < 1 := by
    rw [hcard] at hs
    calc _ = W*H/(σ r q*σ s q) := by ring
         _ < 1 := (div_lt_one (mul_pos hrq hsq)).mpr hs
  have hsml (a : GMod d) : (fiberCount A a : ℝ) ≤ 1 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {d}) a
    rw [fiber_count_cell htr hnm hW hH hq hrq hsq p]
    have h := rectangle_pack htr hnm (div_pos hW hrq).le (div_pos hH hsq)
      (cellPoints htr hnm ((L-σ r p)/σ r q) ((V-σ s p)/σ s q) (div_pos hW hrq) (div_pos hH hsq))
      (fun n hn => by
        obtain ⟨a,b,c,d⟩ := (mem_cellPoints ..).mp hn
        exact ⟨a.le,b,c.le,d⟩)
    rw [(Nat.floor_eq_zero.mpr harea)] at h
    exact_mod_cast h
  have h := small_cell_parseval
    (J.map ((Equiv.inv (MulChar (GMod d) ℂ)).toEmbedding)) (fiberCount A) 1 hsml
  rw [one_mul,sum_fiberCount A,GoldenModulus.card_mulchar_eq_card_units] at h
  have hφ : 0 < (Fintype.card (GMod d)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  change (_ / (Nat.card (GMod d)ˣ : ℝ)) ≤ (A.card : ℝ)
  rw [invFinset_comparison J A,Nat.card_eq_fintype_card]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using h)



theorem large_box_character_energy {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (hbig : (Nat.card (GMod d) : ℝ) ≤ W*H)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) :
    charCellEnergy J (cellPoints htr hnm L V hW hH) ≤ 400*(W*H) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  let A := cellPoints htr hnm L V hW hH
  let m : ℝ := (Nat.card (GMod d) : ℝ)
  let t := W*H/m
  have hm : 0<m := by dsimp [m]; rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have ht : 1≤t := (le_div_iff₀ hm).mpr (by simpa only [one_mul] using hbig)
  have hT : 1≤Real.sqrt t := by nlinarith [Real.sq_sqrt (zero_le_one.trans ht),Real.sqrt_nonneg t]
  obtain ⟨q,hq,hrq,hsq,harea,hrb,hsb⟩ := balanced_modulus_associate htr hnm hr1 hW hH hd
  have hsum := balanced_sum_three_le htr hnm hr1 (div_pos hW hrq) (div_pos hH hsq) harea hrb hsb
  change W/σ r q + H/σ s q ≤ 3*Real.sqrt t at hsum
  have hdisc (a : GMod d) : ‖(fiberCount A a : ℂ) - (fiberCount A (0 : GMod d) : ℂ)‖ ≤ 20*Real.sqrt t := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {d}) a
    have ha := fiber_count_cell (d:=d) (L:=L) (V:=V) htr hnm hW hH hq hrq hsq p
    have h0 := fiber_count_cell (d:=d) (L:=L) (V:=V) htr hnm hW hH hq hrq hsq 0
    simp only [map_zero,σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,Int.cast_zero,
      zero_mul,zero_add,sub_zero] at h0
    change fiberCount A (reduce d p) = _ at ha
    change fiberCount A (0 : GMod d) = _ at h0
    have htranslate := any_translate_difference (L:=L/σ r q) (V:=V/σ s q) htr hnm hr1
      (div_pos hW hrq) (div_pos hH hsq) (-σ r p / σ r q) (-σ s p / σ s q)
    have he1 : L/σ r q + -σ r p/σ r q = (L-σ r p)/σ r q := by ring
    have he2 : V/σ s q + -σ s p/σ s q = (V-σ s p)/σ s q := by ring
    rw [he1,he2] at htranslate
    rw [ha,h0]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
    refine htranslate.trans ?_
    have hleft := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ)≤2) (div_pos hH hsq).le)
    have hright := Nat.floor_le (mul_nonneg (div_pos hW hrq).le (by norm_num : (0:ℝ)≤2))
    linarith only [hleft,hright,hT,hsum]
  have h := large_cell_parseval (J.map ((Equiv.inv _).toEmbedding))
    (fun χ hχ => by
      obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_map.mp hχ
      exact inv_ne_one.mpr (hJ ψ hψ))
    (fun a => (fiberCount A a : ℂ)) (fiberCount A (0 : GMod d)) (20*Real.sqrt t) hdisc
  rw [GoldenModulus.card_mulchar_eq_card_units,←Nat.card_eq_fintype_card (α := GMod d)] at h
  have hφ : 0 < (Fintype.card (GMod d)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have heq : m*(20*Real.sqrt t)^2 = 400*(W*H) := by
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans ht)]; dsimp [t]; field_simp
    ring
  change (_ / (Nat.card (GMod d)ˣ : ℝ)) ≤ _
  rw [invFinset_comparison J A,Nat.card_eq_fintype_card]
  exact (div_le_iff₀ hφ).mpr (by rw [←heq,mul_comm]; exact h)

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

noncomputable def gridStep (W : ℝ) (k : ℕ) : ℝ := W/(2:ℝ)^k
theorem gridStep_pos {W : ℝ} (hW : 0<W) (k : ℕ) : 0<gridStep W k :=
  div_pos hW (by positivity)

def layerIndex (k l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2^k)).product (Finset.range (2^l))

noncomputable def layerCell {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H)
    (k l : ℕ) (ij : ℕ × ℕ) : Finset GZ :=
  cellPoints htr hnm (L+ij.1*gridStep W k) (V+ij.2*gridStep H l)
    (gridStep_pos hW k) (gridStep_pos hH l)

theorem mem_layerCell {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (k l : ℕ) (ij : ℕ × ℕ) (n : GZ) :
    n ∈ layerCell htr hnm L V hW hH k l ij ↔
    L+ij.1*gridStep W k < σ r n ∧ σ r n ≤ L+(ij.1+1)*gridStep W k ∧
    V+ij.2*gridStep H l < σ s n ∧ σ s n ≤ V+(ij.2+1)*gridStep H l := by
  unfold layerCell
  rw [mem_cellPoints,inCell]
  simp only [add_mul,one_mul, ←add_assoc]

theorem layer_subset {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {k l : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ layerIndex k l) :
    layerCell htr hnm L V hW hH k l ij ⊆ cellPoints htr hnm L V hW hH := by
  intro n hn
  obtain ⟨a,b,c,d⟩ := (mem_layerCell ..).mp hn
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have h1 : ((ij.1:ℝ)+1) ≤ (2:ℝ)^k := by exact_mod_cast (Finset.mem_range.mp hi)
  have h2 : ((ij.2:ℝ)+1) ≤ (2:ℝ)^l := by exact_mod_cast (Finset.mem_range.mp hj)
  have e1 : (2:ℝ)^k*gridStep W k = W := by unfold gridStep; field_simp
  have e2 : (2:ℝ)^l*gridStep H l = H := by unfold gridStep; field_simp
  have hw := gridStep_pos hW k
  have hh := gridStep_pos hH l
  replace h1 := mul_le_mul_of_nonneg_right h1 hw.le
  replace h2 := mul_le_mul_of_nonneg_right h2 hh.le
  rw [e1] at h1; rw [e2] at h2
  apply (mem_cellPoints ..).mpr
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ij.1) hw.le],
    by linarith,by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) ij.2) hh.le],by linarith⟩

private theorem adjacent_disj {L δ x : ℝ} (hδ : 0<δ) {i j : ℕ}
    (hi : L+i*δ < x ∧ x ≤ L+(i+1)*δ)
    (hj : L+j*δ < x ∧ x ≤ L+(j+1)*δ) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · exfalso
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hδ.le,hi.2,hj.1]
  · exact h
  · exfalso
    have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hδ.le,hj.2,hi.1]

theorem layer_pairwise {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (k l : ℕ) :
    (↑(layerIndex k l) : Set (ℕ × ℕ)).PairwiseDisjoint (layerCell htr hnm L V hW hH k l) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨a,b,c,d⟩ := (mem_layerCell ..).mp hn
  obtain ⟨e,f,g,h⟩ := (mem_layerCell ..).mp hm
  exact hne (Prod.ext (adjacent_disj (gridStep_pos hW k) ⟨a,b⟩ ⟨e,f⟩)
    (adjacent_disj (gridStep_pos hH l) ⟨c,d⟩ ⟨g,h⟩))



theorem equal_grid_layer_energy {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (k l : ℕ) :
    (∑ ij ∈ layerIndex k l, charCellEnergy J (layerCell htr hnm L V hW hH k l ij)) ≤
      400*(W*H)+1 := by
  let S := layerIndex k l
  let C := layerCell htr hnm L V hW hH k l
  have hw := gridStep_pos hW k
  have hh := gridStep_pos hH l
  by_cases hb : (Nat.card (GMod d) : ℝ) ≤ gridStep W k*gridStep H l
  · calc
      _ ≤ ∑ ij ∈ S, 400*(gridStep W k*gridStep H l) :=
        Finset.sum_le_sum fun _ _ => large_box_character_energy htr hnm hr1 hw hh hd hb J hJ
      _ = 400*(W*H) := by
        simp [S,layerIndex,gridStep,Finset.card_product]; field_simp
      _ ≤ _ := by linarith
  · have hm := layer_pairwise (L:=L) (V:=V) htr hnm hW hH k l
    have hp := Finset.card_biUnion (s:=S) (t:=C) hm
    have hsub : S.biUnion C ⊆ cellPoints htr hnm L V hW hH := by
      intro n hn
      obtain ⟨ij,hij,hn⟩ := Finset.mem_biUnion.mp hn
      exact layer_subset htr hnm hW hH hij hn
    have hp' : (∑ ij ∈ S, ((C ij).card : ℝ)) ≤ ((cellPoints htr hnm L V hW hH).card : ℝ) := by
      rw [←Nat.cast_sum,←hp]
      exact_mod_cast Finset.card_le_card hsub
    have hs := rectangle_pack (L:=L) (V:=V) htr hnm hW.le hH (cellPoints htr hnm L V hW hH)
      (fun n hn => by obtain ⟨a,b,c,d⟩ := (mem_cellPoints ..).mp hn; exact ⟨a.le,b,c.le,d⟩)
    have hs' : ((cellPoints htr hnm L V hW hH).card : ℝ) ≤ (⌊W*H⌋₊ : ℕ)+1 := by
      exact_mod_cast hs
    calc _ ≤ ∑ ij ∈ S, ((C ij).card : ℝ) :=
          Finset.sum_le_sum fun _ _ => small_box_character_energy htr hnm hw hh hd (lt_of_not_ge hb) J
         _ ≤ _ := by linarith [hp',hs',Nat.floor_le (mul_pos hW hH).le]

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open scoped Classical BigOperators

def dyadicIndex (K : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range (K+1)).product (Finset.range (2^K))).filter (fun p => p.2 < 2^p.1)

theorem mem_dyadicIndex {K : ℕ} {p : ℕ×ℕ} :
    p ∈ dyadicIndex K ↔ p.1 ≤ K ∧ p.2 < 2^p.1 := by
  unfold dyadicIndex
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1),hq⟩
  · rintro ⟨a,b⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr a),
       Finset.mem_range.mpr (b.trans_le (Nat.pow_le_pow_right (by decide) a))⟩,b⟩

def inDyadic (p : ℕ×ℕ) (x : ℝ) : Prop :=
  p.2 / (2:ℝ)^p.1 < x ∧ x ≤ (p.2+1)/(2:ℝ)^p.1

private def leftBranch : (ℕ×ℕ) ↪ (ℕ×ℕ) :=
  ⟨fun p => (p.1+1,p.2),fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change a.1+1=b.1+1 at h1
    change a.2=b.2 at h2
    exact Prod.ext (Nat.succ.inj h1) h2⟩

private def rightBranch : (ℕ×ℕ) ↪ (ℕ×ℕ) :=
  ⟨fun p => (p.1+1,p.2+2^p.1), fun a b h => by
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    have h1 := Nat.succ.inj (congrArg Prod.fst h)
    change i=j at h1
    subst j
    have h2 := congrArg Prod.snd h
    change a+2^i=b+2^i at h2
    exact Prod.ext rfl (Nat.add_right_cancel h2)⟩

private theorem left_incidence (p : ℕ×ℕ) (x : ℝ) :
    inDyadic (leftBranch p) x ↔ inDyadic p (2*x) := by
  change inDyadic (p.1+1,p.2) x ↔ _
  simp only [inDyadic,pow_succ]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mp h1
    linarith
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mpr
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mp h2
    linarith
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mp h1
    linarith
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mpr
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mp h2
    linarith

private theorem right_incidence (p : ℕ×ℕ) (x : ℝ) :
    inDyadic (rightBranch p) x ↔ inDyadic p (2*x-1) := by
  change inDyadic (p.1+1,p.2+2^p.1) x ↔ _
  simp only [inDyadic,pow_succ,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mp h1
    linarith
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mpr
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mp h2
    linarith
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mp h1
    linarith
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1*2)).mpr
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^p.1)).mp h2
    linarith



theorem dyadic_prefix_cover (K m : ℕ) (hm : m ≤ 2^K) :
    ∃ P : Finset (ℕ×ℕ), P ⊆ dyadicIndex K ∧ P.card ≤ K+1 ∧ ∀ x : ℝ,
      (∑ p ∈ P, if inDyadic p x then (1:ℕ) else 0) =
        if 0 < x ∧ x ≤ m/(2:ℝ)^K then 1 else 0 := by
  induction K generalizing m with
  | zero =>
    have h : m=0 ∨ m=1 := by simp at hm; omega
    rcases h with rfl|rfl
    · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
      intro x; by_cases h : 0<x <;> simp [h,not_le_of_gt]
    · refine ⟨{(0,0)},?_ ,by simp,?_⟩
      · simp [Finset.singleton_subset_iff,mem_dyadicIndex]
      · intro x; simp [inDyadic]
  | succ K ih =>
    by_cases hm' : m ≤ 2^K
    · obtain ⟨P,hsub,hcard,hcnt⟩ := ih m hm'
      refine ⟨P.map leftBranch,?_ ,by simpa using hcard.trans (Nat.le_succ _),?_⟩
      · intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
        obtain ⟨h1,h2⟩ := mem_dyadicIndex.mp (hsub hq)
        apply mem_dyadicIndex.mpr
        change q.1+1≤K+1 ∧ q.2<2^(q.1+1)
        rw [pow_succ]
        constructor <;> omega
      · intro x
        rw [Finset.sum_map]
        simp_rw [left_incidence,hcnt]
        congr 1
        apply propext
        rw [pow_succ]
        constructor <;> rintro ⟨h1,h2⟩ <;> constructor
        · linarith
        · have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^K)).mp h2
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
        · linarith
        · have h := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^K*2)).mp h2
          exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    · have hn : m-2^K ≤ 2^K := by rw [pow_succ] at hm; omega
      obtain ⟨P,hsub,hcard,hcnt⟩ := ih _ hn
      have hnmem : (1,0) ∉ P.map rightBranch := by
        intro h
        obtain ⟨p,_,he⟩ := Finset.mem_map.mp h
        have hpos : 0<(2:ℕ)^p.1 := by positivity
        have h := congrArg Prod.snd he
        change p.2+2^p.1=0 at h
        omega
      refine ⟨insert (1,0) (P.map rightBranch),?_ ,?_ ,?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with hp|hp
        · subst p
          simp [mem_dyadicIndex]
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
          obtain ⟨h1,h2⟩ := mem_dyadicIndex.mp (hsub hq)
          apply mem_dyadicIndex.mpr
          change q.1+1≤K+1 ∧ q.2+2^q.1<2^(q.1+1)
          rw [pow_succ]
          constructor <;> omega
      · rw [Finset.card_insert_of_notMem hnmem,Finset.card_map]
        omega
      · intro x
        rw [Finset.sum_insert hnmem,Finset.sum_map]
        simp_rw [right_incidence,hcnt]
        have hmp : (m : ℝ) = ((m-2^K : ℕ):ℝ)+(2:ℝ)^K := by
          rw [Nat.cast_sub (by omega),Nat.cast_pow]; norm_num
        have hxhalf : (1/2:ℝ) < m/(2:ℝ)^(K+1) := by
          have h : (2:ℝ)^K < (m:ℝ) := by exact_mod_cast (lt_of_not_ge hm')
          rw [pow_succ]
          exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
        have hxx : 2*x-1 ≤ (m-2^K : ℕ)/(2:ℝ)^K ↔ x ≤ m/(2:ℝ)^(K+1) := by
          rw [pow_succ,le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^K),
            le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^K*2),hmp]
          constructor <;> intro h <;> linarith
        simp only [hxx]
        have h10 : inDyadic (1,0) x ↔ 0<x ∧ x≤1/2 := by norm_num [inDyadic]
        rw [h10]
        by_cases h1 : 0<x
        · by_cases h2 : x≤1/2
          · have hx : x≤m/(2:ℝ)^(K+1) := h2.trans hxhalf.le
            have hz : ¬0<2*x-1 := by linarith
            simp only [h1,h2,hx,hz,true_and,false_and,ite_true,ite_false,add_zero]
          · have hz : 0<2*x-1 := by linarith
            simp only [h1,h2,hz,true_and,ite_false,zero_add]
        · have hz : ¬0<2*x-1 := by linarith
          simp [h1,hz]

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open scoped Classical BigOperators



theorem round_prefix {α : Type*} (S : Finset α) (f : α → ℝ) (K : ℕ)
    (hb : ∀ a ∈ S, 0 < f a ∧ f a ≤ 1)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1/(2:ℝ)^K < |f a-f b|) (t : ℝ) :
    ∃ m : ℕ, m≤2^K ∧ ∀ a ∈ S, (f a ≤ t ↔ f a ≤ m/(2:ℝ)^K) := by
  let M := (2:ℝ)^K
  have hM : 0<M := by dsimp [M]; positivity
  by_cases h0 : t≤0
  · refine ⟨0, Nat.zero_le _,fun a ha => ?_⟩
    have h1 := (hb a ha).1
    simp only [Nat.cast_zero,zero_div]
    constructor <;> intro h <;> linarith
  by_cases h1 : 1≤t
  · refine ⟨2^K, le_rfl, fun a ha => ?_⟩
    have h : (↑((2:ℕ)^K):ℝ)/(2:ℝ)^K=1 := by push_cast; exact div_self hM.ne'
    rw [h]
    exact iff_of_true ((hb a ha).2.trans h1) (hb a ha).2
  have ht : 0<t := lt_of_not_ge h0
  let j := ⌊t*M⌋₊
  let l := (j:ℝ)/M
  let u := ((j+1:ℕ):ℝ)/M
  have hj : j < 2^K := by
    apply (Nat.floor_lt (mul_pos ht hM).le).mpr
    have h : t*M < M := by nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h1) hM]
    simpa [M] using h
  have hl : l ≤ t := (div_le_iff₀ hM).mpr (Nat.floor_le (mul_pos ht hM).le)
  have hu : t < u := by
    apply (lt_div_iff₀ hM).mpr
    push_cast
    exact Nat.lt_floor_add_one _
  by_cases he : ∃ a ∈ S, l < f a ∧ f a ≤ t
  · obtain ⟨a,ha,hal,hat⟩ := he
    refine ⟨j+1,Nat.succ_le_of_lt hj,fun b hb' => ?_⟩
    change f b ≤ t ↔ f b ≤ u
    refine ⟨fun h => h.trans hu.le,fun h => ?_⟩
    by_contra! hneg
    have heq : a=b := by
      by_contra hne
      have hlarge := hsep a ha b hb' hne
      have hud : u-l=1/M := by dsimp [u,l]; push_cast; ring
      have hbound : |f a-f b| ≤ u-l := by
        have hau : f a ≤ u := hat.trans hu.le
        have hbl : l < f b := hl.trans_lt hneg
        apply abs_le.mpr; constructor <;> linarith
      exact (not_le_of_gt hlarge) (hud ▸ hbound)
    exact not_lt_of_ge (heq ▸ hat) hneg
  · refine ⟨j,(Nat.le_of_lt hj),fun a ha => ?_⟩
    change f a ≤ t ↔ f a ≤ l
    exact ⟨fun h => le_of_not_gt (fun hx => he ⟨a,ha,hx,h⟩), fun h => h.trans hl⟩



theorem gold_mesh_cutoffs {r s L V W H X Y : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (K : ℕ) (hK : W*H < (2:ℝ)^K) :
    ∃ i j : ℕ, i≤2^K ∧ j≤2^K ∧
      ∀ n ∈ cellPoints htr hnm L V hW hH, (σ r n ≤ X ∧ σ s n ≤ Y) ↔
       ((σ r n - L)/W ≤ i/(2:ℝ)^K ∧ (σ s n - V)/H ≤ j/(2:ℝ)^K) := by
  let P := cellPoints htr hnm L V hW hH
  have oneAxis {r s A B U Z : ℝ} (htr : r+s=2) (hnm : r*s= -1)
      (hU : 0<U) (hZ : 0<Z) (hK : U*Z < (2:ℝ)^K)
      (hmem : ∀ n ∈ P, inCell r s A B U Z n) (x : ℝ) :
      ∃ i : ℕ, i≤2^K ∧ ∀ n ∈ P, σ r n ≤ x ↔ (σ r n-A)/U ≤ i/(2:ℝ)^K := by
    obtain ⟨i,hi,hii⟩ := round_prefix P (fun n => (σ r n-A)/U) K (by
      intro n hn
      obtain ⟨a,b,_,_⟩ := hmem n hn
      exact ⟨div_pos (sub_pos.mpr a) hU, (div_le_one hU).mpr (by linarith)⟩) (by
      intro n hn m hm hne
      obtain ⟨_,_,c,d⟩ := hmem n hn
      obtain ⟨_,_,e,f⟩ := hmem m hm
      have hp : |σ s n-σ s m| ≤ Z := by apply abs_le.mpr; constructor <;> linarith
      have hdist : 1/Z≤|σ r n-σ r m| := golden_strip_separation htr hnm hZ hne hp
      rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hU]
      have hh : 1/(2:ℝ)^K < (1/Z)/U := by
        rw [div_div, mul_comm Z U]
        exact one_div_lt_one_div_of_lt (mul_pos hU hZ) hK
      exact hh.trans_le (div_le_div_of_nonneg_right hdist hU.le)) ((x-A)/U)
    refine ⟨i,hi,fun n hn => ?_⟩
    exact (show σ r n≤x ↔ (σ r n-A)/U≤(x-A)/U by
      rw [div_le_div_iff_of_pos_right hU]; exact (sub_le_sub_iff_right A).symm).trans (hii n hn)
  obtain ⟨i,hi,hix⟩ := oneAxis htr hnm hW hH hK (fun _ => (mem_cellPoints ..).mp) X
  obtain ⟨j,hj,hjy⟩ := oneAxis (s:=r) (r:=s) (A:=V) (B:=L)
    (by linarith) (by rwa [mul_comm]) hH hW (by rwa [mul_comm])
    (fun n hn => by
      obtain ⟨a,b,c,d⟩ := (mem_cellPoints ..).mp (show n∈P from hn)
      exact ⟨c,d,a,b⟩) Y
  exact ⟨i,j,hi,hj,fun n hn => and_congr (hix n hn) (hjy n hn)⟩

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

abbrev BoxKey := (ℕ×ℕ)×(ℕ×ℕ)
def levelOf (p : BoxKey) : ℕ×ℕ := (p.1.1,p.2.1)
def indexOf (p : BoxKey) : ℕ×ℕ := (p.1.2,p.2.2)
def boxKeys (K : ℕ) : Finset BoxKey := (dyadicIndex K).product (dyadicIndex K)
def gridLevels (K : ℕ) : Finset (ℕ×ℕ) :=
  (Finset.range (K+1)).product (Finset.range (K+1))

theorem grid_level_sum {A : Type*} [AddCommMonoid A] (K : ℕ)
    (f : (ℕ×ℕ) → (ℕ×ℕ) → A) :
    (∑ p ∈ boxKeys K, f (levelOf p) (indexOf p)) =
      ∑ k ∈ gridLevels K, ∑ i ∈ layerIndex k.1 k.2, f k i := by
  symm
  calc
    _ = ∑ k ∈ gridLevels K, ∑ p ∈ (boxKeys K).filter (fun p => levelOf p=k),
      f (levelOf p) (indexOf p) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        obtain ⟨hk1,hk2⟩ := Finset.mem_product.mp hk
        rw [Finset.mem_range] at hk1 hk2
        refine Finset.sum_nbij (fun i => ((k.1,i.1),(k.2,i.2))) ?_ ?_ ?_ ?_
        · intro i hi
          obtain ⟨hi1,hi2⟩ := Finset.mem_product.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨mem_dyadicIndex.mpr ⟨Nat.lt_succ_iff.mp hk1,Finset.mem_range.mp hi1⟩,
              mem_dyadicIndex.mpr ⟨Nat.lt_succ_iff.mp hk2,Finset.mem_range.mp hi2⟩⟩,rfl⟩
        · intro a _ b _ h
          exact Prod.ext (congrArg (fun x : BoxKey => x.1.2) h)
            (congrArg (fun x : BoxKey => x.2.2) h)
        · intro p hp
          obtain ⟨hb,hk⟩ := Finset.mem_filter.mp hp
          obtain ⟨ha,hb⟩ := Finset.mem_product.mp hb
          obtain ⟨_,ha⟩ := mem_dyadicIndex.mp ha
          obtain ⟨_,hb⟩ := mem_dyadicIndex.mp hb
          refine ⟨indexOf p,Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr ((congrArg Prod.fst hk) ▸ ha),
             Finset.mem_range.mpr ((congrArg Prod.snd hk) ▸ hb)⟩,?_⟩
          exact Prod.ext (Prod.ext (congrArg Prod.fst hk).symm rfl)
            (Prod.ext (congrArg Prod.snd hk).symm rfl)
        · intro a _; rfl
    _ = _ := Finset.sum_fiberwise_of_maps_to (g:=levelOf) (fun p hp => by
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_dyadicIndex.mp h1).1),
         Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_dyadicIndex.mp h2).1)⟩) _

noncomputable def keyCell {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (p : BoxKey) : Finset GZ :=
  layerCell htr hnm L V hW hH p.1.1 p.2.1 (indexOf p)

theorem member_keyCell {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (p : BoxKey) (n : GZ) :
    n ∈ keyCell htr hnm L V hW hH p ↔
      inDyadic p.1 ((σ r n-L)/W) ∧ inDyadic p.2 ((σ s n-V)/H) := by
  unfold keyCell
  rw [mem_layerCell]
  have unitSide (x L W : ℝ) (h : 0<W) (k i : ℕ) :
      (L+i*gridStep W k<x ∧ x≤L+(i+1)*gridStep W k) ↔ inDyadic (k,i) ((x-L)/W) := by
    simp only [inDyadic,gridStep]
    rw [lt_div_iff₀ h,div_le_iff₀ h]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;>
      linarith [show (i:(ℝ))* (W/2^k) = (i/2^k)*W by ring,
        show ((i:ℝ)+1)*(W/2^k) = ((i+1)/2^k)*W by ring]
  exact (show _ ↔ (L+p.1.2*gridStep W p.1.1<σ r n ∧
    σ r n≤L+(p.1.2+1)*gridStep W p.1.1) ∧
    (V+p.2.2*gridStep H p.2.1<σ s n ∧ σ s n≤V+(p.2.2+1)*gridStep H p.2.1) by simp only [indexOf,and_assoc]).trans
      (and_congr (unitSide _ _ _ hW _ _) (unitSide _ _ _ hH _ _))

theorem keyCell_subset {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {K : ℕ} {p : BoxKey} (hp : p ∈ boxKeys K) :
    keyCell htr hnm L V hW hH p ⊆ cellPoints htr hnm L V hW hH := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  exact layer_subset htr hnm hW hH (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (mem_dyadicIndex.mp h1).2,
      Finset.mem_range.mpr (mem_dyadicIndex.mp h2).2⟩)

set_option maxHeartbeats 800000 in
theorem key_cell_energy_sum {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ) :
    (∑ p ∈ boxKeys K, charCellEnergy J (keyCell htr hnm L V hW hH p)) ≤
      ((K:ℝ)+1)^2 * (400*(W*H)+1) := by
  let f (k i : ℕ×ℕ) := charCellEnergy J (layerCell htr hnm L V hW hH k.1 k.2 i)
  change (∑ p ∈ boxKeys K, f (levelOf p) (indexOf p)) ≤ _
  rw [grid_level_sum]
  calc
    _ ≤ ∑ _ ∈ gridLevels K, (400*(W*H)+1) :=
      Finset.sum_le_sum fun (k : ℕ×ℕ) _ => equal_grid_layer_energy (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ k.1 k.2
    _ = _ := by simp [gridLevels,Finset.card_product, pow_two,Nat.cast_add,Nat.cast_mul,mul_assoc]; ring


theorem key_product_sum {A : Type*} [AddCommMonoid A]
    {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H)
    (K i j : ℕ) (P Q : Finset (ℕ×ℕ))
    (hP : P ⊆ dyadicIndex K) (hQ : Q ⊆ dyadicIndex K)
    (hpi : ∀ x : ℝ, (∑ p ∈ P, if inDyadic p x then (1:ℕ) else 0) =
      if 0<x ∧ x≤ i/(2:ℝ)^K then 1 else 0)
    (hqj : ∀ x : ℝ, (∑ q ∈ Q, if inDyadic q x then (1:ℕ) else 0) =
      if 0<x ∧ x≤ j/(2:ℝ)^K then 1 else 0) (v : GZ → A) :
    (∑ key ∈ P.product Q, ∑ n ∈ keyCell htr hnm L V hW hH key, v n) =
    ∑ n ∈ (cellPoints htr hnm L V hW hH).filter (fun n =>
      (σ r n-L)/W ≤ i/(2:ℝ)^K ∧ (σ s n-V)/H ≤ j/(2:ℝ)^K), v n := by
  let S := cellPoints htr hnm L V hW hH
  let C := keyCell htr hnm L V hW hH
  have hsub (key : BoxKey) (hk : key ∈ P.product Q) : C key ⊆ S := by
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hk
    exact keyCell_subset htr hnm hW hH (Finset.mem_product.mpr ⟨hP hp,hQ hq⟩)
  have hs (key : BoxKey) (hk : key ∈ P.product Q) :
      ∑ n ∈ C key, v n = ∑ n ∈ S, if n ∈ C key then v n else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hsub key hk h,h⟩,fun h => h.2⟩
  have natflag (p q : ℕ×ℕ) (x y : ℝ) :
      (if inDyadic p x ∧ inDyadic q y then (1:ℕ) else 0) =
      (if inDyadic p x then 1 else 0)*(if inDyadic q y then 1 else 0) := by
    by_cases hp : inDyadic p x <;> by_cases hq : inDyadic q y <;> simp [hp,hq]
  calc
    _ = ∑ key ∈ P.product Q, ∑ n ∈ S, if n ∈ C key then v n else 0 :=
      Finset.sum_congr rfl hs
    _ = ∑ n ∈ S, ∑ key ∈ P.product Q, if n ∈ C key then v n else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      obtain ⟨ha,_,hc,_⟩ := (mem_cellPoints ..).mp (show n∈S from hn)
      let x := (σ r n-L)/W
      let y := (σ s n-V)/H
      have hx : 0<x := div_pos (sub_pos.mpr ha) hW
      have hy : 0<y := div_pos (sub_pos.mpr hc) hH
      have hf (p : BoxKey) : (if n ∈ C p then v n else 0) =
          (if inDyadic p.1 x ∧ inDyadic p.2 y then (1:ℕ) else 0) • v n := by
        have h : n ∈ C p ↔ inDyadic p.1 x ∧ inDyadic p.2 y := member_keyCell ..
        by_cases hp : n∈C p
        · simp [hp,h.mp hp]
        · have hf' : ¬(inDyadic p.1 x ∧ inDyadic p.2 y) := fun hh => hp (h.mpr hh)
          rw [ite_eq_right hp,ite_eq_right hf',zero_nsmul]
      simp only [hf]
      rw [←Finset.sum_smul]
      have hprod := Finset.sum_product P Q (fun a : BoxKey =>
        if inDyadic a.1 x ∧ inDyadic a.2 y then (1:ℕ) else 0)
      change (∑ a ∈ P.product Q, if inDyadic a.1 x ∧ inDyadic a.2 y then (1:ℕ) else 0) = _ at hprod
      rw [hprod]
      simp_rw [natflag,←Finset.mul_sum,←Finset.sum_mul,hpi,hqj,hx,hy,true_and]
      change ((if x ≤ i/(2:ℝ)^K then (1:ℕ) else 0)*(if y ≤ j/(2:ℝ)^K then 1 else 0)) • v n =
        if x ≤ i /(2:ℝ)^K ∧ y ≤ j /(2:ℝ)^K then v n else 0
      by_cases h : x ≤ i /(2:ℝ)^K <;> by_cases h' : y ≤ j /(2:ℝ)^K <;> simp [h,h']

noncomputable def cutoffPoints {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (X Y : ℝ) : Finset GZ :=
  (cellPoints htr hnm L V hW hH).filter (fun n => σ r n≤X ∧ σ s n≤Y)

set_option maxHeartbeats 1500000 in


theorem varying_box_prefix_energy {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (X Y : MulChar (GMod d) ℂ → ℝ) :
    (∑ χ ∈ J, ‖charCellSum χ (cutoffPoints htr hnm L V hW hH (X χ) (Y χ))‖^2) /
      (Nat.card (GMod d)ˣ : ℝ) ≤ ((K:ℝ)+1)^4 * (400*(W*H)+1) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  have hφ : 0 < (Nat.card (GMod d)ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  choose i j hi hj hx using fun χ => gold_mesh_cutoffs (L:=L) (V:=V)
    (X:=X χ) (Y:=Y χ) htr hnm hW hH K hK
  choose P hP hPc hp using fun χ => dyadic_prefix_cover K (i χ) (hi χ)
  choose Q hQ hQc hq using fun χ => dyadic_prefix_cover K (j χ) (hj χ)
  let C := keyCell htr hnm L V hW hH
  let v (χ : MulChar (GMod d) ℂ) (key : BoxKey) := charCellSum χ (C key)
  have hsub (χ : MulChar (GMod d) ℂ) : (P χ).product (Q χ) ⊆ boxKeys K := by
    intro key hk
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hk
    exact Finset.mem_product.mpr ⟨hP χ ha,hQ χ hb⟩
  have hc (χ : MulChar (GMod d) ℂ) : ((P χ).product (Q χ)).card ≤ (K+1)^2 := by
    have hcard := Finset.card_product (P χ) (Q χ)
    change ((P χ).product (Q χ)).card = _ at hcard
    rw [hcard,pow_two]
    exact Nat.mul_le_mul (hPc χ) (hQc χ)
  have heq (χ : MulChar (GMod d) ℂ) :
      (∑ key ∈ (P χ).product (Q χ), v χ key) =
        charCellSum χ (cutoffPoints htr hnm L V hW hH (X χ) (Y χ)) := by
    have hh := key_product_sum (L:=L) (V:=V) htr hnm hW hH K (i χ) (j χ)
      (P χ) (Q χ) (hP χ) (hQ χ) (hp χ) (hq χ) (fun n => χ (GoldenMultiplicativeSieve.reduce d n))
    change _ = ∑ n ∈ _, χ (GoldenMultiplicativeSieve.reduce d n)
    rw [show (∑ key ∈ (P χ).product (Q χ), v χ key) =
           ∑ key ∈ (P χ).product (Q χ), ∑ n ∈ C key, χ (GoldenMultiplicativeSieve.reduce d n) by rfl]
    rw [hh]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [cutoffPoints,Finset.mem_filter]
    exact ⟨fun ⟨ha,hb⟩ => ⟨ha,(hx χ n ha).mpr hb⟩,fun ⟨ha,hb⟩ => ⟨ha,(hx χ n ha).mp hb⟩⟩
  have hh := varying_prefix_cell_energy J (boxKeys K) v (fun χ => (P χ).product (Q χ))
    ((K+1)^2) (fun χ _ => hsub χ) (fun χ _ => hc χ)
  simp only [heq] at hh
  have hs := key_cell_energy_sum (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ K
  unfold charCellEnergy at hs
  rw [←Finset.sum_div,div_le_iff₀ hφ] at hs
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ (((K+1)^2 : ℕ):ℝ) * ∑ key ∈ boxKeys K, ∑ χ ∈ J, ‖v χ key‖^2 := hh
    _ ≤ (((K+1)^2 : ℕ):ℝ) * (((K:ℝ)+1)^2 * (400*(W*H)+1) * (Nat.card (GMod d)ˣ : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

end RootTwoDot.GoldenTypeI

end
