import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part001

section
namespace RootTwoDot.GoldenTypeI
open GoldenGauss
open scoped Classical BigOperators


noncomputable def residueSum {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (f : R → ℂ) := ∑ a, χ⁻¹ a * f a

private theorem subconstant {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (hne : χ ≠ 1) (f : R → ℂ) (μ : ℂ) :
    residueSum χ (fun a => f a-μ) = residueSum χ f := by
  simp only [residueSum,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hne),zero_mul,sub_zero]



theorem large_cell_parseval {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    (J : Finset (MulChar R ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (f : R → ℂ) (μ : ℂ) (E : ℝ) (hd : ∀ a, ‖f a-μ‖ ≤ E) :
    (∑ χ ∈ J, ‖residueSum χ f‖^2) ≤
      (Fintype.card (MulChar R ℂ) : ℝ) * ((Fintype.card R : ℝ)*E^2) := by
  have hp := finite_multiplicative_parseval (fun a : R => f a-μ)
  calc
    _ = ∑ χ ∈ J, ‖residueSum χ (fun a => f a-μ)‖^2 :=
      Finset.sum_congr rfl fun χ h => by rw [subconstant χ (hJ χ h)]
    _ ≤ ∑ χ : MulChar R ℂ, ‖residueSum χ (fun a => f a-μ)‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ a : R, ‖f a-μ‖^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ ∑ _ : R, E^2 := Finset.sum_le_sum (fun a _ =>
          (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hd a))).mpr (hd a))
        _ = _ := by simp



theorem small_cell_parseval {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
    (J : Finset (MulChar R ℂ)) (f : R → ℕ) (C : ℝ) (hf : ∀ a, (f a : ℝ) ≤ C) :
    (∑ χ ∈ J, ‖residueSum χ (fun a => (f a : ℂ))‖^2) ≤
      (Fintype.card (MulChar R ℂ) : ℝ) * (C*∑ a, (f a : ℝ)) := by
  have hp := finite_multiplicative_parseval (fun a : R => (f a : ℂ))
  calc
    _ ≤ ∑ χ : MulChar R ℂ, ‖residueSum χ (fun a => (f a : ℂ))‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ a : R, ‖(f a : ℂ)‖^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ ∑ a : R, C*(f a : ℝ) := Finset.sum_le_sum (fun a _ => by
          rw [Complex.norm_natCast,pow_two]
          exact mul_le_mul_of_nonneg_right (hf a) (Nat.cast_nonneg _))
        _ = _ := (Finset.mul_sum ..).symm


theorem varying_prefix_cell_energy {κ β : Type*} (J : Finset κ) (B : Finset β)
    (v : κ → β → ℂ) (P : κ → Finset β) (K : ℕ)
    (hsub : ∀ χ ∈ J, P χ ⊆ B) (hcard : ∀ χ ∈ J, (P χ).card ≤ K) :
    (∑ χ ∈ J, ‖∑ c ∈ P χ, v χ c‖^2) ≤
      (K : ℝ)*∑ c ∈ B, ∑ χ ∈ J, ‖v χ c‖^2 := by
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum (fun χ hχ => ?_)
  have hsum := norm_sum_le (P χ) (v χ)
  calc
    _ ≤ (∑ c ∈ P χ, ‖v χ c‖)^2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr hsum
    _ ≤ ((P χ).card : ℝ)*∑ c ∈ P χ, ‖v χ c‖^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (P χ) (fun _ => (1 : ℝ)) (fun c => ‖v χ c‖)
    _ ≤ (K : ℝ)*∑ c ∈ B, ‖v χ c‖^2 := by
      apply mul_le_mul (by exact_mod_cast hcard χ hχ)
        (Finset.sum_le_sum_of_subset_of_nonneg (hsub χ hχ) (fun _ _ _ => sq_nonneg _))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)




theorem golden_strip_separation {r s Y : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hY : 0<Y)
    {n m : GoldenModulus.GZ} (hne : n ≠ m)
    (hstrip : |((n.re : ℝ)+(n.im : ℝ)*s)-((m.re : ℝ)+(m.im : ℝ)*s)| ≤ Y) :
    1/Y ≤ |((n.re : ℝ)+(n.im : ℝ)*r)-((m.re : ℝ)+(m.im : ℝ)*r)| := by
  let a := ((n-m).re : ℝ)
  let b := ((n-m).im : ℝ)
  have gen (w : GoldenModulus.GZ) : ((QuadraticAlgebra.norm w : ℤ) : ℝ) =
      ((w.re : ℝ)+(w.im : ℝ)*r)*((w.re : ℝ)+(w.im : ℝ)*s) := by
    simp only [QuadraticAlgebra.norm_def,one_mul,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
    linear_combination -((w.re : ℝ)*(w.im : ℝ))*htr - (w.im : ℝ)^2*hnm
  have hnorm : ((QuadraticAlgebra.norm (n-m) : ℤ) : ℝ) = (a+b*r)*(a+b*s) := gen _
  have hlow : 1 ≤ |((QuadraticAlgebra.norm (n-m) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (HinzBridge.norm_ne_zero (sub_ne_zero.mpr hne))
  have hr : a+b*r = ((n.re : ℝ)+(n.im : ℝ)*r)-((m.re : ℝ)+(m.im : ℝ)*r) := by
    simp [a,b,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]; ring
  have hs : a+b*s = ((n.re : ℝ)+(n.im : ℝ)*s)-((m.re : ℝ)+(m.im : ℝ)*s) := by
    simp [a,b,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]; ring
  rw [hnorm,abs_mul,hr,hs] at hlow
  exact (div_le_iff₀ hY).mpr (hlow.trans (mul_le_mul_of_nonneg_left hstrip (abs_nonneg _)))
end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI

open scoped Classical BigOperators

abbrev GZ := GoldenModulus.GZ
noncomputable def σ (r : ℝ) (n : GZ) : ℝ := (n.re : ℝ)+(n.im : ℝ)*r



theorem rectangle_pack {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (_hW : 0≤W) (hH : 0<H) (S : Finset GZ)
    (hbox : ∀ n ∈ S, L ≤ σ r n ∧ σ r n ≤ L+W ∧ V ≤ σ s n ∧ σ s n ≤ V+H) :
    S.card ≤ ⌊W*H⌋₊+1 := by
  let f (n : GZ) := ⌊(σ r n-L)*H⌋₊
  have hpre (n) (hn : n ∈ S) : 0 ≤ (σ r n-L)*H :=
    mul_nonneg (sub_nonneg.mpr (hbox n hn).1) hH.le
  have hf : Set.MapsTo f S (Finset.range (⌊W*H⌋₊+1)) := by
    intro n hn; apply Finset.mem_range.mpr; apply Nat.lt_succ_of_le
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [(hbox n hn).2.1]) hH.le)
  have hinj : (S : Set GZ).InjOn f := by
    intro n hn m hm heq
    by_contra! hne
    have hy : |σ s n-σ s m| ≤ H := by
      apply abs_le.mpr
      constructor <;> linarith [(hbox n hn).2.2.1,(hbox n hn).2.2.2,
          (hbox m hm).2.2.1,(hbox m hm).2.2.2]
    have hx : 1/H ≤ |σ r n-σ r m| := golden_strip_separation htr hnm hH hne hy
    have hx' := (div_le_iff₀ hH).mp hx
    have hfn := Nat.floor_le (hpre n hn)
    have hfm := Nat.floor_le (hpre m hm)
    have hfn' := Nat.lt_floor_add_one ((σ r n-L)*H)
    have hfm' := Nat.lt_floor_add_one ((σ r m-L)*H)
    change f n = f m at heq
    change (f n : ℝ) ≤ _ at hfn
    change (f m : ℝ) ≤ _ at hfm
    change _ < (f n : ℝ)+1 at hfn'
    change _ < (f m : ℝ)+1 at hfm'
    rw [heq] at hfn hfn'
    rw [←abs_of_pos hH,←abs_mul] at hx'
    have hlt : |(σ r n-σ r m)*H| < 1 := by
      apply abs_lt.mpr; constructor <;> nlinarith
    exact (not_lt_of_ge hx') hlt
  simpa using Finset.card_le_card_of_injOn f hf hinj

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open scoped Classical BigOperators


def inCell (r s L V W H : ℝ) (n : GZ) : Prop :=
  L < σ r n ∧ σ r n ≤ L+W ∧ V < σ s n ∧ σ s n ≤ V+H


theorem boundary_strip_count {r s L V W H dx dy C : ℝ}
    (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H) (hC : 0<C)
    (hx : |dx| ≤ C) (hy : |dy| ≤ C)
    (A B : Finset GZ) (hA : ∀ n ∈ A, inCell r s L V W H n)
    (hB : ∀ n, inCell r s (L+dx) (V+dy) W H n → n ∈ B) :
    (A \ B).card ≤ 2*(⌊C*H⌋₊+1)+2*(⌊W*C⌋₊+1) := by
  let P := A.filter (fun n => σ r n ≤ L+C)
  let Q := A.filter (fun n => L+W-C ≤ σ r n)
  let R := A.filter (fun n => σ s n ≤ V+C)
  let T := A.filter (fun n => V+H-C ≤ σ s n)
  have hP : P.card ≤ ⌊C*H⌋₊+1 := by
    apply rectangle_pack (L:=L) (V:=V) htr hnm hC.le hH
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,_,b,c⟩ := hA n h
    exact ⟨a.le,hh,b.le,c⟩
  have hQ : Q.card ≤ ⌊C*H⌋₊+1 := by
    apply rectangle_pack (L:=L+W-C) (V:=V) htr hnm hC.le hH
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨_,a,b,c⟩ := hA n h
    exact ⟨hh,by linarith,b.le,c⟩
  have hR : R.card ≤ ⌊W*C⌋₊+1 := by
    apply rectangle_pack (L:=L) (V:=V) htr hnm hW.le hC
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,b,c,_⟩ := hA n h
    exact ⟨a.le,b,c.le,hh⟩
  have hT : T.card ≤ ⌊W*C⌋₊+1 := by
    apply rectangle_pack (L:=L) (V:=V+H-C) htr hnm hW.le hC
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,b,_,c⟩ := hA n h
    exact ⟨a.le,b,hh,by linarith⟩
  have hsub : A \ B ⊆ ((P ∪ Q) ∪ R) ∪ T := by
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hn
    by_contra hh
    simp only [P,Q,R,T,Finset.mem_union,Finset.mem_filter,ha,true_and,not_or,not_le] at hh
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hh
    obtain ⟨hx0,hx1⟩ := abs_le.mp hx
    obtain ⟨hy0,hy1⟩ := abs_le.mp hy
    exact hb (hB n ⟨by linarith,by linarith,by linarith,by linarith⟩)
  have hz := Finset.card_le_card hsub
  have h1 := Finset.card_union_le P Q
  have h2 := Finset.card_union_le (P ∪ Q) R
  have h3 := Finset.card_union_le ((P ∪ Q) ∪ R) T
  omega



theorem translated_count_difference {r s L V W H dx dy C : ℝ}
    (htr : r+s=2) (hnm : r*s= -1) (hW : 0<W) (hH : 0<H) (hC : 0<C)
    (hx : |dx| ≤ C) (hy : |dy| ≤ C) (A B : Finset GZ)
    (hA : ∀ n, n ∈ A ↔ inCell r s L V W H n)
    (hB : ∀ n, n ∈ B ↔ inCell r s (L+dx) (V+dy) W H n) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ 2*((⌊C*H⌋₊ : ℕ):ℝ)+2*((⌊W*C⌋₊ : ℕ):ℝ)+4 := by
  have hab := boundary_strip_count htr hnm hW hH hC hx hy A B
    (fun n hn => (hA n).mp hn) (fun n hh => (hB n).mpr hh)
  have hba := boundary_strip_count (L:=L+dx) (V:=V+dy) htr hnm hW hH hC
    (dx:= -dx) (dy:= -dy) (by simpa using hx) (by simpa using hy) B A
    (fun n hn => (hB n).mp hn) (fun n hh => (hA n).mpr (by simpa using hh))
  have hz1 := Finset.card_sdiff_add_card_inter A B
  have hz2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hz2
  apply abs_le.mpr
  constructor
  · have h : B.card ≤ A.card + (2*(⌊C*H⌋₊+1)+2*(⌊W*C⌋₊+1)) := by omega
    exact_mod_cast (by omega : -((2*(⌊C*H⌋₊ : ℤ))+2*(⌊W*C⌋₊ : ℤ)+4) ≤ (A.card : ℤ)-B.card)
  · exact_mod_cast (by omega : (A.card : ℤ)-B.card ≤ 2*(⌊C*H⌋₊ : ℤ)+2*(⌊W*C⌋₊ : ℤ)+4)

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open scoped Classical BigOperators



theorem reduce_translation {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (X Y : ℝ) : ∃ n : GZ, |X-σ r n| ≤ 2 ∧ |Y-σ s n| ≤ 2 := by
  obtain ⟨_,hr5,hs0,_⟩ := HinzBridge.roots_bounds htr hnm hr1
  have hsr : r-s ≠ 0 := by linarith
  let b := (X-Y)/(r-s)
  let a := X-b*r
  have hX : X=a+b*r := by dsimp [a]; ring
  have hY : Y=a+b*s := by dsimp [a,b]; field_simp; ring
  let i := ⌊a+1/2⌋
  let j := ⌊b+1/2⌋
  have hi : |a-i|≤1/2 := by
    apply abs_le.mpr; constructor <;> linarith [Int.floor_le (a+1/2),Int.lt_floor_add_one (a+1/2)]
  have hj : |b-j|≤1/2 := by
    apply abs_le.mpr; constructor <;> linarith [Int.floor_le (b+1/2),Int.lt_floor_add_one (b+1/2)]
  refine ⟨⟨i,j⟩,?_,?_⟩
  · change |X-((i : ℝ)+(j : ℝ)*r)|≤2
    rw [show X-((i : ℝ)+(j : ℝ)*r)=(a-i)+(b-j)*r by linear_combination hX]
    have h := abs_add_le (a-i) ((b-j)*r)
    rw [abs_mul,abs_of_pos (by linarith : 0<r)] at h
    nlinarith [mul_le_mul_of_nonneg_right hj (by linarith : 0≤r)]
  · change |Y-((i : ℝ)+(j : ℝ)*s)|≤2
    rw [show Y-((i : ℝ)+(j : ℝ)*s)=(a-i)+(b-j)*s by linear_combination hY]
    have h := abs_add_le (a-i) ((b-j)*s)
    rw [abs_mul,abs_of_neg hs0] at h
    nlinarith [mul_le_mul_of_nonneg_right hj (by linarith : 0≤ -s)]



theorem finite_cell {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) : Set.Finite {n : GZ | inCell r s L V W H n} := by
  by_contra hi
  obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hi (⌊W*H⌋₊+2)
  have h := rectangle_pack (L:=L) (V:=V) htr hnm hW.le hH S (fun n hn => by
    obtain ⟨ha,hb,hc,hd⟩ := hS hn
    exact ⟨ha.le,hb,hc.le,hd⟩)
  omega

noncomputable def cellPoints {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (L V : ℝ)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) : Finset GZ :=
  (finite_cell (L:=L) (V:=V) htr hnm hW hH).toFinset

@[simp] theorem mem_cellPoints {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (n : GZ) :
    n ∈ cellPoints htr hnm L V hW hH ↔ inCell r s L V W H n := Set.Finite.mem_toFinset _

private theorem σ_sub (r : ℝ) (a b : GZ) : σ r (a-b) = σ r a-σ r b := by
  simp [σ,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]; ring



theorem any_translate_difference {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (dx dy : ℝ) :
    |((cellPoints htr hnm L V hW hH).card : ℝ) -
       ((cellPoints htr hnm (L+dx) (V+dy) hW hH).card : ℝ)| ≤
      2*((⌊2*H⌋₊ : ℕ):ℝ)+2*((⌊W*2⌋₊ : ℕ):ℝ)+4 := by
  obtain ⟨g,hg,hh⟩ := reduce_translation htr hnm hr1 dx dy
  let X := L+(dx-σ r g)
  let Y := V+(dy-σ s g)
  let U := cellPoints htr hnm X Y hW hH
  let B := cellPoints htr hnm (L+dx) (V+dy) hW hH
  have hc : B.card = U.card := by
    refine Finset.card_nbij (fun n => n-g) ?_ ?_ ?_
    · intro n hn
      obtain ⟨a,b,c,d⟩ := (mem_cellPoints ..).mp (show n ∈ B from hn)
      apply (mem_cellPoints ..).mpr
      simp only [inCell,σ_sub,X,Y]; constructor
      · linarith
      · exact ⟨by linarith,by linarith,by linarith⟩
    · intro n _ m _ hn; exact sub_left_inj.mp hn
    · intro n hn
      obtain ⟨a,b,c,d⟩ := (mem_cellPoints ..).mp (show n ∈ U from hn)
      refine ⟨n+g,?_,by simp⟩
      apply (mem_cellPoints ..).mpr
      have hσ (z : ℝ) : σ z (n+g) = σ z n+σ z g := by
        simp [σ,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]; ring
      dsimp [X,Y] at a b c d
      simp only [inCell,hσ]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  change |_ - (B.card : ℝ)| ≤ _
  rw [hc]
  exact translated_count_difference htr hnm hW hH (by norm_num : (0:ℝ)<2) hg hh
    _ U (fun _ => mem_cellPoints ..) (fun _ => mem_cellPoints ..)

end RootTwoDot.GoldenTypeI

end

section
namespace RootTwoDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce evalRoot)
open scoped Classical BigOperators

theorem σ_add (r : ℝ) (a b : GZ) : σ r (a+b) = σ r a + σ r b := by
  simp [σ,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]; ring

theorem σ_mul {r : ℝ} (hr : r*r=1+2*r) (a b : GZ) : σ r (a*b) = σ r a * σ r b :=
  (evalRoot r hr).map_mul a b

theorem σ_norm {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (a : GZ) :
    ((QuadraticAlgebra.norm a : ℤ) : ℝ) = σ r a * σ s a := by
  simp only [σ,QuadraticAlgebra.norm_def,one_mul,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination -((a.re : ℝ)*(a.im : ℝ))*htr - (a.im : ℝ)^2*hnm

theorem positive_modulus_associate {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {d : GZ} (hd : d ≠ 0) :
    ∃ q : GZ, (Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ)) ∧
      0 < σ r q ∧ 0 < σ s q := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  obtain ⟨u,hu,hv⟩ := HinzBridge.exists_totally_positive_unit_mul d hd
  let q := (u : GZ)*d
  refine ⟨q, Ideal.span_singleton_eq_span_singleton.mpr
    (associated_unit_mul_left d (u : GZ) u.isUnit),?_⟩
  exact (HinzBridge.tp_iff_roots r s htr hnm q).mp ⟨hu,hv⟩

noncomputable def fiberCount {d : GZ} (A : Finset GZ) (a : GMod d) :=
  (A.filter (fun n => reduce d n = a)).card

theorem reduce_eq_iff_dvd_sub {d q : GZ}
    (hq : Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ))
    (a b : GZ) : reduce d a = reduce d b ↔ q ∣ a-b := by
  rw [← sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,←hq,Ideal.mem_span_singleton]



theorem fiber_count_cell {r s L V W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {d q : GZ}
    (hq : Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ))
    (hrq : 0<σ r q) (hsq : 0<σ s q) (a : GZ) :
    fiberCount (cellPoints htr hnm L V hW hH) (reduce d a) =
    (cellPoints htr hnm ((L-σ r a)/σ r q) ((V-σ s a)/σ s q)
       (div_pos hW hrq) (div_pos hH hsq)).card := by
  have hr : r*r=1+2*r := by linear_combination r*htr-hnm
  have hs : s*s=1+2*s := by linear_combination s*htr-hnm
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hq0 : q ≠ 0 := by rintro rfl; simp [σ] at hrq
  have hcell (b : GZ) : inCell r s L V W H (a+q*b) ↔
      inCell r s ((L-σ r a)/σ r q) ((V-σ s a)/σ s q) (W/σ r q) (H/σ s q) b := by
    simp only [inCell,σ_add,σ_mul hr,σ_mul hs,← add_div]
    rw [div_lt_iff₀ hrq,le_div_iff₀ hrq,div_lt_iff₀ hsq,le_div_iff₀ hsq]
    constructor <;> rintro ⟨A,B,C,D⟩ <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  unfold fiberCount
  symm
  refine Finset.card_nbij (fun b => a+q*b) ?_ ?_ ?_
  · intro b hb
    refine Finset.mem_filter.mpr ⟨(mem_cellPoints ..).mpr ((hcell b).mpr ((mem_cellPoints ..).mp hb)),?_⟩
    apply (reduce_eq_iff_dvd_sub hq _ _).mpr
    exact ⟨b,by ring⟩
  · intro b _ c _ hh
    exact mul_left_cancel₀ hq0 (add_left_cancel hh)
  · intro n hn
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
    obtain ⟨b,hb⟩ := (reduce_eq_iff_dvd_sub hq n a).mp he
    have heq : n = a+q*b := by linear_combination hb
    exact ⟨b,(mem_cellPoints ..).mpr ((hcell b).mp (heq ▸ ((mem_cellPoints ..).mp hn))),heq.symm⟩

-- The totally positive unit ε² has conjugate ε⁻² and balances both axes at once.
private def εsq : GZˣ := ⟨⟨1,2⟩,⟨5,-2⟩,by decide,by decide⟩

private theorem σ_zpow {r : ℝ} (hr : r*r=1+2*r) (u : GZˣ) (k : ℤ) :
    σ r ((u^k : GZˣ) : GZ) = (σ r u)^k := by
  let f := Units.map (evalRoot r hr)
  change ((f (u^k) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ)^k
  rw [map_zpow,Units.val_zpow_eq_zpow_val]



theorem balanced_modulus_associate {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0) :
    let V := W*H/(Nat.card (GMod d) : ℝ)
    ∃ q : GZ, (Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ)) ∧
      0 < σ r q ∧ 0 < σ s q ∧
      W/σ r q * (H/σ s q) = V ∧
      W/σ r q ≤ r*Real.sqrt V ∧ H/σ s q ≤ r*Real.sqrt V := by
  dsimp only
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hr : r*r=1+2*r := by linear_combination r*htr-hnm
  have hs : s*s=1+2*s := by linear_combination s*htr-hnm
  obtain ⟨q,hq,hqr,hqs⟩ := positive_modulus_associate htr hnm hd
  let A := W/σ r q
  let B := H/σ s q
  have hA0 : 0<A := div_pos hW hqr
  have hB0 : 0<B := div_pos hH hqs
  let T := Real.sqrt (A*B)
  have hT : 0<T := Real.sqrt_pos.mpr (mul_pos hA0 hB0)
  have hT2 : T^2=A*B := Real.sq_sqrt (mul_pos hA0 hB0).le
  let K := 1+2*r
  have hr0 := zero_lt_one.trans hr1
  have hK : 1<K := by dsimp [K]; linarith
  have hK0 := zero_lt_one.trans hK
  have hsinv : 1+2*s=K⁻¹ := by
    apply mul_right_cancel₀ hK0.ne'
    rw [inv_mul_cancel₀ hK0.ne']
    dsimp [K]; linear_combination 2*htr+4*hnm
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow (div_pos (mul_pos hr0 hT) hA0) hK
  let u : GZˣ := εsq^(-k)
  let q' := (u : GZ)*q
  have hqr' : σ r q' = (K^k)⁻¹ * σ r q := by
    dsimp only [q',u]
    rw [σ_mul hr,σ_zpow hr,zpow_neg,show σ r (εsq : GZ) = K by
      change ((1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ)*r = K; norm_num [K]]
  have hqs' : σ s q' = K^k * σ s q := by
    dsimp only [q',u]
    rw [σ_mul hs,σ_zpow hs,zpow_neg,show σ s (εsq : GZ) = K⁻¹ by
      change ((1 : ℤ) : ℝ) + ((2 : ℤ) : ℝ)*s = K⁻¹
      norm_num
      exact hsinv, inv_zpow, inv_inv]
  have hKr := zpow_pos hK0 k
  have hqr0 : 0<σ r q' := hqr' ▸ mul_pos (inv_pos.mpr hKr) hqr
  have hqs0 : 0<σ s q' := hqs' ▸ mul_pos hKr hqs
  have hei : W/σ r q' = K^k*A := by
    rw [hqr']; dsimp [A]; field_simp
  have hej : H/σ s q' = (K^k)⁻¹*B := by
    rw [hqs']; dsimp [B]; field_simp
  have hl : W/σ r q' ≤ r*T := by rw [hei]; exact (le_div_iff₀ hA0).mp hlo
  have hp : W/σ r q'*(H/σ s q') = A*B := by
    rw [hei,hej]; field_simp
  have hu : r*T < K*(W/σ r q') := by
    have hh := (div_lt_iff₀ hA0).mp hhi
    rw [zpow_add_one₀ hK0.ne'] at hh
    rw [hei]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  have hu' : T < r*(W/σ r q') := by
    apply (mul_lt_mul_iff_right₀ hr0).mp
    rw [← mul_assoc, hr]
    exact hu
  have hright : H/σ s q' ≤ r*T := by
    apply (mul_le_mul_iff_right₀ (div_pos hW hqr0)).mp
    rw [hp,←hT2]
    nlinarith only [mul_lt_mul_of_pos_right hu' hT]
  have hspan : Ideal.span ({q'} : Set GZ) = Ideal.span ({d} : Set GZ) :=
    (Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left q _ u.isUnit)).trans hq
  have hc : (Nat.card (GMod d) : ℝ) = σ r q * σ s q := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_of_pos (mul_pos hqr hqs)]
  have hAB : A*B = W*H/(Nat.card (GMod d) : ℝ) := by
    rw [hc]; dsimp [A,B]; ring
  exact ⟨q',hspan,hqr0,hqs0,hp.trans hAB,hAB ▸ hl,hAB ▸ hright⟩

theorem balanced_sum_le {r s A B V : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hA0 : 0<A) (hB0 : 0<B) (hp : A*B=V)
    (hA : A≤r*Real.sqrt V) (hB : B≤r*Real.sqrt V) :
    A+B ≤ (r-s)*Real.sqrt V := by
  have hV : 0<V := hp ▸ mul_pos hA0 hB0
  have hT := Real.sqrt_pos.mpr hV
  have hr := (HinzBridge.roots_bounds htr hnm hr1).1
  apply (mul_le_mul_iff_right₀ (mul_pos (by linarith : 0<r) hT)).mp
  have h := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
  linear_combination h + hp - Real.sq_sqrt hV.le + (Real.sqrt V)^2 * hnm

theorem balanced_diff_le {r s A B V : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hA0 : 0<A) (hB0 : 0<B) (hp : A*B=V)
    (hA : A≤r*Real.sqrt V) (hB : B≤r*Real.sqrt V) :
    |A-B| ≤ 2*Real.sqrt V := by
  have hV : 0<V := hp ▸ mul_pos hA0 hB0
  have hsum := balanced_sum_le htr hnm hr1 hA0 hB0 hp hA hB
  have h2 := (sq_le_sq₀ (add_pos hA0 hB0).le ((add_pos hA0 hB0).le.trans hsum)).mpr hsum
  have he : (r-s)^2=8 := by linear_combination (r+s+2)*htr - 4*hnm
  rw [mul_pow, he, Real.sq_sqrt hV.le] at h2
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * Real.sqrt V)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hV.le]
  nlinarith only [h2,hp]

theorem balanced_sum_three_le {r s A B V : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hr1 : 1<r) (hA0 : 0<A) (hB0 : 0<B) (hp : A*B=V)
    (hA : A≤r*Real.sqrt V) (hB : B≤r*Real.sqrt V) :
    A+B ≤ 3*Real.sqrt V := by
  refine (balanced_sum_le htr hnm hr1 hA0 hB0 hp hA hB).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [(HinzBridge.roots_bounds htr hnm hr1).2.1])
    (Real.sqrt_nonneg V)

end RootTwoDot.GoldenTypeI

end
