import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part001

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part002.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.GoldenTypeI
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

theorem golden_strip_separation {r s Y : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hY : 0<Y)
    {n m : GoldenModulus.GZ} (hne : n ≠ m)
    (hstrip : |((n.re : ℝ)+(n.im : ℝ)*s)-((m.re : ℝ)+(m.im : ℝ)*s)| ≤ Y) :
    1/Y ≤ |((n.re : ℝ)+(n.im : ℝ)*r)-((m.re : ℝ)+(m.im : ℝ)*r)| := by
  let a := ((n-m).re : ℝ)
  let b := ((n-m).im : ℝ)
  have gen (w : GoldenModulus.GZ) : ((QuadraticAlgebra.norm w : ℤ) : ℝ) =
      ((w.re : ℝ)+(w.im : ℝ)*r)*((w.re : ℝ)+(w.im : ℝ)*s) := by
    simp only [QuadraticAlgebra.norm_def,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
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
end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI

open scoped Classical BigOperators

abbrev GZ := GoldenModulus.GZ
noncomputable def σ (r : ℝ) (n : GZ) : ℝ := (n.re : ℝ)+(n.im : ℝ)*r

/-- Orientation of the second embedding in a quotient rectangle. -/
noncomputable def axis (o : Bool) (s : ℝ) (n : GZ) : ℝ :=
  if o then -σ s n else σ s n

noncomputable def orient (o : Bool) (x : ℝ) : Bool :=
  if 0 < x then o else !o

theorem axis_abs_sub (o : Bool) (s : ℝ) (a b : GZ) :
    |axis o s a-axis o s b|=|σ s a-σ s b| := by
  cases o
  · rfl
  · change |(-σ s a) - (-σ s b)|=_
    rw [show -σ s a - -σ s b = -(σ s a-σ s b) by ring, abs_neg]

theorem axis_add (o : Bool) (s : ℝ) (a b : GZ) :
    axis o s (a+b)=axis o s a+axis o s b := by
  cases o <;> simp [axis,σ,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;> ring

theorem axis_sub (o : Bool) (s : ℝ) (a b : GZ) :
    axis o s (a-b)=axis o s a-axis o s b := by
  cases o <;> simp [axis,σ,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub] <;> ring

theorem axis_zero (o : Bool) (s : ℝ) : axis o s 0=0 := by
  cases o <;> simp [axis,σ]

theorem oriented_rectangle_pack (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (_hW : 0≤W) (hH : 0<H) (S : Finset GZ)
    (hbox : ∀ n ∈ S, L ≤ σ r n ∧ σ r n ≤ L+W ∧ V ≤ axis o s n ∧ axis o s n ≤ V+H) :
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
    have hy : |axis o s n-axis o s m| ≤ H := by
      apply abs_le.mpr
      constructor <;> linarith [(hbox n hn).2.2.1,(hbox n hn).2.2.2,
          (hbox m hm).2.2.1,(hbox m hm).2.2.2]
    rw [axis_abs_sub] at hy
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

theorem rectangle_pack {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (_hW : 0≤W) (hH : 0<H) (S : Finset GZ)
    (hbox : ∀ n ∈ S, L ≤ σ r n ∧ σ r n ≤ L+W ∧ V ≤ σ s n ∧ σ s n ≤ V+H) :
    S.card ≤ ⌊W*H⌋₊+1 :=
  oriented_rectangle_pack false htr hnm _hW hH S hbox

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open scoped Classical BigOperators

def inCell (r s L V W H : ℝ) (n : GZ) : Prop :=
  L < σ r n ∧ σ r n ≤ L+W ∧ V < σ s n ∧ σ s n ≤ V+H

def oriented_inCell (o : Bool) (r s L V W H : ℝ) (n : GZ) : Prop :=
  L < σ r n ∧ σ r n ≤ L+W ∧ V < axis o s n ∧ axis o s n ≤ V+H

theorem oriented_boundary_strip_count (o : Bool) {r s L V W H dx dy C : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hW : 0<W) (hH : 0<H) (hC : 0<C)
    (hx : |dx| ≤ C) (hy : |dy| ≤ C)
    (A B : Finset GZ) (hA : ∀ n ∈ A, oriented_inCell o r s L V W H n)
    (hB : ∀ n, oriented_inCell o r s (L+dx) (V+dy) W H n → n ∈ B) :
    (A \ B).card ≤ 2*(⌊C*H⌋₊+1)+2*(⌊W*C⌋₊+1) := by
  let P := A.filter (fun n => σ r n ≤ L+C)
  let Q := A.filter (fun n => L+W-C ≤ σ r n)
  let R := A.filter (fun n => axis o s n ≤ V+C)
  let T := A.filter (fun n => V+H-C ≤ axis o s n)
  have hP : P.card ≤ ⌊C*H⌋₊+1 := by
    apply oriented_rectangle_pack o (L:=L) (V:=V) htr hnm hC.le hH
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,_,b,c⟩ := hA n h
    exact ⟨a.le,hh,b.le,c⟩
  have hQ : Q.card ≤ ⌊C*H⌋₊+1 := by
    apply oriented_rectangle_pack o (L:=L+W-C) (V:=V) htr hnm hC.le hH
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨_,a,b,c⟩ := hA n h
    exact ⟨hh,by linarith,b.le,c⟩
  have hR : R.card ≤ ⌊W*C⌋₊+1 := by
    apply oriented_rectangle_pack o (L:=L) (V:=V) htr hnm hW.le hC
    intro n hn; obtain ⟨h,hh⟩ := Finset.mem_filter.mp hn
    obtain ⟨a,b,c,_⟩ := hA n h
    exact ⟨a.le,b,c.le,hh⟩
  have hT : T.card ≤ ⌊W*C⌋₊+1 := by
    apply oriented_rectangle_pack o (L:=L) (V:=V+H-C) htr hnm hW.le hC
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

theorem oriented_translated_count_difference (o : Bool) {r s L V W H dx dy C : ℝ}
    (htr : r+s=6) (hnm : r*s= -2) (hW : 0<W) (hH : 0<H) (hC : 0<C)
    (hx : |dx| ≤ C) (hy : |dy| ≤ C) (A B : Finset GZ)
    (hA : ∀ n, n ∈ A ↔ oriented_inCell o r s L V W H n)
    (hB : ∀ n, n ∈ B ↔ oriented_inCell o r s (L+dx) (V+dy) W H n) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ 2*((⌊C*H⌋₊ : ℕ):ℝ)+2*((⌊W*C⌋₊ : ℕ):ℝ)+4 := by
  have hab := oriented_boundary_strip_count o htr hnm hW hH hC hx hy A B
    (fun n hn => (hA n).mp hn) (fun n hh => (hB n).mpr hh)
  have hba := oriented_boundary_strip_count o (L:=L+dx) (V:=V+dy) htr hnm hW hH hC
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

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open scoped Classical BigOperators

theorem reduce_translation {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (X Y : ℝ) : ∃ n : GZ, |X-σ r n| ≤ 4 ∧ |Y-σ s n| ≤ 4 := by
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hr2 : r<19/3 := by nlinarith
  have hrl : 6<r := by
    by_contra! hc
    nlinarith [mul_nonneg (by linarith : 0≤r) (sub_nonneg.mpr hc)]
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
  · change |X-((i : ℝ)+(j : ℝ)*r)|≤4
    rw [show X-((i : ℝ)+(j : ℝ)*r)=(a-i)+(b-j)*r by linear_combination hX]
    have h := abs_add_le (a-i) ((b-j)*r)
    rw [abs_mul,abs_of_pos (by linarith : 0<r)] at h
    nlinarith [mul_le_mul_of_nonneg_right hj (by linarith : 0≤r)]
  · change |Y-((i : ℝ)+(j : ℝ)*s)|≤4
    rw [show Y-((i : ℝ)+(j : ℝ)*s)=(a-i)+(b-j)*s by linear_combination hY]
    have h := abs_add_le (a-i) ((b-j)*s)
    rw [abs_mul,abs_of_neg (by linarith : s<0)] at h
    nlinarith [mul_le_mul_of_nonneg_right hj (by linarith : 0≤ -s)]

theorem oriented_reduce_translation (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (X Y : ℝ) : ∃ n : GZ, |X-σ r n| ≤ 4 ∧ |Y-axis o s n| ≤ 4 := by
  cases o
  · exact reduce_translation htr hnm hr1 X Y
  · obtain ⟨n,hx,hy⟩ := reduce_translation htr hnm hr1 X (-Y)
    refine ⟨n,hx,?_⟩
    change |Y - -σ s n|≤4
    rw [show Y - -σ s n = -(-Y-σ s n) by ring,abs_neg]
    exact hy

theorem oriented_finite_cell (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) : Set.Finite {n : GZ | oriented_inCell o r s L V W H n} := by
  by_contra hi
  obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hi (⌊W*H⌋₊+2)
  have h := oriented_rectangle_pack o (L:=L) (V:=V) htr hnm hW.le hH S (fun n hn => by
    obtain ⟨ha,hb,hc,hd⟩ := hS hn
    exact ⟨ha.le,hb,hc.le,hd⟩)
  omega

noncomputable def oriented_cellPoints (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (L V : ℝ)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) : Finset GZ :=
  (oriented_finite_cell o (L:=L) (V:=V) htr hnm hW hH).toFinset

@[simp] theorem mem_oriented_cellPoints (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (n : GZ) :
    n ∈ oriented_cellPoints o htr hnm L V hW hH ↔ oriented_inCell o r s L V W H n := Set.Finite.mem_toFinset _

noncomputable def cellPoints {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (L V : ℝ)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) : Finset GZ :=
  oriented_cellPoints false htr hnm L V hW hH

@[simp] theorem mem_cellPoints {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (n : GZ) :
    n ∈ cellPoints htr hnm L V hW hH ↔ inCell r s L V W H n :=
  mem_oriented_cellPoints false htr hnm hW hH n

private theorem σ_sub (r : ℝ) (a b : GZ) : σ r (a-b) = σ r a-σ r b := by
  simp [σ,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]; ring

theorem oriented_any_translate_difference (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) (dx dy : ℝ) :
    |((oriented_cellPoints o htr hnm L V hW hH).card : ℝ) -
       ((oriented_cellPoints o htr hnm (L+dx) (V+dy) hW hH).card : ℝ)| ≤
      2*((⌊4*H⌋₊ : ℕ):ℝ)+2*((⌊W*4⌋₊ : ℕ):ℝ)+4 := by
  obtain ⟨g,hg,hh⟩ := oriented_reduce_translation o htr hnm hr1 dx dy
  let X := L+(dx-σ r g)
  let Y := V+(dy-axis o s g)
  let U := oriented_cellPoints o htr hnm X Y hW hH
  let B := oriented_cellPoints o htr hnm (L+dx) (V+dy) hW hH
  have hc : B.card = U.card := by
    refine Finset.card_nbij (fun n => n-g) ?_ ?_ ?_
    · intro n hn
      obtain ⟨a,b,c,d⟩ := (mem_oriented_cellPoints ..).mp (show n ∈ B from hn)
      apply (mem_oriented_cellPoints ..).mpr
      simp only [oriented_inCell,axis_sub,σ_sub,X,Y]; constructor
      · linarith
      · exact ⟨by linarith,by linarith,by linarith⟩
    · intro n _ m _ hn; exact sub_left_inj.mp hn
    · intro n hn
      obtain ⟨a,b,c,d⟩ := (mem_oriented_cellPoints ..).mp (show n ∈ U from hn)
      refine ⟨n+g,?_,by simp⟩
      apply (mem_oriented_cellPoints ..).mpr
      have hσ (z : ℝ) : σ z (n+g) = σ z n+σ z g := by
        simp [σ,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]; ring
      dsimp [X,Y] at a b c d
      simp only [oriented_inCell,axis_add,hσ]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  change |_ - (B.card : ℝ)| ≤ _
  rw [hc]
  exact oriented_translated_count_difference o htr hnm hW hH (by norm_num : (0:ℝ)<4) hg hh
    _ U (fun _ => mem_oriented_cellPoints ..) (fun _ => mem_oriented_cellPoints ..)

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce evalRoot)
open scoped Classical BigOperators

theorem σ_add (r : ℝ) (a b : GZ) : σ r (a+b) = σ r a + σ r b := by
  simp [σ,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]; ring

theorem σ_mul {r : ℝ} (hr : r*r=2+6*r) (a b : GZ) : σ r (a*b) = σ r a * σ r b :=
  (evalRoot r hr).map_mul a b

theorem σ_norm {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (a : GZ) :
    ((QuadraticAlgebra.norm a : ℤ) : ℝ) = σ r a * σ s a := by
  simp only [σ,QuadraticAlgebra.norm_def,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  linear_combination -((a.re : ℝ)*(a.im : ℝ))*htr - (a.im : ℝ)^2*hnm

theorem axis_mul (o : Bool) {s : ℝ} (hs : s*s=2+6*s) (q b : GZ) :
    axis o s (q*b) = |σ s q| * axis (orient o (σ s q)) s b := by
  by_cases hq : 0 < σ s q
  · cases o <;> simp [axis,orient,σ_mul hs,hq,abs_of_pos hq]
  · cases o <;> simp [axis,orient,σ_mul hs,hq,abs_of_nonpos (le_of_not_gt hq)]

theorem σ_mul_orient {s : ℝ} (hs : s*s=2+6*s) (q b : GZ) :
    σ s (q*b) = |σ s q| * axis (orient false (σ s q)) s b :=
  axis_mul false hs q b

theorem positive_modulus_associate {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {d : GZ} (hd : d ≠ 0) :
    ∃ q : GZ, (Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ)) ∧
      0 < σ r q ∧ 0 < |σ s q| := by
  have hx : σ r d * σ s d ≠ 0 := by
    rw [←σ_norm htr hnm]
    exact_mod_cast HinzBridge.norm_ne_zero hd
  have hr := left_ne_zero_of_mul hx
  have hs := right_ne_zero_of_mul hx
  rcases lt_or_gt_of_ne hr with h | h
  · refine ⟨-d, by rw [Ideal.span_singleton_neg], ?_, ?_⟩
    · have e : σ r (-d) = -σ r d := by
        simp [σ,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]; ring
      rw [e]
      exact neg_pos.mpr h
    · have e : σ s (-d) = -σ s d := by
        simp [σ,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]; ring
      rw [e,abs_neg]
      exact abs_pos.mpr hs
  · exact ⟨d,rfl,h,abs_pos.mpr hs⟩

noncomputable def fiberCount {d : GZ} (A : Finset GZ) (a : GMod d) :=
  (A.filter (fun n => reduce d n = a)).card

theorem reduce_eq_iff_dvd_sub {d q : GZ}
    (hq : Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ))
    (a b : GZ) : reduce d a = reduce d b ↔ q ∣ a-b := by
  rw [← sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,←hq,Ideal.mem_span_singleton]

set_option maxHeartbeats 900000 in
theorem oriented_fiber_count_cell (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d q : GZ}
    (hq : Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ))
    (hrq : 0<σ r q) (hsq : 0 < |σ s q|) (a : GZ) :
    fiberCount (oriented_cellPoints o htr hnm L V hW hH) (reduce d a) =
    (oriented_cellPoints (orient o (σ s q)) htr hnm ((L-σ r a)/σ r q) ((V-axis o s a)/|σ s q|)
       (div_pos hW hrq) (div_pos hH hsq)).card := by
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs : s*s=2+6*s := by linear_combination s*htr-hnm
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hq0 : q ≠ 0 := by rintro rfl; simp [σ] at hrq
  have hcell (b : GZ) : oriented_inCell o r s L V W H (a+q*b) ↔
      oriented_inCell (orient o (σ s q)) r s ((L-σ r a)/σ r q) ((V-axis o s a)/|σ s q|) (W/σ r q) (H/|σ s q|) b := by
    simp only [oriented_inCell,axis_add,σ_add,σ_mul hr,axis_mul o hs,← add_div]
    rw [div_lt_iff₀ hrq,le_div_iff₀ hrq,div_lt_iff₀ hsq,le_div_iff₀ hsq]
    constructor <;> rintro ⟨A,B,C,D⟩ <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  unfold fiberCount
  symm
  refine Finset.card_nbij (fun b => a+q*b) ?_ ?_ ?_
  · intro b hb
    refine Finset.mem_filter.mpr ⟨(mem_oriented_cellPoints ..).mpr ((hcell b).mpr ((mem_oriented_cellPoints ..).mp hb)),?_⟩
    apply (reduce_eq_iff_dvd_sub hq _ _).mpr
    exact ⟨b,by ring⟩
  · intro b _ c _ hh
    exact mul_left_cancel₀ hq0 (add_left_cancel hh)
  · intro n hn
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
    obtain ⟨b,hb⟩ := (reduce_eq_iff_dvd_sub hq n a).mp he
    have heq : n = a+q*b := by linear_combination hb
    exact ⟨b,(mem_oriented_cellPoints ..).mpr ((hcell b).mp (heq ▸ ((mem_oriented_cellPoints ..).mp hn))),heq.symm⟩

theorem fiber_count_cell {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d q : GZ}
    (hq : Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ))
    (hrq : 0<σ r q) (hsq : 0 < |σ s q|) (a : GZ) :
    fiberCount (cellPoints htr hnm L V hW hH) (reduce d a) =
    (oriented_cellPoints (orient false (σ s q)) htr hnm ((L-σ r a)/σ r q) ((V-σ s a)/|σ s q|)
       (div_pos hW hrq) (div_pos hH hsq)).card :=
  oriented_fiber_count_cell false htr hnm hW hH hq hrq hsq a

private def φsq : GZˣ := ⟨⟨1,3⟩,⟨19,-3⟩,by decide,by decide⟩

private theorem σ_zpow {r : ℝ} (hr : r*r=2+6*r) (u : GZˣ) (k : ℤ) :
    σ r ((u^k : GZˣ) : GZ) = (σ r u)^k := by
  let f := Units.map (evalRoot r hr)
  change ((f (u^k) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ)^k
  rw [map_zpow,Units.val_zpow_eq_zpow_val]

set_option maxHeartbeats 800000 in
theorem balanced_modulus_associate {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0) :
    let V := W*H/(Nat.card (GMod d) : ℝ)
    ∃ q : GZ, (Ideal.span ({q} : Set GZ) = Ideal.span ({d} : Set GZ)) ∧
      0 < σ r q ∧ 0 < |σ s q| ∧
      W/σ r q * (H/|σ s q|) = V ∧
      W/σ r q ≤ 5*Real.sqrt V ∧ W/σ r q + H/|σ s q| ≤ 19/4*Real.sqrt V := by
  dsimp only
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hr : r*r=2+6*r := by linear_combination r*htr-hnm
  have hs : s*s=2+6*s := by linear_combination s*htr-hnm
  obtain ⟨q,hq,hqr,hqs⟩ := positive_modulus_associate htr hnm hd
  let A := W/σ r q
  let B := H/|σ s q|
  have hA0 : 0<A := div_pos hW hqr
  have hB0 : 0<B := div_pos hH hqs
  let T := Real.sqrt (A*B)
  have hT : 0<T := Real.sqrt_pos.mpr (mul_pos hA0 hB0)
  have hT2 : T^2=A*B := Real.sq_sqrt (mul_pos hA0 hB0).le
  let K := 1+3*r
  have hK : 1<K := by dsimp [K]; linarith
  have hK0 := zero_lt_one.trans hK
  have hr2 : r<19/3 := by nlinarith
  have hK3 : K ≤ 20 := by dsimp [K]; linarith
  have hsinv : 1+3*s=K⁻¹ := by
    apply mul_right_cancel₀ hK0.ne'
    rw [inv_mul_cancel₀ hK0.ne']
    dsimp [K]; linear_combination 3*htr+9*hnm
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow (div_pos (show 0<(9/2)*T by positivity) hA0) hK
  let u : GZˣ := φsq^(-k)
  let q' := (u : GZ)*q
  have hqr' : σ r q' = (K^k)⁻¹ * σ r q := by
    dsimp only [q',u]
    rw [σ_mul hr,σ_zpow hr,zpow_neg]
    rw [show σ r (φsq : GZ)=K by simp [σ,φsq,K]]
  have hqs' : |σ s q'| = K^k * |σ s q| := by
    dsimp only [q',u]
    rw [σ_mul hs,σ_zpow hs,zpow_neg,show σ s (φsq : GZ) = K⁻¹ by
      simpa [σ,φsq] using hsinv, inv_zpow, inv_inv,abs_mul,abs_of_pos (zpow_pos hK0 k)]
  have hKr := zpow_pos hK0 k
  have hqr0 : 0<σ r q' := hqr' ▸ mul_pos (inv_pos.mpr hKr) hqr
  have hqs0 : 0 < |σ s q'| := hqs' ▸ mul_pos hKr hqs
  have hei : W/σ r q' = K^k*A := by
    rw [hqr']; dsimp [A]; field_simp
  have hej : H/|σ s q'| = (K^k)⁻¹*B := by
    rw [hqs']; dsimp [B]; field_simp
  have hl : W/σ r q' ≤ (9/2)*T := hei.symm ▸ (le_div_iff₀ hA0).mp hlo
  have hp : W/σ r q'*(H/|σ s q'|) = A*B := by
    rw [hei,hej]; field_simp
  have hu : (9/2)*T < K*(W/σ r q') := by
    have hh := (div_lt_iff₀ hA0).mp hhi
    rw [zpow_add_one₀ hK0.ne'] at hh
    rw [hei]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh
  have hright : H/|σ s q'| ≤ (9/2)*T := by
    apply (mul_le_mul_iff_right₀ (div_pos hW hqr0)).mp
    rw [hp,←hT2]
    have hh := mul_lt_mul_of_pos_right hu hT
    have h3 := mul_le_mul_of_nonneg_right hK3 (mul_pos (div_pos hW hqr0) hT).le
    linarith only [hh,h3,mul_pos (div_pos hW hqr0) hT]
  have hsum : W/σ r q' + H/|σ s q'| ≤ 19/4*T := by
    apply (mul_le_mul_iff_right₀ hT).mp
    have hh := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hright)
    linarith only [hh,hp,hT2,sq_nonneg T]
  have hspan : Ideal.span ({q'} : Set GZ) = Ideal.span ({d} : Set GZ) :=
    (Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left q _ u.isUnit)).trans hq
  have hc : (Nat.card (GMod d) : ℝ) = σ r q * |σ s q| := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_mul,abs_of_pos hqr]
  have hAB : A*B = W*H/(Nat.card (GMod d) : ℝ) := by
    rw [hc]; dsimp [A,B]; ring
  exact ⟨q',hspan,hqr0,hqs0,hp.trans hAB,hAB ▸ (show W/σ r q' ≤ 5*T by linarith),hAB ▸ hsum⟩

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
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

theorem oriented_small_box_character_energy (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0) (hs : W*H < (Nat.card (GMod d) : ℝ))
    (J : Finset (MulChar (GMod d) ℂ)) :
    charCellEnergy J (oriented_cellPoints o htr hnm L V hW hH) ≤ (oriented_cellPoints o htr hnm L V hW hH).card := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  let A := oriented_cellPoints o htr hnm L V hW hH
  obtain ⟨q,hq,hrq,hsq⟩ := positive_modulus_associate htr hnm hd
  have hcard : (Nat.card (GMod d) : ℝ) = σ r q*|σ s q| := by
    have ha : Nat.card (GMod d) = Nat.card (GMod q) := by unfold GMod; rw [hq]
    rw [ha,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,σ_norm htr hnm,
      abs_mul,abs_of_pos hrq]
  have harea : W/σ r q*(H/|σ s q|) < 1 := by
    rw [hcard] at hs
    calc _ = W*H/(σ r q*|σ s q|) := by ring
         _ < 1 := (div_lt_one (mul_pos hrq hsq)).mpr hs
  have hsml (a : GMod d) : (fiberCount A a : ℝ) ≤ 1 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {d}) a
    rw [oriented_fiber_count_cell o htr hnm hW hH hq hrq hsq p]
    have h := oriented_rectangle_pack (orient o (σ s q)) htr hnm (div_pos hW hrq).le (div_pos hH hsq)
      (oriented_cellPoints (orient o (σ s q)) htr hnm ((L-σ r p)/σ r q) ((V-axis o s p)/|σ s q|) (div_pos hW hrq) (div_pos hH hsq))
      (fun n hn => by
        obtain ⟨a,b,c,d⟩ := (mem_oriented_cellPoints ..).mp hn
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

set_option maxHeartbeats 600000 in
theorem oriented_large_box_character_energy (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (hbig : (Nat.card (GMod d) : ℝ) ≤ W*H)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) :
    charCellEnergy J (oriented_cellPoints o htr hnm L V hW hH) ≤ 2500*(W*H) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  let A := oriented_cellPoints o htr hnm L V hW hH
  let m : ℝ := (Nat.card (GMod d) : ℝ)
  let t := W*H/m
  have hm : 0<m := by dsimp [m]; rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have ht : 1≤t := (le_div_iff₀ hm).mpr (by simpa only [one_mul] using hbig)
  have hT : 1≤Real.sqrt t := by nlinarith [Real.sq_sqrt (zero_le_one.trans ht),Real.sqrt_nonneg t]
  obtain ⟨q,hq,hrq,hsq,_,hrb,hsb⟩ := balanced_modulus_associate htr hnm hr1 hW hH hd
  have hdisc (a : GMod d) : ‖(fiberCount A a : ℂ) - (fiberCount A (0 : GMod d) : ℂ)‖ ≤ 50*Real.sqrt t := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {d}) a
    have ha := oriented_fiber_count_cell o (d:=d) (L:=L) (V:=V) htr hnm hW hH hq hrq hsq p
    have h0 := oriented_fiber_count_cell o (d:=d) (L:=L) (V:=V) htr hnm hW hH hq hrq hsq 0
    simp only [map_zero,axis_zero,σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,Int.cast_zero,
      zero_mul,zero_add,sub_zero] at h0
    change fiberCount A (reduce d p) = _ at ha
    change fiberCount A (0 : GMod d) = _ at h0
    have htranslate := oriented_any_translate_difference (orient o (σ s q)) (L:=L/σ r q) (V:=V/|σ s q|) htr hnm hr1
      (div_pos hW hrq) (div_pos hH hsq) (-σ r p / σ r q) (-axis o s p / |σ s q|)
    have he1 : L/σ r q + -σ r p/σ r q = (L-σ r p)/σ r q := by ring
    have he2 : V/|σ s q| + -axis o s p/|σ s q| = (V-axis o s p)/|σ s q| := by ring
    rw [he1,he2] at htranslate
    rw [ha,h0]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
    refine htranslate.trans ?_
    have hleft := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ)≤4) (div_pos hH hsq).le)
    have hright := Nat.floor_le (mul_nonneg (div_pos hW hrq).le (by norm_num : (0:ℝ)≤4))
    change W/σ r q≤5*Real.sqrt t at hrb
    change W/σ r q + H/|σ s q|≤19/4*Real.sqrt t at hsb
    linarith
  have h := large_cell_parseval (J.map ((Equiv.inv _).toEmbedding))
    (fun χ hχ => by
      obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_map.mp hχ
      exact inv_ne_one.mpr (hJ ψ hψ))
    (fun a => (fiberCount A a : ℂ)) (fiberCount A (0 : GMod d)) (50*Real.sqrt t) hdisc
  rw [GoldenModulus.card_mulchar_eq_card_units,←Nat.card_eq_fintype_card (α := GMod d)] at h
  have hφ : 0 < (Fintype.card (GMod d)ˣ : ℝ) := by exact_mod_cast Fintype.card_pos
  have heq : m*(50*Real.sqrt t)^2 = 2500*(W*H) := by
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans ht)]; dsimp [t]; field_simp
    ring
  change (_ / (Nat.card (GMod d)ˣ : ℝ)) ≤ _
  rw [invFinset_comparison J A,Nat.card_eq_fintype_card]
  exact (div_le_iff₀ hφ).mpr (by rw [←heq,mul_comm]; exact h)

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

noncomputable def gridStep (W : ℝ) (k : ℕ) : ℝ := W/(2:ℝ)^k
theorem gridStep_pos {W : ℝ} (hW : 0<W) (k : ℕ) : 0<gridStep W k :=
  div_pos hW (by positivity)

def layerIndex (k l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2^k)).product (Finset.range (2^l))

noncomputable def oriented_layerCell (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H)
    (k l : ℕ) (ij : ℕ × ℕ) : Finset GZ :=
  oriented_cellPoints o htr hnm (L+ij.1*gridStep W k) (V+ij.2*gridStep H l)
    (gridStep_pos hW k) (gridStep_pos hH l)

theorem oriented_mem_layerCell (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (k l : ℕ) (ij : ℕ × ℕ) (n : GZ) :
    n ∈ oriented_layerCell o htr hnm L V hW hH k l ij ↔
    L+ij.1*gridStep W k < σ r n ∧ σ r n ≤ L+(ij.1+1)*gridStep W k ∧
    V+ij.2*gridStep H l < axis o s n ∧ axis o s n ≤ V+(ij.2+1)*gridStep H l := by
  unfold oriented_layerCell
  rw [mem_oriented_cellPoints,oriented_inCell]
  simp only [add_mul,one_mul, ←add_assoc]

theorem oriented_layer_subset (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {k l : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ layerIndex k l) :
    oriented_layerCell o htr hnm L V hW hH k l ij ⊆ oriented_cellPoints o htr hnm L V hW hH := by
  intro n hn
  obtain ⟨a,b,c,d⟩ := (oriented_mem_layerCell ..).mp hn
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
  apply (mem_oriented_cellPoints ..).mpr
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

theorem oriented_layer_pairwise (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (k l : ℕ) :
    (↑(layerIndex k l) : Set (ℕ × ℕ)).PairwiseDisjoint (oriented_layerCell o htr hnm L V hW hH k l) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨a,b,c,d⟩ := (oriented_mem_layerCell ..).mp hn
  obtain ⟨e,f,g,h⟩ := (oriented_mem_layerCell ..).mp hm
  exact hne (Prod.ext (adjacent_disj (gridStep_pos hW k) ⟨a,b⟩ ⟨e,f⟩)
    (adjacent_disj (gridStep_pos hH l) ⟨c,d⟩ ⟨g,h⟩))

theorem oriented_equal_grid_layer_energy (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (k l : ℕ) :
    (∑ ij ∈ layerIndex k l, charCellEnergy J (oriented_layerCell o htr hnm L V hW hH k l ij)) ≤
      2500*(W*H)+1 := by
  let S := layerIndex k l
  let C := oriented_layerCell o htr hnm L V hW hH k l
  have hw := gridStep_pos hW k
  have hh := gridStep_pos hH l
  by_cases hb : (Nat.card (GMod d) : ℝ) ≤ gridStep W k*gridStep H l
  · calc
      _ ≤ ∑ ij ∈ S, 2500*(gridStep W k*gridStep H l) :=
        Finset.sum_le_sum fun _ _ => oriented_large_box_character_energy o htr hnm hr1 hw hh hd hb J hJ
      _ = 2500*(W*H) := by
        simp [S,layerIndex,gridStep,Finset.card_product]; field_simp
      _ ≤ _ := by linarith
  · have hm := oriented_layer_pairwise o (L:=L) (V:=V) htr hnm hW hH k l
    have hp := Finset.card_biUnion (s:=S) (t:=C) hm
    have hsub : S.biUnion C ⊆ oriented_cellPoints o htr hnm L V hW hH := by
      intro n hn
      obtain ⟨ij,hij,hn⟩ := Finset.mem_biUnion.mp hn
      exact oriented_layer_subset o htr hnm hW hH hij hn
    have hp' : (∑ ij ∈ S, ((C ij).card : ℝ)) ≤ ((oriented_cellPoints o htr hnm L V hW hH).card : ℝ) := by
      rw [←Nat.cast_sum,←hp]
      exact_mod_cast Finset.card_le_card hsub
    have hs := oriented_rectangle_pack o (L:=L) (V:=V) htr hnm hW.le hH (oriented_cellPoints o htr hnm L V hW hH)
      (fun n hn => by obtain ⟨a,b,c,d⟩ := (mem_oriented_cellPoints ..).mp hn; exact ⟨a.le,b,c.le,d⟩)
    have hs' : ((oriented_cellPoints o htr hnm L V hW hH).card : ℝ) ≤ (⌊W*H⌋₊ : ℕ)+1 := by
      exact_mod_cast hs
    calc _ ≤ ∑ ij ∈ S, ((C ij).card : ℝ) :=
          Finset.sum_le_sum fun _ _ => oriented_small_box_character_energy o htr hnm hw hh hd (lt_of_not_ge hb) J
         _ ≤ _ := by linarith [hp',hs',Nat.floor_le (mul_pos hW hH).le]

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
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

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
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

set_option maxHeartbeats 600000 in
theorem oriented_gold_mesh_cutoffs (o : Bool) {r s L V W H X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (K : ℕ) (hK : W*H < (2:ℝ)^K) :
    ∃ i j : ℕ, i≤2^K ∧ j≤2^K ∧
      ∀ n ∈ oriented_cellPoints o htr hnm L V hW hH, (σ r n ≤ X ∧ axis o s n ≤ Y) ↔
       ((σ r n - L)/W ≤ i/(2:ℝ)^K ∧ (axis o s n - V)/H ≤ j/(2:ℝ)^K) := by
  let P := oriented_cellPoints o htr hnm L V hW hH
  have oneAxis (i₁ i₂ : Bool) {r s A B U Z : ℝ} (htr : r+s=6) (hnm : r*s= -2)
      (hU : 0<U) (hZ : 0<Z) (hK : U*Z < (2:ℝ)^K)
      (hmem : ∀ n ∈ P, A < axis i₁ r n ∧ axis i₁ r n ≤ A+U ∧ B < axis i₂ s n ∧ axis i₂ s n ≤ B+Z) (x : ℝ) :
      ∃ i : ℕ, i≤2^K ∧ ∀ n ∈ P, axis i₁ r n ≤ x ↔ (axis i₁ r n-A)/U ≤ i/(2:ℝ)^K := by
    obtain ⟨i,hi,hii⟩ := round_prefix P (fun n => (axis i₁ r n-A)/U) K (by
      intro n hn
      obtain ⟨a,b,_,_⟩ := hmem n hn
      exact ⟨div_pos (sub_pos.mpr a) hU, (div_le_one hU).mpr (by linarith)⟩) (by
      intro n hn m hm hne
      obtain ⟨_,_,c,d⟩ := hmem n hn
      obtain ⟨_,_,e,f⟩ := hmem m hm
      have hp : |axis i₂ s n-axis i₂ s m| ≤ Z := by apply abs_le.mpr; constructor <;> linarith
      rw [axis_abs_sub] at hp
      have hdist : 1/Z≤|axis i₁ r n-axis i₁ r m| := by
        rw [axis_abs_sub]
        exact golden_strip_separation htr hnm hZ hne hp
      rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hU]
      have hh : 1/(2:ℝ)^K < (1/Z)/U := by
        rw [div_div, mul_comm Z U]
        exact one_div_lt_one_div_of_lt (mul_pos hU hZ) hK
      exact hh.trans_le (div_le_div_of_nonneg_right hdist hU.le)) ((x-A)/U)
    refine ⟨i,hi,fun n hn => ?_⟩
    exact (show axis i₁ r n≤x ↔ (axis i₁ r n-A)/U≤(x-A)/U by
      rw [div_le_div_iff_of_pos_right hU]; exact (sub_le_sub_iff_right A).symm).trans (hii n hn)
  obtain ⟨i,hi,hix⟩ := oneAxis false o (A:=L) (B:=V) htr hnm hW hH hK (fun _ => (mem_oriented_cellPoints ..).mp) X
  obtain ⟨j,hj,hjy⟩ := oneAxis o false (s:=r) (r:=s) (A:=V) (B:=L)
    (by linarith) (by rwa [mul_comm]) hH hW (by rwa [mul_comm])
    (fun n hn => by
      obtain ⟨a,b,c,d⟩ := (mem_oriented_cellPoints ..).mp (show n∈P from hn)
      exact ⟨c,d,a,b⟩) Y
  exact ⟨i,j,hi,hj,fun n hn => and_congr (hix n hn) (hjy n hn)⟩

theorem gold_mesh_cutoffs {r s L V W H X Y : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (K : ℕ) (hK : W*H < (2:ℝ)^K) :
    ∃ i j : ℕ, i≤2^K ∧ j≤2^K ∧
      ∀ n ∈ cellPoints htr hnm L V hW hH, (σ r n ≤ X ∧ σ s n ≤ Y) ↔
       ((σ r n - L)/W ≤ i/(2:ℝ)^K ∧ (σ s n - V)/H ≤ j/(2:ℝ)^K) :=
  oriented_gold_mesh_cutoffs false htr hnm hW hH K hK

end Zsqrt3Chen.GoldenTypeI

end

section
namespace Zsqrt3Chen.GoldenTypeI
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

noncomputable def oriented_keyCell (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (p : BoxKey) : Finset GZ :=
  oriented_layerCell o htr hnm L V hW hH p.1.1 p.2.1 (indexOf p)

theorem oriented_member_keyCell (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) (p : BoxKey) (n : GZ) :
    n ∈ oriented_keyCell o htr hnm L V hW hH p ↔
      inDyadic p.1 ((σ r n-L)/W) ∧ inDyadic p.2 ((axis o s n-V)/H) := by
  unfold oriented_keyCell
  rw [oriented_mem_layerCell]
  have unitSide (x L W : ℝ) (h : 0<W) (k i : ℕ) :
      (L+i*gridStep W k<x ∧ x≤L+(i+1)*gridStep W k) ↔ inDyadic (k,i) ((x-L)/W) := by
    simp only [inDyadic,gridStep]
    rw [lt_div_iff₀ h,div_le_iff₀ h]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;>
      linarith [show (i:(ℝ))* (W/2^k) = (i/2^k)*W by ring,
        show ((i:ℝ)+1)*(W/2^k) = ((i+1)/2^k)*W by ring]
  exact (show _ ↔ (L+p.1.2*gridStep W p.1.1<σ r n ∧
    σ r n≤L+(p.1.2+1)*gridStep W p.1.1) ∧
    (V+p.2.2*gridStep H p.2.1<axis o s n ∧ axis o s n≤V+(p.2.2+1)*gridStep H p.2.1) by simp only [indexOf,and_assoc]).trans
      (and_congr (unitSide _ _ _ hW _ _) (unitSide _ _ _ hH _ _))

theorem oriented_keyCell_subset (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {K : ℕ} {p : BoxKey} (hp : p ∈ boxKeys K) :
    oriented_keyCell o htr hnm L V hW hH p ⊆ oriented_cellPoints o htr hnm L V hW hH := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
  exact oriented_layer_subset o htr hnm hW hH (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (mem_dyadicIndex.mp h1).2,
      Finset.mem_range.mpr (mem_dyadicIndex.mp h2).2⟩)

set_option maxHeartbeats 800000 in
theorem oriented_key_cell_energy_sum (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ) :
    (∑ p ∈ boxKeys K, charCellEnergy J (oriented_keyCell o htr hnm L V hW hH p)) ≤
      ((K:ℝ)+1)^2 * (2500*(W*H)+1) := by
  let f (k i : ℕ×ℕ) := charCellEnergy J (oriented_layerCell o htr hnm L V hW hH k.1 k.2 i)
  change (∑ p ∈ boxKeys K, f (levelOf p) (indexOf p)) ≤ _
  rw [grid_level_sum]
  calc
    _ ≤ ∑ _ ∈ gridLevels K, (2500*(W*H)+1) :=
      Finset.sum_le_sum fun (k : ℕ×ℕ) _ => oriented_equal_grid_layer_energy o (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ k.1 k.2
    _ = _ := by simp [gridLevels,Finset.card_product, pow_two,Nat.cast_add,Nat.cast_mul,mul_assoc]; ring

theorem oriented_key_product_sum (o : Bool) {A : Type*} [AddCommMonoid A]
    {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hW : 0<W) (hH : 0<H)
    (K i j : ℕ) (P Q : Finset (ℕ×ℕ))
    (hP : P ⊆ dyadicIndex K) (hQ : Q ⊆ dyadicIndex K)
    (hpi : ∀ x : ℝ, (∑ p ∈ P, if inDyadic p x then (1:ℕ) else 0) =
      if 0<x ∧ x≤ i/(2:ℝ)^K then 1 else 0)
    (hqj : ∀ x : ℝ, (∑ q ∈ Q, if inDyadic q x then (1:ℕ) else 0) =
      if 0<x ∧ x≤ j/(2:ℝ)^K then 1 else 0) (v : GZ → A) :
    (∑ key ∈ P.product Q, ∑ n ∈ oriented_keyCell o htr hnm L V hW hH key, v n) =
    ∑ n ∈ (oriented_cellPoints o htr hnm L V hW hH).filter (fun n =>
      (σ r n-L)/W ≤ i/(2:ℝ)^K ∧ (axis o s n-V)/H ≤ j/(2:ℝ)^K), v n := by
  let S := oriented_cellPoints o htr hnm L V hW hH
  let C := oriented_keyCell o htr hnm L V hW hH
  have hsub (key : BoxKey) (hk : key ∈ P.product Q) : C key ⊆ S := by
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hk
    exact oriented_keyCell_subset o htr hnm hW hH (Finset.mem_product.mpr ⟨hP hp,hQ hq⟩)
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
      obtain ⟨ha,_,hc,_⟩ := (mem_oriented_cellPoints ..).mp (show n∈S from hn)
      let x := (σ r n-L)/W
      let y := (axis o s n-V)/H
      have hx : 0<x := div_pos (sub_pos.mpr ha) hW
      have hy : 0<y := div_pos (sub_pos.mpr hc) hH
      have hf (p : BoxKey) : (if n ∈ C p then v n else 0) =
          (if inDyadic p.1 x ∧ inDyadic p.2 y then (1:ℕ) else 0) • v n := by
        have h : n ∈ C p ↔ inDyadic p.1 x ∧ inDyadic p.2 y := oriented_member_keyCell ..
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

noncomputable def oriented_cutoffPoints (o : Bool) {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (X Y : ℝ) : Finset GZ :=
  (oriented_cellPoints o htr hnm L V hW hH).filter (fun n => σ r n≤X ∧ axis o s n≤Y)
noncomputable def cutoffPoints {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (L V : ℝ) {W H : ℝ} (hW : 0<W) (hH : 0<H) (X Y : ℝ) : Finset GZ :=
  (cellPoints htr hnm L V hW hH).filter (fun n => σ r n≤X ∧ σ s n≤Y)

set_option maxHeartbeats 1500000 in
theorem oriented_varying_box_prefix_energy (o : Bool) {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (X Y : MulChar (GMod d) ℂ → ℝ) :
    (∑ χ ∈ J, ‖charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH (X χ) (Y χ))‖^2) /
      (Nat.card (GMod d)ˣ : ℝ) ≤ ((K:ℝ)+1)^4 * (2500*(W*H)+1) := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  have hφ : 0 < (Nat.card (GMod d)ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  choose i j hi hj hx using fun χ => oriented_gold_mesh_cutoffs o (L:=L) (V:=V)
    (X:=X χ) (Y:=Y χ) htr hnm hW hH K hK
  choose P hP hPc hp using fun χ => dyadic_prefix_cover K (i χ) (hi χ)
  choose Q hQ hQc hq using fun χ => dyadic_prefix_cover K (j χ) (hj χ)
  let C := oriented_keyCell o htr hnm L V hW hH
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
        charCellSum χ (oriented_cutoffPoints o htr hnm L V hW hH (X χ) (Y χ)) := by
    have hh := oriented_key_product_sum o (L:=L) (V:=V) htr hnm hW hH K (i χ) (j χ)
      (P χ) (Q χ) (hP χ) (hQ χ) (hp χ) (hq χ) (fun n => χ (GoldenMultiplicativeSieve.reduce d n))
    change _ = ∑ n ∈ _, χ (GoldenMultiplicativeSieve.reduce d n)
    rw [show (∑ key ∈ (P χ).product (Q χ), v χ key) =
           ∑ key ∈ (P χ).product (Q χ), ∑ n ∈ C key, χ (GoldenMultiplicativeSieve.reduce d n) by rfl]
    rw [hh]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [oriented_cutoffPoints,Finset.mem_filter]
    exact ⟨fun ⟨ha,hb⟩ => ⟨ha,(hx χ n ha).mpr hb⟩,fun ⟨ha,hb⟩ => ⟨ha,(hx χ n ha).mp hb⟩⟩
  have hh := varying_prefix_cell_energy J (boxKeys K) v (fun χ => (P χ).product (Q χ))
    ((K+1)^2) (fun χ _ => hsub χ) (fun χ _ => hc χ)
  simp only [heq] at hh
  have hs := oriented_key_cell_energy_sum o (L:=L) (V:=V) htr hnm hr1 hW hH hd J hJ K
  unfold charCellEnergy at hs
  rw [←Finset.sum_div,div_le_iff₀ hφ] at hs
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ (((K+1)^2 : ℕ):ℝ) * ∑ key ∈ boxKeys K, ∑ χ ∈ J, ‖v χ key‖^2 := hh
    _ ≤ (((K+1)^2 : ℕ):ℝ) * (((K:ℝ)+1)^2 * (2500*(W*H)+1) * (Nat.card (GMod d)ˣ : ℝ)) :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by push_cast; ring

theorem varying_box_prefix_energy {r s L V W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (hW : 0<W) (hH : 0<H) {d : GZ} (hd : d ≠ 0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ ≠ 1) (K : ℕ)
    (hK : W*H < (2:ℝ)^K) (X Y : MulChar (GMod d) ℂ → ℝ) :
    (∑ χ ∈ J, ‖charCellSum χ (cutoffPoints htr hnm L V hW hH (X χ) (Y χ))‖^2) /
      (Nat.card (GMod d)ˣ : ℝ) ≤ ((K:ℝ)+1)^4 * (2500*(W*H)+1) :=
  oriented_varying_box_prefix_energy false htr hnm hr1 hW hH hd J hJ K hK X Y

end Zsqrt3Chen.GoldenTypeI

end
