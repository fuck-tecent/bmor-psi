import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShiftBlockSieve

namespace RivatSargos2001
noncomputable section
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (complex_sum_sq_le complex_sum_norm_sq supported_interval_sum_shift)

def shiftMultiplicity (L d : ℕ) := ((range L ×ˢ range L).filter
  (fun p => Nat.dist p.1 p.2 = d)).card

theorem shiftMultiplicity_zero (L : ℕ) : shiftMultiplicity L 0 = L := by
  have hz (a b : ℕ) : Nat.dist a b=0 ↔ a=b := by
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  have he : ((range L ×ˢ range L).filter (fun p => Nat.dist p.1 p.2 = 0)) = (range L).diag := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,hz,mem_diag]
    aesop
  simp [shiftMultiplicity,he]

theorem shiftMultiplicity_le (L d : ℕ) : shiftMultiplicity L d ≤ 2*L := by
  classical
  let s := (range L ×ˢ range L).filter (fun p => Nat.dist p.1 p.2 = d)
  let code := fun p : ℕ × ℕ => (p.1,decide (p.2 < p.1))
  have hm : Set.MapsTo code ↑s ↑(range L ×ˢ (univ : Finset Bool)) := by
    intro p hp
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1,mem_univ _⟩
  have hinj : Set.InjOn code ↑s := by
    rintro ⟨a,b⟩ hp ⟨c,e⟩ hq he
    have ha : a=c := congrArg Prod.fst he
    subst c
    have hh : decide (b<a) = decide (e<a) := congrArg Prod.snd he
    have hb := (mem_filter.mp hp).2
    have hn := (mem_filter.mp hq).2
    change Nat.dist a b = d at hb
    change Nat.dist a e = d at hn
    by_cases hba : b<a
    · have hea : e<a := by simpa [hba] using hh.symm
      rw [Nat.dist_eq_sub_of_le_right hba.le] at hb
      rw [Nat.dist_eq_sub_of_le_right hea.le] at hn
      congr 1
      omega
    · have hea : ¬e<a := by simpa [hba] using hh.symm
      rw [Nat.dist_eq_sub_of_le (by omega)] at hb
      rw [Nat.dist_eq_sub_of_le (by omega)] at hn
      congr 1
      omega
  simpa [s,shiftMultiplicity,Nat.mul_comm] using card_le_card_of_injOn code hm hinj

def symmetricCorrelation {ι : Type*} (s : Finset ι) (p q : ℤ) (z : ι → ℤ → ℂ) (d : ℕ) : ℝ :=
  ∑ j ∈ s, ∑ n ∈ Icc p q, (z j (n+d)*(starRingEnd ℂ) (z j (n-d))).re

/-- A common shift on all rows before taking absolute values, so the
    different rows may still cancel inside each correlation. -/
theorem symmetricWeyl_shift {ι : Type*} (s : Finset ι) (p q : ℤ) (L : ℕ)
    (z : ι → ℤ → ℂ) (b : ι → ℂ) (hb : ∀ j ∈ s, ‖b j‖ ≤ 1)
    (hz : ∀ j ∈ s, ∀ n, n ∉ Icc p q → z j n=0) :
    (L:ℝ)^2 * ‖∑ j ∈ s, b j*(∑ n ∈ Icc p q, z j n)‖^2 ≤
      (s.card:ℝ)*((Icc (p-2*L) q).card:ℝ)*
        (∑ d ∈ range L, (shiftMultiplicity L d:ℝ)*symmetricCorrelation s p q z d) := by
  classical
  let J := Icc (p-2*L) q
  let R := range L
  let A (j : ι) (n : ℤ) (h : ℕ) := z j (n+2*h)
  let F := fun j n => ∑ h ∈ R,A j n h
  have heq : ∑ w ∈ s ×ˢ J, b w.1*F w.1 w.2 =
      (L:ℂ)*(∑ j ∈ s, b j*(∑ n ∈ Icc p q, z j n)) := by
    rw [sum_product,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    change (∑ n ∈ J,b j*F j n) = _
    rw [← mul_sum]
    change b j*(∑ n ∈ J, ∑ h ∈ R,A j n h) = _
    rw [sum_comm]
    have hh (h : ℕ) (hh : h ∈ R) : ∑ n ∈ J,A j n h = ∑ n ∈ Icc p q,z j n :=
      supported_interval_sum_shift (z j) p q (2*L) (2*h) (by positivity)
        (by have := mem_range.mp hh; omega) (hz j hj)
    rw [sum_congr rfl hh]
    simp [R]
    ring
  have hc (j : ι) (hj : j ∈ s) (h k : ℕ) (hh : h ∈ R) (hk : k ∈ R) :
      (∑ n ∈ J,(A j n h*(starRingEnd ℂ) (A j n k)).re) =
      ∑ n ∈ Icc p q,(z j (n+((Nat.dist h k:ℕ):ℤ))*(starRingEnd ℂ)
        (z j (n-((Nat.dist h k:ℕ):ℤ)))).re := by
    let d := ((Nat.dist h k:ℕ):ℤ)
    let f := fun n : ℤ => (z j (n+d)*(starRingEnd ℂ) (z j (n-d))).re
    have hd : 0 ≤ d := Int.natCast_nonneg _
    have hf (n : ℤ) (hn : n ∉ Icc p q) : f n = 0 := by
      by_cases hmem : n+d ∈ Icc p q
      · have hnon : n-d ∉ Icc p q := by
          simp only [mem_Icc] at hn hmem ⊢
          omega
        simp [f,hz j hj _ hnon]
      · simp [f,hz j hj _ hmem]
    have he := supported_interval_sum_shift f p q (2*L) ((h:ℤ)+k) (by positivity)
      (by have h₁ := mem_range.mp hh; have h₂ := mem_range.mp hk; omega) hf
    apply (sum_congr rfl ?_).trans he
    intro n _
    dsimp only [A,f,d]
    rcases le_total k h with hkh | hhk
    · rw [Nat.dist_eq_sub_of_le_right hkh,Int.natCast_sub hkh]
      rw [show n+(h+k)+(h-k)=n+2*h by ring,show n+(h+k)-(h-k)=n+2*k by ring]
    · rw [Nat.dist_eq_sub_of_le hhk,Int.natCast_sub hhk]
      rw [show n+(h+k)+(k-h)=n+2*k by ring,show n+(h+k)-(k-h)=n+2*h by ring]
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
  have hnorm : ∑ w ∈ s ×ˢ J, ‖b w.1*F w.1 w.2‖^2 ≤
      ∑ w ∈ s ×ˢ J, ‖F w.1 w.2‖^2 := by
    refine sum_le_sum fun w hw => ?_
    rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _ (mem_product.mp hw).1)
  have hgram : ∑ w ∈ s ×ˢ J, ‖F w.1 w.2‖^2 =
      ∑ u ∈ R ×ˢ R, symmetricCorrelation s p q z (Nat.dist u.1 u.2) := by
    rw [sum_product]
    simp only [F,complex_sum_norm_sq]
    calc
      _ = ∑ j ∈ s, ∑ u ∈ R ×ˢ R, ∑ n ∈ J, (A j n u.1*(starRingEnd ℂ) (A j n u.2)).re := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_product,sum_comm (s:=J)]
        refine sum_congr rfl fun h _ => ?_
        rw [sum_comm]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun u hu => sum_congr rfl fun j hj => ?_
        exact hc j hj _ _ (mem_product.mp hu).1 (mem_product.mp hu).2
  have hdist : ∀ u ∈ R ×ˢ R, Nat.dist u.1 u.2 ∈ R := by
    rintro ⟨h,k⟩ hu
    obtain ⟨hh,hk⟩ := mem_product.mp hu
    have ha := mem_range.mp hh
    have hb' := mem_range.mp hk
    apply mem_range.mpr
    rcases le_total h k with hh' | hk'
    · rw [Nat.dist_eq_sub_of_le hh']; omega
    · rw [Nat.dist_eq_sub_of_le_right hk']; omega
  have hbins : ∑ u ∈ R ×ˢ R, symmetricCorrelation s p q z (Nat.dist u.1 u.2) =
      ∑ d ∈ R,(shiftMultiplicity L d:ℝ)*symmetricCorrelation s p q z d := by
    rw [← sum_fiberwise_of_maps_to hdist]
    refine sum_congr rfl fun d _ => ?_
    calc
      _ = ∑ _ ∈ (R ×ˢ R).filter (fun u => Nat.dist u.1 u.2 = d), symmetricCorrelation s p q z d := by
        refine sum_congr rfl fun u hu => ?_
        rw [(mem_filter.mp hu).2]
      _ = _ := by simp [R,shiftMultiplicity]
  have H := (complex_sum_sq_le (s ×ˢ J) (fun w => b w.1*F w.1 w.2)).trans
    (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
  rw [heq,norm_mul,Complex.norm_natCast,mul_pow,hgram,hbins,card_product,Nat.cast_mul] at H
  exact H

end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_sub)

private theorem center_sum {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ n ∈ Icc ((M:ℤ)+1) (2*M),f n = ∑ m ∈ Ioc M (2*M),f m := by
  apply sum_bij (fun n _ => n.toNat)
  · intro n hn; simp only [mem_Icc] at hn; apply mem_Ioc.mpr; omega
  · intro n hn m hm he; simp only [mem_Icc] at hn hm; omega
  · intro n hn; refine ⟨n,?_,by simp⟩; simp only [mem_Ioc] at hn; apply mem_Icc.mpr; omega
  · intro n hn; simp only [mem_Icc] at hn; congr 1; omega

private theorem range_pow_two (k : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ range (2^k),f d = f 0 + ∑ l ∈ range k,∑ d ∈ Ico (2^l) (2*2^l),f d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : range (2^(k+1)) = range (2^k) ∪ Ico (2^k) (2*2^k) := by
      ext n
      simp only [mem_range,mem_union,mem_Ico,pow_succ]
      omega
    have hd : Disjoint (range (2^k)) (Ico (2^k) (2*2^k)) :=
      disjoint_left.mpr fun _ ha hb => (not_lt_of_ge (mem_Ico.mp hb).1) (mem_range.mp ha)
    rw [he,sum_union hd,ih,sum_range_succ]; ring

/-- Keeping all the second frequencies in the correlation permits
    insertion of the double large sieve on each dyadic shift block. -/
theorem symmetricWeyl_block_bound {ι : Type*} (s : Finset ι) (y : ι → ℝ) (M k : ℕ)
    (γ : ℝ) (a : ℕ → ℂ) (b : ι → ℂ) (ha : ∀ m ∈ Ioc M (2*M), ‖a m‖ ≤ 1)
    (hb : ∀ j ∈ s, ‖b j‖ ≤ 1) {B : ℝ}
    (hB : ∀ l ∈ range k, ∀ w : ℕ × ℕ → ℂ, (∀ v ∈ shiftBlock (2^l) M, ‖w v‖ ≤ 1) →
      ‖∑ v ∈ shiftBlock (2^l) M, w v*(∑ j ∈ s, eK (symmetricShift γ v.1 v.2*y j))‖ ≤ B) :
    let L := (2:ℕ)^k
    (L:ℝ)^2 * ‖∑ j ∈ s, b j*(∑ m ∈ Ioc M (2*M), a m*eK ((m:ℝ)^γ*y j))‖^2 ≤
      (s.card:ℝ)*(M+2*(L:ℝ))*((L:ℝ)*s.card*M+(k:ℝ)*(2*L*B)) := by
  classical
  intro L
  let I := Icc ((M:ℤ)+1) (2*M)
  let A := fun n : ℤ => if n ∈ I then a n.toNat else 0
  let z := fun j (n : ℤ) => A n * eK ((n:ℝ)^γ*y j)
  have hA (n : ℤ) : ‖A n‖ ≤ 1 := by
    by_cases hn : n ∈ I
    · rw [show A n = a n.toNat from ite_eq_left hn]
      apply ha; simp only [I,mem_Icc] at hn; apply mem_Ioc.mpr; omega
    · rw [show A n = 0 from ite_eq_right hn]; simp
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have H := symmetricWeyl_shift s ((M:ℤ)+1) (2*M) L z b hb (fun j _ n hn => by
    dsimp only [z]
    rw [show A n = 0 from ite_eq_right hn,zero_mul])
  have hsum (j : ι) : ∑ n ∈ I,z j n = ∑ m ∈ Ioc M (2*M),a m*eK ((m:ℝ)^γ*y j) := by
    rw [show ∑ n ∈ I, z j n = _ from center_sum M (z j)]
    refine sum_congr rfl fun m hm => ?_
    have hi : (m:ℤ) ∈ I := by simp only [mem_Ioc] at hm; apply mem_Icc.mpr; omega
    simp [z,A,hi]
  change (L:ℝ)^2 * ‖∑ j ∈ s,b j*(∑ n ∈ I,z j n)‖^2 ≤ _ at H
  simp_rw [hsum] at H
  apply H.trans
  have hcard : ((Icc (((M:ℤ)+1)-2*L) (2*M)).card:ℝ) = M+2*(L:ℝ) := by
    have he : (Icc (((M:ℤ)+1)-2*L) (2*M)).card = M+2*L := by rw [Int.card_Icc]; omega
    exact_mod_cast he
  rw [hcard]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let C := symmetricCorrelation s ((M:ℤ)+1) (2*M) z
  have hC₀ : C 0 ≤ (s.card:ℝ)*M := by
    calc
      _ ≤ ∑ _j ∈ s,∑ _n ∈ I,(1:ℝ) := by
        refine sum_le_sum fun j _ => sum_le_sum fun n _ => ?_
        simp only [Nat.cast_zero,add_zero,sub_zero,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
        have hz : ‖z j n‖ ≤ 1 := by simpa [z,norm_mul,eK_norm] using hA n
        nlinarith only [sq_nonneg (1-‖z j n‖),mul_nonneg (sub_nonneg.mpr hz) (by positivity : 0 ≤ 1+‖z j n‖)]
      _ = _ := by
        have hI : I.card=M := by dsimp [I]; rw [Int.card_Icc]; omega
        simp [hI]
  let W := fun (d m : ℕ) => A ((m:ℤ)+d)*(starRingEnd ℂ) (A ((m:ℤ)-d))
  let phases := fun (d m : ℕ) => ∑ j ∈ s,eK (symmetricShift γ d m*y j)
  have hcorr (d : ℕ) : C d = ∑ m ∈ Ioc M (2*M),(W d m*phases d m).re := by
    dsimp only [C,symmetricCorrelation]
    simp_rw [center_sum M]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [show W d m * phases d m = ∑ j ∈ s,W d m*eK (symmetricShift γ d m*y j) from mul_sum ..,Complex.re_sum]
    refine sum_congr rfl fun j _ => congrArg Complex.re ?_
    dsimp [z,W,symmetricShift]
    rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,map_mul,sub_mul,eK_sub]
    ring
  let w := fun v : ℕ × ℕ => (((shiftMultiplicity L v.1:ℝ)/(2*L):ℝ):ℂ)*W v.1 v.2
  have hw (v : ℕ × ℕ) : ‖w v‖ ≤ 1 := by
    have hbnd : (shiftMultiplicity L v.1:ℝ) ≤ 2*L := by exact_mod_cast shiftMultiplicity_le L v.1
    have hratio : (shiftMultiplicity L v.1:ℝ)/(2*L) ≤ 1 := (div_le_one (by positivity)).mpr hbnd
    dsimp only [w,W]
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) hratio).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hA _)).trans (hA _))
  have hdy (l : ℕ) (hl : l ∈ range k) :
      ∑ d ∈ Ico (2^l) (2*2^l), (shiftMultiplicity L d:ℝ)*C d ≤ 2*L*B := by
    have he (d m : ℕ) : (shiftMultiplicity L d:ℝ)*(W d m*phases d m).re =
        2*L*((w (d,m)*phases d m).re) := by
      dsimp only [w]
      rw [mul_assoc (↑((shiftMultiplicity L d:ℝ)/(2*L)):ℂ) (W d m) (phases d m),Complex.re_ofReal_mul]
      field_simp
    simp_rw [hcorr,mul_sum,he]
    rw [show (∑ d ∈ Ico (2^l) (2*2^l), ∑ m ∈ Ioc M (2*M), 2*(L:ℝ)*(w (d,m)*phases d m).re) =
        2*(L:ℝ)*(∑ v ∈ shiftBlock (2^l) M, w v * phases v.1 v.2).re by
      simp only [shiftBlock,sum_product,Complex.re_sum,mul_sum]]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hB l hl w (fun v _ => hw v))) (by positivity)
  change ∑ d ∈ range (2^k),(shiftMultiplicity L d:ℝ)*C d ≤ _
  rw [range_pow_two,shiftMultiplicity_zero]
  have hrest := sum_le_sum hdy
  simp only [sum_const,card_range,nsmul_eq_mul] at hrest
  linarith only [mul_le_mul_of_nonneg_left hC₀ hL.le,hrest]

end
end RivatSargos2001
