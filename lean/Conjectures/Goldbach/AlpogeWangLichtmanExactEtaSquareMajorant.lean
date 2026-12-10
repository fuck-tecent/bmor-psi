import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Fourier
import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Coefficients
open Finset ShortFrequency
namespace LichtmanEta
private lemma even_corr (u:ℤ →₀ ℝ) (f:ℤ) : corr u (-f) = corr u f := by
  classical
  simp only [corr,Finsupp.finsetSum_apply,Finsupp.single_apply]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  by_cases h:n-m = -f
  · simp [h,show m-n=f by omega,mul_comm]
  · simp [h,show m-n≠f by omega]
private lemma close {H:ℕ} (hh:0<H) (X n m:ℤ) (hn:X ≤ n) (hm:X ≤ m)
    (he:(n-X).toNat/H = (m-X).toNat/H) : (n-m).natAbs < H := by
  have h1 := Nat.mod_add_div (n-X).toNat H
  have h2 := Nat.mod_add_div (m-X).toNat H
  rw [he] at h1
  have h3 := Nat.mod_lt (n-X).toNat hh
  have h4 := Nat.mod_lt (m-X).toNat hh
  rw [←Int.ofNat_lt,Int.natCast_natAbs,abs_lt]
  omega
end LichtmanEta
open LichtmanEta
set_option maxHeartbeats 700000 in
theorem Conjectures.Goldbach.AlpogeWangLichtmanExactEtaSquareMajorant : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let F := fun (w : ℤ →₀ ℝ) (t : ℝ) => ∑ f ∈ w.support, (w f : ℂ)*e ((f : ℝ)*t)
    ∀ (X H : ℕ) (A : Finset ℤ) (η : ℝ), 0 < H → A.Nonempty →
      A ⊆ Finset.Icc (X : ℤ) (2*(X : ℤ)) → 0 < η → η ≤ 1 →
      ∃ w : ℤ →₀ ℝ,
        (∀ f, 0 ≤ w f ∧ w (-f) = w f) ∧
        (∀ f ∈ w.support, f.natAbs < H) ∧
        (∑ f ∈ w.support, w f) = 1/η^2 ∧
        w 0 ≤ ((X/H+1 : ℕ) : ℝ)/(η^2*(A.card : ℝ)) ∧
        ∀ t : ℝ,
          0 ≤ (F w t).re ∧ (F w t).im = 0 ∧
          (η*(A.card : ℝ) ≤ ‖∑ n ∈ A, e ((n : ℝ)*t)‖ → 1 ≤ (F w t).re)) := by
  classical
  intro e F X H A η hH hA hAX hη hη'
  let idx (n:ℤ) := (n-X).toNat/H
  let I := A.image idx
  let S (i:ℕ) := A.filter (idx · = i)
  let u (i:ℕ) : ℤ →₀ ℝ := Finsupp.indicator (S i) (fun _ _ => 1)
  let c (i:ℕ) : ℝ := (S i).card
  let L := 1/(η^2*(A.card:ℝ))
  let w := L • ∑ i ∈ I,(1/c i) • corr (u i)
  have hAc : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  have hL : 0 < L := by dsimp only [L]; positivity
  have hi {i} (h:i ∈ I) : 0 < c i := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    dsimp only [c]
    exact_mod_cast card_pos.mpr (show (S (idx n)).Nonempty from ⟨n,mem_filter.mpr ⟨hn,rfl⟩⟩)
  have hc (i) : 0 ≤ c i := Nat.cast_nonneg _
  have hu (i n) : 0 ≤ u i n := by simp only [u,Finsupp.indicator_apply]; split_ifs <;> norm_num
  have supp (i) : (u i).support = S i := by
    ext f; simp only [Finsupp.mem_support_iff,u,Finsupp.indicator_apply]; split_ifs <;> simp_all
  have one (i n) (h:n ∈ S i) : u i n = 1 := Finsupp.indicator_of_mem h _
  have sm (i) : (∑ n ∈ (u i).support,u i n) = c i := by
    rw [supp]; simp only [sum_congr rfl (one i),sum_const,nsmul_eq_mul,mul_one,c]
  have count : (∑ i ∈ I,c i) = A.card := by
    have he := card_eq_sum_card_fiberwise (s:=A) (t:=I) (f:=idx) (fun n hn => mem_image_of_mem _ hn)
    simpa only [Nat.cast_sum] using congrArg (fun n:ℕ => (n:ℝ)) he.symm
  have coeff (f:ℤ) : w f = L*(∑ i ∈ I,(1/c i)*corr (u i) f) := by
    simp only [w,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  have model (t:ℝ) : poly t w = ((L*(∑ i ∈ I,‖poly t (u i)‖^2/c i):ℝ):ℂ) := by
    have hd (i) : poly t (corr (u i)) = ((‖poly t (u i)‖^2:ℝ):ℂ) := double_poly _ _
    simp only [w,map_smul,map_sum,hd,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_one]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have FF (v:ℤ →₀ ℝ) (t:ℝ) : F v t = poly t v := by
    rw [poly_apply]
    simp only [F,e,phase,mul_assoc]
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro f
    rw [coeff,coeff]
    refine ⟨mul_nonneg hL.le (sum_nonneg fun i _ => mul_nonneg (one_div_nonneg.mpr (hc i)) (corr_nonneg _ (hu i) _)),?_⟩
    simp_rw [even_corr]
  · intro f hf
    by_contra! hlarge
    apply Finsupp.mem_support_iff.mp hf
    rw [coeff]
    suffices (∑ i ∈ I,(1/c i)*corr (u i) f) = 0 by rw [this,mul_zero]
    apply sum_eq_zero
    intro i hi'
    have hv : corr (u i) f = 0 := by
      rw [corr_apply]
      apply sum_eq_zero
      intro n hn
      rw [supp] at hn
      have hn' := mem_filter.mp hn
      by_cases hm:n-f ∈ (u i).support
      · rw [supp] at hm
        have hm' := mem_filter.mp hm
        have hclose := close hH (X:ℤ) n (n-f) (mem_Icc.mp (hAX hn'.1)).1 (mem_Icc.mp (hAX hm'.1)).1 (hn'.2.trans hm'.2.symm)
        simp only [sub_sub_cancel] at hclose
        omega
      · rw [Finsupp.notMem_support_iff.mp hm,mul_zero]
    rw [hv,mul_zero]
  · have hh := congrArg Complex.re (model 0)
    rw [poly_zero,Complex.ofReal_re,Complex.ofReal_re] at hh
    rw [hh]
    have he : (∑ i ∈ I,‖poly 0 (u i)‖^2/c i) = ∑ i ∈ I,c i := by
      apply sum_congr rfl
      intro i h
      rw [poly_zero,sm,Complex.norm_of_nonneg (hc i),pow_two,mul_div_cancel_right₀ _ (hi h).ne']
    rw [he,count]; dsimp only [L]; field_simp
  · have hI : I ⊆ range (X/H+1) := by
      intro i h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      obtain ⟨hl,hr⟩ := mem_Icc.mp (hAX hn)
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (show (n-X).toNat ≤ X by omega))
    have hI' : (I.card:ℝ) ≤ ((X/H+1:ℕ):ℝ) := by exact_mod_cast (card_le_card hI).trans_eq (card_range _)
    rw [coeff]
    have he : (∑ i ∈ I, (1/c i)*corr (u i) 0) = (I.card:ℝ) := by
      calc
        _ = ∑ _i ∈ I,(1:ℝ) := by
          apply sum_congr rfl
          intro i h
          have h0 : corr (u i) 0 = c i := by
            simp only [corr_apply,sub_zero,supp]
            calc
              _ = ∑ _n ∈ S i,(1:ℝ) := sum_congr rfl fun n hn => by simp [one i n hn]
              _ = _ := by simp [c]
          rw [h0,one_div,inv_mul_cancel₀ (hi h).ne']
        _ = _ := by simp
    rw [he,show ((X/H+1:ℕ):ℝ)/(η^2*(A.card:ℝ)) = L*((X/H+1:ℕ):ℝ) by dsimp only [L]; ring]
    exact mul_le_mul_of_nonneg_left hI' hL.le
  · intro t
    rw [FF,model,Complex.ofReal_re,Complex.ofReal_im]
    refine ⟨mul_nonneg hL.le (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hc i)),rfl,?_⟩
    intro ht
    have hz (i) : poly t (u i) = ∑ n ∈ S i,e ((n:ℝ)*t) := by
      rw [poly_apply,supp]
      apply sum_congr rfl
      intro n hn
      simp only [one i n hn,Complex.ofReal_one,one_mul,phase,e,mul_assoc]
    have hz' : (∑ i ∈ I,poly t (u i)) = ∑ n ∈ A,e ((n:ℝ)*t) := by
      simp_rw [hz]
      exact sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem idx hn) _
    rw [←hz'] at ht
    have hb := ht.trans (norm_sum_le _ _)
    have hcs := sq_sum_div_le_sum_sq_div I (fun i => ‖poly t (u i)‖) (g:=c) (fun _ h => hi h)
    rw [count] at hcs
    have h1 := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hη.le hAc.le) hb 2) hAc.le).trans hcs
    have h2 : (η*(A.card:ℝ))^2/(A.card:ℝ) = η^2*(A.card:ℝ) := by field_simp <;> ring
    rw [h2] at h1
    calc
      1 = L*(η^2*(A.card:ℝ)) := by dsimp only [L]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hL.le