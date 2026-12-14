import Mathlib

/- Average the nonnegative row energy over additive shifts. Equal translated pairs have the same difference, so reciprocal additive energy controls their multiplicities. -/

namespace Fkm2014
open Finset

private lemma mix_sq_sum {ι : Type*} (s : Finset ι) (r f : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i * f i)^2 ≤ (∑ i ∈ s, r i) * ∑ i ∈ s, r i * f i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (r i))
    (fun i => Real.sqrt (r i) * f i)
  have ea : (∑ i ∈ s, Real.sqrt (r i)*(Real.sqrt (r i)*f i)) =
      ∑ i ∈ s, r i*f i :=
    sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hr i hi)]
  have eb : (∑ i ∈ s, Real.sqrt (r i)^2) = ∑ i ∈ s, r i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hr i hi)
  have ec : (∑ i ∈ s, (Real.sqrt (r i)*f i)^2) = ∑ i ∈ s, r i*f i^2 :=
    sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hr i hi)]
  rwa [ea,eb,ec] at h

private lemma sixth_sum {ι : Type*} (s : Finset ι) (r f : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, r i*f i)^6 ≤
      (∑ i ∈ s, r i)^4 * (∑ i ∈ s, r i^2) * ∑ i ∈ s, f i^6 := by
  let v0 := ∑ i ∈ s, r i
  let v1 := ∑ i ∈ s, r i*f i
  let v2 := ∑ i ∈ s, r i*f i^2
  let v3 := ∑ i ∈ s, r i*f i^3
  have v1n : 0 ≤ v1 := sum_nonneg fun i hi => mul_nonneg (hr i hi) (hf i hi)
  have h1 : v1^2 ≤ v0*v2 := mix_sq_sum s r f hr
  have h2 : v2^2 ≤ v1*v3 := by
    have h := mix_sq_sum s (fun i => r i*f i) f (fun i hi => mul_nonneg (hr i hi) (hf i hi))
    have e1 : (∑ i ∈ s, r i*f i*f i) = v2 := sum_congr rfl fun i _ => by ring
    have e2 : (∑ i ∈ s, r i*f i*f i^2) = v3 := sum_congr rfl fun i _ => by ring
    simpa only [e1,e2] using h
  have h3 : v1^3 ≤ v0^2*v3 := by
    by_cases hz : v1=0
    · have vn : 0 ≤ v3 := sum_nonneg fun i hi => mul_nonneg (hr i hi) (pow_nonneg (hf i hi) _)
      rw [hz, zero_pow (by decide : 3 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) vn
    apply le_of_mul_le_mul_right (a := v1) _ (lt_of_le_of_ne v1n (Ne.symm hz))
    calc
      v1^3*v1 = (v1^2)^2 := by ring
      _ ≤ (v0*v2)^2 := pow_le_pow_left₀ (sq_nonneg _) h1 _
      _ = v0^2*v2^2 := mul_pow ..
      _ ≤ v0^2*(v1*v3) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = v0^2*v3*v1 := by ring
  have h4 : v3^2 ≤ (∑ i ∈ s, r i^2) * ∑ i ∈ s, f i^6 := by
    have h := sum_mul_sq_le_sq_mul_sq s r (fun i => f i^3)
    simpa only [← pow_mul] using h
  calc
    v1^6 = (v1^3)^2 := by ring
    _ ≤ (v0^2*v3)^2 := pow_le_pow_left₀ (pow_nonneg v1n _) h3 _
    _ = v0^4*v3^2 := by ring
    _ ≤ v0^4 * ((∑ i ∈ s, r i^2) * ∑ i ∈ s, f i^6) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by dsimp only [v0]; ring

section
variable {p : ℕ} [NeZero p]

noncomputable def diffMass (T : Finset ℕ) (b : ℕ → ZMod p) (d : ZMod p) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, if b i-b j=d then 1 else 0

private noncomputable def hist {ι γ : Type*} [DecidableEq γ] (D : Finset ι) (f : ι → γ)
    (z : γ) : ℝ := ∑ i ∈ D, if f i=z then 1 else 0

private lemma hist_sum {ι γ : Type*} [Fintype γ] [DecidableEq γ] (D : Finset ι)
    (f : ι → γ) (g : γ → ℝ) :
    ∑ z, hist D f z*g z = ∑ i ∈ D, g (f i) := by
  classical
  simp_rw [hist,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

private lemma hist_nonneg {ι γ : Type*} [DecidableEq γ] (D : Finset ι)
    (f : ι → γ) (z : γ) : 0 ≤ hist D f z :=
  sum_nonneg fun _ _ => by split <;> norm_num

private def points (J : Finset (ZMod p)) (T : Finset ℕ) :=
  (T ×ˢ T) ×ˢ J

private def pairMap (b : ℕ → ZMod p) (v : (ℕ × ℕ) × ZMod p) : ZMod p × ZMod p :=
  (v.2+b v.1.1,v.2+b v.1.2)

omit [NeZero p] in
private lemma hist_le_difference (J : Finset (ZMod p)) (T : Finset ℕ)
    (b : ℕ → ZMod p) (z : ZMod p × ZMod p) :
    hist (points J T) (pairMap b) z ≤ diffMass T b (z.1-z.2) := by
  classical
  unfold hist points pairMap diffMass
  simp only [sum_product]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  by_cases h : b i-b j = z.1-z.2
  · rw [ite_eq_left h]
    calc
      (∑ x ∈ J, if (x+b i,x+b j)=z then (1:ℝ) else 0) ≤
          ∑ x ∈ J, if x=z.1-b i then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro x hx
        by_cases hz : (x+b i,x+b j)=z
        · have h1 := congrArg Prod.fst hz
          have he : x=z.1-b i := eq_sub_of_add_eq h1
          rw [ite_eq_left hz, ite_eq_left he]
        · rw [ite_eq_right hz]
          split <;> norm_num
      _ ≤ 1 := by simp; split <;> norm_num
  · have hnone (x : ZMod p) : (x+b i,x+b j) ≠ z := by
      intro he
      apply h
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      change x+b i=z.1 at e1
      change x+b j=z.2 at e2
      rw [←e1,←e2]
      abel
    simp [hnone,h]

private lemma mass_pair_sum (T : Finset ℕ) (b : ℕ → ZMod p) :
    ∑ v ∈ T ×ˢ T, diffMass T b (b v.1-b v.2) =
      ∑ d : ZMod p, diffMass T b d^2 := by
  classical
  let f (v : ℕ × ℕ) := b v.1-b v.2
  have em (d : ZMod p) : hist (T ×ˢ T) f d = diffMass T b d := by
    simp only [hist,f,diffMass,sum_product]
  have h := hist_sum (T ×ˢ T) f (diffMass T b)
  simp_rw [em,←sq] at h
  exact h.symm

private lemma hist_second (J : Finset (ZMod p)) (T : Finset ℕ) (b : ℕ → ZMod p) :
    ∑ z, hist (points J T) (pairMap b) z^2 ≤
      (J.card:ℝ) * ∑ d : ZMod p, diffMass T b d^2 := by
  classical
  let D := points J T
  let f := pairMap b
  calc
    ∑ z, hist D f z^2 ≤ ∑ z, hist D f z*diffMass T b (z.1-z.2) := by
      apply sum_le_sum
      intro z _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hist_le_difference J T b z) (hist_nonneg D f z)
    _ = ∑ v ∈ D, diffMass T b ((f v).1-(f v).2) := hist_sum D f _
    _ = ∑ v ∈ T ×ˢ T, (J.card:ℝ) * diffMass T b (b v.1-b v.2) := by
      dsimp only [D,points,f,pairMap]
      rw [sum_product]
      simp only [add_sub_add_left_eq_sub,sum_const,nsmul_eq_mul]
    _ = _ := by rw [← mul_sum, mass_pair_sum]

private lemma hist_first (J : Finset (ZMod p)) (T : Finset ℕ) (b : ℕ → ZMod p) :
    ∑ z, hist (points J T) (pairMap b) z = (J.card:ℝ)*(T.card:ℝ)^2 := by
  have h := hist_sum (points J T) (pairMap b) (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,nsmul_eq_mul,points,card_product,Nat.cast_mul] at h
  unfold points
  rw [h]
  ring

omit [NeZero p] in
private lemma shifted_rows (I T : Finset ℕ) (J H : Finset (ZMod p)) (a b : ℕ → ZMod p)
    (χ : ZMod p → ℝ) (α β : ℕ → ℂ) (ha : Set.InjOn a ↑I)
    (hshift : ∀ s ∈ H, ∀ i ∈ I, a i-s ∈ J) (hα : ∀ i ∈ I, ‖α i‖ ≤ 1) :
    (H.card:ℝ) * ‖∑ i ∈ I, ∑ n ∈ T, α i*β n*(χ (a i+b n):ℂ)‖^2 ≤
      (I.card:ℝ) * ∑ u ∈ J, ∑ s ∈ H,
        ‖∑ n ∈ T, β n*(χ (u+b n+s):ℂ)‖^2 := by
  classical
  let F (x : ZMod p) : ℂ := ∑ n ∈ T, β n*(χ (x+b n):ℂ)
  let S := ∑ i ∈ I, α i*F (a i)
  have he : (∑ i ∈ I, ∑ n ∈ T, α i*β n*(χ (a i+b n):ℂ))=S := by
    simp only [S,F,mul_sum,mul_assoc]
  have bound : ‖S‖^2 ≤ (I.card:ℝ) * ∑ i ∈ I, ‖F (a i)‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun i => α i*F (a i))) 2).trans
    simp only [norm_mul]
    apply (sum_mul_sq_le_sq_mul_sq I _ _).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    simpa using (sum_le_sum (s:=I) fun i hi => (pow_le_one₀ (norm_nonneg _) (hα i hi) : ‖α i‖^2≤1))
  have one (s : ZMod p) (hs : s∈H) :
      ‖S‖^2 ≤ (I.card:ℝ) * ∑ u ∈ J, ‖F (u+s)‖^2 := by
    apply bound.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum_of_injOn (fun i => a i - s)
    · intro i hi j hj he
      exact ha hi hj (sub_left_inj.mp he)
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact hshift s hs i hi
    · intro i hi
      simp
    · intro u hu hnu
      exact sq_nonneg _
  have hh := sum_le_sum one
  rw [he]
  calc
    (H.card:ℝ)*‖S‖^2 = ∑ _s ∈ H, ‖S‖^2 := by simp
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←mul_sum]
      rw [sum_comm]
      simp only [F,add_right_comm]

omit [NeZero p] in
private lemma row_corr (J H : Finset (ZMod p)) (T : Finset ℕ) (b : ℕ → ZMod p)
    (χ : ZMod p → ℝ) (β : ℕ → ℂ) (hβ : ∀ i ∈ T, ‖β i‖ ≤ 1) :
    (∑ u ∈ J, ∑ s ∈ H, ‖∑ n ∈ T, β n*(χ (u+b n+s):ℂ)‖^2) ≤
      ∑ v ∈ points J T, |∑ s ∈ H, χ ((pairMap b v).1+s)*χ ((pairMap b v).2+s)| := by
  classical
  let K (u s : ZMod p) (i : ℕ) := χ (u+b i+s)
  have single (u : ZMod p) :
      (∑ s ∈ H, ‖∑ n ∈ T, β n*(K u s n:ℂ)‖^2) ≤
      ∑ i ∈ T, ∑ j ∈ T, |∑ s ∈ H, K u s i*K u s j| := by
    let w (i j : ℕ) := (β i * (starRingEnd ℂ) (β j)) *
      ((∑ s ∈ H, K u s i*K u s j : ℝ):ℂ)
    have heq : (∑ i ∈ T, ∑ j ∈ T, w i j) =
        ((∑ s ∈ H, ‖∑ n ∈ T, β n*(K u s n:ℂ)‖^2 : ℝ):ℂ) := by
      dsimp only [w]
      push_cast
      simp_rw [mul_sum]
      rw [sum_comm]
      conv_lhs => enter [2,j]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj]
      simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    have ht := norm_sum_le T (fun i => ∑ j ∈ T, w i j)
    rw [heq,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))] at ht
    apply ht.trans
    apply sum_le_sum
    intro i hi
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j hj
    dsimp only [w]
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _) (hβ j hj)).trans (hβ i hi))
  refine (sum_le_sum (fun u _ => single u)).trans_eq ?_
  unfold points
  simp only [sum_product,pairMap,K]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem balanced_twelfth (I T : Finset ℕ) (J H : Finset (ZMod p)) (a b : ℕ → ZMod p)
    (χ : ZMod p → ℝ) (α β : ℕ → ℂ) (ha : Set.InjOn a ↑I)
    (hshift : ∀ s ∈ H, ∀ i ∈ I, a i-s ∈ J) (hα : ∀ i ∈ I, ‖α i‖ ≤ 1)
    (hβ : ∀ i ∈ T, ‖β i‖ ≤ 1) :
    ((H.card:ℝ) * ‖∑ i ∈ I, ∑ n ∈ T, α i*β n*(χ (a i+b n):ℂ)‖^2)^6 ≤
      (I.card:ℝ)^6 * ((J.card:ℝ)*(T.card:ℝ)^2)^4 *
      ((J.card:ℝ)* ∑ d : ZMod p, diffMass T b d^2) *
      (∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ H, χ (x+s)*χ (y+s)|^6) := by
  classical
  let D := points J T
  let f := pairMap b
  let g (z : ZMod p × ZMod p) := |∑ s ∈ H, χ (z.1+s)*χ (z.2+s)|
  have hg : ∀ z, 0 ≤ g z := fun z => abs_nonneg _
  have h1 := (shifted_rows I T J H a b χ α β ha hshift hα).trans
    (mul_le_mul_of_nonneg_left (row_corr J H T b χ β hβ) (Nat.cast_nonneg _))
  change _ ≤ (I.card:ℝ) * ∑ v ∈ D, g (f v) at h1
  rw [← hist_sum D f g] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 6
  rw [mul_pow (I.card:ℝ)] at h2
  refine h2.trans ?_
  have h3 := sixth_sum univ (hist D f) g (fun z _ => hist_nonneg D f z) (fun z _ => hg z)
  have h4 : ∑ z, g z^6 = ∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ H, χ (x+s)*χ (y+s)|^6 := by
    rw [Fintype.sum_prod_type]
  rw [show ∑ z, hist D f z = (J.card:ℝ)*(T.card:ℝ)^2 from hist_first J T b, h4] at h3
  calc
    (I.card:ℝ)^6 * (∑ z, hist D f z*g z)^6 ≤ _ :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := by
      have hv := hist_second J T b
      dsimp only [D,f]
      rw [← mul_assoc,←mul_assoc]
      gcongr

theorem balanced_interval (A M : ℕ) (T : Finset ℕ) (b : ℕ → ZMod p)
    (χ : ZMod p → ℝ) (α β : ℕ → ℂ) (hM : 0 < M) (hAM : A+M < p)
    (hα : ∀ i ∈ Ioc A (A+M), ‖α i‖ ≤ 1) (hβ : ∀ i ∈ T, ‖β i‖ ≤ 1)
    (C : ℝ) (hMom : ∀ H : Finset (ZMod p),
      ∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ H, χ (x+s)*χ (y+s)|^6 ≤
        C*((p:ℝ)^2*(H.card:ℝ)^3 + (p:ℝ)*(H.card:ℝ)^6)) :
    ‖∑ i ∈ Ioc A (A+M), ∑ n ∈ T, α i*β n*(χ ((i:ZMod p)+b n):ℂ)‖^12 ≤
      32*C*(M:ℝ)^5*(T.card:ℝ)^8*(∑ d : ZMod p, diffMass T b d^2)*
        ((p:ℝ)^2*(M:ℝ)^3+(p:ℝ)*(M:ℝ)^6) := by
  classical
  let H := (range M).image (fun t : ℕ => (t : ZMod p))
  let J := (range (2*M)).image (fun k : ℕ => ((A+1+k:ℕ):ZMod p)-(M:ZMod p))
  have hcH : H.card=M := by
    rw [show H=(range M).image (fun t : ℕ => (t : ZMod p)) from rfl, card_image_of_injOn, card_range]
    intro i hi j hj he
    have hit := mem_range.mp hi
    have hjt := mem_range.mp hj
    simpa only [ZMod.val_natCast_of_lt (by omega : i<p), ZMod.val_natCast_of_lt (by omega : j<p)]
      using congrArg ZMod.val he
  have hcJ : J.card ≤ 2*M :=
    (card_image_le (s := range (2*M))).trans_eq (card_range _)
  have hinj : Set.InjOn (fun i : ℕ => (i:ZMod p)) ↑(Ioc A (A+M)) := by
    intro i hi j hj he
    have h1 : i<p := (mem_Ioc.mp hi).2.trans_lt hAM
    have h2 : j<p := (mem_Ioc.mp hj).2.trans_lt hAM
    simpa only [ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] using congrArg ZMod.val he
  have shift (s : ZMod p) (hs : s∈H) (i : ℕ) (hi : i∈Ioc A (A+M)) : (i:ZMod p)-s∈J := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    have ht' := mem_range.mp ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    let k := i-(A+1)+(M-t)
    have hk : k < 2*M := by dsimp [k]; omega
    refine mem_image.mpr ⟨k,mem_range.mpr hk,?_⟩
    have eqn : A+1+k+t = i+M := by dsimp [k]; omega
    have en : ((A+1+k:ℕ):ZMod p)+(t:ZMod p) = (i:ZMod p)+(M:ZMod p) :=
      by exact_mod_cast congrArg (fun n : ℕ => (n:ZMod p)) eqn
    exact sub_eq_sub_iff_add_eq_add.mpr en
  have hh := balanced_twelfth (Ioc A (A+M)) T J H (fun i : ℕ => (i:ZMod p)) b
    χ α β hinj shift hα hβ
  have hcI : (Ioc A (A+M)).card=M := by simp [Nat.card_Ioc]
  rw [hcH,hcI,mul_pow,←pow_mul] at hh
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have he := le_of_mul_le_mul_left (show (M:ℝ)^6 *
      ‖∑ i ∈ Ioc A (A+M), ∑ n ∈ T, α i*β n*(χ ((i:ZMod p)+b n):ℂ)‖^12 ≤
      (M:ℝ)^6 * ((((J.card:ℝ)*(T.card:ℝ)^2)^4 * ((J.card:ℝ)*∑ d : ZMod p, diffMass T b d^2)) *
       (∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ H, χ (x+s)*χ (y+s)|^6)) from
        hh.trans_eq (by ring)) (pow_pos hm 6)
  apply he.trans
  have hJr : (J.card:ℝ)≤2*(M:ℝ) := by exact_mod_cast hcJ
  have mom := hMom H
  rw [hcH] at mom
  have hpos : 0 ≤ (∑ x : ZMod p, ∑ y : ZMod p, |∑ s ∈ H, χ (x+s)*χ (y+s)|^6) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ (((2*(M:ℝ))*(T.card:ℝ)^2)^4 * ((2*(M:ℝ))*∑ d : ZMod p, diffMass T b d^2)) *
          (C*((p:ℝ)^2*(M:ℝ)^3 + (p:ℝ)*(M:ℝ)^6)) := by
      apply mul_le_mul _ mom hpos (by positivity)
      gcongr
    _ = _ := by ring

end
end Fkm2014
