import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part004

section
namespace GoldbachDot.GoldenTypeI
open GoldenModulus (GMod)
open GoldenMultiplicativeSieve (reduce norm_reduced_char_le_one)
open HinzVaughan (lambdaI normI normI_mul)
open HinzMobius (muI abs_muI_le)
open HinzDivisorEnergy (normI_ge_one abs_lambdaI_le_log)
open scoped Classical BigOperators

 

theorem small_norm_box_count {r s W H U : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (_hH : 0<H) (hU : 0<U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    (S : Finset GZ) (hS : ∀ n ∈ S, 0<σ r n ∧ σ r n≤W ∧
      0<σ s n ∧ σ s n≤H ∧ σ r n*σ s n≤U) :
    S.card ≤ K*(⌊U⌋₊+1) := by
  let L (j : ℕ) := W/(2:ℝ)^(j+1)
  have hL (j) : 0<L j := div_pos hW (by positivity)
  let B (j : ℕ) := S.filter (fun n => L j < σ r n ∧ σ r n≤2*L j)
  have hcover : S ⊆ (Finset.range K).biUnion B := by
    intro n hn
    obtain ⟨a,b,c,d,e⟩ := hS n hn
    have hnonzero : 0 < ((QuadraticAlgebra.norm n : ℤ):ℝ) := by
      rw [σ_norm htr hnm]; exact mul_pos a c
    have hpos : 1≤σ r n*σ s n := by
      rw [←σ_norm htr hnm]
      exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm n by exact_mod_cast hnonzero)
    have ht : 0 < W/σ r n := div_pos hW a
    obtain ⟨j,hj0,hj1⟩ := exists_mem_Ico_zpow ht (by norm_num : (1:ℝ)<2)
    have hj : 0≤j := by
      by_contra! hh
      have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤0 by omega)
      rw [zpow_zero] at h
      exact (not_lt_of_ge ((le_div_iff₀ a).mpr (by simpa using b))) (hj1.trans_le h)
    have hjK : j < (K : ℤ) := by
      apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      rw [zpow_natCast]
      apply hj0.trans_lt
      apply (div_lt_iff₀ a).mpr
      have h1 : 1≤σ r n*H := hpos.trans (mul_le_mul_of_nonneg_left d a.le)
      have h2 := mul_lt_mul_of_pos_right hK a
      have h3 := mul_le_mul_of_nonneg_left h1 hW.le
      nlinarith
    have hjn : (j.toNat : ℤ)=j := Int.toNat_of_nonneg hj
    have hleft : L j.toNat < σ r n := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have h := (div_lt_iff₀ a).mp hj1
      have hj' : ((j.toNat+1:ℕ):ℤ) = j+1 := by push_cast; rw [hjn]
      rw [←hj',zpow_natCast] at h
      simpa only [mul_comm] using h
    have hright : σ r n ≤ 2*L j.toNat := by
      have h := (le_div_iff₀ a).mp hj0
      rw [←hjn,zpow_natCast] at h
      have hb' : σ r n ≤ W/(2:ℝ)^j.toNat :=
        (le_div_iff₀ (by positivity : (0:ℝ)<2^j.toNat)).mpr (by simpa only [mul_comm (σ r n)] using h)
      have hh : 2*L j.toNat = W/(2:ℝ)^j.toNat := by dsimp [L]; rw [pow_succ]; ring
      exact hh.symm ▸ hb'
    exact Finset.mem_biUnion.mpr ⟨j.toNat,Finset.mem_range.mpr (by exact_mod_cast (hjn.symm ▸ hjK)),
      Finset.mem_filter.mpr ⟨hn,hleft,hright⟩⟩
  have hc (j : ℕ) : (B j).card ≤ ⌊U⌋₊+1 := by
    have h := rectangle_pack (L:=L j) (V:=0) (W:=L j) (H:=U/L j)
      htr hnm (hL j).le (div_pos hU (hL j)) (B j) (fun n hn => by
        obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp hn
        obtain ⟨a,b,c,d,e⟩ := hS n ha
        refine ⟨hb.le,by linarith,c.le,?_⟩
        rw [zero_add,le_div_iff₀ (hL j)]
        rw [mul_comm (σ s n)]
        exact (mul_le_mul_of_nonneg_right hb.le c.le).trans e)
    rwa [show L j*(U/L j)=U by rw [mul_comm,div_mul_cancel₀ _ (hL j).ne']] at h
  calc
    _ ≤ ((Finset.range K).biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.range K, (B j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range K, (⌊U⌋₊+1) := Finset.sum_le_sum fun j _ => hc j
    _ = _ := by simp

noncomputable def actualS1 {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (U X Y : ℝ) {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ n ∈ (cutoffPoints htr hnm 0 0 hW hH X Y).filter (fun n => σ r n*σ s n ≤ U),
    (lambdaI (Ideal.span {n}) : ℂ)*χ (reduce d n)

noncomputable def actualS2 {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GZ)) (X Y : ℝ)
    {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ p ∈ I.product I, ((-(lambdaI p.1 * muI p.2) : ℝ):ℂ) *
    charCellSum χ (idealCutoff htr hnm 0 0 hW hH (p.1*p.2) X Y)

noncomputable def actualS3 {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) (I : Finset (Ideal GZ)) (X Y : ℝ)
    {d : GZ} (χ : MulChar (GMod d) ℂ) : ℂ :=
  ∑ a ∈ I, (muI a : ℂ) *
    ∑ n ∈ idealCutoff htr hnm 0 0 hW hH a X Y,
      ((Real.log (σ r n*σ s n)-Real.log (normI a) : ℝ):ℂ)*χ (reduce d n)

private theorem normI_span_positive {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (n : GZ) (h1 : 0<σ r n) (h2 : 0<σ s n) :
    normI (Ideal.span {n}) = σ r n*σ s n := by
  unfold normI
  rw [GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
    σ_norm htr hnm,abs_of_pos (mul_pos h1 h2)]

theorem actualS1_bound {r s W H U X Y : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (χ : MulChar (GMod d) ℂ) :
    ‖actualS1 htr hnm hW hH U X Y χ‖ ≤ (K:ℝ)*(U+1)*Real.log U := by
  let S := (cutoffPoints htr hnm 0 0 hW hH X Y).filter (fun n => σ r n*σ s n≤U)
  have hs (n : GZ) (hn : n∈S) : 0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H ∧
      σ r n*σ s n≤U := by
    obtain ⟨h,hN⟩ := Finset.mem_filter.mp hn
    obtain ⟨hm,_⟩ := Finset.mem_filter.mp h
    simpa only [inCell,zero_add,and_assoc] using And.intro ((mem_cellPoints ..).mp hm) hN
  have hsize := small_norm_box_count htr hnm hW hH (zero_lt_one.trans_le hU) K hK S hs
  have hsize' : (S.card:ℝ) ≤ K*((⌊U⌋₊ : ℕ)+1) := by exact_mod_cast hsize
  have hlog := Real.log_nonneg hU
  unfold actualS1
  calc
    _ ≤ ∑ n ∈ S, ‖(lambdaI (Ideal.span {n}) : ℂ)*χ (reduce d n)‖ := norm_sum_le ..
    _ ≤ ∑ _ ∈ S, Real.log U := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      obtain ⟨ha,_,hb,_,hnorm⟩ := hs n hn
      have hn0 : n≠0 := by rintro rfl; simp [σ] at ha
      have hi : (Ideal.span ({n}:Set GZ)) ≠ ⊥ :=
        fun h => hn0 (Ideal.span_singleton_eq_bot.mp h)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (abs_nonneg _) (norm_reduced_char_le_one hd χ n)).trans
      exact (abs_lambdaI_le_log hi).trans
        (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hi))
          ((normI_span_positive htr hnm n ha hb).symm ▸ hnorm))
    _ = (S.card:ℝ)*Real.log U := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right (hsize'.trans ?_) hlog
      gcongr
      exact Nat.floor_le (zero_le_one.trans hU)

private theorem ideal_small_card {r s U : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hU : 1≤U) (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A ≠ ⊥ ∧ normI A ≤ U) :
    (I.card:ℝ) ≤ 3*U+1 := by
  have h := nonzero_ideal_count_le htr hnm hr1 (zero_lt_one.trans_le hU) I hI
  have h' : (I.card:ℝ) ≤ (⌊3*U⌋₊ : ℕ)+1 := by exact_mod_cast h
  exact h'.trans (by linarith [Nat.floor_le (by positivity : (0:ℝ)≤3*U)])

theorem actualS2_mean {r s W H U : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) :
    charMean J (fun χ => actualS2 htr hnm hW hH I (X χ) (Y χ) χ) ≤
      (((K:ℝ)+1)^2*Real.sqrt (400*(W*H)+1))*((3*U+1)^2*Real.log U) := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
  have hh := typeI_plain_coeff_mean htr hnm hr1 hW hH hd J hJ K hK (I.product I)
    (fun p => p.1*p.2) (by
      intro p hp
      obtain ⟨a,b⟩ := Finset.mem_product.mp hp
      exact mul_ne_zero (hI p.1 a).1 (hI p.2 b).1)
    (fun p => ((-(lambdaI p.1 * muI p.2) : ℝ):ℂ)) X Y
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : (∑ p ∈ I.product I, ‖((-(lambdaI p.1 * muI p.2) : ℝ):ℂ)‖) ≤
      ((I.product I).card : ℝ)*Real.log U := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨a,b⟩ := Finset.mem_product.mp hp
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (abs_muI_le p.2)).trans
    exact (abs_lambdaI_le_log (hI p.1 a).1).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (hI p.1 a).1)) (hI p.1 a).2)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hU)
  have hc := Finset.card_product I I
  change (I.product I).card = _ at hc
  rw [hc,Nat.cast_mul,←pow_two]
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr (ideal_small_card htr hnm hr1 hU I hI)

theorem actualS3_mean {r s W H U : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K)
    {d : GZ} (hd : d ≠ 0) (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A ∈ I, A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ∈J, X χ ≤ W) (hy : ∀ χ∈J, Y χ ≤ H) :
    charMean J (fun χ => actualS3 htr hnm hW hH I (X χ) (Y χ) χ) ≤
      ((3*Real.log (W*H)+Real.log U)*(((K:ℝ)+1)^2*Real.sqrt (400*(W*H)+1)))*(3*U+1) := by
  have hh := typeI_log_coeff_mean htr hnm hr1 hW hH hWH hd J hJ K hK I id
    (fun a ha => (hI a ha).1) (fun a => (muI a : ℂ)) (fun a => Real.log (normI a))
    (E:=Real.log U) (fun a ha => ⟨Real.log_nonneg (normI_ge_one (hI a ha).1),
      Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (hI a ha).1)) (hI a ha).2⟩)
    X Y hx hy
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [Real.log_nonneg hWH,Real.log_nonneg hU]) (by positivity))
  calc
    _ ≤ ∑ _ ∈ I, (1:ℝ) := Finset.sum_le_sum fun a _ => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_muI_le a
    _ ≤ _ := by simpa using ideal_small_card htr hnm hr1 hU I hI

theorem charMean_add {d : GZ} (J : Finset (MulChar (GMod d) ℂ))
    (f g : MulChar (GMod d) ℂ → ℂ) :
    charMean J (fun χ => f χ+g χ) ≤ charMean J f+charMean J g := by
  unfold charMean
  rw [←add_div,←Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun χ _ => norm_add_le _ _) (Nat.cast_nonneg _)

theorem charMean_of_uniform {d : GZ} (hd : d≠0) (J : Finset (MulChar (GMod d) ℂ))
    (f : MulChar (GMod d) ℂ → ℂ) {C : ℝ} (hC : 0≤C) (hf : ∀ χ∈J, ‖f χ‖ ≤ C) :
    charMean J f ≤ C := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  have hφ : 0<(Nat.card (GMod d)ˣ : ℝ) := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  have hc : (J.card:ℝ) ≤ Nat.card (GMod d)ˣ := by
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact_mod_cast Finset.card_le_univ J
  apply (div_le_iff₀ hφ).mpr
  calc
    _ ≤ ∑ _ ∈ J,C := Finset.sum_le_sum hf
    _ = (J.card:ℝ)*C := by simp
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right hc hC

noncomputable def typeIBound (x U : ℝ) (K : ℕ) : ℝ :=
  (K:ℝ)*(U+1)*Real.log U +
  (((K:ℝ)+1)^2*Real.sqrt (400*x+1))*((3*U+1)^2*Real.log U) +
  ((3*Real.log x+Real.log U)*(((K:ℝ)+1)^2*Real.sqrt (400*x+1)))*(3*U+1)

 


theorem actualS123_mean {r s W H U : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H)
    (hU : 1≤U) (K : ℕ) (hK : W*H < (2:ℝ)^K) {d : GZ} (hd : d≠0)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ∈J, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ normI A≤U)
    (X Y : MulChar (GMod d) ℂ → ℝ) (hx : ∀ χ∈J, X χ ≤ W) (hy : ∀ χ∈J, Y χ ≤ H) :
    charMean J (fun χ => actualS1 htr hnm hW hH U (X χ) (Y χ) χ +
       actualS2 htr hnm hW hH I (X χ) (Y χ) χ +
       actualS3 htr hnm hW hH I (X χ) (Y χ) χ) ≤ typeIBound (W*H) U K := by
  let f (χ : MulChar (GMod d) ℂ) := actualS1 htr hnm hW hH U (X χ) (Y χ) χ
  let g (χ : MulChar (GMod d) ℂ) := actualS2 htr hnm hW hH I (X χ) (Y χ) χ
  let h (χ : MulChar (GMod d) ℂ) := actualS3 htr hnm hW hH I (X χ) (Y χ) χ
  have hf := charMean_of_uniform hd J f (C:=(K:ℝ)*(U+1)*Real.log U)
    (by have := Real.log_nonneg hU; positivity)
    (fun χ _ => actualS1_bound htr hnm hW hH hU K hK hd χ)
  have hg := actualS2_mean htr hnm hr1 hW hH hU K hK hd J hJ I hI X Y
  have hh := actualS3_mean htr hnm hr1 hW hH hWH hU K hK hd J hJ I hI X Y hx hy
  change charMean J (fun χ => f χ+g χ+h χ) ≤ _
  exact (charMean_add J (fun χ => f χ+g χ) h).trans
    (add_le_add ((charMean_add J f g).trans (add_le_add hf hg)) hh)

 

theorem actualS123_moduli {r s W H U Q : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) (hU : 1≤U) (hQ : 1≤Q)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) (D : Finset GZ)
    (hd : ∀ d∈D, d≠0 ∧ normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ)) (hJ : ∀ d∈D, ∀ χ∈J d, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ normI A≤U)
    (X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ)
    (hx : ∀ d∈D, ∀ χ∈J d, X d χ ≤ W) (hy : ∀ d∈D, ∀ χ∈J d, Y d χ ≤ H) :
    (∑ d ∈ D, charMean (J d) (fun χ => actualS1 htr hnm hW hH U (X d χ) (Y d χ) χ +
       actualS2 htr hnm hW hH I (X d χ) (Y d χ) χ +
       actualS3 htr hnm hW hH I (X d χ) (Y d χ) χ)) ≤ (3*Q+1)*typeIBound (W*H) U K := by
  have hb := ideal_small_card htr hnm hr1 hQ (D.image (fun d => Ideal.span ({d}:Set GZ))) (by
    intro A hA
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp hA
    exact ⟨fun hh => (hd d hd').1 (Ideal.span_singleton_eq_bot.mp hh),(hd d hd').2⟩)
  rw [Finset.card_image_of_injOn hdist] at hb
  have hnn : 0≤typeIBound (W*H) U K := by
    have hx := Real.log_nonneg hWH
    have hy := Real.log_nonneg hU
    unfold typeIBound
    positivity
  calc
    _ ≤ ∑ _ ∈ D, typeIBound (W*H) U K := Finset.sum_le_sum (fun d hd' =>
      actualS123_mean htr hnm hr1 hW hH hWH hU K hK (hd d hd').1 (J d) (hJ d hd') I hI
        (X d) (Y d) (hx d hd') (hy d hd'))
    _ = (D.card:ℝ)*typeIBound (W*H) U K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hnn

end GoldbachDot.GoldenTypeI

end

section
namespace GoldbachDot.GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

 

theorem support_cutoff_attains {r s W H : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) (K : ℕ) (hK : W*H < (2:ℝ)^K) (F : ℝ → ℝ → ℝ)
    (hF : ∀ x y x' y', cutoffPoints htr hnm 0 0 hW hH x y =
      cutoffPoints htr hnm 0 0 hW hH x' y' → F x y = F x' y') :
    ∃ x y : ℝ, x≤W ∧ y≤H ∧ ∀ x' y', F x' y' ≤ F x y := by
  let M := (2:ℝ)^K
  have hM : 0<M := by dsimp [M]; positivity
  let u (i : ℕ) := (i:ℝ)/M*W
  let v (j : ℕ) := (j:ℝ)/M*H
  let B := (Finset.range (2^K+1)).product (Finset.range (2^K+1))
  have hn : B.Nonempty := ⟨(0,0),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩
  obtain ⟨ij,hij,hmax⟩ := Finset.exists_max_image B (fun p : ℕ×ℕ => F (u p.1) (v p.2)) hn
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have h1 : (ij.1:ℝ)≤M := by dsimp [M]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : (ij.2:ℝ)≤M := by dsimp [M]; exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨u ij.1,v ij.2,?_,?_,fun x y => ?_⟩
  · exact mul_le_of_le_one_left hW.le ((div_le_one hM).mpr h1)
  · exact mul_le_of_le_one_left hH.le ((div_le_one hM).mpr h2)
  obtain ⟨i,j,hi,hj,hpts⟩ := gold_mesh_cutoffs (L:=0) (V:=0) (X:=x) (Y:=y) htr hnm hW hH K hK
  have heq : cutoffPoints htr hnm 0 0 hW hH x y = cutoffPoints htr hnm 0 0 hW hH (u i) (v j) := by
    ext n
    simp only [cutoffPoints,Finset.mem_filter]
    have hui : σ r n ≤ u i ↔ (σ r n-0)/W ≤ i/(2:ℝ)^K := by
      unfold u M; rw [div_le_iff₀ hW,sub_zero]
    have hvj : σ s n ≤ v j ↔ (σ s n-0)/H ≤ j/(2:ℝ)^K := by
      unfold v M; rw [div_le_iff₀ hH,sub_zero]
    exact ⟨fun ⟨h,hh⟩ => ⟨h,(and_congr hui hvj).mpr ((hpts n h).mp hh)⟩,
      fun ⟨h,hh⟩ => ⟨h,(hpts n h).mpr ((and_congr hui hvj).mp hh)⟩⟩
  rw [hF x y _ _ heq]
  exact hmax (i,j) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)

 

theorem actualS123_max_moduli {r s W H U Q : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (hW : 0<W) (hH : 0<H) (hWH : 1≤W*H) (hU : 1≤U) (hQ : 1≤Q)
    (K : ℕ) (hK : W*H < (2:ℝ)^K) (D : Finset GZ)
    (hd : ∀ d∈D, d≠0 ∧ HinzVaughan.normI (Ideal.span {d})≤Q)
    (hdist : (D : Set GZ).InjOn fun d => Ideal.span ({d} : Set GZ))
    (J : ∀ d : GZ, Finset (MulChar (GMod d) ℂ)) (hJ : ∀ d∈D, ∀ χ∈J d, χ≠1)
    (I : Finset (Ideal GZ)) (hI : ∀ A∈I,A≠⊥ ∧ HinzVaughan.normI A≤U) :
    let T (d : GZ) (χ : MulChar (GMod d) ℂ) (x y : ℝ) : ℂ :=
      actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
      actualS3 htr hnm hW hH I x y χ
    ∃ X Y : ∀ d : GZ, MulChar (GMod d) ℂ → ℝ,
      (∀ d χ x y, ‖T d χ x y‖ ≤ ‖T d χ (X d χ) (Y d χ)‖) ∧
      (∑ d ∈ D, charMean (J d) (fun χ => T d χ (X d χ) (Y d χ))) ≤
        (3*Q+1)*typeIBound (W*H) U K := by
  dsimp only
  have hm (d : GZ) (χ : MulChar (GMod d) ℂ) :=
    support_cutoff_attains htr hnm hW hH K hK (fun x y =>
      ‖actualS1 htr hnm hW hH U x y χ+actualS2 htr hnm hW hH I x y χ+
        actualS3 htr hnm hW hH I x y χ‖) (by
      intro x y x' y' he
      simp only [actualS1,actualS2,actualS3,idealCutoff,he])
  choose X Y hX hY hXY using hm
  refine ⟨X,Y,hXY,?_⟩
  exact actualS123_moduli htr hnm hr1 hW hH hWH hU hQ K hK D hd hdist J hJ I hI X Y
    (fun d _ χ _ => hX d χ) (fun d _ χ _ => hY d χ)

 

theorem actual_typeI_envelope {x U Q L F : ℝ} (hx : 1≤x) (hU : 1≤U) (hQ : 1≤Q)
    (hL : 1≤L) (hF : 1≤F) (D K : ℕ) (hxL : Real.log x≤L)
    (hUL : Real.log U≤(D:ℝ)*L) (hK : (K:ℝ)+1≤F*L) :
    (3*Q+1)*typeIBound x U K ≤
      (4*(2*(D:ℝ)*F+336*(D:ℝ)*F^2+84*(3+(D:ℝ))*F^2)) *
        (Q*Real.sqrt (x+1)*U^2*L^6) := by
  let R := Real.sqrt (x+1)
  let M := ((K:ℝ)+1)^2 * Real.sqrt (400*x+1)
  have hR : 1≤R := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hM : M ≤ (F*L)^2*(21*R) := by
    have hs : Real.sqrt (400*x+1) ≤ 21*R := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤400*x+1)]
      dsimp [R]
      rw [Real.sq_sqrt (by positivity : 0≤x+1)]
      linarith
    exact mul_le_mul ((sq_le_sq₀ (by positivity) (by positivity)).mpr hK) hs
      (Real.sqrt_nonneg _) (by positivity)
  have hL0 : 0≤L := zero_le_one.trans hL
  have hF0 : 0≤F := zero_le_one.trans hF
  have hU0 : 0≤U := zero_le_one.trans hU
  have hQ0 : 0≤Q := zero_le_one.trans hQ
  have hlx := Real.log_nonneg hx
  have hlU := Real.log_nonneg hU
  have hR0 := zero_le_one.trans hR
  have hK' : (K:ℝ)≤F*L := by linarith
  have hLc : 1≤L^2 := one_le_pow₀ hL
  have hU' : U+1≤2*U := by linarith
  have hU'' : 3*U+1≤4*U := by linarith
  have hUS : (1:ℝ)≤U := hU
  have h1 : (K:ℝ)*(U+1)*Real.log U ≤
      (2*(D:ℝ)*F)*(R*U^2*L^3) := by
    calc
      _ ≤ (F*L)*(2*U)*((D:ℝ)*L) := by gcongr
      _ = (2*(D:ℝ)*F)*(1*U*1*L^2) := by ring
      _ ≤ _ := by
        rw [pow_succ L 2,pow_two U]
        have ha : 1*U*1*L^2 ≤ R* (U*U)*(L^2*L) := by
          calc
            _ ≤ R*U*U*(L^2*L) := by
              gcongr
              simpa using mul_le_mul_of_nonneg_left hL (by positivity : 0≤L^2)
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left ha (by positivity)
  have h2 : M*((3*U+1)^2*Real.log U) ≤
      (336*(D:ℝ)*F^2)*(R*U^2*L^3) := by
    calc
      _ ≤ ((F*L)^2*(21*R))*((4*U)^2*((D:ℝ)*L)) := by gcongr
      _ = _ := by ring
  have h3 : ((3*Real.log x+Real.log U)*M)*(3*U+1) ≤
      (84*(3+(D:ℝ))*F^2)*(R*U^2*L^3) := by
    have hh : 3*Real.log x+Real.log U ≤ (3+(D:ℝ))*L := by linarith
    calc
      _ ≤ (((3+(D:ℝ))*L)*((F*L)^2*(21*R)))*(4*U) := by gcongr
      _ = (84*(3+(D:ℝ))*F^2)*(R*(U*1)*L^3) := by ring
      _ ≤ _ := by rw [pow_two U]; gcongr
  let C := (2*(D:ℝ)*F+336*(D:ℝ)*F^2+84*(3+(D:ℝ))*F^2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hb : typeIBound x U K ≤ C*(R*U^2*L^3) := by
    have h := add_le_add (add_le_add h1 h2) h3
    unfold typeIBound
    change _ ≤ _ at h
    convert h using 1
    dsimp [C]; ring
  have hn : 0≤typeIBound x U K := by unfold typeIBound; positivity
  calc
    _ ≤ (4*Q)*(C*(R*U^2*L^3)) := mul_le_mul (by linarith) hb hn (by positivity)
    _ = (4*C)*(Q*R*U^2*L^3) := by ring
    _ ≤ _ := by gcongr; norm_num


 
theorem exists_all_small_ideals {r s U : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (hU : 0<U) : ∃ I : Finset (Ideal GZ), ∀ A, A ∈ I ↔ A≠⊥ ∧ HinzVaughan.normI A≤U := by
  let S := {A : Ideal GZ | A≠⊥ ∧ HinzVaughan.normI A≤U}
  have h : S.Finite := by
    by_contra hh
    obtain ⟨I,hI,hc⟩ := Set.Infinite.exists_subset_card_eq hh (⌊3*U⌋₊+2)
    have hp := nonzero_ideal_count_le htr hnm hr1 hU I (fun A h => hI h)
    omega
  exact ⟨h.toFinset,fun A => Set.Finite.mem_toFinset _⟩

 
theorem genuine_primitive_ne_one {d : GZ} (hd : d≠0)
    (hN : 1 < Nat.card (GMod d)) {χ : MulChar (GMod d) ℂ}
    (hχ : GoldenGauss.PrimitiveOnCongruenceKernels χ) : χ≠1 := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Nontrivial (GMod d) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rwa [←Nat.card_eq_fintype_card])
  intro he
  obtain ⟨u,_,hu⟩ := hχ ⊤ top_ne_bot
  exact hu (he.symm ▸ MulChar.one_apply u.isUnit)

 

theorem actual_typeI_choose_range {x U Q : ℝ} (hx : 1≤x) (hU : 1≤U) (hQ : 1≤Q)
    (A B D : ℕ) (hB : 2*D+A+9≤B)
    (hU' : U≤(1+Real.log x)^D) (hQ' : Q≤Real.sqrt x/(1+Real.log x)^B) :
    ∃ K : ℕ, x<(2:ℝ)^K ∧
      (3*Q+1)*typeIBound x U K ≤
      (8*(2*(D:ℝ)*(3+1/Real.log 2)+336*(D:ℝ)*(3+1/Real.log 2)^2+
        84*(3+(D:ℝ))*(3+1/Real.log 2)^2))*x/(1+Real.log x)^(A+3) := by
  let L := 1+Real.log x
  let F := 3+1/Real.log 2
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hF : 1≤F := by
    have hp : 0≤1/Real.log 2 := by
      exact div_nonneg zero_le_one (Real.log_pos (by norm_num)).le
    dsimp [F]; linarith
  have hlU : Real.log U≤(D:ℝ)*L := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hU) hU'
    change Real.log U ≤ Real.log (L^D) at hh
    rw [Real.log_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hL0).trans (by linarith)) (Nat.cast_nonneg _))
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx
  refine ⟨K,hK,?_⟩
  have he := actual_typeI_envelope hx hU hQ hL hF D K (by dsimp [L]; linarith) hlU hK'
  have hb := typeI_log_budget hx (zero_le_one.trans hQ) (zero_le_one.trans hU) hL hB hU' hQ'
  apply he.trans
  let C := 2*(D:ℝ)*F+336*(D:ℝ)*F^2+84*(3+(D:ℝ))*F^2
  have hC : 0≤4*C := by have := zero_le_one.trans hF; dsimp [C]; positivity
  exact (mul_le_mul_of_nonneg_left hb hC).trans_eq (by dsimp [C,F,L]; ring)


 
theorem positive_balanced_ideal_generator {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (hr1 : 1<r) (A : Ideal GZ) (hA : A≠⊥) :
    ∃ q : GZ, Ideal.span ({q} : Set GZ) = A ∧ 0<σ r q ∧ 0<σ s q ∧
      σ r q ≤ 3*Real.sqrt (HinzVaughan.normI A) ∧ σ s q ≤ Real.sqrt (HinzVaughan.normI A) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨d,hd⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({d} : Set GZ) at hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hA (hd.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq,hp,hrb,hsb⟩ := balanced_modulus_associate htr hnm hr1
    (W:=1) (H:=1) (by norm_num) (by norm_num) hd0
  let N : ℝ := (Nat.card (GZ ⧸ A) : ℝ)
  have hpN : N = σ r q*σ s q := by
    dsimp [N]
    rw [hd,←hq,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
      σ_norm htr hnm,abs_of_pos (mul_pos hrq hsq)]
  have hN : 0<N := hpN ▸ mul_pos hrq hsq
  have hEq : N*Real.sqrt (1/N) = Real.sqrt N := by
    have hl : 0≤N*Real.sqrt (1/N) := by positivity
    have hr : 0≤Real.sqrt N := Real.sqrt_nonneg _
    have h : (N*Real.sqrt (1/N))^2 = (Real.sqrt N)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤1/N),Real.sq_sqrt hN.le]
      field_simp
    have h' := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg hl,abs_of_nonneg hr] at h'
  have hwb : 1/σ r q ≤ Real.sqrt (1/N) := by
    unfold N
    rw [hd]
    simpa only [one_mul] using hrb
  have hhb : 1/σ s q ≤ 3*Real.sqrt (1/N) := by
    unfold N
    rw [hd]
    simpa only [one_mul] using hsb
  have hx := mul_le_mul_of_nonneg_left hhb hN.le
  have hy := mul_le_mul_of_nonneg_left hwb hN.le
  have hx' : N*(1/σ s q) = σ r q := by rw [hpN]; field_simp
  have hy' : N*(1/σ r q) = σ s q := by rw [hpN]; field_simp
  rw [hx',show N*(3*Real.sqrt (1/N))=3*(N*Real.sqrt (1/N)) by ring,hEq] at hx
  rw [hy',hEq] at hy
  exact ⟨q,hq.trans hd.symm,hrq,hsq,hx,hy⟩


end GoldbachDot.GoldenTypeI

end

section
namespace GoldbachDot.HinzMitsuiAngle

open GoldenTypeI HinzVaughan
open scoped Classical

 
def periodUnit : GIˣ := ⟨⟨1,1⟩,⟨2,-1⟩,by decide,by decide⟩

theorem sigma_period (r : ℝ) (hr : r*r=1+r) :
    σ r (periodUnit : GI)=r^2 := by
  change 1+1*r=r^2
  nlinarith

theorem sigma_zpow {r : ℝ} (hr : r*r=1+r) (u : GIˣ) (k : ℤ) :
    σ r ((u^k : GIˣ) : GI) = (σ r u)^k := by
  let f := Units.map (GoldenMultiplicativeSieve.evalRoot r hr)
  change ((f (u^k) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ)^k
  rw [map_zpow,Units.val_zpow_eq_zpow_val]

theorem sigma_injective {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) :
    Function.Injective (σ r) := by
  intro a b h
  have he : σ r (a-b)=0 := by
    simp only [σ,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,Int.cast_sub] at h ⊢
    linear_combination h
  apply sub_eq_zero.mp
  by_contra hf
  apply HinzBridge.norm_ne_zero hf
  have hn₀ := σ_norm ht hn (a-b)
  rw [he,zero_mul] at hn₀
  exact_mod_cast hn₀

theorem tp_unit_norm {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (u : GIˣ)
    (hx : 0<σ r u) (hy : 0<σ s u) : σ r u * σ s u=1 := by
  have hf : 0<QuadraticAlgebra.norm (u : GI) := by
    have hh : 0 < ((QuadraticAlgebra.norm (u : GI) : ℤ) : ℝ) := by
      rw [σ_norm ht hn]; exact mul_pos hx hy
    exact_mod_cast hh
  have hh := Int.isUnit_iff_abs_eq.mp (u.isUnit.map QuadraticAlgebra.norm)
  rw [abs_of_pos hf] at hh
  rw [←σ_norm ht hn,hh,Int.cast_one]

 
theorem unit_gap_exact {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (u : GIˣ) (hx : 1<σ r u) (hy : 0<σ s u) : r^2≤σ r u := by
  have hprod:=tp_unit_norm ht hn u ((zero_lt_one : (0:ℝ)<1).trans hx) hy
  have hrs : 0<r-s := by linarith
  have hrp : 0<r := by linarith
  have hsp : s<0 := by linarith
  have hq : r^2*s^2=1 := by nlinarith [congrArg (fun x:ℝ=>x^2) hn]
  let x:=σ r u; let y:=σ s u
  change 1<x at hx
  change 0<y at hy
  change x*y=1 at hprod
  have hxy : 0 < x-y := by
    nlinarith [mul_pos (sub_pos.mpr hx) hy]
  by_contra! hc
  change x<r^2 at hc
  have hv : s^2<y := by
    nlinarith [mul_pos (sub_pos.mpr hc) hy,
      mul_nonneg (sq_nonneg r) (sq_nonneg s),
      mul_pos (sq_pos_of_ne_zero (ne_of_gt hrp)) (show 0<y from hy)]
  have hd : x-y = (u.val.im : ℝ)*(r-s) := by dsimp [x,y,σ]; ring
  have hi : 0 < u.val.im := by
    exact_mod_cast (pos_of_mul_pos_left (hd ▸ hxy) hrs.le : 0<(u.val.im:ℝ))
  have hh : (1:ℝ)≤u.val.im := by exact_mod_cast (show 1≤u.val.im by omega)
  have hmin := mul_le_mul_of_nonneg_right hh hrs.le
  nlinarith [mul_pos (sub_pos.mpr hrs) (show 0<r+s from by linarith),
    show r^2-s^2=r-s by linear_combination (r-s)*ht]

 

theorem positive_unit_zpowers {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (u : GIˣ) (hx : 0 < σ r u) (hy : 0 < σ s u) :
    ∃ k : ℤ, u=periodUnit^k := by
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  have hr2 : 1<r^2 := by nlinarith
  have hs2 : 0<s^2 := by apply sq_pos_of_ne_zero; linarith
  obtain ⟨k,hk,hk'⟩ := exists_mem_Ico_zpow hx hr2
  change (r^2)^k ≤ σ r u at hk
  change σ r u < (r^2)^(k+1) at hk'
  let v := u * periodUnit^(-k)
  have hv (a : ℝ) (ha : a*a=1+a) : σ a (v : GI)=σ a u * (a^2)^(-k) := by
    rw [show (v : GI) = (u : GI) * ((periodUnit^(-k) : GIˣ) : GI) by rfl,
      σ_mul ha,sigma_zpow ha,sigma_period a ha]
  have hvy : 0<σ s v := by rw [hv s sroot]; exact mul_pos hy (zpow_pos hs2 _)
  have hb : 0<r^2 := zero_lt_one.trans hr2
  rw [zpow_add₀ hb.ne',zpow_one] at hk'
  have hva : 1 ≤ σ r v ∧ σ r v < r^2 := by
    rw [hv r rroot,zpow_neg]
    constructor
    · simpa [mul_inv_cancel₀ (zpow_pos hb k).ne'] using
        mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr (zpow_pos hb k).le)
    · calc
        _ < ((r^2)^k*r^2)*((r^2)^k)⁻¹ :=
          mul_lt_mul_of_pos_right hk' (inv_pos.mpr (zpow_pos hb k))
        _ = _ := by field_simp
  have hv1 : σ r v=1 := le_antisymm
    (le_of_not_gt fun h => (not_lt_of_ge (unit_gap_exact ht hn hr v h hvy)) hva.2) hva.1
  have hvone : v=1 := Units.ext ((sigma_injective ht hn) (by simpa [σ,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] using hv1))
  have hcancel := congrArg (fun w : GIˣ => w*periodUnit^k) hvone
  exact ⟨k,by simpa [v,mul_assoc,←zpow_add] using hcancel⟩

 

noncomputable def rawAngle (r s : ℝ) (a : GI) : ℝ :=
    (Real.log (σ r a) - Real.log (σ s a)) / (2*Real.log (r^2))

theorem mul_pos_both {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) {a b : GI}
    (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b) :
    0<σ r (a*b) ∧ 0<σ s (a*b) := by
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  rw [σ_mul rroot,σ_mul sroot]
  exact ⟨mul_pos ha.1 hb.1,mul_pos ha.2 hb.2⟩

theorem rawAngle_mul {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) {a b : GI}
    (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b) :
    rawAngle r s (a*b)=rawAngle r s a+rawAngle r s b := by
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  unfold rawAngle
  rw [σ_mul rroot,σ_mul sroot,Real.log_mul ha.1.ne' hb.1.ne',Real.log_mul ha.2.ne' hb.2.ne',←add_div]
  congr 1
  ring

theorem period_power_pos {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (k : ℤ) :
    0<σ r (↑(periodUnit^k) : GI) ∧ 0<σ s (↑(periodUnit^k) : GI) := by
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  have hr : r≠0 := by rintro rfl; norm_num at hn
  have hs : s≠0 := by rintro rfl; norm_num at hn
  rw [sigma_zpow rroot,sigma_zpow sroot,sigma_period r rroot,sigma_period s sroot]
  exact ⟨zpow_pos (sq_pos_of_ne_zero hr) k,zpow_pos (sq_pos_of_ne_zero hs) k⟩

theorem rawAngle_period_power {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) : rawAngle r s (↑(periodUnit^k) : GI)=k := by
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  have hr2 : 1<r^2 := by nlinarith
  have hl : 0<Real.log (r^2) := Real.log_pos hr2
  have hq : r^2*s^2=1 := by nlinarith [congrArg (fun x:ℝ=>x^2) hn]
  have hi : s^2=(r^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  unfold rawAngle
  rw [sigma_zpow rroot,sigma_zpow sroot,sigma_period r rroot,sigma_period s sroot,
    Real.log_zpow,Real.log_zpow,hi,Real.log_inv]
  field_simp
  <;> ring

theorem rawAngle_translate {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {a : GI} (ha : 0<σ r a ∧ 0<σ s a) (k : ℤ) :
    rawAngle r s (a*(↑(periodUnit^k) : GI))=rawAngle r s a+k := by
  rw [rawAngle_mul ht hn ha (period_power_pos ht hn k),rawAngle_period_power ht hn hr]

private noncomputable instance : IsDomain GI :=
  QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square

theorem positive_generators_related {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {a b : GI} (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b)
    (hI : Ideal.span ({a} : Set GI)=Ideal.span ({b} : Set GI)) :
    ∃ k : ℤ, b=a*(↑(periodUnit^k) : GI) ∧ rawAngle r s b=rawAngle r s a+k := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
  have rroot : r*r=1+r := by linear_combination r*ht-hn
  have sroot : s*s=1+s := by linear_combination s*ht-hn
  have h₁ := congrArg (σ r) hu
  have h₂ := congrArg (σ s) hu
  rw [σ_mul rroot] at h₁
  rw [σ_mul sroot] at h₂
  have hx : 0<σ r u := pos_of_mul_pos_right (h₁.symm ▸ hb.1) ha.1.le
  have hy : 0<σ s u := pos_of_mul_pos_right (h₂.symm ▸ hb.2) ha.2.le
  obtain ⟨k,rfl⟩ := positive_unit_zpowers ht hn hr u hx hy
  refine ⟨k,hu.symm,?_⟩
  rw [←hu,rawAngle_translate ht hn hr ha]

 

theorem existsUnique_angular_generator {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (I : Ideal GI) (hI : I≠⊥) :
    ∃! a : GI, Ideal.span ({a} : Set GI)=I ∧
      (0<σ r a ∧ 0<σ s a) ∧ rawAngle r s a ∈ Set.Ico 0 1 := by
  obtain ⟨a,ha,har,has,_,_⟩ := positive_balanced_ideal_generator ht hn hr I hI
  let k : ℤ := -⌊rawAngle r s a⌋
  let b : GI := a * (↑(periodUnit^k) : GI)
  have hb : Ideal.span ({b} : Set GI)=I := by
    rw [←ha]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨(periodUnit^k)⁻¹,by simp [b,mul_assoc]⟩
  have hbp : 0<σ r b ∧ 0<σ s b := mul_pos_both ht hn ⟨har,has⟩ (period_power_pos ht hn k)
  have hbz : rawAngle r s b ∈ Set.Ico 0 1 := by
    rw [Set.mem_Ico,rawAngle_translate ht hn hr ⟨har,has⟩]
    exact ⟨by simp [k]; linarith [Int.floor_le (rawAngle r s a)],
      by simp [k]; linarith [Int.lt_floor_add_one (rawAngle r s a)]⟩
  refine ⟨b,⟨hb,hbp,hbz⟩,?_⟩
  rintro c ⟨hc,hcp,hcz⟩
  obtain ⟨j,hj,hz⟩ := positive_generators_related ht hn hr hbp hcp (hb.trans hc.symm)
  have h0 : (-1:ℝ)<j := by linarith [hbz.2,hcz.1]
  have h1 : (j:ℝ)<1 := by linarith [hbz.1,hcz.2]
  have hj0 : j=0 := by
    have x : (-1:ℤ)<j := by exact_mod_cast h0
    have y : j<1 := by exact_mod_cast h1
    omega
  simp [hj,hj0]

end GoldbachDot.HinzMitsuiAngle

end

section
namespace GoldbachDot.HinzMitsuiPolar

open GoldenTypeI HinzVaughan HinzMitsuiAngle
open scoped Classical

noncomputable def boxCap (P W H θ : ℝ) : ℝ :=
  min (W^2*Real.exp (-(2*P*θ))) (H^2*Real.exp (2*P*θ))

theorem ratio_exp {r s : ℝ} (hr : 1<r) {a : GI}
    (ha : 0<σ r a ∧ 0<σ s a) :
    Real.exp (2*Real.log (r^2)*rawAngle r s a)=σ r a/σ s a := by
  have hp : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  unfold rawAngle
  rw [mul_div_cancel₀ _ (by positivity : 2*Real.log (r^2)≠0),
    ←Real.log_div ha.1.ne' ha.2.ne',Real.exp_log (div_pos ha.1 ha.2)]

 


theorem rectangle_iff_norm_cap {r s W H : ℝ} (hr : 1<r) (hW : 0<W) (hH : 0<H)
    {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    (σ r a≤W ∧ σ s a≤H) ↔
    σ r a*σ s a≤boxCap (Real.log (r^2)) W H (rawAngle r s a) := by
  rw [boxCap,Real.exp_neg,ratio_exp hr ha,le_min_iff,inv_div]
  have h₁ : σ r a * σ s a ≤ W^2*(σ s a/σ r a) ↔ (σ r a)^2≤W^2 := by
    rw [←mul_div_assoc,le_div_iff₀ ha.1]
    constructor <;> intro h
    · have h' : (σ r a)^2 * σ s a≤W^2*σ s a := by nlinarith only [h]
      exact le_of_mul_le_mul_right h' ha.2
    · have h' := mul_le_mul_of_nonneg_right h ha.2.le
      nlinarith only [h']
  have h₂ : σ r a * σ s a ≤ H^2*(σ r a/σ s a) ↔ (σ s a)^2≤H^2 := by
    rw [←mul_div_assoc,le_div_iff₀ ha.2]
    constructor <;> intro h
    · have h' : (σ s a)^2 * σ r a≤H^2*σ r a := by nlinarith only [h]
      exact le_of_mul_le_mul_right h' ha.1
    · have h' := mul_le_mul_of_nonneg_right h ha.1.le
      nlinarith only [h']
  rw [h₁,h₂,sq_le_sq₀ ha.1.le hW.le,sq_le_sq₀ ha.2.le hH.le]

 

theorem boxCap_tent {P W H : ℝ} (hP : 0<P) (hW : 0<W) (hH : 0<H) (θ : ℝ) :
    boxCap P W H θ = W*H * Real.exp (-(2*P)*|θ - Real.log (W/H)/(2*P)|) := by
  let t := Real.log (W/H)/(2*P)
  change min _ _ = W*H*Real.exp (-(2*P)*|θ-t|)
  have h2 : 2*P≠0 := by positivity
  have he : Real.exp (2*P*t)=W/H := by
    simp [t,mul_div_cancel₀ _ h2,Real.exp_log (div_pos hW hH)]
  have h₁ : W^2*Real.exp (-(2*P*θ)) = W*H*Real.exp (-(2*P)*(θ-t)) := by
    rw [show -(2*P)*(θ-t) = -(2*P*θ)+2*P*t by ring,Real.exp_add,he]
    field_simp
  have h₂ : H^2*Real.exp (2*P*θ) = W*H*Real.exp ((2*P)*(θ-t)) := by
    rw [show (2*P)*(θ-t) = 2*P*θ+ -(2*P*t) by ring,Real.exp_add,Real.exp_neg,he,inv_div]
    field_simp
  rw [h₁,h₂]
  rcases le_or_gt t θ with hh | hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh),min_eq_left]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hh)]))
      (mul_pos hW hH).le
  · rw [abs_of_neg (sub_neg.mpr hh),min_eq_right]
    · congr 2
      ring
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_neg_of_pos_of_neg hP (sub_neg.mpr hh)]))
        (mul_pos hW hH).le

end GoldbachDot.HinzMitsuiPolar

end

section
namespace GoldbachDot.HinzMitsuiSectorFibers
open GoldenTypeI HinzVaughan HinzMitsuiAngle HinzMitsuiPolar

 

noncomputable def sliceTop (Y B : ℝ) : ℝ :=
  Real.sqrt (Y+(B/2)^2)-B/2

theorem sliceTop_nonneg {Y B : ℝ} (hY : 0≤Y) (_hB : 0≤B) : 0≤sliceTop Y B := by
  unfold sliceTop
  exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))

theorem norm_le_iff {Y B y : ℝ} (hY : 0≤Y) (hB : 0≤B) (hy : 0≤y) :
    (y+B)*y≤Y ↔ y≤sliceTop Y B := by
  rw [sliceTop,le_sub_iff_add_le,(Real.le_sqrt (by positivity) (by positivity))]
  constructor <;> intro h <;> nlinarith only [h]

theorem sliceTop_antitone {Y : ℝ} (hY : 0≤Y) : AntitoneOn (sliceTop Y) (Set.Ici 0) := by
  intro B hB C hC hBC
  apply (norm_le_iff hY hB (sliceTop_nonneg hY hC)).mp
  have he := (norm_le_iff hY hC (sliceTop_nonneg hY hC)).mpr
    (le_refl (sliceTop Y C))
  exact (mul_le_mul_of_nonneg_right (by linarith) (sliceTop_nonneg hY hC)).trans he

 

theorem fiber_iff {r s v Y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hv : 0<v) (hY : 0≤Y) {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    (rawAngle r s a ∈ Set.Ico 0 v ∧ σ r a*σ s a≤Y) ↔
    let B := (r-s)*(a.im:ℝ)
    let C := Real.exp (2*Real.log (r^2)*v)-1
    0≤B ∧ B/C<σ s a ∧ σ s a≤sliceTop Y B := by
  dsimp
  let B := (r-s)*(a.im:ℝ)
  let P := 2*Real.log (r^2)
  let C := Real.exp (P*v)-1
  have hD : 0<P := by
    dsimp [P]
    have := Real.log_pos (by nlinarith : 1<r^2)
    positivity
  have hC : 0<C := by
    have h := Real.exp_lt_exp.mpr (mul_pos hD hv : 0<P*v)
    rw [Real.exp_zero] at h
    linarith
  have he := ratio_exp hr ha
  change Real.exp (P*rawAngle r s a)=σ r a/σ s a at he
  have hd : σ r a = σ s a+B := by unfold σ B; ring
  have hlo : 0≤rawAngle r s a ↔ 0≤B := by
    calc
      _ ↔ 0≤P*rawAngle r s a := by simp [hD]
      _ ↔ Real.exp 0≤Real.exp (P*rawAngle r s a) := Real.exp_le_exp.symm
      _ ↔ _ := by rw [he,Real.exp_zero,le_div_iff₀ ha.2,one_mul,hd]; constructor <;> intro h <;> linarith
  have hup : rawAngle r s a<v ↔ B/C<σ s a := by
    rw [←mul_lt_mul_iff_right₀ hD,←Real.exp_lt_exp,he,div_lt_iff₀ ha.2,div_lt_iff₀ hC,hd]
    unfold C
    constructor <;> intro hh <;> nlinarith only [hh]
  change (rawAngle r s a ∈ Set.Ico 0 v ∧ _) ↔ 0≤B ∧ B/C<σ s a ∧ _
  rw [Set.mem_Ico,hlo,hup]
  constructor
  · rintro ⟨⟨hB,hlt⟩,hN⟩
    exact ⟨hB,hlt,(norm_le_iff hY hB ha.2.le).mp (by rwa [←hd])⟩
  · rintro ⟨hB,hlt,hU⟩
    exact ⟨⟨hB,hlt⟩,by rw [hd]; exact (norm_le_iff hY hB ha.2.le).mpr hU⟩

theorem sliceLength_antitone {Y C : ℝ} (hY : 0≤Y) (hC : 0<C) :
    AntitoneOn (fun B : ℝ=>max 0 (sliceTop Y B - B/C)) (Set.Ici 0) := by
  intro a ha b hb hab
  apply max_le_max le_rfl
  exact sub_le_sub (sliceTop_antitone hY ha hb hab) (div_le_div_of_nonneg_right hab hC.le)

end GoldbachDot.HinzMitsuiSectorFibers

end
