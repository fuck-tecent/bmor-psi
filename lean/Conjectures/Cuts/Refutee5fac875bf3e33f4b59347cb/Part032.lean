import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part031

section
open Finset
open scoped BigOperators Classical

variable {d C : ℕ} {δ x T : ℝ}

theorem sqMDecode_choice (ht : 1 ≤ T) (hc : 0 < C) (hC : (C:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ d) :
    ∃ k e L : ℕ, ∃ τ y : ℝ, SqMdRates C k e 48 L δ τ x y ∧
      d*τ = 20*T ∧ ((k:ℝ)+e+2)*T ≤ d/2 := by
  let k := ⌈50*T⌉₊
  let y := 20736*x
  let L := ⌈32*y⌉₊
  let e := ⌈4000*y⌉₊
  let τ := 20*T/d
  have ht' : 0 < T := by linarith
  have hx' : 0 < x := pos_of_mul_pos_right (ht'.trans_le hx) hδ.le
  have hd' : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd
  have hy : 0 < y := by unfold y; positivity
  have hxt : T ≤ x := by nlinarith
  have hk : 50*T ≤ (k:ℝ) := Nat.le_ceil _
  have hkut : (k:ℝ) < 50*T + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : (e:ℝ) < 4000*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : (L:ℝ) < 32*y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hτ : (d:ℝ)*τ = 20*T := by rw [show τ = _ from rfl, mul_div_cancel₀ _ hd'.ne']
  refine ⟨k,e,L,τ,y,⟨?_,?_,by norm_num, hx'.le,?_,Nat.le_ceil _,Nat.le_ceil _,?_,?_⟩,hτ,?_⟩
  · have : 0 < (k:ℝ) := by linarith
    exact_mod_cast this
  · exact (SqMdVote_exp k).trans ((Real.exp_le_exp.mpr
      (show -((k:ℝ)/50) ≤ -T by linarith)).trans (SqMdExp_inv hc hC))
  · unfold y
    norm_num
  · have hu : 1+8*δ*L ≤ 6000000*δ*x := by
      unfold y at hl
      linarith [mul_lt_mul_of_pos_left hl hδ]
    apply le_of_mul_le_mul_left _ hd'
    rw [show (d:ℝ) * (32*τ*(1+8*δ*L)) = 32*(d*τ)*(1+8*δ*L) by ring,hτ]
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hd hδ.le, show 0 ≤ T*δ*x by positivity]
  · exact (Real.exp_le_exp.mpr (show -(8*δ*x) ≤ -T by linarith)).trans (SqMdExp_inv hc hC)
  · unfold y at he
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_right_comm]
    refine le_trans ?_ hd
    rw [mul_right_comm (10^10:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) ht'.le

variable {k e : ℕ}
lemma sqMDecode_strong (hc : (C:ℝ) ≤ Real.exp T)
    (hd : ((k:ℝ)+e+2)*T ≤ d/2) :
    SqMdStructuredErr d C k e 48 ≤ Real.exp (-(d:ℝ)/2) := by
  have hs : (12:ℝ)/(48:ℕ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    refine le_trans ?_ (one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le)
    norm_num
  calc
    _ ≤ Real.exp T ^ (k+e+2) * Real.exp (-1) ^ d := by
      unfold SqMdStructuredErr
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith

end



section
open Finset
open scoped BigOperators Classical

variable {Ω A J : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] {δ T τ : ℝ} {ξ : Ω → ℤ} {b m L : ℕ}

lemma sqMDecode_cost (ht : 1 ≤ T) (hb : (b:ℝ) ≤ Real.exp T)
    (hj : (Fintype.card J:ℝ) ≤ Real.exp T) :
    (b:ℝ) * Fintype.card J ≤ Real.exp (2*T) := by
  rw [two_mul,Real.exp_add]
  gcongr

noncomputable def sqMDecodeThin (A : Type) [Fintype A] [DecidableEq A] (b m L : ℕ) :=
  (univ : Finset (A → Fin b)).filter fun h => m < SqMdWeight h ∧ SqMdWeight h ≤ L

lemma sqMDecode_thin (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : J → A → ℤ) (m : ℕ) (ht : 1 ≤ T) (hC : (b:ℝ) ≤ Real.exp T)
    (ha : (Fintype.card A:ℝ) ≤ Real.exp T) (hj : (Fintype.card J:ℝ) ≤ Real.exp T)
    (hτ : Fintype.card J * τ = 20*T) (hr : 32*τ*(1+8*δ*L) ≤ 8*δ) :
    SqAnProb (fun w => ∃ h ∈ sqMDecodeThin A b m L,
      sqMDefects (SqMdRows ξ X w) h ≤ m) ≤ Real.exp (-(7*T)) := by
  let d := Fintype.card J
  have hh : (d:ℝ) * (τ/2) = 10*T := by unfold d; linarith
  refine (SqAnProb_union _ _).trans (le_trans ?_
    (SqMdThinErr_small ht hC ha hh.ge))
  refine le_trans ?_ (SqMdWeight_sum A hb (Real.exp_pos _).le (sqMDecodeThin A b m L)
    (fun h hh => (Nat.zero_le _).trans_lt (mem_filter.mp hh).2.1))
  apply sum_le_sum
  intro h hw
  obtain ⟨hl,hu⟩ := (mem_filter.mp hw).2
  refine (sqMDefectProb hb hs X h (by linarith : 0 ≤ 2*T) (sqMDecode_cost ht hC hj) m).trans
    ((mul_le_mul_of_nonneg_left (SqMdKernel_prob_sparse hb hs 0 hu hr)
      (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, hτ, hh]
  have hw' : (m:ℝ)+1 ≤ SqMdWeight h := by exact_mod_cast hl
  linarith [mul_le_mul_of_nonneg_left hw' (by linarith : 0 ≤ T),
    show (0:ℝ) ≤ m*T from mul_nonneg (Nat.cast_nonneg _) (by linarith)]

end




section
open Finset
open scoped BigOperators Classical

variable {Ω A I W : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {δ T τ x y : ℝ} {ξ : Ω → ℤ} {b m L k e : ℕ}

lemma sqMDecode_dense (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : I → A → ℤ) (ht : 1 ≤ T) (hC : (b:ℝ) ≤ Real.exp T)
    (hj : (Fintype.card I:ℝ) ≤ Real.exp T)
    (hp : SqMdRates b k e 48 L δ τ x y)
    (hd : ((k:ℝ)+e+2)*T ≤ (Fintype.card I:ℝ)/2)
    (hm : 16*T*(m+4) ≤ Fintype.card I)
    {F : W → (I → Fin b) → A → Fin b}
    (hf : ∀ i, SqMdDominates (F i)) (C : Finset W)
    (hc : (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8)) :
    SqAnProb (fun w => ∃ i ∈ C, ∃ h ∈ SqMdStructured (F i) x y,
      sqMDefects (SqMdRows ξ X w) (F i h) ≤ m) ≤ Real.exp (-(7*T)) := by
  let d : ℝ := Fintype.card I
  let a := 2*T*m+1
  have hh (i : W) : SqAnProb (fun w => ∃ h ∈ SqMdStructured (F i) x y,
      sqMDefects (SqMdRows ξ X w) (F i h) ≤ m) ≤ Real.exp a * Real.exp (-d/2) := by
    have hr := SqMdStructured_count hb hp.sample hp.tail hp.growth hp.nonneg hp.radius
      hp.exceptions (hf i) hs (Nat.le_succ _) (0 : I → A → ℤ) hp.fourier
    refine (SqAnProb_union _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hr.trans (sqMDecode_strong hC hd)) (Real.exp_pos _).le))
    rw [mul_sum]
    exact sum_le_sum fun h _ => sqMDefectProb hb hs X (F i h) (by linarith : 0 ≤ 2*T)
      (sqMDecode_cost ht hC hj) m
  refine (SqAnProb_union _ _).trans ((sum_le_sum (fun i (_ : i ∈ C) => hh i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold a d
  linarith [show (0:ℝ) ≤ m*T from mul_nonneg (Nat.cast_nonneg _) (by linarith)]

def sqMDecodeBad (F : W → (I → Fin b) → A → Fin b) (C : Finset W) (x : ℝ) (m : ℕ)
    (R : I → A → ℤ) : Prop :=
  ∃ i ∈ C, ∃ h, m < SqMdWeight (F i h) ∧ SqMdOrbit (F i h) (SqMdRoot b) ≤ x ∧
    sqMDefects R (F i h) ≤ m

theorem sqMDecodeBad_prob (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : I → A → ℤ) (ht : 1 ≤ T) (hC : (b:ℝ) ≤ Real.exp T)
    (ha : (Fintype.card A:ℝ) ≤ Real.exp T) (hj : (Fintype.card I:ℝ) ≤ Real.exp T)
    (hδ : 0 < δ) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ Fintype.card I)
    (hm : 16*T*(m+4) ≤ Fintype.card I)
    {F : W → (I → Fin b) → A → Fin b}
    (hf : ∀ i, SqMdDominates (F i)) (C : Finset W)
    (hc : (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8)) :
    SqAnProb (fun w => sqMDecodeBad F C x m (SqMdRows ξ X w)) ≤ Real.exp (-(6*T)) := by
  obtain ⟨k,e,L,τ,y,hp,hτ,hde⟩ := sqMDecode_choice ht hb hC hδ hs.2.1 hx hd
  let P (w : I → A → Ω) := ∃ h ∈ sqMDecodeThin A b m L, sqMDefects (SqMdRows ξ X w) h ≤ m
  let Q (w : I → A → Ω) := ∃ i ∈ C, ∃ h ∈ SqMdStructured (F i) x y,
    sqMDefects (SqMdRows ξ X w) (F i h) ≤ m
  have he (w : I → A → Ω) (h : sqMDecodeBad F C x m (SqMdRows ξ X w)) : P w ∨ Q w := by
    obtain ⟨i,hi,u,hw,hh,hu⟩ := h
    by_cases hL : SqMdWeight (F i u) ≤ L
    · exact Or.inl ⟨F i u,mem_filter.mpr ⟨mem_univ _,hw,hL⟩,hu⟩
    have hL' : (L:ℝ) < SqMdWeight (F i u) := by exact_mod_cast lt_of_not_ge hL
    exact Or.inr ⟨i,hi,u,mem_filter.mpr ⟨mem_univ _,by linarith [hp.weight],hh⟩,hu⟩
  have hg : SqAnProb (fun w => P w ∨ Q w) ≤ SqAnProb P + SqAnProb Q := by
    unfold SqAnProb
    rw [← expect_add_distrib]
    exact expect_le_expect fun _ _ => SqAnInd_or _ _
  refine (SqAnProb_mono he).trans (hg.trans ((add_le_add
    (sqMDecode_thin hb hs X m ht hC ha hj hτ hp.sparse)
    (sqMDecode_dense hb hs X ht hC hj hp hde hm hf C hc)).trans ?_))
  rw [← two_mul,show -(6*T) = T + -(7*T) by ring]
  exact SqMdExp_double ht _
end



section
open Finset Matrix
open scoped BigOperators Classical

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] {b : ℕ} {x L : ℝ}

noncomputable def sqMResidueLin (R : I → A → ℤ) : (A → ℝ) →ₗ[ℝ] (I → ℝ) :=
  Matrix.toLin' (Matrix.of fun i j => (R i j : ℝ))

lemma sqMResidueLin_apply (R : I → A → ℤ) (z : A → ℤ) (i : I) :
    sqMResidueLin R (fun j => (z j:ℝ)) i = ((R i ⬝ᵥ z : ℤ):ℝ) := by
  simp [sqMResidueLin, Matrix.mulVec, dotProduct]

lemma sqMResidue_support (hb : 0 < b) (hL : L < b)
    {h : A → Fin b} {z : A → ℤ}
    (hl : ∀ i, |(z i:ℝ)| ≤ L)
    (he : ∀ i, SqMdGrid (h i) = z i • SqMdRoot b) :
    (SqMxSupport (fun i => (z i:ℝ))).card ≤ SqMdWeight h := by
  apply card_le_card
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun hv => SqMxSupportMem.mp hi ?_⟩
  have hn := he i
  rw [SqMdGrid,hv,zero_smul] at hn
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hn.symm
  rw [SqMdRoot_order hb] at hd
  have hlt : |z i| < (b:ℤ) := by exact_mod_cast (hl i).trans_lt hL
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    rw [← Int.natCast_natAbs] at hlt
    exact_mod_cast hlt)
  simp [hz]

lemma sqMResidue_energy (hb : 0 < b) (hx : Fintype.card A * (L/b)^2 ≤ x)
    {h : A → Fin b} {z : A → ℤ} (hl : ∀ i, |(z i:ℝ)| ≤ L)
    (he : ∀ i, SqMdGrid (h i) = z i • SqMdRoot b) :
    SqMdOrbit h (SqMdRoot b) ≤ x := by
  have hr : ‖SqMdRoot b‖ ≤ 1/(b:ℝ) := by
    change ‖SqMxMod (1/(b:ℝ))‖ ≤ _
    simpa only [abs_of_nonneg (by positivity : 0 ≤ 1/(b:ℝ))] using SqMxModNorm (1/b)
  change (∑ i, ‖SqMdGrid (h i)‖^2) ≤ x
  refine le_trans (b := ∑ _i : A, (L/b)^2) (sum_le_sum fun i _ => ?_) (by simpa using hx)
  rw [he]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_zsmul_le _ _).trans ?_) _
  rw [Int.norm_eq_abs, div_eq_mul_one_div]
  exact mul_le_mul (hl i) hr (norm_nonneg _) ((abs_nonneg _).trans (hl i))

lemma sqMResidue_defects (hb : 0 < b) (R : I → A → ℤ)
    {h : A → Fin b} {z : A → ℤ}
    (he : ∀ i, SqMdGrid (h i) = z i • SqMdRoot b) :
    sqMDefects R h ≤ (SqMxSupport (sqMResidueLin R (fun i => (z i:ℝ)))).card := by
  rw [sqMDefects,SqAnSum_ind]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  apply SqMxSupportMem.mpr
  rw [sqMResidueLin_apply]
  intro hz
  have hz' : R j ⬝ᵥ z = 0 := by exact_mod_cast hz
  have hr : ∀ _i : Unit, (b:ℤ) ∣ R j ⬝ᵥ z := fun _ => hz' ▸ dvd_zero _
  exact (mem_filter.mp hj).2
    (SqMdKernel_lift (R:=fun _ : Unit => R j) hb (SqMdRoot_kill hb) hr he ())
end




section
open Finset
open scoped BigOperators Classical

variable {Ω B I : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {δ T x L U : ℝ} {ξ : Ω → ℤ} {b m : ℕ}

noncomputable def sqMDecodeFamily (I : Type) (a : Fin b) (c : B → ℝ)
    (h : I → Fin b) : B ⊕ I → Fin b :=
  Sum.elim (fun i => SqMdResidueCode a ⌊c i⌋) h

lemma sqMDecode_of_clean (hb : 0 < b) (hL : L < b) (hU : U ≤ m)
    (hx : Fintype.card (B ⊕ I) * (L/b)^2 ≤ x) {a : Fin b} (ha : SqMdGrid a = SqMdRoot b)
    {C : Finset (B → ℝ)} {R : I → B ⊕ I → ℤ}
    (hd : ¬sqMDecodeBad (sqMDecodeFamily I a) C x m R) :
    SqMxDecode (sqMResidueLin R) Sum.inl C L U m := by
  intro v hv hl hc hu
  choose z hz using hv
  let h (i : I) := SqMdResidueCode a (z (.inr i))
  let w := sqMDecodeFamily I a (v ∘ Sum.inl) h
  have he (i : B ⊕ I) : SqMdGrid (w i) = z i • SqMdRoot b := by
    cases i with
    | inl i =>
      change SqMdGrid (SqMdResidueCode a ⌊v (.inl i)⌋) = _
      rw [hz,Int.floor_intCast,SqMdResidueCode_eq,ha]
    | inr i =>
      change SqMdGrid (SqMdResidueCode a (z (.inr i))) = _
      rw [SqMdResidueCode_eq,ha]
  have hl' (i) : |(z i:ℝ)| ≤ L := by rw [← hz]; exact hl i
  have hf : v = fun j => (z j:ℝ) := funext hz
  rw [hf] at hu ⊢
  refine (sqMResidue_support hb hL hl' he).trans ?_
  by_contra! hgt
  exact hd ⟨_,hc,h,hgt,sqMResidue_energy hb hx hl' he,
    (sqMResidue_defects hb R he).trans (hu.trans hU)⟩

theorem sqMDecode_prob (hb : 0 < b) (hs : SqMdSparse ξ δ)
    (X : I → B ⊕ I → ℤ) (ht : 1 ≤ T) (hC : (b:ℝ) ≤ Real.exp T)
    (ha : (Fintype.card B:ℝ) + Fintype.card I ≤ Real.exp T)
    (hδ : 0 < δ) (hx : T ≤ δ*x) (hd : 10^10*T*x ≤ Fintype.card I)
    (hm : 16*T*(m+4) ≤ Fintype.card I)
    (hL : L < b) (hU : U ≤ m)
    (hE : ((Fintype.card B:ℝ) + Fintype.card I) * (L/b)^2 ≤ x)
    (C : Finset (B → ℝ)) (hc : (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8)) :
    SqAnProb (fun w => ¬SqMxDecode (sqMResidueLin (SqMdRows ξ X w))
      Sum.inl C L U m) ≤ Real.exp (-(6*T)) := by
  obtain ⟨a,ha'⟩ := SqMdGrid_exists hb (SqMdRoot_kill hb)
  have hf (c : B → ℝ) : SqMdDominates (sqMDecodeFamily I a c) := SqMdDominates_left _
  have hi : (Fintype.card I:ℝ) ≤ Real.exp T := le_trans (le_add_of_nonneg_left
    (Nat.cast_nonneg _)) ha
  have hsum : (Fintype.card (B ⊕ I):ℝ) = Fintype.card B + (Fintype.card I:ℝ) := by
    rw [Fintype.card_sum,Nat.cast_add]
  rw [← hsum] at hE ha
  refine le_trans (SqAnProb_mono ?_) (sqMDecodeBad_prob hb hs X ht hC ha hi hδ hx hd hm hf C hc)
  intro w hw
  by_contra h
  exact hw (sqMDecode_of_clean hb hL hU hE ha' h)
end


section
open Filter Finset
open scoped BigOperators Classical

lemma sqMDecodeHeight {a n : ℕ} {L x : ℝ} (hn : 1 < n) (ha : a ≤ n)
    (hl : 0 ≤ L) (hl' : L ≤ n) (hx : 1 ≤ x) :
    L < ((n*n:ℕ):ℝ) ∧ (a:ℝ) * (L / ((n*n:ℕ):ℝ))^2 ≤ x := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul]
  refine ⟨hl'.trans_lt (by nlinarith),le_trans ?_ hx⟩
  have he : L / ((n:ℝ)*n) ≤ 1/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right hl' (by positivity)
  have he' : (a:ℝ) ≤ n := by exact_mod_cast ha
  refine (mul_le_mul he' (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity) (by positivity)).trans ?_
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)]
  nlinarith

lemma sqMDecode_price {t K : ℕ} (ht : 1000 ≤ t) (hT : 1 ≤ SqMdT t)
    (he : (t:ℝ)^(K+1) ≤ Real.exp (SqMdT t)) :
    Real.exp (-(6*SqMdT t)) ≤ 1/(1000*(t:ℝ)^K) := by
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity)
    (le_trans ?_ (he.trans (Real.exp_le_exp.mpr (by linarith))))
  rw [pow_succ,mul_comm]
  gcongr
  exact_mod_cast ht

def sqMDecodeAt (t K : ℕ) (α : ℝ) : Prop :=
  ∀ (I B Ω : Type) [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype Ω] [Nonempty Ω] (ξ : Ω → ℤ) (δ : ℝ), SqMdSparse ξ δ →
    Fintype.card B ≤ Fintype.card I → Fintype.card I ≤ t^K →
    (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ) →
    ∀ (X : I → B ⊕ I → ℤ) (C : Finset (B → ℝ)) (L U : ℝ) (m : ℕ),
      (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8) → 0 ≤ L → L ≤ (t:ℝ)^K → U ≤ m →
      (m+4)*(t:ℝ)^(α/10) ≤ Fintype.card I →
      SqAnProb (fun w => ¬SqMxDecode (sqMResidueLin (SqMdRows ξ X w))
        Sum.inl C L U m) ≤ 1/(1000*(t:ℝ)^K)

theorem sqMDecodeEventually {α : ℝ} (hα : 0 < α) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, sqMDecodeAt t K α := by
  filter_upwards [SqMdLog_eventually 1, SqMdMatrix_scale hα, SqMdExp_poly (K+1),
    SqMdExp_poly ((K+1)*2), SqMdPolylog (show 0 < α/10 by linarith) 16 5,
    eventually_ge_atTop (1000:ℕ)] with t h1 hg he he' h2 ht
  intro I B Ω _ _ _ _ _ _ ξ δ hξ hi hd hΔ X C L U m hc hL hl hu hm
  let n := t^(K+1)
  have hn : 1 < n := one_lt_pow₀ (by omega) (by omega)
  have ht' : 0 < t := by omega
  have hδ : 0 < δ := pos_of_mul_pos_right
    (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hΔ) (by norm_num)) (Nat.cast_nonneg _)
  have hT : 1 ≤ SqMdT t := one_le_pow₀ h1
  have ha : Fintype.card B + Fintype.card I ≤ n := by
    unfold n
    rw [pow_succ]
    exact le_trans (show _ ≤ t^K * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
  have hl' : L ≤ (n:ℝ) := hl.trans (by exact_mod_cast
    (Nat.pow_le_pow_right ht' (Nat.le_succ K)))
  have hx : 1 ≤ SqMdT t/δ := (le_div_iff₀ hδ).mpr (by linarith [hξ.2.1])
  have ⟨hb,hE⟩ := sqMDecodeHeight hn ha hL hl' hx
  rw [Nat.cast_add] at hE
  refine (sqMDecode_prob (by positivity : 0 < n*n) hξ X hT ?_ ?_ hδ
    (mul_div_cancel₀ _ hδ.ne').ge (hg _ _ hδ hΔ) ?_ hb hu hE C hc).trans
      (sqMDecode_price ht hT he)
  · rw [Nat.cast_mul,← pow_two,← Nat.cast_pow]
    unfold n
    rw [←pow_mul,Nat.cast_pow]
    exact he'
  · rw [← Nat.cast_add]
    refine (Nat.cast_le.mpr ha).trans ?_
    unfold n
    rw [Nat.cast_pow]
    exact he
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hm
end




section
open Filter Finset
open scoped BigOperators Classical

variable {Ω B I : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype B] [DecidableEq B] [Fintype I] [Nonempty I] [DecidableEq I]
  {α δ L U D : ℝ} {t K N m : ℕ} {ξ : Ω → ℤ}

lemma sqMGoodRows {P A B' C : Ω → Prop} {u : ℝ} (hu : 0 < u)
    (hp : 1/(40*u) ≤ SqAnProb P) (ha : SqAnProb (fun w => ¬ A w) ≤ 1/(1000*u))
    (hb : SqAnProb (fun w => ¬ B' w) ≤ 1/(1000*u))
    (hc : SqAnProb (fun w => ¬ C w) ≤ 1/(1000*u)) :
    ∃ w, P w ∧ A w ∧ B' w ∧ C w := by
  by_contra! h
  have he : SqAnProb P ≤ SqAnProb (fun w => ¬ A w) +
      (SqAnProb (fun w => ¬ B' w) + SqAnProb (fun w => ¬ C w)) := by
    unfold SqAnProb
    rw [← expect_add_distrib,← expect_add_distrib]
    apply expect_le_expect
    intro w _
    have hh : P w → ¬ A w ∨ ¬ B' w ∨ ¬ C w := by
      intro hw
      by_cases hw₁ : A w
      · by_cases hw₂ : B' w
        · exact Or.inr (Or.inr (h w hw hw₁ hw₂))
        · exact Or.inr (Or.inl hw₂)
      · exact Or.inl hw₁
    exact (SqAnInd_mono hh).trans ((SqAnInd_or _ _).trans
      (add_le_add le_rfl (SqAnInd_or _ _)))
  have hi := hp.trans (he.trans (add_le_add ha (add_le_add hb hc)))
  field_simp at hi
  norm_num at hi

structure sqMRowsChosen (R : I → B ⊕ I → ℤ) (t K N : ℕ) (α δ : ℝ)
    (v : B → ℤ) (C : Finset (B → ℝ)) (L U : ℝ) (m : ℕ) : Prop where
  rough : SqTwRough (t^K) (SqMdRight R).det.natAbs
  sized : SqAnSized R (SqMdQ α t) N (Fintype.card I*δ) α K
  spread : ¬SqMdFails (SqMdBaseFamily I v) (t^K) (SqMdT t/δ) R
  decode : SqMxDecode (sqMResidueLin R) Sum.inl C L U m

theorem sqMRowsChoose (hα : 0 < α) (hr : sqMRoughAt t K α) (hw : SqAnBlockAt t K α)
    (ha : SqAnRowBudget t α D) (hmx : sqMDecodeAt t K α)
    (hg : 10^10*SqMdT t*(SqMdT t/δ) ≤ Fintype.card I)
    (he : (t:ℝ)^(K+1) ≤ Real.exp (SqMdT t)) (ht : 1000 ≤ t) (hT : 1 ≤ SqMdT t)
    (hξ : SqMdSparse ξ δ) (hi : Fintype.card B ≤ Fintype.card I)
    (hd : Fintype.card I ≤ t^K) (h₁ : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (h₂ : Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20)) (hN : (N:ℝ) ≤ D*Fintype.card I)
    (v : B → ℤ) (C : Finset (B → ℝ)) (hc : (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8))
    (hL : 0 ≤ L) (hl : L ≤ (t:ℝ)^K) (hu : U ≤ m)
    (hm : (m+4)*(t:ℝ)^(α/10) ≤ Fintype.card I) :
    ∃ R : I → B ⊕ I → ℤ, sqMRowsChosen R t K N α δ v C L U m := by
  have ht' : 0 < t := by omega
  have hδ : 0 < δ := pos_of_mul_pos_right
    (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (by norm_num)) (Nat.cast_nonneg _)
  let X := SqAnRowShift I B (Fintype.card I*δ)
  let R (w : I → B ⊕ I → Ω) := SqMdRows ξ X w
  have hp : 1/(40*(t:ℝ)^K) ≤ SqAnProb (fun w => SqTwRough (t^K) (SqMdRight (R w)).det.natAbs) := by
    rw [← Nat.cast_pow]
    exact sqMRoughRight (B:=B) hr hξ hd h₁ (by positivity) le_rfl (fun i j => X i (.inr j))
  have hk : t^K ≤ t^(K+1) := Nat.pow_le_pow_right ht' (Nat.le_succ K)
  have he' : ((t^K:ℕ):ℝ) ≤ Real.exp (SqMdT t) :=
    (Nat.cast_le.mpr hk).trans (by simpa using he)
  have he'' : (Fintype.card B:ℝ) + Fintype.card I ≤ Real.exp (SqMdT t) := by
    rw [← Nat.cast_add]
    refine le_trans (b := ((t^(K+1):ℕ):ℝ)) (Nat.cast_le.mpr ?_) (by simpa using he)
    rw [pow_succ]
    exact le_trans (show _ ≤ t^K * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
  have hb : SqAnProb (fun w => ¬¬SqMdFails (SqMdBaseFamily I v) (t^K) (SqMdT t/δ) (R w)) ≤
      1/(1000*(t:ℝ)^K) := by
    simp only [not_not]
    refine (SqMdBase_prob v hξ X hT (by positivity) he' hδ (mul_div_cancel₀ _ hδ.ne').ge
      hg he'').trans ?_
    rw [Real.exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by positivity)
      (le_trans ?_ (he.trans (Real.exp_le_exp.mpr (by linarith))))
    rw [pow_succ,mul_comm]
    gcongr
    exact_mod_cast ht
  obtain ⟨w,hr',ha',hb',hc'⟩ := sqMGoodRows (by positivity) hp
    (SqAnSized_probability hw ha hα rfl hξ hi hd h₁ h₂ hN) hb
    (hmx I B Ω ξ δ hξ hi hd h₁ X C L U m hc hL hl hu hm)
  exact ⟨R w,hr',ha',hb',hc'⟩

end




section
open Filter Finset
open scoped BigOperators Classical

noncomputable def sqMDegree (α : ℝ) (t : ℕ) := ⌈(t:ℝ)^(α/20)⌉₊
noncomputable def sqMDensity (α : ℝ) (t d : ℕ) := (sqMDegree α t:ℝ)/d

def sqMRowsAt (t K : ℕ) (α D : ℝ) : Prop :=
  ∀ (I B : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Fintype B] [DecidableEq B],
    Fintype.card B ≤ Fintype.card I → Fintype.card I ≤ t^K →
    4*(t:ℝ)^(α/20) ≤ Fintype.card I →
    ∀ (N : ℕ), (N:ℝ) ≤ D*Fintype.card I →
    ∀ (v : B → ℤ) (C : Finset (B → ℝ)) (L U : ℝ) (m : ℕ),
      (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8) → 0 ≤ L → L ≤ (t:ℝ)^K → U ≤ m →
      (m+4)*(t:ℝ)^(α/10) ≤ Fintype.card I →
      ∃ R : I → B ⊕ I → ℤ, sqMRowsChosen R t K N α (sqMDensity α t (Fintype.card I)) v C L U m

lemma sqMDegree_bounds {t d : ℕ} {α : ℝ} (hd : 0 < d) (hlarge : 1 ≤ (t:ℝ)^(α/20)) :
    (t:ℝ)^(α/20) ≤ d * sqMDensity α t d ∧ d * sqMDensity α t d ≤ 2*(t:ℝ)^(α/20) ∧
    0 < sqMDensity α t d := by
  have hn : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ : (t:ℝ)^(α/20) ≤ sqMDegree α t := Nat.le_ceil _
  have h₂ : (sqMDegree α t:ℝ) < (t:ℝ)^(α/20)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [sqMDensity,mul_div_cancel₀ _ hn.ne']
  exact ⟨h₁,by linarith,div_pos (by linarith) hn⟩

theorem sqMRowsEventually {α : ℝ} (hα : 0 < α) (K : ℕ) (D : ℝ) :
    ∀ᶠ t : ℕ in atTop, sqMRowsAt t K α D := by
  filter_upwards [sqMRoughEventually hα K, SqAnBlockEventually hα K,
    SqAnRowBudget_eventually hα D, sqMDecodeEventually hα K, SqMdMatrix_scale hα,
    SqMdExp_poly (K+1),eventually_ge_atTop (1000:ℕ),SqMdLog_eventually 1]
    with t hr hw ha hmx hg he ht h1
  intro I B _ _ _ _ _ hi hd hh N hN v C L U m hc hL hl hu hm
  let d := Fintype.card I
  have hd' : 0 < d := Fintype.card_pos
  obtain ⟨h₁,h₂,hδ⟩ := sqMDegree_bounds hd' (by linarith [ha.large] : 1 ≤ (t:ℝ)^(α/20))
  have hs : 2*sqMDegree α t ≤ d := by
    rw [sqMDensity,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)] at h₂
    exact_mod_cast (show 2*(sqMDegree α t:ℝ) ≤ d by unfold d at *; linarith)
  obtain ⟨S,_,hs'⟩ := Finset.exists_subset_card_eq
    (show sqMDegree α t ≤ (univ : Finset I).card by rw [card_univ]; unfold d at hs; omega)
  have hξ : SqMdSparse (SqMdSign S) (sqMDensity α t d) := by
    rw [sqMDensity,← hs']
    exact SqMdSparse_sign S (by rwa [hs'])
  have ht' : (t:ℝ)^(α/20) ≤ 2*(d * sqMDensity α t d) := by linarith [ha.large]
  exact sqMRowsChoose hα hr hw ha hmx (hg d _ hδ ht') he ht (one_le_pow₀ h1) hξ hi hd ht'
    h₂ hN v C hc hL hl hu hm

end





section
open Filter Finset
open scoped BigOperators Classical

section

variable {Ω B I : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype B] [DecidableEq B] [Fintype I] [Nonempty I] [DecidableEq I]
  {α δ L U D : ℝ} {t K N m : ℕ} {ξ : Ω → ℤ}

theorem SqTwSized_probability (hs : SqAnBlockAt t K α) (hc : SqAnRowBudget t α D)
    (hα : 0 < α) (hξ : SqMdSparse ξ δ)
    (hb : Fintype.card B ≤ Fintype.card I) (hi : Fintype.card I ≤ t^K)
    (h₁ : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (h₂ : Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20))
    (hd : (N:ℝ) ≤ D*Fintype.card I) :
    SqAnProb (fun w : I → B ⊕ I → Ω =>
      ¬ (SqAnSized (SqMdRows ξ (SqAnRowShift I B (Fintype.card I*δ)) w)
        (SqMdQ α t) N (Fintype.card I*δ) α K ∧
        SqTwStable (SqMdRows ξ (SqAnRowShift I B (Fintype.card I*δ)) w)
          ((SqMdQ α t:ℝ)^(1/12:ℝ)))) ≤ 1/(1000*(t:ℝ)^K) := by
  have he := SqAnRowBudget_erase hc hα rfl hd
  refine le_trans ?_ (hs I (B ⊕ I) Ω ξ δ hξ (by rw [Fintype.card_sum]; omega)
    hi h₁ h₂ _ he)
  apply SqAnProb_mono
  intro w hbad hg
  have hD : 1 ≤ Fintype.card I * δ := by linarith [hc.large]
  obtain ⟨hl,hu⟩ := SqAnFixedShift_cost hD
  have hbd := hg (SqAnRight I B) (SqAnFixedShift (Fintype.card I * δ))
  have hr := SqAnChosen_of_block hD hbd
  have hv := (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 10^10)).trans hc.length
  exact hbad ⟨⟨hr,SqAnOperator_mono hr.op hv⟩,
    SqTwStable_mono (SqTwStable_block hbd (by linarith) (by linarith)) (hu.trans hv)⟩

theorem SqTwRowsChoose (hα : 0 < α) (hr : sqMRoughAt t K α) (hw : SqAnBlockAt t K α)
    (ha : SqAnRowBudget t α D) (hmx : sqMDecodeAt t K α)
    (hg : 10^10*SqMdT t*(SqMdT t/δ) ≤ Fintype.card I)
    (he : (t:ℝ)^(K+1) ≤ Real.exp (SqMdT t)) (ht : 1000 ≤ t) (hT : 1 ≤ SqMdT t)
    (hξ : SqMdSparse ξ δ) (hi : Fintype.card B ≤ Fintype.card I)
    (hd : Fintype.card I ≤ t^K) (h₁ : (t:ℝ)^(α/20) ≤ 2*(Fintype.card I*δ))
    (h₂ : Fintype.card I*δ ≤ 2*(t:ℝ)^(α/20)) (hN : (N:ℝ) ≤ D*Fintype.card I)
    (v : B → ℤ) (C : Finset (B → ℝ)) (hc : (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8))
    (hL : 0 ≤ L) (hl : L ≤ (t:ℝ)^K) (hu : U ≤ m)
    (hm : (m+4)*(t:ℝ)^(α/10) ≤ Fintype.card I) :
    ∃ R : I → B ⊕ I → ℤ, sqMRowsChosen R t K N α δ v C L U m ∧
      SqTwStable R ((SqMdQ α t:ℝ)^(1/12:ℝ)) := by
  have ht' : 0 < t := by omega
  have hδ : 0 < δ := pos_of_mul_pos_right
    (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (by norm_num)) (Nat.cast_nonneg _)
  let X := SqAnRowShift I B (Fintype.card I*δ)
  let R (w : I → B ⊕ I → Ω) := SqMdRows ξ X w
  have hp : 1/(40*(t:ℝ)^K) ≤ SqAnProb (fun w => SqTwRough (t^K) (SqMdRight (R w)).det.natAbs) := by
    rw [← Nat.cast_pow]
    exact sqMRoughRight (B:=B) hr hξ hd h₁ (by positivity) le_rfl (fun i j => X i (.inr j))
  have hk : t^K ≤ t^(K+1) := Nat.pow_le_pow_right ht' (Nat.le_succ K)
  have he' : ((t^K:ℕ):ℝ) ≤ Real.exp (SqMdT t) :=
    (Nat.cast_le.mpr hk).trans (by simpa using he)
  have he'' : (Fintype.card B:ℝ) + Fintype.card I ≤ Real.exp (SqMdT t) := by
    rw [← Nat.cast_add]
    refine le_trans (b := ((t^(K+1):ℕ):ℝ)) (Nat.cast_le.mpr ?_) (by simpa using he)
    rw [pow_succ]
    exact le_trans (show _ ≤ t^K * 2 by omega) (Nat.mul_le_mul_left _ (by omega))
  have hb : SqAnProb (fun w => ¬¬SqMdFails (SqMdBaseFamily I v) (t^K) (SqMdT t/δ) (R w)) ≤
      1/(1000*(t:ℝ)^K) := by
    simp only [not_not]
    refine (SqMdBase_prob v hξ X hT (by positivity) he' hδ (mul_div_cancel₀ _ hδ.ne').ge
      hg he'').trans ?_
    rw [Real.exp_neg,← one_div]
    refine one_div_le_one_div_of_le (by positivity)
      (le_trans ?_ (he.trans (Real.exp_le_exp.mpr (by linarith))))
    rw [pow_succ,mul_comm]
    gcongr
    exact_mod_cast ht
  obtain ⟨w,hr',ha',hb',hc'⟩ := sqMGoodRows (by positivity) hp
    (SqTwSized_probability hw ha hα hξ hi hd h₁ h₂ hN) hb
    (hmx I B Ω ξ δ hξ hi hd h₁ X C L U m hc hL hl hu hm)
  exact ⟨R w,⟨hr',ha'.1,hb',hc'⟩,ha'.2⟩

end

def SqTwRowsAt (t K : ℕ) (α D : ℝ) : Prop :=
  ∀ (I B : Type) [Fintype I] [Nonempty I] [DecidableEq I] [Fintype B] [DecidableEq B],
    Fintype.card B ≤ Fintype.card I → Fintype.card I ≤ t^K →
    4*(t:ℝ)^(α/20) ≤ Fintype.card I →
    ∀ (N : ℕ), (N:ℝ) ≤ D*Fintype.card I →
    ∀ (v : B → ℤ) (C : Finset (B → ℝ)) (L U : ℝ) (m : ℕ),
      (C.card:ℝ) ≤ Real.exp (Fintype.card I / 8) → 0 ≤ L → L ≤ (t:ℝ)^K → U ≤ m →
      (m+4)*(t:ℝ)^(α/10) ≤ Fintype.card I →
      ∃ R : I → B ⊕ I → ℤ, sqMRowsChosen R t K N α (sqMDensity α t (Fintype.card I)) v C L U m ∧
        SqTwStable R ((SqMdQ α t:ℝ)^(1/12:ℝ))

theorem SqTwRowsEventually {α : ℝ} (hα : 0 < α) (K : ℕ) (D : ℝ) :
    ∀ᶠ t : ℕ in atTop, SqTwRowsAt t K α D := by
  filter_upwards [sqMRoughEventually hα K, SqAnBlockEventually hα K,
    SqAnRowBudget_eventually hα D, sqMDecodeEventually hα K, SqMdMatrix_scale hα,
    SqMdExp_poly (K+1),eventually_ge_atTop (1000:ℕ),SqMdLog_eventually 1]
    with t hr hw ha hmx hg he ht h1
  intro I B _ _ _ _ _ hi hd hh N hN v C L U m hc hL hl hu hm
  let d := Fintype.card I
  have hd' : 0 < d := Fintype.card_pos
  obtain ⟨h₁,h₂,hδ⟩ := sqMDegree_bounds hd' (by linarith [ha.large] : 1 ≤ (t:ℝ)^(α/20))
  have hs : 2*sqMDegree α t ≤ d := by
    rw [sqMDensity,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)] at h₂
    exact_mod_cast (show 2*(sqMDegree α t:ℝ) ≤ d by unfold d at *; linarith)
  obtain ⟨S,_,hs'⟩ := Finset.exists_subset_card_eq
    (show sqMDegree α t ≤ (univ : Finset I).card by rw [card_univ]; unfold d at hs; omega)
  have hξ : SqMdSparse (SqMdSign S) (sqMDensity α t d) := by
    rw [sqMDensity,← hs']
    exact SqMdSparse_sign S (by rwa [hs'])
  have ht' : (t:ℝ)^(α/20) ≤ 2*(d * sqMDensity α t d) := by linarith [ha.large]
  exact SqTwRowsChoose hα hr hw ha hmx (hg d _ hδ ht') he ht (one_le_pow₀ h1) hξ hi hd ht'
    h₂ hN v C hc hL hl hu hm

theorem SqTwRows_rightOK {t K b N : ℕ} {α δ L U : ℝ} {m : ℕ}
    {v : Fin b → ℤ} {C : Finset (Fin b → ℝ)} {R : SqTwHalf b}
    (h : sqMRowsChosen R t K N α δ v C L U m)
    (hs : SqTwStable R ((SqMdQ α t:ℝ)^(1/12:ℝ))) :
    SqTwRightOK (t^K) ((SqMdQ α t:ℝ)^(1/12:ℝ)) R :=
  ⟨h.sized.1.det, h.rough, hs⟩

end





section
open Matrix

def SqTwEEmb (b k : ℕ) : Fin b ⊕ Fin k ↪ SqTwAlphabet b k :=
  (SqTwLeft (Fin b ⊕ Fin k)).trans (SqTwRowEquiv (Fin b) (Fin b) (Fin k)).toEmbedding

section
variable {b k K N q : ℕ} {Y : SqTwLayer b k} {α a d : ℝ}

theorem SqTwEEmb_apply (i : Fin b ⊕ Fin k) : SqTwEEmb b k i = SqTwE i := rfl

theorem SqTwCombination_base (Y : SqTwLayer b k) (v : Fin b ⊕ Fin k → ℝ) :
    SqAnRowCombination (SqTwR Y.mat) v ∘ SqTwBaseEmbed =
      SqAnRowCombination Y.R (v ∘ Sum.inl) := by
  funext j
  change SqAnRowCombination (SqTwR Y.mat) v (.inl (.inl j)) = _
  simp [SqAnRowCombination, SqAnDot_apply, Fintype.sum_sum_type, SqTwLayer.mat, SqTwMatrix,
    SqTwMixed_Rbase, SqTwMixed_Rmix, SqTwPut_apply]

theorem SqTwCombination_mix (Y : SqTwLayer b k) (v : Fin b ⊕ Fin k → ℝ) :
    SqAnRowCombination (SqTwR Y.mat) v ∘ SqTwMixEmbed =
      SqAnRowCombination Y.S (v ∘ Sum.inr) := by
  funext j
  have he : SqTwMixEmbed (B := Fin b) (I := Fin b) j =
      Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr j := rfl
  rw [Function.comp_apply,he]
  cases j <;> simp [SqAnRowCombination, SqAnDot_apply, Fintype.sum_sum_type, SqTwLayer.mat,
    SqTwMatrix, SqTwMixed_Rbase, SqTwMixed_Rmix, SqTwPut_apply, SqMdLeft, SqMdRight]

theorem SqTwChosen (hr : SqAnChosen (SqAnRight (Fin b) (Fin b)) Y.R N a α K)
    (hs : SqAnChosen (SqAnRight (Fin k) (Fin k)) Y.S N d α K) :
    SqAnChosen (SqTwEEmb b k) (SqTwR Y.mat) N (max a d) α K := by
  refine ⟨?_,SqTwLayer_robust hr.robust hs.robust,?_,?_⟩
  · apply SqTwR_operator _ _ _ _ _
    · exact SqAnOperator_mono hr.op (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    rw [SqTwFromCols]
    exact SqAnOperator_mono hs.op (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · change ((SqTwR Y.mat).submatrix id SqTwE).det ≠ 0
    rw [SqTwLayer.mat, SqTwMatrix, SqTwMixed_minor, det_fromBlocks_zero₁₂]
    exact mul_ne_zero hr.det hs.det
  intro x hx v
  have ha := hr.limit (x ∘ SqTwBaseEmbed) (fun j => hx (.inl j)) (v ∘ Sum.inl)
  have hb := hs.limit (x ∘ SqTwMixEmbed) (fun j => hx (.inr j)) (v ∘ Sum.inr)
  rw [SqTwParts_sq, SqTwParts_sq (x + _), mul_add]
  rw [← SqTwCombination_base, show x ∘ SqTwBaseEmbed + SqAnRowCombination (SqTwR Y.mat) v ∘
    SqTwBaseEmbed = (x + SqAnRowCombination (SqTwR Y.mat) v) ∘ SqTwBaseEmbed by rfl] at ha
  rw [← SqTwCombination_mix, show x ∘ SqTwMixEmbed + SqAnRowCombination (SqTwR Y.mat) v ∘
    SqTwMixEmbed = (x + SqAnRowCombination (SqTwR Y.mat) v) ∘ SqTwMixEmbed by rfl] at hb
  exact add_le_add ha hb

theorem SqTwChosen_sized [Nonempty (Fin b)] [Nonempty (Fin k)]
    (hr : SqAnSized Y.R q N a α K) (hs : SqAnSized Y.S q N d α K) :
    SqAnChosen (SqTwEEmb b k) (SqTwR Y.mat) (SqTgErase q N) (max a d) α K ∧
      SqAnOperator (SqTwR Y.mat) ((q:ℝ)^(1/12:ℝ)) := by
  refine ⟨SqTwChosen hr.1 hs.1, ?_⟩
  apply SqTwR_operator _ _ _ _ _ hr.2
  rw [SqTwFromCols]
  exact hs.2

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {l L : ℕ}
    {P : SqTwProperty b k} {Z H F U x γ : ℝ}

theorem SqTwChosen_spread [Nonempty (Fin b)] (hp : ∀ i, (p i).Prime) (hl : ∀ i, p i ≤ L)
    (h : SqTwGood p l L Z H F U P Y)
    (hs : ¬SqMdFails (SqMdBaseFamily (Fin b) Y.v) L x Y.R)
    (hg : γ * Fintype.card (SqTwAlphabet b k) ≤ x) :
    SqMdSpread Y.val (SqTwProduct p ^ l) L γ := by
  have hr := h.pair.base
  have hm := h.pair.mix
  have ha := SqMdTower_spread h.base le_rfl hr.det hr.rough
    (SqTwProduct_coprime hp hl hr.rough l) hs Y.C (SqMdLeft Y.S) (SqMdRight Y.S)
    hm.det hm.rough (SqTwProduct_coprime hp hl hm.rough l) hg
  exact ha.2 Y.val h.full.kills h.full.primitive

theorem SqTwRealized_spread {J D t i : ℕ} {b k : ℕ → ℕ}
    {μ : ℕ → ℝ} {Q : SqTwExtra b k} {X : SqTwLayers b k}
    [Nonempty (Fin (b i))] (hl : D*t ≤ L)
    (h : SqTwRealized J D t L μ α Q X) (hi : i < J)
    (hs : ¬SqMdFails (SqMdBaseFamily (Fin (b i)) (X i).v) L x (X i).R)
    (hg : γ * Fintype.card (SqTwAlphabet (b i) (k i)) ≤ x) :
    SqMdSpread (X i).val (SqTwG α D t ^ (J-i)) L γ :=
  SqTwChosen_spread SqTwP_prime (fun i => (SqTwPrimes_mem.mp i.prop).1.1.trans hl)
    (h i hi).good hs hg

end
end





section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l D F m : ℕ} {Y : SqTwLayer b k}
    {S₀ I U S : Finset W} {H H' M : ℝ} {a : SqPrSizes}
variable [NeZero b] [NeZero k] {X : W → T.Draw (SqTwAlphabet b k) p.α j}

structure sqMLayerData (T : SqAnTower) (p : SqRdSetup) (G R C j : ℕ) (H H' : ℝ)
    (Y : SqTwLayer b k) : Prop where
  layer : j < T.J
  full : SqTwLocal Y.mat (sqMLayerMod T G j) (T.t^C) Y.val
  bound : SqTwBound Y.mat ((R:ℝ)^4) ((R:ℝ)^4)
  size : R^990 ≤ Fintype.card (SqTwAlphabet b k)
  upper : (Fintype.card (SqTwAlphabet b k):ℝ)*Real.log T.t ≤ H*T.t
  lower : (T.t:ℝ) ≤ H'*Fintype.card (SqTwAlphabet b k)*Real.log T.t
  base : ∃ a : ℝ, SqAnSized Y.R (SqTgQ p.α T.t) (Fintype.card (SqTwAlphabet b k)) a p.α C
  mix : ∃ a : ℝ, SqAnSized Y.S (SqTgQ p.α T.t) (Fintype.card (SqTwAlphabet b k)) a p.α C
  spread : ∃ γ : ℝ, SqMdSpread Y.val (sqMLayerMod T G j) (T.t^C) γ ∧
    SqMdReady (SqMdQ p.α T.t) (SqMdB p.α T.t) (T.t^C) γ
  code : sqMCodeReady T full.kills j (T.t^100) R (SqMdQ p.α T.t)

lemma sqMLayerData.dim (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) :
    Fintype.card (SqTwAlphabet b k) ≤ T.t := z.transfer.dim c.upper

lemma sqMLayerData.letters (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) :
    sqMCodeSize (SqTwAlphabet b k) R (SqMdQ p.α T.t) (SqMdB p.α T.t) := by
  obtain ⟨_,_,hr⟩ := c.spread
  exact z.size c.size hr

lemma sqMLayerData.robust (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) :
    SqAnRobust (SqTwR Y.mat)
      (SqTgErase (SqTgQ p.α T.t) (Fintype.card (SqTwAlphabet b k))) p.D := by
  obtain ⟨_,hr⟩ := c.base
  obtain ⟨_,hs⟩ := c.mix
  exact SqAnRobust_mono (SqTwChosen_sized (Y:=Y) hr hs).1.robust le_rfl z.deletion

noncomputable abbrev sqMLayerAt (p : SqRdSetup) (M : ℝ) (T : SqAnTower) (b k N : ℕ) :=
  SqRdAt p M T.t (Fintype.card (SqTwAlphabet b k)) N

abbrev sqMLayerBox (p : SqRdSetup) (T : SqAnTower) (M : ℝ) (m j : ℕ)
    (Y : SqTwLayer b k) (X : W → T.Draw (SqTwAlphabet b k) p.α j) :=
  SqTrTowerNoBox T p M (Fintype.card (SqTwAlphabet b k)) (Fintype.card W) m j (SqTwR Y.mat) X

lemma sqMLayerData.round (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) (hw : Fintype.card W = D*T.t^2)
    (hX : T.Round p M (1/200) (Fintype.card (SqTwAlphabet b k)) (Fintype.card W) c.layer X)
    (hI : p.β*T.t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*T.t) :
    ∃ (s : ℕ) (U S : Finset W),
      SqRdTowerList p (sqMLayerAt p M T b k (Fintype.card W)) T G j s (1/200)
        Y.val X I U S (SqTwR Y.mat) := by
  obtain ⟨_,hr⟩ := c.base
  obtain ⟨_,hs⟩ := c.mix
  have he := z.sampling.stage _ _ c.upper c.lower (z.count hw)
  exact SqRd_layer (A:=Y) z.step c.layer he hX c.full.kills hr hs
    z.deletion z.deletion I hI hI'

end



section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l D F m : ℕ} {Y : SqTwLayer b k}
    {S₀ I U S : Finset W} {H H' M : ℝ} {a : SqPrSizes}
variable [NeZero b] [NeZero k] {X : W → T.Draw (SqTwAlphabet b k) p.α j}

structure sqMLayerSample (T : SqAnTower) (p : SqRdSetup) (G R D F C m j : ℕ)
    (M : ℝ) (Y : SqTwLayer b k) (hj : j < T.J)
    (X : W → T.Draw (SqTwAlphabet b k) p.α j) : Prop where
  joint : T.Joint p M (1/200) D 10000 F (sqMLayerMod T G j) C hj Y.val
    (SqCgBasis (SqTwAlphabet b k)) X
  box : sqMLayerBox p T M m j Y X
  inj : Function.Injective (sqMPhysical T G j Y.val ∘ X)
  regular : sqMRegularLayer T j R (sqMCount T.t (2*p.a)) X

lemma sqMLayerData.select (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) (hw : Fintype.card W = D*T.t^2) :
    ∃ X : W → T.Draw (SqTwAlphabet b k) p.α j, sqMLayerSample T p G R D F C m j M Y c.layer X := by
  obtain ⟨γ,hv,hr⟩ := c.spread
  obtain ⟨hd,hB⟩ := (c.letters z).bound (z.code c.layer)
  have he : Module.finrank ℝ (SqTwAlphabet b k → ℝ) ≤ Fintype.card (SqTwAlphabet b k) :=
    (Module.finrank_pi ℝ).le
  have hh : SqAnProb (fun x : W → T.Draw (SqTwAlphabet b k) p.α j =>
      ¬sqMLayerBox p T M m j Y x) ≤ 1/8 :=
    z.transfer.bound c.upper c.lower (z.count hw) rfl rfl (c.robust z) j
  obtain ⟨x,hj,hbox,hinj,hreg⟩ := (z.code c.layer).sample z.step
    (SqCgBasis (SqTwAlphabet b k)) z.sampling (by exact_mod_cast z.factor : (1:ℝ) ≤ F)
    z.exponent z.budget z.root.count hv hr hd hB c.upper c.lower he (z.count hw) hh
  exact ⟨x,hj,hbox,hinj,hreg⟩

lemma sqMLayerSample.install (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) (hw : Fintype.card W = D*T.t^2)
    (hx : sqMLayerSample T p G R D F C m j M Y c.layer X)
    (hsize : (S₀.card:ℝ) = T.t ∨ (S₀.card:ℝ) = F*(T.t:ℝ))
    (hsel : SqAmSelection T G j (2*p.a) C Y.val (SqCgBasis (SqTwAlphabet b k)) X S₀ I)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G j Y.val ∘ X)))
    (htw : SqRdTowerList p (sqMLayerAt p M T b k (Fintype.card W)) T G j u (1/200)
        Y.val X I U S (SqTwR Y.mat)) :
    SqRdInstalled p (sqMLayerAt p M T b k (Fintype.card W)) T G j u R (2*p.a) l Y X U S := by
  obtain ⟨hd,hB⟩ := (c.letters z).bound (z.code c.layer)
  have hc := z.code c.layer
  have he := z.sampling.stage _ _ c.upper c.lower (z.count hw)
  have hpos : ∀ w ∈ S₀, 0 < (sqMPhysical T G j Y.val ∘ X) w :=
    fun w _ => sqMPhysical_pos z.step c.layer hc.two hc.relax hd hB Y.val (X w)
  have hz := SqTr_no_charge hsel.covers hx.inj.injOn hpos hadm htw.sub
  have hr := z.transfer.size c.upper (z.fraction hsize hsel htw)
  exact htw.transfer z.step he z.root.time (c.dim z) rfl c.full c.bound hz hx.box
    z.transfer.delta hr z.transfer.length z.transfer.amp le_rfl z.transfer.sized

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {W : Type} [Fintype W] [DecidableEq W] {T : SqAnTower} {p : SqRdSetup}
    {b k G j d R h C P u l D F m : ℕ} {Y : SqTwLayer b k}
    {S₀ I U S : Finset W} {H H' M : ℝ} {a : SqPrSizes}
variable [NeZero b] [NeZero k] {X : W → T.Draw (SqTwAlphabet b k) p.α j}

theorem sqMLayerSample.limit (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) (hw : Fintype.card W = D*T.t^2)
    (hx : sqMLayerSample T p G R D F C m j M Y c.layer X)
    (hsize : S₀.card = T.t ∨ S₀.card = F*T.t)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G j Y.val ∘ X))) :
    (S₀.card:ℝ) < (F:ℝ)*T.t ∧
    ∀ x, sqMDeeper T G j (SqMdQ p.α T.t) (SqMdB p.α T.t) Y.val x →
      ¬ SqAmAdmissible (insert x (S₀.image (sqMPhysical T G j Y.val ∘ X))) := by
  have he : Module.finrank ℝ (SqTwAlphabet b k → ℝ) ≤ Fintype.card (SqTwAlphabet b k) :=
    (Module.finrank_pi ℝ).le
  obtain ⟨I,hsel⟩ := SqAm_select_layer z.amplify c.layer G Y.val
    (SqCgBasis (SqTwAlphabet b k)) X c.upper he S₀ z.factor z.width hsize
  have hh : (S₀.card:ℝ) = T.t ∨ (S₀.card:ℝ) = (F:ℝ)*T.t := by exact_mod_cast hsize
  obtain ⟨hl,hu⟩ := SqAm_round_bounds z.vc hsel (by exact_mod_cast z.factor) hh
  obtain ⟨u,U,S,htw⟩ := c.round z hw hx.joint.1 hl hu
  have hi := hx.install c z hw hh hsel hadm htw
  have hs := z.sampling.stage _ _ c.upper c.lower (z.count hw)
  have he' := hs.main_scale (P:=R) ((c.dim z).trans_eq z.root.time)
  exact z.test c.layer c.full (c.letters z) c.code (congrArg (SqMdQ p.α) z.root.time)
    (congrArg (SqMdB p.α) z.root.time) hx.regular hx.joint.2 hw hh hsel hx.inj hadm he' htw hi

theorem sqMLayerData.valid (c : sqMLayerData T p G R C j H H' Y)
    (z : sqMPlan T p G R D F C m l H H' M) :
    ∃ x : Fin (D*T.t^2) → T.Draw (SqTwAlphabet b k) p.α j,
      sqMLayerValid T G F j (SqMdQ p.α T.t) (SqMdB p.α T.t) Y.val x := by
  obtain ⟨x,hx⟩ := c.select z (Fintype.card_fin _)
  refine ⟨x,hx.inj,?_,?_⟩
  · intro S hS ha
    have hh := (hx.limit c z (Fintype.card_fin _) (Or.inr hS) ha).1
    exact hh.ne (by exact_mod_cast hS)
  intro S hS ha
  exact (hx.limit c z (Fintype.card_fin _) (Or.inl hS) ha).2

end




section
open Matrix
section
variable {I ι : Type*} [DecidableEq I] [Fintype I] {n : ℕ} {p y : I → ℕ}

def SqTwChainAt (n : ℕ) (i : I) : Fin (n+1) ↪ Fin (n+1) × I :=
  ⟨fun j => (j,i),fun _ _ h => congrArg Prod.fst h⟩

noncomputable def SqTwCarryVec (p y : I → ℕ) (n : ℕ) (i : I) : Fin (n+1) × I → ℤ :=
  SqTwPush (SqTwChainAt n i) ((SqTwDigit n (y i) (p i)).adjugate 0)

theorem SqTwCarryVec_digit (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1)) (i : I) :
    SqTwCarryVec p y n i ᵥ* SqTwChains p y n = Pi.single (0,i) (p i:ℤ) := by
  let D := SqTwDigit n (y i) (p i)
  funext jk
  obtain ⟨j,k⟩ := jk
  rw [vecMul, SqTwCarryVec, SqTwPush_dot]
  by_cases hk : i = k
  · subst k
    change D.adjugate 0 ⬝ᵥ (fun l => SqTwChains p y n (l,i) (j,i)) = _
    have hs : (fun l => SqTwChains p y n (l,i) (j,i)) = (fun l => D l j) :=
      funext fun l => blockDiagonal_apply_eq _ _ _ _
    rw [hs]
    change (D.adjugate * D) 0 j = _
    rw [adjugate_mul, SqTwDigit_det _ _ _ (hy i) (hb i)]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm,mul_ite]
  change D.adjugate 0 ⬝ᵥ (fun l => SqTwChains p y n (l,i) (j,k)) = _
  rw [Pi.single_eq_of_ne (by simp [Ne.symm hk])]
  simp [SqTwChains, blockDiagonal_apply', hk]

omit [DecidableEq I] in
theorem SqTwCarryVec_carry (K : Matrix I ι ℤ) (p y : I → ℕ) (n : ℕ) (i : I) :
    SqTwCarryVec p y n i ᵥ* SqTwCarries n K = -K i := by
  funext j
  rw [vecMul, SqTwCarryVec, SqTwPush_dot]
  change (SqTwDigit n (y i) (p i)).adjugate 0 ⬝ᵥ
    (fun l => SqTwCarries n K (l,i) j) = _
  have he : (SqTwDigit n (y i) (p i)).adjugate 0 0 = 1 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero,SqTwDigit_minor]
  rw [dotProduct,Fintype.sum_eq_single 0]
  · simp [SqTwCarries,he]
  intro l hl
  simp [SqTwCarries,hl]

theorem SqTwCarryVec_row [Fintype ι] (A : Matrix ι ι ℤ) (K : Matrix I ι ℤ)
    (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1)) (i : I) :
    Sum.elim (-K i) (Pi.single (0,i) (p i:ℤ)) ∈
      SqTwRows (SqTwAdjoin A (SqTwCarries n K) (SqTwChains p y n)) := by
  refine SqTwRows_mem.mpr ⟨Sum.elim 0 (SqTwCarryVec p y n i), ?_⟩
  rw [SqTwAdjoin, vecMul_fromBlocks,Sum.elim_comp_inl,Sum.elim_comp_inr,
    zero_vecMul,zero_add,zero_vecMul,zero_add,SqTwCarryVec_carry,SqTwCarryVec_digit hy hb]

def SqTwLetter {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℤ) (i : J) :
    SqTwQuot A := Submodule.Quotient.mk (Pi.single i (1:ℤ))

theorem SqTwCarry_exact [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (f : I ↪ ι)
    (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1)) (i : I) :
    let D := SqTwAdjoin A (SqTwCarries n (SqTwSelect f)) (SqTwChains p y n)
    (p i:ℤ) • SqTwLetter D (.inr (0,i)) = SqTwLetter D (.inl (f i)) := by
  intro D
  rw [← sub_eq_zero, SqTwLetter, SqTwLetter, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
  have he : (p i:ℤ) • Pi.single (.inr (0,i)) (1:ℤ) - Pi.single (.inl (f i)) (1:ℤ) =
      Sum.elim (-(SqTwSelect f i)) (Pi.single (0,i) (p i:ℤ) : Fin (n+1) × I → ℤ) := by
    funext j
    cases j <;> simp [SqTwSelect, Pi.single_apply, mul_ite]
  rw [he]
  exact SqTwCarryVec_row A _ hy hb i

theorem SqTwCarry_bottom (hy : ∀ i, 0 < y i) (hb : ∀ i, p i < y i ^ (n+1)) (i : I) :
    (p i:ℤ) • SqTwLetter (SqTwChains p y n) (0,i) = 0 := by
  rw [SqTwLetter, ← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
  refine SqTwRows_mem.mpr ⟨_,(SqTwCarryVec_digit hy hb i).trans ?_⟩
  ext j
  simp [Pi.single_apply, mul_ite]

end
end





section
open Matrix Finset

def SqTwPart (U : Type*) [AddCommGroup U] (d : ℕ) : AddSubgroup U := {
  carrier := {x | d • x = 0}
  zero_mem' := smul_zero d, add_mem' := fun {x y} hx hy => (smul_add d x y).trans (by rw [show d • x = 0 from hx,
    show d • y = 0 from hy, add_zero])
  neg_mem' := fun {x} hx => (smul_neg d x).trans (by rw [show d • x = 0 from hx,neg_zero]) }

section
variable {U : Type*} [AddCommGroup U] {d : ℕ}

theorem SqTwPart_bijective (f : U →+ ZMod d) (hf : Function.Surjective f)
    (hc : Nat.Coprime d (Nat.card f.ker)) :
    Function.Bijective (f.comp (SqTwPart U d).subtype) := by
  constructor
  · intro x y he
    have hz : (x:U) - y ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact he
    have hx : d • (x:U) = 0 := x.prop
    have hy : d • (y:U) = 0 := y.prop
    have hh : Nat.card f.ker • (⟨_,hz⟩ : f.ker) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact SqTwCoprime_annihilators hc (by rw [smul_sub,hx,hy,sub_zero]) (congrArg Subtype.val hh)
  intro z
  obtain ⟨r, hr⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
  obtain ⟨x, hx⟩ := hf (↑r⁻¹ * z)
  have hz : d • x ∈ f.ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hh : Nat.card f.ker • (⟨_,hz⟩ : f.ker) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
  have hm : d • Nat.card f.ker • x = 0 := by
    rw [smul_comm]
    exact congrArg Subtype.val hh
  refine ⟨⟨_,hm⟩, ?_⟩
  change f (Nat.card f.ker • x) = z
  rw [map_nsmul, nsmul_eq_mul, ← hr, hx, ← mul_assoc, Units.mul_inv, one_mul]

noncomputable def SqTwPartIso (f : U →+ ZMod d) (hf : Function.Surjective f)
    (hc : Nat.Coprime d (Nat.card f.ker)) :
    SqTwPart U d ≃+ ZMod d :=
  AddEquiv.ofBijective _ (SqTwPart_bijective f hf hc)

theorem SqTwPartIso_apply (f : U →+ ZMod d) (hf : Function.Surjective f)
    (hc : Nat.Coprime d (Nat.card f.ker)) (x : SqTwPart U d) :
    SqTwPartIso f hf hc x = f x := rfl

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    {u : ι → ℤ} {m L d r : ℕ}

theorem SqTwLocal_divisor (h : SqTwLocal A m L u) (hd : d ∣ m) :
    SqTwKills A d u ∧ SqTwPrimitive d u := by
  refine ⟨fun i => (Int.natCast_dvd_natCast.mpr hd).trans (h.kills i), ?_⟩
  exact fun q hq hqd => h.primitive q hq (hqd.trans hd)

theorem SqTwLocal_primary (h : SqTwLocal A m L u)
    (he : m = d*r) (hc : Nat.Coprime d r)
    (hr : Nat.Coprime d (Nat.card (SqTwProjection h.kills).ker)) :
    ∃ f : SqTwPart (SqTwQuot A) d ≃+ ZMod d, ∀ x, f x =
      SqTwProjection (SqTwLocal_divisor h (show d ∣ m by rw [he]; exact dvd_mul_right _ _)).1 x := by
  have hd : d ∣ m := by rw [he]; exact dvd_mul_right _ _
  obtain ⟨hk,hp⟩ := SqTwLocal_divisor h hd
  have hd' := Nat.pos_of_dvd_of_pos hd h.pos
  have hs := SqTwProjection_surjective hk hd' hp
  have hs' := SqTwProjection_surjective h.kills h.pos h.primitive
  have ha := SqTwKernel_card_zmod _ hs
  rw [← SqTwKernel_card_zmod _ hs'] at ha
  conv_rhs at ha => rhs; rw [he]
  have hb : Nat.card (SqTwProjection hk).ker = r * Nat.card (SqTwProjection h.kills).ker :=
    Nat.eq_of_mul_eq_mul_right hd' (ha.trans (by ac_rfl))
  exact ⟨SqTwPartIso _ hs (by rw [hb]; exact hc.mul_right hr),fun _ => rfl⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {l : ℕ}

omit [DecidableEq I] in
theorem SqTwCyclic_full (hp : ∀ i, (p i).Prime) (hl : ∀ i, p i ≤ L)
    (h : SqTwLocal A (SqTwProduct p ^ l) L u) :
    ∃ f : SqTwPart (SqTwQuot A) (SqTwProduct p ^ l) ≃+ ZMod (SqTwProduct p ^ l),
      ∀ x, f x = SqTwProjection h.kills x := by
  have hc := SqTwProduct_coprime hp hl (SqTwLocal_kernel h) l
  exact ⟨SqTwPartIso _ (SqTwProjection_surjective _ h.pos h.primitive) hc,fun _ => rfl⟩

theorem SqTwCyclic_prime (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hl : ∀ i, p i ≤ L) (h : SqTwLocal A (SqTwProduct p ^ l) L u) (i : I) :
    ∃ f : SqTwPart (SqTwQuot A) (p i ^ l) ≃+ ZMod (p i ^ l), ∀ x, f x =
      SqTwProjection (SqTwLocal_divisor h
        (pow_dvd_pow_of_dvd (show p i ∣ SqTwProduct p from dvd_prod_of_mem p (mem_univ i)) l)).1 x := by
  have he : SqTwProduct p ^ l = p i ^ l * SqTwOther p i ^ l := by
    rw [← mul_pow,SqTwOther_mul]
  exact SqTwLocal_primary h he ((SqTwOther_coprime hp hi i l).pow_left l)
    ((SqTwLocal_kernel h (p i) (hp i).pos (hl i)).pow_left l)

end
end





section
open Matrix

def SqTwInflate (m n c : ℕ) (hn : n = c*m) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨c • Int.castAddHom (ZMod n),by
    simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, Int.cast_natCast, nsmul_eq_mul,
      ← Nat.cast_mul, ← hn, ZMod.natCast_self]⟩

section
variable {m n d c : ℕ}

theorem SqTwInflate_int (hn : n = c*m) (z : ℤ) :
    SqTwInflate m n c hn (z : ZMod m) = (((c:ℤ)*z : ℤ) : ZMod n) := by
  simp [SqTwInflate,ZMod.lift_coe,nsmul_eq_mul]

theorem SqTwInflate_injective (hn : n = c*m) (hc : 0 < c) :
    Function.Injective (SqTwInflate m n c hn) := by
  intro x y he
  rw [← sub_eq_zero, ← map_sub] at he
  rw [← sub_eq_zero]
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective (x-y)
  rw [← hz, SqTwInflate_int, ZMod.intCast_zmod_eq_zero_iff_dvd, hn,
    Nat.cast_mul, mul_dvd_mul_iff_left (by positivity : (c:ℤ) ≠ 0)] at he
  rwa [← hz, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem SqTwInflate_mul {r : ℕ} (hn : n = c*m) (hr : r = d*n)
    (hs : r = d*c*m) (x : ZMod m) :
    SqTwInflate n r d hr (SqTwInflate m n c hn x) = SqTwInflate m r (d*c) hs x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [SqTwInflate_int,SqTwInflate_int,SqTwInflate_int,Nat.cast_mul,mul_assoc]

variable {ι J : Type*} [Fintype ι] [Fintype J] {A : Matrix ι ι ℤ} {u : ι → ℤ}
    {D : Matrix J J ℤ} {v : J → ℤ} {e : ι ↪ J}

theorem SqTwProjection_commute (h : SqTwExtension c A u D v e) (ha : SqTwKills A m u)
    (hd : SqTwKills D n v) (hn : n = c*m) (x : SqTwQuot A) :
    SqTwProjection hd (SqTwExtensionMap h x) =
      SqTwInflate m n c hn (SqTwProjection ha x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective (SqTwRows A) x
  rw [SqTwExtensionMap_mk, SqTwProjection_apply, SqTwProjection_apply,
    SqTwEval_apply, SqTwEval_apply, SqTwInflate_int, SqTwExtension_dot h]

theorem SqTwProjection_kernel_iff (h : SqTwExtension c A u D v e) (ha : SqTwKills A m u)
    (hd : SqTwKills D n v) (hn : n = c*m) (hc : 0 < c) (x : SqTwQuot A) :
    SqTwExtensionMap h x ∈ (SqTwProjection hd).ker ↔ x ∈ (SqTwProjection ha).ker := by
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,SqTwProjection_commute h ha hd hn]
  exact map_eq_zero_iff _ (SqTwInflate_injective hn hc)

end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {J L : ℕ}
    {b k : ℕ → ℕ} {H : ℝ} {Z F U : ℕ → ℝ} {P : SqTwExtra b k} {X : SqTwLayers b k}

theorem SqTwPower_link (G : ℕ) {i j J : ℕ} (hi : i ≤ j) (hj : j ≤ J) :
    G^(J-i) = G^(j-i)*G^(J-j) := by
  rw [← pow_add,show j-i+(J-j) = J-i by omega]



theorem SqTwTower_compatible (h : SqTwTower p J L H Z F U P X)
    {i j : ℕ} (hi : i ≤ j) (hj : j < J) :
    ∃ (e : SqTwAlphabet (b j) (k j) ↪ SqTwAlphabet (b i) (k i))
      (s : SqTwExtension (SqTwProduct p ^ (j-i)) (X j).mat (X j).val (X i).mat (X i).val e),
      Function.Injective (SqTwExtensionMap s) ∧
        ∀ x, SqTwProjection (h i (hi.trans_lt hj)).good.full.kills (SqTwExtensionMap s x) =
          SqTwInflate _ _ _ (SqTwPower_link (SqTwProduct p) hi hj.le)
            (SqTwProjection (h j hj).good.full.kills x) := by
  obtain ⟨e,he⟩ := SqTwTower_nested h hi hj
  exact ⟨e,he,SqTwExtensionMap_injective he,SqTwProjection_commute he _ _ _⟩

end
end





section
open Matrix

section
variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {A : Matrix ι ι ℤ} {D : Matrix J J ℤ} {u : ι → ℤ} {v : J → ℤ}
    {e : ι ↪ J} {c m : ℕ}

theorem SqTwProjection_letter (h : SqTwKills A m u) (i : ι) :
    SqTwProjection h (SqTwLetter A i) = (u i:ZMod m) := by
  rw [SqTwLetter,SqTwProjection_apply,SqTwEval_apply,single_dotProduct,one_mul]

theorem SqTwExtension_letter (h : SqTwExtension c A u D v e) (i : ι) :
    SqTwExtensionMap h (SqTwLetter A i) = SqTwLetter D (e i) := by
  rw [SqTwLetter,SqTwExtensionMap_mk,SqTwPush_single]
  rfl

theorem SqTwHead_order {p a l : ℕ} (hm : m = (p*a)^l) (ha : 0 < a)
    (h : SqTwKills A m u) {i : ι} (hi : u i = ((a^l:ℕ):ℤ)) :
    addOrderOf (SqTwProjection h (SqTwLetter A i)) = p^l := by
  rw [SqTwProjection_letter,hi,Int.cast_natCast]
  have he (n : ℕ) : addOrderOf ((a^l:ℕ):ZMod m) ∣ n ↔ p^l ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul,← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff,hm,mul_pow,Nat.mul_dvd_mul_iff_right (pow_pos ha _)]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {l L b k : ℕ}
    {H Z F U : ℝ} {P : SqTwProperty b k} {X : SqTwLayer b k}

theorem SqTwGood_head (hp : ∀ i, (p i).Prime) (h : SqTwGood p l L Z H F U P X) :
    ∃ f : I ↪ SqTwAlphabet b k, ∀ i,
      X.val (f i) = ((SqTwOther p i ^ l : ℕ):ℤ) ∧
      addOrderOf (SqTwProjection h.full.kills (SqTwLetter X.mat (f i))) = p i ^ l := by
  obtain ⟨f,hf⟩ := SqTwGood_first h
  refine ⟨f,fun i => ⟨hf i,?_⟩⟩
  have ha : 0 < SqTwOther p i := Finset.prod_pos fun j _ => (hp j).pos
  exact SqTwHead_order (by rw [SqTwOther_mul]) ha h.full.kills (hf i)



theorem SqTwPrimary_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    {u : ι → ℤ} (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hl : ∀ i, p i ≤ L) (h : SqTwLocal A (SqTwProduct p ^ l) L u) (i : I)
    (x : SqTwQuot A) :
    x ∈ SqTwPart (SqTwQuot A) (p i ^ l) ↔ ∃ n : ℕ, (p i ^ n) • x = 0 := by
  refine ⟨fun hx => ⟨l,hx⟩,?_⟩
  rintro ⟨n,hn⟩
  obtain ⟨r,hr,hr'⟩ := h.order
  have hc := (SqTwOther_coprime hp hi i l).mul_right (hr' (p i) (hp i).pos (hl i))
  have hd := Nat.Coprime.of_dvd_left (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    (hc.pow_left n)
  have he := addOrderOf_dvd_natCard x
  rw [SqTwQuot_card _ h.det_ne,hr,← SqTwOther_mul p i,mul_pow,mul_assoc] at he
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hd.dvd_of_dvd_mul_right he)

theorem SqTwPrimary_prime {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    {u : ι → ℤ} (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hl : ∀ i, p i ≤ L) (h : SqTwLocal A (SqTwProduct p ^ l) L u) (i : I) :
    IsAddCyclic (SqTwPart (SqTwQuot A) (p i ^ l)) ∧
      Nat.card (SqTwPart (SqTwQuot A) (p i ^ l)) = p i ^ l := by
  obtain ⟨f,_⟩ := SqTwCyclic_prime hp hi hl h i
  exact ⟨isAddCyclic_of_injective f.toAddMonoidHom f.injective,
    (Nat.card_congr f.toEquiv).trans (Nat.card_zmod _)⟩

theorem SqTwHead_compat (p : I → ℕ) (i : I) (l a : ℕ) :
    (p i)^a * (SqTwOther p i)^(l+a) =
      (SqTwProduct p)^a * (SqTwOther p i)^l := by
  rw [← SqTwOther_mul p i,mul_pow,pow_add]
  ring

end
end





section
open Matrix Module

section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {R : Matrix ι J ℤ} {e : ι → J}

theorem SqTwRows_injective (h : (R.submatrix id e).det ≠ 0) :
    Function.Injective Rᵀ.mulVecLin := by
  intro x y he
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_transpose, mulVec_transpose] at he
  apply Matrix.mulVec_injective_of_det_ne_zero (M := (R.submatrix id e)ᵀ)
    (by rwa [det_transpose])
  rw [mulVec_transpose,mulVec_transpose]
  exact funext fun i => congrFun he (e i)

theorem SqTwRows_rank (h : (R.submatrix id e).det ≠ 0) :
    finrank ℤ (SqTwRows R) = Fintype.card ι :=
  (LinearMap.finrank_range_of_inj (SqTwRows_injective h)).trans (finrank_pi ℤ)

theorem SqTwSat_no_free (h : (R.submatrix id e).det ≠ 0)
    {x : J → ℤ} (hx : x ∈ SqTwSat (SqTwRows R)) (he : ∀ i, x (e i) = 0) : x = 0 := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨z,hz⟩ := SqTwRows_mem.mp hx
  have he' : (R.submatrix id e)ᵀ *ᵥ z = 0 := by
    rw [mulVec_transpose]
    funext j
    exact (congrFun hz (e j)).trans (by rw [Pi.smul_apply,he,smul_zero]; rfl)
  have hz' : z = 0 := Matrix.mulVec_injective_of_det_ne_zero (M := (R.submatrix id e)ᵀ)
    (by rwa [det_transpose]) (he'.trans (mulVec_zero _).symm)
  rw [hz',zero_vecMul] at hz
  exact smul_right_injective (J → ℤ) hd (hz.symm.trans (smul_zero _).symm)

variable [Fintype J]

theorem SqTwSat_rank (h : (R.submatrix id e).det ≠ 0) :
    finrank ℤ (SqTwSat (SqTwRows R)) = Fintype.card ι := by
  let f : SqTwSat (SqTwRows R) →ₗ[ℤ] (ι → ℤ) :=
    { toFun := fun x => x.val ∘ e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact SqTwSat_no_free h ((SqTwSat _).sub_mem x.prop y.prop)
      (fun i => sub_eq_zero.mpr (congrFun he i))
  refine le_antisymm ((LinearMap.finrank_le_finrank_of_injective hf).trans_eq (finrank_pi ℤ)) ?_
  exact (SqTwRows_rank h).symm.le.trans (Submodule.finrank_mono (SqTwSat_le _))

theorem SqTwMain_rank (h : (R.submatrix id e).det ≠ 0) :
    finrank ℤ (SqTwMain R) + Fintype.card ι = Fintype.card J := by
  simpa only [SqTwMain, SqTwSat_rank h, finrank_pi] using
    (SqTwSat (SqTwRows R)).finrank_quotient_add_finrank

end

def SqTwOutside {ι J : Type*} (e : ι → J) : Submodule ℤ (J → ℤ) := {
  carrier := {x | ∀ i, x (e i) = 0}
  zero_mem' := fun _ => rfl, add_mem' := fun {x y} hx hy i => by rw [Pi.add_apply, hx i, hy i, add_zero]
  smul_mem' := fun a _ hx i => by rw [Pi.smul_apply,hx i,smul_zero] }

section
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {R : Matrix ι J ℤ} {e : ι ↪ J}

def SqTwBSpace (R : Matrix ι J ℤ) (e : ι ↪ J) : Submodule ℤ (SqTwMain R) :=
  (SqTwOutside e).map (SqTwSat (SqTwRows R)).mkQ

omit [Fintype ι] [DecidableEq ι] [Fintype J] in
theorem SqTwOutside_sub (e : ι ↪ J) (x : J → ℤ) :
    x - SqTwPush e (x ∘ e) ∈ SqTwOutside e :=
  fun i => by rw [Pi.sub_apply,SqTwPush_at,Function.comp_apply,sub_self]

omit [Fintype J] in
theorem SqTwOutside_injective (h : (R.submatrix id e).det ≠ 0) :
    Function.Injective ((SqTwSat (SqTwRows R)).mkQ.domRestrict (SqTwOutside e)) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact SqTwSat_no_free h ((Submodule.Quotient.eq _).mp he)
    (fun i => by rw [Pi.sub_apply,x.prop i,y.prop i,sub_zero])

omit [Fintype J] in
theorem SqTwBSpace_index (h : (R.submatrix id e).det ≠ 0) :
    Nat.card (SqTwMain R ⧸ SqTwBSpace R e) ∣ (R.submatrix id e).det.natAbs := by
  let D := R.submatrix id e
  let S := SqTwSat (SqTwRows R)
  let W := SqTwOutside e
  let T := S ⊔ W
  have ht (x : J → ℤ) : x - SqTwPush e (x ∘ e) ∈ T :=
    (le_sup_right : W ≤ T) (SqTwOutside_sub e x)
  have hk : SqTwRows D ≤ T.comap (SqTwPushMap e) := by
    apply SqTwRows_le.mpr
    intro i
    change SqTwPush e (R i ∘ e) ∈ T
    have hr : R i ∈ T := (le_sup_left : S ≤ T) (SqTwSat_le _ (SqTwRows_row R i))
    simpa only [sub_sub_cancel] using T.sub_mem hr (ht (R i))
  let f := (SqTwRows D).mapQ T (SqTwPushMap e) hk
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨Submodule.Quotient.mk (x ∘ e), ?_⟩
    exact ((Submodule.Quotient.eq T).mpr (ht x)).symm
  have ha := Nat.card_congr (Submodule.quotientQuotientEquivQuotientSup S W).toEquiv
  rw [SqTwBSpace,ha,← SqTwQuot_card _ h,← SqTwKernel_card f.toAddMonoidHom hs]
  exact dvd_mul_left _ _

end
end





section
open Matrix Module

def SqTwBEmb (b k : ℕ) : Fin b ⊕ Fin k ↪ SqTwAlphabet b k :=
  (SqTwRight (Fin b ⊕ Fin k) (Fin b ⊕ Fin k)).trans
    (SqTwRowEquiv (Fin b) (Fin b) (Fin k)).toEmbedding

section
variable {b k L : ℕ} {H F : ℝ} {Y : SqTwLayer b k}

theorem SqTwBEmb_apply (i : Fin b ⊕ Fin k) : SqTwBEmb b k i = SqTwB i := rfl

theorem SqTwEB_disjoint (i : Fin b ⊕ Fin k) : SqTwEEmb b k i ∉ Set.range (SqTwBEmb b k) := by
  rintro ⟨j,hj⟩
  have he : (Sum.inr j : (Fin b ⊕ Fin k) ⊕ (Fin b ⊕ Fin k)) = Sum.inl i :=
    (SqTwRowEquiv (Fin b) (Fin b) (Fin k)).injective hj
  cases he

theorem SqTwOutside_B (b k : ℕ) :
    SqTwOutside (SqTwEEmb b k) = (SqTwPushMap (SqTwBEmb b k)).range := by
  ext x
  constructor
  · intro hx
    refine ⟨x ∘ SqTwBEmb b k,?_⟩
    funext j
    apply SqTwSplit id (fun i => SqTwPush (SqTwBEmb b k) (x ∘ SqTwBEmb b k) i = x i) _ _ j
    · intro i
      exact (SqTwPush_off _ _ _ (SqTwEB_disjoint i)).trans (hx i).symm
    exact fun i => SqTwPush_at _ _ i
  rintro ⟨z,rfl⟩
  exact fun i => SqTwPush_off _ _ _ (SqTwEB_disjoint i)

noncomputable def SqTwBLattice (Y : SqTwLayer b k) :
    (Fin b ⊕ Fin k → ℤ) →ₗ[ℤ] SqTwMain (SqTwR Y.mat) :=
  (SqTwSat (SqTwRows (SqTwR Y.mat))).mkQ.comp (SqTwPushMap (SqTwBEmb b k))

theorem SqTwB_range (Y : SqTwLayer b k) :
    (SqTwBLattice Y).range = SqTwBSpace (SqTwR Y.mat) (SqTwEEmb b k) := by
  rw [SqTwBLattice,LinearMap.range_comp,SqTwBSpace,SqTwOutside_B]

theorem SqTwPair_minor (h : SqTwPair L H F Y.R Y.C Y.S) :
    ((SqTwR Y.mat).submatrix id (SqTwEEmb b k)).det ≠ 0 ∧
      SqTwRough L ((SqTwR Y.mat).submatrix id (SqTwEEmb b k)).det.natAbs := by
  change ((SqTwR Y.mat).submatrix id SqTwE).det ≠ 0 ∧
    SqTwRough L ((SqTwR Y.mat).submatrix id SqTwE).det.natAbs
  rw [SqTwLayer.mat,SqTwMatrix,SqTwMixed_minor,det_fromBlocks_zero₁₂,Int.natAbs_mul]
  exact ⟨mul_ne_zero h.base.det h.mix.det,SqTwRough_mul h.base.rough h.mix.rough⟩

theorem SqTwBLattice_inj (h : SqTwPair L H F Y.R Y.C Y.S) :
    Function.Injective (SqTwBLattice Y) := by
  intro x y he
  let f := SqTwPushMap (SqTwBEmb b k)
  have hf (w) : f w ∈ SqTwOutside (SqTwEEmb b k) := by
    rw [SqTwOutside_B]
    exact ⟨w,rfl⟩
  have hz : (⟨f x,hf x⟩ : SqTwOutside (SqTwEEmb b k)) = ⟨f y,hf y⟩ :=
    SqTwOutside_injective (SqTwPair_minor h).1 he
  have hh : SqTwPush (SqTwBEmb b k) x = SqTwPush (SqTwBEmb b k) y := congrArg Subtype.val hz
  funext j
  simpa only [SqTwPush_at] using congrFun hh (SqTwBEmb b k j)

theorem SqTwLattice (h : SqTwPair L H F Y.R Y.C Y.S) :
    let N := SqTwMain (SqTwR Y.mat)
    let M := (SqTwBLattice Y).range
    Module.Free ℤ N ∧ finrank ℤ N = b+k ∧ Function.Injective (SqTwBLattice Y) ∧
      Finite (N ⧸ M) ∧ SqTwRough L (Nat.card (N ⧸ M)) := by
  obtain ⟨hd,hr⟩ := SqTwPair_minor h
  have hi := SqTwBSpace_index hd
  rw [← SqTwB_range] at hi
  refine ⟨SqTwSat_free _,?_,SqTwBLattice_inj h,?_,SqTwRough_dvd hr hi⟩
  · have hh := SqTwMain_rank hd
    rw [SqTwAlphabet_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hh
    omega
  exact (Nat.card_pos_iff.mp (Nat.pos_of_dvd_of_pos hi (Int.natAbs_pos.mpr hd))).2

end
end





section
open Matrix Finset

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ}

theorem SqTwGram_le {A : Matrix ι ι ℝ} (h : ∀ x, SqPrSq (A *ᵥ x) ≤ H * SqPrSq x) :
    A.det ^ 2 ≤ H ^ Fintype.card ι := by
  let hg := isHermitian_conjTranspose_mul_self A
  have he (i : ι) : hg.eigenvalues i ≤ H := by
    let x := hg.eigenvectorBasis i
    have hx : SqPrSq (⇑x) = 1 := by
      change ∑ j, (x j)^2 = 1
      rw [← EuclideanSpace.real_norm_sq_eq, show ‖x‖ = 1 from hg.eigenvectorBasis.orthonormal.1 i,
        one_pow]
    have hu := h (⇑x)
    rw [hx,mul_one] at hu
    refine le_trans (le_of_eq ?_) hu
    rw [hg.eigenvalues_eq]
    change RCLike.re (star ⇑x ⬝ᵥ (Aᴴ * A) *ᵥ ⇑x) = _
    rw [← mulVec_mulVec, star_trivial, conjTranspose_eq_transpose_of_trivial,
      dotProduct_transpose_mulVec]
    simp [SqPrSq, dotProduct, pow_two]
  have hh : (Aᴴ * A).det ≤ ∏ _i : ι, H := by
    rw [hg.det_eq_prod_eigenvalues]
    simpa using prod_le_prod₀ (s := univ) (fun i _ => eigenvalues_conjTranspose_mul_self_nonneg A i)
      (fun i _ => he i)
  simpa [pow_two,det_mul,det_conjTranspose] using hh

theorem SqTwOp_det {A : Matrix ι ι ℤ} (h : SqAnOperator A H) :
    (A.det.natAbs:ℝ)^2 ≤ H ^ Fintype.card ι := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_det]
  apply SqTwGram_le
  intro x
  have ha : SqPrSq (SqTwAction A x) ≤ H * SqPrSq x := h x
  rw [SqTwAction_cast] at ha
  exact ha

omit [DecidableEq ι] in
theorem SqTwRight_op {B : Type*} [Fintype B] {R : ι → B ⊕ ι → ℤ}
    (h : SqAnOperator R H) : SqAnOperator (SqMdRight R) H := by
  intro x
  have he (i : ι) : SqAnDot (R i) (Sum.elim (0 : B → ℝ) x) =
      SqAnDot (SqMdRight R i) x := by
    simp [SqAnDot_apply, Fintype.sum_sum_type,SqMdRight]
  have hu := h (Sum.elim (0 : B → ℝ) x)
  simp only [he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_add] at hu
  exact hu

theorem SqTwRight_det {B : Type*} [Fintype B] {R : ι → B ⊕ ι → ℤ}
    (h : SqAnOperator R H) :
    ((SqMdRight R).det.natAbs:ℝ)^2 ≤ H ^ Fintype.card ι :=
  SqTwOp_det (SqTwRight_op h)

end

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {J L : ℕ}
    {b k : ℕ → ℕ} {H : ℝ} {Z F U : ℕ → ℝ} {P : SqTwExtra b k} {X : SqTwLayers b k}

def SqTwFactorIndex {d r : ℕ} (X : SqTwLayer d r) :=
  (SqMdRight X.R).det.natAbs * (SqMdRight X.S).det.natAbs

theorem SqTwFactorIndex_bound {d r : ℕ} {Y : SqTwLayer d r} {f : ℝ}
    (h : SqTwPair L H f Y.R Y.C Y.S) :
    (SqTwFactorIndex Y:ℝ)^2 ≤ H^(d+r) := by
  rw [SqTwFactorIndex, Nat.cast_mul,mul_pow,pow_add]
  have hd := SqTwRight_det h.base.stable.upper
  have hr := SqTwRight_det h.mix.stable.upper
  rw [Fintype.card_fin] at hd hr
  exact mul_le_mul hd hr (sq_nonneg _) ((sq_nonneg _).trans hd)

theorem SqTwOrder (h : SqTwTower p J L H Z F U P X) {i : ℕ} (hi : i < J) :
    Nat.card (SqTwQuot (X i).mat) =
      SqTwProduct p ^ (J-i) * ∏ j ∈ Ico i J, SqTwFactorIndex (X j) := by
  rw [SqTwQuot_card _ (h i hi).good.full.det_ne]
  generalize he : J-i = n
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [SqTwLayer_det,Int.natAbs_mul,Int.natAbs_mul,prod_eq_prod_Ico_succ_bot hi,pow_succ]
    by_cases hj : i+1 = J
    · rw [(h i hi).last hj,Int.natAbs_natCast, show n=0 by omega, pow_zero,one_mul,
        show Ico (i+1) J = ∅ by simp [hj], prod_empty]
      unfold SqTwFactorIndex
      ring
    rw [((h i hi).next (by omega)).1,Int.natAbs_mul,Int.natAbs_natCast,
      ih (i := i+1) (by omega) (by omega)]
    unfold SqTwFactorIndex
    ac_rfl

end
end




section
open Matrix Finset

section
variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {J L : ℕ}
    {b k : ℕ → ℕ} {H : ℝ} {Z F U : ℕ → ℝ} {P : SqTwExtra b k} {X : SqTwLayers b k}

theorem SqTwKernel_exact (h : SqTwTower p J L H Z F U P X) {i : ℕ} (hi : i < J) :
    Nat.card (SqTwProjection (h i hi).good.full.kills).ker =
      ∏ j ∈ Ico i J, SqTwFactorIndex (X j) := by
  have ha := (h i hi).good.full
  exact SqTwProjection_ker_card ha.kills ha.pos ha.primitive ha.det_ne
    ((SqTwQuot_card _ ha.det_ne).symm.trans (SqTwOrder h hi))

end

section
variable {r d L J t D : ℕ} {α f H : ℝ} {Y : SqTwLayer d r}

theorem SqTwFactorIndex_pos (h : SqTwPair L H f Y.R Y.C Y.S) : 0 < SqTwFactorIndex Y :=
  Nat.mul_pos (Int.natAbs_pos.mpr h.base.det) (Int.natAbs_pos.mpr h.mix.det)

theorem SqTwH_power (α : ℝ) (t : ℕ) : SqTwH α t ≤ (t:ℝ)^(α/12) := by
  rw [SqTwH,show α/12 = α*(1/12) by ring,Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) (by norm_num)

theorem SqTwIndex_log (ht : 0 < t) (h : SqTwPair L (SqTwH α t) f Y.R Y.C Y.S) :
    Real.log (SqTwFactorIndex Y:ℝ) ≤ α/24*((d+r:ℕ):ℝ)*Real.log (t:ℝ) := by
  have he := (SqTwFactorIndex_bound h).trans (pow_le_pow_left₀ h.base.stable.nonneg
    (SqTwH_power α t) (d+r))
  have hi := SqTwFactorIndex_pos h
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow,Real.log_rpow (by positivity)] at hh
  push_cast at hh ⊢
  linarith only [hh]

theorem SqTwBase_card_le {l : ℕ} {U Z : ℝ} {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → ℕ} {P : SqTwProperty d r} (h : SqTwGood p l L Z H f U P Y) :
    Nat.card (SqTwQuot (SqTwAdjoin Y.T (SqMdLeft Y.R) (SqMdRight Y.R))) ≤
      Nat.card (SqTwQuot Y.mat) := by
  have hd : (SqTwAdjoin Y.T (SqMdLeft Y.R) (SqMdRight Y.R)).det ≠ 0 := by
    rw [SqTwAdjoin_det]
    exact mul_ne_zero h.base.det_ne h.pair.base.det
  rw [SqTwQuot_card _ hd,SqTwQuot_card _ h.full.det_ne,SqTwLayer_det,
    SqTwAdjoin_det,Int.natAbs_mul (_ * _) _]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h.pair.mix.det)

variable {B K : ℕ → ℕ} {μ : ℕ → ℝ}

theorem SqTwTotal_index_log (ht : 1 < t) (ha : 0 ≤ α)
    (X : SqTwLayers (SqTwCount B t) (SqTwCount K t))
    (h : ∀ i < J, SqTwPair L (SqTwH α t) (SqTwF μ t i) (X i).R (X i).C (X i).S)
    (i : ℕ) :
    ∑ j ∈ Ico i J, Real.log (SqTwFactorIndex (X j):ℝ) ≤
      α/12 * (∑ j ∈ range J, ((B j:ℝ)+K j)) * t := by
  rw [mul_sum, sum_mul]
  have hs : Ico i J ⊆ range J := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity))
  intro j hj
  refine le_trans (SqTwIndex_log (by omega : 0 < t) (h j (mem_Ico.mp hj).2)) ?_
  have h₁ := (SqTwCount_log ht B j).2
  have h₂ := (SqTwCount_log ht K j).2
  rw [Nat.cast_add,mul_assoc]
  have he := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ α/24)
  linarith only [he]



theorem SqTwRealized_log {P : SqTwExtra (SqTwCount B t) (SqTwCount K t)}
    {X : SqTwLayers (SqTwCount B t) (SqTwCount K t)}
    (ht : 1 < t) (ha : 0 ≤ α)
    (hc : α * (∑ j ∈ range J, ((B j:ℝ)+K j)) ≤ 12)
    (h : SqTwRealized J D t L μ α P X) {i : ℕ} (hi : i < J) :
    Real.log (Nat.card (SqTwQuot (X i).mat):ℝ) ≤ (3*(J:ℝ)*D+1)*t := by
  have hf (j : ℕ) (hj : j < J) := (h j hj).good.pair
  have hp := SqTwG_pos α D t
  have hy (j : ℕ) (hj : j ∈ Ico i J) := SqTwFactorIndex_pos (hf j (mem_Ico.mp hj).2)
  have he := SqTwTotal_index_log ht ha X hf i
  have hl := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ t)
  have hw := mul_le_mul (Nat.cast_le.mpr (Nat.sub_le J i) : ((J-i:ℕ):ℝ) ≤ J)
    (SqTwG_log α D t) (Real.log_nonneg (by exact_mod_cast hp)) (by positivity)
  rw [SqTwOrder h hi, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  change Real.log ((SqTwG α D t:ℝ)^(J-i) * ∏ j ∈ Ico i J, (SqTwFactorIndex (X j):ℝ)) ≤ _
  have hz (j : ℕ) (hj : j ∈ Ico i J) : (SqTwFactorIndex (X j):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hy j hj).ne'
  rw [Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hz),Real.log_pow,
    Real.log_prod hz]
  linarith only [he,hl,hw]

end
end






section
open Filter Finset

structure SqTwConstants (J n D A : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  ranks : SqTwRanks J ((n+1)*(6*D)) B K
  pos : ∀ i < J, 0 < B i
  ratio : 0 < A
  mix : ∀ i < J, K i = A * B i
  exponents : SqTwExponents J n μ α
  small : α ≤ 1
  cost : α * (∑ j ∈ range J, ((B j:ℝ)+K j)) ≤ 12

theorem SqTwConstants_exists (J D A N₀ : ℕ) (hA : 0 < A) :
    ∃ (n : ℕ) (B K : ℕ → ℕ) (α₀ : ℝ), 0 < α₀ ∧
      (∀ i, N₀ ≤ B i) ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        SqTwConstants J n D A B K (SqTwMu J) α := by
  obtain ⟨n,_,hn⟩ := (SqTwExponents_eventually J).exists
  let N := (n+1)*(6*D) + N₀ + 1
  let B := SqTwRankBase J N A
  let K := fun i => A * B i
  let S := ∑ j ∈ range J, ((B j:ℝ)+K j)
  have he : 0 ≤ S := by unfold S; positivity
  have hm (i : ℕ) : N ≤ B i := SqTwRankBase_min J N A i
  refine ⟨n,B,K,min (SqTwMu J J) (12/(S+1)),lt_min (SqTwMu_pos J J) (by positivity),
    fun i => (show N₀ ≤ N by unfold N; omega).trans (hm i),?_⟩
  intro α hp ha
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  have hl := h₁.trans (SqTwMu_anti J (Nat.zero_le J))
  refine ⟨SqTwRanks_geometric (by unfold N; omega) J A,
    fun i _ => (show 0 < N by unfold N; omega).trans_le (hm i),
    hA, fun _ _ => rfl,hn _ hp h₁,?_,?_⟩
  · have hh : SqTwMu J 0 = 1/1000 := by simp [SqTwMu]
    linarith
  change α*S ≤ 12
  linarith only [hp,(le_div_iff₀ (by positivity : 0 < S+1)).mp h₂]


structure SqTwFitsRows (r N t c : ℕ) (α D : ℝ) : Prop where
  pos : 0 < r
  high : r ≤ t^c
  low : 4*(t:ℝ)^(α/20) ≤ r
  slots : (N:ℝ) ≤ D*r

section
variable {J n D A c t i : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwFitsRows_choose {r N : ℕ} {D' : ℝ}
    (h : SqTwFitsRows r N t c α D') (hs : SqTwRowsAt t c α D')
    (v : Fin r → ℤ) (C : Finset (Fin r → ℝ)) {L U : ℝ} {m : ℕ}
    (hc : (C.card:ℝ) ≤ Real.exp (r/8)) (hl : 0 ≤ L) (hl' : L ≤ (t:ℝ)^c)
    (hu : U ≤ m) (hm : (m+4)*(t:ℝ)^(α/10) ≤ r) :
    ∃ R : SqTwHalf r, sqMRowsChosen R t c N α (sqMDensity α t r) v C L U m ∧
      SqTwRightOK (t^c) (SqTwH α t) R := by
  let _ : NeZero r := ⟨h.pos.ne'⟩
  obtain ⟨R,hr,hr'⟩ := hs (Fin r) (Fin r) le_rfl (by simpa using h.high)
    (by simpa using h.low) N (by simpa using h.slots) v C L U m (by simpa using hc)
    hl hl' hu (by simpa using hm)
  rw [Fintype.card_fin] at hr
  exact ⟨R,hr,SqTwRows_rightOK hr hr'⟩

theorem SqTwSizes_eventually (h : SqTwConstants J n D A B K μ α) (hc : 2 ≤ c) :
    ∀ᶠ t : ℕ in atTop, ∀ i < J,
      let b := SqTwCount B t i
      let k := SqTwCount K t i
      let N := Fintype.card (SqTwAlphabet b k)
      k = A*b ∧ SqTwFitsRows b N t c α (2+2*A) ∧ SqTwFitsRows k N t c α (2+2*A) := by
  have hk (i : ℕ) (hi : i < J) : 0 < K i := by
    rw [h.mix i hi]
    exact Nat.mul_pos h.ratio (h.pos i hi)
  have ha : α/20 < 1 := by linarith [h.small]
  filter_upwards [SqTwCount_eventually h.pos ha 4,SqTwCount_eventually hk ha 4,
    eventually_gt_atTop (0:ℕ)] with t h₁ h₂ ht
  intro i hi
  dsimp only
  have he : SqTwCount K t i = A*SqTwCount B t i := by
    rw [SqTwCount,SqTwCount,h.mix i hi,mul_assoc]
  have hw : (Fintype.card (SqTwAlphabet (SqTwCount B t i) (SqTwCount K t i)):ℝ) =
      (2+2*(A:ℝ))*SqTwCount B t i := by
    rw [SqTwAlphabet_card,he]
    push_cast
    ring
  have hr : t^2 ≤ t^c := Nat.pow_le_pow_right ht hc
  refine ⟨he,⟨(h₁ i hi).1,(h₁ i hi).2.2.trans hr,(h₁ i hi).2.1,hw.le⟩,
    ⟨(h₂ i hi).1,(h₂ i hi).2.2.trans hr,(h₂ i hi).2.1,?_⟩⟩
  rw [hw]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (by rw [he]; exact Nat.le_mul_of_pos_left _ h.ratio)) (by positivity)


structure SqTwSchedule (J n D A c t : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  fixedBounds : SqTwConstants J n D A B K μ α
  ready : SqTwReady J n D t μ α
  cutoff : D*t ≤ t^c
  order : sqMJumpBase α t ≤ sqMJumpTop α t
  rows : SqTwRowsAt t c α (2+2*A)
  sizes : ∀ i < J,
    let b := SqTwCount B t i
    let k := SqTwCount K t i
    let N := Fintype.card (SqTwAlphabet b k)
    k = A*b ∧ SqTwFitsRows b N t c α (2+2*A) ∧ SqTwFitsRows k N t c α (2+2*A)

theorem SqTwSchedule_eventually (h : SqTwConstants J n D A B K μ α) (hc : 2 ≤ c) :
    ∀ᶠ t : ℕ in atTop, SqTwSchedule J n D A c t B K μ α := by
  filter_upwards [SqTwReady_eventually h.exponents h.small D,
    sqMJumpEventually h.exponents.pos h.small (by norm_num : (0:ℝ) < 1),
    SqTwRowsEventually h.exponents.pos c (2+2*(A:ℝ)),SqTwSizes_eventually h hc]
    with t ha hb hr hs
  exact ⟨h,ha,SqTwReady_cut ha hc,hb.order,hr,hs⟩

theorem SqTwSchedule_power (h : SqTwConstants J n D A B K μ α) (hc : 2 ≤ c) :
    ∀ᶠ R : ℕ in atTop, SqTwSchedule J n D A c (R^1000) B K μ α :=
  (tendsto_pow_atTop (by decide : (1000:ℕ) ≠ 0)).eventually (SqTwSchedule_eventually h hc)

end
end





section
open Matrix
section
variable {J n D A c t R : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwSchedule_build (h : SqTwSchedule J n D A c t B K μ α)
    {P : SqTwExtra (SqTwCount B t) (SqTwCount K t)}
    (hs : SqTwChoices J D t (t^c) μ α P) :
    ∃ X, SqTwRealized J D t (t^c) μ α P X :=
  SqTwConstruct_counts h.ready h.cutoff h.fixedBounds.ranks hs

theorem SqTwActual (h : SqTwSchedule J n D A c (R^1000) B K μ α)
    {P : SqTwExtra (SqTwCount B (R^1000)) (SqTwCount K (R^1000))}
    (hs : SqTwChoices J D (R^1000) ((R^1000)^c) μ α P) (F : ℕ) :
    let T := SqAnTower.actual α (R^1000) J F
    let G := SqTwG α D (R^1000)
    T.Root α R ∧ 0 < G ∧ T.base ≤ T.cut ∧
    ∃ X, SqTwRealized J D (R^1000) ((R^1000)^c) μ α P X ∧
      sqMLinks G (fun j : Fin T.J => (X j.val).val) ∧
      ∀ j : Fin T.J,
        let Y := X j.val
        let m := sqMLayerMod T G j.val
        SqTwLocal Y.mat m ((R^1000)^c) Y.val ∧ SqTwRough T.cut m ∧
        SqTwBound Y.mat ((R:ℝ)^4) ((R:ℝ)^4) ∧
        SqTwBound (SqTwAdjoin Y.T (SqMdLeft Y.R) (SqMdRight Y.R))
          ((T.t:ℝ)^(μ j.val/5)) ((T.t:ℝ)^(μ j.val/5)) ∧
        Real.log (Nat.card (SqTwQuot Y.mat):ℝ) ≤ (3*(J:ℝ)*D+1)*T.t := by
  intro T G
  have ht := h.ready.large
  have hr : 0 < R := by
    by_contra! hR
    simp [Nat.eq_zero_of_le_zero hR] at ht
  obtain ⟨X,hX⟩ := SqTwSchedule_build h hs
  refine ⟨SqAnTower.actual_root _ hr _ _,SqTwG_pos _ _ _,h.order,
    X,hX,SqTwRealized_links hX,?_⟩
  intro j
  have hj : j.val < J := j.isLt
  exact ⟨SqTwRealized_local (T := T) hX j,SqTwG_rough α D (R^1000) (J-j.val),
    SqTwRealized_full h.ready hX hj,SqTwRealized_base h.ready hX hj,
    SqTwRealized_log ht h.fixedBounds.exponents.pos.le h.fixedBounds.cost hX hj⟩

end
end





section
open Filter Finset

noncomputable def SqTwSizeConst (J : ℕ) (B K : ℕ → ℕ) : ℝ :=
  1 + 4*(∑ j ∈ range J, ((B j:ℝ) + K j))

noncomputable abbrev SqTwSize (B K : ℕ → ℕ) (t i : ℕ) :=
  Fintype.card (SqTwAlphabet (SqTwCount B t i) (SqTwCount K t i))

section
variable {J n D A c t i : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwSizeConst_one (J : ℕ) (B K : ℕ → ℕ) : 1 ≤ SqTwSizeConst J B K :=
  le_add_of_nonneg_right (by positivity)

theorem SqTwSize_band (h : SqTwConstants J n D A B K μ α) (ht : 1 < t) (hi : i < J) :
    (t:ℝ) ≤ SqTwSize B K t i * Real.log (t:ℝ) ∧
      SqTwSize B K t i * Real.log (t:ℝ) ≤ SqTwSizeConst J B K * t := by
  obtain ⟨hl,hu⟩ := SqTwCount_log ht B i
  have hk := (SqTwCount_log ht K i).2
  have hx : (1:ℝ) ≤ B i := by exact_mod_cast h.pos i hi
  have hv := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) t)
  have he : (B i:ℝ)+K i ≤ ∑ j ∈ range J, ((B j:ℝ)+K j) :=
    single_le_sum (f := fun j => (B j:ℝ)+K j) (fun _ _ => by positivity) (mem_range.mpr hi)
  have hs := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) t)
  have hp := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  rw [SqTwSize,SqTwAlphabet_card]
  push_cast
  constructor
  · have hh : 0 ≤ (SqTwCount K t i:ℝ) * Real.log (t:ℝ) := by positivity
    linarith only [hv,hl,hh,Nat.cast_nonneg (α := ℝ) t]
  unfold SqTwSizeConst
  linarith only [hu,hk,hs,Nat.cast_nonneg (α := ℝ) t]

theorem SqTwSize_small {a : ℝ} (ha : a ≤ 1/(200*SqTwSizeConst J B K)) :
    2*SqTwSizeConst J B K*(a/1000) ≤ 1/100000 := by
  have h := SqTwSizeConst_one J B K
  linarith only [(le_div_iff₀ (by linarith : 0 < 200*SqTwSizeConst J B K)).mp ha]

theorem SqTwSize_powers (h : SqTwConstants J n D A B K μ α) {v : ℝ} (hv : v < 1) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ i < J,
      C * (t:ℝ)^v ≤ SqTwCount B t i ∧ C * (t:ℝ)^v ≤ SqTwCount K t i := by
  have hk (j : ℕ) (hj : j < J) : 0 < K j := by
    rw [h.mix j hj]
    exact Nat.mul_pos h.ratio (h.pos j hj)
  filter_upwards [SqTwCount_eventually h.pos hv C,SqTwCount_eventually hk hv C] with t hb hk'
  exact fun i hi => ⟨(hb i hi).2.1,(hk' i hi).2.1⟩

theorem SqTwSize_fixed (J D A N₀ : ℕ) (hA : 0 < A) :
    ∃ (n : ℕ) (B K : ℕ → ℕ) (α₀ : ℝ), 0 < α₀ ∧
      (∀ i, N₀ ≤ B i) ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
        SqTwConstants J n D A B K (SqTwMu J) α ∧
        2*SqTwSizeConst J B K*(α/1000) ≤ 1/100000 := by
  obtain ⟨n,B,K,a,ha,hb,hc⟩ := SqTwConstants_exists J D A N₀ hA
  have h := SqTwSizeConst_one J B K
  have hp : 0 < SqTwSizeConst J B K := by linarith
  refine ⟨n,B,K,min a (1/(200*SqTwSizeConst J B K)),lt_min ha (by positivity),hb,?_⟩
  intro α hα hl
  obtain ⟨hu,hv⟩ := le_min_iff.mp hl
  exact ⟨hc α hα hu,SqTwSize_small hv⟩

end
end
