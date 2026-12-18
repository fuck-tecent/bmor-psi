import Conjectures.Erdos.P124.Part23
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

open Finset Module
section
variable {ι σ : Type} [Fintype ι] [Fintype σ]
  {d t : ℝ} {M N : ι → σ → ℝ}

lemma elExp_pack (ht : 1 ≤ t) :
    8*(2*Real.exp (10*t))/Real.exp (-t) ≤ Real.exp (15*t) := by
  rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add,← mul_assoc,
    ← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  have hh : (2:ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  rw [show 15*t + -t - 10*t = 4*t by ring,
    show (4:ℝ)*t = (4:ℕ)*t by norm_num,Real.exp_nat_mul]
  rw [show (8:ℝ)*2 = 2^4 by norm_num]
  exact pow_le_pow_left₀ (by norm_num) hh 4

lemma elNoRank [Nonempty σ] (h : ∀ i j, elInteger (d*M i j))
    (hf : ∀ c : σ → ℝ, (∀ i, ∑ j,M i j * c j = 0) → c = 0)
    (he : ∀ i j, |M i j-N i j| ≤ Real.exp (-20*t))
    (hb : ∀ i j, |N i j| ≤ Real.exp t)
    (hs : Fintype.card σ ≤ Real.exp t) (hd : 0 < d) (hd' : d ≤ Real.exp t) (ht : 1 ≤ t)
    {W : Submodule ℝ (ι → ℝ)} (hw : ∀ j, (fun i => N i j) ∈ W)
    (hr : 2*finrank ℝ W ≤ Fintype.card σ) : False := by
  have hh := elPacking h hf he hb hs hd hd' ht hw
  have hk := (pow_le_pow_left₀ (Real.exp_pos (8*t)).le (Nat.le_ceil _) (Fintype.card σ)).trans
    (hh.trans (pow_le_pow_left₀ (by positivity) (elExp_pack ht) _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp] at hk
  have hr' : 2 * (finrank ℝ W:ℝ) ≤ Fintype.card σ := by exact_mod_cast hr
  have hp : (0:ℝ) < t := by linarith
  linarith only [hk,mul_le_mul_of_nonneg_right hr' hp.le,
    show 0 < (Fintype.card σ:ℝ)*t by positivity]

end
end

section

open Finset Polynomial Module
section
variable {ι : Type} {U W f g : ι → ℝ} {a b c d P R J : ℕ}

noncomputable def elMix (U W : ι → ℝ) (a b : ℕ) :=
  Submodule.span ℝ (Set.range (fun j : Fin (a+1) × Fin (b+1) =>
    U^j.1.val * W^j.2.val))

lemma elMix_rank (U W : ι → ℝ) (a b : ℕ) :
    finrank ℝ (elMix U W a b) ≤ (a+1)*(b+1) := by
  classical
  apply (finrank_span_le_card _).trans
  rw [Set.toFinset_card]
  simpa using Fintype.card_range_le (f:=fun j : Fin (a+1) × Fin (b+1) =>
    U^j.1.val * W^j.2.val)

lemma elMix_base (ha : c ≤ a) (hb : d ≤ b) : U^c * W^d ∈ elMix U W a b :=
  Submodule.subset_span ⟨(⟨c,Nat.lt_succ_of_le ha⟩,⟨d,Nat.lt_succ_of_le hb⟩),rfl⟩

lemma elMix_mono (ha : a ≤ c) (hb : b ≤ d) : elMix U W a b ≤ elMix U W c d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact elMix_base ((Nat.lt_succ_iff.mp j.1.isLt).trans ha) ((Nat.lt_succ_iff.mp j.2.isLt).trans hb)

lemma elMix_mul (hf : f ∈ elMix U W a b) (hg : g ∈ elMix U W c d) :
    f*g ∈ elMix U W (a+c) (b+d) := by
  let V := elMix U W (a+c) (b+d)
  apply Submodule.span_induction₂ (p:=fun x y _ _ => x*y ∈ V) _ _ _ _ _ _ _ hf hg
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [mul_mul_mul_comm,← pow_add,← pow_add]
    exact elMix_base (by omega) (by omega)
  · intro y _
    rw [zero_mul]
    exact V.zero_mem
  · intro x _
    rw [mul_zero]
    exact V.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact V.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact V.add_mem hy hz
  · intro r x y _ _ h
    rw [smul_mul_assoc]
    exact V.smul_mem r h
  · intro r x y _ _ h
    rw [mul_smul_comm]
    exact V.smul_mem r h

lemma elMix_pow (hf : f ∈ elMix U W a b) (k : ℕ) :
    f^k ∈ elMix U W (a*k) (b*k) := by
  induction k with
  | zero =>
    simpa using (elMix_base (U:=U) (W:=W) (a:=0) (b:=0) (c:=0) (d:=0) le_rfl le_rfl)
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact elMix_mul ih hf

lemma elMix_poly (hf : f ∈ elMix U W a b) {Q : ℝ[X]} (hq : Q.natDegree ≤ c) :
    (fun i => Q.eval (f i)) ∈ elMix U W (a*c) (b*c) := by
  have he : (fun i => Q.eval (f i)) = ∑ j ∈ range (c+1), Q.coeff j • f^j := by
    ext i
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
    simp [Finset.sum_apply]
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  have hh := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact Submodule.smul_mem _ _ ((elMix_mono (Nat.mul_le_mul_left a hh)
    (Nat.mul_le_mul_left b hh)) (elMix_pow hf _))

end
end

section

open Finset Polynomial Module
section
variable {ι : Type} {U W f g : ι → ℝ} {a b c d P R J : ℕ}

noncomputable def elSeries (J : ℕ) (x : ℝ) :=
  ∑ j ∈ range J, x^j / (j.factorial:ℝ)

lemma elMix_left (U W : ι → ℝ) : U ∈ elMix U W 1 0 := by
  simpa using elMix_base (U:=U) (W:=W) (a:=1) (b:=0) le_rfl le_rfl

lemma elMix_right (U W : ι → ℝ) : W ∈ elMix U W 0 1 := by
  simpa using elMix_base (U:=U) (W:=W) (a:=0) (b:=1) le_rfl le_rfl

lemma elMix_series (U W : ι → ℝ) (J : ℕ) (r : ℝ) :
    (fun i => elSeries J (r*W i)) ∈ elMix U W 0 J := by
  have hh : r • W ∈ elMix U W 0 1 := (elMix U W 0 1).smul_mem _ (elMix_right U W)
  have he : (fun i => elSeries J (r*W i)) =
      ∑ j ∈ range J, ((j.factorial:ℝ)⁻¹) • (r • W)^j := by
    ext i
    simp [elSeries,Finset.sum_apply,div_eq_mul_inv,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  have ht := elMix_pow hh j
  rw [zero_mul,one_mul] at ht
  exact elMix_mono le_rfl (mem_range.mp hj).le ht

noncomputable def elCoord (U V : ι → ℝ) (α β : ℝ) (i : ι) := α * U i - β * V i

lemma elMix_coord (U V : ι → ℝ) (α : ℝ) {β : ℝ} (h : β ≠ 0) :
    V ∈ elMix U (elCoord U V α β) 1 1 := by
  let W := elCoord U V α β
  have he : V = β⁻¹ • (α • U - W) := by
    ext i
    simp [W,elCoord,h]
  change V ∈ elMix U W 1 1
  rw [he]
  exact (elMix U W 1 1).smul_mem _ ((elMix U W 1 1).sub_mem
    ((elMix U W 1 1).smul_mem α (elMix_mono le_rfl zero_le_one (elMix_left U W)))
    (elMix_mono zero_le_one le_rfl (elMix_right U W)))

noncomputable def elApprox (U V : ι → ℕ) (W : ι → ℝ) (P R J : ℕ)
    (i : ι) (j : elCol P R) :=
  ((U i).choose j.2.1.val:ℝ) * (V i).choose j.2.2.val * elSeries J (j.1.val * W i)

lemma elApprox_mem (U V : ι → ℕ) (α : ℝ) {β : ℝ} (h : β ≠ 0) (j : elCol P R) :
    let U' (i) := (U i:ℝ)
    let W := elCoord U' (fun i => (V i:ℝ)) α β
    (fun i => elApprox U V W P R J i j) ∈ elMix U' W (2*P) (P+J) := by
  intro U' W
  have hu := elMix_poly (elMix_left U' W)
    ((elBin_deg j.2.1.val).trans (Nat.lt_succ_iff.mp j.2.1.isLt))
  have hv := elMix_poly (elMix_coord U' (fun i => (V i:ℝ)) α h)
    ((elBin_deg j.2.2.val).trans (Nat.lt_succ_iff.mp j.2.2.isLt))
  have hh := elMix_mul (elMix_mul hu hv) (elMix_series U' W J j.1.val)
  simp only [one_mul,zero_mul,zero_add,add_zero,← two_mul,U',elBin_nat] at hh
  exact hh

end
end

section

open Finset Filter Topology
section
variable {x y t : ℝ} {J : ℕ}

lemma elExp_diff (hx : x ≤ t) (hy : y ≤ t) :
    |Real.exp x - Real.exp y| ≤ Real.exp t * |x-y| := by
  have hh (u v : ℝ) (hu : u ≤ t) : Real.exp u - Real.exp v ≤ Real.exp t * |u-v| := by
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add,add_sub_cancel] at hl
    have he := mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (Real.exp_pos u).le
    linarith only [hl,he,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (abs_nonneg (u-v))]
  rw [abs_le]
  exact ⟨neg_le.mp (by simpa only [neg_sub,abs_sub_comm y x] using hh y x hy),hh x y hx⟩

lemma elSeries_abs (J : ℕ) (x : ℝ) : |elSeries J x| ≤ Real.exp |x| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [abs_div,abs_pow,Nat.abs_cast] using
    Real.sum_le_exp_of_nonneg (abs_nonneg x) J

lemma elSeries_tail (J : ℕ) (x : ℝ) :
    |Real.exp x - elSeries J x| ≤ Real.exp (2*|x| - J * Real.log 2) := by
  have ht : Tendsto (fun n => elSeries n x) atTop (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  apply le_of_tendsto ((ht.sub_const (elSeries J x)).abs)
  filter_upwards [eventually_ge_atTop J] with n hn
  change |elSeries n x - elSeries J x| ≤ _
  rw [elSeries,elSeries,← Finset.sum_Ico_eq_sub _ hn,Real.exp_sub,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [Finset.sum_mul]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ 2*|x| by positivity) n)
  apply le_trans (b:=∑ k ∈ Ico J n, (2*|x|)^k/(k.factorial:ℝ))
  · apply Finset.sum_le_sum
    intro k hk
    rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.factorial),
      div_mul_eq_mul_div,mul_pow,mul_comm (|x|^k)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hk).1) (by positivity)) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) (fun _ _ _ => by positivity)

lemma elSeries_diff (ht : 1 ≤ t) (hx : |x| ≤ t) (hy : |y| ≤ t)
    (hj : 100*t ≤ J) (he : |x-y| ≤ Real.exp (-50*t)) :
    |Real.exp x - elSeries J y| ≤ Real.exp (-30*t) := by
  have h0 := elExp_diff (le_trans (le_abs_self x) hx) (le_trans (le_abs_self y) hy)
  have h1 : |Real.exp x - Real.exp y| ≤ Real.exp (-48*t) := by
    apply (h0.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have h2 : |Real.exp y - elSeries J y| ≤ Real.exp (-48*t) := by
    apply (elSeries_tail J y).trans
    rw [Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left
      (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) J)
    linarith
  have h3 : 2*Real.exp (-48*t) ≤ Real.exp (-30*t) := by
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    linarith only [ht,Real.add_one_le_exp (-30*t - -48*t)]
  apply (abs_sub_le _ (Real.exp y) _).trans
  linarith only [h1,h2,h3]

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elTriple_abs {x y z u v w : ℝ} (hx : |x| ≤ Real.exp u) (hy : |y| ≤ Real.exp v)
    (hz : |z| ≤ Real.exp w) : |x*y*z| ≤ Real.exp (u+v+w) := by
  rw [abs_mul,abs_mul,Real.exp_add,Real.exp_add]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) (Real.exp_pos _).le) hz
    (abs_nonneg _) (by positivity)

lemma elEntry_bound {x y z w : ℝ} (ht : 1 ≤ t) (hj : 100*t ≤ J)
    (hx : |x| ≤ Real.exp (t/4)) (hy : |y| ≤ Real.exp (t/4))
    (hz : |z| ≤ t/2) (hw : |w| ≤ t/2) (he : |z-w| ≤ Real.exp (-50*t)) :
    |x*y*Real.exp z - x*y*elSeries J w| ≤ Real.exp (-20*t) ∧
    |x*y*elSeries J w| ≤ Real.exp t := by
  constructor
  · rw [← mul_sub]
    apply (elTriple_abs hx hy
      (elSeries_diff ht (by linarith : |z| ≤ t) (by linarith : |w| ≤ t) hj he)).trans
    rw [Real.exp_le_exp]
    linarith
  apply (elTriple_abs hx hy (elSeries_abs J w)).trans
  rw [Real.exp_le_exp]
  linarith

lemma elRank_bound (hR : 100 ≤ R) (hJ : 100*J ≤ P*R) :
    2*((2*P+1)*(P+J+1)) ≤ Fintype.card (elCol P R) := by
  simp only [elCol,Fintype.card_prod,Fintype.card_fin]
  have h1 : 2*(2*P+1) ≤ 4*(P+1) := by omega
  have h2 : 4*(P+J+1) ≤ (R+1)*(P+1) := by nlinarith
  rw [← mul_assoc,← mul_assoc (R+1)]
  apply (Nat.mul_le_mul_right _ h1).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ h2

lemma elNoApprox {ι : Type} [Fintype ι] {u v : ι → ℕ} {z : ι → ℝ}
    (α : ℝ) {β κ : ℝ} (hβ : β ≠ 0)
    (hi : ∀ i j, elInteger (κ * elMat u v z P R i j))
    (hf : ∀ c : elCol P R → ℝ, (∀ i, ∑ j,elMat u v z P R i j*c j = 0) → c = 0)
    (hu : ∀ i k, k ≤ P → |((elAdd u i).choose k : ℝ)| ≤ Real.exp (t/4))
    (hv : ∀ i k, k ≤ P → |((elAdd v i).choose k : ℝ)| ≤ Real.exp (t/4))
    (hz : ∀ i, 0 < elMul z i)
    (hw : ∀ i (k : ℕ), k ≤ R →
      let w := α*(elAdd u i:ℝ)-β*(elAdd v i:ℝ)
      |k*Real.log (elMul z i)| ≤ t/2 ∧ |k*w| ≤ t/2 ∧
        |k*Real.log (elMul z i) - k*w| ≤ Real.exp (-50*t))
    (hs : Fintype.card (elCol P R) ≤ Real.exp t) (hk : 0 < κ) (hk' : κ ≤ Real.exp t)
    (ht : 1 ≤ t) (hj : 100*t ≤ J) (hR : 100 ≤ R) (hJ : 100*J ≤ P*R) : False := by
  let U (i) := (elAdd u i : ℝ)
  let V (i) := (elAdd v i : ℝ)
  let W := elCoord U V α β
  let N := elApprox (elAdd u) (elAdd v) W P R J
  have hh (i : elRows ι) (j : elCol P R) :
      |elMat u v z P R i j - N i j| ≤ Real.exp (-20*t) ∧ |N i j| ≤ Real.exp t := by
    obtain ⟨hz',hw',he⟩ := hw i j.1.val (Nat.lt_succ_iff.mp j.1.isLt)
    have h := elEntry_bound ht hj (hu i _ (Nat.lt_succ_iff.mp j.2.1.isLt))
      (hv i _ (Nat.lt_succ_iff.mp j.2.2.isLt)) hz' hw' he
    rw [Real.exp_nat_mul,Real.exp_log (hz i)] at h
    exact h
  exact elNoRank (N:=N) hi hf (fun i j => (hh i j).1) (fun i j => (hh i j).2) hs hk hk' ht
    (W:=elMix U W (2*P) (P+J)) (elApprox_mem (elAdd u) (elAdd v) α hβ)
    ((Nat.mul_le_mul_left 2 (elMix_rank U W _ _)).trans (elRank_bound hR hJ))

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elInteger_nat (n : ℕ) : elInteger (n:ℝ) := ⟨n,by simp⟩

lemma elInteger_pow {x : ℝ} (h : elInteger x) (n : ℕ) : elInteger (x^n) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k^n,Int.cast_pow _ _⟩

noncomputable def elDen (b d L K : ℕ) := (b:ℝ)^L * (d:ℝ)^K

lemma elDen_grid (hb : 1 < b) (hd : 0 < d) (a c : ℕ) (g : elBox L K) :
    elInteger (elDen b d L K * elZ a b ((c:ℝ)/d) g) := by
  let i := g.1.val
  let j := g.2.1.val
  let k := g.2.2.val
  have hj : j ≤ L := Nat.lt_succ_iff.mp g.2.1.isLt
  have hk : k ≤ K := Nat.lt_succ_iff.mp g.2.2.isLt
  apply Eq.mpr (congrArg elInteger (show elDen b d L K * elZ a b ((c:ℝ)/d) g =
      ((a^i*b^(L-j)*c^k*d^(K-k):ℕ):ℝ) from ?_)) (elInteger_nat _)
  change (b:ℝ)^L * (d:ℝ)^K * (((a:ℝ)^i / (b:ℝ)^j) * ((c:ℝ)/d)^k) = _
  push_cast
  rw [div_pow,show (b:ℝ)^L = (b:ℝ)^(L-j)*b^j by rw [←pow_add,Nat.sub_add_cancel hj],
    show (d:ℝ)^K = (d:ℝ)^(K-k)*d^k by rw [←pow_add,Nat.sub_add_cancel hk]]
  field_simp

lemma elDen_triple {ι : Type} {z : ι → ℝ} {e : ℝ}
    (h : ∀ i, elInteger (e*z i)) (i : elRows ι) :
    elInteger (e^3 * elMul z i) := by
  rw [elMul,show e^3 * (z i.1 * (z i.2.1*z i.2.2)) =
    (e*z i.1)*((e*z i.2.1)*(e*z i.2.2)) by ring]
  exact elInteger_mul (h _) (elInteger_mul (h _) (h _))

lemma elDen_mat {ι : Type} {z : ι → ℝ} {e : ℝ}
    (h : ∀ i, elInteger (e*z i)) (he : elInteger e)
    (u v : ι → ℕ) (i : elRows ι) (j : elCol P R) :
    elInteger (e^(3*R) * elMat u v z P R i j) := by
  let k := j.1.val
  have hk : k ≤ R := Nat.lt_succ_iff.mp j.1.isLt
  have hd : e^(3*R) * (elMul z i)^k = e^(3*(R-k))*(e^3 * elMul z i)^k := by
    rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← mul_add,Nat.sub_add_cancel hk]
  unfold elMat
  rw [mul_left_comm,hd]
  exact elInteger_mul (elInteger_mul (elInteger_nat _) (elInteger_nat _))
    (elInteger_mul (elInteger_pow he _) (elInteger_pow (elDen_triple h _) _))

lemma elDen_integer (hb : 1 < b) (hd : 0 < d)
    (a c n m : ℕ) (i : elRows (elBox L K)) (j : elCol P R) :
    elInteger ((elDen b d L K)^(3*R) * elExact a b n m L K P R ((c:ℝ)/d) i j) :=
  elDen_mat (elDen_grid hb hd a c)
    (elInteger_mul (elInteger_pow (elInteger_nat _) _) (elInteger_pow (elInteger_nat _) _))
    (elU n) (elV m) i j

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elChoose_exp (n m : ℕ) (h : ℝ) :
    (n.choose m : ℝ) ≤ Real.exp (n*Real.exp (-h) + m*h) := by
  by_cases hm : m ≤ n
  · have hh : Real.exp (-h)^m * ↑(n.choose m) ≤ (Real.exp (-h)+1)^n := by
      rw [add_pow]
      simpa only [one_pow,mul_one] using Finset.single_le_sum
        (f:=fun i => Real.exp (-h)^i * 1^(n-i) * ↑(n.choose i))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
    rw [add_comm,Real.exp_add,Real.exp_nat_mul (Real.exp (-h))]
    exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Real.add_one_le_exp _) _) (Real.exp_pos _).le)
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm),Nat.cast_zero]
  exact (Real.exp_pos _).le

lemma elChoose_size {x k : ℕ} (ht : 28*(L:ℝ)*R ≤ t)
    (hx : (x:ℝ) ≤ 6*L*Real.exp h) (hk : k ≤ D*L) (hd : D*h ≤ R) (hr : 1 ≤ R) :
    |(x.choose k : ℝ)| ≤ Real.exp (t/4) := by
  rw [Nat.abs_cast]
  apply (elChoose_exp x k h).trans
  rw [Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(h:ℝ))).le
  rw [mul_assoc,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',mul_one] at h1
  have h2 : (k:ℝ)*h ≤ (L:ℝ)*R := by
    exact_mod_cast (Nat.mul_le_mul_right h hk).trans
      (by rw [mul_comm D L,mul_assoc]; exact Nat.mul_le_mul_left _ hd)
  have h3 : (L:ℝ) ≤ (L:ℝ)*R := by
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)
  rw [Real.exp_neg]
  linarith only [h1,h2,h3,ht]

lemma elAdd_size {ι : Type} {u : ι → ℕ} (hu : ∀ i, u i ≤ L+n*K)
    (hn : (n:ℝ) ≤ H*Real.exp h) (hl : K*H = L) (i : elRows ι) :
    (elAdd u i:ℝ) ≤ 6*L*Real.exp h := by
  have h1 : (elAdd u i:ℝ) ≤ 3*(L+n*(K:ℝ)) := by
    exact_mod_cast (show elAdd u i ≤ 3*(L+n*K) by
      rw [elAdd]
      linarith only [hu i.1,hu i.2.1,hu i.2.2])
  have he : (K:ℝ)*H = L := by exact_mod_cast hl
  have h2 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) K)
  rw [← mul_assoc,he] at h2
  have h3 : (L:ℝ) ≤ L*Real.exp h := le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity))
  linarith only [h1,h2,h3]

lemma elU_size (hn : (n:ℝ) ≤ H*Real.exp h) (hl : K*H = L) (i : elRows (elBox L K)) :
    (elAdd (elU n) i:ℝ) ≤ 6*L*Real.exp h := by
  apply elAdd_size _ hn hl
  intro g
  exact Nat.add_le_add (Nat.lt_succ_iff.mp g.1.isLt)
    (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp g.2.2.isLt))

lemma elV_size (hm : (m:ℝ) ≤ H*Real.exp h) (hl : K*H = L) (i : elRows (elBox L K)) :
    (elAdd (elV m) i:ℝ) ≤ 6*L*Real.exp h := by
  apply elAdd_size _ hm hl
  intro g
  exact Nat.add_le_add (Nat.lt_succ_iff.mp g.2.1.isLt)
    (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp g.2.2.isLt))

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elLog_height (hd : 0 < d) (hd' : (d:ℝ) ≤ Real.exp H) :
    0 ≤ Real.log (d:ℝ) ∧ Real.log (d:ℝ) ≤ H := by
  refine ⟨Real.log_nonneg (by exact_mod_cast hd),?_⟩
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hd'

lemma elLog_ratio (hc : 0 < c) (hd : 0 < d) (hc' : (c:ℝ) ≤ Real.exp H)
    (hd' : (d:ℝ) ≤ Real.exp H) : |Real.log ((c:ℝ)/d)| ≤ H := by
  rw [Real.log_div (by positivity) (by positivity),abs_le]
  obtain ⟨h1,h2⟩ := elLog_height hc hc'
  obtain ⟨h3,h4⟩ := elLog_height hd hd'
  constructor <;> linarith

noncomputable def elCost (a b : ℕ) := |Real.log (a:ℝ)|+|Real.log (b:ℝ)|+2

lemma elCost_ge (a b : ℕ) : 2 ≤ elCost a b := by
  unfold elCost
  linarith only [abs_nonneg (Real.log (a:ℝ)),abs_nonneg (Real.log (b:ℝ))]

lemma elSize_den (hb : 1 < b) (hd : 0 < d) (hd' : (d:ℝ) ≤ Real.exp H)
    (hl : K*H = L) (ht : 6*elCost a b*L*R ≤ t) :
    elDen b d L K ^ (3*R) ≤ Real.exp t := by
  have hp : 0 < elDen b d L K := by unfold elDen; positivity
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  unfold elDen
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have he : (K:ℝ)*H = L := by exact_mod_cast hl
  have hh := mul_le_mul_of_nonneg_left (elLog_height hd hd').2 (Nat.cast_nonneg (α:=ℝ) K)
  rw [he] at hh
  have hc : Real.log (b:ℝ)+1 ≤ 2*elCost a b := by
    unfold elCost
    linarith only [le_abs_self (Real.log (b:ℝ)),abs_nonneg (Real.log (a:ℝ)),
      abs_nonneg (Real.log (b:ℝ))]
  have hh' : L*Real.log (b:ℝ)+K*Real.log (d:ℝ) ≤ 2*elCost a b*L := by
    linarith only [hh,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) L)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) R)]

lemma elSize_card (hd : D ≤ R) (hl : 1 ≤ L) (ht : 3*(L:ℝ)*R ≤ t) :
    Fintype.card (elCol (D*L) R) ≤ Real.exp t := by
  have hs (x : ℕ) (hx : x ≤ L*R) : (x:ℝ)+1 ≤ Real.exp (L*R) :=
    (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by exact_mod_cast hx))
  have h1 := hs R (by simpa using Nat.mul_le_mul_right R hl)
  have h2 := hs (D*L) (by rw [mul_comm D L]; exact Nat.mul_le_mul_left _ hd)
  simp only [elCol,Fintype.card_prod,Fintype.card_fin]
  push_cast at h2 ⊢
  apply (mul_le_mul h1 (mul_le_mul h2 h2 (by positivity) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

noncomputable def elForm (a b n m : ℕ) (r : ℝ) :=
  n*Real.log (a:ℝ)-m*Real.log (b:ℝ)-Real.log r

noncomputable def elW (a b n m : ℕ) (g : elBox L K) :=
  Real.log (a:ℝ)*elU n g - Real.log (b:ℝ)*elV m g

lemma elW_delta (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (n m : ℕ) (g : elBox L K) :
    elW a b n m g - Real.log (elZ a b r g) = g.2.2.val * elForm a b n m r := by
  rw [elW,elU,elV,elForm,elZ_log ha hb hr]
  push_cast
  ring

lemma elShift_size (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (hr' : |Real.log r| ≤ H) (hl : K*H = L) (g : elBox L K) :
    |Real.log (elZ a b r g)| ≤ (elCost a b - 1)*L := by
  rw [elZ_log ha hb hr]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  simp only [abs_mul,Nat.abs_cast]
  have hi : (g.1.val:ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp g.1.isLt
  have hj : (g.2.1.val:ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp g.2.1.isLt
  have hk : (g.2.2.val:ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp g.2.2.isLt
  have he : (K:ℝ)*H = L := by exact_mod_cast hl
  have h1 := mul_le_mul_of_nonneg_right hi (abs_nonneg (Real.log (a:ℝ)))
  have h2 := mul_le_mul_of_nonneg_right hj (abs_nonneg (Real.log (b:ℝ)))
  have h3 := mul_le_mul hk hr' (abs_nonneg _) (by positivity)
  unfold elCost
  linarith only [h1,h2,h3,he]

lemma elW_size (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (hr' : |Real.log r| ≤ H) (hl : K*H = L) (hk : K ≤ L)
    (he : |elForm a b n m r| ≤ 1) (g : elBox L K) :
    |elW a b n m g| ≤ elCost a b * L := by
  have h1 := elShift_size ha hb hr hr' hl g
  have h2 : (g.2.2.val:ℝ) ≤ L :=
    by exact_mod_cast (Nat.lt_succ_iff.mp g.2.2.isLt).trans hk
  have h3 := mul_le_mul h2 he (abs_nonneg _) (by positivity)
  have he' := elW_delta ha hb hr n m g
  rw [sub_eq_iff_eq_add.mp he']
  apply (abs_add_le _ _).trans
  rw [abs_mul,Nat.abs_cast]
  linarith only [h1,h3]

lemma elTriple_size {x y z u : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ u) (hz : |z| ≤ u) :
    |x+(y+z)| ≤ 3*u := by
  apply (abs_add_le _ _).trans
  linarith only [hx,hy,hz,abs_add_le y z]

lemma elTriple_delta {x y z p q r u : ℝ}
    (hx : |x-p| ≤ u) (hy : |y-q| ≤ u) (hz : |z-r| ≤ u) :
    |(x+(y+z))-(p+(q+r))| ≤ 3*u := by
  rw [show (x+(y+z))-(p+(q+r)) = x-p+((y-q)+(z-r)) by ring]
  exact elTriple_size hx hy hz

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elTriple_times {x : ℝ} (hx : |x| ≤ 3*(elCost a b*L))
    (ht : 6*elCost a b*L*R ≤ t) (hk : K ≤ R) :
    |K*x| ≤ t/2 := by
  rw [abs_mul,Nat.abs_cast]
  have hc : 0 ≤ elCost a b := by linarith only [elCost_ge a b]
  have hk' : (K:ℝ) ≤ R := by exact_mod_cast hk
  linarith only [ht,mul_le_mul hk' hx (abs_nonneg _) (by positivity)]

lemma elTriple_error {x y : ℝ} (he : |x-y| ≤ 3*(L*Real.exp (-100*t)))
    (ht : 28*(L:ℝ)*R ≤ t) (hk : K ≤ R) :
    |K*x-K*y| ≤ Real.exp (-50*t) := by
  rw [← mul_sub,abs_mul,Nat.abs_cast]
  have hk' : (K:ℝ) ≤ R := by exact_mod_cast hk
  apply (mul_le_mul hk' he (abs_nonneg _) (by positivity)).trans
  rw [show (R:ℝ)*(3*(L*Real.exp (-100*t))) = 3*L*R*Real.exp (-100*t) by ring,
    ← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  linarith only [ht,show 0 ≤ (L:ℝ)*R by positivity,Real.add_one_le_exp (-50*t - -100*t)]

lemma elScale3 (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (hr' : |Real.log r| ≤ H) (hl : K*H = L) (hk : K ≤ L)
    (he : |elForm a b n m r| ≤ Real.exp (-100*t)) (ht0 : 1 ≤ t)
    (ht : 6*elCost a b*L*R ≤ t) (ht' : 28*(L:ℝ)*R ≤ t)
    (i : elRows (elBox L K)) (k : ℕ) (hkr : k ≤ R) :
    let w := Real.log (a:ℝ)*(elAdd (elU n) i:ℝ)-Real.log (b:ℝ)*(elAdd (elV m) i:ℝ)
    |k*Real.log (elMul (elZ a b r) i)| ≤ t/2 ∧ |k*w| ≤ t/2 ∧
      |k*Real.log (elMul (elZ a b r) i) - k*w| ≤ Real.exp (-50*t) := by
  intro w
  have he' : |elForm a b n m r| ≤ 1 :=
    he.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hz (g : elBox L K) : |Real.log (elZ a b r g)| ≤ elCost a b*L := by
    apply (elShift_size ha hb hr hr' hl g).trans
    linarith only [Nat.cast_nonneg (α:=ℝ) L]
  have hw := elW_size ha hb hr hr' hl hk he'
  have hd (g : elBox L K) :
      |Real.log (elZ a b r g)-elW a b n m g| ≤ L*Real.exp (-100*t) := by
    rw [abs_sub_comm,elW_delta ha hb hr,abs_mul,Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast (Nat.lt_succ_iff.mp g.2.2.isLt).trans hk)
      he (abs_nonneg _) (by positivity)
  have hew : w = elW a b n m i.1+(elW a b n m i.2.1+elW a b n m i.2.2) := by
    simp only [w,elW,elAdd]
    push_cast
    ring
  have hp := elZ_pos (L:=L) (K:=K) ha hb hr
  rw [hew,elMul,Real.log_mul (hp _).ne' (mul_pos (hp _) (hp _)).ne',
    Real.log_mul (hp _).ne' (hp _).ne']
  exact ⟨elTriple_times (elTriple_size (hz _) (hz _) (hz _)) ht hkr,
    elTriple_times (elTriple_size (hw _) (hw _) (hw _)) ht hkr,
    elTriple_error (elTriple_delta (hd _) (hd _) (hd _)) ht' hkr⟩

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elTriple_pos (ha : 1 < a) (hb : 1 < b) {r : ℝ} (hr : 0 < r)
    (i : elRows (elBox L K)) : 0 < elMul (elZ a b r) i :=
  mul_pos (elZ_pos ha hb hr _) (mul_pos (elZ_pos ha hb hr _) (elZ_pos ha hb hr _))

lemma elContradiction (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    (hc : 0 < c) (hd : 0 < d) (hc' : (c:ℝ) ≤ Real.exp H) (hd' : (d:ℝ) ≤ Real.exp H)
    (hn : (n:ℝ) ≤ H*Real.exp h) (hm : (m:ℝ) ≤ H*Real.exp h)
    (hH : 1 ≤ H) (hh : 1 ≤ h) (hD : 0 < D) (hR : 100 ≤ R)
    (hl : elWidth D R * H = L) (hr : D*h ≤ R) (hJ : 100*J ≤ D*L*R)
    (ht : 6*elCost a b*L*R ≤ t) (ht' : 28*(L:ℝ)*R ≤ t) (hj : 100*t ≤ J)
    (hmax : L < max n m) (hs : elNoShort D L n m)
    (he : |elForm a b n m ((c:ℝ)/d)| ≤ Real.exp (-100*t)) : False := by
  have hr' : 0 < R := by omega
  have hr'' : 0 < (c:ℝ)/d := by positivity
  have hk : elWidth D R ≤ L := by
    rw [← hl]
    simpa using Nat.mul_le_mul_left (elWidth D R) hH
  have hl' : 0 < L := lt_of_lt_of_le (elWidth_bound hD hr').2.2 hk
  have hdR : D ≤ R := (show D ≤ D*h by simpa using Nat.mul_le_mul_left D hh).trans hr
  have ht0 : 1 ≤ t := le_trans (by exact_mod_cast (show 0 < 28*L*R by positivity)) ht'
  have hb' : Real.log (b:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hb)).ne'
  apply elNoApprox (Real.log (a:ℝ)) hb'
    (ι:=elBox L (elWidth D R)) (u:=elU n) (v:=elV m) (z:=elZ a b ((c:ℝ)/d))
    (P:=D*L) (R:=R) (J:=J) (κ:=elDen b d L (elWidth D R)^(3*R))
    (elDen_integer hb hd a c n m) (elExact_full ha hb hi hr'' hD hr' hk hmax hs)
    (fun i _ h => elChoose_size ht' (elU_size hn hl i) h hr hr')
    (fun i _ h => elChoose_size ht' (elV_size hm hl i) h hr hr')
    (elTriple_pos ha hb hr'')
    (elScale3 ha hb hr'' (elLog_ratio hc hd hc' hd') hl hk he ht0 ht ht')
    (elSize_card hdR hl' (by linarith only [ht',show 0 ≤ (L:ℝ)*R by positivity]))
    (by unfold elDen; positivity) (elSize_den hb hd hd' hl ht) ht0 hj hR hJ

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elLog_expForm (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hd : 0 < d)
    (n m : ℕ) :
    Real.exp (elForm a b n m ((c:ℝ)/d)) = (a:ℝ)^n*d/((b:ℝ)^m*c) := by
  rw [elForm,Real.exp_sub,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by positivity),Real.exp_log (by positivity),Real.exp_log (by positivity)]
  field_simp

lemma elTrivial_diff {x : ℝ} (hx : x ≠ 0) (hx' : |x| ≤ 1) {y : ℝ}
    (hy : 0 < y) (ht : y ≤ Real.exp t) (h : elInteger (y*Real.exp x))
    (h' : elInteger y) : Real.exp (-(t+1)) ≤ |x| := by
  have he : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
  have hi : elInteger (y*(Real.exp x-1)) := by
    rw [mul_sub,mul_one]
    exact elInteger_sub h h'
  have hu := elExp_diff (le_trans (le_abs_self x) hx') (show (0:ℝ) ≤ 1 by norm_num)
  rw [Real.exp_zero,sub_zero] at hu
  rw [show -(t+1) = -t-1 by ring,Real.exp_sub,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (elInteger_gap hi he hy ht).trans hu

lemma elTrivial (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hd : 0 < d)
    (hc' : (c:ℝ) ≤ Real.exp H)
    (he : elForm a b n m ((c:ℝ)/d) ≠ 0) (he' : |elForm a b n m ((c:ℝ)/d)| ≤ 1) :
    Real.exp (-(m*Real.log (b:ℝ)+H+1)) ≤ |elForm a b n m ((c:ℝ)/d)| := by
  apply elTrivial_diff he he' (y:=(b:ℝ)^m*c) (by positivity)
  · rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
    exact mul_le_mul_of_nonneg_left hc' (by positivity)
  · rw [elLog_expForm ha hb hc hd,mul_div_cancel₀ _ (by positivity)]
    exact elInteger_mul (elInteger_pow (elInteger_nat _) _) (elInteger_nat _)
  exact elInteger_mul (elInteger_pow (elInteger_nat _) _) (elInteger_nat _)

lemma elForm_small {r : ℝ} (hr : |Real.log r| ≤ H) (hH : 1 ≤ H) (hl : H ≤ L)
    (he : |elForm a b n m r| ≤ 1) : |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| ≤ 2*L := by
  have h : n*Real.log (a:ℝ)-m*Real.log (b:ℝ) = elForm a b n m r+Real.log r := by
    rw [elForm,sub_add_cancel]
  rw [h]
  apply (abs_add_le _ _).trans
  linarith only [hr,he,show (1:ℝ) ≤ H by exact_mod_cast hH,show (H:ℝ) ≤ L by exact_mod_cast hl]

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

def elSlopeGuard (a b C D : ℕ) : Prop :=
  ∀ n m L : ℕ, C*L < max n m →
    |n*Real.log (a:ℝ)-m*Real.log (b:ℝ)| ≤ 2*L → elNoShort D L n m

lemma elMain {N : ℝ} {C : ℕ} (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    (hc : 0 < c) (hd : 0 < d) (hc' : (c:ℝ) ≤ Real.exp H) (hd' : (d:ℝ) ≤ Real.exp H)
    (hn : (n:ℝ) ≤ H*Real.exp h) (hm : (m:ℝ) ≤ H*Real.exp h) (hH : 1 ≤ H) (hh : 1 ≤ h)
    (hD : 0 < D) (hR : 100 ≤ R) (hl : elWidth D R * H = L)
    (hr : D*h ≤ R) (hJ : 100*J ≤ D*L*R) (ht : 6*elCost a b*L*R ≤ t)
    (ht' : 28*(L:ℝ)*R ≤ t) (hj : 100*t ≤ J)
    (hC : 1 ≤ C) (hguard : elSlopeGuard a b C D)
    (hN : 100*t ≤ N) (hN' : C*L*Real.log (b:ℝ)+H+1 ≤ N)
    (he : elForm a b n m ((c:ℝ)/d) ≠ 0) :
    Real.exp (-N) ≤ |elForm a b n m ((c:ℝ)/d)| := by
  by_contra! hsmall
  have hp : 0 ≤ t := (show 0 ≤ 28*(L:ℝ)*R by positivity).trans ht'
  have he' : |elForm a b n m ((c:ℝ)/d)| ≤ 1 :=
    hsmall.le.trans (Real.exp_le_one_iff.mpr (by linarith only [hN,hp]))
  by_cases hmax : max n m ≤ C*L
  · have hm' : (m:ℝ) ≤ (C:ℝ)*L := by exact_mod_cast (le_max_right _ _).trans hmax
    apply hsmall.not_ge
    apply le_trans _ (elTrivial ha hb hc hd hc' he he')
    rw [Real.exp_le_exp]
    linarith only [hN',mul_le_mul_of_nonneg_right hm'
      (Real.log_nonneg (show 1 ≤ (b:ℝ) by exact_mod_cast hb.le))]
  have hL : H ≤ L := by
    rw [← hl]
    simpa using Nat.mul_le_mul_right H (elWidth_bound hD (by omega : 0 < R)).2.2
  have hs := hguard n m L (lt_of_not_ge hmax)
    (elForm_small (elLog_ratio hc hd hc' hd') hH hL he')
  have hL' : L ≤ C*L := by simpa using Nat.mul_le_mul_right L hC
  exact elContradiction ha hb hi hc hd hc' hd' hn hm hH hh hD hR hl hr hJ ht ht' hj
    (lt_of_le_of_lt hL' (lt_of_not_ge hmax)) hs
    (hsmall.le.trans (Real.exp_le_exp.mpr (by linarith only [hN])))

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elParam_bound {C B : ℕ} (hb : 1 < b) (hD : 0 < D) (hh : 1 ≤ h) (hH : 1 ≤ H)
    (hB : 100*(A:ℝ)*D+C*Real.log (b:ℝ)+2 ≤ B) (hR : R = D*h)
    (hl : elWidth D R * H = L) :
    100*(A*(L:ℝ)*R) ≤ (B:ℝ)*elWidth D D*H*(h:ℝ)^3 ∧
    C*L*Real.log (b:ℝ)+H+1 ≤ (B:ℝ)*elWidth D D*H*(h:ℝ)^3 := by
  have he : (B:ℝ)*elWidth D D*H*(h:ℝ)^3 = B*L*(h:ℝ) := by
    rw [← hl,hR,elWidth,elWidth]
    push_cast
    ring
  have h1 : H ≤ L := by
    rw [← hl]
    simpa using Nat.mul_le_mul_right H (elWidth_bound hD (by rw [hR]; positivity : 0 < R)).2.2
  have h2 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have h3 : (H:ℝ) ≤ L := by exact_mod_cast h1
  have h4 : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg (by exact_mod_cast hb.le)
  have h5 : 100*(A:ℝ)*D ≤ B := by linarith only [hB, show 0 ≤ C*Real.log (b:ℝ) by positivity]
  have h6 : C*Real.log (b:ℝ)+2 ≤ B :=
    by linarith only [hB,show 0 ≤ 100*(A:ℝ)*D by positivity]
  rw [he,hR,Nat.cast_mul]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h5 (show 0 ≤ L*(h:ℝ) by positivity)]
  have he' : (B:ℝ)*L ≤ B*L*(h:ℝ) :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hh)
  linarith only [h2,h3,he',mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α:=ℝ) L)]

lemma elParam_main {C B : ℕ} (ha : 1 < a) (hb : 1 < b) (hi : elIndependent a b)
    (hA : 28 ≤ A) (hA' : 6*elCost a b ≤ A) (hD : D = 10000*A)
    (hC : 1 ≤ C) (hguard : elSlopeGuard a b C D)
    (hB : 100*(A:ℝ)*D+C*Real.log (b:ℝ)+2 ≤ B)
    (hc : 0 < c) (hd : 0 < d) (hc' : (c:ℝ) ≤ Real.exp H) (hd' : (d:ℝ) ≤ Real.exp H)
    (hn : (n:ℝ) ≤ H*Real.exp h) (hm : (m:ℝ) ≤ H*Real.exp h) (hH : 1 ≤ H) (hh : 1 ≤ h)
    (he : elForm a b n m ((c:ℝ)/d) ≠ 0) :
    Real.exp (-(B*elWidth D D*H*(h:ℝ)^3)) ≤ |elForm a b n m ((c:ℝ)/d)| := by
  let R := D*h
  let L := elWidth D R * H
  have hd0 : 0 < D := by omega
  have hr : 100 ≤ R := by
    have hh' : D ≤ R := by simpa [R] using Nat.mul_le_mul_left D hh
    omega
  obtain ⟨h1,h2⟩ := elParam_bound (L:=L) (R:=R) hb hd0 hh hH hB rfl rfl
  have h3 : 100*(100*A*L*R) ≤ D*L*R := by rw [hD]; exact le_of_eq (by ring)
  have h4 : (28:ℝ) ≤ A := by exact_mod_cast hA
  exact elMain ha hb hi hc hd hc' hd' hn hm hH hh hd0 hr rfl le_rfl h3
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity))
    (by dsimp only [L,R]; push_cast; exact le_of_eq (by ring)) hC hguard h1 h2 he

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

theorem elRelative (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n m H h c d : ℕ, 1 ≤ H → 1 ≤ h → 0 < c → 0 < d →
      (c:ℝ) ≤ Real.exp H → (d:ℝ) ≤ Real.exp H →
      (n:ℝ) ≤ H*Real.exp h → (m:ℝ) ≤ H*Real.exp h →
      elForm a b n m ((c:ℝ)/d) ≠ 0 →
      Real.exp (-(C*H*(h:ℝ)^3)) ≤ |elForm a b n m ((c:ℝ)/d)| := by
  have hi' := elIndependent_nat ha hb hi
  obtain ⟨A,hA⟩ := exists_nat_gt (max 28 (6*elCost a b))
  have ha0 : 28 ≤ A := by exact_mod_cast ((le_max_left _ _).trans hA.le)
  let D := 10000*A
  obtain ⟨C,hC,hguard⟩ := elShort_exists hi' D
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (100*(A:ℝ)*D+C*Real.log (b:ℝ)+2))
  have hb0 : 1 ≤ B := by exact_mod_cast ((le_max_left _ _).trans hB.le)
  have hd0 : 0 < D := by unfold D; positivity
  have hk0 := (elWidth_bound hd0 hd0).2.2
  refine ⟨B*elWidth D D,show 0 < B*elWidth D D by positivity,?_⟩
  intro n m H h c d hH hh hc hd hc' hd' hn hm he
  rw [Nat.cast_mul]
  exact elParam_main ha hb hi' ha0 ((le_max_right _ _).trans hA.le) rfl hC hguard
    ((le_max_right _ _).trans hB.le) hc hd hc' hd' hn hm hH hh he

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elPrime_pair (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ p q, a.factorization q * b.factorization p < a.factorization p * b.factorization q := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hp' := hp.factorization_pos_of_dvd (show a ≠ 0 by omega) hpa
  have hq' := hq.factorization_pos_of_dvd (show b ≠ 0 by omega) hqb
  by_contra! h
  have hb' : 0 < b.factorization p := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos hp' hq') (h p q))
  apply hi _ _ hb' hp'
  apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
  intro r
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rw [mul_comm (b.factorization p)]
  exact Nat.le_antisymm (h r p) (h p r)

lemma elPrime_small (hc : 0 < c) (hc' : c ≤ 2^h) (p : ℕ) :
    c.factorization p ≤ h := by
  by_cases hp : Nat.Prime p
  · have hh : p^(c.factorization p) ∣ c := (hp.pow_dvd_iff_le_factorization hc.ne').mpr le_rfl
    apply (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp
    exact (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd hc hh).trans hc')
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

lemma elPrime_sizes (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hd : 0 < d)
    (hd' : d ≤ 2^h) (he : c*a^n = d*b^m) (p : ℕ) :
    n*a.factorization p ≤ m*b.factorization p + h := by
  have hh := congrArg (fun x : ℕ => x.factorization p) he
  simp only [Nat.factorization_mul hc.ne' (by positivity : a^n ≠ 0),
    Nat.factorization_mul hd.ne' (by positivity : b^m ≠ 0),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
  have := elPrime_small hd hd' p
  omega

lemma elPrime_combine (h1 : n*a ≤ m*b+h) (h2 : m*d ≤ n*c+h) (he : c*b < a*d) :
    n ≤ (d+b)*h := by
  have h3 := Nat.mul_le_mul_right d h1
  have h4 := Nat.mul_le_mul_right b h2
  have h5 := Nat.mul_le_mul_left n (show c*b+1 ≤ a*d from he)
  linarith only [h3,h4,h5]

lemma elDistinct (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n m h c d : ℕ, C*h < n+m → 0 < c → 0 < d →
      c ≤ 2^h → d ≤ 2^h → c*a^n ≠ d*b^m := by
  obtain ⟨p,q,hpq⟩ := elPrime_pair ha hb hi
  refine ⟨b.factorization q+b.factorization p+(a.factorization p+a.factorization q)+1,
    by omega,?_⟩
  intro n m h c d hnm hc hd hc' hd' he
  have h1 := elPrime_sizes ha hb hc hd hd' he
  have h2 := elPrime_sizes hb ha hd hc hc' he.symm
  have h3 := elPrime_combine (h1 p) (h2 q) hpq
  have h4 := elPrime_combine (h2 q) (h1 p) (by
    rw [mul_comm (b.factorization p),mul_comm (b.factorization q)]
    exact hpq)
  linarith only [h3,h4,hnm,Nat.zero_le h]

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

lemma elExp_lower {x : ℝ} (ht : 0 ≤ t) (hx : Real.exp (-t) ≤ |x|) :
    Real.exp (-t) ≤ 2*|Real.exp x-1| := by
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp] at hx
    linarith only [hx,hp,Real.add_one_le_exp x,le_abs_self (Real.exp x-1)]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  rw [abs_of_nonpos hn] at hx
  rcases le_total (Real.exp x) (1/2) with h1|h1
  · have hh : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith only [hh,h1,neg_le_abs (Real.exp x-1)]
  have hh := mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hn)
  linarith only [he,hh,hx,neg_le_abs (Real.exp x-1)]

lemma elBase_two (h : ℕ) : (2:ℝ)^h ≤ Real.exp h := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he h

lemma elExp_two (h : ℕ) : Real.exp h ≤ (2:ℝ)^(2*h) := by
  rw [← Real.exp_log (by positivity : 0 < (2:ℝ)^(2*h)),Real.log_pow,Real.exp_le_exp]
  push_cast
  have h2 : (1:ℝ) ≤ 2*Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) h)]

lemma elDist_lower {U V k : ℕ} {x : ℝ} (hx : Real.exp x*V = (U:ℝ))
    (hk : Real.exp (-(k:ℝ)) ≤ |x|) : V ≤ 2^(2*k+1)*Nat.dist U V := by
  have he := elExp_lower (Nat.cast_nonneg (α:=ℝ) k) hk
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)] at he
  have ht := le_trans he (mul_le_mul_of_nonneg_left (elExp_two k) (by positivity))
  have hh := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) V)
  rw [one_mul,show 2*|Real.exp x-1| *2^(2*k)*V = 2^(2*k+1)*(|Real.exp x-1| *V) by ring,
    erDist hx] at hh
  exact_mod_cast hh

lemma elRatio_eq (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hd : 0 < d)
    (n m : ℕ) : Real.exp (elForm a b n m ((d:ℝ)/c)) * ((d*b^m:ℕ):ℝ) = ((c*a^n:ℕ):ℝ) := by
  rw [elLog_expForm ha hb hd hc]
  push_cast
  field_simp

lemma elRatio_ne (ha : 1 < a) (hb : 1 < b) (hc : 0 < c) (hd : 0 < d)
    (he : c*a^n ≠ d*b^m) : elForm a b n m ((d:ℝ)/c) ≠ 0 := by
  intro h
  have hh := elRatio_eq ha hb hc hd n m
  rw [h,Real.exp_zero,one_mul] at hh
  exact he (Nat.cast_injective hh.symm)

end
end

section

open Finset
section
variable {L K D R P n m a b c d H h J A : ℕ} {t : ℝ}

def elGap (a b : ℕ) : Prop :=
  ∃ E : ℕ, 1 ≤ E ∧
    ∀ n m H h c d : ℕ, 1 ≤ H → 1 ≤ h → E*H ≤ n+m → n+m ≤ H*2^h →
      0 < c → c ≤ 2^H → 0 < d → d ≤ 2^H →
      d*b^m ≤ 2^(E*H*h^3)*Nat.dist (c*a^n) (d*b^m)

lemma elHeight_cast (hc : c ≤ 2^H) : (c:ℝ) ≤ Real.exp H :=
  le_trans (by exact_mod_cast hc) (elBase_two H)

lemma elExponent_cast (hn : n ≤ H*2^h) : (n:ℝ) ≤ H*Real.exp h :=
  le_trans (by exact_mod_cast hn) (mul_le_mul_of_nonneg_left (elBase_two h) (by positivity))

theorem elRelativeGap (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) : elGap a b := by
  obtain ⟨C,hC,hc'⟩ := elRelative ha hb hi
  obtain ⟨B,hB,hb'⟩ := elDistinct ha hb hi
  refine ⟨2*C+B+1,by omega,?_⟩
  intro n m H h c d hH hh hs hl hc hch hd hdh
  have h0 : B*H < n+m := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hH) hs
  have h1 := hb' n m H c d h0 hc hd hch hdh
  have h2 := hc' n m H h d c hH hh hd hc (elHeight_cast hdh) (elHeight_cast hch)
    (elExponent_cast ((Nat.le_add_right n m).trans hl))
    (elExponent_cast ((Nat.le_add_left m n).trans hl)) (elRatio_ne ha hb hc hd h1)
  have h3 := elDist_lower (k:=C*H*h^3) (elRatio_eq ha hb hc hd n m) (by push_cast; exact h2)
  apply h3.trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h4 : 0 < H*h^3 := by positivity
  linarith only [h4,Nat.zero_le (B*H*h^3)]

theorem elAbsoluteGap (ha : 1 < a) (hb : 1 < b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ i j w p q : ℕ, E*(w+1) ≤ i+j →
      0 < p → p ≤ 2^w → 0 < q → q ≤ 2^w →
      q*b^j ≤ 2^(E*(w+1)*(Nat.log 2 (2+i+j)+1)^3) * Nat.dist (p*a^i) (q*b^j) := by
  obtain ⟨E,hE,he⟩ := elRelativeGap ha hb hi
  refine ⟨E,hE,?_⟩
  intro i j w p q h hp hp' hq hq'
  apply he i j _ _ p q (by omega) (by omega) h _ hp _ hq _
  · have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+i+j)
    have h1 : i+j ≤ 2^(Nat.log 2 (2+i+j)+1) := by omega
    exact h1.trans (by simp)
  · exact hp'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact hq'.trans (Nat.pow_le_pow_right (by decide) (by omega))

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

theorem epf_height_gap (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) : epfHeightGap a b :=
  elAbsoluteGap ha hb hi

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def epfPairWitness (a b t h k : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≤ 2^h ∧ y ≤ 2^h ∧
   2^k * Nat.dist (epfQ a t*y) (epfQ b t*x) ≤ epfQ a t*y

lemma epfQIdx_diff_upper (hb : 2 ≤ b) (h : u ≤ v) :
    epfQIdx b v - epfQIdx b u ≤ v-u := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hh := epfQIdx_succ hb v
    omega

lemma epfQIdx_diff_lower (hb : 2 ≤ b) (h : u ≤ v) :
    v-u ≤ b*(epfQIdx b v - epfQIdx b u+1) := by
  let i := epfQIdx b v - epfQIdx b u
  have hh : 2^v ≤ 2^(u+b*(i+1)) := by
    apply (epfQ_ge hb v).trans
    rw [epfQ_ratio b h,pow_add,pow_mul]
    apply (Nat.mul_le_mul_right (b^i) (epfQ_lt hb u).le).trans
    rw [mul_comm b (2^u),mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  dsimp only [i] at he
  omega

lemma epfPair_cross {P Q X Y x y C A D : ℕ} (hP : 0 < P)
    (h1 : C * Nat.dist (P*y) (Q*x) ≤ P*y)
    (h2 : C * Nat.dist (P*A*Y) (Q*D*X) ≤ P*A*Y) :
    C * Nat.dist (x*Y*A) (X*y*D) ≤ x*Y*A + X*y*D := by
  have h3 := Nat.mul_le_mul_right (D*X) h1
  have h4 := Nat.mul_le_mul_right x h2
  rw [mul_assoc,← Nat.dist_mul_right,show P*y*(D*X) = P*(X*y*D) by ring] at h3
  rw [mul_assoc,← Nat.dist_mul_right,show P*A*Y*x = P*(x*Y*A) by ring,
    show Q*D*X*x = Q*x*(D*X) by ring] at h4
  have ht : Nat.dist (P*(x*Y*A)) (P*(X*y*D)) ≤
      Nat.dist (P*(x*Y*A)) (Q*x*(D*X)) + Nat.dist (P*(X*y*D)) (Q*x*(D*X)) := by
    unfold Nat.dist
    omega
  have hh := Nat.mul_le_mul_left C ht
  rw [Nat.dist_mul_left,mul_add C] at hh
  apply Nat.le_of_mul_le_mul_left _ hP
  rw [mul_left_comm P C,mul_add P]
  exact hh.trans (Nat.add_le_add h4 h3)

lemma epfPair_end {U V L : ℕ} (hv : 0 < V)
    (h1 : 2^k * Nat.dist U V ≤ U+V)
    (h2 : V ≤ 2^L * Nat.dist U V) (hk : L+2 ≤ k) : False := by
  have h3 : U ≤ V + Nat.dist U V := by unfold Nat.dist; omega
  have hh := (Nat.mul_le_mul_right (Nat.dist U V)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans h1
  rw [pow_add] at hh
  have he : Nat.dist U V ≤ 2^L * Nat.dist U V :=
    by simpa using Nat.mul_le_mul_right (Nat.dist U V) (Nat.two_pow_pos L)
  linarith only [hv,h2,h3,hh,he]

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma epfPair_fallback (ha : 2 ≤ a) (hb : 2 ≤ b) (hi : elGap a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u v H h k : ℕ, 1 ≤ H → 1 ≤ h →
      C*H ≤ v-u → v-u ≤ H*2^h → C*H*h^3 ≤ k →
      epfPairWitness a b u H k → epfPairWitness a b v H k → False := by
  obtain ⟨E,hE,hgap⟩ := hi
  let C := a*(2*E+1)+(2*E+2)
  have hc : 1 ≤ C := by unfold C; omega
  refine ⟨C,hc,?_⟩
  intro u v H h k hH hh hs ht hk h1 h2
  have huv : u ≤ v := by
    have := Nat.mul_pos hc hH
    omega
  let i := epfQIdx a v - epfQIdx a u
  let j := epfQIdx b v - epfQIdx b u
  have h3 : E*(2*H) ≤ i+j := by
    have hm : a*(2*E+1)*H ≤ v-u :=
      le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hs
    have hm' := hm.trans (epfQIdx_diff_lower ha huv)
    rw [mul_assoc] at hm'
    have h := Nat.le_of_mul_le_mul_left hm' (by omega)
    dsimp only [i]
    linarith only [h,hH,Nat.zero_le j]
  have h4 : i+j ≤ 2*H*2^h := by
    have hui : i ≤ H*2^h := (epfQIdx_diff_upper ha huv).trans ht
    have huj : j ≤ H*2^h := (epfQIdx_diff_upper hb huv).trans ht
    linarith only [hui,huj]
  have h5 : E*(2*H)*h^3+2 ≤ k := by
    have hm : 2*E+2 ≤ C := Nat.le_add_left _ _
    have hm' := Nat.mul_le_mul_right (H*h^3) hm
    have hh' : 0 < H*h^3 := by positivity
    linarith only [hm',hh',hk]
  obtain ⟨x,y,hx,hy,hx',hy',h6⟩ := h1
  obtain ⟨X,Y,hX,hY,hX',hY',h7⟩ := h2
  rw [epfQ_ratio a huv,epfQ_ratio b huv] at h7
  have h8 : 2^k * Nat.dist (x*Y*a^i) (X*y*b^j) ≤ x*Y*a^i + X*y*b^j :=
    epfPair_cross (epfQ_pos ha u) h6 h7
  have h9 := hgap i j (2*H) h (x*Y) (X*y) (by omega) hh h3 h4 (by positivity)
    (by rw [two_mul,pow_add]; exact Nat.mul_le_mul hx' hY') (by positivity)
    (by rw [two_mul,pow_add]; exact Nat.mul_le_mul hX' hy')
  exact epfPair_end (by positivity) h8 h9 h5

lemma epfPair_fallback_nat (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u v H h k : ℕ, 1 ≤ H → 1 ≤ h →
      C*H ≤ v-u → v-u ≤ H*2^h → C*H*h^3 ≤ k →
      epfPairWitness a b u H k → epfPairWitness a b v H k → False :=
  epfPair_fallback ha hb (elRelativeGap ha hb hi)

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def epfNear (q : ℕ) (x : ℝ) (H k : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ 2^H ∧ (2:ℝ)^(k+2) * |q*x-n| ≤ q*x

lemma epfNear_half {q n : ℕ} (h : (2:ℝ)^(k+2) * |q*x-n| ≤ q*x) :
    2*|q*x-n| ≤ q*x := by
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ k+2))
    (abs_nonneg _)

lemma epfNear_of {q H : ℕ} (hq : 0 < q) (hx : x ≠ 0)
    (hu : 2*q*|x| ≤ (2:ℝ)^H) {z : ℤ}
    (he : (2:ℝ)^(k+2) * |q*x-z| ≤ q*|x|) : epfNear q |x| H k := by
  have he' : (2:ℝ)^(k+2) * |q*|x| - (z.natAbs:ℝ)| ≤ q*|x| := by
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs] using
      abs_abs_sub_abs_le_abs_sub (q*x) (z:ℝ)
  have hh := epfNear_half he'
  have hp : (0:ℝ) < q*|x| := mul_pos (by positivity) (abs_pos.mpr hx)
  have h1 : (0:ℝ) < z.natAbs := by
    linarith only [hh,hp,le_abs_self (q*|x| - (z.natAbs:ℝ))]
  have h2 : (z.natAbs:ℝ) ≤ 2^H := by
    linarith only [hh,hp,hu,neg_le_abs (q*|x| - (z.natAbs:ℝ))]
  exact ⟨z.natAbs,by exact_mod_cast h1,by exact_mod_cast h2,he'⟩

lemma epfNat_dist_real (n m : ℕ) : (Nat.dist n m:ℝ) = |(n:ℝ)-m| := by
  rcases Nat.le_total n m with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma epfNear_ratio {A D X Y : ℕ}
    (h1 : (2:ℝ)^(k+2) * |A*x-X| ≤ A*x) (h2 : (2:ℝ)^(k+2) * |D*x-Y| ≤ D*x) :
    2^k * Nat.dist (A*Y) (D*X) ≤ A*Y := by
  have h3 := epfNear_half h2
  have h4 : (D:ℝ)*x ≤ 2*Y := by
    linarith only [h3,le_abs_self (D*x-(Y:ℝ))]
  have he : |(A:ℝ)*Y-D*X| ≤ D*|A*x-X|+A*|D*x-Y| := by
    rw [show (A:ℝ)*Y-D*X = D*(A*x-X) - A*(D*x-Y) by ring]
    simpa only [abs_mul,Nat.abs_cast] using abs_sub ((D:ℝ)*(A*x-X)) (A*(D*x-Y))
  rw [pow_add] at h1 h2
  have h5 : (2:ℝ)^k * |(A:ℝ)*Y-D*X| ≤ A*Y := by
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) A),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) A)]
  have he' : (2:ℝ)^k * (Nat.dist (A*Y) (D*X):ℝ) ≤ A*Y := by
    rw [epfNat_dist_real]
    push_cast
    exact h5
  exact_mod_cast he'

lemma epfNear_pair {H : ℕ}
    (h1 : epfNear (epfQ a t) x H k) (h2 : epfNear (epfQ b t) x H k) :
    epfPairWitness a b t H k := by
  obtain ⟨X,hX,hX',h1⟩ := h1
  obtain ⟨Y,hY,hY',h2⟩ := h2
  exact ⟨X,Y,hX,hY,hX',hY',epfNear_ratio h1 h2⟩

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def epfPrev (W : Finset ℕ) (u : ℕ) : ℕ := (W.filter (· < u)).sup id

def epfGapLen (W : Finset ℕ) (u : ℕ) : ℕ := u - epfPrev W u

def epfStrip (W : Finset ℕ) (u v : ℕ) : Finset ℕ :=
  W.filter (fun j => u < j ∧ j ≤ v)

lemma epfPrev_bounds {W : Finset ℕ} (ht : t ∈ W) (h : t < u) :
    t ≤ epfPrev W u ∧ epfPrev W u ∈ W ∧ epfPrev W u < u := by
  let T := W.filter (· < u)
  have ht' : t ∈ T := Finset.mem_filter.mpr ⟨ht,h⟩
  have hh : T.Nonempty := ⟨t,ht'⟩
  obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_sup T hh id
  change t ≤ T.sup id ∧ T.sup id ∈ W ∧ T.sup id < u
  exact ⟨Finset.le_sup (f:=id) ht',he.symm ▸ (Finset.mem_filter.mp hv)⟩

lemma epfGapLen_le {W : Finset ℕ} (ht : t ∈ W) (h : t < u) : epfGapLen W u ≤ u-t :=
  Nat.sub_le_sub_left (epfPrev_bounds ht h).1 _

lemma epfStrip_step {W : Finset ℕ} (ht : t ∈ W) (hu : u ∈ W) (h : t < u) :
    epfStrip W t u = insert u (epfStrip W t (epfPrev W u)) := by
  ext i
  simp only [epfStrip,mem_filter,mem_insert]
  constructor
  · rintro ⟨hi,h1,h2⟩
    rcases h2.eq_or_lt with he|hl
    · exact Or.inl he
    exact Or.inr ⟨hi,h1,(epfPrev_bounds hi hl).1⟩
  rintro (rfl|⟨hi,h1,h2⟩)
  · exact ⟨hu,h,le_rfl⟩
  exact ⟨hi,h1,h2.trans (epfPrev_bounds ht h).2.2.le⟩

lemma epfStrip_total {W : Finset ℕ} (ht : t ∈ W) (hu : u ∈ W) (h : t ≤ u) :
    ∑ i ∈ epfStrip W t u, epfGapLen W i = u-t := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases h.eq_or_lt with rfl|hl
    · simp [epfStrip]
    obtain ⟨h0,h1,h2⟩ := epfPrev_bounds ht hl
    have hu' : u ∉ epfStrip W t (epfPrev W u) := fun h =>
      h2.not_ge (mem_filter.mp h).2.2
    rw [epfStrip_step ht hu hl,Finset.sum_insert hu',ih _ h2 h1 h0,epfGapLen]
    omega

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

noncomputable def epfGapMass (W : Finset ℕ) (i z : ℕ) : ℝ :=
  min 1 ((epfGapLen W z:ℝ)/2^i)

noncomputable def epfGapTotal (W : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ z ∈ W,epfGapMass W i z

lemma epfGapMass_mono (W : Finset ℕ) (z : ℕ) : Antitone (fun i => epfGapMass W i z) := by
  intro i j h
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h))

lemma epfGapTotal_bounds (W : Finset ℕ) (i : ℕ) :
    0 ≤ epfGapTotal W i ∧ epfGapTotal W i ≤ W.card := by
  refine ⟨Finset.sum_nonneg fun z _ => by unfold epfGapMass; positivity,?_⟩
  apply (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => min_le_left _ _)).trans
  simp

lemma epfGapTotal_sum (W : Finset ℕ) (k h : ℕ) :
    ∑ i ∈ range k,(epfGapTotal W i-epfGapTotal W (i+h)) ≤ h*(W.card:ℝ) := by
  let f := epfGapTotal W
  have he : (∑ i ∈ range k,(f i-f (i+h))) =
      (∑ i ∈ range h,f i) - ∑ i ∈ range h,f (i+k) := by
    rw [Finset.sum_sub_distrib]
    have h1 := Finset.sum_range_add f k h
    have h2 := Finset.sum_range_add f h k
    simp_rw [add_comm k] at h1
    simp_rw [add_comm h] at h2
    rw [add_comm h k] at h1
    linarith only [h1,h2]
  apply he.trans_le
  apply (sub_le_self _ (Finset.sum_nonneg fun _ _ => (epfGapTotal_bounds W _).1)).trans
  simpa using Finset.sum_le_card_nsmul (range h) f (W.card:ℝ)
    (fun i _ => (epfGapTotal_bounds W i).2)

lemma epfGapMass_drop {W : Finset ℕ} (h : epfGapLen W t ≤ 2*2^i) :
    (epfGapLen W t:ℝ) ≤ (4*2^i) * (epfGapMass W i t-epfGapMass W (i+2) t) := by
  let r : ℝ := 2^i
  let g : ℝ := epfGapLen W t
  have hr : 0 < r := by unfold r; positivity
  have hh : g ≤ 2*r := by unfold g r; exact_mod_cast h
  have hg : 0 ≤ g := by unfold g; positivity
  have hs : g/(r*4) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold epfGapMass
  rw [pow_add]
  norm_num
  change g ≤ 4*r*(min 1 (g/r)-min 1 (g/(r*4)))
  rw [min_eq_right hs]
  rcases min_choice (1:ℝ) (g/r) with h1|h1
  · rw [h1]
    field_simp
    linarith
  rw [h1]
  field_simp
  linarith

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma epfPaid_drop {W : Finset ℕ} (ht : t ∈ W) (hu : u ∈ W)
    (h1 : t+2^i ≤ u) (h2 : u < t+2*2^i) :
    1 ≤ 4 * (∑ z ∈ epfStrip W t (t+2*2^i),
      (epfGapMass W i z-epfGapMass W (i+2) z)) := by
  let f (z) := epfGapMass W i z-epfGapMass W (i+2) z
  have hp (z) : 0 ≤ f z := sub_nonneg.mpr (epfGapMass_mono _ _ (by omega))
  have hs : epfStrip W t u ⊆ epfStrip W t (t+2*2^i) := by
    intro z hz
    obtain ⟨hz,hz1,hz2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz1,hz2.trans h2.le⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs
    (f:=f) (fun z _ _ => hp z)) (by norm_num))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^i by positivity)
  rw [mul_one,←mul_assoc,mul_comm (2^i:ℝ),Finset.mul_sum]
  have h : 2^i ≤ ∑ z ∈ epfStrip W t u,epfGapLen W z := by
    rw [epfStrip_total ht hu (by omega)]
    omega
  apply le_trans (b:=∑ z ∈ epfStrip W t u,(epfGapLen W z:ℝ)) (by exact_mod_cast h)
  apply Finset.sum_le_sum
  intro z hz
  obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
  exact epfGapMass_drop ((epfGapLen_le ht hz1).trans (by omega))

lemma epfStrips_few {T W : Finset ℕ} {r : ℕ}
    (hp : ∀ t ∈ T, ∀ s ∈ T, t < s → t+r ≤ s) (z : ℕ) :
    (T.filter (fun t => z ∈ epfStrip W t (t+2*r))).card ≤ 2 := by
  let U := T.filter (fun t => z ∈ epfStrip W t (t+2*r))
  let V := U.filter (fun t => z ≤ t+r)
  let X := U.filter (fun t => ¬z ≤ t+r)
  have hv : V.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht s hs
    obtain ⟨ht,ht1⟩ := mem_filter.mp ht
    obtain ⟨hs,hs1⟩ := mem_filter.mp hs
    obtain ⟨ht,ht2⟩ := mem_filter.mp ht
    obtain ⟨hs,hs2⟩ := mem_filter.mp hs
    have := (mem_filter.mp ht2).2
    have := (mem_filter.mp hs2).2
    have h := hp _ ht _ hs
    have h' := hp _ hs _ ht
    omega
  have hx : X.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht s hs
    obtain ⟨ht,ht1⟩ := mem_filter.mp ht
    obtain ⟨hs,hs1⟩ := mem_filter.mp hs
    obtain ⟨ht,ht2⟩ := mem_filter.mp ht
    obtain ⟨hs,hs2⟩ := mem_filter.mp hs
    have := (mem_filter.mp ht2).2
    have := (mem_filter.mp hs2).2
    have h := hp _ ht _ hs
    have h' := hp _ hs _ ht
    omega
  have he : V.card+X.card = U.card := Finset.card_filter_add_card_filter_not _
  change U.card ≤ 2
  omega

lemma epfStrip_mass {T W : Finset ℕ} {r : ℕ}
    (hp : ∀ t ∈ T, ∀ s ∈ T, t < s → t+r ≤ s) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ t ∈ T, ∑ z ∈ epfStrip W t (t+2*r), f z ≤ 2*∑ z ∈ W,f z := by
  simp only [epfStrip,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf z)
  have hh := epfStrips_few (W:=W) hp z
  simp only [epfStrip,mem_filter,hz,true_and] at hh
  exact_mod_cast hh

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma epfPaid_one (W T : Finset ℕ) (i : ℕ)
    (hs : ∀ t ∈ T, t ∈ W ∧ ∃ y ∈ W, t+2^i ≤ y ∧ y < t+2*2^i)
    (hp : ∀ t ∈ T, ∀ s ∈ T, t < s → t+2^i ≤ s) :
    (T.card:ℝ) ≤ 8*(epfGapTotal W i-epfGapTotal W (i+2)) := by
  let f (z) := epfGapMass W i z-epfGapMass W (i+2) z
  have hf (z) : 0 ≤ f z := sub_nonneg.mpr (epfGapMass_mono _ _ (by omega))
  have hh (t) (ht : t ∈ T) : (1:ℝ) ≤ 4 * (∑ z ∈ epfStrip W t (t+2*2^i), f z) := by
    obtain ⟨ht,y,hy,h1,h2⟩ := hs t ht
    exact epfPaid_drop ht hy h1 h2
  have h := Finset.sum_le_sum hh
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum] at h
  have h' := epfStrip_mass (W:=W) hp f hf
  unfold epfGapTotal
  rw [← Finset.sum_sub_distrib]
  linarith only [h,h']

lemma epf_paid_scales (W : Finset ℕ) (T : ℕ → Finset ℕ) (k : ℕ)
    (hs : ∀ i < k, ∀ t ∈ T i, t ∈ W ∧ ∃ y ∈ W, t+2^i ≤ y ∧ y < t+2*2^i)
    (hp : ∀ i < k, ∀ t ∈ T i, ∀ s ∈ T i, t < s → t + 2^i ≤ s) :
    ∑ i ∈ range k, (T i).card ≤ 32 * W.card := by
  have h1 := Finset.sum_le_sum (s:=range k) (fun i hi =>
    epfPaid_one W (T i) i (hs i (mem_range.mp hi)) (hp i (mem_range.mp hi)))
  rw [← Finset.mul_sum] at h1
  have h2 := epfGapTotal_sum W k 2
  have he : ∑ i ∈ range k, ((T i).card:ℝ) ≤ 32 * W.card := by
    push_cast at h2
    linarith only [h1,h2,Nat.cast_nonneg (α:=ℝ) W.card]
  exact_mod_cast he

end
end

section EPFPacking
open Finset
open scoped Classical

variable {S T : Finset ℝ} {a b t u v : ℕ}

def epfSep (v : ℕ) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 < |x-y| * 2^v

def epfShort (u : ℕ) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, |x-y| * 2^u ≤ 1

noncomputable def epfBalls (S : Finset ℝ) (v : ℕ) :=
  S.powerset.filter (epfSep v)

lemma epf_balls_nonempty (S : Finset ℝ) (v : ℕ) : (epfBalls S v).Nonempty :=
  ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [epfSep]⟩⟩

noncomputable def epfPack (S : Finset ℝ) (v : ℕ) :=
  (epfBalls S v).sup' (epf_balls_nonempty S v) card

lemma epf_pack_le (h : T ⊆ S) (ht : epfSep v T) : T.card ≤ epfPack S v :=
  le_sup' card (mem_filter.mpr ⟨mem_powerset.mpr h,ht⟩)

lemma epf_pack_max (S : Finset ℝ) (v : ℕ) :
    ∃ T ⊆ S, epfSep v T ∧ T.card = epfPack S v := by
  obtain ⟨T,ht,he⟩ := exists_mem_eq_sup' (epf_balls_nonempty S v) card
  obtain ⟨h,h'⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp h,h',he.symm⟩

lemma epf_pack_cover (h : T ⊆ S) (ht : epfSep v T) (he : T.card = epfPack S v) :
    ∀ x ∈ S, ∃ y ∈ T, |x-y| * 2^v ≤ 1 := by
  intro x hx
  by_contra! hbad
  have hn : x ∉ T := by intro hh; have hb := hbad x hh; norm_num at hb
  have hs : epfSep v (insert x T) := by
    intro a ha b hb he'
    by_cases h₁ : a = x
    · subst a
      exact hbad _ ((mem_insert.mp hb).resolve_left (Ne.symm he'))
    have h₃ := (mem_insert.mp ha).resolve_left h₁
    by_cases h₂ : b = x
    · subst b
      rw [abs_sub_comm]
      exact hbad _ h₃
    exact ht _ h₃ _ ((mem_insert.mp hb).resolve_left h₂) he'
  have hh := epf_pack_le (insert_subset hx h) hs
  rw [card_insert_of_notMem hn,he] at hh
  omega

lemma epfSep.subset (h : epfSep v S) (ht : T ⊆ S) : epfSep v T :=
  fun x hx y hy => h x (ht hx) y (ht hy)

lemma epfSep.mono (h : epfSep u S) (hu : u ≤ v) : epfSep v S :=
  fun x hx y hy hxy => (h x hx y hy hxy).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hu) (abs_nonneg _))

lemma epf_pack_mono (S : Finset ℝ) : Monotone (epfPack S) := by
  intro u v huv
  obtain ⟨T,h,h',he⟩ := epf_pack_max S u
  rw [← he]
  exact epf_pack_le h (h'.mono huv)

lemma epf_pack_pos (h : S.Nonempty) (v : ℕ) : 0 < epfPack S v := by
  obtain ⟨x,hx⟩ := h
  exact lt_of_lt_of_le (card_pos.mpr (singleton_nonempty x))
    (epf_pack_le (singleton_subset_iff.mpr hx) (by simp [epfSep]))

lemma epf_pack_witness (h : epfPack S t < epfPack S (t+1)) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < |x-y| * 2^(t+1) ∧ |x-y| * 2^t ≤ 1 := by
  obtain ⟨T,ht,hs,he⟩ := epf_pack_max S (t+1)
  have hn : ¬epfSep t T := fun hh => h.not_ge (he ▸ epf_pack_le ht hh : epfPack S (t+1) ≤ _)
  unfold epfSep at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hxy,he'⟩ := hn
  exact ⟨x,ht hx,y,ht hy,hs _ hx _ hy hxy,he'⟩

end EPFPacking

section EPFWPack
open Finset
open scoped Classical

variable {S T R : Finset ℝ} {a b t u v : ℕ} {w g : ℝ → ℝ} {C : ℝ}

noncomputable def epfBest (S : Finset ℝ) (w : ℝ → ℝ) (v : ℕ) :=
  (epfBalls S v).sup' (epf_balls_nonempty S v) (fun T => ∑ x ∈ T, w x)

lemma epf_best_le (h : T ⊆ S) (ht : epfSep v T) (w : ℝ → ℝ) :
    ∑ x ∈ T, w x ≤ epfBest S w v :=
  le_sup' (fun T => ∑ x ∈ T, w x) (mem_filter.mpr ⟨mem_powerset.mpr h,ht⟩)

lemma epf_best_max (S : Finset ℝ) (w : ℝ → ℝ) (v : ℕ) :
    ∃ T ⊆ S, epfSep v T ∧ ∑ x ∈ T, w x = epfBest S w v := by
  obtain ⟨T,ht,he⟩ := exists_mem_eq_sup' (epf_balls_nonempty S v) (fun T => ∑ x ∈ T, w x)
  obtain ⟨h,h'⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp h,h',he.symm⟩

lemma epf_best_pos (h : S.Nonempty) (hw : ∀ x ∈ S, 0 < w x) (v : ℕ) :
    0 < epfBest S w v := by
  obtain ⟨x,hx⟩ := h
  exact lt_of_lt_of_le (by rw [sum_singleton]; exact hw x hx)
    (epf_best_le (singleton_subset_iff.mpr hx) (by simp [epfSep]) w)

lemma epf_best_swap (h : T ⊆ S) (ht : epfSep u T)
    (he : ∑ y ∈ T, w y = epfBest S w u) (x : ℝ) (hx : x ∈ S) :
    w x ≤ ∑ y ∈ T with |x-y| *2^u ≤ 1, w y := by
  let R := T.filter fun y => ¬|x-y| *2^u ≤ 1
  have hr : epfSep u (insert x R) := by
    intro a ha b hb hn
    by_cases h₁ : a = x
    · subst a
      exact lt_of_not_ge (mem_filter.mp ((mem_insert.mp hb).resolve_left (Ne.symm hn))).2
    have h₃ := (mem_insert.mp ha).resolve_left h₁
    by_cases h₂ : b = x
    · subst b
      rw [abs_sub_comm]
      exact lt_of_not_ge (mem_filter.mp h₃).2
    exact (ht.subset (filter_subset _ _)) _ h₃ _ ((mem_insert.mp hb).resolve_left h₂) hn
  have hh := epf_best_le (insert_subset hx (Subset.trans (filter_subset _ _) h)) hr w
  have hn : x ∉ R := by simp [R]
  rw [sum_insert hn,← he,← sum_filter_add_sum_filter_not T (fun y => |x-y| *2^u ≤ 1) w] at hh
  exact le_of_add_le_add_right hh

lemma epf_best_product (hw : ∀ x ∈ S, 0 ≤ w x) (hg : ∀ x ∈ S, 0 ≤ g x)
    (hc : ∀ R ⊆ S, epfSep v R → (∀ x ∈ R, ∀ y ∈ R, |x-y| * 2^u ≤ 2) →
      ∑ x ∈ R, g x ≤ C) :
    epfBest S (fun x => w x * g x) v ≤ epfBest S w u * C := by
  obtain ⟨R,hr,hr',he⟩ := epf_best_max S (fun x => w x*g x) v
  obtain ⟨T,ht,ht',he'⟩ := epf_best_max S w u
  rw [← he,← he']
  have hh (x : ℝ) (hx : x ∈ R) := mul_le_mul_of_nonneg_right
    (epf_best_swap ht ht' he' x (hr hx)) (hg x (hr hx))
  refine (sum_le_sum hh).trans ?_
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro y hy
  rw [← sum_filter,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw _ (ht hy))
  refine hc _ (Subset.trans (filter_subset _ _) hr) (hr'.subset (filter_subset _ _)) ?_
  intro x hx z hz
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hz).2
  have he := mul_le_mul_of_nonneg_right (abs_sub_le x y z) (by positivity : 0 ≤ (2:ℝ)^u)
  rw [add_mul,abs_sub_comm y z] at he
  linarith

lemma epf_best_witness (h : epfBest S w t < epfBest S g (t+1))
    (h' : ∀ x ∈ S, g x ≤ w x) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < |x-y| * 2^(t+1) ∧ |x-y| * 2^t ≤ 1 := by
  obtain ⟨T,ht,hs,he⟩ := epf_best_max S g (t+1)
  have hn : ¬epfSep t T := by
    intro hh
    rw [← he] at h
    exact h.not_ge ((sum_le_sum (fun x hx => h' x (ht hx))).trans (epf_best_le ht hh w))
  unfold epfSep at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hxy,he'⟩ := hn
  exact ⟨x,ht hx,y,ht hy,hs _ hx _ hy hxy,he'⟩

end EPFWPack

section EPFRead
open Finset
open scoped Classical

variable {b n : ℕ}

noncomputable def epfFirst (b : ℕ) (hb : 1 ≤ b) (x : ℝ) : Fin b :=
  ⟨(⌊(b:ℝ)*x⌋-(b:ℤ)*⌊x⌋).toNat, by
    have hh : ⌊(b:ℝ)*x⌋-(b:ℤ)*⌊x⌋ < b := by
      have hh := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x)
        (by exact_mod_cast hb : (0:ℝ) < b)
      have he : (⌊(b:ℝ)*x⌋:ℝ) - b*⌊x⌋ < b := by linarith [Int.floor_le ((b:ℝ)*x)]
      exact_mod_cast he
    omega⟩

lemma epf_first_real (hb : 1 ≤ b) (x : ℝ) :
    ((epfFirst b hb x).val : ℝ) = ⌊(b:ℝ)*x⌋ - (b:ℝ)*⌊x⌋ := by
  have hh : (b:ℤ)*⌊x⌋ ≤ ⌊(b:ℝ)*x⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.floor_le x) (by positivity)
  rw [epfFirst]
  dsimp only
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hh)]
  push_cast
  rfl

noncomputable def epfRead (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (x : ℝ) : Fin n → Fin b :=
  fun i => epfFirst b hb ((b:ℝ)^(n-(i.val+1))*x)

lemma epf_read_tail (hb : 1 ≤ b) (n : ℕ) (x : ℝ) (i : Fin n) :
    epfRead b hb (n+1) x i.castSucc = epfRead b hb n (b*x) i := by
  simp only [epfRead,Fin.val_castSucc]
  rw [show n+1-(i.val+1)=n-(i.val+1)+1 by omega,pow_succ,mul_assoc]

lemma epf_read_head (hb : 1 ≤ b) (n : ℕ) (x : ℝ) :
    epfRead b hb (n+1) x (Fin.last n) = epfFirst b hb x := by
  simp [epfRead]

lemma epf_read_value (hb : 1 ≤ b) (n : ℕ) (x : ℝ) :
    epScalarVal b (fun j : Fin b => (j.val:ℝ)) (epfRead b hb n x) =
      ⌊(b:ℝ)^n*x⌋ - (b:ℝ)^n*⌊x⌋ := by
  induction n generalizing x with
  | zero => simp [epScalarVal]
  | succ n ih =>
    rw [epScalarVal,Fin.sum_univ_castSucc]
    simp only [epf_read_tail,epf_read_head,Fin.val_castSucc,Fin.val_last]
    rw [epf_first_real]
    specialize ih ((b:ℝ)*x)
    rw [epScalarVal] at ih
    rw [ih,pow_succ,mul_assoc]
    ring

lemma epf_read_wt (hb : 1 ≤ b) (n : ℕ) (x : ℝ) (W : Fin b → ℝ) :
    epRayWt (fun _ => W) (epfRead b hb n x) =
      ∏ j ∈ range n, W (epfFirst b hb ((b:ℝ)^j*x)) := by
  induction n generalizing x with
  | zero => simp [epRayWt]
  | succ n ih =>
    rw [epRayWt,Fin.prod_univ_castSucc,prod_range_succ']
    simp only [epf_read_tail,epf_read_head,pow_zero,one_mul,pow_succ,mul_assoc]
    exact congrArg (fun z => z * W (epfFirst b hb x)) (ih _)

lemma epf_read_err (hb : 1 ≤ b) (n : ℕ) (x : ℝ) :
    |epScalarVal b (fun j : Fin b => (j.val:ℝ)) (epfRead b hb n x) -
      (b:ℝ)^n * (x-⌊x⌋)| < 1 := by
  rw [epf_read_value,abs_lt]
  constructor <;> linarith [Int.floor_le ((b:ℝ)^n*x),Int.lt_floor_add_one ((b:ℝ)^n*x)]

lemma epf_read_diff (hb : 1 ≤ b) (n : ℕ) {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) :
    |(epScalarVal b (fun j : Fin b => (j.val:ℝ)) (epfRead b hb n x) -
      epScalarVal b (fun j : Fin b => (j.val:ℝ)) (epfRead b hb n y)) -
       (b:ℝ)^n * (x-y)| < 1 := by
  rw [epf_read_value,epf_read_value,h,abs_lt]
  constructor <;> linarith [Int.floor_le ((b:ℝ)^n*x),Int.lt_floor_add_one ((b:ℝ)^n*x),
    Int.floor_le ((b:ℝ)^n*y),Int.lt_floor_add_one ((b:ℝ)^n*y)]

end EPFRead
section EPFDepth
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ}

def epfDepth (L b u v : ℕ) := (epfQIdx b v - epfQIdx b u)/L + 1

noncomputable def epfSlope (L b u v : ℕ) :=
  (2:ℝ)^v / ((epfQ b u:ℝ) * (↑(b^L:ℕ):ℝ)^epfDepth L b u v)

lemma epf_depth (hl : 1 ≤ L) (b u v : ℕ) :
    epfQIdx b v - epfQIdx b u ≤ L * epfDepth L b u v ∧
    L * epfDepth L b u v ≤ epfQIdx b v - epfQIdx b u + L := by
  let d := epfQIdx b v - epfQIdx b u
  have hh := Nat.mod_add_div d L
  have hh' := Nat.mod_lt d hl
  change d ≤ L*(d/L+1) ∧ L*(d/L+1) ≤ d+L
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma epf_depth_span (hl : 1 ≤ L) (hb : 2 ≤ b) (hu : u ≤ v) :
    2^v ≤ epfQ b u * (b^L)^epfDepth L b u v ∧
    epfQ b u * (b^L)^epfDepth L b u v ≤ 2^v*b^(L+1) := by
  rw [← pow_mul]
  have hh := epfQ_ratio b hu
  obtain ⟨h₁,h₂⟩ := epf_depth hl b u v
  constructor
  · have h := epfQ_ge hb v
    rw [hh] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h₁))
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < b) h₂)).trans ?_
    rw [pow_add,← mul_assoc,← hh,pow_succ]
    exact (Nat.mul_le_mul_right (b^L) (epfQ_lt hb v).le).trans (le_of_eq (by ring))

lemma epf_depth_span_real (hl : 1 ≤ L) (hb : 2 ≤ b) (hu : u ≤ v) :
    (2:ℝ)^v ≤ (epfQ b u:ℝ) * (↑(b^L:ℕ):ℝ)^epfDepth L b u v ∧
    (epfQ b u:ℝ) * (↑(b^L:ℕ):ℝ)^epfDepth L b u v ≤ 2^v*(b:ℝ)^(L+1) :=
  by exact_mod_cast epf_depth_span hl hb hu

lemma epf_slope (hl : 1 ≤ L) (hb : 2 ≤ b) (hu : u ≤ v) :
    ((b:ℝ)^(L+1))⁻¹ ≤ epfSlope L b u v ∧ epfSlope L b u v ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := epf_depth_span_real hl hb hu
  have hp := (by positivity : 0 < (2:ℝ)^v).trans_le h₁
  rw [epfSlope,← one_div,div_le_div_iff₀ (by positivity) hp,div_le_one hp,one_mul]
  exact ⟨h₂,h₁⟩

lemma epf_depth_log (hl : 1 ≤ L) (hb : 2 ≤ b) (hu : u ≤ v) :
    |epfDepth L b u v * Real.log (↑(b^L:ℕ)) - ((v-u:ℕ):ℝ)*Real.log 2| ≤
      (b:ℝ)^(L+1) := by
  obtain ⟨h₁,h₂⟩ := epf_depth_span_real hl hb hu
  have hp := (by positivity : 0 < (2:ℝ)^v).trans_le h₁
  have hq : (0:ℝ) < epfQ b u := by exact_mod_cast epfQ_pos hb u
  have hs := Real.log_le_log (by positivity) h₁
  have ht := Real.log_le_log hp h₂
  have hx := Real.log_le_log (by positivity) (epfQ_ge_real hb u)
  have hy := Real.log_le_log hq (epfQ_lt_real hb u).le
  rw [Real.log_mul hq.ne' (by positivity),Real.log_pow,Real.log_pow] at hs
  rw [Real.log_mul hq.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at ht
  rw [Real.log_pow] at hx
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hy
  rw [Nat.cast_sub hu,abs_le]
  have hw : (b:ℝ) ≤ (b:ℝ)^(L+1) := le_self_pow₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by omega)
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ)^(L+1)),
    Real.log_le_sub_one_of_pos (by positivity : 0 < (b:ℝ))]

lemma epf_pow_radix (hb : 2 ≤ b) (L : ℕ) : 1 ≤ b^L :=
  Nat.one_le_pow L b (by omega)

lemma epf_slope_diff (hl : 1 ≤ L) (hb : 2 ≤ b) (hu : u ≤ v)
    {x y : ℝ} (h : ⌊(epfQ b u:ℝ)*x⌋ = ⌊(epfQ b u:ℝ)*y⌋) :
    |epfSlope L b u v *
      (epScalarVal (b^L) (fun j : Fin (b^L) => (j.val:ℝ))
        (epfRead (b^L) (epf_pow_radix hb _) (epfDepth L b u v) (epfQ b u*x)) -
       epScalarVal (b^L) (fun j : Fin (b^L) => (j.val:ℝ))
        (epfRead (b^L) (epf_pow_radix hb _) (epfDepth L b u v) (epfQ b u*y))) -
     2^v*(x-y)| < 1 := by
  obtain ⟨h₁,h₂⟩ := epf_slope hl hb hu
  have hp := (by positivity : 0 < ((b:ℝ)^(L+1))⁻¹).trans_le h₁
  have he : (2:ℝ)^v*(x-y) = epfSlope L b u v *
      ((↑(b^L:ℕ):ℝ)^epfDepth L b u v*((epfQ b u:ℝ)*x-epfQ b u*y)) := by
    have hq : (0:ℝ) < epfQ b u := by exact_mod_cast epfQ_pos hb u
    rw [epfSlope]
    field_simp
  rw [he,← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_lt_mul_of_pos_left (epf_read_diff (epf_pow_radix hb L) (epfDepth L b u v) h)
    hp).trans_le (by simpa)

end EPFDepth
section EPFPrice
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w : ℕ} {τ x : ℝ}

noncomputable def epfPrice (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) (u v : ℕ) (x : ℝ) :=
  ∑ t ∈ epfPlaces B u v, -Real.log (epfFloor t.1 (p t.1) τ ((t.1:ℝ)^t.2*x))

lemma epf_price_add (hb : epfModel B p) (h : u ≤ v) (h' : v ≤ w) :
    epfPrice B p τ u w x = epfPrice B p τ u v x + epfPrice B p τ v w x := by
  simp only [epfPrice,(epf_place_split hb h h').1,sum_union (epf_place_split hb h h').2]

lemma epf_price_exp (ht : 0 < τ) (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (u v : ℕ) (x : ℝ) :
    Real.exp (-epfPrice B p τ u v x) =
      ∏ t ∈ epfPlaces B u v, epfFloor t.1 (p t.1) τ ((t.1:ℝ)^t.2*x) := by
  rw [epfPrice, sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun t _ => Real.exp_log (epf_floor_pos ht _ _ _)

lemma epf_place_time (hb : epfModel B p) {t : ℕ × ℕ} (ht : t ∈ epfPlaces B u v) :
    t.1 ∈ B ∧ u ≤ epfTime t.1 t.2 ∧ epfTime t.1 t.2 < v :=
  (epfPlace_iff (hb.radix _ (epf_place_radix ht))).mp ht

lemma epf_place_card (hb : epfModel B p) (u v : ℕ) :
    (epfPlaces B u v).card ≤ B.card * (v-u) := by
  rw [← Nat.card_Ico,← card_product]
  apply card_le_card_of_injOn (fun t => (t.1, epfTime t.1 t.2))
  · exact fun t ht => mem_product.mpr ⟨epf_place_radix (t:=t) ht,mem_Ico.mpr (epf_place_time hb ht).2⟩
  · intro t h s _ he
    have hh := congrArg Prod.fst he
    have hh' := congrArg Prod.snd he
    simp only at hh hh'
    rw [← hh] at hh'
    exact Prod.ext hh ((epfTime_strict (hb.radix _ (epf_place_radix h))).injective hh')

lemma epf_price_nn (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (u v : ℕ) (x : ℝ) :
    0 ≤ epfPrice B p τ u v x :=
  sum_nonneg fun t h => neg_nonneg.mpr (Real.log_nonpos (epf_floor_pos ht _ _ _).le
    (epf_floor_le hb (epf_place_radix h) ht' _))

lemma epf_price_upper (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (u v : ℕ) (x : ℝ) :
    epfPrice B p τ u v x ≤ B.card * ((v-u:ℕ):ℝ) * (-Real.log τ) := by
  refine le_trans (b:=∑ _ ∈ epfPlaces B u v, -Real.log τ) ?_ ?_
  · exact sum_le_sum fun t _ => neg_le_neg (Real.log_le_log ht (le_max_left _ _))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast epf_place_card hb u v)
      (neg_nonneg.mpr (Real.log_nonpos ht.le ht'))

lemma epf_price_lower_radix (hb : epfModel B p) (ht : 0 < τ) (ht' : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ B, ∀ n : ℕ, ∀ x : ℝ, epfDigit b n x ≠ 0 →
      c ≤ -Real.log (epfFloor b (p b) τ ((b:ℝ)^n*x)) := by
  suffices hh : ∀ S : Finset ℕ, S ⊆ B →
      ∃ c : ℝ, 0 < c ∧ ∀ b ∈ S, ∀ n : ℕ, ∀ x : ℝ, epfDigit b n x ≠ 0 →
        c ≤ -Real.log (epfFloor b (p b) τ ((b:ℝ)^n*x)) from hh B (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1,one_pos,by simp⟩
  | @insert b S _ ih =>
    intro h
    obtain ⟨c,hc,hc'⟩ := ih (Subset.trans (subset_insert _ _) h)
    obtain ⟨d,hd,hd'⟩ := epf_ray_cost hb (h (mem_insert_self _ _)) ht ht'
    refine ⟨min c d,lt_min hc hd,fun a ha n x hx => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact (min_le_right _ _).trans (hd' n x hx)
    · exact (min_le_left _ _).trans (hc' a ha n x hx)

lemma epf_price_lower (hb : epfModel B p) (ht : 0 < τ) (ht' : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u v : ℕ) (x : ℝ),
      c * (epfSupport B u v x).card ≤ epfPrice B p τ u v x := by
  obtain ⟨c,hc,h⟩ := epf_price_lower_radix hb ht ht'
  refine ⟨c,hc,fun u v x => ?_⟩
  let S := (epfPlaces B u v).filter fun t => epfDigit t.1 t.2 x ≠ 0
  have he : epfSupport B u v x ⊆ S.image (fun t => epfTime t.1 t.2) := by
    intro t ht
    obtain ⟨ht,b,hb',n,rfl,hd⟩ := mem_filter.mp ht
    exact mem_image.mpr ⟨(b,n),mem_filter.mpr
      ⟨(epfPlace_iff (hb.radix _ hb')).mpr ⟨hb',mem_Ico.mp ht⟩,hd⟩,rfl⟩
  refine le_trans (b:=∑ _ ∈ S, c) ?_ ?_
  · rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card he).trans card_image_le) hc.le
  · have hh (t) (ht : t ∈ S) := h _ (epf_place_radix (mem_filter.mp ht).1)
      _ x (mem_filter.mp ht).2
    exact (sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun t ht'' _ => neg_nonneg.mpr (Real.log_nonpos (epf_floor_pos ht _ _ _).le
        (epf_floor_le hb (epf_place_radix ht'') ht'.le _))))

end EPFPrice

section EPFRow
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ x y : ℝ}

lemma epf_floor_period (b : ℕ) (p : ℕ → ℝ) (τ x : ℝ) (z : ℤ) :
    epfFloor b p τ (x-z) = epfFloor b p τ x := by
  rw [epfFloor,epfFloor,epf_ray_period]

noncomputable def epfRow (b : ℕ) (p : ℕ → ℝ) (τ : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, -Real.log (epfFloor b p τ ((b:ℝ)^j*x))

lemma epf_row_exp (ht : 0 < τ) (b : ℕ) (p : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Real.exp (-epfRow b p τ n x) = ∏ j ∈ range n, epfFloor b p τ ((b:ℝ)^j*x) := by
  rw [epfRow,sum_neg_distrib,neg_neg,Real.exp_sum]
  exact prod_congr rfl fun _ _ => Real.exp_log (epf_floor_pos ht _ _ _)

lemma epf_row_nn (hb : epfModel B p) (h : b ∈ B) (ht : 0 < τ) (ht' : τ ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ epfRow b (p b) τ n x :=
  sum_nonneg fun _ _ => neg_nonneg.mpr (Real.log_nonpos (epf_floor_pos ht _ _ _).le
    (epf_floor_le hb h ht' _))

lemma epf_row_le (ht : 0 < τ) (b : ℕ) (p : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    epfRow b p τ n x ≤ n * (-Real.log τ) := by
  conv_rhs => rw [← nsmul_eq_mul,← card_range n,← sum_const]
  exact sum_le_sum fun t _ => neg_le_neg (Real.log_le_log ht (le_max_left _ _))

lemma epf_row_add (b : ℕ) (p : ℕ → ℝ) (τ : ℝ) (n m : ℕ) (x : ℝ) :
    epfRow b p τ (n+m) x = epfRow b p τ n x + epfRow b p τ m ((b:ℝ)^n*x) := by
  rw [epfRow,sum_range_add,epfRow,epfRow]
  simp only [pow_add,mul_assoc,mul_left_comm,mul_comm]

lemma epf_first_repr (hb : 1 ≤ b) (x : ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ (((epfFirst b hb x).val : ℝ)+z)/b = x-⌊x⌋ := by
  refine ⟨(b:ℝ)*x-⌊(b:ℝ)*x⌋,sub_nonneg.mpr (Int.floor_le _),
    by linarith [Int.lt_floor_add_one ((b:ℝ)*x)],?_⟩
  rw [epf_first_real,div_eq_iff (by positivity)]
  ring

lemma epf_cylinder {p : ℕ → ℝ} (ht : 0 < τ) (hb : 1 ≤ b^L)
    {Z : ℕ → ℝ} (hz : ∀ a < b^L, 0 ≤ Z a ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∏ k ∈ range L, epfFloor b p τ ((a+x)/(b:ℝ)^L * (b:ℝ)^k) ≤ Z a)
    (x : ℝ) :
    Real.exp (-epfRow b p τ L x) ≤ Z (epfFirst (b^L) hb x).val := by
  obtain ⟨z,h₁,h₂,he⟩ := epf_first_repr hb x
  push_cast at he
  refine le_trans (le_of_eq ?_) ((hz _ (epfFirst (b^L) hb x).isLt).2 z h₁ h₂)
  rw [epf_row_exp ht]
  apply prod_congr rfl
  intro i _
  rw [he,mul_comm (x-_),mul_sub,← Nat.cast_pow,← Int.cast_natCast,← Int.cast_mul,epf_floor_period]

lemma epf_read_price {W : Fin (b^L) → ℝ} (hb : 1 ≤ b^L)
    {p : ℕ → ℝ} {a : ℝ} (h : ∀ x, Real.exp (-a * epfRow b p τ L x) ≤
      W (epfFirst (b^L) hb x)) (x : ℝ) (n : ℕ) :
    Real.exp (-a * epfRow b p τ (L*n) x) ≤
      epRayWt (fun _ => W) (epfRead (b^L) hb n x) := by
  rw [epf_read_wt]
  induction n with
  | zero => simp [epfRow]
  | succ n ih =>
    rw [prod_range_succ,Nat.mul_succ,epf_row_add,mul_add,Real.exp_add]
    push_cast at ih ⊢
    rw [← pow_mul]
    exact mul_le_mul ih (h _) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih)

end EPFRow

section EPFRowSum
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ x y : ℝ}

lemma epf_place_filter (hb : epfModel B p) {b : ℕ} (h : b ∈ B) (u v : ℕ) :
    (epfPlaces B u v).filter (fun t => t.1=b) =
      (Ico (epfQIdx b u) (epfQIdx b v)).image (fun n => (b,n)) := by
  ext ⟨d,n⟩
  simp only [mem_filter,mem_image,Prod.mk.injEq,mem_Ico]
  constructor
  · rintro ⟨ht,rfl⟩
    obtain ⟨_,h₁,h₂⟩ := (epfPlace_iff (hb.radix _ h)).mp ht
    exact ⟨_,⟨(epfQIdx_le_time (hb.radix _ h)).mpr h₁,
      (epfTime_lt_QIdx (hb.radix _ h)).mpr h₂⟩,rfl,rfl⟩
  · rintro ⟨_,⟨h₁,h₂⟩,rfl,rfl⟩
    exact ⟨(epfPlace_iff (hb.radix _ h)).mpr
      ⟨h,(epfQIdx_le_time (hb.radix _ h)).mp h₁,(epfTime_lt_QIdx (hb.radix _ h)).mp h₂⟩,rfl⟩

lemma epf_places_rows {α : Type*} [AddCommMonoid α] (hb : epfModel B p)
    (u v : ℕ) (f : ℕ × ℕ → α) :
    ∑ t ∈ epfPlaces B u v, f t =
      ∑ b ∈ B, ∑ i ∈ range (epfQIdx b v-epfQIdx b u), f (b,epfQIdx b u+i) := by
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=B)
    (fun t ht => epf_place_radix (t:=t) ht) f]
  apply sum_congr rfl
  intro b h
  rw [epf_place_filter hb h,sum_image (by exact fun _ _ _ _ he => congrArg Prod.snd he),
    sum_Ico_eq_sum_range]

lemma epf_price_rows (hb : epfModel B p) (u v : ℕ) (τ x : ℝ) :
    epfPrice B p τ u v x = ∑ b ∈ B,
      epfRow b (p b) τ (epfQIdx b v-epfQIdx b u) (epfQ b u*x) := by
  rw [epfPrice,epf_places_rows hb]
  simp only [epfRow,epfQ_real,pow_add,mul_assoc,mul_left_comm,mul_comm]

lemma epf_row_pad (hl : 1 ≤ L) (ht : 0 < τ) (ht' : τ ≤ 1) (b : ℕ) (p : ℕ → ℝ) (u v : ℕ) (x : ℝ) :
    epfRow b p τ (L*epfDepth L b u v) x ≤
      epfRow b p τ (epfQIdx b v-epfQIdx b u) x + L*(-Real.log τ) := by
  obtain ⟨h₁,h₂⟩ := epf_depth hl b u v
  let d := epfQIdx b v-epfQIdx b u
  let k := L*epfDepth L b u v-d
  have he : L*epfDepth L b u v = d+k := (Nat.add_sub_of_le h₁).symm
  have hk : k ≤ L := by dsimp [k,d]; omega
  rw [he,epf_row_add]
  exact add_le_add_right ((epf_row_le ht b p _ _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk) (neg_nonneg.mpr (Real.log_nonpos ht.le ht')))) _

end EPFRowSum

section EPFTable
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ δ ε κ x y : ℝ}

structure epfTable (b : ℕ) (p : ℕ → ℝ) (τ δ ζ : ℝ) (L : ℕ) (W : Fin (b^L) → ℝ) : Prop where
  nn : ∀ i, 0 ≤ W i
  unit : ∀ i, W i ≤ 1
  mass : ∑ i, W i ≤ Real.exp (ζ * Real.log (↑(b^L:ℕ)))
  major : ∀ (hb : 1 ≤ b^L) (x : ℝ), Real.exp (-(1-δ)*epfRow b p τ L x) ≤ W (epfFirst (b^L) hb x)

lemma epf_table_scale (hb : 2 ≤ b) (ht : 0 < τ) (hd : 0 < δ)
    (he : 0 < ε) (hd' : δ*(-Real.log τ) ≤ ε * Real.log 2)
    (p : ℕ → ℝ) (L : ℕ) (x : ℝ) :
    Real.exp (-(1-δ)*epfRow b p τ L x) ≤
      Real.exp (ε * L * Real.log b) * Real.exp (-epfRow b p τ L x) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx := mul_le_mul_of_nonneg_left (epf_row_le ht b p L x) hd.le
  have hh := mul_le_mul_of_nonneg_left
    (hd'.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two
      (by exact_mod_cast hb : (2:ℝ) ≤ b)) he.le)) (Nat.cast_nonneg (α:=ℝ) L)
  linarith

lemma epf_table_mass (hb : 2 ≤ b) (L : ℕ) (ε κ : ℝ) {Z : ℕ → ℝ}
    (h : ∑ i ∈ range (b^L), Z i ≤ (b:ℝ)^((1-κ+ε)*L))
    {W : Fin (b^L) → ℝ} (hu : ∀ i, W i ≤ 1)
    (hh : ∀ i, W i ≤ Real.exp (ε*L*Real.log b) * Z i) :
    ∑ i, W i ≤ Real.exp (min 1 (1-κ+2*ε) * Real.log (↑(b^L:ℕ))) := by
  have hp : (0:ℝ) < b := by positivity
  rcases le_total 1 (1-κ+2*ε) with h₁|h₁
  · rw [min_eq_left h₁,one_mul,Real.exp_log (by positivity)]
    exact (sum_le_sum (s:=univ) (fun i _ => hu i)).trans (by simp)
  · rw [min_eq_right h₁,Nat.cast_pow,Real.log_pow]
    refine (sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_
    rw [← mul_sum,Fin.sum_univ_eq_sum_range]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1
    ring

lemma epf_table_eventual (hb : epfModel B p) (h : b ∈ B) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (hh : δ*(-Real.log τ) ≤ ε * Real.log 2)
    (hr : epfRate b (epfFloor b (p b) τ) (1-κ)) :
    ∀ᶠ L : ℕ in atTop, ∃ W, epfTable b (p b) τ δ (min 1 (1-κ+2*ε)) L W := by
  obtain ⟨N,hN⟩ := hr ε he
  filter_upwards [eventually_ge_atTop N] with L hL
  obtain ⟨Z,hz,hm⟩ := hN L hL
  let W : Fin (b^L) → ℝ := fun i => min 1 (Real.exp (ε*L*Real.log b) * Z i)
  have h₀ (i : Fin (b^L)) : 0 ≤ W i :=
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hz _ i.isLt).1)
  have h₁ (i : Fin (b^L)) : W i ≤ 1 := min_le_left _ _
  have h₂ (i : Fin (b^L)) : W i ≤ Real.exp (ε*L*Real.log b) * Z i := min_le_right _ _
  refine ⟨W,⟨h₀,h₁,epf_table_mass (hb.radix _ h) L ε κ hm h₁ h₂,fun hrad x => ?_⟩⟩
  apply le_min
  · rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hd'))
      (epf_row_nn hb h ht ht' _ _)
  · exact (epf_table_scale (hb.radix _ h) ht hd he hh (p b) L x).trans
      (mul_le_mul_of_nonneg_left (epf_cylinder ht hrad hz x) (Real.exp_pos _).le)

end EPFTable

section EPFTables
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n m L u v : ℕ} {τ δ ε x y : ℝ}

def epfRad (B : Finset ℕ) (L : ℕ) (b : B) : ℕ := b.val^L

abbrev epfAlphabet (B : Finset ℕ) (L : ℕ) := fun b : B => Fin (epfRad B L b)
abbrev epfTables (B : Finset ℕ) (L : ℕ) := ∀ b : B, epfAlphabet B L b → ℝ

def epfLineEngine (B : Finset ℕ) : Prop :=
  ∀ (L : ℕ) (W : epfTables B L) (ζ : B → ℝ), epIndependentRadices (epfRad B L) →
    epTableFamily (A:=epfAlphabet B L) (fun b => {W b}) →
    epLineDigits (epfRad B L) (fun b => {W b}) ζ → (∑ b, ζ b)+1 ≤ Fintype.card B →
    epLineBound (epfRad B L) (fun _ z => (z.val:ℝ)) (fun b => {W b}) 0

lemma epf_line_engine (B : Finset ℕ) : epfLineEngine B := by
  intro L W ζ hb hw ht hζ
  exact (epLine_digits hb hw ht).mono (max_le le_rfl (sub_nonpos.mpr hζ))

lemma epf_rad_indep (hb : epfModel B p) (hL : 1 ≤ L) :
    epIndependentRadices (epfRad B L) := by
  constructor
  · intro b
    exact one_lt_pow₀ (hb.radix _ b.2) (by omega)
  · intro b d h i j hi hj
    unfold epfRad
    rw [← pow_mul,← pow_mul]
    exact hb.independent _ b.2 _ d.2 (fun hh => h (Subtype.ext hh)) _ _ (by positivity)
      (by positivity)

lemma epf_strict_margin (B : Finset ℕ) (κ : ℕ → ℝ) (h : 1 < ∑ b ∈ B, κ b) :
    ∃ ε : ℝ, 0 < ε ∧
      (∑ b : B, min 1 (1-κ b+2*ε))+1 ≤ Fintype.card B := by
  let d := (∑ b ∈ B, κ b)-1
  have hd : 0 < d := sub_pos.mpr h
  let ε := d/(2*(B.card+1:ℝ))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hh : 2*ε*(B.card+1:ℝ) = d := by dsimp [ε]; field_simp
  refine ⟨ε,he,?_⟩
  rw [Fintype.card_coe,sum_coe_sort B (fun b => min 1 (1-κ b+2*ε))]
  refine le_trans (add_le_add_left (sum_le_sum (s:=B)
    (fun b _ => min_le_right (1:ℝ) (1-κ b+2*ε))) (1:ℝ)) ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  dsimp [d] at hh
  linarith

lemma epf_strict_delta (ht : 0 < τ) (ht' : τ < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ * (-Real.log τ) ≤ ε * Real.log 2 := by
  have hh := neg_pos.mpr (Real.log_neg ht ht')
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨min (1/2) (ε * Real.log 2 / (-Real.log τ)),lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), (le_div_iff₀ hh).mp (min_le_right _ _)⟩

structure epfStrictGrid (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (τ δ : ℝ) (L : ℕ) (W : epfTables B L) : Prop where
  pos : 1 ≤ L
  nn : ∀ b : B, ∀ i, 0 ≤ W b i
  major : ∀ b : B, ∀ h : 1 ≤ b.val^L, ∀ x : ℝ,
    Real.exp (-(1-δ)*epfRow b (p b) τ L x) ≤ W b (epfFirst (b.val^L) h x)
  bound : epLineBound (epfRad B L) (fun _ z => (z.val:ℝ)) (fun b => {W b}) 0

lemma epf_block_exists (hb : epfModel B p) (hl : epfLineEngine B)
    (hs : epfStrict B p) :
    ∃ (τ δ : ℝ) (L : ℕ) (W : epfTables B L),
      0 < τ ∧ τ < 1 ∧ 0 < δ ∧ δ < 1 ∧ epfStrictGrid B p τ δ L W := by
  obtain ⟨τ,κ,ht,ht',h,hκ⟩ := hs
  obtain ⟨ε,he,hm⟩ := epf_strict_margin B κ h
  obtain ⟨δ,hd,hd',hh⟩ := epf_strict_delta ht ht' he
  let ζ : B → ℝ := fun b => min 1 (1-κ b+2*ε)
  have he' : ∀ᶠ L : ℕ in atTop, ∀ b : B, ∃ W, epfTable b.val (p b) τ δ (ζ b) L W := by
    rw [eventually_all]
    exact fun b => epf_table_eventual hb b.property ht ht'.le hd hd'.le he hh
      (hκ _ b.property).2.2
  obtain ⟨L,hL,h'⟩ := ((eventually_ge_atTop 1).and he').exists
  choose W hW using h'
  refine ⟨τ,δ,L,W,ht,ht',hd,hd',⟨hL,fun b => (hW b).nn,fun b => (hW b).major,
    hl L W ζ (epf_rad_indep hb hL) ?_ ?_ hm⟩⟩
  · exact ⟨fun _ => Set.finite_singleton _,fun i w hw =>
      (Set.mem_singleton_iff.mp hw).symm ▸ (hW i).nn⟩
  · intro b
    refine ⟨min_le_left _ _,fun w hw => ?_⟩
    rw [Set.mem_singleton_iff.mp hw]
    exact ⟨(hW b).unit,(hW b).mass⟩

end EPFTables
