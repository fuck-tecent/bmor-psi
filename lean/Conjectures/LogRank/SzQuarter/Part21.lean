import Conjectures.LogRank.SzQuarter.Part20

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleTransfer.Polynomial
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X : Type} [Fintype X] {n k ℓ : ℕ} {U V : ℝ}
  {a P D : X → ℂ}

lemma binomial_bound {K : ℝ}
    (h : ∀ j, j ≤ n → ‖∑ i, a i * D i^j * P i^(n-j)‖ ≤ K) :
    ‖∑ i, a i * (D i + P i)^n‖ ≤ 2^n * K := by
  have he : ∑ i, a i * (D i + P i)^n =
      ∑ j ∈ range (n+1), (∑ i, a i * D i^j * P i^(n-j)) * (n.choose j:ℂ) := by
    simp only [add_pow,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (n+1), K * (n.choose j:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (h j (by rw [mem_range] at hj; omega)) (by positivity)
    _ = _ := by
      rw [← mul_sum,mul_comm]
      norm_cast
      rw [Nat.sum_range_choose]

lemma div_error_term {K : ℝ}
    (h : ∀ j, j ≤ n → ‖∑ i, a i * D i^(k+j) * P i^(n-j)‖ ≤ K) :
    ‖∑ i, a i * (-D i)^k * (D i + P i)^n‖ ≤ 2^n * K := by
  have he : ∑ i, a i * (-D i)^k * (D i + P i)^n =
      (-1:ℂ)^k * ∑ i, (a i * D i^k) * (D i + P i)^n := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_one_mul (D i),mul_pow]
    ring
  rw [he,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply binomial_bound
  intro j hj
  simpa only [pow_add,mul_assoc] using h j hj

lemma div_split (hk : k ≤ 2*ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (herr : ∀ j, ℓ ≤ j → j ≤ 2*ℓ →
      ‖∑ i, a i * D i^j * P i^(2*ℓ-j)‖ ≤ 2^ℓ * decay^j * U)
    (hread : ∀ j, j ≤ ℓ →
      ‖∑ i, a i * (D i + P i)^ℓ * D i^j * P i^(ℓ-j)‖ ≤ 2^ℓ * decay^j * V) :
    ‖∑ i, a i * (-D i)^k * (D i + P i)^(2*ℓ-k)‖ ≤
      2^ℓ * (2^ℓ * decay^ℓ * U) + 2^ℓ * (2^ℓ * V) := by
  have hd := decay_pos
  by_cases h : ℓ ≤ k
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (div_error_term (K := 2^ℓ * decay^ℓ * U) ?_)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
    intro j hj
    have ht := herr (k+j) (by omega) (by omega)
    rw [show 2*ℓ-(k+j) = 2*ℓ-k-j by omega] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.le decay_le (by omega)) (by positivity)) hU)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have he : ∑ i, a i * (-D i)^k * (D i + P i)^(2*ℓ-k) =
      ∑ i, (a i * (D i + P i)^ℓ) * (-D i)^k * (D i + P i)^(ℓ-k) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show 2*ℓ-k = ℓ+(ℓ-k) by omega,pow_add]
    ring
  rw [he]
  refine le_trans (div_error_term (K := 2^ℓ * V) ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
  intro j hj
  have ht := hread (k+j) (by omega)
  rw [show ℓ-(k+j) = ℓ-k-j by omega] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ hd.le decay_le)) hV)

theorem divide_power (he : 0 < ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (herr : ∀ j, ℓ ≤ j → j ≤ 2*ℓ →
      ‖∑ i, a i * D i^j * P i^(2*ℓ-j)‖ ≤ 2^ℓ * decay^j * U)
    (hread : ∀ j, j ≤ ℓ →
      ‖∑ i, a i * (D i + P i)^ℓ * D i^j * P i^(ℓ-j)‖ ≤ 2^ℓ * decay^j * V) :
    ‖∑ i, a i * P i^(2*ℓ)‖ ≤ U/16 + 16^ℓ * V := by
  have h := binomial_bound (D := fun i => -D i) (P := fun i => D i + P i)
    (fun k hk => div_split hk hU hV herr hread)
  simp only [neg_add_cancel_left] at h
  refine h.trans ?_
  have hcoeff : (16*decay)^ℓ ≤ 1/16 := by
    have h₁ : 0 ≤ 16*decay := by have := decay_pos; positivity
    exact (pow_le_pow_of_le_one h₁ (by norm_num [decay]) he).trans
      (by norm_num [decay])
  rw [mul_add]
  apply add_le_add
  · calc
      _ = (16*decay)^ℓ * U := by
        rw [mul_pow,pow_mul,show (16:ℝ) = 2^2*2*2 by norm_num,mul_pow,mul_pow]
        ring
      _ ≤ (1/16)*U := mul_le_mul_of_nonneg_right hcoeff hU
      _ = _ := by ring
  exact le_of_eq (by
    rw [pow_mul,show (16:ℝ) = 2^2*2*2 by norm_num,mul_pow,mul_pow]
    ring)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Division
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G X Y : Type} [Fintype H] [Fintype G] [Fintype X] [Fintype Y]
  {b k g g' s t ℓ : ℕ} {L : Gauge (Fin b → H)} {K : Gauge (Fin b → G)}
  {p : H → ℝ} {q : G → ℝ} {F F' M : ℝ} {S : Set (H → ℂ)} {T : Set (G → ℂ)}
  {z : H × G → ℂ} {v : X → H → ℂ} {w : X → G → ℂ} {c : X → ℂ}
  {A : X → Y → ℂ}

def value (v : X → H → ℂ) (w : X → G → ℂ) (z : H × G → ℂ) :=
  fun i => pair (v i) (w i) ⬝ᵥ z

def signalValue (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ) :=
  value v w (pair (lift p) (lift q))

omit [Fintype X] in
lemma padding_add (p : H → ℝ) (q : G → ℝ) (v : X → H → ℂ) (w : X → G → ℂ)
    (s t k : ℕ) (i : X) :
    padding p q v w (s+k) (t+k) i =
      padding p q v w s t i * signalValue p q v w i ^ k := by
  simp only [padding,spare,signalValue,value,dot_pair,pow_add,mul_pow]
  ring

structure InsertionData (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (p : H → ℝ) (q : G → ℝ) (F F' M : ℝ) (S : Set (H → ℂ)) (T : Set (G → ℂ))
    (g g' s t ℓ : ℕ) (z : H × G → ℂ) : Prop where
  left : Side L p F M S g
  right : Side K q F' M T g'
  length : 0 < ℓ
  spare_left : 2*ℓ*g ≤ s
  spare_right : 2*ℓ*g' ≤ t
  fit : DivSize M b ℓ
  norm : cnorm ((boost:ℂ) • z) ≤ M^2
  pair_test : PairTest (localSet p F S) (localSet q F' T) ((boost:ℂ) • z)

lemma InsertionData.bound (h : InsertionData L K p q F F' M S T g g' s t ℓ z)
    {r : ℕ} (hk : k ≤ r) (hr : r ≤ 2*ℓ) (c : X → ℂ) :
    ‖∑ i, c i * padding p q v w s t i * value v w z i ^ k *
      signalValue p q v w i ^ (r-k)‖ ≤
    2^ℓ * decay^k * cnorm (mix c (twoFilters L K v w (s+r) (t+r))) := by
  have hs : k*g ≤ s+(r-k) := le_trans
    ((Nat.mul_le_mul_right _ (hk.trans hr)).trans h.spare_left) (Nat.le_add_right _ _)
  have ht : k*g' ≤ t+(r-k) := le_trans
    ((Nat.mul_le_mul_right _ (hk.trans hr)).trans h.spare_right) (Nat.le_add_right _ _)
  have hh := insertion (v := v) (w := w) h.left h.right hs ht h.fit h.norm h.pair_test c
  rw [show s+(r-k)+k = s+r by omega,show t+(r-k)+k = t+r by omega] at hh
  refine le_trans (le_of_eq ?_) hh
  apply congrArg (fun x : ℂ => ‖x‖)
  refine sum_congr rfl fun i _ => ?_
  rw [padding_add]
  unfold value
  ring

lemma source_bound {U : Type} [Fintype U] (B : X → U → ℂ) {u : Y → ℂ} {r : ℝ}
    (hu : cnorm u ≤ r) {f : X → ℂ}
    (he : ∀ i, c i ≠ 0 → A i ⬝ᵥ u = f i) :
    cnorm (mix (fun i => c i * f i) B) ≤ r * cnorm (mix c (fun i => pair (A i) (B i))) := by
  have hh : ∀ i, c i * f i = c i * (A i ⬝ᵥ u) := by
    intro i
    by_cases hc : c i = 0
    · simp [hc]
    rw [he i hc]
  rw [funext hh]
  exact ((Reads.consume A B u).mono hu).bound ((cnorm_nn _).trans hu) c

def tested (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (A : X → Y → ℂ) (v : X → H → ℂ) (w : X → G → ℂ) (s t : ℕ) :=
  fun i => pair (A i) (twoFilters L K v w s t i)

theorem division (h : InsertionData L K p q F F' M S T g g' s t ℓ z)
    (hA : ∃ u, cnorm u ≤ 2 * 3^ℓ ∧ ∀ i, c i ≠ 0 →
      A i ⬝ᵥ u = (value v w z i + signalValue p q v w i)^ℓ) :
    ‖∑ i, c i * padding p q v w (s+2*ℓ) (t+2*ℓ) i‖ ≤
      cnorm (mix c (twoFilters L K v w (s+2*ℓ) (t+2*ℓ))) / 16 +
      100^ℓ * cnorm (mix c (tested L K A v w (s+ℓ) (t+ℓ))) := by
  obtain ⟨u,hu,he⟩ := hA
  let U := cnorm (mix c (twoFilters L K v w (s+2*ℓ) (t+2*ℓ)))
  let V := cnorm (mix c (tested L K A v w (s+ℓ) (t+ℓ)))
  let f := fun i => (value v w z i + signalValue p q v w i)^ℓ
  have hV : 0 ≤ V := cnorm_nn _
  have hsrc : cnorm (mix (fun i => c i * f i) (twoFilters L K v w (s+ℓ) (t+ℓ))) ≤
      (2*3^ℓ) * V := source_bound _ hu he
  have hh := divide_power (a := fun i => c i * padding p q v w s t i)
    (P := signalValue p q v w) (D := value v w z)
    (U := U) (V := (2*3^ℓ) * V) h.length (cnorm_nn _) (by positivity)
    (fun _ _ hk => h.bound hk le_rfl c)
  have he' : (∑ i, c i * padding p q v w (s+2*ℓ) (t+2*ℓ) i) =
      ∑ i, c i * padding p q v w s t i * signalValue p q v w i^(2*ℓ) := by
    exact sum_congr rfl fun i _ => by rw [padding_add,mul_assoc]
  rw [he']
  refine le_trans (hh ?_) (add_le_add le_rfl ?_)
  · intro j hj
    have hb := h.bound (v := v) (w := w) hj (by omega) (fun i => c i * f i)
    have hd := decay_pos
    refine le_trans (le_of_eq ?_) (hb.trans (mul_le_mul_of_nonneg_left hsrc (by positivity)))
    apply congrArg (fun x : ℂ => ‖x‖)
    exact sum_congr rfl fun i _ => by unfold f; ring
  change 16^ℓ * (2*3^ℓ * V) ≤ 100^ℓ * V
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hV
  calc
    _ ≤ 16^ℓ * (2^ℓ * (3:ℝ)^ℓ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        ((pow_one _).symm.le.trans (pow_le_pow_right₀ (by norm_num) h.length)) (by positivity))
      (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.RealParts
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G : Type} [Fintype H] [Fintype G] {r s : ℝ}

def reVec (x : H → ℂ) : H → ℝ := fun i => (x i).re

def imVec (x : H → ℂ) : H → ℝ := fun i => (x i).im

omit [Fintype H] in
lemma lift_smul (a : ℝ) (v : H → ℝ) : lift (a • v) = (a:ℂ) • lift v := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_add (v w : H → ℝ) : lift (v+w) = lift v + lift w := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_sub (v w : H → ℝ) : lift (v-w) = lift v - lift w := by
  funext i
  simp [lift]

omit [Fintype H] in
lemma lift_zero : lift (0 : H → ℝ) = 0 := by funext i; simp [lift]

omit [Fintype H] in
lemma lift_parts (x : H → ℂ) : lift (reVec x) + Complex.I • lift (imVec x) = x := by
  funext i
  simp only [reVec,imVec,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm,Complex.re_add_im]

omit [Fintype H] in
lemma lift_re (x : H → ℂ) : lift (reVec x) = (1/2:ℂ) • (x + star x) := by
  funext i
  simp only [lift,reVec,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

omit [Fintype H] in
lemma lift_im (x : H → ℂ) : lift (imVec x) = (-Complex.I/2) • (x - star x) := by
  funext i
  simp only [lift,imVec,Pi.smul_apply,Pi.sub_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,Complex.sub_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show -Complex.I / 2 * (2 * ((x i).im:ℂ) * Complex.I) =
      -Complex.I^2 * ((x i).im:ℂ) by ring,Complex.I_sq]
  ring

lemma reVec_norm (x : H → ℂ) : vnorm (reVec x) ≤ cnorm x := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma imVec_norm (x : H → ℂ) : vnorm (imVec x) ≤ cnorm x := by
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [Fintype G] in
lemma opC_re (A : Matrix G H ℝ) (v : H → ℂ) :
    reVec (opC A v) = A *ᵥ reVec v := mul_re _ _

omit [Fintype G] in
lemma opC_im (A : Matrix G H ℝ) (v : H → ℂ) :
    imVec (opC A v) = A *ᵥ imVec v := mul_im _ _

omit [Fintype G] in
lemma opC_star (A : Matrix G H ℝ) (v : H → ℂ) :
    opC A (star v) = star (opC A v) := by
  funext i
  simp only [opC,mulVec,dotProduct,Pi.star_apply,Matrix.map_apply,
    star_sum,star_mul',Complex.star_def,Complex.conj_ofReal]

omit [Fintype G] in
lemma opC_sub (A : Matrix G H ℝ) (x y : H → ℂ) :
    opC A (x-y) = opC A x - opC A y := mulVec_sub _ _ _

lemma admC_star {N : Gauge H} {v : H → ℂ} (h : N.admC v) : N.admC (star v) := by
  refine ⟨by rw [cnorm_star]; exact h.1,?_⟩
  intro j
  change cnorm (opC (N.B j) (star v)) ≤ 1
  rw [opC_star,cnorm_star]
  exact h.2 _

lemma admC_lift {N : Gauge H} {v : H → ℝ} (h : N.adm v) : N.admC (lift v) := by
  refine ⟨by rw [cnorm_lift]; exact h.1,?_⟩
  intro j
  rw [mul_lift,cnorm_lift]
  exact h.2 _

omit [Fintype H] in
lemma pw_smul (a : ℂ) (v : H → ℂ) (n : ℕ) :
    pw n (a • v) = a^n • pw n v := by
  funext i
  simp [pw,prod_mul_distrib]

omit [Fintype H] in
lemma powR_smul (a : ℝ) (v : H → ℝ) (n : ℕ) :
    powR n (a • v) = a^n • powR n v := by
  funext i
  simp [powR,prod_mul_distrib]

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ i, W i)} {x y : (∀ i, W i) → ℂ}

omit [∀ j, Fintype (W j)] in
lemma star_product (w : ∀ i, W i → ℂ) :
    star (product w) = product (fun i => star (w i)) := by
  funext a
  simp only [product,Pi.star_apply,Complex.star_def,map_prod]

omit [∀ j, Fintype (W j)] in
lemma lift_product (w : ∀ i, W i → ℝ) :
    lift (product w) = product (fun i => lift (w i)) := by
  funext a
  simp only [product,lift,Complex.ofReal_prod]

lemma Tests.conjugate (h : Tests N x r) : Tests N (star x) r := by
  intro w hw
  have he := admC_star hw
  rw [star_product] at he
  have hu := h _ he
  rwa [← star_product,star_dotProduct,norm_star,dotProduct_comm] at hu

lemma Tests.mono (h : Tests N x r) (h' : r ≤ s) : Tests N x s :=
  fun _ hw => (h _ hw).trans h'

lemma Tests.scale (h : Tests N x r) (a : ℂ) : Tests N (a • x) (‖a‖ * r) := by
  intro w hw
  rw [dotProduct_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ hw) (norm_nonneg _)

lemma Tests.add (h : Tests N x r) (h' : Tests N y s) : Tests N (x+y) (r+s) := by
  intro w hw
  rw [dotProduct_add]
  exact (norm_add_le _ _).trans (add_le_add (h _ hw) (h' _ hw))

lemma Tests.sub (h : Tests N x r) (h' : Tests N y s) : Tests N (x-y) (r+s) := by
  intro w hw
  rw [dotProduct_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hw) (h' _ hw))

lemma Tests.re (h : Tests N x r) : Tests N (lift (reVec x)) r := by
  rw [lift_re]
  refine ((h.add h.conjugate).scale _).mono ?_
  norm_num
  linarith

lemma Tests.im (h : Tests N x r) : Tests N (lift (imVec x)) r := by
  rw [lift_im]
  refine ((h.sub h.conjugate).scale _).mono ?_
  norm_num
  linarith

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ConvexMean
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {R ε : ℝ} {n : ℕ}

lemma vnorm_add (x y : H → ℝ) : vnorm (x+y) ≤ vnorm x + vnorm y := by
  rw [← cnorm_lift,lift_add]
  simpa only [cnorm_lift] using cnorm_add (lift x) (lift y)

lemma vnorm_sub (x y : H → ℝ) : vnorm (x-y) ≤ vnorm x + vnorm y := by
  rw [← cnorm_lift,lift_sub]
  simpa only [cnorm_lift] using cnorm_sub (lift x) (lift y)

lemma vnorm_zero : vnorm (0 : H → ℝ) = 0 := by simp [vnorm]

lemma vnorm_eq_zero {x : H → ℝ} : vnorm x = 0 ↔ x = 0 := by
  rw [← dot_eq_zero,← vnorm_sq,sq_eq_zero_iff]

lemma vnorm_add_sq (x y : H → ℝ) :
    vnorm (x+y)^2 = vnorm x^2 + vnorm y^2 + 2*(x ⬝ᵥ y) := by
  rw [vnorm_sq,vnorm_sq,vnorm_sq,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x]
  ring

lemma vnorm_sub_sq (x y : H → ℝ) :
    vnorm (x-y)^2 = vnorm x^2 + vnorm y^2 - 2*(x ⬝ᵥ y) := by
  rw [vnorm_sq,vnorm_sq,vnorm_sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_comm y x]
  ring

def unitReal (v : H → ℝ) := (vnorm v)⁻¹ • v

lemma unitReal_pair (v : H → ℝ) : v ⬝ᵥ unitReal v = vnorm v := by
  rw [unitReal,dotProduct_smul,smul_eq_mul,← vnorm_sq,sq]
  by_cases h : vnorm v = 0
  · simp [h]
  exact inv_mul_cancel_left₀ h _

lemma unitReal_norm (v : H → ℝ) : vnorm (unitReal v) ≤ 1 := by
  rw [unitReal,vnorm_scale,abs_of_nonneg (inv_nonneg.mpr (vnorm_nn _))]
  by_cases h : vnorm v = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

lemma vnorm_sum_sq (v : Fin n → ℝ) :
    (∑ i, v i)^2 ≤ (n:ℝ) * ∑ i, (v i)^2 := by
  have hh := dot_cs (fun _ : Fin n => (1:ℝ)) v
  simpa only [dotProduct,sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    one_mul,mul_one] using hh

variable {S : Set (H → ℝ)} {v : H → ℝ}

def meanR (a : Fin n → H → ℝ) := (n:ℝ)⁻¹ • ∑ i, a i

lemma greedy_step (hv : vnorm v ≤ R)
    (h : ∀ x, ∃ d ∈ S, vnorm d ≤ R ∧ x ⬝ᵥ v ≤ x ⬝ᵥ d) (n : ℕ) :
    ∃ a : Fin n → H → ℝ, (∀ i, a i ∈ S) ∧
      vnorm ((n:ℝ) • v - ∑ i, a i)^2 ≤ n*(4*R^2) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [vnorm_zero]⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih
    let u := (n:ℝ) • v - ∑ i, a i
    obtain ⟨d,hd,hb,hh⟩ := h u
    refine ⟨Fin.cons d a,?_,?_⟩
    · intro i
      exact Fin.cases hd (fun j => ha j) i
    have hsub := pow_le_pow_left₀ (vnorm_nn _) ((vnorm_sub v d).trans (add_le_add hv hb)) 2
    have hcross : u ⬝ᵥ (v-d) ≤ 0 := by rw [dotProduct_sub]; exact sub_nonpos.mpr hh
    have heq : ((n+1:ℕ):ℝ) • v - ∑ i, Fin.cons d a i = u + (v-d) := by
      rw [Fin.sum_univ_succ,Nat.cast_succ,add_smul,one_smul,Fin.cons_zero]
      simp only [Fin.cons_succ]
      unfold u
      abel
    rw [heq,vnorm_add_sq,Nat.cast_succ]
    change vnorm u ^ 2 ≤ _ at he
    linarith only [he,hsub,hcross]

theorem greedy_average (hv : vnorm v ≤ R)
    (h : ∀ x, ∃ d ∈ S, vnorm d ≤ R ∧ x ⬝ᵥ v ≤ x ⬝ᵥ d)
    (hn : 0 < (n:ℝ)) (he : 0 ≤ ε) (hfit : 4*R^2 ≤ ε^2*n) :
    ∃ a : Fin n → H → ℝ, (∀ i, a i ∈ S) ∧ vnorm (v-meanR a) ≤ ε := by
  obtain ⟨a,ha,hb⟩ := greedy_step hv h n
  refine ⟨a,ha,le_of_sq_le_sq ?_ he⟩
  have heq : v-meanR a = (n:ℝ)⁻¹ • ((n:ℝ) • v - ∑ i, a i) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
    rfl
  rw [heq,vnorm_scale,abs_of_pos (inv_pos.mpr hn),mul_pow,inv_pow,
    inv_mul_le_iff₀ (by positivity)]
  exact hb.trans ((mul_le_mul_of_nonneg_left hfit hn.le).trans_eq (by ring))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.GaugeValue
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G : Type} [Fintype H] [Fintype G] {Y : Gauge H} {R s : ℝ}

def output (Y : Gauge H) : Option Y.J → Type
  | none => H
  | some j => Y.E j

instance (Y : Gauge H) (j : Option Y.J) : Fintype (output Y j) := match j with
  | none => inferInstanceAs (Fintype H)
  | some i => inferInstanceAs (Fintype (Y.E i))

def observe (Y : Gauge H) : ∀ j, Matrix (output Y j) H ℝ
  | none => (1 : Mat H)
  | some j => Y.B j

def gaugeValue (Y : Gauge H) (x : H → ℝ) :=
  univ.sup' univ_nonempty (fun j => vnorm (observe Y j *ᵥ x))

lemma observed_value (Y : Gauge H) (x : H → ℝ) (j : Option Y.J) :
    vnorm (observe Y j *ᵥ x) ≤ gaugeValue Y x :=
  le_sup' (fun j => vnorm (observe Y j *ᵥ x)) (mem_univ _)

lemma value_eq (Y : Gauge H) (x : H → ℝ) :
    ∃ j, gaugeValue Y x = vnorm (observe Y j *ᵥ x) := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun j => vnorm (observe Y j *ᵥ x))
  exact ⟨j,hj⟩

lemma value_le {x : H → ℝ} {a : ℝ}
    (h : ∀ j, vnorm (observe Y j *ᵥ x) ≤ a) : gaugeValue Y x ≤ a :=
  sup'_le _ _ fun j _ => h j

lemma norm_le_value (Y : Gauge H) (x : H → ℝ) : vnorm x ≤ gaugeValue Y x := by
  have h := observed_value Y x none
  change vnorm ((1 : Mat H) *ᵥ x) ≤ _ at h
  rwa [one_mulVec] at h

lemma value_nn (Y : Gauge H) (x : H → ℝ) : 0 ≤ gaugeValue Y x :=
  (vnorm_nn x).trans (norm_le_value _ _)

lemma value_zero (Y : Gauge H) : gaugeValue Y 0 = 0 :=
  le_antisymm (value_le fun j => by rw [mulVec_zero,vnorm_zero]) (value_nn _ _)

lemma value_eq_zero {x : H → ℝ} : gaugeValue Y x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact vnorm_eq_zero.mp (le_antisymm ((norm_le_value _ _).trans_eq h) (vnorm_nn x))
  rintro rfl
  exact value_zero _

lemma adm_iff {x : H → ℝ} : Y.adm x ↔ gaugeValue Y x ≤ 1 := by
  constructor
  · intro h
    apply value_le
    rintro (_|j)
    · change vnorm ((1 : Mat H) *ᵥ x) ≤ 1
      rw [one_mulVec]
      exact h.1
    exact h.2 j
  intro h
  exact ⟨(norm_le_value _ _).trans h,fun j => (observed_value Y x (some j)).trans h⟩

lemma observed_bound (hR : 1 ≤ R) (h : ∀ j, Bound (Y.B j) R) (j : Option Y.J) :
    Bound (observe Y j) R := by
  cases j with
  | none =>
    intro x
    change vnorm ((1 : Mat H) *ᵥ x) ≤ _
    rw [one_mulVec]
    exact le_mul_of_one_le_left (vnorm_nn _) hR
  | some i => exact h i

lemma value_bound (hR : 1 ≤ R) (h : ∀ j, Bound (Y.B j) R) (x : H → ℝ) :
    gaugeValue Y x ≤ R*vnorm x := value_le fun j => observed_bound hR h j x

lemma value_scale (Y : Gauge H) (a : ℝ) (x : H → ℝ) :
    gaugeValue Y (a • x) = |a| * gaugeValue Y x := by
  refine le_antisymm (value_le ?_) ?_
  · intro j
    rw [mulVec_smul,vnorm_scale]
    exact mul_le_mul_of_nonneg_left (observed_value _ _ _) (abs_nonneg _)
  obtain ⟨j,hj⟩ := value_eq Y x
  rw [hj,← vnorm_scale,← mulVec_smul]
  exact observed_value _ _ _

def normalize (Y : Gauge H) (x : H → ℝ) := (gaugeValue Y x)⁻¹ • x

lemma normalize_adm (Y : Gauge H) (x : H → ℝ) : Y.adm (normalize Y x) := by
  rw [adm_iff,normalize,value_scale,abs_of_nonneg (inv_nonneg.mpr (value_nn _ _))]
  by_cases h : gaugeValue Y x = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

lemma normalize_eq (Y : Gauge H) (x : H → ℝ) :
    gaugeValue Y x • normalize Y x = x := by
  by_cases h : gaugeValue Y x = 0
  · rw [value_eq_zero.mp h,value_zero,zero_smul]
  rw [normalize,smul_smul,mul_inv_cancel₀ h,one_smul]

lemma value_support {z : H → ℝ} (h : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ s)
    (x : H → ℝ) : |x ⬝ᵥ z| ≤ gaugeValue Y x * s := by
  have hh := mul_le_mul_of_nonneg_left (h _ (normalize_adm Y x)) (value_nn Y x)
  have he : |x ⬝ᵥ z| = gaugeValue Y x * |normalize Y x ⬝ᵥ z| := by
    conv_lhs => rw [← normalize_eq Y x]
    rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_nonneg (value_nn _ _)]
  exact he.le.trans hh

lemma bound_tr {B : Matrix G H ℝ} (h : Bound B R) (hr : 0 ≤ R) : Bound Bᵀ R := by
  intro x
  apply real_dual_bound (mul_nonneg hr (vnorm_nn _))
  intro y hy
  rw [dotProduct_comm,← mv_dot,dotProduct_comm]
  exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right
    ((h _).trans (mul_le_of_le_one_right hr hy)) (vnorm_nn _))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Price
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H : Type} [Fintype H] {Y : Gauge H} {R : ℝ} {z : H → ℝ} {n : ℕ}

def priceAtoms (Y : Gauge H) : Set (H → ℝ) :=
  {d | ∃ j, ∀ x, (x ⬝ᵥ d)^2 ≤ vnorm (observe Y j *ᵥ x)^2}

lemma price_support (hR : 1 ≤ R) (hY : ∀ j, Bound (Y.B j) R)
    (hz : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ 1) (x : H → ℝ) :
    ∃ d ∈ priceAtoms Y, vnorm d ≤ R ∧ x ⬝ᵥ z ≤ x ⬝ᵥ d := by
  obtain ⟨j,hj⟩ := value_eq Y x
  let B := observe Y j
  let v := unitReal (B *ᵥ x)
  have hv : vnorm v ≤ 1 := unitReal_norm _
  have hr := zero_le_one.trans hR
  refine ⟨Bᵀ *ᵥ v,⟨j,?_⟩,(bound_tr (observed_bound hR hY j) hr v).trans
    (mul_le_of_le_one_right hr hv),?_⟩
  · intro u
    rw [dotProduct_comm,← mv_dot,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) hv)) 2
  have hh := (le_abs_self _).trans (value_support hz x)
  rw [mul_one,hj] at hh
  rw [dotProduct_comm x (Bᵀ *ᵥ v),← mv_dot,dotProduct_comm v]
  exact hh.trans_eq (unitReal_pair _).symm

def priceGram (Y : Gauge H) (t : Fin n → Option Y.J) : Mat H :=
  (n:ℝ)⁻¹ • ∑ i, (observe Y (t i))ᵀ * observe Y (t i)

lemma priceGram_psd (Y : Gauge H) (t : Fin n → Option Y.J) :
    (priceGram Y t).PosSemidef :=
  (posSemidef_sum _ fun _ _ => gram_psd _).smul (by positivity)

def priceMap (Y : Gauge H) (t : Fin n → Option Y.J) : Mat H := root (priceGram_psd Y t)

lemma priceMap_norm (Y : Gauge H) (t : Fin n → Option Y.J) (x : H → ℝ) :
    vnorm (priceMap Y t *ᵥ x)^2 =
      (n:ℝ)⁻¹ * ∑ i, vnorm (observe Y (t i) *ᵥ x)^2 := by
  rw [vnorm_sq,← quad_gram,priceMap,root_gram,priceGram,quad_smul,quad_sum]
  simp only [quad_gram,vnorm_sq]

lemma priceMap_unit (t : Fin n → Option Y.J) (hn : 0 < (n:ℝ))
    {x : H → ℝ} (hx : Y.adm x) : vnorm (priceMap Y t *ᵥ x) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [priceMap_norm,inv_mul_le_iff₀ hn,one_pow,mul_one]
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (vnorm_nn _) ((observed_value _ _ _).trans (adm_iff.mp hx)) 2
    _ = _ := by simp

lemma priceMap_fit (t : Fin n → Option Y.J) (hn : 0 < (n:ℝ))
    {a : Fin n → H → ℝ}
    (ha : ∀ i x, (x ⬝ᵥ a i)^2 ≤ vnorm (observe Y (t i) *ᵥ x)^2) :
    ∃ b, vnorm b ≤ 1 ∧ (priceMap Y t)ᵀ *ᵥ b = meanR a := by
  let B := priceMap Y t
  have hs : ∀ x, (x ⬝ᵥ meanR a)^2 ≤ 1 * ((Bᵀᵀ *ᵥ x) ⬝ᵥ (Bᵀᵀ *ᵥ x)) := by
    intro x
    rw [transpose_transpose,one_mul,← vnorm_sq,meanR,dotProduct_smul,smul_eq_mul,
      dotProduct_sum,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    unfold B
    rw [priceMap_norm,sq (n:ℝ),mul_assoc,mul_inv_cancel_left₀ hn.ne']
    exact (vnorm_sum_sq _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i x) hn.le)
  obtain ⟨he,hb⟩ := solve_bound Bᵀ zero_le_one hs
  exact ⟨_,le_of_sq_le_sq (by rw [vnorm_sq,one_pow]; exact hb) zero_le_one,he⟩

theorem choose_price (hR : 1 ≤ R) (hY : ∀ j, Bound (Y.B j) R)
    (hz : ∀ u, Y.adm u → |u ⬝ᵥ z| ≤ 1) (hv : vnorm z ≤ R)
    (hn : 4*R^2 ≤ (n:ℝ)) :
    ∃ (t : Fin n → Option Y.J) (b : H → ℝ),
      vnorm b ≤ 1 ∧ vnorm (z - (priceMap Y t)ᵀ *ᵥ b) ≤ 1 := by
  have hp : 0 < (n:ℝ) := by nlinarith only [hR,hn]
  obtain ⟨a,ha,hb⟩ := greedy_average hv (price_support hR hY hz)
    hp zero_le_one (by rwa [one_pow,one_mul])
  have hh : ∀ i, ∃ j, ∀ x, (x ⬝ᵥ a i)^2 ≤ vnorm (observe Y j *ᵥ x)^2 := ha
  choose t ht using hh
  obtain ⟨b,hb',he⟩ := priceMap_fit t hp ht
  exact ⟨t,b,hb',by rwa [he]⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.LocalMaps
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {b : ℕ}
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {V : Mat (Fin b → ∀ i, W i)} {F M R d : ℝ}

lemma ProductFilter.threshold (h : ProductFilter N M b V) (hd : 0 < d)
    {z : (∀ i, W i) → ℝ} (hz : vnorm z ≤ (64*d)*(M-1))
    (ht : Tests N (lift z) d) :
    vnorm (V *ᵥ powR b z) ≤ (1024*d)^b := by
  have hpos : 0 < 64*d := by positivity
  have hzs : vnorm ((64*d)⁻¹ • z) ≤ M-1 := by
    rwa [vnorm_scale,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
  have hts : Tests N (lift ((64*d)⁻¹ • z)) (1/64) := by
    rw [lift_smul]
    refine (ht.scale _).mono ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
    linarith
  have ht' := h.test _ hzs hts
  rw [powR_smul,mulVec_smul,vnorm_scale,abs_of_pos (by positivity),inv_pow,
    inv_mul_le_iff₀ (pow_pos hpos _),← mul_pow,show (64*d)*16 = 1024*d by ring] at ht'
  exact ht'

lemma ProductFilter.pullback (h : ProductFilter N M b V)
    {w : ∀ i, W i → ℂ} (hw : N.admC (product w)) :
    ∃ u, cnorm u ≤ 2 ∧ ∀ y, opC V (pw b y) ⬝ᵥ u = (y ⬝ᵥ product w)^b := by
  obtain ⟨u,hu,he⟩ := h.source w hw
  exact ⟨u,hu,fun y => by rw [opC_dot,he,dot_pw]⟩

def firstTests (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (x : H → ℝ) (r : ℝ) : Prop :=
  ∀ i, Tests N (lift (A i *ᵥ x)) r

def firstAtoms (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (F : ℝ) : Set (H → ℂ) :=
  {x | ∃ i w a, N.admC (product w) ∧ ‖a‖ = 1 ∧
    x = (a * ((F/4096:ℝ):ℂ)) • adj (A i) (product w)}

def firstList (A : I → Matrix (∀ i, W i) H ℝ)
    (V : Mat (Fin b → ∀ i, W i)) (F : ℝ) : Gauge (Fin b → H) where
  J := I
  E _ := Fin b → ∀ i, W i
  B i := (F/1024)^b • (V * powM b (A i))

omit [Fintype H] [Fintype I] in
lemma first_phases (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ) (F : ℝ) :
    HasPhases (firstAtoms N A F) := by
  rintro _ ⟨i,w,a,hw,ha,rfl⟩ c hc
  exact ⟨i,w,c*a,hw,by rw [norm_mul,hc,ha,one_mul],by rw [smul_smul,mul_assoc]⟩

lemma first_bound (h : ProductFilter N M b V) (hb : 0 < b)
    (hf : 1 ≤ F) (hr : 1 ≤ R) (hm : F*R ≤ M) (ha : ∀ i, Bound (A i) R) :
    LocalBound (firstList A V F) (firstAtoms N A F) M := by
  have hF : 0 < F := by linarith only [hf]
  have hR : 0 < R := by linarith only [hr]
  rintro _ ⟨i,w,a,hw,hpa,rfl⟩
  constructor
  · rw [cnorm_smul,norm_mul,hpa,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact (mul_le_mul (by linarith only [hF] : F/4096 ≤ F)
      ((bound_adj (ha i) hR.le _).trans (mul_le_of_le_one_right hR.le hw.1))
      (cnorm_nn _) hF.le).trans hm
  obtain ⟨u,hu,he⟩ := h.pullback hw
  refine ⟨(1/4)^b * 2,⟨i,(a/4)^b • u,?_,?_⟩,?_⟩
  · change cnorm ((a/4)^b • u) ≤ _
    rw [cnorm_smul,norm_pow,norm_div,hpa,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · intro v
    change opC ((F/1024)^b • (V * powM b (A i))) (pw b v) ⬝ᵥ ((a/4)^b • u) = _
    rw [opC_scale,opC_mul,opC_powM,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,he,dotProduct_smul,smul_eq_mul,dot_adj,
      Complex.ofReal_pow,← mul_pow,← mul_pow]
    apply congrArg (· ^ b)
    simp only [Complex.ofReal_div,Complex.ofReal_ofNat,opC]
    ring
  rw [← mul_assoc,← mul_pow]
  have he' : (2*(1/4:ℝ))^b ≤ 2*(1/4:ℝ) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb).trans_eq (pow_one _)
  linarith only [he']

lemma first_small (h : ProductFilter N M b V)
    (hf : 1 ≤ F) (hr : 1 ≤ R) (hm : F*R ≤ M-1) (ha : ∀ i, Bound (A i) R)
    {x : H → ℝ} (hx : vnorm x ≤ 1) (ht : firstTests N A x (1/F)) :
    ∀ i : (firstList A V F).J, cnorm (opC ((firstList A V F).B i) (pw b (lift x))) ≤ 1 := by
  have hF : 0 < F := by linarith only [hf]
  have hR : 0 < R := by linarith only [hr]
  have hh : ∀ i : I, vnorm (((F/1024)^b • (V * powM b (A i))) *ᵥ powR b x) ≤ 1 := by
    intro i
    have hb : vnorm (A i *ᵥ x) ≤ (64*(1/F))*(M-1) := by
      refine ((ha i x).trans (mul_le_of_le_one_right hR.le hx)).trans ?_
      field_simp
      nlinarith only [hm,mul_pos hF hR]
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by positivity),← mulVec_mulVec,powM_mul]
    refine (mul_le_mul_of_nonneg_left (h.threshold (by positivity) hb (ht i))
      (by positivity)).trans ?_
    rw [← mul_pow,show F/1024 * (1024 * (1/F)) = 1 by field_simp,one_pow]
  intro i
  rw [← lift_pow,opC_lift,cnorm_lift]
  exact hh i

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.LocalPolar
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {b : ℕ}
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {Y : Gauge H} {F M R : ℝ} {p : H → ℝ} {x : H → ℂ} {S : Set (H → ℂ)}

def secondAtoms (Y : Gauge H) : Set (H → ℂ) :=
  (fun d => (1/4096:ℂ) • d) '' atoms Y

omit [Fintype H] in
lemma second_phases (Y : Gauge H) : HasPhases (secondAtoms Y) := by
  rintro _ ⟨d,hd,rfl⟩ a ha
  obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hd
  have hh : cnorm (a • u) ≤ 1 := by rw [cnorm_smul,ha,one_mul]; exact hu
  exact ⟨_,mem_atoms Y j hh,by simp only [adj,mulVec_smul,smul_comm (1/4096:ℂ)]⟩

lemma second_bound (Y : Gauge H) (hR : 1 ≤ R) (hm : R ≤ M)
    (hY : ∀ j, Bound (Y.B j) R) (b : ℕ) :
    LocalBound (observations Y b) (secondAtoms Y) M := by
  rintro _ ⟨d,hd,rfl⟩
  constructor
  · rw [cnorm_smul]
    exact (mul_le_of_le_one_left (cnorm_nn _) (by norm_num)).trans
      ((atom_bound hY (zero_le_one.trans hR) d hd).trans hm)
  obtain ⟨j,u,hu,he⟩ := repeated_atom Y b hd
  refine ⟨(1/4096)^b,⟨j,(1/4096:ℂ)^b • u,?_,?_⟩,?_⟩
  · rw [cnorm_smul,norm_pow]
    norm_num
    exact hu
  · intro v
    rw [dotProduct_smul,smul_eq_mul,he,dotProduct_smul,smul_eq_mul,mul_pow]
  rw [← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma second_small (Y : Gauge H) {x : H → ℝ} (hx : Y.adm x) (b : ℕ) :
    ∀ i : (observations Y b).J,
      cnorm (opC ((observations Y b).B i) (pw b (lift x))) ≤ 1 := by
  have ht : ∀ j : Y.J, cnorm (opC (powM b (Y.B j)) (pw b (lift x))) ≤ 1 := by
    intro j
    rw [opC_powM,opC_lift,cnorm_pw,cnorm_lift]
    exact pow_le_one₀ (vnorm_nn _) (hx.2 j)
  exact ht

def perp (p : H → ℝ) (x : H → ℂ) := x - (x ⬝ᵥ lift p) • lift p

lemma perp_dot (hp : vnorm p = 1) (x : H → ℂ) : perp p x ⬝ᵥ lift p = 0 := by
  rw [perp,sub_dotProduct,smul_dotProduct,smul_eq_mul,dot_lift,← vnorm_sq,hp,
    one_pow,Complex.ofReal_one,mul_one,sub_self]

lemma UnitTests.base (h : UnitTests (localSet p F S) x) : cnorm x ≤ 1 :=
  h.norm (local_unit _ _ _)

lemma UnitTests.perp_bound (h : UnitTests (localSet p F S) x)
    (hp : vnorm p = 1) (hf : 0 < F) : cnorm (perp p x) ≤ 1/F := by
  let u := unitDual (perp p x)
  have ho : u ⬝ᵥ lift p = 0 := by
    rw [show u = unitDual (perp p x) from rfl,unitDual,smul_dotProduct,
      star_dotProduct,star_lift,dotProduct_comm,perp_dot hp,star_zero,smul_zero]
  have he : x ⬝ᵥ u = (cnorm (perp p x) : ℂ) := by
    have ht : perp p x ⬝ᵥ u = _ := dual_pair (perp p x)
    rw [perp,sub_dotProduct,smul_dotProduct,dotProduct_comm (lift p),ho,smul_zero,sub_zero] at ht
    exact ht
  have hd : (F:ℂ) • u ∈ localSet p F S := by
    refine Or.inr (Or.inl ⟨by rw [smul_dotProduct,ho,smul_zero],?_⟩)
    rw [cnorm_real_smul,abs_of_pos hf]
    exact mul_le_of_le_one_right hf.le (dual_le _)
  have hh := h _ hd
  rw [dotProduct_smul,smul_eq_mul,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hf,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)] at hh
  rwa [le_div_iff₀ hf,mul_comm]

lemma UnitTests.first (h : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hf : 0 < F) (i : I) : Tests N (opC (A i) x) (4096/F) := by
  intro w hw
  have hd : ((F/4096:ℝ):ℂ) • adj (A i) (product w) ∈ localSet p F (firstAtoms N A F) :=
    Or.inr (Or.inr ⟨i,w,1,hw,norm_one,by rw [one_mul]⟩)
  have hh := h _ hd
  rw [dotProduct_smul,smul_eq_mul,dot_adj,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)] at hh
  rw [dotProduct_comm,le_div_iff₀ hf,opC]
  linarith only [hh]

lemma UnitTests.projected (h : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hp : vnorm p = 1) (hf : 0 < F) (ht : firstTests N A p (1/F)) (i : I) :
    Tests N (opC (A i) (perp p x)) (4097/F) := by
  have hh := cs x (lift p)
  rw [cnorm_lift,hp,mul_one] at hh
  rw [perp,opC_sub,opC_smul,opC_lift]
  refine ((h.first hf i).sub ((ht i).scale _)).mono ?_
  have hm := mul_le_of_le_one_left (by positivity : 0 ≤ 1/F) (hh.trans h.base)
  linarith only [hm,show 4097/F = 4096/F + 1/F by ring]

lemma UnitTests.second (h : UnitTests (localSet p F (secondAtoms Y)) x)
    (j : Y.J) : cnorm (opC (Y.B j) x) ≤ 4096 := by
  apply atom_eval (N := Y)
  intro d hd
  have hu := h ((1/4096:ℂ) • d) (Or.inr (Or.inr ⟨d,hd,rfl⟩))
  rw [dotProduct_smul,smul_eq_mul,norm_mul] at hu
  norm_num at hu
  linarith only [hu,Complex.re_le_norm (x ⬝ᵥ d)]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Cap
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)]
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {Y : Gauge G} {F a b : ℝ} {p : H → ℝ} {q : G → ℝ}
  {x : H → ℂ} {y : G → ℂ} {Z : H × G → ℝ}

def gap : ℝ := 10^30

lemma gap_large : 4 ≤ gap := by norm_num [gap]

lemma gap_pos : 0 < gap := by norm_num [gap]

def Cap (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (F : ℝ) (Z : H × G → ℝ) : Prop :=
  ∀ u v, vnorm u ≤ 1 → firstTests N A u 1 → Y.adm v →
    |prodVec u v ⬝ᵥ Z| ≤ 2*F/gap

lemma adm_scale (ha : 0 < a) {v : G → ℝ}
    (hv : vnorm v ≤ a) (hY : ∀ j, vnorm (Y.B j *ᵥ v) ≤ a) :
    Y.adm (a⁻¹ • v) := by
  refine ⟨?_,fun j => ?_⟩
  · rwa [vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  rw [mulVec_smul,vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  exact hY _

lemma first_scale (ha : 0 < a) {u : H → ℝ} (h : firstTests N A u a) :
    firstTests N A (a⁻¹ • u) 1 := by
  intro i
  rw [mulVec_smul,lift_smul]
  refine ((h i).scale _).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']

omit [Fintype H] [Fintype G] in
lemma prodVec_scale (r t : ℝ) (u : H → ℝ) (v : G → ℝ) :
    prodVec (r • u) (t • v) = (r*t) • prodVec u v := by
  funext i
  simp only [prodVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma Cap.bound (h : Cap N A Y F Z) (ha : 0 < a) (hb : 0 < b)
    {u : H → ℝ} {v : G → ℝ} (hu : vnorm u ≤ a) (hv : vnorm v ≤ b)
    (h₁ : firstTests N A u a) (h₂ : ∀ j, vnorm (Y.B j *ᵥ v) ≤ b) :
    ‖pair (lift u) (lift v) ⬝ᵥ lift Z‖ ≤ (a*b) * (2*F/gap) := by
  have hu' : vnorm (a⁻¹ • u) ≤ 1 := by
    rwa [vnorm_scale,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,mul_one]
  have hh := h _ _ hu' (first_scale ha h₁) (adm_scale hb hv h₂)
  rw [prodVec_scale,smul_dotProduct,smul_eq_mul,← mul_inv,abs_mul,
    abs_of_pos (by positivity : 0 < (a*b)⁻¹),inv_mul_le_iff₀ (by positivity)] at hh
  rwa [← lift_pair,dot_lift,Complex.norm_real,Real.norm_eq_abs]

omit [Fintype H] [Fintype G] in
lemma pair_parts_left (x : H → ℂ) (y : G → ℂ) :
    pair x y = pair (lift (reVec x)) y + Complex.I • pair (lift (imVec x)) y := by
  funext i
  have he := congrFun (lift_parts x) i.1
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  rw [← he]
  ring

omit [Fintype H] [Fintype G] in
lemma pair_parts_right (x : H → ℂ) (y : G → ℂ) :
    pair x y = pair x (lift (reVec y)) + Complex.I • pair x (lift (imVec y)) := by
  funext i
  have he := congrFun (lift_parts y) i.2
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he ⊢
  rw [← he]
  ring

lemma parts_bound {a b z : H → ℂ} {r : ℝ}
    (h : ‖a ⬝ᵥ z‖ ≤ r) (h' : ‖b ⬝ᵥ z‖ ≤ r) :
    ‖(a + Complex.I • b) ⬝ᵥ z‖ ≤ 2*r := by
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rwa [norm_mul,Complex.norm_I,one_mul]

lemma Cap.complex (h : Cap N A Y F Z) (ha : 0 < a) (hb : 0 < b)
    (hu : cnorm x ≤ a) (hv : cnorm y ≤ b)
    (h₁ : ∀ i, Tests N (opC (A i) x) a)
    (h₂ : ∀ j, cnorm (opC (Y.B j) y) ≤ b) :
    ‖pair x y ⬝ᵥ lift Z‖ ≤ 2*(2*((a*b) * (2*F/gap))) := by
  have hu' : ∀ u, vnorm u ≤ a → firstTests N A u a →
      ‖pair (lift u) y ⬝ᵥ lift Z‖ ≤ 2*((a*b) * (2*F/gap)) := by
    intro u hu' h₁'
    rw [pair_parts_right]
    exact parts_bound
      (h.bound ha hb hu' ((reVec_norm _).trans hv) h₁'
        (fun j => by rw [← opC_re]; exact (reVec_norm _).trans (h₂ _)))
      (h.bound ha hb hu' ((imVec_norm _).trans hv) h₁'
        (fun j => by rw [← opC_im]; exact (imVec_norm _).trans (h₂ _)))
  rw [pair_parts_left]
  exact parts_bound
    (hu' _ ((reVec_norm _).trans hu) (fun i => by rw [← opC_re]; exact (h₁ i).re))
    (hu' _ ((imVec_norm _).trans hu) (fun i => by rw [← opC_im]; exact (h₁ i).im))

lemma Cap.projected (h : Cap N A Y F Z) (hf : 0 < F)
    (hp : vnorm p = 1) (ht : firstTests N A p (1/F))
    (hu : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hv : UnitTests (localSet q gap (secondAtoms Y)) y) :
    ‖pair (perp p x) y ⬝ᵥ lift Z‖ ≤ 1/(10:ℝ)^16 := by
  have h₁ : cnorm (perp p x) ≤ 4097/F := (hu.perp_bound hp hf).trans
    (div_le_div_of_nonneg_right (by norm_num) hf.le)
  have h₂ : cnorm y ≤ 4096 := hv.base.trans (by norm_num)
  refine (h.complex (by positivity) (by norm_num) h₁ h₂
    (hu.projected hp hf ht) hv.second).trans ?_
  unfold gap
  field_simp
  norm_num

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Defect
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {p : H → ℝ} {q d : G → ℝ} {F c M R : ℝ} {Z : H × G → ℝ}

def slice (p : H → ℝ) (Z : H × G → ℝ) : G → ℝ :=
  fun j => ∑ i, p i * Z (i,j)

lemma slice_dot (p : H → ℝ) (y : G → ℝ) (Z : H × G → ℝ) :
    prodVec p y ⬝ᵥ Z = y ⬝ᵥ slice p Z := by
  simp only [prodVec,slice,dotProduct,Fintype.sum_prod_type,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma slice_dotC (p : H → ℝ) (y : G → ℂ) (Z : H × G → ℝ) :
    pair (lift p) y ⬝ᵥ lift Z = y ⬝ᵥ lift (slice p Z) := by
  simp only [pair,lift,slice,dotProduct,Fintype.sum_prod_type,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma slice_bound (hp : vnorm p = 1) (Z : H × G → ℝ) :
    vnorm (slice p Z) ≤ vnorm Z := by
  apply real_dual_bound (vnorm_nn _)
  intro v hv
  rw [← slice_dot]
  refine (dot_bound _ _).trans (mul_le_of_le_one_left (vnorm_nn _) ?_)
  rwa [vnorm_prod,hp,one_mul]

def defect (p : H → ℝ) (Z : H × G → ℝ) (d : G → ℝ) (c : ℝ) : H × G → ℝ :=
  prodVec p d + c⁻¹ • (Z - prodVec p (slice p Z))

omit [Fintype G] in
lemma perp_pair (p : H → ℝ) (x : H → ℂ) (y : G → ℂ) :
    pair (perp p x) y = pair x y - (x ⬝ᵥ lift p) • pair (lift p) y := by
  funext a
  simp only [perp,pair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma defect_value (ho : q ⬝ᵥ d = 0) (x : H → ℂ) (y : G → ℂ) :
    pair x y ⬝ᵥ lift (defect p Z d c) =
      (x ⬝ᵥ lift p) * (perp q y ⬝ᵥ lift d) + ((c⁻¹:ℝ):ℂ) * (pair (perp p x) y ⬝ᵥ lift Z) := by
  rw [defect,lift_add,lift_smul,lift_sub,lift_pair,lift_pair,dotProduct_add,
    dotProduct_smul,smul_eq_mul,dotProduct_sub,dot_pair,dot_pair,perp_pair,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,slice_dotC,perp,sub_dotProduct,smul_dotProduct,dot_lift,
    ho,Complex.ofReal_zero,smul_zero,sub_zero]

lemma defect_graph {x : H → ℝ} {y : G → ℝ}
    (hy : y ⬝ᵥ d + y ⬝ᵥ q = c⁻¹ * (y ⬝ᵥ slice p Z)) :
    prodVec x y ⬝ᵥ defect p Z d c + prodVec x y ⬝ᵥ prodVec p q =
      c⁻¹ * (prodVec x y ⬝ᵥ Z) := by
  rw [defect,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_sub,
    prod_dot,prod_dot,prod_dot]
  linear_combination (x ⬝ᵥ p) * hy

lemma inv_score (hc : 1/3 ≤ c) : 0 < c ∧ |c⁻¹| ≤ 3 := by
  have hp : 0 < c := by linarith only [hc]
  exact ⟨hp,by rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ hp]; linarith⟩

lemma defect_norm (hp : vnorm p = 1) (hd : vnorm d ≤ 100) (hc : 1/3 ≤ c)
    (hZ : vnorm Z ≤ R) :
    cnorm (lift (defect p Z d c)) ≤ 100 + 6*R := by
  rw [defect,lift_add]
  refine (cnorm_add _ _).trans (add_le_add ?_ ?_)
  · rwa [cnorm_lift,vnorm_prod,hp,one_mul]
  rw [lift_smul,cnorm_real_smul,lift_sub]
  calc
    _ ≤ 3 * (vnorm Z + vnorm (prodVec p (slice p Z))) := by
      refine mul_le_mul (inv_score hc).2 ?_ (cnorm_nn _) (by norm_num)
      simpa only [cnorm_lift] using cnorm_sub (lift Z) (lift (prodVec p (slice p Z)))
    _ ≤ _ := by
      rw [vnorm_prod,hp,one_mul]
      linarith only [hZ,slice_bound hp Z]

lemma defect_size (hp : vnorm p = 1) (hd : vnorm d ≤ 100) (hc : 1/3 ≤ c)
    (hZ : vnorm Z ≤ R) (hr : 1 ≤ R) (hm : gap*R ≤ M) :
    cnorm ((boost:ℂ) • lift (defect p Z d c)) ≤ M^2 := by
  rw [cnorm_real_smul,abs_of_pos boost_pos]
  refine (mul_le_mul_of_nonneg_left (defect_norm hp hd hc hZ) boost_pos.le).trans ?_
  unfold boost
  unfold gap at hm
  linarith only [hr,hm,sq_nonneg (M-1)]

theorem defect_test (h : Cap N A Y F Z) (hf : 0 < F)
    (hp : vnorm p = 1) (ht : firstTests N A p (1/F))
    (hq : vnorm q = 1) (hd : vnorm d ≤ 100) (ho : q ⬝ᵥ d = 0) (hc : 1/3 ≤ c) :
    PairTest (localSet p F (firstAtoms N A F)) (localSet q gap (secondAtoms Y))
      ((boost:ℂ) • lift (defect p Z d c)) := by
  intro x y hx hy
  have hx' := cs x (lift p)
  rw [cnorm_lift,hp,mul_one] at hx'
  have hy' : ‖perp q y ⬝ᵥ lift d‖ ≤ (1/gap)*100 := by
    refine (cs _ _).trans (mul_le_mul (hy.perp_bound hq gap_pos) (by rwa [cnorm_lift])
      (cnorm_nn _) (by have := gap_pos; positivity))
  have hh := h.projected hf hp ht hx hy
  rw [dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos boost_pos,defect_value ho]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) boost_pos.le) ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := (mul_le_of_le_one_left (norm_nonneg _) (hx'.trans hx.base)).trans hy'
  have h₂ := mul_le_mul (inv_score hc).2 hh (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) boost_pos.le).trans ?_
  norm_num [gap,boost]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Witness
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ}
  {p : H → ℝ} {q d : G → ℝ} {F c M R r : ℝ}
  {w : ∀ i, W i → ℝ} {b ℓ g g' s t : ℕ}

def target (C : Matrix (∀ i, W i) (H × G) ℝ) (w : ∀ i, W i → ℝ) (r : ℝ) :=
  r • (Cᵀ *ᵥ product w)

lemma target_dot (C : Matrix (∀ i, W i) (H × G) ℝ)
    (w : ∀ i, W i → ℝ) (r : ℝ) (x : H × G → ℝ) :
    x ⬝ᵥ target C w r = r * ((C *ᵥ x) ⬝ᵥ product w) := by
  rw [target,dotProduct_smul,smul_eq_mul,dotProduct_comm,← mv_dot,dotProduct_comm]

lemma target_bound (hR : 0 ≤ R) (hC : Bound C R) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hw : N.adm (product w)) : vnorm (target C w r) ≤ R := by
  apply real_dual_bound hR
  intro u hu
  rw [target_dot,abs_mul,abs_of_nonneg hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans
    ((dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hw.1).trans
      ((hC _).trans (mul_le_of_le_one_right hR hu))))

def measured (C : Matrix (∀ i, W i) (H × G) ℝ)
    (O : Mat (Fin ℓ → ∀ i, W i)) (x : H → ℝ) (y : G → ℝ) :=
  O *ᵥ powR ℓ (C *ᵥ prodVec x y)

def Graph (p : H → ℝ) (q : G → ℝ) (Z : H × G → ℝ) (d : G → ℝ)
    (c : ℝ) (y : G → ℝ) : Prop :=
  y ⬝ᵥ d + y ⬝ᵥ q = c⁻¹ * (y ⬝ᵥ slice p Z)

variable {O : Mat (Fin ℓ → ∀ i, W i)}

lemma witness_value {u : (Fin ℓ → ∀ i, W i) → ℂ} (he : ∀ y, opC O (pw ℓ y) ⬝ᵥ u = (y ⬝ᵥ lift (product w))^ℓ)
    (x : H → ℝ) {y : G → ℝ} (hy : Graph p q (target C w r) d c y) :
    lift (measured C O x y) ⬝ᵥ (((c⁻¹*r:ℝ):ℂ)^ℓ • u) =
      (pair (lift x) (lift y) ⬝ᵥ lift (defect p (target C w r) d c) +
        pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  rw [measured,← opC_lift,lift_pow,dotProduct_smul,smul_eq_mul,he,← mul_pow,
    ← lift_pair,← lift_pair,dot_lift,dot_lift,dot_lift,← Complex.ofReal_add,
    defect_graph hy,target_dot,← Complex.ofReal_mul,mul_assoc]

lemma witness_source (ho : ProductFilter N M ℓ O)
    (hw : N.adm (product w)) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 1/3 ≤ c) :
    ∃ u, cnorm u ≤ 2*3^ℓ ∧ ∀ (x : H → ℝ) (y : G → ℝ),
      Graph p q (target C w r) d c y →
      lift (measured C O x y) ⬝ᵥ u =
        (pair (lift x) (lift y) ⬝ᵥ lift (defect p (target C w r) d c) +
          pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  have hh := admC_lift hw
  rw [lift_product] at hh
  obtain ⟨u,hu,he⟩ := ho.pullback hh
  simp only [← lift_product] at he
  refine ⟨((c⁻¹*r:ℝ):ℂ)^ℓ • u,?_,fun x y hy => witness_value he x hy⟩
  rw [cnorm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hr,
    mul_comm]
  exact mul_le_mul hu (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hr)
    ((mul_le_of_le_one_right (abs_nonneg _) hr').trans (inv_score hc).2) _)
    (pow_nonneg (mul_nonneg (abs_nonneg _) hr) _) (by norm_num)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ReadData
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {p : H → ℝ} {q : G → ℝ} {F M R : ℝ}
  {b ℓ g g' s t : ℕ} {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

structure DivisionFit (F M R : ℝ) (b ℓ g g' s t : ℕ) : Prop where
  slack : gap ≤ F
  op : 1 ≤ R
  size : F*R ≤ M-1
  step : 0 < b
  length : 0 < ℓ
  groups : F^2 ≤ (g+1:ℝ)
  groups' : gap^2 ≤ (g'+1:ℝ)
  left : 2*ℓ*g ≤ s
  right : 2*ℓ*g' ≤ t
  threshold : DivSize M b ℓ

lemma DivisionFit.slack_ge (h : DivisionFit F M R b ℓ g g' s t) : 1 ≤ F :=
  (by norm_num [gap] : 1 ≤ gap).trans h.slack

lemma DivisionFit.slack_le (h : DivisionFit F M R b ℓ g g' s t) : F ≤ M :=
  (le_mul_of_one_le_right (zero_le_one.trans h.slack_ge) h.op).trans
    (h.size.trans (by linarith))

lemma DivisionFit.op_le (h : DivisionFit F M R b ℓ g g' s t) : R ≤ M :=
  (le_mul_of_one_le_left (zero_le_one.trans h.op) h.slack_ge).trans
    (h.size.trans (by linarith))

lemma DivisionFit.radius (h : DivisionFit F M R b ℓ g g' s t) : 2 ≤ M :=
  (by norm_num [gap] : 2 ≤ gap).trans (h.slack.trans h.slack_le)

structure MapBounds (A : I → Matrix (∀ i, W i) H ℝ) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (R : ℝ) : Prop where
  first : ∀ i, Bound (A i) R
  second : ∀ j, Bound (Y.B j) R
  output : Bound C R

structure Scored (N : Gauge (∀ i, W i)) (A : I → Matrix (∀ i, W i) H ℝ)
    (Y : Gauge G) (C : Matrix (∀ i, W i) (H × G) ℝ) (F : ℝ)
    (Q : Set (G → ℝ)) (p : H → ℝ) (q : G → ℝ) : Prop where
  left : vnorm p = 1
  right : vnorm q = 1
  member : q ∈ Q
  tests : firstTests N A p (1/F)
  adm : Y.adm q
  certificate : ∃ w r c d, N.adm (product w) ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1/3 ≤ c ∧
    vnorm d ≤ 100 ∧ q ⬝ᵥ d = 0 ∧ Cap N A Y F (target C w r) ∧
    ∀ y ∈ Q, Graph p q (target C w r) d c y

lemma Scored.insert (a : Scored N A Y C F Q p q)
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O) :
    ∃ z, InsertionData (firstList A V F) (observations Y b) p q F gap M
      (firstAtoms N A F) (secondAtoms Y) g g' s t ℓ z ∧
      ∃ u, cnorm u ≤ 2*3^ℓ ∧ ∀ (x : H → ℝ) (y : G → ℝ), y ∈ Q →
        lift (measured C O x y) ⬝ᵥ u =
          (pair (lift x) (lift y) ⬝ᵥ z + pair (lift x) (lift y) ⬝ᵥ pair (lift p) (lift q))^ℓ := by
  obtain ⟨w,r,c,d,hw,hr,hr',hc,hd,he,hcap,hgraph⟩ := a.certificate
  obtain ⟨u,hu,hh⟩ := witness_source (p := p) (q := q) (d := d) (C := C) ho hw hr hr' hc
  have hf : 0 < F := gap_pos.trans_le h.slack
  have hR : 0 ≤ R := zero_le_one.trans h.op
  have hM : F*R ≤ M := h.size.trans (by linarith)
  refine ⟨lift (defect p (target C w r) d c),?_,u,hu,fun x y hy => hh x y (hgraph y hy)⟩
  exact ⟨⟨h.step,a.left,h.radius,h.slack_le,h.groups,
      first_bound hv h.step h.slack_ge h.op hM hm.first,first_phases _ _ _⟩,
    ⟨h.step,a.right,h.radius,h.slack.trans h.slack_le,h.groups',
      second_bound Y h.op h.op_le hm.second b,second_phases _⟩,
    h.length,h.left,h.right,h.threshold,
    defect_size a.left hd hc (target_bound hR hm.output hr hr' hw) h.op
      ((mul_le_mul_of_nonneg_right h.slack hR).trans hM),
    defect_test hcap hf a.left a.tests a.right hd he hc⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.RealRead
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I J X U : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J] [Fintype X]
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {p : H → ℝ} {q : G → ℝ} {F M R : ℝ}
  {b ℓ g g' s t : ℕ} {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

def combine (c : X → ℝ) (f : X → U → ℝ) := ∑ i, c i • f i

omit [Fintype H] in
lemma combine_apply [Fintype U] (B : Matrix H U ℝ) (c : X → ℝ) (f : X → U → ℝ) :
    B *ᵥ combine c f = combine c (fun i => B *ᵥ f i) := by
  simp only [combine,mulVec_sum,mulVec_smul]

lemma lift_combine (c : X → ℝ) (f : X → U → ℝ) :
    lift (combine c f) = mix (lift c) (fun i => lift (f i)) := by
  funext a
  simp only [combine,lift,mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sum,Complex.ofReal_mul]

def powerPair (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (powR s p) (powR t q)

def filteredR (L : Gauge (Fin b → H)) (n : ℕ) (p : H → ℝ) :=
  blockRoot L n *ᵥ powR n p

def filteredPair (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (filteredR L s p) (filteredR K t q)

def observable (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i))
    (s t : ℕ) (p : H → ℝ) (q : G → ℝ) :=
  prodVec (measured C O p q) (filteredPair L K s t p q)

lemma filteredR_lift (L : Gauge (Fin b → H)) (k : ℕ) (p : H → ℝ) :
    lift (filteredR L k p) = filtered L k (lift p) := by
  rw [filteredR,← opC_lift,lift_pow]
  rfl

omit [Fintype X] in
lemma lift_filteredPair (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ) :
    (fun i => lift (filteredPair L K s t (v i) (w i))) =
      twoFilters L K (fun i => lift (v i)) (fun i => lift (w i)) s t := by
  funext i
  rw [filteredPair,lift_pair,filteredR_lift,filteredR_lift]
  rfl

omit [Fintype X] in
lemma lift_observable (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i))
    (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ) :
    (fun i => lift (observable L K C O s t (v i) (w i))) =
      tested L K (fun i => lift (measured C O (v i) (w i)))
        (fun i => lift (v i)) (fun i => lift (w i)) s t := by
  funext i
  rw [observable,lift_pair]
  exact congrArg (pair _) (congrFun (lift_filteredPair L K s t v w) i)

lemma lift_padding (c : X → ℝ) (s t : ℕ) (v : X → H → ℝ) (w : X → G → ℝ)
    (p : H → ℝ) (q : G → ℝ) :
    ‖∑ i, lift c i * padding p q (fun i => lift (v i)) (fun i => lift (w i)) s t i‖ =
      |powerPair s t p q ⬝ᵥ combine c (fun i => powerPair s t (v i) (w i))| := by
  rw [dotProduct_comm,← Real.norm_eq_abs,← Complex.norm_real,← dot_lift,lift_combine,mix_dot]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [padding,spare,powerPair,lift_pair,lift_pow,dot_pair,dot_pw]

theorem Scored.real_read (a : Scored N A Y C F Q p q)
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (v : X → H → ℝ) (w : X → G → ℝ) (c : X → ℝ)
    (hw : ∀ i, c i ≠ 0 → w i ∈ Q) :
    |powerPair (s+2*ℓ) (t+2*ℓ) p q ⬝ᵥ
      combine c (fun i => powerPair (s+2*ℓ) (t+2*ℓ) (v i) (w i))| ≤
    vnorm (combine c (fun i => filteredPair (firstList A V F) (observations Y b)
      (s+2*ℓ) (t+2*ℓ) (v i) (w i))) / 16 +
    100^ℓ * vnorm (combine c (fun i => observable (firstList A V F) (observations Y b)
      C O (s+ℓ) (t+ℓ) (v i) (w i))) := by
  obtain ⟨z,hz,u,hu,he⟩ := a.insert h hm hv ho
  rw [← lift_padding,← cnorm_lift,← cnorm_lift,lift_combine,lift_combine,
    lift_filteredPair,lift_observable]
  refine division hz ⟨u,hu,?_⟩
  intro i hi
  exact he _ _ (hw i (by intro h0; apply hi; simp only [lift,h0,Complex.ofReal_zero]))

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Measurement
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G U : Type} [Fintype H] [Fintype G] [Fintype U] {s t b ℓ : ℕ}

def regroup (H G : Type) (ℓ s t : ℕ) :
    ((Fin ℓ → H × G) × ((Fin s → H) × (Fin t → G))) →
    (Fin (s+ℓ) → H) × (Fin (t+ℓ) → G) :=
  fun a => (Fin.append a.2.1 (fun i => (a.1 i).1),Fin.append a.2.2 (fun i => (a.1 i).2))

lemma regroup_power (ℓ s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    pullM (regroup H G ℓ s t) *ᵥ powerPair (s+ℓ) (t+ℓ) v w =
      prodVec (powR ℓ (prodVec v w)) (powerPair s t v w) := by
  rw [pullM_mul]
  funext a
  simp only [Function.comp_apply,regroup,powerPair,powR,prodVec]
  rw [Fin.prod_univ_add,Fin.prod_univ_add (a := t) (b := ℓ),prod_mul_distrib]
  simp only [Fin.append_left,Fin.append_right]
  ring

lemma filtered_kron (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    (blockRoot L s ⊗ₖ blockRoot K t) *ᵥ powerPair s t v w = filteredPair L K s t v w :=
  kron_prod _ _ _ _

def measureMatrix (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix U (H × G) ℝ) (O : Mat (Fin ℓ → U)) (s t : ℕ) :=
  ((O * powM ℓ C) ⊗ₖ (blockRoot L s ⊗ₖ blockRoot K t)) * pullM (regroup H G ℓ s t)

lemma measure_powers (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix U (H × G) ℝ) (O : Mat (Fin ℓ → U))
    (s t : ℕ) (v : H → ℝ) (w : G → ℝ) :
    measureMatrix L K C O s t *ᵥ powerPair (s+ℓ) (t+ℓ) v w =
      prodVec (O *ᵥ powR ℓ (C *ᵥ prodVec v w)) (filteredPair L K s t v w) := by
  rw [measureMatrix,← mulVec_mulVec,regroup_power,kron_prod,filtered_kron,← mulVec_mulVec,powM_mul]

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]

theorem measurement (L : Gauge (Fin b → H)) (K : Gauge (Fin b → G))
    (C : Matrix (∀ i, W i) (H × G) ℝ) (O : Mat (Fin ℓ → ∀ i, W i)) (s t : ℕ) :
    ∃ B : Matrix ((Fin ℓ → ∀ i, W i) × ((Fin (s+ℓ) → H) × (Fin (t+ℓ) → G)))
      ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) ℝ,
      ∀ v w, B *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) v w =
        observable L K C O (s+ℓ) (t+ℓ) v w := by
  rw [show s+2*ℓ = (s+ℓ)+ℓ by omega,show t+2*ℓ = (t+ℓ)+ℓ by omega]
  exact ⟨measureMatrix L K C O (s+ℓ) (t+ℓ),measure_powers _ _ _ _ _ _⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.PreparedPair
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {X H G : Type} [Fintype X] [Fintype H] [Fintype G]
  {μ : Law X} {a : Signal μ H} {d : Signal μ G} {P B : Mat H} {Q C : Mat G}

lemma columns_supported (h : Prepared a B P) (j : H) :
    ∃ c : X → ℝ, (∀ x, μ x = 0 → c x = 0) ∧
      ∀ i, P i j = ∑ x, c x * a.v x i := by
  obtain ⟨c,hc,he⟩ := h.span (Pi.single j 1)
  refine ⟨c,hc,fun i => ?_⟩
  rw [mulVec_single,MulOpposite.op_one,one_smul] at he
  simpa only [col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun he i

lemma pair_supported (h : Prepared a B P) (h' : Prepared d C Q) (z : H × G → ℝ) :
    ∃ c : (H × G) × X × X → ℝ, (∀ i, c i ≠ 0 → 0 < μ i.2.2) ∧
      (P ⊗ₖ Q) *ᵥ z = combine c (fun i => prodVec (a.v i.2.1) (d.v i.2.2)) := by
  choose u _ hu using columns_supported h
  choose w hw hw' using columns_supported h'
  refine ⟨fun i => z i.1 * u i.1.1 i.2.1 * w i.1.2 i.2.2,?_,?_⟩
  · intro i hi
    exact (μ.nn _).lt_of_ne (fun he => hi (by simp only [hw i.1.2 _ he.symm,mul_zero]))
  funext i
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,
    kroneckerMap_apply,prodVec,hu,hw']
  rw [Fintype.sum_prod_type (α₁ := H × G)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring

lemma prepared_root {B : Mat H} (h : Prepared a (Bᵀ * B) P) :
    Small (B * P) := by
  intro u
  rw [← mulVec_mulVec,← quad_gram]
  exact h.cap _

lemma pair_norm {B : Mat H} {C : Mat G}
    (h : Prepared a (Bᵀ * B) P) (h' : Prepared d (Cᵀ * C) Q) (z : H × G → ℝ) :
    vnorm ((B ⊗ₖ C) *ᵥ (P ⊗ₖ Q) *ᵥ z) ≤ vnorm z := by
  rw [mulVec_mulVec,← mul_kronecker_mul]
  exact sqrt_le_sqrt (small_kron (prepared_root h) (prepared_root h') z)

variable {b : ℕ}

lemma filtered_real (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    {v : H → ℝ} (hv : vnorm v = 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b (lift v))) ≤ 1) (k : ℕ) :
    vnorm (filteredR L k v)^2 ≤ 1 + 1/256 := by
  rw [← cnorm_lift,filteredR_lift]
  exact block_small L hb hcard (by rw [cnorm_lift,hv]) hl _

lemma prepared_blocks (a : Signal μ H) (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    (hl : ∀ x, 0 < μ x → ∀ j, cnorm (opC (L.B j) (pw b (lift (a.v x)))) ≤ 1)
    (k : ℕ) :
    ∃ P, Prepared (a.copies k) ((blockRoot L k)ᵀ * blockRoot L k) P := by
  apply prepare _ (gram_psd _) (block_dom _ _)
  apply μ.E_le_of_forall_le
  intro x hx
  rw [quad_gram,← vnorm_sq]
  exact filtered_real L hb hcard (by rw [vnorm,a.unit x hx,sqrt_one]) (hl _ hx) _

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ScoredInformation
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R : ℝ} {b ℓ g g' s t : ℕ}
  {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

lemma prepared_read (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    {P : Mat (Fin (s+2*ℓ) → H)} {P' : Mat (Fin (t+2*ℓ) → G)}
    (hP : Prepared (a.copies (s+2*ℓ))
      ((blockRoot (firstList A V F) (s+2*ℓ))ᵀ * blockRoot (firstList A V F) (s+2*ℓ)) P)
    (hP' : Prepared (d.copies (t+2*ℓ))
      ((blockRoot (observations Y b) (t+2*ℓ))ᵀ * blockRoot (observations Y b) (t+2*ℓ)) P')
    {B : Matrix ((Fin ℓ → ∀ i, W i) × ((Fin (s+ℓ) → H) × (Fin (t+ℓ) → G)))
      ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) ℝ}
    (hB : ∀ v w, B *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) v w =
      observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ) v w)
    (x : X) (hx : 0 < μ x) (z : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) → ℝ) :
    |powerPair (s+2*ℓ) (t+2*ℓ) (a.v x) (d.v x) ⬝ᵥ (P ⊗ₖ P') *ᵥ z| ≤
      vnorm z / 16 + 100^ℓ * vnorm (B *ᵥ (P ⊗ₖ P') *ᵥ z) := by
  obtain ⟨c,hc,he⟩ := pair_supported hP hP' z
  let v := fun i : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) × X × X => a.v i.2.1
  let w := fun i : ((Fin (s+2*ℓ) → H) × (Fin (t+2*ℓ) → G)) × X × X => d.v i.2.2
  change (P ⊗ₖ P') *ᵥ z = combine c (fun i => powerPair (s+2*ℓ) (t+2*ℓ) (v i) (w i)) at he
  have hb := (ha x hx).real_read h hm hv ho v w c (fun i hi => (ha _ (hc i hi)).member)
  have hn := pair_norm hP hP' z
  rw [he,combine_apply] at hn
  simp only [filtered_kron] at hn
  rw [he,combine_apply]
  simp only [hB]
  exact hb.trans (add_le_add (div_le_div_of_nonneg_right hn (by norm_num)) le_rfl)

theorem scored_information [DecidableEq H] [DecidableEq G]
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    {θ B : ℝ} (hθ : 0 < θ) (hlt : 100^ℓ*θ ≤ 1/16) (hB : 0 ≤ B)
    (hind : μ.E (fun y => μ.E (fun x =>
      vnorm (observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ)
        (a.v x) (d.v y))^2)) ≤ θ^2 * exp (-B)) :
    B/2 - log 2 ≤ (a.copies (s+2*ℓ)).II (d.copies (t+2*ℓ)) := by
  obtain ⟨P,hP⟩ := prepared_blocks a (firstList A V F) h.step hi
    (fun x hx => first_small hv h.slack_ge h.op h.size hm.first
      (ha x hx).left.le (ha x hx).tests) (s+2*ℓ)
  obtain ⟨P',hP'⟩ := prepared_blocks d (observations Y b) h.step hj
    (fun x hx => second_small Y (ha x hx).adm b) (t+2*ℓ)
  obtain ⟨T,hT⟩ := measurement (firstList A V F) (observations Y b) C O s t
  refine filtered_test (A := T) hP hP' (by positivity) hθ hlt hB
    (prepared_read h hm hv ho ha hP hP' hT) ?_
  change μ.E (fun y => μ.E (fun x =>
    vnorm (T *ᵥ powerPair (s+2*ℓ) (t+2*ℓ) (a.v x) (d.v y))^2)) ≤ _
  simpa only [hT] using hind

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Independent
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R δ : ℝ} {b ℓ g g' s t : ℕ}
  {V : Mat (Fin b → ∀ i, W i)} {O : Mat (Fin ℓ → ∀ i, W i)}

def Pass (N : Gauge (∀ i, W i)) (C : Matrix (∀ i, W i) (H × G) ℝ) (δ : ℝ)
    (x : H → ℝ) (y : G → ℝ) :=
  Tests N (lift (C *ᵥ prodVec x y)) δ

def failure (μ : Law X) (N : Gauge (∀ i, W i)) (C : Matrix (∀ i, W i) (H × G) ℝ)
    (δ : ℝ) (a : X → H → ℝ) (d : X → G → ℝ) :=
  μ.E fun y => μ.prob fun x => ¬ Pass N C δ (a x) (d y)

lemma filtered_norm (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b)
    {v : H → ℝ} (hv : vnorm v = 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b (lift v))) ≤ 1) (k : ℕ) :
    vnorm (filteredR L k v) ≤ 2 :=
  le_of_sq_le_sq ((filtered_real L hb hcard hv hl k).trans (by norm_num)) (by norm_num)

lemma filtered_pair_bound
    (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V)
    {x x' : H → ℝ} {y y' : G → ℝ}
    (hx : Scored N A Y C F Q x y') (hy : Scored N A Y C F Q x' y) :
    vnorm (filteredPair (firstList A V F) (observations Y b) (s+ℓ) (t+ℓ) x y) ≤ 4 := by
  have h₁ := filtered_norm (firstList A V F) h.step hi hx.left
    (first_small hv h.slack_ge h.op h.size hm.first hx.left.le hx.tests) (s+ℓ)
  have h₂ := filtered_norm (observations Y b) h.step hj hy.right
    (second_small Y hy.adm b) (t+ℓ)
  rw [filteredPair,vnorm_prod]
  exact (mul_le_mul h₁ h₂ (vnorm_nn _) (by norm_num)).trans (by norm_num)

lemma pair_expectation_bound {f : X → X → ℝ} {E : X → X → Prop} {u r : ℝ}
    (hu : 0 ≤ u) (h : ∀ x, 0 < μ x → ∀ y, 0 < μ y → f x y ≤ if E x y then r else u) :
    μ.E (fun y => μ.E (fun x => f x y)) ≤ u + r * μ.E (fun y => μ.prob fun x => E x y) := by
  rw [← Law.E_mul_left,← μ.E_const u,← Law.E_add]
  refine μ.E_mono fun y hy => ?_
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const u,← Law.E_add]
  refine μ.E_mono fun x hx => (h x hx y hy).trans ?_
  split
  · rw [mul_one]; exact le_add_of_nonneg_left hu
  rw [mul_zero,add_zero]

theorem independent_bound (h : DivisionFit F M R b ℓ g g' s t) (hm : MapBounds A Y C R)
    (hi : (Fintype.card I:ℝ)*512 ≤ 4^b) (hj : (Fintype.card Y.J:ℝ)*512 ≤ 4^b)
    (hv : ProductFilter N M b V) (ho : ProductFilter N M ℓ O)
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    (hδ : 0 < δ) (hr : R ≤ 64*δ*(M-1)) :
    μ.E (fun y => μ.E (fun x =>
      vnorm (observable (firstList A V F) (observations Y b) C O (s+ℓ) (t+ℓ)
        (a.v x) (d.v y))^2)) ≤ 16*(1024*δ)^(2*ℓ) +
          16*R^(2*ℓ) * failure μ N C δ a.v d.v := by
  unfold failure
  refine pair_expectation_bound (by positivity) ?_
  intro x hx y hy
  let z := C *ᵥ prodVec (a.v x) (d.v y)
  have hn : vnorm z ≤ R := by
    refine (hm.output _).trans ?_
    rw [vnorm_prod,(ha _ hx).left,(ha _ hy).right,one_mul,mul_one]
  have hf := filtered_pair_bound h hm hi hj hv (ha _ hx) (ha _ hy)
  rw [observable,vnorm_prod,mul_comm,mul_pow]
  have hq := pow_le_pow_left₀ (vnorm_nn _) hf 2
  norm_num only [Nat.ofNat_pos,show (4:ℝ)^2 = 16 by norm_num] at hq
  split
  · rw [Nat.mul_comm,pow_mul]
    refine mul_le_mul hq (pow_le_pow_left₀ (vnorm_nn _) ?_ _) (sq_nonneg _) (by norm_num)
    exact (show vnorm (O *ᵥ powR ℓ z) ≤ vnorm (powR ℓ z) from
      sqrt_le_sqrt (ho.small _)).trans ((vnorm_pow _ _).le.trans (pow_le_pow_left₀
        (vnorm_nn _) hn _))
  next hgood =>
    rw [Nat.mul_comm,pow_mul]
    exact mul_le_mul hq (pow_le_pow_left₀ (vnorm_nn _) (ho.threshold hδ (hn.trans hr)
      (not_not.mp hgood)) _) (sq_nonneg _) (by norm_num)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Rates
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

def spacing : ℕ := 10^65

def precision (A : ℝ) := exp (-(10^72*(A+1)))

def threshold (ℓ : ℕ) := exp (-1000 * ℓ)

def exponent (A : ℝ) (m : ℕ) := 4*(A+1)*m

def rarity (A R : ℝ) (m : ℕ) := 10^6*(A+R+1)*m

variable {ℓ m : ℕ} {A R r : ℝ}

lemma pow_exp_bound (hr : 0 ≤ r) (k : ℕ) : r^k ≤ exp (k*r) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hr ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp r)) _

lemma precision_pos (A : ℝ) : 0 < precision A := exp_pos _

lemma precision_le (h : 0 ≤ A) : precision A ≤ 1 := exp_le_one_iff.mpr (by
  exact neg_nonpos.mpr (by positivity))

lemma threshold_pos (ℓ : ℕ) : 0 < threshold ℓ := exp_pos _

lemma threshold_small (h : 0 < ℓ) : 100^ℓ * threshold ℓ ≤ 1/16 := by
  rw [le_div_iff₀ (by norm_num),threshold]
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_exp_bound (by norm_num : (0:ℝ) ≤ 100) _) (exp_pos _).le)
    (by linarith only [add_one_le_exp 16] : (16:ℝ) ≤ exp 16) (by norm_num)
    (mul_nonneg (exp_pos _).le (exp_pos _).le)) ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  linarith only [he]

lemma good_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hm : (m:ℝ) ≤ 2*spacing*ℓ) :
    32*(1024*precision A)^(2*ℓ) ≤ threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  rw [precision,mul_pow,← exp_nat_mul]
  refine le_trans (mul_le_mul (by linarith only [add_one_le_exp 32] : (32:ℝ) ≤ exp 32)
    (mul_le_mul_of_nonneg_right (pow_exp_bound (by norm_num : (0:ℝ) ≤ 1024) _) (exp_pos _).le)
    (by positivity) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,threshold,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ A+1 by positivity)
  unfold spacing at hh
  unfold exponent
  push_cast at *
  linarith only [he,hh,mul_nonneg hA (Nat.cast_nonneg (α := ℝ) ℓ)]

lemma bad_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hr : 0 ≤ R) (hm : ℓ ≤ m) :
    32*R^(2*ℓ)*exp (-(rarity A R m)) ≤ threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [add_one_le_exp 32] : (32:ℝ) ≤ exp 32)
      (pow_exp_bound hr _) (by positivity) (exp_pos _).le) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,threshold,← exp_nat_mul,← exp_add,exp_le_exp]
  have he : 1 ≤ (ℓ:ℝ) := by exact_mod_cast h
  have hle : (ℓ:ℝ) ≤ m := by exact_mod_cast hm
  unfold exponent rarity
  push_cast
  linarith only [he,hle,mul_nonneg hA (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg hr (Nat.cast_nonneg (α := ℝ) ℓ),mul_le_mul_of_nonneg_left hle hr]

lemma independent_rate (h : 0 < ℓ) (hA : 0 ≤ A) (hr : 0 ≤ R) (hle : ℓ ≤ m)
    (hm : (m:ℝ) ≤ 2*spacing*ℓ) (hp : r ≤ exp (-(rarity A R m))) :
    16*(1024*precision A)^(2*ℓ) + 16*R^(2*ℓ)*r ≤
      threshold ℓ ^ 2 * exp (-(exponent A m)) := by
  have h1 := good_rate h hA hm
  have h2 := (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 32 * R^(2*ℓ))).trans (bad_rate h hA hr hle)
  linarith only [h1,h2]

lemma exponent_large (hm : 0 < m) (hA : 0 ≤ A) :
    A*m < exponent A m / 2 - log 2 := by
  have he : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold exponent
  linarith only [he,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_nonneg hA (Nat.cast_nonneg (α := ℝ) m)]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Forced
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open CubePower

variable {H G I J X : Type} [Fintype H] [Fintype G] [Fintype I] [Fintype J]
  [Fintype X] [DecidableEq H] [DecidableEq G]
  {μ : Law X} {a : Signal μ H} {d : Signal μ G}
  {W : J → Type} [∀ j, Fintype (W j)] {N : Gauge (∀ i, W i)}
  {A : I → Matrix (∀ i, W i) H ℝ} {Y : Gauge G}
  {C : Matrix (∀ i, W i) (H × G) ℝ} {Q : Set (G → ℝ)}
  {F M R B : ℝ} {b₀ b ℓ g g' s t m : ℕ}

structure ReadFit (q i j h m : ℕ) (F M R B : ℝ) (b₀ b ℓ g g' s t : ℕ) : Prop where
  divide : DivisionFit F M R b ℓ g g' s t
  level : 0 ≤ B
  cover : R ≤ 64 * precision B * (M-1)
  first : (i:ℝ)*512 ≤ 4^b
  second : (j:ℝ)*512 ≤ 4^b
  local_size : GaugeSize q h M b₀ b
  output_size : GaugeSize q h M b₀ ℓ
  lower : ℓ ≤ m
  upper : (m:ℝ) ≤ 2*spacing*ℓ

theorem forced_information
    (h : ReadFit (Fintype.card J) (Fintype.card I) (Fintype.card Y.J) (Fintype.card N.J)
      m F M R B b₀ b ℓ g g' s t)
    (hm : MapBounds A Y C R) (hN : ∀ j, Bound (N.B j) (M-1))
    (ha : ∀ x, 0 < μ x → Scored N A Y C F Q (a.v x) (d.v x))
    (hr : failure μ N C (precision B) a.v d.v ≤ exp (-(rarity B R m))) :
    B*m < (a.copies (s+2*ℓ)).II (d.copies (t+2*ℓ)) := by
  obtain ⟨V,hv⟩ := product_filter h.local_size hN
  obtain ⟨O,ho⟩ := product_filter h.output_size hN
  have hi := independent_bound h.divide hm h.first h.second hv ho ha (precision_pos _) h.cover
  have hh := independent_rate h.divide.length h.level (zero_le_one.trans h.divide.op)
    h.lower h.upper hr
  have he : 0 ≤ exponent B m := by
    have := h.level
    unfold exponent
    positivity
  refine (exponent_large (h.divide.length.trans_le h.lower) h.level).trans_le ?_
  exact scored_information h.divide hm h.first h.second hv ho ha (threshold_pos _)
    (threshold_small h.divide.length) he (hi.trans hh)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Growth
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

structure Fits (T x : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ T
  nn : 0 ≤ x
  bound : x ≤ T^n

namespace Fits

variable {T x y : ℝ} {m n : ℕ}

lemma one (h : 2 ≤ T) : Fits T 1 0 := ⟨h,zero_le_one,by rw [pow_zero]⟩

lemma small (h : 2 ≤ T) (hx : 0 ≤ x) (ht : x ≤ T) : Fits T x 1 :=
  ⟨h,hx,by rwa [pow_one]⟩

lemma self (h : 2 ≤ T) : Fits T T 1 := small h (by linarith) le_rfl

lemma mono (h : Fits T x n) (hn : n ≤ m) : Fits T x m :=
  ⟨h.base,h.nn,h.bound.trans (pow_le_pow_right₀ (by linarith only [h.base]) hn)⟩

lemma upper (h : Fits T x n) (hn : n ≤ m) : x ≤ T^m := (h.mono hn).bound

lemma lower (h : Fits T x n) (hy : 0 ≤ y) (he : y ≤ x) : Fits T y n :=
  ⟨h.base,hy,he.trans h.bound⟩

lemma mul (h : Fits T x n) (g : Fits T y m) : Fits T (x*y) (n+m) := by
  refine ⟨h.base,mul_nonneg h.nn g.nn,?_⟩
  rw [pow_add]
  exact mul_le_mul h.bound g.bound g.nn (h.nn.trans h.bound)

lemma pow (h : Fits T x n) (m : ℕ) : Fits T (x^m) (n*m) := by
  refine ⟨h.base,pow_nonneg h.nn _,?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ h.nn h.bound _

lemma add (h : Fits T x n) (g : Fits T y m) : Fits T (x+y) (max n m+1) := by
  refine ⟨h.base,add_nonneg h.nn g.nn,?_⟩
  rw [pow_succ']
  have hh := h.upper (le_max_left n m)
  exact (add_le_add hh (g.upper (le_max_right _ _))).trans
    ((two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h.base (h.nn.trans hh)))

lemma ceil (h : Fits T x n) : Fits T (⌈x⌉₊:ℝ) (n+1) := by
  have hh := h.add (one h.base)
  rw [max_eq_left (Nat.zero_le n)] at hh
  exact hh.lower (by positivity) (Nat.ceil_lt_add_one h.nn).le

end Fits

variable {r : ℝ} {n k : ℕ}

lemma log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma log_four_lower : (1:ℝ) ≤ log 4 := by
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lower]

lemma absorb_two (hr : 0 < r) (h : 2*n*r ≤ (k:ℝ)) : r^n ≤ 2^k := by
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_self hr.le)
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_left log_two_lower
    (Nat.cast_nonneg (α := ℝ) k)]

lemma absorb_three (hr : 0 < r) (h : 4*n*r ≤ (k:ℝ)) : r^n * 3^k ≤ 4^k := by
  have hh : (1:ℝ)/4 ≤ log 4 - log 3 := by
    rw [← log_div (by norm_num) (by norm_num)]
    exact le_trans (by norm_num) (one_sub_inv_le_log_of_pos (by norm_num))
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_pow,log_pow,log_pow]
  linarith only [h,mul_le_mul_of_nonneg_left (log_le_self hr.le)
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α := ℝ) k)]

lemma cards_fit {h : ℕ} {T : ℝ} (hT : 512 ≤ T) (hh : log (2+(h:ℝ)) ≤ T)
    (hk : T^2 ≤ (k:ℝ)) : (h:ℝ)*512 ≤ 4^k := by
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : (h:ℝ) ≤ 2+h)
    (by norm_num : (0:ℝ) ≤ 512)) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by norm_num),log_pow]
  nlinarith only [hh,hT,hk,log_le_self (by norm_num : (0:ℝ)≤512),
    mul_le_mul_of_nonneg_left log_four_lower (Nat.cast_nonneg (α := ℝ) k)]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.PowerSizes
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {T k q h : ℕ}

lemma base_const {x : ℝ} (hT : 512 ≤ (T:ℝ)) (h₀ : 0 ≤ x) (h : x ≤ 512) :
    Fits (T:ℝ) x 1 := Fits.small (by linarith) h₀ (h.trans hT)

lemma size_of_gauge (hT : 512 ≤ (T:ℝ)) (hq : (q:ℝ) ≤ T)
    (hh : log (2+(h:ℝ)) ≤ T) (hk : T^64 ≤ k) :
    GaugeSize q h ((T:ℝ)^5) (T^2) k := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [hT]
  have ht : 0 < (T:ℝ) := by linarith only [h2]
  have hut : 0 < T := by exact_mod_cast ht
  have t := Fits.self h2
  have u := Fits.one h2
  have R := t.pow 5
  have hk' : (T:ℝ)^64 ≤ k := by exact_mod_cast hk
  have h64 := base_const hT (by norm_num : (0:ℝ)≤64) (by norm_num)
  have h4 := base_const hT (by norm_num : (0:ℝ)≤4) (by norm_num)
  have h2' := base_const hT (by norm_num : (0:ℝ)≤2) (by norm_num)
  have h128 := base_const hT (by norm_num : (0:ℝ)≤128) (by norm_num)
  have hq' := Fits.small h2 (Nat.cast_nonneg (α := ℝ) q) hq
  have hrad : 2 ≤ (T:ℝ)^5 := h2'.upper (by decide)
  refine ⟨hrad,by positivity,cards_fit hT hh (by simp),T^12,T^42,((T:ℝ)^14)⁻¹,
    ?_,by positivity,?_,?_,by positivity,?_,?_⟩
  · apply absorb_two (by positivity)
    push_cast
    exact ((h2'.mul ((t.pow 42).add h2')).mul R).bound.trans
      ((pow_le_pow_right₀ (by linarith only [h2]) (by decide)).trans hk')
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact ((h64.mul (R.pow 2)).mul (hq'.add u)).upper (by decide)
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    push_cast
    exact (((t.pow 14).pow 2).mul (h64.mul ((u.add R).pow 2))).bound.trans
      (le_add_of_le_of_nonneg
        (pow_le_pow_right₀ (by linarith only [h2]) (by decide)) zero_le_one)
  · push_cast
    exact (h128.mul (R.pow 2)).upper (by decide)
  apply absorb_three (by positivity)
  push_cast
  exact (((h4.mul ((t.pow 2).mul (t.pow 12))).mul R).upper (by decide)).trans hk'

lemma size_of_division (hT : 512 ≤ (T:ℝ)) (hk : T^126 ≤ k) :
    DivSize ((T:ℝ)^5) (T^64) k := by
  have h2 : 2 ≤ (T:ℝ) := by linarith only [hT]
  have ht : 0 < (T:ℝ) := by linarith only [h2]
  have hut : 0 < T := by exact_mod_cast ht
  have t := Fits.self h2
  have u := Fits.one h2
  have M := t.pow 5
  have R := (M.pow 2).add u
  have hk' : (T:ℝ)^126 ≤ k := by exact_mod_cast hk
  have h64 := base_const hT (by norm_num : (0:ℝ)≤64) (by norm_num)
  have h4 := base_const hT (by norm_num : (0:ℝ)≤4) (by norm_num)
  have h2' := base_const hT (by norm_num : (0:ℝ)≤2) (by norm_num)
  have h128 := base_const hT (by norm_num : (0:ℝ)≤128) (by norm_num)
  refine ⟨T^24,T^110,?_,?_⟩
  · apply absorb_two (by positivity)
    push_cast
    exact (((h2'.mul (t.pow 110)).mul R).upper (by decide)).trans hk'
  intro n hn
  have hn' : (T:ℝ)^110 ≤ n := by exact_mod_cast hn
  have hrad : 2 ≤ ((T:ℝ)^5)^2+1 := by
    have hm := one_le_pow₀ (by linarith only [h2] : 1 ≤ (T:ℝ)) (n := 5)
    nlinarith only [hm]
  refine ⟨hrad,by positivity,by positivity,?_,?_,T^74,((T:ℝ)^24)⁻¹,?_,by positivity,?_,?_⟩
  · push_cast
    exact (h128.mul (R.pow 2)).upper (by decide)
  · rw [← pow_mul]
    apply absorb_three (by positivity)
    push_cast
    exact (((h4.mul (((t.pow 64).mul (t.pow 24)).mul h2')).mul M).upper (by decide)).trans hn'
  · apply absorb_two (by positivity)
    push_cast
    exact (((h2'.mul ((t.pow 74).add h2')).mul R).upper (by decide)).trans hn'
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact (h64.mul (R.pow 2)).upper (by decide)
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  push_cast
  exact (((t.pow 24).pow 2).mul (h64.mul ((u.add R).pow 2))).bound.trans
    (le_add_of_le_of_nonneg
      (pow_le_pow_right₀ (by linarith only [h2]) (by decide)) zero_le_one)

end LogRank.ScaleTransfer.Coord
end
