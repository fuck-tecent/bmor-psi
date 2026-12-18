import Conjectures.LogRank.SzQuarter.Part08

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleTransfer.PairBound
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {n : ℕ}

def insertPair (r : Fin (n+1)) (T : H × H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) : H × (Fin (n+1) → H) → ℂ :=
  fun a => placed r (row T a.1) v c a.2

def pairPart (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (θ : (Fin n → H) → ℂ) :=
  mix (fun i => c i * (pw n (v i) ⬝ᵥ θ)) (fun i => pair (v i) (v i))

lemma insert_same (r : Fin (n+1)) (T : H × H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    (insertPair r T v c ⬝ᵥ star (insertPair r T v c)).re =
      cnorm T^2 * cnorm (copies v c n)^2 := by
  rw [dot_rows, Complex.re_sum, cnorm_rows T, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change (placed r (row T a) v c ⬝ᵥ star (placed r (row T a) v c)).re = _
  rw [placed_same,Complex.ofReal_re]

lemma insert_cross {r s : Fin (n+1)} (hrs : r ≠ s)
    {T : H × H → ℂ} {b : ℝ} (ht : BilBound T b) (hb : 0 ≤ b)
    (v : I → H → ℂ) (c : I → ℂ) :
    (insertPair r T v c ⬝ᵥ star (insertPair s T v c)).re ≤
      b^2 * cnorm (copies v c n)^2 := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    omega
  have he := ht.conjugate.contract_power hb v c (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
  rw [dot_rows,Complex.re_sum]
  refine (sum_le_sum fun a _ => ?_).trans he
  change (placed r (row T a) v c ⬝ᵥ star (placed s (row T a) v c)).re ≤ _
  rw [placed_distinct hrs, Complex.ofReal_re]
  exact le_rfl

lemma insert_eval (r : Fin (n+1)) (T : H × H → ℂ)
    (x : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    pair x (pw (n+1) x) ⬝ᵥ insertPair r T v c =
    (pair x x ⬝ᵥ T) * (pw n x ⬝ᵥ copies v c n) := by
  rw [dot_rows, pair_act, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change ((x a) • pw (n+1) x) ⬝ᵥ placed r (row T a) v c = _
  rw [smul_dotProduct, smul_eq_mul, placed_pw, ← mul_assoc]
  rfl

lemma insert_pairPart (r : Fin (n+1)) (T : H × H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) (u : J → H → ℂ) (d : J → ℂ) :
    mix c (fun i => pair (v i) (pw (n+1) (v i))) ⬝ᵥ insertPair r T u d =
      pairPart v c n (copies u d n) ⬝ᵥ T := by
  simp only [pairPart,mix_dot,insert_eval]
  exact sum_congr rfl fun _ _ => by ring

lemma gram_sum_bound {z : Fin (n+1) → H → ℂ} {A B : ℝ}
    (hd : ∀ r, (z r ⬝ᵥ star (z r)).re ≤ A) (hb : 0 ≤ B)
    (ho : ∀ r s, r ≠ s → (z r ⬝ᵥ star (z s)).re ≤ B) :
    cnorm (∑ i, z i)^2 ≤ (n+1:ℝ) * A + (n+1:ℝ)^2 * B := by
  have hu (r s : Fin (n+1)) : (z r ⬝ᵥ star (z s)).re ≤
      (if s = r then A - B else 0) + B := by
    split
    next hs => subst s; rw [sub_add_cancel]; exact hd _
    next hs => rw [zero_add]; exact ho _ _ (Ne.symm hs)
  rw [cnorm_eq, star_sum, sum_dotProduct]
  simp only [dotProduct_sum,Complex.re_sum]
  have ht := sum_le_sum (s := univ) fun r _ => sum_le_sum (s := univ) fun s _ => hu r s
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ht
  exact ht.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem pair_bound {T : H × H → ℂ} {b : ℝ} (ht : BilBound T b) (hb : 0 ≤ b)
    {v : I → H → ℂ} {c : I → ℂ} {u : J → H → ℂ} {d : J → ℂ}
    (hv : cnorm (copies v c (n+2)) ≤ 1) (hu : cnorm (copies u d n) ≤ 1) :
    ‖pairPart v c n (copies u d n) ⬝ᵥ T‖^2 ≤ cnorm T^2 / (n+1:ℝ) + b^2 := by
  let z (r : Fin (n+1)) := insertPair r T u d
  have hu' : cnorm (copies u d n)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (cnorm_nn _) hu 2
  have hz : cnorm (∑ r, z r)^2 ≤ (n+1:ℝ)*cnorm T^2 + (n+1:ℝ)^2*b^2 :=
    gram_sum_bound
      (fun r => (insert_same r T u d).le.trans (mul_le_of_le_one_right (sq_nonneg _) hu'))
      (sq_nonneg _) (fun _ _ h => (insert_cross h ht hb u d).trans
        (mul_le_of_le_one_right (sq_nonneg _) hu'))
  let x := mix c fun i => pair (v i) (pw (n+1) (v i))
  have hx : cnorm x ≤ 1 := (copies_succ v c (n+1)).symm.le.trans hv
  have hh : ‖x ⬝ᵥ ∑ r, z r‖ ≤ cnorm (∑ r, z r) :=
    (cs _ _).trans (mul_le_of_le_one_left (cnorm_nn _) hx)
  simp only [x,z,dotProduct_sum,insert_pairPart,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hh
  rw [Nat.cast_add,Nat.cast_one] at hh
  have hm := (pow_le_pow_left₀ (by positivity) hh 2).trans hz
  rw [mul_pow] at hm
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)< (n+1:ℝ)^2)
  refine hm.trans_eq ?_
  field_simp

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Hessian
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I J : Type} [Fintype H] [Fintype I] [Fintype J]
  {v : I → H → ℂ} {c : I → ℂ} {n : ℕ} {y o x h d : H → ℂ} {r M b : ℝ}

omit [Fintype H] in
lemma pair_smul (a b : ℂ) (x y : H → ℂ) :
    pair (a • x) (b • y) = (a*b) • pair x y := by
  funext i
  simp only [pair,Pi.smul_apply,smul_eq_mul]
  ring

lemma diagonal_scale {T : H × H → ℂ} (a : ℝ) (h : H → ℂ) :
    ‖pair ((a:ℂ) • h) ((a:ℂ) • h) ⬝ᵥ T‖ = a^2 * ‖pair h h ⬝ᵥ T‖ := by
  rw [pair_smul,smul_dotProduct,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,← sq,sq_abs]

lemma polarization_eq {T : H × H → ℂ}
    (hs : ∀ u w, pair u w ⬝ᵥ T = pair w u ⬝ᵥ T) (x y : H → ℂ) :
    4 * ‖pair x y ⬝ᵥ T‖ ≤ ‖pair (x+y) (x+y) ⬝ᵥ T‖ + ‖pair (x-y) (x-y) ⬝ᵥ T‖ := by
  have he : pair (x+y) (x+y) - pair (x-y) (x-y) =
      (2:ℂ) • pair x y + (2:ℂ) • pair y x := by
    funext i
    simp only [pair,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  have ha : pair (x+y) (x+y) ⬝ᵥ T - pair (x-y) (x-y) ⬝ᵥ T = 4 * (pair x y ⬝ᵥ T) := by
    rw [← sub_dotProduct,he,add_dotProduct,smul_dotProduct,smul_dotProduct,
      hs y x,smul_eq_mul]
    ring
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  rw [ha,norm_mul]
  norm_num

lemma polarization {T : H × H → ℂ}
    (hs : ∀ u w, pair u w ⬝ᵥ T = pair w u ⬝ᵥ T)
    (hd : ∀ u, ‖pair u u ⬝ᵥ T‖ ≤ b * cnorm u^2) : BilBound T b := by
  intro x y
  rcases (cnorm_nn x).eq_or_lt with hx|hx
  · have he := cnorm_eq_zero.mp hx.symm
    simp [he,pair,cnorm_zero,dotProduct]
  rcases (cnorm_nn y).eq_or_lt with hy|hy
  · have he := cnorm_eq_zero.mp hy.symm
    simp [he,pair,cnorm_zero,dotProduct]
  let u := (cnorm y:ℂ) • x
  let w := (cnorm x:ℂ) • y
  have he := (polarization_eq hs u w).trans (add_le_add (hd _) (hd _))
  rw [cnorm_add_sq,cnorm_sub_sq] at he
  unfold u w at he
  rw [pair_smul, smul_dotProduct,smul_eq_mul,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,cnorm_real_smul,cnorm_real_smul,
    abs_of_pos hx,abs_of_pos hy] at he
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  linarith only [he]

lemma Peak.tangent_bound (p : Peak v c n y o r)
    (hx : cnorm (slope v c n y) ≤ 1) (h : H → ℂ)
    (ht : slope v c n y ⬝ᵥ h = 0) :
    ‖pair h h ⬝ᵥ bend v c n y‖ ≤ (2/r)/(n+1 : ℝ) * cnorm h ^ 2 := by
  rcases (cnorm_nn h).eq_or_lt with hh|hh
  · have he := cnorm_eq_zero.mp hh.symm
    simp [he,pair,cnorm_zero,dotProduct]
  have hs := p.quadratic hx (h := (((cnorm h)⁻¹:ℝ):ℂ) • h)
    (by rw [dotProduct_smul,ht,smul_zero])
    (by rw [cnorm_real_smul,abs_of_pos (inv_pos.mpr hh),inv_mul_cancel₀ hh.ne'])
  rw [diagonal_scale] at hs
  field_simp at hs ⊢
  exact hs

def discrepancy (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (y : H → ℂ) :=
  bend v c n y - pair (slope v c n y) (slope v c n y)

lemma Peak.op (p : Peak v c n y o r) (hx : cnorm (slope v c n y) ≤ 1)
    (hy : cnorm y ≤ M) :
    BilBound (discrepancy v c n y) ((2/r)/(n+1:ℝ)*(1+M)^2) := by
  have hr := p.radius
  apply polarization _
  · intro h
    let x := slope v c n y
    let u := h - (x ⬝ᵥ h) • y
    have he : x ⬝ᵥ y = 1 := (slope_y v c n y).trans p.unit
    have hu : x ⬝ᵥ u = 0 := by
      unfold u
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,he,mul_one,sub_self]
    have hh : cnorm u ≤ (1+M)*cnorm h := by
      refine (cnorm_sub _ _).trans ?_
      rw [cnorm_smul]
      have ht := (cs x h).trans (mul_le_of_le_one_left (cnorm_nn _) hx)
      linarith only [mul_le_mul ht hy (cnorm_nn _) (cnorm_nn _)]
    have he' : pair h h ⬝ᵥ discrepancy v c n y = pair u u ⬝ᵥ bend v c n y := by
      have ht : pair u u = pair h h - (x ⬝ᵥ h) • pair y h -
          (x ⬝ᵥ h) • pair u y := by
        funext i
        simp only [pair,u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [discrepancy,dotProduct_sub,dot_pair,ht,sub_dotProduct,sub_dotProduct,
        smul_dotProduct,smul_dotProduct,bend_symm v c n y u y,bend_y,bend_y,
        dotProduct_comm h]
      change _ = _ - _ • (x ⬝ᵥ u)
      rw [hu,smul_zero,sub_zero,smul_eq_mul]
    rw [he',mul_assoc, ← mul_pow]
    exact (p.tangent_bound hx u hu).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cnorm_nn _) hh _) (by positivity))
  intro u w
  rw [discrepancy,dotProduct_sub,dotProduct_sub,dot_pair,dot_pair,bend_symm v c n y u w,
    mul_comm]

lemma pair_absorb {z e h u : ℝ} (hb : 0 ≤ b) (hu : 0 < u)
    (h₁ : z^2 ≤ h + b) (h₂ : h^2 ≤ z^2 / u + b^2)
    (he : 0 ≤ e) (h₃ : b ≤ e^2/4) (h₄ : 1/u ≤ e^2/4) : z ≤ e := by
  have hh : h ≤ z^2/4 + 1/u + b := by
    apply le_of_sq_le_sq _ (by positivity)
    refine h₂.trans ?_
    rw [div_eq_mul_one_div]
    nlinarith only [sq_nonneg (z^2/4 - 1/u),
      mul_nonneg (by positivity : 0 ≤ z^2/4 + 1/u) hb]
  exact le_of_sq_le_sq (by linarith only [h₁,hh,h₃,h₄]) he

lemma pair_control {u : J → H → ℂ} {d : J → ℂ} {e : ℝ}
    (hv : cnorm (copies v c (n+2)) ≤ 1) (hu : cnorm (copies u d n) ≤ 1)
    (hx : cnorm x ≤ 1)
    (hB : BilBound (pairPart v c n (copies u d n) - pair x x) b)
    (hb : 0 ≤ b) (he : 0 ≤ e) (h₁ : b ≤ e^2/4) (h₂ : 1/(n+1:ℝ) ≤ e^2/4) :
    cnorm (pairPart v c n (copies u d n) - pair x x) ≤ e := by
  let B := pairPart v c n (copies u d n)
  let T := B - pair x x
  have ht : BilBound (star T) b := hB.conjugate
  have ha : ‖pair x x ⬝ᵥ star T‖ ≤ b :=
    (ht x x).trans ((mul_le_of_le_one_right (mul_nonneg hb (cnorm_nn _)) hx).trans
      (mul_le_of_le_one_right hb hx))
  have hp := pair_bound ht hb hv hu
  rw [cnorm_star] at hp
  have hh : cnorm T^2 ≤ ‖B ⬝ᵥ star T‖ + b := by
    rw [cnorm_eq]
    have hs : T ⬝ᵥ star T = B ⬝ᵥ star T - pair x x ⬝ᵥ star T :=
      sub_dotProduct _ _ _
    rw [hs]
    exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add le_rfl ha))
  exact pair_absorb hb (by positivity) hh hp he h₁ h₂

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.PeakData
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {n j : ℕ} {y o : H → ℂ} {M ε : ℝ}

lemma scale_partial (v : I → H → ℂ) (c : I → ℂ) (a : ℂ)
    (n j : ℕ) (y : H → ℂ) :
    partialPower v (fun i => a * c i) n j y = a • partialPower v c n j y := by
  simp only [partialPower,copies,smul_mix,mul_assoc]

lemma normalized_partial (v : I → H → ℂ) (c : I → ℂ) {r : ℝ}
    (hr : 0 < r) (n j : ℕ) (y : H → ℂ) :
    cnorm (partialPower v (fun i => (r:ℂ)⁻¹ * c i) n j y) =
    (cnorm (partialPower v c n j y)) / r := by
  rw [scale_partial,cnorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,inv_mul_eq_div]

def evalCoeffs (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) (θ : (Fin n → H) → ℂ) :=
  fun i => c i * (pw n (v i) ⬝ᵥ θ)

lemma eval_form (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z : H → ℂ) :
    form v (evalCoeffs v c n θ) j z = partialPower v c n (j+2) z ⬝ᵥ θ := by
  simp only [form,evalCoeffs,partialPower,copies,mix_dot]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_slope (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z u : H → ℂ) :
    slope v (evalCoeffs v c n θ) j z ⬝ᵥ u =
      mix (fun i => c i * (v i ⬝ᵥ z)^(j+1)) (fun i => pair (v i) (pw n (v i))) ⬝ᵥ
      pair u θ := by
  simp only [slope,evalCoeffs,mix_dot,dot_pair]
  exact sum_congr rfl fun _ _ => by ring

lemma eval_bend (v : I → H → ℂ) (c : I → ℂ) (n j : ℕ)
    (θ : (Fin n → H) → ℂ) (z : H → ℂ) :
    bend v (evalCoeffs v c n θ) j z =
      pairPart v (fun i => c i * (v i ⬝ᵥ z)^j) n θ := by
  apply congrArg (fun d => mix d (fun i => pair (v i) (v i)))
  funext i
  simp only [evalCoeffs]
  ring

lemma dual_copies (v : I → H → ℂ) (c : I → ℂ) (n : ℕ) :
    ∃ d : I → ℂ, unitDual (copies v c n) = copies (fun i => star (v i)) d n := by
  refine ⟨fun i => (cnorm (copies v c n):ℂ)⁻¹ * star (c i),?_⟩
  simp only [unitDual,copies,star_mix,star_pw,smul_mix,Pi.star_apply]

lemma mul_unit_bound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a*b ≤ 1 := (mul_le_of_le_one_left hb ha).trans hb'

theorem peak_data (hM : 2 ≤ M) (he : 0 ≤ ε)
    (hj : 64 * (1+M)^2 ≤ ε^2 * (j+1:ℝ))
    (hn : 4 ≤ ε^2 * (n+1:ℝ))
    (hy : cnorm y ≤ M) (hyo : cnorm (y-o) ≤ 1/8)
    (hm : cnorm (partialPower v c n (j+2) y) = 1)
    (hmax : ∀ z, cnorm (z-o) ≤ 1/8 → cnorm (partialPower v c n (j+2) z) ≤ 1)
    (hprev : cnorm (partialPower v c (n+1) (j+1) y) ≤ 1)
    (hprev' : cnorm (partialPower v c (n+2) j y) ≤ 1) :
    ∃ x : H → ℂ, cnorm x ≤ 1 ∧ x ⬝ᵥ y = 1 ∧
      y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x ∧
      ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε := by
  let θ := unitDual (partialPower v c n (j+2) y)
  let e := evalCoeffs v c n θ
  have hθ : cnorm θ ≤ 1 := dual_le _
  have p : Peak v e j y o (1/8) := by
    refine ⟨by norm_num,hyo,?_,?_⟩
    · rw [show e = evalCoeffs v c n θ from rfl,eval_form]
      unfold θ
      rw [dual_pair,hm,Complex.ofReal_one]
    intro z hz
    unfold e
    rw [eval_form]
    exact (Complex.re_le_norm _).trans ((cs _ _).trans (mul_unit_bound
      (hmax z hz) (cnorm_nn _) hθ))
  let x := slope v e j y
  have hx : cnorm x ≤ 1 := by
    apply cnorm_dual_bound
    intro u hu
    unfold x e
    rw [eval_slope]
    rw [partialPower,copies_succ] at hprev
    refine (cs _ _).trans (mul_unit_bound hprev (cnorm_nn _) ?_)
    rw [cnorm_pair]
    exact mul_unit_bound hu (cnorm_nn _) hθ
  refine ⟨x,hx,(slope_y _ _ _ _).trans p.unit,p.radial,fun i => e i * (v i ⬝ᵥ y)^j,?_⟩
  have ho := p.op hx hy
  unfold discrepancy at ho
  change cnorm (bend v e j y - pair x x) ≤ ε
  obtain ⟨d,hd⟩ := dual_copies v (fun i => c i * (v i ⬝ᵥ y)^(j+2)) n
  have hb : bend v e j y = pairPart v (fun i => c i * (v i ⬝ᵥ y)^j) n
      (copies (fun i => star (v i)) d n) :=
    (eval_bend _ _ _ _ θ _).trans (congrArg _ hd)
  rw [hb] at ho ⊢
  have hh : cnorm (copies (fun i => star (v i)) d n) ≤ 1 := by rw [← hd]; exact hθ
  refine pair_control hprev' hh hx ho (by positivity) he ?_ ?_
  · field_simp
    linarith only [hj]
  field_simp
  linarith only [hn]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Crossing
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I : Type} [Fintype H] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {y z : H → ℂ} {M ε : ℝ}
  {k j n t L : ℕ} {D : Set (H → ℂ)}

def level (v : I → H → ℂ) (c : I → ℂ) (k j : ℕ) (y : H → ℂ) :=
  cnorm (partialPower v c (k-j) j y)

lemma level_nn (v : I → H → ℂ) (c : I → ℂ) (k j : ℕ) (y : H → ℂ) :
    0 ≤ level v c k j y := cnorm_nn _

lemma level_zero (v : I → H → ℂ) (c : I → ℂ) (k : ℕ) (y : H → ℂ) :
    level v c k 0 y = cnorm (copies v c k) := by rw [level,partial_zero,Nat.sub_zero]

lemma level_top (v : I → H → ℂ) (c : I → ℂ) (k : ℕ) (y : H → ℂ) :
    level v c k k y = ‖copies v c k ⬝ᵥ pw k y‖ := by rw [level,Nat.sub_self,partial_full]

lemma level_grow (v : I → H → ℂ) (c : I → ℂ)
    (hj : j ≤ n) (hn : n ≤ k) (hy : cnorm y ≤ M) :
    level v c k n y ≤ level v c k j y * M^(n-j) := by
  have hM := (cnorm_nn _).trans hy
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hs : level v c k (n+1) y ≤ level v c k n y * cnorm y := by
      unfold level
      rw [show k-n = k-(n+1)+1 by omega]
      exact partial_step _ _ _ _ _
    rw [show n+1-j = n-j+1 by omega,pow_succ,← mul_assoc]
    exact hs.trans (mul_le_mul (ih (by omega)) hy (cnorm_nn _) (mul_nonneg
      (level_nn _ _ _ _ _) (pow_nonneg hM _)))

theorem first_index (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (hD : ∀ d ∈ D, cnorm d ≤ M) (hz : z ∈ D)
    (hbase : cnorm (copies v c k) ≤ 1)
    (htop : 16^k < ‖copies v c k ⬝ᵥ pw k z‖) :
    ∃ b : ℕ, t+2 ≤ b ∧ b+t ≤ k ∧ (∃ y ∈ D, 4^k < level v c k b y) ∧
      ∀ i, i < b → ∀ y ∈ D, level v c k i y ≤ 4^k := by
  let P := fun i => ∃ y ∈ D, 4^k < level v c k i y
  have hPk : P k := by
    refine ⟨z,hz,?_⟩
    rw [level_top]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) (by norm_num) k) htop
  have hex : ∃ i, P i := ⟨k,hPk⟩
  let b := Nat.find hex
  have hbk : b ≤ k := Nat.find_min' hex hPk
  have hPb : P b := Nat.find_spec hex
  have hprev : ∀ i, i < b → ∀ y ∈ D, level v c k i y ≤ 4^k := by
    intro i hi y hy
    exact le_of_not_gt fun h => Nat.find_min hex hi ⟨y,hy,h⟩
  have hm : 1 ≤ M := by linarith only [hM]
  have htb : t+2 ≤ b := by
    obtain ⟨y,hy,hy'⟩ := hPb
    by_contra! hh
    apply hy'.not_ge
    have h := level_grow v c (j := 0) (Nat.zero_le b) hbk (hD _ hy)
    rw [level_zero,Nat.sub_zero] at h
    calc
      _ ≤ M^b := h.trans (mul_le_of_le_one_left (pow_nonneg (by linarith only [hm]) _) hbase)
      _ ≤ M^(t+2) := pow_le_pow_right₀ hm hh.le
      _ ≤ 2^k := ht
      _ ≤ 4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨b,htb,?_,hPb,hprev⟩
  by_contra! hh
  apply htop.not_ge
  rw [← level_top]
  calc
    _ ≤ level v c k (b-1) z * M^(k-(b-1)) := level_grow _ _ (by omega) (le_refl _) (hD _ hz)
    _ ≤ 4^k * 2^k := mul_le_mul (hprev _ (by omega) _ hz)
      ((pow_le_pow_right₀ hm (by omega : k-(b-1) ≤ t+2)).trans ht)
      (pow_nonneg (by linarith only [hm]) _) (by positivity)
    _ ≤ 16^k := by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

def PeakWitness (v : I → H → ℂ) (ε : ℝ) (y o : H → ℂ) : Prop :=
  ∃ x : H → ℂ, cnorm x ≤ 1 ∧ x ⬝ᵥ y = 1 ∧
    y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x ∧
    ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε

lemma peak_witness {b : ℕ} {o : H → ℂ}
    (hM : 2 ≤ M) (he : 0 ≤ ε) (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hb : t+2 ≤ b) (hb' : b+t ≤ k) (hy : cnorm y ≤ M) (hyo : cnorm (y-o) ≤ 1/8)
    (hpos : 4^k < level v c k b y)
    (hmax : ∀ z, cnorm (z-o) ≤ 1/8 → level v c k b z ≤ level v c k b y)
    (hprev : ∀ i, i < b → level v c k i y ≤ 4^k) :
    PeakWitness v ε y o := by
  let r := level v c k b y
  have hr : 0 < r := lt_trans (by positivity) hpos
  let n := k-b
  let j := b-2
  have hn : t ≤ n := by unfold n; omega
  have hj : t ≤ j := by unfold j; omega
  have hj' : j+2 = b := by unfold j; omega
  apply peak_data (v := v) (c := fun i => (r:ℂ)⁻¹ * c i) (n := n) (j := j) hM he _ _ hy hyo
  · rw [normalized_partial _ _ hr,hj']
    exact div_self hr.ne'
  · intro z hz
    rw [normalized_partial _ _ hr,hj',div_le_iff₀ hr,one_mul]
    exact hmax z hz
  · rw [normalized_partial _ _ hr,div_le_iff₀ hr,one_mul,
      show n+1 = k-(j+1) by unfold n; omega]
    exact (hprev _ (by omega : j+1 < b)).trans hpos.le
  · rw [normalized_partial _ _ hr,div_le_iff₀ hr,one_mul,
      show n+2 = k-j by unfold n; omega]
    exact (hprev _ (by omega : j < b)).trans hpos.le
  · exact hε.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hj 1)
      (sq_nonneg _))
  exact le_trans (by nlinarith only [hM] : (4:ℝ) ≤ 64*(1+M)^2) (hε.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hn 1) (sq_nonneg _)))

def Raw (D : Set (H → ℂ)) (L k : ℕ) (v : I → H → ℂ) (c : I → ℂ) :=
  ∀ j, j ≤ k → ∀ y ∈ thick L D, level v c k j y ≤ 4^k

theorem first_crossing (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (he : 0 ≤ ε) (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hcompact : IsCompact D) (hD : ∀ d ∈ D, cnorm d ≤ M-1)
    (hz : cnorm z ≤ M-1) (hbase : cnorm (copies v c k) ≤ 1)
    (hraw : Raw D L k v c) (htop : 16^k < ‖copies v c k ⬝ᵥ pw k z‖) :
    ∃ x : H → ℂ, cnorm x ≤ 1 ∧ 1/2 ≤ (x ⬝ᵥ z).re ∧
      (∀ d ∈ D, (x ⬝ᵥ d).re ≤ 2) ∧
      ∃ d : I → ℂ, cnorm (mix d (fun i => pair (v i) (v i)) - pair x x) ≤ ε := by
  let E := insert z D
  have hE : ∀ d ∈ E, cnorm d ≤ M-1 := by
    rintro d (rfl|hd)
    · exact hz
    exact hD _ hd
  have hzE : z ∈ E := Set.mem_insert _ _
  have hthick := compact_thick L (hcompact.insert z)
  have hzT : z ∈ thick L E := thick_self hL hzE
  obtain ⟨b,hb,hb',⟨q,hq,hq'⟩,hprev⟩ :=
    first_index hM ht (fun _ => thick_bound hL hE) hzT hbase htop
  have hcont : Continuous (level v c k b) := continuous_cnorm.comp (continuous_partial _ _ _ _)
  obtain ⟨y,hy,hmax⟩ := hthick.exists_isMaxOn ⟨z,hzT⟩ hcont.continuousOn
  have hpos := hq'.trans_le (hmax hq)
  have hp : ∀ a : Fin L → H → ℂ, (∀ i, a i ∈ E) → cnorm (y-avg a) ≤ 1/8 →
      PeakWitness v ε y (avg a) := fun a ha ho =>
    peak_witness hM he hε hb hb' (thick_bound hL hE hy) ho hpos
      (fun _ h => hmax ⟨a,ha,h⟩) (fun i hi => hprev i hi _ hy)
  have hf : ∀ a : Fin L → H → ℂ, (∀ i, a i ∈ E) → 1/8 ≤ cnorm (y-avg a) := by
    intro a ha
    by_contra! h
    obtain ⟨x,_,hx,hr,_⟩ := hp a ha h.le
    exact h.ne (radial_size hx hr)
  obtain ⟨a,ha,ho⟩ := hy
  obtain ⟨x,hu,hx,hr,hxx⟩ := hp a ha ho
  obtain ⟨hlo,hhi⟩ := empirical_support hL hML hE ha hu hx hr hf
  refine ⟨x,hu,?_,fun d hd => hhi d (Set.mem_insert_of_mem _ hd),hxx⟩
  by_contra! h
  have haD : ∀ i, a i ∈ D := by
    intro i
    rcases Set.mem_insert_iff.mp (ha i) with hi|hi
    · exact False.elim (h.not_ge (hi ▸ hlo i))
    exact hi
  exact hpos.not_ge (hraw _ (by omega) _ ⟨a,haD,ho⟩)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Rounding
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G I : Type} [Fintype H] [Fintype G] [Fintype I]
  {v : I → H → ℂ} {c : I → ℂ} {x : H → ℂ} {ε δ : ℝ}

lemma cnorm_comp (f : G → ℂ) (e : H ≃ G) : cnorm (f ∘ e) = cnorm f := by
  rw [cnorm,cnorm]
  congr 1
  exact e.sum_comp (fun i => ‖f i‖ ^ 2)

lemma cnorm_sub_comm (x y : H → ℂ) : cnorm (x-y) = cnorm (y-x) := by
  rw [← cnorm_neg,neg_sub]

lemma cnorm_triangle (x y z : H → ℂ) :
    cnorm (x-z) ≤ cnorm (x-y) + cnorm (y-z) := by
  exact (sub_add_sub_cancel x y z) ▸ cnorm_add (x-y) (y-z)

lemma symmetry (e : H × H ≃ H × H)
    (hv : ∀ i a, pair (v i) (v i) (e a) = pair (v i) (v i) a)
    (h : cnorm (mix c (fun i => pair (v i) (v i)) - pair x x) ≤ ε) :
    cnorm (pair x x - pair x x ∘ e) ≤ 2 * ε := by
  let T := mix c (fun i => pair (v i) (v i))
  have he : T - pair x x ∘ e = (T - pair x x) ∘ e := by
    funext a
    simp only [T,mix,Function.comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,hv]
  refine (cnorm_triangle _ T _).trans ?_
  rw [he,cnorm_comp,cnorm_sub_comm _ T,two_mul]
  exact add_le_add h h

theorem good_row (e : H × H ≃ H × H)
    (hv : ∀ i a, pair (v i) (v i) (e a) = pair (v i) (v i) a)
    (h : cnorm (mix c (fun i => pair (v i) (v i)) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) :
    ∃ a, x a ≠ 0 ∧ cnorm (x - ((x a)⁻¹ • row (pair x x ∘ e) a)) ≤ δ := by
  have hl := (symmetry e hv h).trans_lt hd
  have hl2 := pow_lt_pow_left₀ hl (cnorm_nn _) (by decide : 2 ≠ 0)
  rw [cnorm_rows,mul_pow,cnorm_sq,Finset.sum_mul] at hl2
  obtain ⟨a,_,ha⟩ := exists_lt_of_sum_lt hl2
  have hxa : x a ≠ 0 := by
    intro h0
    rw [h0,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ha
    exact (sq_nonneg _).not_gt ha
  have hε := (cnorm_nn _).trans h
  have hδ := pos_of_mul_pos_right (show 0 < cnorm x * δ by linarith only [hd,hε]) (cnorm_nn _)
  have he : row (pair x x - pair x x ∘ e) a =
      x a • (x - (x a)⁻¹ • row (pair x x ∘ e) a) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hxa,one_smul]
    rfl
  rw [he,cnorm_smul,← mul_pow] at ha
  refine ⟨a,hxa,(mul_le_mul_iff_right₀ (norm_pos_iff.mpr hxa)).mp ?_⟩
  exact le_of_sq_le_sq ha.le (by positivity)

def exchange (H G : Type) : ((H × G) × (H × G)) ≃ ((H × G) × (H × G)) where
  toFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  invFun a := ((a.2.1,a.1.2),(a.1.1,a.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_approx {v : I → H → ℂ} {w : I → G → ℂ} {x : H × G → ℂ}
    (h : cnorm (mix c (fun i => pair (pair (v i) (w i)) (pair (v i) (w i))) -
      pair x x) ≤ ε) (hd : 2 * ε < cnorm x * δ) :
    ∃ u : H → ℂ, ∃ z : G → ℂ, cnorm (x - pair u z) ≤ δ := by
  obtain ⟨⟨a,b⟩,_,ha⟩ := good_row (exchange H G) (by
    intro i p
    simp only [pair,exchange,Equiv.coe_fn_mk]
    ring) h hd
  refine ⟨fun i => (x (a,b))⁻¹ * x (i,b),fun j => x (a,j),?_⟩
  simpa only [pair,row,exchange,Equiv.coe_fn_mk,Function.comp_def,
    ← mul_assoc,Pi.smul_def,smul_eq_mul] using! ha

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Slots
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Function

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)] {i j : J}

def slotSwap (W : J → Type) (i : J) :
    ((∀ k, W k) × (∀ k, W k)) ≃ ((∀ k, W k) × (∀ k, W k)) where
  toFun p := (update p.1 i (p.2 i),update p.2 i (p.1 i))
  invFun p := (update p.1 i (p.2 i),update p.2 i (p.1 i))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def slotIndex (W : J → Type) (i : J) : ((∀ k, W k) × W i) ≃ ((∀ k, W k) × W i) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

omit [∀ j, Fintype (W j)] in
lemma product_slot (v : ∀ k, W k → ℂ) (a : ∀ k, W k) (b : W i) :
    product v (update a i b) = v i b * ∏ k ∈ univ.erase i, v k (a k) := by
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

omit [∀ j, Fintype (W j)] in
lemma slot_invariant (v : ∀ k, W k → ℂ) (i : J) (a : (∀ k, W k) × (∀ k, W k)) :
    pair (product v) (product v) (slotSwap W i a) = pair (product v) (product v) a := by
  simp only [pair,slotSwap,Equiv.coe_fn_mk,product_slot]
  unfold product
  rw [← mul_prod_erase _ (fun k => v k (a.1 k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => v k (a.2 k)) (mem_univ i)]
  ring

def proj (i : J) (u : W i → ℂ) (x : (∀ k, W k) → ℂ) : (∀ k, W k) → ℂ :=
  fun a => u (a i) * ∑ b, star (u b) * x (update a i b)

variable {x y : (∀ k, W k) → ℂ} {u : W i → ℂ} {v : W j → ℂ}

omit [Fintype J] in
lemma proj_rel (x : (∀ k, W k) → ℂ) (i : J) (u : W i → ℂ) (a : ∀ k, W k) (b : W i) :
    u (a i) * proj i u x (update a i b) = u b * proj i u x a := by
  simp only [proj,update_self,update_idem]
  ring

omit [Fintype J] in
lemma proj_of_rel (hu : cnorm u = 1)
    (h : ∀ a b, u (a i) * x (update a i b) = u b * x a) : proj i u x = x := by
  funext a
  calc
    _ = ∑ b, star (u b) * (u b * x a) := by
      rw [proj,mul_sum]
      exact sum_congr rfl fun b _ => by rw [← h]; ring
    _ = (star u ⬝ᵥ u) * x a := by simp only [dotProduct,Pi.star_apply,sum_mul,mul_assoc]
    _ = _ := by rw [cnorm_star_mul,hu,one_pow,Complex.ofReal_one,one_mul]

omit [Fintype J] in
lemma proj_sub (i : J) (u : W i → ℂ) (x y : (∀ k, W k) → ℂ) :
    proj i u (x-y) = proj i u x - proj i u y := by
  funext a
  simp only [proj,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [Fintype J] in
lemma proj_comm (h : i ≠ j) (u : W i → ℂ) (v : W j → ℂ) (x : (∀ k, W k) → ℂ) :
    proj i u (proj j v x) = proj j v (proj i u x) := by
  funext a
  simp only [proj,update_of_ne h,update_of_ne h.symm,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [update_comm h]; ring

lemma proj_adj (x y : (∀ k, W k) → ℂ) (i : J) (u : W i → ℂ) :
    proj i u x ⬝ᵥ star y = x ⬝ᵥ star (proj i u y) := by
  let f : (∀ k, W k) × W i → ℂ := fun p =>
    x p.1 * (star (u (p.1 i)) * (u p.2 * star (y (update p.1 i p.2))))
  have he := (slotIndex W i).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [f,slotIndex,Equiv.coe_fn_mk,update_self,update_idem,update_eq_self] at he
  simp only [proj,dotProduct,star_sum,Pi.star_apply,star_mul',star_star,mul_sum,sum_mul]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma proj_le (hu : cnorm u = 1) (x : (∀ k, W k) → ℂ) : cnorm (proj i u x) ≤ cnorm x := by
  by_cases hz : cnorm (proj i u x) = 0
  · rw [hz]; exact cnorm_nn _
  have hp := (cnorm_nn _).lt_of_ne (Ne.symm hz)
  have h := cs x (star (proj i u x))
  have he := proj_adj x (proj i u x) i u
  rw [proj_of_rel hu (proj_rel x i u),cnorm_mul] at he
  rw [cnorm_star,← he] at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

variable {I : Type} [Fintype I] {w : I → ∀ k, W k → ℂ}
  {c : I → ℂ} {ε δ : ℝ}

theorem slot_approx
    (h : cnorm (mix c (fun i => pair (product (w i)) (product (w i))) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) (i : J) :
    ∃ u : W i → ℂ, cnorm u = 1 ∧ cnorm (x-proj i u x) ≤ 2 * δ := by
  obtain ⟨a,ha,hsa⟩ := good_row (slotSwap W i) (fun j => slot_invariant (w j) i) h hd
  let g : W i → ℂ := fun b => x (update a i b)
  have hg : 0 < cnorm g := by
    refine lt_of_lt_of_le ?_ (cnorm_coord g (a i))
    rw [show g (a i) = x a by simp [g]]
    exact norm_pos_iff.mpr ha
  let u := (cnorm g : ℂ)⁻¹ • g
  have hu : cnorm u = 1 := by
    rw [show u = (cnorm g : ℂ)⁻¹ • g from rfl,cnorm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hg,inv_mul_cancel₀ hg.ne']
  let y := (x a)⁻¹ • row (pair x x ∘ slotSwap W i) a
  have hy : proj i u y = y := by
    apply proj_of_rel hu
    intro p b
    simp only [u,g,y,row,pair,slotSwap,Function.comp_apply,Equiv.coe_fn_mk,Pi.smul_apply,
      smul_eq_mul,update_self,update_idem]
    ring
  refine ⟨u,hu,(cnorm_triangle _ y _).trans ?_⟩
  rw [two_mul]
  refine add_le_add hsa ?_
  have hj := proj_le hu (x-y)
  rw [proj_sub,hy,cnorm_sub_comm] at hj
  exact hj.trans hsa

lemma project_all (u : ∀ i, W i → ℂ) (hu : ∀ i, cnorm (u i) = 1)
    (h : ∀ i, cnorm (x-proj i (u i) x) ≤ δ) (s : Finset J) :
    ∃ y, cnorm (x-y) ≤ (s.card:ℝ) * δ ∧ ∀ i ∈ s, proj i (u i) y = y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,by simp [cnorm_zero],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hs⟩ := ih
    refine ⟨proj i (u i) y,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      refine (cnorm_triangle _ (proj i (u i) x) _).trans (add_le_add (h i) ?_)
      rw [← proj_sub]
      exact (proj_le (hu i) _).trans hy
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · exact proj_of_rel (hu _) (proj_rel _ _ _)
    rw [proj_comm (show j ≠ i by rintro rfl; exact hi hj'),hs j hj']

omit [∀ j, Fintype (W j)] in
lemma product_of_rel (u : ∀ i, W i → ℂ)
    (h : ∀ i a b, u i (a i) * x (update a i b) = u i b * x a)
    (a b : ∀ k, W k) :
    product u a * x b = product u b * x a := by
  let m := fun (s : Finset J) (i : J) => if i ∈ s then b i else a i
  have hm : ∀ s : Finset J, (∏ i ∈ s, u i (a i)) * x (m s) =
      (∏ i ∈ s, u i (b i)) * x a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [m]
    | @insert i s hi ih =>
      have he : m (insert i s) = update (m s) i (b i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [m]
        simp [m,hj,update_of_ne]
      have hu := h i (m s) (b i)
      rw [show m s i = a i by simp [m,hi]] at hu
      rw [prod_insert hi,prod_insert hi,he,mul_assoc,mul_left_comm,hu,
        mul_left_comm (∏ j ∈ s, u j (a j)),ih,mul_assoc]
  simpa only [show m univ = b by simp [m],product] using hm univ

lemma projected_product (u : ∀ i, W i → ℂ) (hu : ∀ i, cnorm (u i) = 1)
    (h : ∀ i, proj i (u i) x = x) : ∃ r : ℂ, x = r • product u := by
  have hne : ∀ i, ∃ z, u i z ≠ 0 := by
    intro i
    by_contra! h0
    have hz : u i = 0 := funext h0
    have hh := hu i
    rw [hz,cnorm_zero] at hh
    exact zero_ne_one hh
  choose a ha using hne
  have hp : product u a ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ha i
  refine ⟨x a / product u a,?_⟩
  funext b
  have hr : ∀ i p z, u i (p i) * x (update p i z) = u i z * x p := by
    intro i p z
    simpa only [h i] using proj_rel x i (u i) p z
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hp,mul_comm,
    product_of_rel u hr,mul_comm]

theorem product_approx
    (h : cnorm (mix c (fun i => pair (product (w i)) (product (w i))) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) :
    ∃ u : ∀ i, W i → ℂ, ∃ r : ℂ, cnorm (x-r • product u) ≤ Fintype.card J * (2*δ) := by
  choose u hu hb using slot_approx h hd
  obtain ⟨y,hy,hfixed⟩ := project_all u hu hb univ
  obtain ⟨r,rfl⟩ := projected_product u hu fun i => hfixed i (mem_univ _)
  rw [card_univ] at hy
  exact ⟨u,r,hy⟩

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Dual
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J] {W : J → Type}
  [∀ j, Fintype (W j)] {M R : ℝ}

def adj (A : Matrix G H ℝ) (x : G → ℂ) := Aᵀ.map Complex.ofReal *ᵥ x

lemma dot_adj (A : Matrix G H ℝ) (x : G → ℂ) (y : H → ℂ) :
    y ⬝ᵥ adj A x = A.map Complex.ofReal *ᵥ y ⬝ᵥ x := by
  rw [adj,transpose_map,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,
    dotProduct_comm]

lemma bound_adj {A : Matrix G H ℝ} (h : Bound A R) (hr : 0 ≤ R) (x : G → ℂ) :
    cnorm (adj A x) ≤ R * cnorm x := by
  apply cnorm_dual_bound
  intro u hu
  rw [dotProduct_comm,dot_adj]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_right
    ((boundC h hr u).trans (mul_le_of_le_one_right hr hu)) (cnorm_nn _))

def atoms (N : Gauge H) : Set (H → ℂ) :=
  ⋃ j : N.J, adj (N.B j) '' {u | cnorm u ≤ 1}

omit [Fintype H] in
lemma mem_atoms (N : Gauge H) (j : N.J) {x : N.E j → ℂ} (hx : cnorm x ≤ 1) :
    adj (N.B j) x ∈ atoms N := Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩

omit [Fintype H] in
lemma compact_atoms (N : Gauge H) : IsCompact (atoms N) := by
  refine isCompact_iUnion fun j => (compact_cball _ (by norm_num)).image ?_
  unfold adj
  fun_prop

lemma atom_bound {N : Gauge H} (h : ∀ j, Bound (N.B j) R) (hr : 0 ≤ R) :
    ∀ d ∈ atoms N, cnorm d ≤ R := by
  intro d hd
  obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hd
  exact (bound_adj (h j) hr _).trans (mul_le_of_le_one_right hr hx)

lemma atom_eval {N : Gauge H} {x : H → ℂ} (h : ∀ d ∈ atoms N, (x ⬝ᵥ d).re ≤ R)
    (j : N.J) : cnorm ((N.B j).map Complex.ofReal *ᵥ x) ≤ R := by
  have he := h _ (mem_atoms N j (dual_le ((N.B j).map Complex.ofReal *ᵥ x)))
  rwa [dot_adj,dual_pair,Complex.ofReal_re] at he

omit [∀ j, Fintype (W j)] in
lemma product_smul [Nonempty J] (r : ℂ) (w : ∀ j, W j → ℂ) :
    ∃ u : ∀ j, W j → ℂ, product u = r • product w := by
  obtain ⟨i⟩ := ‹Nonempty J›
  refine ⟨fun j a => (if i = j then r else 1) * w j a,?_⟩
  funext a
  rw [product,prod_mul_distrib,Fintype.prod_ite_eq i (fun _ => r)]
  rfl

def Tests (N : Gauge (∀ j, W j)) (z : (∀ j, W j) → ℂ) (R : ℝ) : Prop :=
  ∀ w, N.admC (product w) → ‖product w ⬝ᵥ z‖ ≤ R

lemma Tests.smul {N : Gauge (∀ j, W j)} {z : (∀ j, W j) → ℂ} (h : Tests N z R)
    (hb : ∃ w, N.admC (product w))
    {w : ∀ j, W j → ℂ} {r : ℂ} (ha : N.admC (r • product w)) :
    ‖(r • product w) ⬝ᵥ z‖ ≤ R := by
  cases isEmpty_or_nonempty J with
  | inr hJ =>
    obtain ⟨u,hu⟩ := product_smul r w
    rw [← hu] at ha ⊢
    exact h u ha
  | inl hJ =>
    obtain ⟨u,hu⟩ := hb
    have eq : product w = product u := by
      funext a
      simp [product]
    have hone : cnorm (product w) = 1 := by
      simp [product,cnorm]
    have hr := ha.1
    rw [cnorm_smul,hone,mul_one] at hr
    rw [smul_dotProduct,smul_eq_mul,norm_mul,eq]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (h _ hu)

lemma near_bound {x y : H → ℂ} {A : Matrix G H ℝ} (hr : 0 ≤ R)
    (hb : Bound A R) (hx : cnorm (A.map Complex.ofReal *ᵥ x) ≤ M) :
    cnorm (A.map Complex.ofReal *ᵥ y) ≤ M + R * cnorm (x-y) := by
  have h := cnorm_add (A.map Complex.ofReal *ᵥ x) (A.map Complex.ofReal *ᵥ (y-x))
  rw [mulVec_sub,add_sub_cancel,← mulVec_sub] at h
  rw [cnorm_sub_comm]
  exact h.trans (add_le_add hx (boundC hb hr _))

lemma near_contra {N : Gauge (∀ j, W j)} {x z : (∀ j, W j) → ℂ}
    (hM : 2 ≤ M) (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    (hx : cnorm x ≤ 1) (hlo : 1/2 ≤ (x ⬝ᵥ z).re)
    (hhi : ∀ d ∈ atoms N, (x ⬝ᵥ d).re ≤ 2)
    {w : ∀ j, W j → ℂ} {r : ℂ}
    (he : M * cnorm (x-r • product w) ≤ 1/4) : False := by
  let u := r • product w
  have hnn := cnorm_nn (x-u)
  have he' : M * cnorm (x-u) ≤ 1/4 := he
  have hu : cnorm u ≤ 4 := by
    have hh := cnorm_add (u-x) x
    rw [sub_add_cancel,cnorm_sub_comm] at hh
    linarith only [hh,he',hx,mul_le_mul_of_nonneg_right hM hnn,hnn]
  have hv : N.admC ((1/4:ℂ) • u) := by
    constructor
    · rw [cnorm_smul]
      norm_num
      linarith only [hu]
    intro j
    have hj := near_bound (y := u) (by linarith only [hM]) (hN j) (atom_eval hhi j)
    rw [mulVec_smul,cnorm_smul]
    norm_num
    linarith only [hj,hnn,he']
  have hv' : N.admC ((1/4*r:ℂ) • product w) := by rwa [← smul_smul]
  have htest' := htest.smul hb hv'
  rw [← smul_smul,smul_dotProduct,smul_eq_mul,norm_mul] at htest'
  change ‖(1/4:ℂ)‖ * ‖u ⬝ᵥ z‖ ≤ _ at htest'
  norm_num at htest'
  have hvz := (Complex.re_le_norm _).trans (cs (x-u) z)
  rw [sub_dotProduct,Complex.sub_re] at hvz
  linarith only [hvz,hlo,Complex.re_le_norm (u ⬝ᵥ z),htest',he',hnn,
    mul_le_mul_of_nonneg_left hz hnn]

variable {I : Type} [Fintype I] {v : I → ∀ j, W j → ℂ} {c : I → ℂ}
  {z : (∀ j, W j) → ℂ} {N : Gauge (∀ j, W j)} {k t L : ℕ} {ε : ℝ}

theorem gauge_power (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (he : 0 < ε) (hsmall : 64*M^2*(Fintype.card J+1:ℝ)*ε ≤ 1)
    (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    (hbase : cnorm (copies (fun i => product (v i)) c k) ≤ 1)
    (hraw : Raw (atoms N) L k (fun i => product (v i)) c) :
    ‖copies (fun i => product (v i)) c k ⬝ᵥ pw k z‖ ≤ 16^k := by
  by_contra! htop
  obtain ⟨x,hx,hlo,hhi,d,hd⟩ := first_crossing hM ht he.le hε hL hML (compact_atoms N)
    (atom_bound hN (by linarith only [hM])) hz hbase hraw htop
  have hn := hlo.trans ((Complex.re_le_norm _).trans (cs _ _))
  have hxlo : 1/2 ≤ cnorm x * M :=
    hn.trans (mul_le_mul_of_nonneg_left (by linarith only [hz]) (cnorm_nn _))
  have hδ : 2*ε < cnorm x * (8*M*ε) := by
    linarith only [mul_le_mul_of_nonneg_right hxlo he.le,he]
  obtain ⟨w,r,hwr⟩ := product_approx hd hδ
  refine near_contra hM hN hb hz htest hx hlo hhi (w := w) (r := r) ?_
  linarith only [mul_le_mul_of_nonneg_left hwr (by linarith only [hM] : 0 ≤ M),
    hsmall,mul_nonneg (sq_nonneg M) he.le]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Reads
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X Y U V W G H : Type}
  [Fintype U] [Fintype V] [Fintype W] [Fintype G] [Fintype H]

def Reads (A : X → U → ℂ) (B : X → V → ℂ) (f : X → ℂ) (r : ℝ) : Prop :=
  ∀ z : V → ℂ, ∃ y : U → ℂ, cnorm y ≤ r * cnorm z ∧
    ∀ x, A x ⬝ᵥ y = f x * (B x ⬝ᵥ z)

namespace Reads

variable {A : X → U → ℂ} {B : X → V → ℂ} {C : X → W → ℂ}
  {D : X → G → ℂ} {E : X → H → ℂ} {f g : X → ℂ} {r s : ℝ}

lemma refl (A : X → U → ℂ) : Reads A A 1 1 := by
  intro z
  exact ⟨z,by rw [one_mul],fun _ => by rw [Pi.one_apply,one_mul]⟩

lemma congr (h : Reads A B f r) (e : ∀ x, f x = g x) : Reads A B g r :=
  (funext e : f = g) ▸ h

lemma mono (h : Reads A B f r) (e : r ≤ s) : Reads A B f s := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  exact ⟨y,hy.trans (mul_le_mul_of_nonneg_right e (cnorm_nn _)),he⟩

lemma pre (h : Reads A B f r) (a : Y → X) :
    Reads (fun y => A (a y)) (fun y => B (a y)) (fun y => f (a y)) r := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  exact ⟨y,hy,fun i => he (a i)⟩

lemma comp (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads B C g s) :
    Reads A C (fun x => f x * g x) (r*s) := by
  intro z
  obtain ⟨u,hu,he⟩ := h' z
  obtain ⟨y,hy,hy'⟩ := h u
  refine ⟨y,hy.trans ((mul_le_mul_of_nonneg_left hu hr).trans_eq (mul_assoc _ _ _).symm),?_⟩
  intro x
  rw [hy',he,mul_assoc]

lemma comp_one (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads B C 1 1) :
    Reads A C f r := by
  simpa only [Pi.one_apply,mul_one] using h.comp hr h'

lemma one_comp (h : Reads A B 1 1) (h' : Reads B C g s) :
    Reads A C g s := by
  simpa only [Pi.one_apply,one_mul] using h.comp zero_le_one h'

lemma scale (h : Reads A B f r) (a : ℂ) :
    Reads A B (fun x => a * f x) (‖a‖*r) := by
  intro z
  obtain ⟨y,hy,he⟩ := h z
  refine ⟨a • y,?_,?_⟩
  · rw [cnorm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  intro x
  rw [dotProduct_smul,smul_eq_mul,he,mul_assoc]

lemma add (h : Reads A B f r) (h' : Reads A B g s) :
    Reads A B (fun x => f x + g x) (r+s) := by
  intro z
  obtain ⟨u,hu,hu'⟩ := h z
  obtain ⟨v,hv,hv'⟩ := h' z
  refine ⟨u+v,(cnorm_add _ _).trans ((add_le_add hu hv).trans_eq (add_mul _ _ _).symm),?_⟩
  intro x
  rw [dotProduct_add,hu',hv',add_mul]

lemma sum (t : Finset Y) {f : Y → X → ℂ} {r : Y → ℝ}
    (h : ∀ i ∈ t, Reads A B (f i) (r i)) :
    Reads A B (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, r i) := by
  induction t using Finset.induction_on with
  | empty =>
    intro z
    exact ⟨0,by simp [cnorm_zero],fun x => by simp⟩
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma bound [Fintype X] (h : Reads A B f r) (hr : 0 ≤ r) (c : X → ℂ) :
    cnorm (mix (fun x => c x * f x) B) ≤ r * cnorm (mix c A) := by
  refine cnorm_dual_bound fun z hz => ?_
  obtain ⟨y,hy,he⟩ := h z
  have eq : mix (fun x => c x * f x) B ⬝ᵥ z = mix c A ⬝ᵥ y := by
    simp only [mix_dot,he,mul_assoc]
  rw [eq,mul_comm]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_of_le_one_right hr hz)) (cnorm_nn _))

lemma right (h : Reads A B f r) (hr : 0 ≤ r) (D : X → G → ℂ) :
    Reads (fun x => pair (A x) (D x)) (fun x => pair (B x) (D x)) f r := by
  intro z
  choose u hu he using fun j => h (fun i => z (i,j))
  refine ⟨fun p => u p.2 p.1,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hr (cnorm_nn _))
    rw [mul_pow,cnorm_cols,cnorm_cols,Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cnorm_nn _) (hu j) _
  intro x
  simp only [pair,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_right_comm _ (D x j),← sum_mul]
  exact (congrArg (· * D x j) (he j x)).trans (mul_assoc _ _ _)

lemma left (h : Reads A B f r) (hr : 0 ≤ r) (D : X → G → ℂ) :
    Reads (fun x => pair (D x) (A x)) (fun x => pair (D x) (B x)) f r := by
  intro z
  choose u hu he using fun i => h (row z i)
  refine ⟨fun p => u p.1 p.2,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hr (cnorm_nn _))
    rw [mul_pow,cnorm_rows,cnorm_rows,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (cnorm_nn _) (hu i) _
  intro x
  rw [pair_act,pair_act]
  rw [dotProduct,dotProduct,mul_sum]
  exact sum_congr rfl fun i _ => by
    change D x i * (A x ⬝ᵥ u i) = f x * (D x i * (B x ⬝ᵥ row z i))
    rw [he,mul_left_comm]

lemma tensor (h : Reads A B f r) (hr : 0 ≤ r) (h' : Reads D E g s) (hs : 0 ≤ s) :
    Reads (fun x => pair (A x) (D x)) (fun x => pair (B x) (E x))
      (fun x => f x * g x) (r*s) :=
  (h.right hr D).comp hr (h'.left hs B)

end Reads
end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.ReadsTensor
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X U V H G : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype G]

lemma Reads.reindex {A : X → U → ℂ} {B : X → V → ℂ}
    (e : V ≃ U) (he : ∀ x a, A x (e a) = B x a) : Reads A B 1 1 := by
  intro z
  refine ⟨z ∘ e.symm,by rw [cnorm_comp,one_mul],?_⟩
  intro x
  rw [Pi.one_apply,one_mul,dotProduct,← e.sum_comp]
  simp only [he,Function.comp_apply,Equiv.symm_apply_apply,dotProduct]

lemma Reads.consume (A : X → U → ℂ) (B : X → V → ℂ) (u : U → ℂ) :
    Reads (fun x => pair (A x) (B x)) B (fun x => A x ⬝ᵥ u) (cnorm u) := by
  intro z
  exact ⟨pair u z,(cnorm_pair _ _).le,fun x => dot_pair _ _ _ _⟩

omit [Fintype H] in
lemma pw_append (v : H → ℂ) {m n : ℕ} (a : (Fin m → H) × (Fin n → H)) :
    pw (m+n) v (Fin.appendEquiv m n a) = pair (pw m v) (pw n v) a := by
  change (∏ i, v (Fin.append a.1 a.2 i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,pw,pair]

lemma Reads.split (v : X → H → ℂ) (m n : ℕ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pair (pw m (v x)) (pw n (v x))) 1 1 :=
  Reads.reindex (Fin.appendEquiv m n) (fun x => pw_append (v x))

lemma Reads.plain (v : X → H → ℂ) (m n : ℕ) (u : (Fin m → H) → ℂ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pw n (v x))
      (fun x => pw m (v x) ⬝ᵥ u) (cnorm u) :=
  (Reads.split v m n).one_comp (Reads.consume _ _ u)

lemma Reads.power (v : X → H → ℂ) (m n : ℕ) (u : H → ℂ) :
    Reads (fun x => pw (m+n) (v x)) (fun x => pw n (v x))
      (fun x => (v x ⬝ᵥ u)^m) (cnorm u ^ m) := by
  simpa only [cnorm_pw,dot_pw] using Reads.plain v m n (pw m u)

def pairEquiv (H G : Type) (n : ℕ) :
    (Fin n → H × G) ≃ (Fin n → H) × (Fin n → G) :=
  Equiv.arrowProdEquivProdArrow _ _ _

omit [Fintype H] [Fintype G] in
lemma pw_pair (v : H → ℂ) (w : G → ℂ) (n : ℕ) (a : Fin n → H × G) :
    pair (pw n v) (pw n w) (pairEquiv H G n a) = pw n (pair v w) a := by
  simp only [pw,pair,prod_mul_distrib]
  rfl

lemma Reads.paired (v : X → H → ℂ) (w : X → G → ℂ) (n : ℕ) :
    Reads (fun x => pair (pw n (v x)) (pw n (w x))) (fun x => pw n (pair (v x) (w x))) 1 1 :=
  Reads.reindex (pairEquiv H G n) (fun x => pw_pair (v x) (w x) n)

lemma Reads.prepend {A : X → U → ℂ} {v : X → H → ℂ} {f : X → ℂ}
    {m n : ℕ} {r : ℝ} (h : Reads A (fun x => pw (m+n) (v x)) f r)
    (hr : 0 ≤ r) (u : H → ℂ) :
    Reads A (fun x => pw n (v x)) (fun x => f x * (v x ⬝ᵥ u)^m) (r * cnorm u ^ m) :=
  h.comp hr (Reads.power v m n u)

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Expansion
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X H U : Type} [Fintype H] [Fintype U] {v : X → H → ℂ} {p : X → ℂ}
  {A : X → U → ℂ} {L m k j : ℕ} {D : Set (H → ℂ)} {C : ℝ}

def counts (a : Fin m → Fin L) (i : Fin L) :=
  (univ.filter fun r => a r = i).card

lemma sum_counts (a : Fin m → Fin L) : ∑ i, counts a i = m := by
  have h := Finset.sum_fiberwise univ a (fun _ => 1 : Fin m → ℕ)
  simpa only [counts,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,Nat.cast_id] using h

lemma prod_counts (a : Fin m → Fin L) (f : Fin L → ℂ) :
    (∏ i, f i ^ counts a i) = ∏ r, f (a r) := by
  rw [← Finset.prod_fiberwise univ a (fun r => f (a r))]
  refine prod_congr rfl fun i _ => ?_
  rw [counts,← prod_const]
  exact prod_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

lemma prod_sum_expansion (m : ℕ) (f : Fin L → ℂ) :
    (∑ i, f i)^m = ∑ a : Fin m → Fin L, ∏ i, f i ^ counts a i := by
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_counts] using
    (Fintype.prod_sum (fun _ : Fin m => f))

def Moment (A : X → U → ℂ) (v : X → H → ℂ) (p : X → ℂ) (D : Set (H → ℂ))
    (L k : ℕ) (C : ℝ) : Prop :=
  ∀ d : Fin L → H → ℂ, (∀ i, d i ∈ D) → ∀ m, m ≤ k →
    ∀ r : Fin L → ℕ, (∑ i, r i) = m →
    Reads A (fun x => pw (k-m) (v x)) (fun x => p x * ∏ i, (v x ⬝ᵥ d i) ^ r i)
      (C * 2^m)

lemma Moment.avg (h : Moment A v p D L k C) (hL : 0 < (L:ℝ))
    {d : Fin L → H → ℂ} (hd : ∀ i, d i ∈ D) (hm : m ≤ k) :
    Reads A (fun x => pw (k-m) (v x)) (fun x => p x * (v x ⬝ᵥ avg d)^m) (C * 2^m) := by
  have ha := Reads.sum (univ : Finset (Fin m → Fin L))
    (f := fun a x => p x * ∏ i, (v x ⬝ᵥ d i) ^ counts a i) (r := fun _ => C * 2^m)
    (fun a _ => h d hd m hm _ (sum_counts a))
  have hb := ha.scale ((((L:ℝ)⁻¹:ℝ):ℂ)^m)
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),
    sum_const,card_univ,Fintype.card_pi_const,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hL.ne')] at hb
  refine hb.congr fun x => ?_
  rw [Coord.avg,dotProduct_smul,dotProduct_sum,smul_eq_mul,mul_pow,prod_sum_expansion,
    ← mul_sum,mul_left_comm]

lemma Moment.thick (h : Moment A v p D L k C) (hL : 0 < (L:ℝ)) (hC : 0 ≤ C)
    {y : H → ℂ} (hy : y ∈ Coord.thick L D) (hj : j ≤ k) :
    Reads A (fun x => pw (k-j) (v x)) (fun x => p x * (v x ⬝ᵥ y)^j) (C * 3^j) := by
  obtain ⟨d,hd,hy⟩ := hy
  let u := y-Coord.avg d
  have hu : cnorm u ≤ 1 := hy.trans (by norm_num)
  let f := fun m x => (j.choose m:ℂ) * ((p x * (v x ⬝ᵥ Coord.avg d)^m) * (v x ⬝ᵥ u)^(j-m))
  let r := fun m => C * (2^m * (1:ℝ)^(j-m) * (j.choose m:ℝ))
  have hall : ∀ m ∈ range (j+1), Reads A (fun x => pw (k-j) (v x)) (f m) (r m) := by
    intro m hm
    have hle : m ≤ j := by rw [mem_range] at hm; omega
    have ha := h.avg hL hd (hle.trans hj)
    rw [show k-m = (j-m)+(k-j) by omega] at ha
    have hb := (ha.prepend (by positivity) u).scale (j.choose m : ℂ)
    apply hb.mono
    rw [Complex.norm_natCast]
    unfold r
    calc
      _ ≤ (j.choose m:ℝ) * (C*2^m * (1:ℝ)^(j-m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (cnorm_nn _) hu _) (by positivity)) (by positivity)
      _ = _ := by ring
  have hsum := Reads.sum _ hall
  rw [show (∑ m ∈ range (j+1), r m) = C * 3^j by
    unfold r
    rw [← mul_sum,← add_pow]
    norm_num] at hsum
  refine hsum.congr fun x => ?_
  have he : v x ⬝ᵥ y = v x ⬝ᵥ Coord.avg d + v x ⬝ᵥ u := by
    rw [← dotProduct_add]
    unfold u
    rw [add_sub_cancel]
  rw [he,add_pow,mul_sum]
  exact sum_congr rfl fun m _ => by unfold f; ring

lemma Moment.raw [Fintype X] {c : X → ℂ} (h : Moment A v p D L k C) (hL : 0 < (L:ℝ))
    (hC : 0 ≤ C) (hc : C * 3^k ≤ 4^k) (hn : cnorm (mix c A) ≤ 1) :
    Raw D L k v (fun x => c x * p x) := by
  intro j hj y hy
  have hh := h.thick hL hC hy hj
  have hp : 0 ≤ C * 3^j := by positivity
  have hbound := hh.bound hp c
  refine le_trans ?_ ((hbound.trans (mul_le_of_le_one_right hp hn)).trans ?_)
  · simp only [level,partialPower,copies,mul_assoc,le_refl]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hC).trans hc

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleTransfer.Operators
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H G U V X : Type} [Fintype H] [Fintype G] [Fintype U] [Fintype V]

def opC (A : Matrix G H ℝ) (v : H → ℂ) := A.map Complex.ofReal *ᵥ v

omit [Fintype G] in
lemma opC_lift (A : Matrix G H ℝ) (v : H → ℝ) :
    opC A (lift v) = lift (A *ᵥ v) := mul_lift _ _

omit [Fintype U] in
lemma opC_mul (A : Matrix U G ℝ) (B : Matrix G H ℝ) (v : H → ℂ) :
    opC (A * B) v = opC A (opC B v) := by
  have h : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [opC,h,← mulVec_mulVec]
  rfl

lemma opC_one [DecidableEq H] (v : H → ℂ) : opC (1 : Mat H) v = v := by
  rw [opC,Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,one_mulVec]

omit [Fintype G] in
lemma opC_smul (A : Matrix G H ℝ) (s : ℂ) (v : H → ℂ) :
    opC A (s • v) = s • opC A v := mulVec_smul _ _ _

omit [Fintype G] in
lemma opC_scale (s : ℝ) (A : Matrix G H ℝ) (v : H → ℂ) :
    opC (s • A) v = (s:ℂ) • opC A v := by
  have eq : (s • A).map Complex.ofReal = (s:ℂ) • A.map Complex.ofReal := by
    ext
    simp [Complex.ofReal_mul]
  rw [opC,eq,smul_mulVec]
  rfl

lemma opC_dot (A : Matrix G H ℝ) (v : H → ℂ) (w : G → ℂ) :
    opC A v ⬝ᵥ w = v ⬝ᵥ opC Aᵀ w := (dot_adj A w v).symm

omit [Fintype G] [Fintype V] in
lemma opC_kron (A : Matrix G H ℝ) (B : Matrix V U ℝ) (v : H → ℂ) (u : U → ℂ) :
    opC (A ⊗ₖ B) (pair v u) = pair (opC A v) (opC B u) := by
  funext a
  simp only [opC,pair,mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.map_apply,kroneckerMap_apply,Complex.ofReal_mul,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype G] in
lemma opC_mix [Fintype X] (A : Matrix G H ℝ) (c : X → ℂ) (v : X → H → ℂ) :
    opC A (mix c v) = mix c (fun i => opC A (v i)) := by
  simp only [opC,mix,mulVec_sum,mulVec_smul]

lemma small_c {A : Matrix G H ℝ} (h : Small A) (v : H → ℂ) : cnorm (opC A v) ≤ cnorm v := by
  have ha : Bound A 1 := fun u => by rw [one_mul]; exact sqrt_le_sqrt (h u)
  exact (boundC ha zero_le_one v).trans_eq (one_mul _)

lemma Reads.of_dom [DecidableEq H] (v : X → H → ℂ)
    {A : Matrix U H ℝ} {B : Matrix V H ℝ} (h : Dom (Bᵀ * B) (Aᵀ * A)) :
    Reads (fun x => opC A (v x)) (fun x => opC B (v x)) 1 1 := by
  have he : Dom (Bᵀ * Bᵀᵀ) (Aᵀ * Aᵀᵀ) := by simp only [transpose_transpose,h]
  obtain ⟨hX,hx⟩ := factor he
  intro z
  refine ⟨opC (back Aᵀ * Bᵀ) z,(small_c hx _).trans_eq (one_mul _).symm,?_⟩
  intro x
  rw [opC_dot,← opC_mul,hX,Pi.one_apply,one_mul,opC_dot]

def powR (n : ℕ) (v : H → ℝ) : (Fin n → H) → ℝ := fun a => ∏ i, v (a i)

omit [Fintype H] in
lemma lift_pow (n : ℕ) (v : H → ℝ) : lift (powR n v) = pw n (lift v) := by
  funext a
  simp only [lift,powR,pw,Complex.ofReal_prod]

omit [Fintype H] [Fintype G] in
lemma lift_pair (v : H → ℝ) (u : G → ℝ) : lift (prodVec v u) = pair (lift v) (lift u) := by
  funext a
  simp only [lift,prodVec,pair,Complex.ofReal_mul]

lemma vnorm_pow (n : ℕ) (v : H → ℝ) : vnorm (powR n v) = vnorm v ^ n := by
  rw [← cnorm_lift,lift_pow,cnorm_pw,cnorm_lift]

lemma dot_pow (n : ℕ) (v u : H → ℝ) : powR n v ⬝ᵥ powR n u = (v ⬝ᵥ u)^n := by
  apply Complex.ofReal_injective
  rw [← dot_lift,lift_pow,lift_pow,dot_pw,dot_lift,Complex.ofReal_pow]

def powM (n : ℕ) (A : Matrix U H ℝ) : Matrix (Fin n → U) (Fin n → H) ℝ :=
  Matrix.of fun a b => ∏ i, A (a i) (b i)

omit [Fintype U] in
lemma opC_powM (n : ℕ) (A : Matrix U H ℝ) (v : H → ℂ) :
    opC (powM n A) (pw n v) = pw n (opC A v) := by
  funext a
  simp only [powM,opC,pw,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => (A (a i) b:ℂ) * v b).symm

omit [Fintype U] in
lemma powM_mul (n : ℕ) (A : Matrix U H ℝ) (v : H → ℝ) :
    powM n A *ᵥ powR n v = powR n (A *ᵥ v) := by
  funext a
  simp only [powM,powR,mulVec,dotProduct,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => A (a i) b * v b).symm

def pullM (e : G → H) : Matrix G H ℝ := Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype G] in
lemma opC_pull (e : G → H) (v : H → ℂ) : opC (pullM e) v = v ∘ e := by
  funext a
  simp [pullM,opC,mulVec,dotProduct,apply_ite Complex.ofReal,ite_mul]

omit [Fintype G] in
lemma pullM_mul (e : G → H) (v : H → ℝ) : pullM e *ᵥ v = v ∘ e := by
  funext a
  simp [pullM,mulVec,dotProduct,ite_mul]

def splitM (H : Type) (m n : ℕ) : Matrix ((Fin m → H) × (Fin n → H)) (Fin (m+n) → H) ℝ :=
  pullM (Fin.appendEquiv m n)

lemma opC_split (m n : ℕ) (v : H → ℂ) :
    opC (splitM H m n) (pw (m+n) v) = pair (pw m v) (pw n v) := by
  rw [splitM,opC_pull]
  exact funext (pw_append _)

lemma splitM_mul (m n : ℕ) (v : H → ℝ) :
    splitM H m n *ᵥ powR (m+n) v = prodVec (powR m v) (powR n v) := by
  rw [splitM,pullM_mul]
  funext a
  change (∏ i, v (Fin.append a.1 a.2 i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,powR,prodVec]

end LogRank.ScaleTransfer.Coord
end

-- LogRank.ScaleModel.Complex
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype I]
  {P R D : ℝ}

structure COp (A : Matrix Z U ℂ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  apply : ∀ v, cnorm (A *ᵥ v) ≤ a * cnorm v

lemma Op.lift {A : Matrix Z U ℝ} (h : Op A R) :
    COp (A.map Complex.ofReal) R := ⟨h.nn, boundC h.bound h.nn⟩

namespace COp

variable {A B : Matrix Z U ℂ}

lemma eval (h : COp A R) {v : U → ℂ} (hv : cnorm v ≤ P) : cnorm (A *ᵥ v) ≤ R*P :=
  (h.apply v).trans (mul_le_mul_of_nonneg_left hv h.nn)

lemma mono (h : COp A R) (hp : R ≤ P) : COp A P :=
  ⟨h.nn.trans hp, fun v => (h.apply v).trans (mul_le_mul_of_nonneg_right hp (cnorm_nn _))⟩

lemma comp (h : COp A R) {C : Matrix U V ℂ} (g : COp C D) : COp (A*C) (R*D) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [← mulVec_mulVec, mul_assoc]
  exact h.eval (g.apply v)

lemma smul (h : COp A R) (c : ℂ) : COp (c • A) (‖c‖ * R) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nn, fun v => ?_⟩
  rw [smul_mulVec, cnorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.apply v) (norm_nonneg _)

lemma scale (h : COp A R) (hc : 0 ≤ D) : COp ((D:ℂ) • A) (D * R) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using h.smul D

lemma add (h : COp A R) (g : COp B D) : COp (A+B) (R+D) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [add_mulVec, add_mul]
  exact (cnorm_add _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sub (h : COp A R) (g : COp B D) : COp (A-B) (R+D) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [sub_mulVec, add_mul]
  exact (cnorm_sub _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma zero (U Z : Type) [Fintype U] [Fintype Z] : COp (0 : Matrix Z U ℂ) 0 :=
  ⟨le_rfl, fun _ => by simp [cnorm_zero]⟩

lemma one (U : Type) [Fintype U] [DecidableEq U] : COp (1 : Matrix U U ℂ) 1 :=
  ⟨zero_le_one, fun _ => by simp⟩

lemma square (h : COp A R) (v : U → ℂ) :
    cnorm (A *ᵥ v)^2 ≤ R^2 * cnorm v^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (cnorm_nn _) (h.apply v) _

lemma transpose (h : COp A R) : COp Aᵀ R := by
  refine ⟨h.nn, fun v => cnorm_dual_bound ?_⟩
  intro w hw
  rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_right
    ((h.apply _).trans (mul_le_of_le_one_right h.nn hw)) (cnorm_nn _))

end COp

abbrev RealSpace (U : Type) := U ⊕ U

def encode (z : U → ℂ) : RealSpace U → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def decode (U : Type) : Matrix U (RealSpace U) ℂ :=
  ((push (Sum.inl : U → RealSpace U))ᵀ).map Complex.ofReal +
    Complex.I • ((push (Sum.inr : U → RealSpace U))ᵀ).map Complex.ofReal

lemma decode_apply (w : RealSpace U → ℝ) (i : U) :
    (decode U *ᵥ lift w) i = (w (.inl i) : ℂ) + Complex.I * w (.inr i) := by
  rw [decode, add_mulVec, smul_mulVec, mul_lift, mul_lift]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift, push_tr_apply]

lemma decode_encode (z : U → ℂ) : decode U *ᵥ lift (encode z) = z := by
  funext i
  rw [decode_apply]
  simp [encode, mul_comm Complex.I]

lemma encode_norm (z : U → ℂ) : vnorm (encode z) = cnorm z := by
  refine (sq_eq_sq₀ (vnorm_nn _) (cnorm_nn _)).mp ?_
  simp only [cnorm_parts, vnorm_sq, dot_sq, RealSpace, Fintype.sum_sum_type, encode,
    Sum.elim_inl, Sum.elim_inr]

lemma decode_op (U : Type) [Fintype U] : COp (decode U) 2 := by
  unfold decode
  apply COp.mono ((Op.push Sum.inl_injective).transpose.lift.add
    ((Op.push Sum.inr_injective).transpose.lift.smul _))
  norm_num

def blockReal (A : Matrix Z U ℂ) : Matrix (RealSpace Z) U ℝ :=
  Matrix.of fun i j => encode (A.col j) i

omit [Fintype Z] in
lemma blockReal_apply (A : Matrix Z U ℂ) (v : U → ℝ) :
    blockReal A *ᵥ v = encode (A *ᵥ lift v) := by
  funext i
  cases i <;> simp [blockReal, encode, mulVec_apply, dotProduct, lift, Complex.re_sum, Complex.im_sum]

lemma COp.real {A : Matrix Z U ℂ} (h : COp A R) :
    Op (blockReal A) R := by
  refine ⟨h.nn, fun v => ?_⟩
  rw [blockReal_apply, encode_norm, ← cnorm_lift]
  exact h.apply _

def realMap (A : Matrix Z U ℂ) : Matrix (RealSpace Z) (RealSpace U) ℝ :=
  blockReal (A * decode U)

omit [Fintype Z] in
lemma realMap_apply (A : Matrix Z U ℂ) (v : U → ℂ) :
    realMap A *ᵥ encode v = encode (A *ᵥ v) := by
  rw [realMap, blockReal_apply, ← mulVec_mulVec, decode_encode]

lemma encode_decode (v : RealSpace U → ℝ) : encode (decode U *ᵥ lift v) = v := by
  funext i
  cases i <;> simp [encode, decode_apply]

lemma COp.realMap {A : Matrix Z U ℂ} (h : COp A R) :
    Op (ScaleModel.realMap A) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have hv := h.apply (decode U *ᵥ lift v)
  rw [← encode_norm, ← encode_norm (decode U *ᵥ _), ← realMap_apply, encode_decode] at hv
  exact hv

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.ComplexTensor
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U H Z V J I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype J]
  {P R D : ℝ}

lemma COp.re {A : Matrix Z U ℂ} (h : COp A R) : Op (A.map Complex.re) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have he : A.map Complex.re *ᵥ v = fun i => ((A *ᵥ lift v) i).re := by
    funext i
    simp [mulVec_apply, dotProduct, lift, Complex.re_sum]
  rw [he, ← cnorm_lift v]
  refine le_trans ?_ (h.apply _)
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma COp.im {A : Matrix Z U ℂ} (h : COp A R) : Op (A.map Complex.im) R := by
  refine ⟨h.nn, fun v => ?_⟩
  have he : A.map Complex.im *ᵥ v = fun i => ((A *ᵥ lift v) i).im := by
    funext i
    simp [mulVec_apply, dotProduct, lift, Complex.im_sum]
  rw [he, ← cnorm_lift v]
  refine le_trans ?_ (h.apply _)
  apply le_of_sq_le_sq _ (cnorm_nn _)
  rw [cnorm_parts]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma COp.sum {A : I → Matrix Z U ℂ} {s : Finset I} {r : I → ℝ}
    (h : ∀ i ∈ s, COp (A i) (r i)) : COp (∑ i ∈ s, A i) (∑ i ∈ s, r i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nn, fun v => ?_⟩
  rw [sum_mulVec, Finset.sum_mul]
  exact (cnorm_sum _ _).trans (sum_le_sum fun i hi => (h i hi).apply _)

lemma COp.sum_bound {A : I → Matrix Z U ℂ} {s : Finset I}
    (h : ∀ i ∈ s, COp (A i) R) : COp (∑ i ∈ s, A i) (s.card*R) := by
  simpa only [sum_const,nsmul_eq_mul] using COp.sum (r := fun _ => R) h

omit [Fintype Z] [Fintype V] in
lemma kron_pair (A : Matrix Z U ℂ) (B : Matrix V H ℂ) (v : U → ℂ) (u : H → ℂ) :
    (A ⊗ₖ B) *ᵥ pair v u = pair (A *ᵥ v) (B *ᵥ u) := by
  funext a
  simp only [pair,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma COp.kron {A : Matrix Z U ℂ} {B : Matrix V H ℂ}
    (ha : COp A R) (hb : COp B D) : COp (A ⊗ₖ B) (R*D) := by
  refine ⟨mul_nonneg ha.nn hb.nn,fun v => ?_⟩
  let w (i : U) := B *ᵥ (fun j => v (i,j))
  have he (i : Z) (k : V) :
      ((A ⊗ₖ B) *ᵥ v) (i,k) = (A *ᵥ fun j => w j k) i := by
    simp only [w, mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Finset.mul_sum, mul_assoc]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg ha.nn hb.nn) (cnorm_nn _))
  rw [mul_pow, mul_pow, mul_assoc]
  have hl : ∑ k, cnorm (A *ᵥ fun j => w j k)^2 ≤ R^2 * ∑ k, cnorm (fun j => w j k)^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun k _ => ha.square _
  have hr : ∑ j, cnorm (w j)^2 ≤ D^2 * ∑ j, cnorm (fun i => v (j,i))^2 := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => hb.square _
  simp only [cnorm_sq] at hl hr
  simp only [cnorm_sq, Fintype.sum_prod_type, he]
  rw [sum_comm]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [sum_comm]
  exact hr

section Tensor
variable [Fintype I] [DecidableEq I] {F G : I → Type}
  [∀ i, Fintype (F i)] [∀ i, Fintype (G i)]

def ctensor (A : ∀ i, Matrix (G i) (F i) ℂ) : Matrix (∀ i, G i) (∀ i, F i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

lemma cproduct_norm (v : ∀ i, F i → ℂ) : cnorm (product v) = ∏ i, cnorm (v i) := by
  refine (sq_eq_sq₀ (cnorm_nn _) (prod_nonneg fun i _ => cnorm_nn _)).mp ?_
  rw [← prod_pow]
  simp only [cnorm_sq, product, norm_prod, Fintype.prod_sum, prod_pow]

omit [∀ i, Fintype (G i)] in
lemma ctensor_apply (A : ∀ i, Matrix (G i) (F i) ℂ) (v : ∀ i, F i → ℂ) :
    ctensor A *ᵥ product v = product (fun i => A i *ᵥ v i) := by
  funext x
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, ctensor, of_apply, product]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [DecidableEq I] in
lemma ctensor_real (A : ∀ i, Matrix (G i) (F i) ℝ) :
    ctensor (fun i => (A i).map Complex.ofReal) = (tensorMap A).map Complex.ofReal := by
  ext x y
  simp only [ctensor,tensorMap,of_apply,Matrix.map_apply,Complex.ofReal_prod]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] [DecidableEq I] in
lemma ctensor_smul (c : I → ℂ) (A : ∀ i, Matrix (G i) (F i) ℂ) :
    ctensor (fun i => c i • A i) = (∏ i, c i) • ctensor A := by
  ext x y
  simp only [ctensor,of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]

omit [∀ i, Fintype (F i)] [∀ i, Fintype (G i)] in
lemma ctensor_add (A B : ∀ i, Matrix (G i) (F i) ℂ) :
    ctensor (fun i => A i + B i) =
      ∑ s ∈ (univ : Finset I).powerset, ctensor (fun i => if i ∈ s then A i else B i) := by
  ext x y
  simp only [ctensor, of_apply, Matrix.sum_apply, Matrix.add_apply]
  rw [Finset.prod_add (fun i => A i (x i) (y i)) (fun i => B i (x i) (y i))]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]

lemma COp.product {A : ∀ i, Matrix (G i) (F i) ℂ} {a : I → ℝ}
    (h : ∀ i, COp (A i) (a i)) :
    COp (ctensor A) (2^Fintype.card I * ∏ i, a i) := by
  let B := fun i => ((A i).map Complex.re).map Complex.ofReal
  let C := fun i => Complex.I • ((A i).map Complex.im).map Complex.ofReal
  have he : A = fun i => B i + C i := by
    funext i
    ext j k
    simp [B,C,mul_comm Complex.I]
  rw [he, ctensor_add]
  have hc : (((univ : Finset I).powerset.card):ℝ) = 2^Fintype.card I := by simp
  rw [← hc]
  refine COp.sum_bound fun s _ => ?_
  let D := fun i => if i ∈ s then (A i).map Complex.re else (A i).map Complex.im
  let c := fun i => if i ∈ s then (1:ℂ) else Complex.I
  have hd : ∀ i, Op (D i) (a i) := fun i => by
    unfold D
    split
    · exact (h i).re
    · exact (h i).im
  have hg : (fun i => if i ∈ s then B i else C i) =
      fun i => c i • (D i).map Complex.ofReal := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi,c,D,B,C]
  have hv : ‖∏ i, c i‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one fun i _ => by by_cases hi : i ∈ s <;> simp [hi,c]
  rw [hg, ctensor_smul, ctensor_real]
  simpa only [hv,one_mul] using (Op.product hd).lift.smul (∏ i, c i)

end Tensor
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.CSlice
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V] [Fintype I]
  {R D : ℝ} {p q n : ℕ}

def cslice (A : Matrix Z (U × H) ℝ) (v : U → ℂ) : Matrix Z H ℂ :=
  Matrix.of fun i j => (fun a => (A i (a,j) : ℂ)) ⬝ᵥ v

omit [Fintype Z] [Fintype H] in
lemma cslice_entry (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (i : Z) (j : H) :
    cslice A v i j = (fun a => (A i (a,j) : ℂ)) ⬝ᵥ v := rfl

omit [Fintype Z] in
lemma cslice_apply (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (w : H → ℂ) :
    cslice A v *ᵥ w = opC A (pair v w) := by
  funext i
  simp only [cslice_entry, opC, mulVec_apply, dotProduct, Matrix.row_apply, pair,
    Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  exact sum_comm

omit [Fintype Z] in
lemma cslice_lift (A : Matrix Z (U × H) ℝ) (v : U → ℝ) :
    cslice A (lift v) = (slice A v).map Complex.ofReal := by
  ext i j
  rw [Matrix.map_apply, cslice_entry, slice_entry]
  exact dot_lift _ _

omit [Fintype Z] [Fintype H] in
lemma cslice_scale (A : Matrix Z (U × H) ℝ) (v : U → ℂ) (t : ℂ) :
    cslice A (t • v) = t • cslice A v := by
  ext i j
  rw [cslice_entry, Matrix.smul_apply, cslice_entry, dotProduct_smul]

omit [Fintype Z] [Fintype H] in
lemma cslice_sub (A : Matrix Z (U × H) ℝ) (v w : U → ℂ) :
    cslice A (v-w) = cslice A v - cslice A w := by
  ext i j
  rw [cslice_entry, Matrix.sub_apply, cslice_entry, cslice_entry, dotProduct_sub]

lemma Op.cslice {A : Matrix Z (U × H) ℝ} (h : Op A R) (v : U → ℂ) :
    COp (ScaleModel.cslice A v) (R*cnorm v) := by
  refine ⟨mul_nonneg h.nn (cnorm_nn _),fun w => ?_⟩
  rw [cslice_apply, mul_assoc, ← cnorm_pair]
  exact h.lift.apply _

def cword (v : Fin p → U → ℂ) : Word U p → ℂ := product v

omit [Fintype U] in
lemma cword_apply (v : Fin p → U → ℂ) (x : Word U p) :
    cword v x = ∏ i, v i (x i) := rfl

lemma cword_norm (v : Fin p → U → ℂ) : cnorm (cword v) = ∏ i, cnorm (v i) :=
  cproduct_norm v

lemma cword_unit {v : Fin p → U → ℂ} (h : ∀ i, cnorm (v i) ≤ 1) :
    cnorm (cword v) ≤ 1 := by
  rw [cword_norm]
  simpa only [prod_const_one] using prod_le_prod₀ (s := univ)
    (f := fun i => cnorm (v i)) (g := fun _ => 1)
    (fun _ _ => cnorm_nn _) (fun i _ => h i)

omit [Fintype U] in
lemma cword_perm (v : Fin p → U → ℂ) (σ : Equiv.Perm (Fin p)) (x : Word U p) :
    cword (v ∘ σ) (x ∘ σ) = cword v x :=
  Equiv.prod_comp σ (fun i => v i (x i))

omit [Fintype Z] in
lemma cslice_perm (A : Coeff p U H Z) (v : Fin p → U → ℂ) (σ : Equiv.Perm (Fin p)) :
    cslice (canonical A) (cword (v ∘ σ)) = cslice (canonical A) (cword v) := by
  ext z j
  simp only [cslice_entry, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl U)) _ _ fun x => ?_
  let y := x ∘ σ.symm
  have he : x = y ∘ σ := (funext fun i => by simp [y]).symm
  change _ = (canonical A z (y,j) : ℂ) * cword v y
  conv_lhs => rw [he]
  rw [canonical_perm, cword_perm]

omit [Fintype U] in
lemma cword_append (x : Fin p → U → ℂ) (y : Fin q → U → ℂ) (w : Word U (p+q)) :
    cword (Fin.append x y) w =
      cword x (w ∘ Fin.castAdd q) * cword y (w ∘ Fin.natAdd p) := by
  simp [cword_apply,Fin.prod_univ_add]

omit [Fintype Z] in
lemma pop_cword (A : Coeff (p+q) U H Z) (x : Fin p → U → ℂ) (y : Fin q → U → ℂ) (v : H → ℂ) :
    cslice (pop A (rfl : p+q=p+q)) (cword x) *ᵥ pair (cword y) v =
      cslice A (cword (Fin.append x y)) *ᵥ v := by
  funext i
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type, cslice_entry,
    Finset.sum_mul, pop_entry, pair]
  rw [sum_comm (s := (univ : Finset (Word U q)))]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (appendEquiv U p q) _ _ ?_
  rintro ⟨a,b⟩
  rw [appendEquiv_apply,cword_append]
  have h1 : Fin.append a b ∘ Fin.castAdd q = a := funext fun i => Fin.append_left _ _ _
  have h2 : Fin.append a b ∘ Fin.natAdd p = b := funext fun i => Fin.append_right _ _ _
  rw [h1,h2]
  ring

def slots (s : Finset (Fin p)) : Fin (p-s.card) ⊕ Fin s.card ≃ Fin p :=
  ((Fintype.equivFinOfCardEq (α := {i : Fin p // i ∉ s}) (by
      rw [Fintype.card_subtype]
      rw [show univ.filter (fun i => i ∉ s) = sᶜ by ext i; simp, card_compl, Fintype.card_fin])).symm.sumCongr
    (Fintype.equivFinOfCardEq (α := {i : Fin p // i ∈ s}) (Fintype.card_coe _)).symm).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ s)))

def frozen (s : Finset (Fin p)) (i : Fin (p-s.card)) : Fin p := slots s (.inl i)
def free (s : Finset (Fin p)) (i : Fin s.card) : Fin p := slots s (.inr i)

lemma frozen_notin (s : Finset (Fin p)) (i : Fin (p-s.card)) : frozen s i ∉ s := by
  unfold frozen slots
  exact @Subtype.property _ (fun i => i ∉ s) _

lemma free_mem (s : Finset (Fin p)) (i : Fin s.card) : free s i ∈ s := by
  unfold free slots
  exact Subtype.property _

lemma card_sub (s : Finset (Fin p)) : p - s.card + s.card = p :=
  Nat.sub_add_cancel (by simpa using s.card_le_univ)

omit [Fintype Z] in
lemma pop_cword_perm (A : Coeff n U H Z) (eq : p+q=n) (e : Fin p ⊕ Fin q ≃ Fin n)
    (u : Fin n → U → ℂ) (v : H → ℂ) :
    cslice (pop (canonical A) eq) (cword (fun i => u (e (.inl i)))) *ᵥ
      pair (cword (fun i => u (e (.inr i)))) v = cslice (canonical A) (cword u) *ᵥ v := by
  subst n
  rw [pop_cword]
  let σ : Equiv.Perm (Fin (p+q)) := finSumFinEquiv.symm.trans e
  have he : Fin.append (fun i => u (e (.inl i))) (fun i => u (e (.inr i))) = u ∘ σ := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [σ]
    · simp [σ]
  rw [he, cslice_perm]

omit [Fintype Z] in
lemma cslice_subset (A : Coeff p U H Z) (s : Finset (Fin p))
    (x y : Fin p → U → ℂ) (v : H → ℂ) :
    cslice (canonical A) (cword (fun i => if i ∈ s then y i else x i)) *ᵥ v =
      cslice (pop (canonical A) (card_sub s)) (cword (x ∘ frozen s)) *ᵥ
        pair (cword (y ∘ free s)) v := by
  rw [← pop_cword_perm A (card_sub s) (slots s)]
  have h1 (i : Fin (p-s.card)) : slots s (.inl i) ∉ s := frozen_notin s i
  have h2 (i : Fin s.card) : slots s (.inr i) ∈ s := free_mem s i
  simp only [h1,h2,ite_false,ite_true]
  rfl

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Directions
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U H Z J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype J]
  {p i : ℕ} {A : Coeff p U H Z} {P S D t : ℝ} {v : Fin p → U → ℂ}

def partialMap (A : Coeff p U H Z) (s : Finset (Fin p)) (v : Fin p → U → ℂ) :
    Matrix Z (Word U s.card × H) ℂ :=
  cslice (pop (canonical A) (card_sub s)) (cword (v ∘ frozen s))

structure Directions (A : Coeff p U H Z) (P S t : ℝ) (v : Fin p → U → ℂ) : Prop where
  nn : 0 ≤ t
  le_one : t ≤ 1
  unit : ∀ i, cnorm (v i) ≤ 1
  cap : ∀ s, COp (((t^p:ℝ):ℂ) • partialMap A s v) (P * S^s.card)

def Accepted (A : Coeff p U H Z) (P S : ℝ) (z : Word U p → ℂ) : Prop :=
  ∃ (t : ℝ) (v : Fin p → U → ℂ), Directions A P S t v ∧
    z = ((t^p:ℝ):ℂ) • cword v

lemma partialMap_bound (ha : Op (canonical A) D) (hv : ∀ i, cnorm (v i) ≤ 1)
    (s : Finset (Fin p)) : COp (partialMap A s v) D :=
  ((ha.pop _).cslice _).mono
    (mul_le_of_le_one_right ha.nn (cword_unit fun _ => hv _))

lemma COp.unscale {A : Matrix Z H ℂ} (ht : 0 < t) (h : COp ((t:ℂ) • A) P) :
    COp A (P/t) := by
  refine ⟨div_nonneg h.nn ht.le,fun w => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  have hi := h.apply w
  rwa [smul_mulVec, cnorm_real_smul, abs_of_pos ht] at hi

lemma interpolated {A : Matrix Z H ℂ} {q : ℕ}
    (ha : COp A (P*S^p)) (hb : COp (((t^p:ℝ):ℂ) • A) (P*S^q))
    (ht : 0 ≤ t) (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) :
    COp (((t^(p-i):ℝ):ℂ) • A) (P*S^(i+q)) := by
  have hs0 := zero_le_one.trans hs
  have ht0 := pow_nonneg ht (p-i)
  rcases le_or_gt (t*S) 1 with h|h
  · apply (ha.scale ht0).mono
    calc
      _ = (t*S)^(p-i) * (P*S^i) := by
        rw [mul_pow, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi]
        ring
      _ ≤ P*S^i := mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (mul_nonneg ht hs0) h)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by omega)) hp
  · have ht' : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans h) hs0
    apply ((COp.unscale (pow_pos ht' p) hb).scale ht0).mono
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos ht' p)]
    calc
      _ ≤ t^(p-i) * (P*S^q) * (t*S)^i :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.le)
      _ = _ := by
        rw [mul_pow t S, pow_add S i q, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hi]
        ring

lemma Directions.paid (h : Directions A P S t v) (ha : Op (canonical A) (P*S^p))
    (hp : 0 ≤ P) (hs : 1 ≤ S) (hi : i ≤ p) (s : Finset (Fin p)) :
    COp (((t^(p-i):ℝ):ℂ) • partialMap A s v) (P*S^(i+s.card)) :=
  interpolated (partialMap_bound ha h.unit _) (h.cap s) h.nn hp hs hi

abbrev Packed (U : Type) (p : ℕ) := Option (Σ _ : Fin p, RealSpace U)

def packPoint (t : ℝ) (v : Fin p → U → ℂ) : Packed U p → ℝ
  | none => t/2
  | some j => joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i)) j / 2

lemma packPoint_unit (h : Directions A P S t v) : vnorm (packPoint t v) ≤ 1 := by
  let y := joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i))
  have hy : vnorm y ≤ 1 := joinVec_unit (by simp) (by simp)
    (fun i => by rw [encode_norm]; exact h.unit i)
  have he : packPoint t v ⬝ᵥ packPoint t v = t^2/4 + (y ⬝ᵥ y)/4 := by
    rw [dot_sq, Fintype.sum_option, dot_sq, Finset.sum_div]
    norm_num [packPoint, div_pow, y]
  rw [vnorm_iff zero_le_one, he]
  linarith only [(vnorm_iff zero_le_one).mp hy, pow_le_one₀ h.nn h.le_one (n := 2)]

def readSlot (U : Type) [Fintype U] (j : Fin p) : Matrix U (Packed U p) ℂ :=
  decode U * ((((p+1:ℝ) • pick (fun _ : Fin p => RealSpace U) j) *
    tailCoord (Σ _ : Fin p, RealSpace U)).map Complex.ofReal)

lemma packPoint_scalar (t : ℝ) (v : Fin p → U → ℂ) :
    scalarCoord _ ⬝ᵥ packPoint t v = t := by
  simp [scalarCoord,packPoint,dotProduct,Fintype.sum_option]
  ring

lemma readSlot_packPoint (t : ℝ) (v : Fin p → U → ℂ) (i : Fin p) :
    readSlot U i *ᵥ lift (packPoint t v) = v i := by
  have he : tailCoord _ *ᵥ packPoint t v =
      joinVec (fun _ => (p+1:ℝ)⁻¹) (fun i => encode (v i)) := by
    ext j
    rw [tailCoord, smul_mulVec, Pi.smul_apply, push_tr_apply, packPoint, smul_eq_mul]
    ring
  rw [readSlot, ← mulVec_mulVec, mul_lift, ← mulVec_mulVec, he,
    pick_join_scaled _ _ (by positivity), decode_encode]

lemma readSlot_op (U : Type) [Fintype U] (i : Fin p) :
    COp (readSlot U i) (4*(p+1:ℝ)) := by
  unfold readSlot
  apply ((decode_op _).comp (((pick_op _ i).scale (by positivity)).comp (tailCoord_op _)).lift).mono
  ring_nf
  exact le_rfl

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Observation
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate

variable {U V H Z J I : Type} [Fintype U] [Fintype V] [Fintype H] [Fintype Z] [Fintype J]
  {p q : ℕ} {P R T : ℝ}

omit [Fintype U] in
lemma encode_scale (u : U → ℂ) (r : ℝ) : encode ((r:ℂ) • u) = r • encode u := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_add (u v : U → ℂ) : encode (u+v) = encode u + encode v := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_sub (u v : U → ℂ) : encode (u-v) = encode u - encode v := by
  funext i
  cases i <;> simp [encode]

omit [Fintype U] in
lemma encode_sum (s : Finset I) (u : I → U → ℂ) :
    encode (∑ i ∈ s, u i) = ∑ i ∈ s, encode (u i) := by
  funext i
  cases i <;> simp [encode, Finset.sum_apply, Complex.re_sum, Complex.im_sum]

omit [Fintype U] [Fintype V] in
lemma lift_pair (u : U → ℝ) (v : V → ℝ) :
    lift (prodVec u v) = pair (lift u) (lift v) := by
  funext i
  simp only [lift, prodVec, pair, Complex.ofReal_mul]

omit [Fintype U] in
lemma lift_power (p : ℕ) (u : U → ℝ) : lift (power p u) = cword (fun _ => lift u) := by
  funext i
  simp only [cword_apply, power_apply, lift, Complex.ofReal_prod]

omit [Fintype U] in
lemma cword_add (x y : Fin p → U → ℂ) (t : ℝ) :
    cword (fun i => x i + (t:ℂ) • y i) = ∑ s ∈ (univ : Finset (Fin p)).powerset,
      ((t^s.card:ℝ):ℂ) • cword (fun i => if i ∈ s then y i else x i) := by
  funext w
  simp only [cword_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [add_comm (x _ _)]
  rw [Finset.prod_add (fun i => (t:ℂ)*y i (w i)) (fun i => x i (w i))]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rhs; rw [← prod_sdiff (subset_univ s), mul_comm]
  rw [prod_mul_distrib, prod_const, Complex.ofReal_pow, mul_assoc]
  congr 2
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

omit [Fintype U] [Fintype V] in
lemma pair_scale_left (c : ℂ) (u : U → ℂ) (v : V → ℂ) :
    pair (c • u) v = c • pair u v := by
  funext i
  simp [pair, mul_assoc]

omit [Fintype U] [Fintype V] in
lemma pair_sum_left {s : Finset I} (u : I → U → ℂ) (v : V → ℂ) :
    pair (∑ i ∈ s, u i) v = ∑ i ∈ s, pair (u i) v := by
  funext i
  simp only [pair, Finset.sum_apply, Finset.sum_mul]

def observe (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ) (v : Fin q → U → ℂ) :
    Matrix (RealSpace Z) J ℝ :=
  blockReal (B * Matrix.of (fun i j => cword v i.1 * D i.2 j))

omit [Fintype Z] in
lemma observe_apply (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ)
    (v : Fin q → U → ℂ) (w : J → ℝ) :
    observe B D v *ᵥ w = encode (B *ᵥ pair (cword v) (D *ᵥ lift w)) := by
  rw [observe, blockReal_apply, ← mulVec_mulVec]
  congr 2
  funext i
  simp only [mulVec_apply, dotProduct, Matrix.row_apply, of_apply, pair, mul_assoc, Finset.mul_sum]

omit [Fintype Z] in
lemma observe_scale (B : Matrix Z (Word U q × H) ℂ) (D : Matrix H J ℂ)
    (v : Fin q → U → ℂ) (t : ℝ) :
    observe ((t:ℂ) • B) D v = t • observe B D v := by
  apply Matrix.ext_of_mulVec_single
  intro w
  rw [observe_apply, smul_mulVec, encode_scale, smul_mulVec, observe_apply]

lemma observe_rep {B : Matrix Z (Word U q × H) ℂ} {D : Matrix H J ℂ}
    {C : Fin q → Matrix U V ℂ} (hB : COp B P) (hD : COp D R)
    (hC : ∀ i, COp (C i) T) :
    Rep q (fun v : V → ℝ => observe B D (fun i => C i *ᵥ lift v))
      (P*((2*T)^q*R)) := by
  have ht : COp (ctensor C) ((2*T)^q) := by
    simpa only [prod_const,card_univ,Fintype.card_fin,mul_pow] using
      COp.product (a := fun _ => T) hC
  refine ⟨_, (hB.comp (ht.kron hD)).real,fun v => ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, slice_apply, blockReal_apply, lift_pair, lift_power, ← mulVec_mulVec,
    kron_pair, observe_apply]
  congr 3
  exact ctensor_apply C (fun _ => lift v)

def slotValues (v : Packed U p → ℝ) : Fin p → U → ℂ :=
  fun i => readSlot U i *ᵥ lift v

lemma slotValues_point (v : Fin p → U → ℂ) (t : ℝ) :
    slotValues (packPoint t v) = v := funext (readSlot_packPoint t v)

lemma slotValues_line (v : Fin p → U → ℂ) (t a : ℝ) (w : Packed U p → ℝ) :
    slotValues (packPoint t v + a • w) = fun i => v i + (a:ℂ) • slotValues w i := by
  have he : lift (packPoint t v + a • w) =
      lift (packPoint t v) + (a:ℂ) • lift w := by
    funext i
    simp [lift]
  funext i
  simp only [slotValues, he, Matrix.mulVec_add, Matrix.mulVec_smul, readSlot_packPoint]

omit [Fintype Z] in
lemma observe_line (A : Coeff p U H Z) (D : Matrix H J ℂ)
    (v : Fin p → U → ℂ) (t a : ℝ) (w : Packed U p → ℝ) :
    observe ((canonical A).map Complex.ofReal) D (slotValues (packPoint t v + a • w)) =
      ∑ s ∈ (univ : Finset (Fin p)).powerset,
        a^s.card • observe (partialMap A s v) D (slotValues w ∘ free s) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slotValues_line,observe_apply,cword_add,pair_sum_left,mulVec_sum,encode_sum,sum_mulVec]
  refine sum_congr rfl fun s _ => ?_
  rw [pair_scale_left, Matrix.mulVec_smul, encode_scale, smul_mulVec, observe_apply,
    ← opC, ← cslice_apply, cslice_subset, partialMap]

def packedEvaluation (A : Coeff p U H Z) (D : Matrix H J ℂ) (v : Packed U p → ℝ) :
    Matrix (RealSpace Z) J ℝ :=
  (scalarCoord _ ⬝ᵥ v)^p • observe ((canonical A).map Complex.ofReal) D (slotValues v)

lemma packed_rep {A : Coeff p U H Z} {D : Matrix H J ℂ}
    (hA : Op (canonical A) P) (hD : COp D R) :
    Rep (p+p) (packedEvaluation A D) (2^p * (P*((2*(4*(p+1:ℝ)))^p*R))) :=
  (observe_rep hA.lift hD (readSlot_op U)).scalePower (scalarCoord_norm _) rfl

omit [Fintype Z] in
lemma packed_value (A : Coeff p U H Z) (D : Matrix H J ℂ)
    (v : Fin p → U → ℂ) (t : ℝ) (x : J → ℝ) :
    packedEvaluation A D (packPoint t v) *ᵥ x =
      encode (cslice (canonical A) (((t^p:ℝ):ℂ) • cword v) *ᵥ (D *ᵥ lift x)) := by
  rw [packedEvaluation, packPoint_scalar, slotValues_point, smul_mulVec, observe_apply,
    cslice_apply, pair_scale_left, opC_smul, encode_scale]
  rfl

end LogRank.ScaleModel
end
