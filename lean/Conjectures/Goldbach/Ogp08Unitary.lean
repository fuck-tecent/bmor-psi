import Mathlib

namespace GoldUnit

noncomputable def wal (k : ℕ) (x y : Fin (2^k)) : ℂ :=
  ∏ i : Fin k, (-1 : ℂ)^((finFunctionFinEquiv.symm x i).val *
    (finFunctionFinEquiv.symm y i).val)

private theorem walBit (a b : Fin 2) :
    (∑ i : Fin 2, star ((-1 : ℂ)^(i.val * a.val)) * (-1 : ℂ)^(i.val * b.val)) =
      if a = b then (2:ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two]

theorem walOrtho (k : ℕ) (a b : Fin (2^k)) :
    (∑ i, star (wal k i a) * wal k i b) =
      if a = b then (↑(2^k : ℕ) : ℂ) else 0 := by
  let e : (Fin k → Fin 2) ≃ Fin (2^k) := finFunctionFinEquiv
  let f := fun (j : Fin k) (i : Fin 2) =>
    star ((-1:ℂ)^(i.val * (e.symm a j).val)) * (-1:ℂ)^(i.val * (e.symm b j).val)
  calc
    _ = ∑ x : Fin k → Fin 2, ∏ j : Fin k, f j (x j) := by
      rw [← e.sum_comp (fun i => star (wal k i a) * wal k i b)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [e, wal, Equiv.symm_apply_apply, star_prod, ← Finset.prod_mul_distrib, f]
    _ = ∏ j : Fin k, ∑ i : Fin 2, f j i :=
      (Fintype.prod_sum (κ := fun _ => Fin 2) f).symm
    _ = _ := by
      simp only [f, walBit]
      by_cases h : a = b
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨j,hj⟩ := Function.ne_iff.mp (e.symm.injective.ne h)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private lemma five_exact (r : ℕ) :
    ∃ t : ℕ, 5^(2^r) = 1 + 4 * 2^r * (2*t+1) := by
  induction r with
  | zero => exact ⟨0, rfl⟩
  | succ r ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t + 2^r * (2*t+1)^2, ?_⟩
    rw [pow_succ, pow_mul, ht]
    ring

private lemma five_exists (r x : ℕ) : ∃ i : ℕ, 5^i ≡ 1+4*x [MOD 4*2^r] := by
  induction r with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero,pow_zero,mul_one,Nat.left_modEq_add_iff]
    exact dvd_mul_right _ _
  | succ r ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨t,ht⟩ := five_exact r
    obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hi.symm
    push_cast at hk
    by_cases e : k % 2 = 0
    · refine ⟨i, Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr ⟨k/2, ?_⟩)⟩
      push_cast
      rw [hk, pow_succ]
      have ek : k = 2 * (k / 2) := by omega
      linear_combination (4 * (2:ℤ)^r) * ek
    · obtain ⟨a,ha⟩ : Odd ((5:ℕ)^i) := (show Odd (5:ℕ) from ⟨2,rfl⟩).pow
      have ha' : (5:ℤ)^i = 2 * (a:ℤ) + 1 := by exact_mod_cast ha
      have ht' : (5:ℤ)^(2^r) = 1 + 4 * (2:ℤ)^r * (2*(t:ℤ)+1) := by exact_mod_cast ht
      refine ⟨i + 2^r, Nat.ModEq.symm (Nat.modEq_iff_dvd.mpr
        ⟨k/2 + 2*(a:ℤ)*t + a + t + 1, ?_⟩)⟩
      push_cast
      have ek : k = 2 * (k / 2) + 1 := by omega
      rw [pow_add, ht', pow_succ]
      linear_combination hk + (4*(2:ℤ)^r*(2*t+1))*ha' + (4*(2:ℤ)^r)*ek

private lemma five_mod (n i : ℕ) :
    5^i ≡ 5^(i % 2^n) [MOD 4*2^n] := by
  obtain ⟨t,ht⟩ := five_exact n
  have h : 5^(2^n) ≡ 1 [MOD 4*2^n] := by
    rw [ht,Nat.add_modEq_left_iff]
    exact dvd_mul_right _ _
  calc
    _ = 5^(i % 2^n + 2^n * (i / 2^n)) := by rw [Nat.mod_add_div]
    _ = 5^(i % 2^n) * (5^(2^n))^(i / 2^n) := by rw [pow_add,pow_mul]
    _ ≡ 5^(i % 2^n) * 1^(i / 2^n) [MOD 4*2^n] :=
      (h.pow _).mul_left _
    _ = _ := by rw [one_pow,mul_one]

theorem logInj (n : ℕ) :
    let u := fun x : ℕ => sInf {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^(n+1))]}
    ∀ a b : ℕ, a < 2^n → b < 2^n → u a ≡ u b [MOD 2^n] → a = b := by
  intro u a b ha hb eq
  have hu (x : ℕ) : 5^(u x) ≡ 1+4*x [MOD 4*2^n] := by
    apply Nat.ModEq.of_dvd (show 4*2^n ∣ 4*2^(n+1) by rw [pow_succ, ← mul_assoc]; exact dvd_mul_right _ _)
    exact Nat.sInf_mem (s := {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^(n+1))]}) (five_exists (n+1) x)
  have ee : 5^(u a) ≡ 5^(u b) [MOD 4*2^n] := by
    have h := five_mod n (u a)
    rw [show u a % 2^n = u b % 2^n from eq] at h
    exact h.trans (five_mod n (u b)).symm
  have h := Nat.ModEq.add_left_cancel' 1 ((hu a).symm.trans (ee.trans (hu b)))
  exact (Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ) ≠ 0) h).eq_of_lt_of_lt ha hb

noncomputable def root (n : ℕ) : ℂ :=
  (Complex.exp (2*Real.pi*Complex.I/(2 : ℂ)^(n+1)))⁻¹

theorem dftOrtho (n a b : ℕ) (h : a ≡ b [MOD 2^n] → a = b) :
    (∑ i : Fin (2^n), root n ^ ((2*i.val+1)*a) * star (root n ^ ((2*i.val+1)*b))) =
      if a = b then (↑(2^n : ℕ) : ℂ) else 0 := by
  have pr : IsPrimitiveRoot (root n) (2^(n+1)) := by
    unfold root
    apply IsPrimitiveRoot.inv
    simpa using Complex.isPrimitiveRoot_exp (2^(n+1)) (by positivity)
  have sq : IsPrimitiveRoot (root n ^ 2) (2^n) :=
    IsPrimitiveRoot.pow (by positivity) pr (pow_succ' 2 n)
  have nz : root n ≠ 0 := pr.ne_zero (by positivity)
  have cs : star (root n) = (root n)⁻¹ :=
    (Complex.inv_eq_conj (pr.norm'_eq_one (by positivity))).symm
  let z := root n ^ a / root n ^ b
  have term (i : ℕ) : root n ^ ((2*i+1)*a) * star (root n ^ ((2*i+1)*b)) =
      z * (z^2)^i := by
    rw [star_pow,cs,inv_pow,← div_eq_mul_inv,Nat.mul_comm (2*i+1) a,
      Nat.mul_comm (2*i+1) b,pow_mul,pow_mul,← div_pow,pow_add,pow_one,pow_mul,mul_comm]
  simp_rw [term]
  rw [← Finset.mul_sum]
  by_cases e : a = b
  · have eq : z = 1 := by unfold z; rw [e,div_self (pow_ne_zero _ nz)]
    simp [eq,e]
  have ratio : z^2 = (root n^2)^a / (root n^2)^b := by
    unfold z
    rw [div_pow,pow_right_comm (root n) a 2,pow_right_comm (root n) b 2]
  have ne : z^2 ≠ 1 := by
    intro eq
    rw [ratio,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ nz))] at eq
    apply e
    apply h
    have fin : IsOfFinOrder (root n ^ 2) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n,by positivity,sq.pow_eq_one⟩
    rw [sq.eq_orderOf]
    exact fin.pow_eq_pow_iff_modEq.mp eq
  have full : (z^2)^(2^n) = 1 := by
    rw [ratio,div_pow,pow_right_comm (root n^2) a (2^n),pow_right_comm (root n^2) b (2^n),
      sq.pow_eq_one,one_pow,one_pow,div_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => (z^2)^i),geom_sum_eq ne,full]
  simp [e]

open Matrix

lemma unit_comp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℂ) (D : Matrix ι κ ℂ) (c : ℂ) (hc : c ≠ 0) (hs : star c = c)
    (hcard : Fintype.card ι = Fintype.card κ) (hw : Wᴴ * W = c • (1 : Matrix ι ι ℂ))
    (hd : D * Dᴴ = c • (1 : Matrix ι ι ℂ)) :
    (c⁻¹ • (W * D))ᴴ * (c⁻¹ • (W * D)) = 1 := by
  have h : D * (c⁻¹ • Dᴴ) = 1 := by
    rw [Matrix.mul_smul, hd, inv_smul_smul₀ hc]
  have k := (Matrix.mul_eq_one_comm_of_card_eq ι κ ℂ hcard).mp h
  rw [Matrix.smul_mul] at k
  rw [conjTranspose_smul, star_inv₀, hs, conjTranspose_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, inv_smul_smul₀ hc]
  exact k

abbrev Rows (p e : ℕ) := (Fin (2^e) × Fin (2^p)) × Fin (2^p)
abbrev Cols (p e : ℕ) := Fin (2^(p+e)) × Fin (2^p)

def rowMap (p e : ℕ) : Rows p e ≃ Fin (2^((p+e)+p)) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
    (finProdFinEquiv.trans (finCongr (show 2^e * 2^p = 2^(p+e) by rw [pow_add, Nat.mul_comm (2^p)]))))).trans
    (finProdFinEquiv.trans (finCongr (by rw [pow_add (2:ℕ) (p+e), Nat.mul_comm])))

def colMap (p e : ℕ) : Cols p e ≃ Fin (2^((p+e)+p)) :=
  finProdFinEquiv.trans (finCongr (pow_add (2:ℕ) (p+e) p).symm)

lemma rowMap_val (p e : ℕ) (x : Rows p e) :
    (rowMap p e x).val = x.1.2.val + 2^p*x.1.1.val + 2^(p+e)*x.2.val := by
  rfl

lemma colMap_val (p e : ℕ) (x : Cols p e) :
    (colMap p e x).val = x.2.val + 2^p*x.1.val := by rfl

def wMat (p e : ℕ) (w : (k : ℕ) → Fin (2^k) → Fin (2^k) → ℂ) :
    Matrix (Rows p e) (Rows p e) ℂ :=
  Matrix.of fun x y => w p x.2 y.1.2 * w e x.1.1 y.1.1 * w p x.1.2 y.2

lemma w_unit (p e : ℕ) (w : (k : ℕ) → Fin (2^k) → Fin (2^k) → ℂ)
    (ho : ∀ k (a b : Fin (2^k)), (∑ i, star (w k i a) * w k i b) =
      if a = b then (↑(2^k : ℕ) : ℂ) else 0) :
    (wMat p e w)ᴴ * wMat p e w =
      ((↑(2^p : ℕ) : ℂ)*↑(2^(p+e) : ℕ)) • (1 : Matrix (Rows p e) (Rows p e) ℂ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, wMat, Matrix.of_apply, star_mul]
  have rearr (i : Fin (2^e)) (j k : Fin (2^p)) :
      star (w p j c) * (star (w e i a) * star (w p k b)) *
        (w p k b' * w e i a' * w p j c') =
      (star (w e i a) * w e i a') * (star (w p j c) * w p j c') *
        (star (w p k b) * w p k b') := by ring
  simp only [rearr, ← Finset.mul_sum, ← Finset.sum_mul, ho]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [ha,hb,hc, pow_add]
  ring

noncomputable def idx (n a : ℕ) : ℕ :=
  sInf {i : ℕ | 5^i ≡ 1+4*a [MOD 4*(2^(n+1))]}

noncomputable def dMat (p e : ℕ) : Matrix (Rows p e) (Cols p e) ℂ :=
  Matrix.of fun x y => root (p+e+p) ^ ((2*(colMap p e y).val+1)*
    idx (p+e+p) (rowMap p e x).val)

lemma d_unit (p e : ℕ) : dMat p e * (dMat p e)ᴴ =
    ((↑(2^p : ℕ) : ℂ)*↑(2^(p+e) : ℕ)) • (1 : Matrix (Rows p e) (Rows p e) ℂ) := by
  ext x y
  let n := p+e+p
  let r := rowMap p e
  let a := idx n (r x).val
  let b := idx n (r y).val
  have hk : a ≡ b [MOD 2^n] → x = y := fun h =>
    r.injective (Fin.ext (logInj n _ _ (r x).isLt (r y).isLt h))
  have heq : a = b ↔ x = y := ⟨fun h => hk (by rw [h]), fun h => by unfold a b; rw [h]⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let f := fun i : Fin (2^n) => root n ^ ((2*i.val+1)*a) * star (root n ^ ((2*i.val+1)*b))
  calc
    _ = ∑ i : Fin (2^n), f i := (colMap p e).sum_comp f
    _ = _ := by
      unfold f
      rw [dftOrtho n a b (fun h => heq.mpr (hk h)), if_congr heq rfl rfl]
      split
      · rw [mul_one, show 2^n = 2^(p+e)*2^p from pow_add 2 (p+e) p, Nat.cast_mul, mul_comm]
      · exact (mul_zero _).symm

end GoldUnit

open GoldUnit

theorem Conjectures.Goldbach.Ogp08Unitary : (by
  classical
  exact
    ∀ p e : ℕ, 2 ≤ p → e ≤ 1 →
    let q := p+e
    let L := 2^p
    let H := 2^q
    let J := Fin (2^e) × Fin L
    let w := fun (k : ℕ) (x y : Fin (2^k)) => ∏ i : Fin k, (-1 : ℂ)^((finFunctionFinEquiv.symm x i).val * (finFunctionFinEquiv.symm y i).val)
    let u := fun x : ℕ => sInf {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^(q+(p+1)))]}
    let root := (Complex.exp (2*Real.pi*Complex.I/(2 : ℂ)^(q+(p+1))))⁻¹
    let T := fun (r : J) (s : Fin L) (h : Fin H) (m : Fin L) =>
      (∑ j : J, ∑ y : Fin L, w p s j.2 * w e r.1 j.1 * w p r.2 y *
       root^((2*(m.val+L*h.val)+1)*u (j.2.val+L*j.1.val+H*y.val)))/((L : ℂ)*H)
    let V : Matrix (J × Fin L) (Fin H × Fin L) ℂ := Matrix.of (fun x y => T x.1 x.2 y.1 y.2)
    V.conjTranspose * V = 1) := by
  intro p e _ _ q L H J w u ζ T V
  let c := (L:ℂ)*H
  have hc : c ≠ 0 := by
    unfold c L H
    push_cast
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  have hs : star c = c := by simp [c]
  have hcard : Fintype.card (Rows p e) = Fintype.card (Cols p e) :=
    Fintype.card_congr ((rowMap p e).trans (colMap p e).symm)
  have heq : V = c⁻¹ • (wMat p e wal * dMat p e) := by
    ext x y
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    change T x.1 x.2 y.1 y.2 = _
    unfold T
    rw [div_eq_inv_mul]
    rfl
  rw [heq]
  exact unit_comp _ _ c hc hs hcard (w_unit p e wal walOrtho) (d_unit p e)

