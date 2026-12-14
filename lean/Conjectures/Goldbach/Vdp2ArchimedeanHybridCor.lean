import Mathlib
import Conjectures.Goldbach.VdpBAdicInverseDigitStep
import Conjectures.Goldbach.VdpDigitPairingMaster
import Conjectures.Goldbach.VdpMidpointLinearization
import Conjectures.Goldbach.VdpPairingStepContraction

namespace S6
def words {b : ℕ} (A : Finset (Fin b)) (m : ℕ) :=
  (Finset.univ : Finset (Fin m → Fin b)).filter fun w => ∀ i, w i ∈ A

def val {m b : ℕ} (w : Fin m → Fin b) : ℕ := ∑ i, (w i).val * b ^ i.val

def pack {m r b : ℕ} (a0 top : Fin b) (mid : Fin r → Fin b) (x y : Fin m → Fin b) : ℕ :=
  a0.val + b * val x + b^(m+1) * val mid +
  b^(m+1+r) * (val (fun i : Fin m => y i.rev) + b^m * top.val)

noncomputable def kernel {m b : ℕ} (v : ℤ) (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
    (f g : (Fin m → Fin b) → ℂ) (x y : Fin m → Fin b) : ℂ :=
  f x * g y * ∏ i : Fin m, (φ i (fun t => x ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) (y i) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v * ((x i).val : ℤ) * ((y i).val : ℤ) : ℤ) : ℂ) / (b : ℂ))))
end S6

namespace S6

open Finset

private lemma wordBlocks {b : ℕ} (A : Finset (Fin b)) (m n : ℕ) (f : ℕ → ℂ) :
    (∑ w ∈ words A (m+n), f (val w)) =
      ∑ u ∈ words A m, ∑ v ∈ words A n, f (val u + b^m * val v) := by
  rw [← sum_product']
  symm
  let e := Fin.appendEquiv (α := Fin b) m n
  have hmem (uv : (Fin m → Fin b) × (Fin n → Fin b)) :
      e uv ∈ words A (m+n) ↔ uv ∈ words A m ×ˢ words A n := by
    change Fin.append uv.1 uv.2 ∈ _ ↔ _
    simp only [words, mem_product, mem_filter, mem_univ, true_and]
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
  refine sum_bij' (fun uv _ => e uv) (fun w _ => e.symm w)
    (fun uv h => (hmem uv).mpr h) ?_ (fun uv _ => e.symm_apply_apply uv)
    (fun w _ => e.apply_symm_apply w) ?_
  · intro w hw
    exact (hmem _).mp (by rw [e.apply_symm_apply]; exact hw)
  · rintro ⟨u, v⟩ _
    change f (val u + b^m * val v) = f (val (Fin.append u v))
    congr 1
    unfold val
    rw [Fin.sum_univ_add, mul_sum]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private lemma wordSingle {b : ℕ} (A : Finset (Fin b)) (f : ℕ → ℂ) :
    (∑ w ∈ words A 1, f (val w)) = ∑ d ∈ A, f d.val := by
  refine sum_bij' (fun w _ => w 0) (fun d _ => fun _ => d) ?_ ?_ ?_ (by simp) ?_
  · intro w hw
    exact (mem_filter.mp hw).2 0
  · intro d hd
    simp [words, hd]
  · intro w _
    funext i
    exact congrArg w (Subsingleton.elim (0 : Fin 1) i)
  · intro w _
    simp [val]

private lemma wordRev {b : ℕ} (A : Finset (Fin b)) (m : ℕ) (f : ℕ → ℂ) :
    (∑ w ∈ words A m, f (val w)) = ∑ w ∈ words A m, f (val (fun i => w i.rev)) := by
  have hrev (w : Fin m → Fin b) (hw : w ∈ words A m) :
      (fun i : Fin m => w i.rev) ∈ words A m :=
    mem_filter.mpr ⟨mem_univ _, fun i => (mem_filter.mp hw).2 _⟩
  symm
  exact sum_bij' (fun w _ i => w i.rev) (fun w _ i => w i.rev) hrev hrev
    (by simp) (by simp) (fun _ _ => rfl)

private lemma firstWord (b n : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (a0 : Fin b) (f : ℕ → ℂ) :
    let E := (Finset.range (b ^ (n+1))).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin n,
        ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A)
    (∑ i ∈ E, f i) = ∑ w ∈ words A n, f (a0.val + b * val w) := by
  intro E
  let e : (Fin (n+1) → Fin b) ≃ Fin (b^(n+1)) := finFunctionFinEquiv
  let c : (Fin n → Fin b) → Fin (n+1) → Fin b :=
    fun w => Fin.cons (α := fun _ => Fin b) a0 w
  have hc (w : Fin n → Fin b) : c w 0 = a0 := Fin.cons_zero _ _
  have hs (w : Fin n → Fin b) (i : Fin n) : c w i.succ = w i := Fin.cons_succ _ _ _
  have h0 (x : Fin (b^(n+1))) : (e.symm x 0).val = x.val % b := by
    change (x.val / b ^ (0 : Fin (n+1)).val) % b = x.val % b
    simp
  have hj (x : Fin (b^(n+1))) (i : Fin n) :
      e.symm x i.succ = ⟨(x.val / b^(i.val+1)) % b, Nat.mod_lt _ (by omega)⟩ := rfl
  have hE (x : Fin (b^(n+1))) : x.val ∈ E ↔
      e.symm x 0 = a0 ∧ (fun i : Fin n => e.symm x i.succ) ∈ words A n := by
    simp only [E, mem_filter, mem_range, x.isLt, true_and, words, mem_univ, ← h0,
      Fin.val_inj, hj]
  symm
  refine sum_bij (fun w _ => (e (c w)).val) ?_ ?_ ?_ ?_
  · intro w hw
    rw [hE, e.symm_apply_apply, hc]
    simpa only [hs, true_and]
  · intro w _ v _ hwv
    have he := e.injective (Fin.ext hwv)
    funext i
    rw [← hs w i, ← hs v i, he]
  · intro x hx
    let t : Fin (b^(n+1)) := ⟨x, mem_range.mp (mem_filter.mp hx).1⟩
    obtain ⟨ht, hw⟩ := (hE t).mp hx
    refine ⟨_, hw, ?_⟩
    have ht' : c (fun i : Fin n => e.symm t i.succ) = e.symm t := by
      funext i
      cases i using Fin.cases with
      | zero => exact (hc _).trans ht.symm
      | succ j => exact hs _ j
    rw [ht', e.apply_symm_apply]
  · intro w _
    change f _ = f (val (c w))
    congr 1
    unfold val
    rw [Fin.sum_univ_succ, mul_sum]
    simp only [hc, hs, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

lemma split (b k m r : ℕ) (hb : 3 ≤ b) (hk : 4 ≤ k) (he : k = m+1+r+(m+1))
    (A : Finset (Fin b)) (a0 : Fin b) (f : ℕ → ℂ) :
    let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1),
      ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A)
    (∑ i ∈ E, f i) = ∑ top ∈ A, ∑ mid ∈ words A r, ∑ x ∈ words A m, ∑ y ∈ words A m,
      f (pack a0 top mid x y) := by
  have he' : k = ((m+r)+m+1)+1 := by omega
  subst k
  rw [he']
  refine (firstWord b (m+r+m+1) hb A a0 f).trans ?_
  rw [wordBlocks A (m+r+m) 1 (fun t => f (a0.val + b*t)), sum_comm,
    wordSingle A (fun t => ∑ w ∈ words A (m+r+m), f (a0.val + b * (val w + b^(m+r+m)*t)))]
  apply sum_congr rfl
  intro top _
  let g := fun t => f (a0.val + b * (t + b^(m+r+m)*top.val))
  rw [wordBlocks A (m+r) m g, wordBlocks A m r
    (fun t => ∑ w ∈ words A m, g (t + b^(m+r)*val w)), sum_comm]
  apply sum_congr rfl
  intro mid _
  apply sum_congr rfl
  intro x _
  rw [wordRev A m (fun t => g (val x + b^m*val mid + b^(m+r)*t))]
  apply sum_congr rfl
  intro y _
  unfold g pack
  congr 1
  simp only [pow_add, pow_one]
  ring

end S6

namespace S6

private lemma phase_isUnit (z : ℤ) (b : ℕ) :
    IsUnit (z : ZMod b) ↔ z.natAbs.Coprime b := by
  cases z with
  | ofNat n => simpa using ZMod.isUnit_iff_coprime n b
  | negSucc n =>
    rw [Int.natAbs_negSucc, ← ZMod.isUnit_iff_coprime, Int.cast_negSucc]
    exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

private lemma phase_inv {z : ℤ} {b : ℕ} (h : z.natAbs.Coprime b) :
    ∃ u : ℤ, (z : ZMod b) * (u : ZMod b) = 1 := by
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((z : ZMod b)⁻¹)
  exact ⟨u, by rw [hu]; exact ZMod.mul_inv_of_unit _ ((phase_isUnit z b).mpr h)⟩

private lemma phase_conj (t : ℤ) (n : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) / (n : ℂ)))) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) / (n : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_intCast, map_natCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

variable {m b : ℕ}

private def phaseLeft (a0 : Fin b) (x : Fin m → Fin b) : Fin (m + 1) → Fin b :=
  Fin.cons a0 x

private def phaseRight (top : Fin b) (y : Fin m → Fin b) : Fin (m + 1) → Fin b :=
  Fin.snoc (fun i : Fin m => y i.rev) top

private lemma phase_left_val (a0 : Fin b) (x : Fin m → Fin b) :
    (∑ i, (((phaseLeft a0 x i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ))) =
      ((a0.val + b * val x : ℕ) : ℤ) := by
  rw [Fin.sum_univ_succ]
  simp only [phaseLeft, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
    pow_zero, Nat.cast_one, mul_one, val, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    Nat.cast_pow, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring

private lemma phase_right_val (top : Fin b) (y : Fin m → Fin b) :
    (∑ i, (((phaseRight top y i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ))) =
      ((val (fun i : Fin m => y i.rev) + b ^ m * top.val : ℕ) : ℤ) := by
  rw [Fin.sum_univ_castSucc]
  simp only [phaseRight, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    val, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  ring

private lemma phase_pre (a0 : Fin b) (x : Fin m → Fin b) (i : Fin m) :
    (fun j : Fin (i.val + 1) => (phaseLeft a0 x ⟨j.val, by omega⟩).val) =
      (fun j => (phaseLeft a0 (fun t : Fin i.val =>
        x ⟨t.val, Nat.lt_trans t.isLt i.isLt⟩) j).val) := by
  funext j
  refine Fin.cases ?_ (fun t => ?_) j
  · rfl
  · rfl

private lemma phase_rev (top : Fin b) (y : Fin m → Fin b) (i : Fin m) :
    phaseRight top y ⟨m + 1 - 2 - i.val, by omega⟩ = y i := by
  rw [show (⟨m + 1 - 2 - i.val, by omega⟩ : Fin (m+1)) = i.rev.castSucc by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_rev]
    omega]
  simp [phaseRight]

private lemma phase_succ (a0 : Fin b) (x : Fin m → Fin b) (i : Fin m) :
    phaseLeft a0 x ⟨i.val + 1, by omega⟩ = x i :=
  Fin.cons_succ (α := fun _ => Fin b) a0 x i

private lemma phase_last (top : Fin b) (y : Fin m → Fin b) :
    phaseRight top y ⟨m + 1 - 1, by omega⟩ = top :=
  Fin.snoc_last (α := fun _ => Fin b) top (fun i : Fin m => y i.rev)

lemma phase (b k m r : ℕ) (hb : 3 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1)
    (hr : k = m + 1 + r + (m + 1)) (h0 : ℤ) (a0 : Fin b)
    (ha : Nat.Coprime ((a0.val : ℤ) + h0).natAbs b)
    (χ : DirichletCharacter ℂ (b ^ k)) (hχ : DirichletCharacter.IsPrimitive χ)
    (top : Fin b) (mid : Fin r → Fin b) :
    ∃ (v : ℤ) (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
      (f g : (Fin m → Fin b) → ℂ),
      Nat.Coprime v.natAbs b ∧ (∀ i t z, ‖φ i t z‖ ≤ 1) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x y : Fin m → Fin b,
        starRingEnd ℂ (χ ((((pack a0 top mid x y : ℕ) : ℤ) + h0 : ℤ) : ZMod (b ^ k))) =
          kernel v φ f g x y := by
  obtain ⟨c, hc, hlin⟩ := Conjectures.Goldbach.VdpMidpointLinearization
    b k (by omega) (by omega) χ
  have ht : k - (m + 1) = m + 1 + r := by omega
  rw [hm, ht] at hlin
  let H := h0 + ((b ^ (m + 1) * val mid : ℕ) : ℤ)
  have hH : ((a0.val : ℤ) + H).natAbs.Coprime b := by
    rw [← phase_isUnit]
    have hmod : (((a0.val : ℤ) + H : ℤ) : ZMod b) =
        (((a0.val : ℤ) + h0 : ℤ) : ZMod b) := by
      dsimp only [H]
      push_cast
      rw [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero m)]
      ring
    rw [hmod, phase_isUnit]
    exact ha
  obtain ⟨v, hv⟩ := phase_inv hH
  have hvc : v.natAbs.Coprime b := by
    rw [← phase_isUnit]
    exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hv⟩
  obtain ⟨φ, ψ, hφ, hψ, hstep⟩ := Conjectures.Goldbach.VdpBAdicInverseDigitStep
    b (m + 1) (by omega) (by omega) c H a0.val a0.isLt hH v hv
  let L := fun x : Fin m → Fin b => H + ((a0.val + b * val x : ℕ) : ℤ)
  let Y := fun y : Fin m → Fin b =>
    ((val (fun i : Fin m => y i.rev) + b ^ m * top.val : ℕ) : ℤ)
  let Φ := fun (i : Fin m) (t : Fin i.val → Fin b) (z : Fin b) =>
    φ i (fun j => (phaseLeft a0 t j).val) z.val
  let F := fun x => starRingEnd ℂ (χ (L x : ZMod (b ^ k)))
  let G := fun _ : Fin m → Fin b => ψ top.val
  refine ⟨c * v * v, Φ, F, G, ?_,
    fun i t z => (hφ i (fun j => (phaseLeft a0 t j).val) z.val).le,
    ?_, fun _ => (hψ top.val).le, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    exact ((hc hχ).mul_left hvc).mul_left hvc
  · intro x
    dsimp only [F]
    rw [Complex.norm_conj]
    exact χ.norm_le_one _
  intro x y
  have hL : (L x).natAbs.Coprime (b ^ (m + 1)) := by
    apply Nat.Coprime.pow_right
    rw [← phase_isUnit]
    have hmod : (L x : ZMod b) = (((a0.val : ℤ) + H : ℤ) : ZMod b) := by
      dsimp only [L]
      push_cast
      rw [ZMod.natCast_self]
      ring
    rw [hmod, phase_isUnit]
    exact hH
  obtain ⟨u, hu⟩ := phase_inv hL
  have he := hstep (fun j => (phaseLeft a0 x j).val) (fun j => (phaseRight top y j).val)
    rfl (fun j => (phaseLeft a0 x j).isLt) (fun j => (phaseRight top y j).isLt)
  rw [phase_left_val, phase_right_val] at he
  have hpack : ((pack a0 top mid x y : ℕ) : ℤ) + h0 =
      L x + ((b ^ (m + 1 + r) : ℕ) : ℤ) * Y y := by
    dsimp only [pack, L, H, Y]
    push_cast
    ring
  rw [hpack, hlin (L x) u (Y y) hu, map_mul, phase_conj, he u hu, phase_last, ← mul_assoc]
  simp only [kernel, phase_rev, phase_succ, phase_pre]
  rfl

end S6

namespace S6

open Finset
noncomputable section

lemma words_card {b : ℕ} (A : Finset (Fin b)) (m : ℕ) :
    (words A m).card = A.card ^ m := by
  have he : words A m = Fintype.piFinset (fun _ : Fin m => A) := by
    ext x
    simp [words, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const]

private def phaseMaster (b : ℕ) (s : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) / (b : ℂ)))

private lemma phaseMaster_mod (b : ℕ) (hb : 3 ≤ b) (s : ℤ) :
    phaseMaster b s = phaseMaster b (s % (b:ℤ)) := by
  have h0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (((s % (b:ℤ)) : ℤ) : ℂ) + (b : ℂ) * (((s / (b:ℤ)) : ℤ) : ℂ) = (s:ℂ) := by
    exact_mod_cast Int.emod_add_mul_ediv s b
  unfold phaseMaster
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨s / (b:ℤ), ?_⟩
  rw [← he]
  field_simp

private lemma phaseMaster_ne (b : ℕ) (hb : 3 ≤ b) (s : ℤ)
    (hs : s ∈ Ioo 0 (b:ℤ)) : phaseMaster b s ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have h0 : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hq : (s:ℂ) / (b:ℂ) = n := mul_left_cancel₀ hπ (hn.trans (mul_comm _ _))
  have hd : (b:ℤ) ∣ s := by
    refine ⟨n, ?_⟩
    exact_mod_cast ((div_eq_iff h0).mp hq).trans (mul_comm _ _)
  have hs' := mem_Ioo.mp hs
  exact hs'.1.ne' (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (Int.natAbs_lt_natAbs_of_nonneg_of_lt hs'.1.le hs'.2))

private lemma uniformMaster (b : ℕ) (hb : 3 ≤ b) (L : ℝ) (hL : 0 < L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ s : ℤ, s.natAbs.Coprime b →
      1 - L * ‖(1:ℂ) - phaseMaster b s‖^2 ≤ ρ^2 := by
  let F := fun s : ℤ => L * ‖(1:ℂ) - phaseMaster b s‖^2
  have hne : (Ioo 0 (b:ℤ)).Nonempty := ⟨1, mem_Ioo.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨s₀, hs₀, hmin⟩ := exists_min_image _ F hne
  have hpos : 0 < F s₀ := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (phaseMaster_ne b hb s₀ hs₀).symm)))
  let R := max (1/2 : ℝ) (1 - F s₀)
  have hr : 0 < R := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)
  refine ⟨Real.sqrt R, Real.sqrt_pos.2 hr, (Real.sqrt_lt' zero_lt_one).2 ?_, ?_⟩
  · rw [one_pow]
    exact max_lt (by norm_num) (by linarith only [hpos])
  · intro s hs
    have hn : s % (b:ℤ) ≠ 0 := by
      intro he
      have := hs.symm.eq_one_of_dvd (Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero he))
      omega
    have hm : s % (b:ℤ) ∈ Ioo 0 (b:ℤ) := by
      have := Int.emod_nonneg s (show (b:ℤ) ≠ 0 by omega)
      exact mem_Ioo.mpr ⟨by omega, Int.emod_lt_of_pos _ (by omega)⟩
    rw [Real.sq_sqrt hr.le, phaseMaster_mod b hb s]
    exact (sub_le_sub_left (hmin _ hm) 1).trans (le_max_right _ _)

private def massMaster {b : ℕ} (A : Finset (Fin b)) (d : Fin b) : ℝ :=
  if d ∈ A then (A.card : ℝ)⁻¹ else 0

private lemma massMaster_sum {b : ℕ} (A : Finset (Fin b)) (ha : A.Nonempty) :
    ∑ d, massMaster A d = 1 := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  simp only [massMaster, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_inv_cancel₀ hp.ne']

private lemma massMaster_word {b m : ℕ} (A : Finset (Fin b)) (x : Fin m → Fin b) :
    (∏ i, massMaster A (x i)) =
      if x ∈ words A m then ((words A m).card : ℝ)⁻¹ else 0 := by
  by_cases hx : x ∈ words A m
  · have he := (mem_filter.mp hx).2
    rw [ite_eq_left hx, words_card]
    simp [massMaster, he]
  · rw [ite_eq_right hx]
    simp only [words, mem_filter, mem_univ, true_and, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma stripMaster {b m : ℕ} (A : Finset (Fin b)) (ha : A.Nonempty)
    (F : (Fin m → Fin b) → (Fin m → Fin b) → ℂ) :
    (∑ x ∈ words A m, ∑ y ∈ words A m, F x y) =
      ((words A m).card : ℂ)^2 *
      ∑ x, ∑ y, (((∏ i, massMaster A (x i) * massMaster A (y i)) : ℝ) : ℂ) * F x y := by
  have hw : ((words A m).card : ℂ) ≠ 0 := by
    rw [words_card]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (card_pos.mpr ha).ne')
  have he : words A m = univ.filter (fun x => x ∈ words A m) := by
    ext x; simp
  conv_lhs =>
    rw [he, sum_filter]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ words A m
  · rw [ite_eq_left hx, sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, massMaster_word, massMaster_word, ite_eq_left hx]
    by_cases hy : y ∈ words A m
    · rw [ite_eq_left hy, ite_eq_left hy]
      push_cast
      field_simp
    · simp [hy]
  · simp [prod_mul_distrib, massMaster_word, hx]

lemma master (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b)
    (h1 : d1 ∈ A) (h2 : d2 ∈ A) (hd : Nat.Coprime ((d1.val:ℤ)-d2.val).natAbs b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (m : ℕ) (v : ℤ), Nat.Coprime v.natAbs b →
      ∀ (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
        (f g : (Fin m → Fin b) → ℂ),
      (∀ i t z, ‖φ i t z‖ ≤ 1) → (∀ x, ‖f x‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
      ‖∑ x ∈ words A m, ∑ y ∈ words A m, kernel v φ f g x y‖ ≤
        ρ ^ m * ((words A m).card : ℝ)^2 := by
  have ha : A.Nonempty := ⟨d1, h1⟩
  have hn := card_pos.mpr ha
  have hp : ∀ d, 0 ≤ massMaster A d := by
    intro d
    unfold massMaster
    split <;> positivity
  have hm := massMaster_sum A ha
  let L := massMaster A d1 * massMaster A d2 * massMaster A d1 * massMaster A d2
  have hL : 0 < L := by
    simp only [L, massMaster, ite_eq_left h1, ite_eq_left h2]
    positivity
  obtain ⟨ρ, hρ, hρ', hu⟩ := uniformMaster b hb L hL
  refine ⟨ρ, hρ, hρ', ?_⟩
  intro m v hv φ f g hφ hf hg
  let s := v * ((d1.val : ℤ) - d2.val) * ((d1.val : ℤ) - d2.val)
  have hs : s.natAbs.Coprime b := by
    unfold s
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact (hv.mul_left hd).mul_left hd
  have hstep := (Conjectures.Goldbach.VdpPairingStepContraction b (by omega)
    (massMaster A) (massMaster A) v hp hp hm hm).2 d1 d2 d1 d2
  have hfull := Conjectures.Goldbach.VdpDigitPairingMaster b m (by omega)
    (fun _ => massMaster A) (fun _ => massMaster A) (fun _ => ρ) v
    (fun _ => hp) (fun _ => hp) (fun _ => hm) (fun _ => hm) (fun _ => hρ.le)
    (fun _ x => (hstep x).trans
      (mul_le_mul_of_nonneg_right (hu s hs) (sum_nonneg fun _ _ => sq_nonneg _)))
    φ f g hφ hf hg
  rw [stripMaster A ha (kernel v φ f g), norm_mul, norm_pow, Complex.norm_natCast, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [kernel, mul_assoc, prod_const, card_univ, Fintype.card_fin] using hfull

end
end S6

namespace S6

lemma phaseTwist (b k m r : ℕ) (hb : 3 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1)
    (hr : k = m + 1 + r + (m + 1)) (h0 : ℤ) (a0 : Fin b)
    (ha : Nat.Coprime ((a0.val : ℤ) + h0).natAbs b)
    (χ : DirichletCharacter ℂ (b ^ k)) (hχ : DirichletCharacter.IsPrimitive χ)
    (top : Fin b) (mid : Fin r → Fin b) (α : ℝ) :
    ∃ (v : ℤ) (φ : ∀ i : Fin m, (Fin i.val → Fin b) → Fin b → ℂ)
      (f g : (Fin m → Fin b) → ℂ),
      Nat.Coprime v.natAbs b ∧ (∀ i t z, ‖φ i t z‖ ≤ 1) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x y : Fin m → Fin b,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * ((pack a0 top mid x y : ℕ) : ℂ))) *
          starRingEnd ℂ (χ ((((pack a0 top mid x y : ℕ) : ℤ) + h0 : ℤ) : ZMod (b ^ k))) =
          kernel v φ f g x y := by
  obtain ⟨v, φ, f, g, hv, hφ, hf, hg, he⟩ :=
    phase b k m r hb hk hm hr h0 a0 ha χ hχ top mid
  let D := fun n : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (n : ℂ)))
  have hd (n : ℕ) : ‖D n‖ = 1 := by
    simp [D, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hadd (s t : ℕ) : D (s+t) = D s * D t := by
    unfold D
    rw [Nat.cast_add, mul_add, mul_add, Complex.exp_add]
  let L := fun x : Fin m → Fin b => a0.val + b * val x + b^(m+1) * val mid
  let R := fun y : Fin m → Fin b =>
    b^(m+1+r) * (val (fun i : Fin m => y i.rev) + b^m * top.val)
  refine ⟨v, φ, fun x => D (L x) * f x, fun y => D (R y) * g y, hv, hφ, ?_, ?_, ?_⟩
  · intro x
    rw [norm_mul, hd, one_mul]
    exact hf x
  · intro y
    rw [norm_mul, hd, one_mul]
    exact hg y
  · intro x y
    rw [he]
    change D (L x + R y) * kernel v φ f g x y = _
    rw [hadd]
    simp only [kernel]
    rw [← mul_assoc, mul_mul_mul_comm (D (L x)) (D (R y)) (f x) (g y)]

end S6

namespace S6

private lemma hybrid_char {q : ℕ} [NeZero q] (j : ZMod q) (x : ℕ) :
    ZMod.stdAddChar (j * (x : ZMod q)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((((j.val : ℝ) / q : ℝ) : ℂ) * (x : ℂ))) := by
  have h := ZMod.stdAddChar_coe (N := q) ((j.val : ℤ) * x)
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
  rw [h]
  congr 1
  push_cast
  ring

lemma hybrid (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q)
    (hp : DirichletCharacter.IsPrimitive ψ) (E : Finset ℕ) (H : ℕ → ℂ) (B : ℝ)
    (h : ∀ α : ℝ, ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((α : ℂ) * (x : ℂ))) * H x‖ ≤ B) :
    ‖∑ x ∈ E, ψ (x : ZMod q) * H x‖ ≤ Real.sqrt (q : ℝ) * B := by
  have : NeZero q := ⟨by omega⟩
  let τ := gaussSum ψ⁻¹ ZMod.stdAddChar
  let e (j : ZMod q) (x : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((((j.val : ℝ) / q : ℝ) : ℂ) * (x : ℂ)))
  have hτ : ‖τ‖ = Real.sqrt (q : ℝ) :=
    DirichletCharacter.norm_gaussSum_stdAddChar hp.inv
  have hψ (x : ℕ) : τ * ψ (x : ZMod q) = ∑ j : ZMod q, ψ⁻¹ j * e j x := by
    have hft := hp.inv.fourierTransform_eq_inv_mul_gaussSum (-(x : ZMod q))
    rw [inv_inv, neg_neg, ZMod.dft_apply] at hft
    rw [mul_comm, ← hft]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg, neg_neg, smul_eq_mul, hybrid_char, mul_comm]
  have he : τ * (∑ x ∈ E, ψ (x : ZMod q) * H x) =
      ∑ j : ZMod q, ψ⁻¹ j * ∑ x ∈ E, e j x * H x := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, hψ, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_comm
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos_of_pos hq')).mp
  calc
    _ = ‖∑ j : ZMod q, ψ⁻¹ j * ∑ x ∈ E, e j x * H x‖ := by
      rw [← he, norm_mul, hτ]
    _ ≤ ∑ _j : ZMod q, B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ⁻¹.norm_le_one j)).trans
        (h ((j.val : ℝ) / q))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
        ← sq, Real.sq_sqrt hq'.le]

end S6

theorem Conjectures.Goldbach.Vdp2ArchimedeanHybridCor : (∀ (b : ℕ) (hb : 3 ≤ b) (A : Finset (Fin b)) (d1 d2 : Fin b), d1 ∈ A → d2 ∈ A → Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ j : Fin (k - 1), ⟨(x / b ^ (j.1 + 1)) % b, Nat.mod_lt _ (by omega)⟩ ∈ A); (∀ (α : ℝ), ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (x : ℂ))) * starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧ (∀ (q : ℕ) (hq : 1 ≤ q) (ψ : DirichletCharacter ℂ q), DirichletCharacter.IsPrimitive ψ → ‖∑ x ∈ E, ψ (x : ZMod q) * starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * Real.sqrt (q : ℝ) * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ))) := by
  classical
  intro b hb A d1 d2 h1 h2 hd
  obtain ⟨ρ, hρ, hρ', hmaster⟩ := S6.master b hb A d1 d2 h1 h2 hd
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlog := Real.log_pos hb'
  have hrlog := Real.log_neg hρ hρ'
  let η := -Real.log ρ / (5 * Real.log b)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  refine ⟨1,η,one_pos,hη,?_⟩
  intro k hk h0 a0 ha χ hχ E
  let m := k / 2 - 1
  let r := k % 2
  have hm : k/2 = m + 1 := by unfold m; omega
  have hr : k = m+1+r+(m+1) := by unfold r; omega
  have hpow : ρ ^ m ≤ ((b ^ k : ℕ):ℝ) ^ (-η) := by
    rw [Nat.cast_pow, ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow (by positivity), Real.log_pow]
    have hm' : (k:ℝ) ≤ 5 * m := by exact_mod_cast (show k ≤ 5*m by omega)
    have hh : -η * ((k:ℝ) * Real.log b) = Real.log ρ * k / 5 := by
      unfold η
      field_simp
    rw [hh]
    nlinarith [mul_le_mul_of_nonpos_left hm' hrlog.le]
  let G := fun x : ℕ => starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))
  have twist (α : ℝ) :
      ‖∑ x ∈ E, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (x : ℂ))) * G x‖ ≤
        1 * ((b^k:ℕ):ℝ)^(-η) * (E.card:ℝ) := by
    let H := fun x : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) * (x : ℂ))) * starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))
    have hp (top : Fin b) (mid : Fin r → Fin b) :
        ‖∑ x ∈ S6.words A m, ∑ y ∈ S6.words A m, H (S6.pack a0 top mid x y)‖ ≤
          ρ^m * ((S6.words A m).card : ℝ)^2 := by
      obtain ⟨v,φ,f,g,hv,hφ,hf,hg,hker⟩ := S6.phaseTwist b k m r hb hk hm hr h0 a0 ha χ hχ top mid α
      dsimp only [H]
      simp only [hker]
      exact hmaster m v hv φ f g hφ hf hg
    have hE : (E.card:ℝ) = A.card * ((S6.words A r).card:ℝ) * ((S6.words A m).card:ℝ)^2 := by
      have hcount := S6.split b k m r hb hk hr A a0 (fun _ => 1)
      change (∑ _ ∈ E, (1:ℂ)) = _ at hcount
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcount
      apply Complex.ofReal_inj.mp
      push_cast
      rw [hcount]
      ring
    change ‖∑ x ∈ E, H x‖ ≤ _
    rw [show (∑ x ∈ E, H x) = _ from S6.split b k m r hb hk hr A a0 H]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun top _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun mid _ => hp top mid))) ?_
    rw [one_mul, hE]
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ = ρ ^ m * ((A.card:ℝ) * ((S6.words A r).card:ℝ) * ((S6.words A m).card:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
  
  refine ⟨twist, ?_⟩
  intro q hq ψ hψ
  refine (S6.hybrid q hq ψ hψ E G _ twist).trans_eq ?_
  ring
