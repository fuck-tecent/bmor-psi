import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFiber
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase

/- TriSquareExpand -/
section

/-! Expansion of the second dispersion square as a sum of frequency pairs. -/
open Finset
namespace Tri.Sq
noncomputable section

variable {x D Q U E p t j : ℕ} {I : Finset (ℕ × ℤ)}

def slices (I : Finset (ℕ × ℤ)) (H : Finset ℤ) (s : ℕ) : Finset ℤ :=
  H.filter fun h => (s,h) ∈ I

def folded (x Q U E p t j : ℕ) (a : ℕ → ℤ → ℂ) (s s' : ℕ) (h h' : ℤ) : ℂ :=
  ∑ v ∈ (vs U p t j).filter (fun v => (s*s').Coprime (p*v)),
    a s h * star (a s' h') * (Wc ((p:ℝ)*v/U) * entry x Q E p t j v s s' h h')

private theorem group (hI : ValidI x D Q U t I) (f : ℕ → ℤ → ℂ) :
    (∑ z ∈ I, f z.1 z.2) = ∑ s ∈ (sset x D).erase t,
      ∑ h ∈ slices I (modes x D Q U) s, f s h := by
  refine sum_finset_product' _ _ _ fun z => ?_
  rw [slices, mem_filter, Prod.mk.eta]
  exact ⟨fun hz => ⟨(mem_product.mp (hI hz)).1,(mem_product.mp (hI hz)).2,hz⟩,
    fun hz => hz.2.2⟩

private theorem norm_square (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]

private theorem ungrouped (a : ℕ → ℤ → ℂ) :
    (square x Q U E p t j I a : ℂ) =
    ∑ z ∈ I, ∑ y ∈ I, folded x Q U E p t j a z.1 y.1 z.2 y.2 := by
  unfold square arr
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, norm_square, star_sum, sum_mul_sum]
  simp only [mul_sum]
  have swap {α β γ : Type} (A : Finset α) (R : Finset β) (S : Finset γ)
      (f : α → β → γ → ℂ) :
      (∑ a ∈ A, ∑ b ∈ R, ∑ c ∈ S, f a b c) = ∑ c ∈ S, ∑ a ∈ A, ∑ b ∈ R, f a b c := by
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun a _ => sum_comm
  rw [swap]
  refine sum_congr rfl fun z _ => ?_
  rw [swap]
  refine sum_congr rfl fun y _ => ?_
  unfold folded
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  simp only [Nat.coprime_mul_iff_left]
  by_cases hz : z.1.Coprime (p*v)
  · by_cases hy : y.1.Coprime (p*v)
    · simp only [ite_eq_left hz, ite_eq_left hy, ite_eq_left (And.intro hz hy), entry, mul_sum, star_mul, Wc]
      exact sum_congr rfl fun q _ => by ring
    · simp [hy]
  · simp [hz]

theorem expand (hI : ValidI x D Q U t I) (a : ℕ → ℤ → ℂ) :
    (square x Q U E p t j I a : ℂ) =
    ∑ s ∈ (sset x D).erase t, ∑ s' ∈ (sset x D).erase t,
      ∑ z ∈ slices I (modes x D Q U) s ×ˢ slices I (modes x D Q U) s',
        folded x Q U E p t j a s s' z.1 z.2 := by
  rw [ungrouped, group hI (fun s h => ∑ y ∈ I, folded x Q U E p t j a s y.1 h y.2)]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [sum_product]
  rw [sum_comm (s := (sset x D).erase t)]
  exact sum_congr rfl fun h _ => group hI (fun s' h' => folded x Q U E p t j a s s' h h')

end
end Tri.Sq

end

/- TriSquareDiag -/
section

/-! A signed mode has magnitude smaller than either prime.
The remaining terms with zero determinant fit inside the saving. -/
open Finset
namespace Tri.Sq
noncomputable section
variable {x D Q U E p t j s s' : ℕ} {I : Finset (ℕ × ℤ)}

private theorem length_room (h : Scale x D Q U) (hl : 32 ≤ L x) :
    L x * B x D Q U < D ∧ 16 * ((modes x D Q U).card : ℝ) * L x ^ 390 ≤ D := by
  have h1 : (1:ℝ) ≤ L x := by linarith
  have hl0 : 0 < L x := by linarith
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by have := h.hx; omega)
  have hcap : L x ^ 392 * B x D Q U ≤ D := by
    refine (mul_le_mul_of_nonneg_left h.b_upper (by positivity : 0 ≤ L x ^ 392)).trans ?_
    rw [l_pow, ← Real.rpow_add h.x_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans h.dlo
  have hbase : 32 * (L x * B x D Q U) * L x ^ 390 ≤ D := by
    refine le_trans ?_ hcap
    calc
      _ ≤ L x * (L x * B x D Q U) * L x ^ 390 := by
        have := h.b_pos
        gcongr
      _ = _ := by ring
  have hcard : ((modes x D Q U).card : ℝ) ≤ 2*(L x * B x D Q U) := by
    have hc : (modes x D Q U).card ≤ 2 * ⌊L x * B x D Q U⌋₊ := by
      unfold modes Slope.freq
      rw [card_erase_of_mem (by simp), Int.card_Icc]
      omega
    have hh := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hl0 h.b_pos).le)
      (by norm_num))
  constructor
  · have hpos := mul_pos hl0 h.b_pos
    exact lt_of_lt_of_le (show L x * B x D Q U < 32*(L x * B x D Q U) by linarith)
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)).trans hbase)
  · calc
      _ ≤ 16 * (2*(L x * B x D Q U)) * L x ^ 390 := by gcongr
      _ = 32 * (L x * B x D Q U) * L x ^ 390 := by ring
      _ ≤ D := hbase

theorem forced (h : Scale x D Q U) (hl : 32 ≤ L x)
    (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    {z : ℤ × ℤ} (hz : z.1 ∈ modes x D Q U)
    (he : z.1 * s' - z.2 * s = 0) : s = s' ∧ z.1 = z.2 := by
  obtain ⟨hsize,hpr,_⟩ := mem_filter.mp (mem_erase.mp hs).2
  have hp' := (mem_filter.mp (mem_erase.mp hs').2).2.1
  have hlow := (mem_Ico.mp hsize).1
  obtain ⟨hnz,hz'⟩ := mem_erase.mp hz
  have hh : ⌊L x * B x D Q U⌋₊ < D := by
    apply (Nat.floor_lt (mul_pos (by linarith : 0 < L x) h.b_pos).le).mpr
    exact (length_room h hl).1
  have hlt : z.1.natAbs < s := by
    have hh' := mem_Icc.mp hz'
    omega
  have hdiv : s ∣ z.1.natAbs * s' := by
    have hdz : (s:ℤ) ∣ z.1 * s' :=
      ⟨z.2, (sub_eq_zero.mp he).trans (mul_comm _ _)⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdz
  have hne : ¬ s ∣ z.1.natAbs :=
    fun h₀ => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h₀)
  have heq : s' = s := (hp'.dvd_iff_eq hpr.ne_one).mp ((hpr.dvd_mul.mp hdiv).resolve_left hne)
  subst s'
  exact ⟨rfl,mul_right_cancel₀ (show (s:ℤ) ≠ 0 by exact_mod_cast hpr.ne_zero)
    (sub_eq_zero.mp he)⟩

private theorem osc_le (A q s t p v j : ℕ) (h : ℤ) : ‖osc A q s t p v j h‖ ≤ 1 := by
  unfold osc phaseP
  split_ifs with _ hv hp
  · let : NeZero (v*t) := ⟨hv.ne'⟩
    let : NeZero p := ⟨hp.ne'⟩
    rw [norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul]
  all_goals simp

private theorem entry_le (x Q E p t j v s s' : ℕ) (h h' : ℤ) :
    ‖entry x Q E p t j v s s' h h'‖ ≤ 4 * ((E:ℝ)*Q) := by
  unfold entry
  refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro q _
    rw [norm_mul,norm_mul,norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (osc_le ..)
    exact (mul_le_of_le_one_left (norm_nonneg _) (Wc_norm_le _)).trans (osc_le ..)
  · simp only [sum_const, wide, Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
    exact Nat.floor_le (by positivity)

private theorem folded_le {a : ℕ → ℤ → ℂ} {h h' : ℤ}
    (h1 : ‖a s h‖ ≤ 1) (h2 : ‖a s' h'‖ ≤ 1) :
    ‖folded x Q U E p t j a s s' h h'‖ ≤ 16 * E * (U:ℝ) * Q := by
  have hc : (((vs U p t j).filter (fun v => (s*s').Coprime (p*v))).card:ℝ) ≤ 4*(U:ℝ) := by
    have hc := (card_filter_le (vs U p t j) (fun v => (s*s').Coprime (p*v))).trans
      (show (vs U p t j).card ≤ (Icc 1 (4*U)).card from card_filter_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  unfold folded
  refine (norm_sum_le_of_le _ (n := fun _ => 4 * ((E:ℝ)*Q)) ?_).trans ?_
  · intro v _
    rw [norm_mul, norm_mul, norm_star, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left
      (norm_nonneg _) h1).trans h2)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (Wc_norm_le _)).trans (entry_le ..)
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4 * ((E:ℝ)*Q))).trans_eq
      (by ring)

theorem diag_le (h : Cluster x D Q U E p t j) (hl : 32 ≤ L x)
    (hs : s ∈ (sset x D).erase t) (hs' : s' ∈ (sset x D).erase t)
    {a : ℕ → ℤ → ℂ} (ha : ∀ z ∈ I, ‖a z.1 z.2‖ ≤ 1)
    {A : Finset (ℤ × ℤ)} (hA : ∀ z ∈ A,
      (z.1 ∈ slices I (modes x D Q U) s ∧ z.2 ∈ slices I (modes x D Q U) s') ∧
      z.1 * s' - z.2 * s = 0) :
    ‖∑ z ∈ A, folded x Q U E p t j a s s' z.1 z.2‖ ≤
      (if s = s' then (D:ℝ) else 1) * p * E * U * Q / (L x)^390 := by
  have hforce : ∀ z ∈ A, s = s' ∧ z.1 = z.2 := fun z hz =>
    forced h.toScale hl hs hs' (mem_filter.mp (hA z hz).1.1).1 (hA z hz).2
  by_cases hss : s = s'
  · rw [ite_eq_left hss]
    have hcard : A.card ≤ (modes x D Q U).card := by
      refine card_le_card_of_injOn Prod.fst (fun z hz => (mem_filter.mp (hA z hz).1.1).1) ?_
      exact fun z hz w hw heq => Prod.ext heq
        ((hforce z hz).2.symm.trans (heq.trans (hforce w hw).2))
    refine (norm_sum_le_of_le _ (n := fun _ => 16 * E * (U:ℝ) * Q) ?_).trans ?_
    · intro z hz
      exact folded_le (ha _ (mem_filter.mp (hA z hz).1.1).2)
        (ha _ (mem_filter.mp (hA z hz).1.2).2)
    rw [sum_const,nsmul_eq_mul]
    have hl0 : 0 < L x := by linarith
    have hl' : 16*(A.card:ℝ)*L x^390 ≤ D := by
      refine le_trans ?_ (length_room h.toScale hl).2
      gcongr
    have hd : (D:ℝ) ≤ (D:ℝ)*p :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast h.hp)
    apply (le_div_iff₀ (by positivity : 0 < L x ^ 390)).mpr
    calc
      _ = (16*(A.card:ℝ)*L x^390)*E*U*Q := by ring
      _ ≤ _ := by have := hl'.trans hd; gcongr
  · have hem : A = ∅ := eq_empty_of_forall_notMem fun z hz => hss (hforce z hz).1
    rw [hem, sum_empty, norm_zero, ite_eq_right hss]
    have : 0 < L x := by linarith
    positivity

end
end Tri.Sq

end
