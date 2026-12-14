import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridPeriod

/-!
# Counting simultaneous congruence conditions inside an integer box

Place disjoint copies of the complete period inside the box. Apply the
resulting lower bound also to the complementary condition. This counts
the boundary only once and avoids making any assumption on the predicate.
-/

noncomputable section
namespace PreGcd
open Finset Real
open scoped Classical

variable {k q : ℕ}

private lemma grid_card_real (B : Fin k → ℕ) :
    ((grid B).card : ℝ) = ∏ i, (B i : ℝ) := by
  simp [grid, Fintype.card_piFinset, Nat.card_Icc]

private def shifted (q : ℕ) (x j : Fin k → ℕ) (i : Fin k) : ℕ :=
  x i + q * (j i - 1)

private lemma grid_lower_bound (B : Fin k → ℕ) (hq : 0 < q)
    (P : (Fin k → ℕ) → Prop) [DecidablePred P] (hP : ∀ x j, P x → P (shifted q x j)) :
    (((grid (fun _ : Fin k => q)).filter P).card : ℝ) *
      (∏ i, ((B i / q : ℕ) : ℝ)) ≤ ((grid B).filter P).card := by
  rw [← grid_card_real (fun i => B i / q), ← Nat.cast_mul, ← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z => shifted q z.1 z.2) ?_ ?_
  · intro z hz
    obtain ⟨hx,hj⟩ := mem_product.mp hz
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hP _ _ hpx⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    obtain ⟨h3,h4⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hj i)
    refine mem_Icc.mpr ⟨h1.trans (Nat.le_add_right ..), ?_⟩
    calc
      shifted q z.1 z.2 i ≤ q + q * (z.2 i - 1) := Nat.add_le_add_right h2 _
      _ = q * z.2 i := by
        rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h3]
      _ ≤ q * (B i / q) := Nat.mul_le_mul_left _ h4
      _ ≤ B i := Nat.mul_div_le _ _
  · have hj (z : (Fin k → ℕ) × (Fin k → ℕ))
        (hz : z ∈ ((grid (fun _ : Fin k => q)).filter P) ×ˢ grid (fun i => B i / q))
        (i : Fin k) : (shifted q z.1 z.2 i - 1) / q + 1 = z.2 i := by
      obtain ⟨hx,hj⟩ := mem_product.mp hz
      obtain ⟨h1,h2⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
      change z.1 i ≤ q at h2
      have h3 := (mem_Icc.mp (Fintype.mem_piFinset.mp hj i)).1
      rw [show shifted q z.1 z.2 i - 1 = (z.1 i - 1) + q * (z.2 i - 1) by
        unfold shifted
        omega, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega),
        zero_add, Nat.sub_add_cancel h3]
    intro z hz w hw h
    change shifted q z.1 z.2 = shifted q w.1 w.2 at h
    have eq₂ : z.2 = w.2 := funext fun i => by
      rw [← hj z hz i, ← hj w hw i, h]
    refine Prod.ext (funext fun i => ?_) eq₂
    have eq := congrFun h i
    change z.1 i + q * (z.2 i - 1) = w.1 i + q * (w.2 i - 1) at eq
    rw [eq₂] at eq
    exact Nat.add_right_cancel eq

private lemma relative_floor {R b : ℕ} (hR : 2 ≤ R) (hb : R ^ 24 ≤ b)
    (hq : 0 < q) (hqR : q ≤ R ^ 2) :
    (1 - 1 / (R : ℝ)^20) * (b:ℝ) ≤ (q:ℝ) * ((b / q : ℕ):ℝ) := by
  have h1 : 1 ≤ R := by omega
  have h2 : 0 < (R:ℝ) := by positivity
  have hd : q * R ^ 20 ≤ b := calc
    q * R ^ 20 ≤ R ^ 2 * R ^ 20 := Nat.mul_le_mul_right _ hqR
    _ = R ^ 22 := (pow_add R 2 20).symm
    _ ≤ R ^ 24 := Nat.pow_le_pow_right h1 (by decide)
    _ ≤ b := hb
  have h3 : (q:ℝ) ≤ 1 / (R:ℝ)^20 * b := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact_mod_cast hd
  have h4 : b ≤ q + q * (b / q) := by
    have ht := Nat.mod_lt b hq
    have he := Nat.mod_add_div b q
    omega
  have h5 : (b:ℝ) ≤ q + (q:ℝ) * ((b / q : ℕ):ℝ) := by exact_mod_cast h4
  linarith

private lemma grid_volume_gap {R : ℕ} (hk : k ≤ 3) (B : Fin k → ℕ)
    (hR : 2 ≤ R) (hB : ∀ i, R ^ 24 ≤ B i)
    (hq : 0 < q) (hqR : q ≤ R ^ 2) :
    (∏ i, (B i:ℝ)) - (q:ℝ)^k * ∏ i, ((B i / q : ℕ):ℝ) ≤
      100 * (∏ i, (B i:ℝ)) / (R:ℝ)^20 := by
  let e := 1 / (R:ℝ)^20
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have he : e ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h1) |>.trans_eq one_div_one
  have he' : 0 ≤ e := by unfold e; positivity
  have hp : (∏ i, (1-e)*(B i:ℝ)) ≤ ∏ i, (q:ℝ) * ((B i / q : ℕ):ℝ) := by
    apply Finset.prod_le_prod₀
    · exact fun i _ => mul_nonneg (sub_nonneg.mpr he) (by positivity)
    · exact fun i _ => relative_floor hR (hB i) hq hqR
  simp only [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hp
  have hi : 1 - 100*e ≤ (1-e)^k := calc
    _ ≤ 1 + (k:ℝ)*(-e) := by
      have hkc : (k:ℝ) ≤ 100 := by exact_mod_cast hk.trans (show 3 ≤ 100 by decide)
      nlinarith
    _ ≤ (1 + -e)^k := one_add_mul_le_pow (by linarith) k
    _ = (1-e)^k := by rw [sub_eq_add_neg]
  have hx := (mul_le_mul_of_nonneg_right hi
    (show 0 ≤ ∏ i, (B i:ℝ) by positivity)).trans hp
  rw [div_eq_mul_one_div]
  change _ ≤ 100 * (∏ i, (B i:ℝ)) * e
  linarith

private lemma density_gap {V Q L a b U W δ : ℝ}
    (hW : 0 < W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : a + b = W) (hδ : a = W*δ)
    (hlo : a*U ≤ L) (hhi : b*U ≤ V-L) (hQ : Q = W*U) :
    |L - V*δ| ≤ V-Q := by
  have hδ₀ : 0 ≤ δ := nonneg_of_mul_nonneg_right (hδ ▸ ha) hW
  have hδ₁ : δ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hW
    linarith
  have hq : Q ≤ V := by
    rw [hQ, ← hv, add_mul]
    linarith
  have hmin : Q * δ ≤ L := by
    rw [hQ, mul_right_comm, ← hδ]
    exact hlo
  have hmax : Q * (1-δ) ≤ V-L := by
    rw [hQ, mul_right_comm, mul_one_sub, ← hδ, show W - a = b by linarith]
    exact hhi
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hδ₁)]
  · linarith [mul_le_mul_of_nonneg_right hq hδ₀]

private lemma grid_error (B : Fin k → ℕ) (hq : 0 < q)
    (P : (Fin k → ℕ) → Prop) [DecidablePred P] (hP : ∀ x j, P (shifted q x j) ↔ P x) {δ : ℝ}
    (hs : (((grid (fun _ : Fin k => q)).filter P).card : ℝ) = (q:ℝ)^k * δ) :
    |(((grid B).filter P).card : ℝ) - (∏ i, (B i : ℝ)) * δ| ≤
    (∏ i, (B i:ℝ)) - (q:ℝ)^k * ∏ i, ((B i / q : ℕ):ℝ) := by
  have ht (A : Fin k → ℕ) : (((grid A).filter P).card : ℝ) +
      (((grid A).filter fun x => ¬ P x).card : ℝ) = ∏ i, (A i : ℝ) := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, grid_card_real]
  have hv := ht (fun _ => q)
  simp only [prod_const, card_univ, Fintype.card_fin] at hv
  refine density_gap (by positivity) (by positivity) (by positivity) hv hs
    (grid_lower_bound B hq P (fun x j => (hP x j).mpr)) ?_ rfl
  apply (grid_lower_bound B hq (fun x => ¬ P x) (fun x j => mt (hP x j).mp)).trans
  exact le_of_eq (eq_sub_of_add_eq' (ht B))

theorem grid_count {k : ℕ} (hk : k ≤ 3) (B : Fin k → ℕ)
    (bad : (p : ℕ) → (Fin k → ZMod p) → Prop) {R : ℕ} (hR : 2 ≤ R)
    (hB : ∀ i, R ^ 24 ≤ B i) (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p)
    (hq : (∏ p ∈ D, p) ≤ R ^ 2) :
    |(((grid B).filter fun x => ∀ p ∈ D, hit bad p x).card : ℝ) -
      (∏ i, (B i : ℝ)) * ∏ p ∈ D, badFrac bad p| ≤ 100 * (∏ i, (B i : ℝ)) / (R : ℝ)^20 := by
  let q := ∏ p ∈ D, p
  have hpos : 0 < q := prod_pos (fun p hp => (hD p hp).pos)
  have hhit (x j : Fin k → ℕ) (p : ℕ) (hp : p ∈ D) :
      hit bad p (shifted q x j) ↔ hit bad p x := by
    have hd : p ∣ q := dvd_prod_of_mem (fun p => p) hp
    have hz := (ZMod.natCast_eq_zero_iff q p).mpr hd
    simp only [hit, shifted, Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero]
  have hper (x j : Fin k → ℕ) :
      (∀ p ∈ D, hit bad p (shifted q x j)) ↔ (∀ p ∈ D, hit bad p x) :=
    forall_congr' fun p => forall_congr' fun hp => hhit x j p hp
  exact (grid_error (δ := ∏ p ∈ D, badFrac bad p) B hpos
    (fun x => ∀ p ∈ D, hit bad p x) hper (grid_period bad D hD)).trans
    (grid_volume_gap hk B hR hB hpos hq)

end PreGcd
