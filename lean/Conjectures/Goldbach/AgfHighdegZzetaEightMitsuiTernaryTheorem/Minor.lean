import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torsion
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorScale
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.MinorReduction
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.IdealMoments
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.TypeI

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SlicePigeon (Apache-2.0). -/

/- Short returns of an additive character on a dense subset of an integral cube. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold.Slice

private lemma circle_norm_exact {u : AddCircle (1 : ℝ)} {n : ℕ}
    (h : (n : ℝ) * ‖u‖ ≤ 1 / 2) : ‖n • u‖ = (n : ℝ) * ‖u‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hr : ((round x : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round x, by rw [zsmul_eq_mul, mul_one]⟩
  have hx : ((x - (round x : ℝ) : ℝ) : AddCircle (1 : ℝ)) = x := by
    rw [AddCircle.coe_sub, hr, sub_zero]
  rw [← hx, ← AddCircle.coe_nsmul, nsmul_eq_mul, hx]
  have he : |(n : ℝ) * (x - round x)| = (n : ℝ) * ‖(x : AddCircle (1 : ℝ))‖ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), UnitAddCircle.norm_eq]
  exact ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
    (by rw [abs_one, he]; exact h)).trans he

/-- Short returns for every stride up to R force a single small denominator
whose error improves by the full factor R. -/
private lemma returns_all_strides {u : AddCircle (1 : ℝ)} {ε : ℝ} {N R : ℕ}
    (hR : 1 ≤ R) (hε : 0 ≤ ε) (hsmall : 2 * (N : ℝ) ^ 2 * ε ≤ 1 / 2)
    (hret : ∀ k : ℕ, k ≤ R → ∃ p : ℕ, 0 < p ∧ p ≤ N ∧ ‖p • k • u‖ ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ (R : ℝ) * ‖q • u‖ ≤ (q : ℝ) * ε := by
  obtain ⟨q, hq, hqN, hu⟩ := hret 1 hR
  rw [one_smul] at hu
  refine ⟨q, hq, hqN, ?_⟩
  suffices hs : ∀ k : ℕ, k ≤ R → (k : ℝ) * ‖q • u‖ ≤ (q : ℝ) * ε from hs R le_rfl
  intro k hk
  induction k with
  | zero => simp [mul_nonneg (Nat.cast_nonneg q) hε]
  | succ k ih =>
    obtain ⟨p, hp, hpN, hpu⟩ := hret (k + 1) hk
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hpN' : (p : ℝ) ≤ N := by exact_mod_cast hpN
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hstep : ((k + 1 : ℕ) : ℝ) * ‖q • u‖ ≤ 2 * (N : ℝ) * ε := by
      push_cast
      linarith only [ih (by omega), hu, mul_le_mul_of_nonneg_right hqN' hε,
        le_mul_of_one_le_left hε (hp1.trans hpN')]
    have hhalf : ((p * (k + 1) : ℕ) : ℝ) * ‖q • u‖ ≤ 1 / 2 := by
      rw [Nat.cast_mul, mul_assoc]
      calc
        _ ≤ (N : ℝ) * (2 * (N : ℝ) * ε) := mul_le_mul hpN' hstep (by positivity) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 * ε := by ring
        _ ≤ 1 / 2 := hsmall
    calc
      _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) * ‖q • u‖) :=
        le_mul_of_one_le_left (by positivity) hp1
      _ = ‖(p * (k + 1)) • q • u‖ := by rw [circle_norm_exact hhalf, Nat.cast_mul, mul_assoc]
      _ = ‖q • p • (k + 1) • u‖ := by rw [smul_comm, mul_smul]
      _ ≤ (q : ℝ) * ‖p • (k + 1) • u‖ := norm_nsmul_le
      _ ≤ (q : ℝ) * ε := mul_le_mul_of_nonneg_left hpu (Nat.cast_nonneg _)

variable {K : Type} [Field K] [NumberField K]

private lemma ht_basis_multiple (n : ℕ) (i : Idx K) :
    ht (n • RingOfIntegers.basis K i) = n := by
  simpa using ht_zsmul (n : ℤ) (RingOfIntegers.basis K i) |>.trans
    (by rw [ht_basis, mul_one, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)])

/-- Translate the entire set along one basis vector. Two of the translates
must meet, giving a short multiple for the chosen stride. -/
private lemma return_of_dense {Y N : ℕ} {S : Finset (𝓞 K)} {t : Fr K} {δ : ℝ}
    (hS : S ⊆ cube K (2 * Y)) (hs : ∀ y ∈ S, ‖t y‖ ≤ δ)
    (hcard : (cube K (4 * Y)).card < (N + 1) * S.card)
    (i : Idx K) (k : ℕ) (hk : N * k ≤ 2 * Y) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ‖q • k • t (RingOfIntegers.basis K i)‖ ≤ 2 * δ := by
  let e := RingOfIntegers.basis K i
  let f (p : ℕ × 𝓞 K) := p.2 + (p.1 * k) • e
  have hmap : Set.MapsTo f (↑(Finset.range (N + 1) ×ˢ S)) (↑(cube K (4 * Y))) := by
    rintro ⟨j, x⟩ hx
    obtain ⟨hj, hxS⟩ := Finset.mem_product.mp hx
    have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjk : j * k ≤ 2 * Y := (Nat.mul_le_mul_right _ hjN).trans hk
    apply mem_cube.mpr
    dsimp [f, e]
    refine (ht_add_le _ _).trans ?_
    rw [ht_basis_multiple]
    have hx' := mem_cube.mp (hS hxS)
    have hjk' : ((j * k : ℕ) : ℝ) ≤ ((2 * Y : ℕ) : ℝ) := by exact_mod_cast hjk
    push_cast at hx' hjk' ⊢
    linarith
  rw [← Finset.card_range (N + 1), ← Finset.card_product] at hcard
  obtain ⟨⟨j, x⟩, hjx, ⟨l, y⟩, hly, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  obtain ⟨hj, hx⟩ := Finset.mem_product.mp hjx
  obtain ⟨hl, hy⟩ := Finset.mem_product.mp hly
  have aux (r s : ℕ) (a b : 𝓞 K) (hrs : r < s) (hsN : s ∈ Finset.range (N + 1))
      (ha : a ∈ S) (hb : b ∈ S) (he : f (r, a) = f (s, b)) :
      ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ‖q • k • t e‖ ≤ 2 * δ := by
    have hsN' := Finset.mem_range.mp hsN
    refine ⟨s - r, by omega, by omega, ?_⟩
    have hdiff : (s - r) • k • e = a - b := by
      dsimp [f] at he
      rw [mul_smul, mul_smul] at he
      rw [sub_nsmul _ hrs.le, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm]
      exact he.symm
    rw [← map_nsmul, ← map_nsmul, hdiff, map_sub]
    exact (norm_sub_le _ _).trans (by linarith only [hs a ha, hs b hb])
  rcases lt_trichotomy j l with h | h | h
  · exact aux j l x y h hl hx hy heq
  · subst l
    exact (hne (Prod.ext rfl (add_right_cancel heq : x = y))).elim
  · exact aux l j y x h hj hy hx heq.symm

/-- A dense family of small character values yields simultaneous rational
approximation on the integral basis, with the full side length in the denominator. -/
theorem approx_of_dense {Y N : ℕ} {S : Finset (𝓞 K)} {t : Fr K} {δ : ℝ}
    (hN : 1 ≤ N) (hNY : N ≤ Y) (hδ : 0 ≤ δ)
    (hsmall : 2 * (N : ℝ) ^ 2 * (2 * δ) ≤ 1 / 2)
    (hS : S ⊆ cube K (2 * Y)) (hs : ∀ y ∈ S, ‖t y‖ ≤ δ)
    (hcard : (cube K (4 * Y)).card < (N + 1) * S.card) :
    ∃ m : ℕ, 0 < m ∧ m ≤ N ^ deg K ∧ (Y : ℝ) * width (m • t) ≤ (N : ℝ) * m * (2 * δ) := by
  let R := Y / N + 1
  have hR : 1 ≤ R := Nat.succ_pos _
  have hlen : Y ≤ N * R ∧ N * R ≤ 2 * Y := by
    dsimp [R]
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div Y N
    have := Nat.mod_lt Y hN
    omega
  have hex (i : Idx K) : ∃ q : ℕ, 0 < q ∧ q ≤ N ∧
      (R : ℝ) * ‖q • t (RingOfIntegers.basis K i)‖ ≤ (q : ℝ) * (2 * δ) :=
    returns_all_strides hR (by positivity) hsmall (fun k hk =>
      return_of_dense hS hs hcard i k ((Nat.mul_le_mul_left N hk).trans hlen.2))
  choose q hqpos hqle hq using hex
  let m := ∏ i, q i
  have hm : 0 < m := Finset.prod_pos (fun i _ => hqpos i)
  have hmle : m ≤ N ^ deg K := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod (s := Finset.univ) (f := q) (g := fun _ => N) (fun i _ => hqle i))
  refine ⟨m, hm, hmle, ?_⟩
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hw : width (m • t) ≤ (m : ℝ) * (2 * δ) / R := by
    apply (width_le_iff (by positivity)).mpr
    intro i
    rw [le_div_iff₀ hR', mul_comm]
    let a := ∏ j ∈ Finset.univ.erase i, q j
    have he : a * q i = m := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [AddMonoidHom.nsmul_apply, ← he, mul_smul, Nat.cast_mul]
    calc
      _ ≤ (R : ℝ) * (a * ‖q i • t (RingOfIntegers.basis K i)‖) :=
        mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity)
      _ = a * ((R : ℝ) * ‖q i • t (RingOfIntegers.basis K i)‖) := by ring
      _ ≤ a * ((q i : ℝ) * (2 * δ)) := mul_le_mul_of_nonneg_left (hq i) (by positivity)
      _ = _ := by ring
  have hw' := (le_div_iff₀ hR').mp hw
  have hYR : (Y : ℝ) ≤ (N : ℝ) * R := by exact_mod_cast hlen.1
  calc
    _ ≤ (N : ℝ) * R * width (m • t) := mul_le_mul_of_nonneg_right hYR (width_nonneg _)
    _ = (N : ℝ) * (width (m • t) * R) := by ring
    _ ≤ (N : ℝ) * (m * (2 * δ)) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by ring

end CMGold.Slice
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceSpacing (Apache-2.0). -/

/- Spacing for the differences in a bilinear exponential sum. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold.Slice

variable {K : Type} [Field K] [NumberField K]

theorem card_cube_le_four (K : Type) [Field K] [NumberField K] {Y L : ℕ} (hY : 1 ≤ Y)
    (hL : L ≤ 4 * Y) :
    ((cube K L).card : ℝ) ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := by
  rw [card_cube, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * L + 1 ≤ 9 * Y) (deg K)

/-- The major arc width and denominator needed for a dense exceptional set. -/
private lemma major_of_dense {Q X M Y N : ℕ} {P : ℝ} {t : Fr K}
    {S : Finset (𝓞 K)} (hS : S ⊆ cube K (2 * Y)) (hs : ∀ y ∈ S, ‖t y‖ ≤ P / M)
    (hcard : (cube K (4 * Y)).card < (N + 1) * S.card)
    (hX : 0 < X) (hP : 1 ≤ P) (hN : 1 ≤ N) (hNP : (N : ℝ) ≤ P ^ 2)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) : major Q X t := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hM0 : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast hX
  have hNY : N ≤ Y := by exact_mod_cast hNP.trans hY
  have hsmall : 2 * (N : ℝ) ^ 2 * (2 * (P / M)) ≤ 1 / 2 := by
    calc
      _ ≤ 2 * (P ^ 2) ^ 2 * (2 * (P / M)) := by gcongr
      _ = (8 * P ^ 5) / M * (1 / 2) := by ring
      _ ≤ 1 / 2 := mul_le_of_le_one_left (by norm_num) ((div_le_one hM0).mpr hM)
  obtain ⟨m, hm, hmN, hw⟩ :=
    approx_of_dense hN hNY (by positivity) hsmall hS hs hcard
  have hmP : (m : ℝ) ≤ P ^ (2 * deg K) := by
    rw [pow_mul]
    exact (show (m : ℝ) ≤ (N : ℝ) ^ deg K by exact_mod_cast hmN).trans
      (pow_le_pow_left₀ (by positivity) hNP _)
  have hmQ : m ≤ Q := by
    have h : (m : ℝ) ≤ Q := calc
      _ ≤ P ^ (2 * deg K + 4) := hmP.trans (pow_le_pow_right₀ hP (by omega))
      _ ≤ 2 * P ^ (2 * deg K + 4) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ ≤ _ := hQ
    exact_mod_cast h
  apply major_of_width_nsmul_le hm hmQ
  rw [le_div_iff₀ hX0, mul_comm]
  calc
    _ ≤ P * M * Y * width (m • t) := mul_le_mul_of_nonneg_right hlen (width_nonneg _)
    _ = P * M * (Y * width (m • t)) := by ring
    _ ≤ P * M * ((N : ℝ) * m * (2 * (P / M))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 2 * P ^ 2 * (N : ℝ) * m := by field_simp
    _ ≤ 2 * P ^ 2 * P ^ 2 * P ^ (2 * deg K) := by gcongr
    _ = 2 * P ^ (2 * deg K + 4) := by rw [pow_add]; ring
    _ ≤ _ := hQ

/-- Outside the major arcs the small values have density at most a constant
times the reciprocal of the spacing parameter. -/
theorem card_small_values {Q X M Y : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) :
    (((cube K (2 * Y)).filter (fun y => ‖t y‖ ≤ P / M)).card : ℝ) ≤ (Y : ℝ) ^ deg K / P := by
  let N := ⌊P ^ 2⌋₊
  let S := (cube K (2 * Y)).filter (fun y => ‖t y‖ ≤ P / M)
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hN : 1 ≤ N := Nat.le_floor (by simpa using one_le_pow₀ (n := 2) hP)
  have hNP : (N : ℝ) ≤ P ^ 2 := Nat.floor_le (by positivity)
  have hYP : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
  by_contra! h
  have hYS : (Y : ℝ) ^ deg K < (S.card : ℝ) * P := (div_lt_iff₀ hP0).mp h
  have hcard : (cube K (4 * Y)).card < (N + 1) * S.card := by
    have hc : ((cube K (4 * Y)).card : ℝ) < ((N : ℝ) + 1) * S.card := calc
      _ ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := card_cube_le_four K hYP le_rfl
      _ ≤ P * (Y : ℝ) ^ deg K := by gcongr
      _ < P * ((S.card : ℝ) * P) := by gcongr
      _ = P ^ 2 * S.card := by ring
      _ ≤ ((N : ℝ) + 1) * S.card :=
        mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
    exact_mod_cast hc
  exact ht (major_of_dense (Finset.filter_subset _ _) (fun _ hy => (Finset.mem_filter.mp hy).2)
    hcard hX hP hN hNP hM hY hlen hQ)

/-- Majorant of the normalized correlation kernel. -/
def loss (t : Fr K) (M : ℕ) (P : ℝ) (x : 𝓞 K) : ℝ :=
  if ‖t x‖ ≤ P / M then 1 else 1 / P

theorem loss_neg (t : Fr K) (M : ℕ) (P : ℝ) (x : 𝓞 K) :
    loss t M P (-x) = loss t M P x := by simp [loss]

theorem loss_nonneg (t : Fr K) (M : ℕ) {P : ℝ} (hP : 1 ≤ P) (x : 𝓞 K) :
    0 ≤ loss t M P x := by unfold loss; split <;> positivity

theorem row_trivial {Y : ℕ} (t : Fr K) (M : ℕ) {P : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y)
    (y : 𝓞 K) :
    ∑ z ∈ cube K Y, loss t M P (y - z) ≤
      (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K := by
  calc
    _ ≤ ∑ _z ∈ cube K Y, (1 : ℝ) := by
      refine Finset.sum_le_sum fun z _ => ?_
      unfold loss
      split
      · exact le_rfl
      · exact (div_le_one (by linarith : 0 < P)).mpr hP
    _ = ((cube K Y).card : ℝ) := by simp
    _ ≤ (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K := card_cube_le_four K hY (by omega)
    _ ≤ _ := by gcongr; linarith

theorem row_minor {Q X M Y : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : (X : ℝ) ≤ P * M * Y)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) {y : 𝓞 K} (hy : y ∈ cube K Y) :
    ∑ z ∈ cube K Y, loss t M P (y - z) ≤
      (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / P := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hY1 : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
  let S := (cube K (2 * Y)).filter (fun x => ‖t x‖ ≤ P / M)
  have hS : (S.card : ℝ) ≤ (Y : ℝ) ^ deg K / P :=
    card_small_values hX hP hPdeg hM hY hlen hQ ht
  calc
    _ ≤ ∑ x ∈ cube K (2 * Y), loss t M P x := by
      have hinj : Function.Injective (fun z : 𝓞 K => y - z) := fun _ _ h => sub_right_injective h
      rw [← Finset.sum_image (f := loss t M P) hinj.injOn]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => loss_nonneg t M hP x)
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      apply mem_cube.mpr
      push_cast
      exact (ht_sub_le y z).trans (by linarith only [mem_cube.mp hy, mem_cube.mp hz])
    _ ≤ ∑ x ∈ cube K (2 * Y), ((if ‖t x‖ ≤ P / M then 1 else 0 : ℝ) + 1 / P) := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold loss
      split
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left le_rfl
    _ = (S.card : ℝ) + ((cube K (2 * Y)).card : ℝ) * (1 / P) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [S]
    _ ≤ (Y : ℝ) ^ deg K / P + (9 : ℝ) ^ deg K * (Y : ℝ) ^ deg K * (1 / P) :=
      by exact add_le_add hS (mul_le_mul_of_nonneg_right (card_cube_le_four K hY1 (by omega))
        (by positivity))
    _ = _ := by ring

end CMGold.Slice
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceCorrelation (Apache-2.0). -/

/- A first difference over a smooth enlargement of the summation cube. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold.Slice

variable {K : Type} [Field K] [NumberField K]

/-- Translation by the ring element one does not change a sum supported
in the smaller cube. -/
private lemma shift_sum_one {M : ℕ} (hht : ht (1 : 𝓞 K) ≤ M) (f : 𝓞 K → ℂ)
    (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ)) :
    ∑ m ∈ cube K (4 * M), f (m + 1) = ∑ m ∈ cube K (4 * M), f m := by
  refine Finset.sum_bij_ne_zero (fun m _ _ => m + 1) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro m _ hm
    apply mem_cube.mpr
    push_cast
    linarith [hs _ hm, Nat.cast_nonneg (α := ℝ) M]
  · intro m _ _ n _ _ h
    exact add_right_cancel h
  · intro m _ hm
    have hmem : m - 1 ∈ cube K (4 * M) := by
      apply mem_cube.mpr
      push_cast
      linarith [hs m hm, ht_sub_le m 1, Nat.cast_nonneg (α := ℝ) M]
    exact ⟨m - 1, hmem, by simpa using hm, sub_add_cancel _ _⟩

private lemma first_difference {M : ℕ} {A : ℝ} (hht : ht (1 : 𝓞 K) ≤ M)
    (u : Fr K) (f : 𝓞 K → ℝ) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ * ‖u 1‖ ≤
      ((cube K (4 * M)).card : ℝ) * (A / M) := by
  have hsh := shift_sum_one hht (fun m => (f m : ℂ) * wave u m)
    (fun m hm => hs m (fun h => hm (by simp [h])))
  have he : (∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m) * (wave u 1 - 1) =
      ∑ m ∈ cube K (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1) := by
    rw [mul_sub, mul_one, Finset.sum_mul, ← hsh, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [wave_add, Complex.ofReal_sub]
    ring
  have hn : ‖u 1‖ ≤ ‖wave u 1 - 1‖ := by
    linarith only [norm_wave_sub_one_ge u 1, norm_nonneg (u 1)]
  calc
    _ ≤ ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ * ‖wave u 1 - 1‖ :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = ‖∑ m ∈ cube K (4 * M), ((f m - f (m + 1) : ℝ) : ℂ) * wave u (m + 1)‖ :=
      by rw [← norm_mul, he]
    _ ≤ ∑ _m ∈ cube K (4 * M), A / M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hd m
    _ = _ := by simp

private lemma weighted_loss {M : ℕ} {A P : ℝ} (hht : ht (1 : 𝓞 K) ≤ M)
    (hM : 1 ≤ M) (hA : 1 ≤ A) (hP : 1 ≤ P) (u : Fr K) (f : 𝓞 K → ℝ)
    (hf : ∀ m, |f m| ≤ 1) (hs : ∀ m, f m ≠ 0 → ht m ≤ 2 * (M : ℝ))
    (hd : ∀ m, |f m - f (m + 1)| ≤ A / M) :
    ‖∑ m ∈ cube K (4 * M), (f m : ℂ) * wave u m‖ ≤
      (A * 9 ^ deg K) * (M : ℝ) ^ deg K * loss u M P 1 := by
  have hP0 : 0 < P := by linarith
  have hA0 : 0 < A := by linarith
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard := card_cube_le_four K hM (le_refl (4 * M))
  unfold loss
  split
  · rw [mul_one]
    calc
      _ ≤ ∑ _m ∈ cube K (4 * M), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hf m
      _ = ((cube K (4 * M)).card : ℝ) := by simp
      _ ≤ (9 : ℝ) ^ deg K * (M : ℝ) ^ deg K := hcard
      _ ≤ A * (9 ^ deg K * (M : ℝ) ^ deg K) := le_mul_of_one_le_left (by positivity) hA
      _ = _ := by ring
  · next h =>
    have hlt : P / M < ‖u 1‖ := lt_of_not_ge h
    calc
      _ ≤ ((cube K (4 * M)).card : ℝ) * (A / M) / (P / M) :=
        (le_div_iff₀ (by positivity)).mpr
          ((mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)).trans (first_difference hht u f hs hd))
      _ = A * ((cube K (4 * M)).card : ℝ) * (1 / P) := by field_simp
      _ ≤ A * (9 ^ deg K * (M : ℝ) ^ deg K) * (1 / P) := by gcongr
      _ = _ := by ring

private lemma product_diff {a b x y : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1) :
    |a * x - b * y| ≤ |x - y| + |a - b| := by
  rw [show a * x - b * y = a * (x - y) + (a - b) * y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
    (mul_le_of_le_one_right (abs_nonneg _) hy)

private lemma bump_bound (c : ℤ) (X : ℕ) (x : 𝓞 K) : |bump c X x| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg _ _ _)]
  exact bump_le_one _ _ _

private lemma step_bound {X M C Y : ℕ} (hX : 0 < X) (hM : 1 ≤ M)
    (hlen : M * Y ≤ C * X) (c : ℤ) (m : 𝓞 K) {y : 𝓞 K} (hy : y ∈ cube K Y) :
    |bump c X (m * y) - bump c X ((m + 1) * y)| ≤ (C : ℝ) / M := by
  refine (bump_lipschitz _ _ _ _).trans ?_
  rw [show m * y - (m + 1) * y = -y by ring, ht_neg,
    div_le_div_iff₀ (by exact_mod_cast hX) (by exact_mod_cast hM), mul_comm]
  exact (mul_le_mul_of_nonneg_left (mem_cube.mp hy) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hlen)

/-- Kernel before taking the correlation in the first summation variable. -/
def kernel (c : ℤ) (X : ℕ) (t : Fr K) (m y : 𝓞 K) : ℂ :=
  (bump c X (m * y) : ℂ) * wave t (m * y)

def corrConst (K : Type) [Field K] [NumberField K] (C : ℕ) : ℝ :=
  (1 + ht (1 : 𝓞 K) + 2 * C) * 9 ^ deg K

theorem corrConst_pos (K : Type) [Field K] [NumberField K] (C : ℕ) :
    0 < corrConst K C := by
  unfold corrConst
  have h := ht_nonneg (1 : 𝓞 K)
  positivity

/-- The outer cutoff makes the contribution of the boundary a first difference
of the same size as those of the two original weights. -/
theorem correlation_bound {X M C Y : ℕ} {P : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (c : ℤ) (t : Fr K) {y z : 𝓞 K} (hy : y ∈ cube K Y) (hz : z ∈ cube K Y) :
    ‖∑ m ∈ cube K (4 * M), (bump 0 (2 * M) m : ℂ) *
      kernel c X t m y * star (kernel c X t m z)‖ ≤
      corrConst K C * (M : ℝ) ^ deg K * loss t M P (y - z) := by
  let f (m : 𝓞 K) := bump 0 (2 * M) m * (bump c X (m * y) * bump c X (m * z))
  have h1 (m : 𝓞 K) : |bump c X (m * y) * bump c X (m * z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_bound _ _ _)).trans (bump_bound _ _ _)
  have hf (m : 𝓞 K) : |f m| ≤ 1 := by
    rw [show f m = _ from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_bound _ _ _)).trans (h1 m)
  have hs (m : 𝓞 K) (hm : f m ≠ 0) : ht m ≤ 2 * (M : ℝ) := by
    have hmem : m ∈ box K 0 (2 * M) := by
      by_contra h
      exact hm (by simp [f, bump_eq_zero_of_notMem_box (by omega : 0 < 2 * M) h])
    simpa [center] using mem_box.mp hmem
  have hd (m : 𝓞 K) : |f m - f (m + 1)| ≤ (1 + ht (1 : 𝓞 K) + 2 * C) / M := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have h0 := bump_lipschitz 0 (2 * M) m (m + 1)
    rw [show m - (m + 1) = -1 by ring, ht_neg, Nat.cast_mul, Nat.cast_ofNat] at h0
    refine (product_diff (bump_bound _ _ _) (h1 (m + 1))).trans ?_
    have h2 := product_diff (a := bump c X (m * y)) (b := bump c X ((m+1) * y))
      (x := bump c X (m * z)) (y := bump c X ((m+1) * z)) (bump_bound _ _ _) (bump_bound _ _ _)
    have h3 := h2.trans (add_le_add (step_bound hX hM hlen c m hz)
      (step_bound hX hM hlen c m hy))
    refine (add_le_add h3 h0).trans ?_
    field_simp
    linarith [ht_nonneg (1 : 𝓞 K)]
  have he (m : 𝓞 K) :
      (bump 0 (2 * M) m : ℂ) * kernel c X t m y * star (kernel c X t m z) =
        (f m : ℂ) * wave (mulFr t (y - z)) m := by
    rw [wave_mulFr, mul_comm (y - z), mul_sub, wave_sub]
    simp only [kernel, f, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  have hA : 1 ≤ 1 + ht (1 : 𝓞 K) + 2 * C := by
    linarith [ht_nonneg (1 : 𝓞 K), Nat.cast_nonneg (α := ℝ) C]
  have hb := weighted_loss hht hM hA hP (mulFr t (y-z)) f hf hs hd
  simpa only [loss, mulFr_apply, mul_one, corrConst] using hb

end CMGold.Slice
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SliceBilinear (Apache-2.0). -/

/- Weighted Cauchy and a row sum bound for the correlation matrix. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold.Slice

section Finite

variable {α β : Type}

/-- Expand the weighted second moment, retaining cancellation in the first
variable before taking absolute values. -/
private lemma expand_moment (S : Finset α) (T : Finset β) (w : α → ℝ)
    (b : β → ℂ) (f : α → β → ℂ) :
    ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) *
        ∑ m ∈ S, (w m : ℂ) * f m y * star (f m z) := by
  have he (m : α) : ((w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ) =
      ∑ y ∈ T, ∑ z ∈ T, b y * star (b z) * ((w m : ℂ) * f m y * star (f m z)) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Complex.star_def]
    ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun m _ => he m), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

private lemma schur_rows (T : Finset β) (b : β → ℂ) (G : β → β → ℝ)
    (hG : ∀ y z, 0 ≤ G y z) (hsym : ∀ y z, G y z = G z y)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h1 : ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) (by positivity)
  have h2 : ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z =
      ∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hsym]
  have h3 : 2 * (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ * ‖b z‖ * G y z) ≤
      (∑ y ∈ T, ∑ z ∈ T, ‖b y‖ ^ 2 * G y z) + ∑ y ∈ T, ∑ z ∈ T, ‖b z‖ ^ 2 * G y z := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
    linarith only [mul_nonneg (sq_nonneg (‖b y‖ - ‖b z‖)) (hG y z)]
  linarith only [h1, h2, h3]

private lemma moment_le (S : Finset α) (T : Finset β) (w : α → ℝ) (b : β → ℂ)
    (f : α → β → ℂ) (G : β → β → ℝ) (hG : ∀ y z, 0 ≤ G y z)
    (hsym : ∀ y z, G y z = G z y)
    (hcorr : ∀ y ∈ T, ∀ z ∈ T, ‖∑ m ∈ S, (w m : ℂ) * f m y * star (f m z)‖ ≤ G y z)
    {R : ℝ} (hrow : ∀ y ∈ T, ∑ z ∈ T, G y z ≤ R) :
    ∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 ≤ (∑ y ∈ T, ‖b y‖ ^ 2) * R := by
  have h := Complex.re_le_norm ((∑ m ∈ S, w m * ‖∑ y ∈ T, b y * f m y‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_re, expand_moment] at h
  refine h.trans (le_trans ?_ (schur_rows T b G hG hsym hrow))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left (hcorr y hy z hz) (by positivity)

end Finite

variable {K : Type} [Field K] [NumberField K]

/-- The smooth enlarged cutoff dominates half of the original indicator. -/
private lemma expand_cutoff {M : ℕ} (hM : 1 ≤ M) (g : 𝓞 K → ℂ) :
    ∑ m ∈ cube K M, ‖g m‖ ^ 2 ≤
      2 * ∑ m ∈ cube K (4 * M), bump 0 (2 * M) m * ‖g m‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : cube K M ⊆ cube K (4 * M) := by
    intro x hx
    exact mem_cube.mpr ((mem_cube.mp hx).trans (by push_cast; linarith))
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => mul_nonneg (by norm_num) (mul_nonneg (bump_nonneg _ _ _) (sq_nonneg _))))
  refine Finset.sum_le_sum fun m hm => ?_
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have h : ht m / (2 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mem_cube.mp hm]
  simp only [bump, center, Int.cast_zero, zero_mul, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [h, le_max_right 0 (1 - ht m / (2 * (M : ℝ)))]

/-- Bilinear estimate in terms of a uniform row sum of exceptional weights. -/
theorem bilinear_sq {X M C Y : ℕ} {P R : ℝ} (hX : 0 < X) (hM : 1 ≤ M)
    (hht : ht (1 : 𝓞 K) ≤ M) (hlen : M * Y ≤ C * X) (hP : 1 ≤ P)
    (c : ℤ) (t : Fr K) (a b : 𝓞 K → ℂ)
    (hrow : ∀ y ∈ cube K Y, ∑ z ∈ cube K Y, loss t M P (y - z) ≤ R) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 ≤
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) *
        (2 * ((∑ y ∈ cube K Y, ‖b y‖ ^ 2) * (corrConst K C * (M : ℝ) ^ deg K * R))) := by
  let g (m : 𝓞 K) := ∑ y ∈ cube K Y, b y * kernel c X t m y
  let G (y z : 𝓞 K) := corrConst K C * (M : ℝ) ^ deg K * loss t M P (y - z)
  have hscale : 0 ≤ corrConst K C * (M : ℝ) ^ deg K :=
    mul_nonneg (corrConst_pos K C).le (by positivity)
  have hG (y z : 𝓞 K) : 0 ≤ G y z := mul_nonneg hscale (loss_nonneg _ _ hP _)
  have hsym (y z : 𝓞 K) : G y z = G z y := by
    unfold G
    rw [← neg_sub (z) (y), loss_neg]
  have hGsum (y : 𝓞 K) (hy : y ∈ cube K Y) :
      ∑ z ∈ cube K Y, G y z ≤ corrConst K C * (M : ℝ) ^ deg K * R := by
    unfold G
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow y hy) hscale
  have hmoment := moment_le (cube K (4 * M)) (cube K Y) (bump 0 (2 * M)) b
    (kernel c X t) G hG hsym
    (fun _ hy _ hz => correlation_bound hX hM hht hlen hP c t hy hz) hGsum
  have he (m : 𝓞 K) : ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y) = a m * g m := by
    unfold g
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold kernel
    ring
  rw [Finset.sum_congr rfl (fun m _ => he m)]
  calc
    _ ≤ (∑ m ∈ cube K M, ‖a m‖ * ‖g m‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le (cube K M) (fun m => a m * g m)
    _ ≤ (∑ m ∈ cube K M, ‖a m‖ ^ 2) * ∑ m ∈ cube K M, ‖g m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((expand_cutoff hM g).trans (mul_le_mul_of_nonneg_left hmoment (by norm_num))) (by positivity)

end CMGold.Slice
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.TypeII (Apache-2.0). -/

/- Uniform Type II cancellation for long bilinear blocks. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

namespace Slice

variable {K : Type} [Field K] [NumberField K]

def blockConst (K : Type) [Field K] [NumberField K] (C : ℕ) : ℝ :=
  2 * corrConst K C * (1 + 9 ^ deg K)

/-- Use the small volume if the dimensions are short compared to the target,
and the spacing estimate if the volume is large. -/
private lemma block_row {Q X M Y C : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y) (hlen : M * Y ≤ C * X)
    (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q) (ht : ¬ major Q X t) :
    ∃ D : ℝ, 0 < D ∧
      (∀ y ∈ cube K Y, ∑ z ∈ cube K Y, loss t M P (y - z) ≤
        (1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / D) ∧
      ((M : ℝ) * Y) ^ (deg K * 2) * P ≤ (((C : ℝ) + 1) * X) ^ (deg K * 2) * D := by
  have hP0 : 0 < P := by linarith
  by_cases h : (X : ℝ) ≤ P * M * Y
  · refine ⟨P, hP0, fun _ hy => row_minor hX hP hPdeg hM hY h hQ ht hy, ?_⟩
    have hle : (M : ℝ) * Y ≤ (C : ℝ) * X := by exact_mod_cast hlen
    have hle' : (M : ℝ) * Y ≤ ((C : ℝ) + 1) * X := by
      linarith [Nat.cast_nonneg (α := ℝ) X]
    gcongr
  · have hY1 : 1 ≤ Y := by exact_mod_cast (one_le_pow₀ hP).trans hY
    refine ⟨1, zero_lt_one, fun y _ => ?_, ?_⟩
    · rw [div_one]
      exact row_trivial t M hP hY1 y
    · have hpow : P ≤ P ^ (deg K * 2) := by
        simpa using pow_le_pow_right₀ hP (show 1 ≤ deg K * 2 by have := deg_pos K; omega)
      have hprod : (M : ℝ) * Y * P ≤ ((C : ℝ) + 1) * X := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) X)]
      rw [mul_one]
      calc
        _ ≤ ((M : ℝ) * Y) ^ (deg K * 2) * P ^ (deg K * 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((M : ℝ) * Y * P) ^ (deg K * 2) := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod _

lemma block_bound {Q X M Y C : ℕ} {P : ℝ} {t : Fr K}
    (hX : 0 < X) (hP : 1 ≤ P) (hPdeg : (9 : ℝ) ^ deg K ≤ P)
    (hht : ht (1 : 𝓞 K) ≤ M) (hM : 8 * P ^ 5 ≤ M) (hY : P ^ 2 ≤ Y)
    (hlen : M * Y ≤ C * X) (hQ : 2 * P ^ (2 * deg K + 4) ≤ Q)
    (ht : ¬ major Q X t) (c : ℤ) (a b : 𝓞 K → ℂ)
    (ha : (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C)
    (hb : (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C) :
    ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
      a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ^ 2 * P ≤
      blockConst K C * ((C : ℝ) + 1) ^ (deg K * 2) * (X : ℝ) ^ (deg K * 2) *
        Real.log (X : ℝ) ^ (C * 2) := by
  have hP0 : 0 < P := by linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith [one_le_pow₀ (n := 5) hP]
    exact_mod_cast this
  have hlog := Real.log_natCast_nonneg X
  have hc := corrConst_pos K C
  obtain ⟨D, hD, hrow, hprod⟩ := block_row hX hP hPdeg hM hY hlen hQ ht
  have hbound := bilinear_sq hX hM1 hht hlen hP c t a b hrow
  have hratio : ((M : ℝ) * Y) ^ (deg K * 2) * P / D ≤ (((C : ℝ) + 1) * X) ^ (deg K * 2) :=
    (div_le_iff₀ hD).mpr hprod
  have hconst : 0 ≤ blockConst K C := by unfold blockConst; positivity
  refine (mul_le_mul_of_nonneg_right hbound hP0.le).trans ?_
  calc
    _ ≤ ((M : ℝ) ^ deg K * Real.log (X : ℝ) ^ C) *
        (2 * (((Y : ℝ) ^ deg K * Real.log (X : ℝ) ^ C) *
          (corrConst K C * (M : ℝ) ^ deg K *
            ((1 + (9 : ℝ) ^ deg K) * (Y : ℝ) ^ deg K / D)))) * P := by gcongr
    _ = blockConst K C * (((M : ℝ) * Y) ^ (deg K * 2) * P / D) *
        Real.log (X : ℝ) ^ (C * 2) := by
      unfold blockConst
      rw [mul_pow, pow_mul, pow_mul, pow_mul]
      ring
    _ ≤ blockConst K C * (((C : ℝ) + 1) * X) ^ (deg K * 2) *
        Real.log (X : ℝ) ^ (C * 2) := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc (blockConst K C)]

end Slice

/-- Minor arc Type II estimate with an arbitrary power of logarithmic saving
and independent square sum bounds for the two coefficient families. -/
theorem typeII_bound (K : Type) [Field K] [NumberField K] (c : ℤ) (B C : ℕ) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ,
      scale D X ≤ M → scale D X ≤ Y → M * Y ≤ C * X →
      ∀ a b : 𝓞 K → ℂ,
      (∑ m ∈ cube K M, ‖a m‖ ^ 2) ≤ (M : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      (∑ y ∈ cube K Y, ‖b y‖ ^ 2) ≤ (Y : ℝ) ^ deg K * (Real.log (X : ℝ)) ^ C →
      ∀ t : Fr K, ¬ major (scale A X) X t →
      ‖∑ m ∈ cube K M, ∑ y ∈ cube K Y,
        a m * b y * (bump c X (m * y) : ℂ) * wave t (m * y)‖ ≤ skipBound K B X := by
  let H := B * 2 + C * 2 + 1
  refine ⟨H * 5 + 1, H * (2 * deg K + 4) + 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0, Minor.log_ge 1, Minor.log_ge (9 ^ deg K),
    Minor.log_ge (ht (1 : 𝓞 K)),
    Minor.log_ge (Slice.blockConst K C * ((C : ℝ) + 1) ^ (deg K * 2)),
    Minor.scale_large (H * 5) 8, Minor.scale_large (H * (2 * deg K + 4)) 2]
    with X hX hlog hdeg hht hconst hsize hmajor
  intro M Y hM hY hlen a b ha hb t hminor
  let L := Real.log (X : ℝ)
  let P := L ^ H
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlog
  have hLP : L ≤ P := by simpa using pow_le_pow_right₀ hlog (show 1 ≤ H by unfold H; omega)
  have hP : 1 ≤ P := hlog.trans hLP
  have hP0 : 0 < P := hL.trans_le hLP
  rw [pow_mul] at hsize hmajor
  have hM' : 8 * P ^ 5 ≤ M := hsize.trans (by exact_mod_cast hM)
  have hY' : P ^ 2 ≤ Y := by
    have h1 : 8 * P ^ 5 ≤ Y := hsize.trans (by exact_mod_cast hY)
    linarith [pow_le_pow_right₀ hP (by decide : 2 ≤ 5), pow_nonneg hP0.le 5]
  have hht' : ht (1 : 𝓞 K) ≤ M := by
    have h1 : P ≤ P ^ 5 := by simpa using pow_le_pow_right₀ hP (by decide : 1 ≤ 5)
    linarith only [hht.trans hLP, h1, hP0, hM']
  have hs := Slice.block_bound hX hP (hdeg.trans hLP) hht' hM' hY' hlen hmajor hminor c a b ha hb
  apply (sq_le_sq₀ (norm_nonneg _) (Minor.skip_nonneg K B X)).mp
  apply le_of_mul_le_mul_right _ hP0
  refine hs.trans ?_
  calc
    _ ≤ L * (X : ℝ) ^ (deg K * 2) * L ^ (C * 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
    _ = skipBound K B X ^ 2 * P := by
      change _ = ((X : ℝ) ^ deg K / L ^ B) ^ 2 * L ^ (B * 2 + C * 2 + 1)
      rw [pow_succ L (B * 2 + C * 2), pow_add, pow_mul L B, pow_mul (X : ℝ)]
      field_simp

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Minor (Apache-2.0). -/

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold

/-- The two large-factor lengths fix the truncation in both short sums.
The larger of the two major arc parameters then suffices for all three terms. -/
theorem minor_estimate_of_large (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) (hc : geoConst K + 1 ≤ |(c : ℝ)|) :
    MinorEstimate K c := by
  intro B
  obtain ⟨D, A₂, h₂⟩ := Minor.factor_bound hc (sum_idealDivisors_card_sq_le K)
    (typeII_bound K c) (B + 1)
  obtain ⟨A₁, h₁⟩ := typeI_bound K c hc (B + 1) D
  refine ⟨max A₁ A₂, ?_⟩
  filter_upwards [h₁, h₂, Minor.log_ge 3] with X hI hII hlog
  obtain ⟨M, hU, hX, hlarge⟩ := hII
  intro t ht
  have hL : 1 ≤ Real.log (X : ℝ) := by linarith
  have hminor {A : ℕ} (ha : A ≤ max A₁ A₂) : ¬ major (scale A X) X t :=
    mt (Minor.major_mono (Minor.scale_mono hL ha)) ht
  obtain ⟨ha, hb⟩ := hI t (hminor (le_max_left _ _))
  rw [vaughan_decomposition (scale D X) M c X t hU hX]
  refine Minor.combine K B hlog ha hb ?_
  exact hlarge (quotientBox c X) (fun I => (vaughanCoeffA (scale D X) I : ℂ))
    (fun _ hI _ => mem_quotientBox hI)
    (fun I => by rw [Complex.norm_intCast]; exact abs_vaughanCoeffA_le _ I)
    t (hminor (le_max_right _ _))

/-- Simultaneous minor arc bounds at the two centers used in the ternary sum. -/
theorem minor_estimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∀ᶠ c : ℤ in atTop, MinorEstimate K c ∧ MinorEstimate K (-2 * c) := by
  filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (geoConst K + 1))]
    with c hc
  have h : geoConst K + 1 ≤ |(c : ℝ)| := hc.trans (le_abs_self _)
  refine ⟨minor_estimate_of_large K c h, minor_estimate_of_large K (-2 * c) ?_⟩
  push_cast
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (c : ℝ)]

end CMGold
end

end
