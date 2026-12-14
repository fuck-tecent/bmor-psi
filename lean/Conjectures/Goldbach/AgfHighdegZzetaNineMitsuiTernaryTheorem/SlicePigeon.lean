import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torus

/- Short returns of an additive character on a dense subset of an integral cube. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine.Slice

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

end CMGoldNine.Slice
end
