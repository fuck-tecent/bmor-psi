import Mathlib

namespace Cubic229Proof
open Polynomial Finset
noncomputable section

def poly (F : Type) [Field F] : F[X] := X ^ 3 - 4 * X + 1
def cub (F : Type) [Field F] : Cubic F := ⟨1, 0, -4, 1⟩
def det {K : Type} [Field K] (x y z : K) := (x - y) * (x - z) * (y - z)

theorem poly_eq (F : Type) [Field F] : (cub F).toPoly = poly F := by
  simp [cub, Cubic.toPoly, poly, sub_eq_add_neg]
  exact map_ofNat C 4

theorem three (F : Type) [Field F] :
    let K := (poly F).SplittingField
    ∃ x y z : K, det x y z ^ 2 = 229 ∧
      ∀ a : K, a ^ 3 + 1 = 4 * a ↔ a = x ∨ a = y ∨ a = z := by
  intro K
  let φ := algebraMap F K
  have ha : (cub F).a ≠ 0 := one_ne_zero
  have hs : ((cub F).toPoly.map φ).Splits := by
    rw [poly_eq]
    exact SplittingField.splits _
  obtain ⟨x, y, z, h⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  refine ⟨x, y, z, ?_, ?_⟩
  · have hd := Cubic.discr_eq_prod_three_roots ha h
    have hc : (cub F).discr = 229 := by unfold cub Cubic.discr; ring
    rw [hc, map_ofNat, show (cub F).a = 1 from rfl, map_one, one_mul, one_mul] at hd
    exact hd.symm
  · intro a
    have hr : a ∈ (Cubic.map φ (cub F)).roots ↔ a = x ∨ a = y ∨ a = z := by
      rw [h]
      simp
    rw [Cubic.map_roots, poly_eq, mem_roots (map_ne_zero (by
      rw [← poly_eq]; exact Cubic.ne_zero_of_a_ne_zero ha))] at hr
    simp [IsRoot, poly] at hr
    exact Iff.trans (by constructor <;> intro h' <;> linear_combination h') hr

theorem irreducible : Irreducible (poly ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [← poly_eq, Cubic.natDegree_of_a_ne_zero (show (cub ℚ).a ≠ 0 from one_ne_zero)]
    decide
  intro q h
  simp [IsRoot, poly] at h
  have hz : q.num ^ 3 - 4 * q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by
    have hq : (q.num : ℚ) ^ 3 - 4 * q.num * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 = 0 := by
      rw [← Rat.mul_den_eq_num q]
      linear_combination (q.den : ℚ) ^ 3 * h
    exact_mod_cast hq
  have mod3 : ∀ a b : ZMod 3, a ^ 3 - 4 * a * b ^ 2 + b ^ 3 = 0 → a = 0 ∧ b = 0 := by decide
  have hm := congrArg (Int.castRingHom (ZMod 3)) hz
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero, map_natCast,
    Int.coe_castRingHom] at hm
  obtain ⟨h1, h2⟩ := mod3 _ _ hm
  have hd1 : 3 ∣ q.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff (ZMod 3) 3 _).mp h1)
  have hd2 : 3 ∣ q.den := (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp h2
  have hc := Nat.dvd_gcd hd1 hd2
  rw [q.reduced.gcd_eq_one] at hc
  exact (by decide : ¬ 3 ∣ 1) hc

theorem rational :
    let K := (poly ℚ).SplittingField
    Nonempty ((K ≃ₐ[ℚ] K) ≃* Equiv.Perm (Fin 3)) ∧ ∃ u : K, u ^ 2 = 229 := by
  classical
  intro K
  obtain ⟨x, y, z, hd, _⟩ := three ℚ
  refine ⟨?_, det x y z, hd⟩
  have hi : Irreducible (X ^ 2 - C (229 : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    exact (by norm_num : ¬ IsSquare (229 : ℚ)) ⟨b, by rw [← sq, hb]⟩
  have he : aeval (det x y z) (X ^ 2 - C (229 : ℚ)) = 0 := by simp [hd]
  have h2 := minpoly.degree_dvd (IsIntegral.of_finite ℚ (det x y z))
  rw [← minpoly.eq_of_irreducible_of_monic hi he (monic_X_pow_sub_C _ (by decide)),
    natDegree_X_pow_sub_C] at h2
  have hs := SplittingField.splits (poly ℚ)
  have hn : (poly ℚ).natDegree = 3 := by
    rw [← poly_eq]; exact Cubic.natDegree_of_a_ne_zero (show (cub ℚ).a ≠ 0 from one_ne_zero)
  have h3 := Polynomial.Irreducible.natDegree_dvd_finrank irreducible hs
  rw [hn] at h3
  let e := Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree irreducible.separable hs).trans hn)
  let : Fact (((poly ℚ).map (algebraMap ℚ K)).Splits) := ⟨hs⟩
  let g := Gal.galActionHom (poly ℚ) K
  have inj := Gal.galActionHom_injective (poly ℚ) K
  have hc : Nat.card (Equiv.Perm ((poly ℚ).rootSet K)) = 6 := by
    rw [Nat.card_perm, Nat.card_congr e, Nat.card_fin]; decide
  have hle := Nat.card_le_card_of_injective g inj
  rw [hc, Gal.card_of_separable irreducible.separable] at hle
  have hpos := Module.finrank_pos (R := ℚ) (M := K)
  have heq : Nat.card (poly ℚ).Gal = Nat.card (Equiv.Perm ((poly ℚ).rootSet K)) := by
    rw [hc, Gal.card_of_separable irreducible.separable]
    change 2 ∣ Module.finrank ℚ K at h2
    change 3 ∣ Module.finrank ℚ K at h3
    change Module.finrank ℚ K ≤ 6 at hle
    change Module.finrank ℚ K = 6
    omega
  exact ⟨(MulEquiv.ofBijective g ((Nat.bijective_iff_injective_and_card g).mpr
    ⟨inj, heq⟩)).trans (Equiv.permCongrHom e)⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem fixed (a : K) : frobenius K p a = a ↔ ∃ n : ℕ, n < p ∧ (n : K) = a := by
  classical
  let f : K[X] := X ^ p - X
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hmem (u : K) : u ∈ f.roots.toFinset ↔ frobenius K p u = u := by
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero hp)]
    simp [IsRoot, frobenius_def, sub_eq_zero]
  have hsub : (range p).image (fun n : ℕ => (n : K)) ⊆ f.roots.toFinset := by
    intro b hb
    obtain ⟨n, _, rfl⟩ := mem_image.mp hb
    exact (hmem _).mpr (map_natCast (frobenius K p) n)
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) ↑(range p) := by
    intro i hi j hj
    exact CharP.natCast_injOn_Iio K p (mem_range.mp hi) (mem_range.mp hj)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn hinj, card_range]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' f).trans_eq (natDegree_X_pow_sub_X hp)))
  rw [← hmem, ← heq]
  simp

theorem square_iff (a : K) (ha : a ^ 2 = 229) :
    (∃ y : ℕ, y ^ 2 % p = 229 % p) ↔ frobenius K p a = a := by
  constructor
  · rintro ⟨y, hy⟩
    have h : (y : K) ^ 2 = 229 := by
      simpa using (CharP.natCast_eq_natCast K p (a := y ^ 2) (b := 229)).mpr hy
    rcases eq_or_eq_neg_of_sq_eq_sq a (y : K) (ha.trans h.symm) with h' | h' <;>
      rw [h'] <;> simp
  · intro h
    obtain ⟨y, _, rfl⟩ := (fixed a).mp h
    exact ⟨y, (CharP.natCast_eq_natCast K p (a := y ^ 2) (b := 229)).mp (by simpa using ha)⟩

theorem count_fixed [DecidableEq K] (x y z : K)
    (hr : ∀ a : K, a ^ 3 + 1 = 4 * a ↔ a = x ∨ a = y ∨ a = z) :
    ((range p).filter fun i => (i^3+1) % p = (4*i) % p).card =
      (({x,y,z} : Finset K).filter fun a => frobenius K p a = a).card := by
  have hmem (i : ℕ) : (i^3+1) % p = (4*i) % p ↔ (i : K) ∈ ({x,y,z} : Finset K) := by
    change i^3+1 ≡ 4*i [MOD p] ↔ _
    rw [← CharP.natCast_eq_natCast K p, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, hr]
    simp
  apply card_bij (fun (i : ℕ) _ => (i : K))
  · intro i hi
    exact mem_filter.mpr ⟨(hmem i).mp (mem_filter.mp hi).2, map_natCast _ _⟩
  · intro i hi j hj
    exact CharP.natCast_injOn_Iio K p (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1)
  · intro a ha
    obtain ⟨ham, haf⟩ := mem_filter.mp ha
    obtain ⟨i, hi, rfl⟩ := (fixed a).mp haf
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, (hmem i).mpr ham⟩, rfl⟩

set_option maxHeartbeats 800000 in
theorem cycles [DecidableEq K] (σ : K →+* K) (x y z : K)
    (hr : ∀ a : K, a ^ 3 + 1 = 4 * a ↔ a = x ∨ a = y ∨ a = z)
    (hd : det x y z ≠ 0) (h2 : (2 : K) ≠ 0) :
    let t := (({x,y,z} : Finset K).filter fun a => σ a = a).card
    (t = 1 ↔ ¬ σ (det x y z) = det x y z) ∧ (t = 0 ∨ t = 1 ∨ t = 3) := by
  have hne : -det x y z ≠ det x y z := by
    intro h
    exact mul_ne_zero h2 hd (by linear_combination -h)
  have hpairs := hd
  simp only [det, mul_ne_zero_iff, sub_ne_zero] at hpairs
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hpairs
  have h (a : K) (ha : a = x ∨ a = y ∨ a = z) : σ a = x ∨ σ a = y ∨ σ a = z := by
    apply (hr _).mp
    simpa only [map_add, map_pow, map_one, map_mul, map_ofNat] using congrArg σ ((hr a).mpr ha)
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hz := h z (by simp)
  have h1 := σ.injective.ne hxy
  have h2' := σ.injective.ne hxz
  have h3 := σ.injective.ne hyz
  have cases :
      (σ x = x ∧ σ y = y ∧ σ z = z) ∨ (σ x = y ∧ σ y = z ∧ σ z = x) ∨
      (σ x = z ∧ σ y = x ∧ σ z = y) ∨ (σ x = x ∧ σ y = z ∧ σ z = y) ∨
      (σ x = z ∧ σ y = y ∧ σ z = x) ∨ (σ x = y ∧ σ y = x ∧ σ z = z) := by
    grind
  have ht : (({x,y,z} : Finset K).filter fun a => σ a = a).card =
      (if σ x = x then 1 else 0) + ((if σ y = y then 1 else 0) + (if σ z = z then 1 else 0)) := by
    rw [card_filter, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
  dsimp only
  rw [ht]
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  all_goals
    first
    | have hs : σ (det x y z) = det x y z := by
        simp only [det, map_mul, map_sub, a, b, c] <;> ring1
      simp [a, b, c, hs, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    | have hs : σ (det x y z) = -det x y z := by
        simp only [det, map_mul, map_sub, a, b, c]; ring1
      simp [a, b, c, hs, hne, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]

theorem modular (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hp229 : p ≠ 229) :
    let t := ((range p).filter fun i => (i^3+1) % p = (4*i) % p).card
    (t = 1 ↔ ¬ ∃ y : ℕ, y^2 % p = 229 % p) ∧ (t=0 ∨ t=1 ∨ t=3) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := (poly (ZMod p)).SplittingField
  obtain ⟨x,y,z,hd,hr⟩ := three (ZMod p)
  have h2 : (2 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_ne_zero_of_ne_of_prime K Nat.prime_two hp2.ne')
  have h229 : (229 : K) ≠ 0 := by
    exact_mod_cast (CharP.cast_ne_zero_of_ne_of_prime K (by norm_num : Nat.Prime 229) hp229)
  have hn : det x y z ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at hd
    exact h229 hd.symm
  dsimp only
  rw [count_fixed (p := p) x y z hr, square_iff (p := p) _ hd]
  exact cycles (frobenius K p) x y z hr hn h2

end
end Cubic229Proof

theorem Conjectures.Goldbach.Cubic229SplittingAndSign : (by
  classical
  exact
    let f : Polynomial ℚ := Polynomial.X^3 - 4*Polynomial.X + 1
    let K := f.SplittingField
    Nonempty ((K ≃ₐ[ℚ] K) ≃* Equiv.Perm (Fin 3)) ∧
    (∃ u : K, u^2=229) ∧
    ∀ p : ℕ, Nat.Prime p → 2 < p → p ≠ 229 →
      let t := ((Finset.range p).filter fun x => (x^3+1) % p=(4*x) % p).card
      (t=1 ↔ ¬ ∃ y : ℕ, y^2 % p=229 % p) ∧ (t=0 ∨ t=1 ∨ t=3)) := by
  exact ⟨Cubic229Proof.rational.1, Cubic229Proof.rational.2, Cubic229Proof.modular⟩
