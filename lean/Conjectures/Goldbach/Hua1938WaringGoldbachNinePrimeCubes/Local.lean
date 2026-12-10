import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachNinePrimeCubes.Basic

open Finset Polynomial Filter
open scoped Pointwise ArithmeticFunction Topology

namespace NinePrimeCubes

noncomputable section

section PrimeResidues

variable {p : ℕ} [Fact p.Prime]

private def unitCubes : Finset (ZMod p) :=
  (univ.erase 0).image fun x => x ^ 3

private theorem mem_unitCubes {a : ZMod p} :
    a ∈ unitCubes ↔ ∃ x : ZMod p, x ≠ 0 ∧ x ^ 3 = a := by
  simp [unitCubes]

private theorem card_cube_fiber_le {A : Finset (ZMod p)} (b : ZMod p) :
    (A.filter (fun x => x ^ 3 = b)).card ≤ 3 := by
  classical
  calc
    _ ≤ (nthRoots 3 b).toFinset.card := by
      apply card_le_card
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide)).mpr (mem_filter.mp hx).2)
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

private theorem card_unitCubes_bound : p - 1 ≤ 3 * (unitCubes (p := p)).card := by
  classical
  let A := (univ : Finset (ZMod p)).erase 0
  let F (b : ZMod p) := A.filter fun x => x ^ 3 = b
  have hcard : A.card = ∑ b ∈ unitCubes, (F b).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  calc
    p - 1 = A.card := by simp [A, card_erase_of_mem, ZMod.card]
    _ = ∑ b ∈ unitCubes, (F b).card := hcard
    _ ≤ ∑ _b ∈ unitCubes (p := p), 3 := sum_le_sum fun b _ => card_cube_fiber_le b
    _ = 3 * (unitCubes (p := p)).card := by simp [mul_comm]

private def unitCubeSumset (s : ℕ) : Finset (ZMod p) :=
  (univ.filter (fun x : Fin s → ZMod p => ∀ i, x i ≠ 0)).image (fun x => ∑ i, x i ^ 3)

private theorem mem_unitCubeSumset {s : ℕ} {a : ZMod p} :
    a ∈ unitCubeSumset s ↔
      ∃ x : Fin s → ZMod p, (∀ i, x i ≠ 0) ∧ (∑ i, x i ^ 3) = a := by
  simp [unitCubeSumset]

private theorem unitCubeSumset_succ (s : ℕ) :
    unitCubeSumset (p := p) (s + 1) = unitCubes + unitCubeSumset s := by
  ext a
  simp only [Finset.mem_add, mem_unitCubes, mem_unitCubeSumset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x 0, hx _, rfl⟩, _, ⟨fun i => x i.succ, fun i => hx _, rfl⟩,
      (Fin.sum_univ_succ (fun i => x i ^ 3)).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨Fin.cons u x, ?_, ?_⟩
    · intro i
      exact Fin.cases hu hx i
    · simp [Fin.sum_univ_succ]

private theorem card_unitCubeSumset_lower (s : ℕ) :
    min p (1 + s * ((unitCubes (p := p)).card - 1)) ≤ (unitCubeSumset (p := p) s).card := by
  have hA : (unitCubes (p := p)).Nonempty := ⟨1, mem_unitCubes.mpr ⟨1, one_ne_zero, by simp⟩⟩
  have hS (r : ℕ) : (unitCubeSumset (p := p) r).Nonempty :=
    ⟨_, mem_unitCubeSumset.mpr ⟨fun _ => 1, fun _ => one_ne_zero, rfl⟩⟩
  induction s with
  | zero => simpa using (min_le_right p 1).trans (card_pos.mpr (hS 0))
  | succ s ih =>
    rw [unitCubeSumset_succ]
    refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hA (hS s))
    have hle := card_pos.mpr hA
    rw [Nat.succ_mul]
    omega

/-- Every residue at an odd prime is the sum of nine cubes of nonzero residues. -/
theorem exists_units_cube_sum_prime (hp2 : p ≠ 2) (a : ZMod p) :
    ∃ x : Fin 9 → ZMod p, (∀ i, x i ≠ 0) ∧ (∑ i, x i ^ 3) = a := by
  classical
  have hA : 2 ≤ (unitCubes (p := p)).card := by
    have h1 : (1 : ZMod p) ∈ unitCubes := mem_unitCubes.mpr ⟨1, one_ne_zero, by simp⟩
    have hn : (-1 : ZMod p) ∈ unitCubes := mem_unitCubes.mpr ⟨-1, neg_ne_zero.mpr one_ne_zero, by ring⟩
    have hne : (1 : ZMod p) ≠ -1 := by
      intro he
      have hz : (2 : ZMod p) = 0 := by linear_combination he
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hp := (Fact.out : p.Prime).two_le
      exact hp2 ((Nat.le_of_dvd (by decide) hd).antisymm hp)
    have hsubset : ({1, -1} : Finset (ZMod p)) ⊆ unitCubes := by simp [insert_subset_iff, h1, hn]
    simpa [hne] using card_le_card hsubset
  have hbound := card_unitCubes_bound (p := p)
  have hlast : p ≤ 1 + 9 * ((unitCubes (p := p)).card - 1) := by omega
  have hcard := card_unitCubeSumset_lower (p := p) 9
  rw [min_eq_left hlast] at hcard
  have he : unitCubeSumset (p := p) 9 = univ := by
    apply eq_univ_of_card
    simpa only [ZMod.card] using hcard.antisymm' (by
      simpa only [ZMod.card] using card_le_univ (unitCubeSumset (p := p) 9))
  exact mem_unitCubeSumset.mp (he ▸ mem_univ a)

end PrimeResidues

/-- Every residue modulo nine is a sum of nine cubes of units. -/
theorem exists_units_cube_sum_mod_nine (a : ZMod 9) :
    ∃ x : Fin 9 → ZMod 9, (∀ i, IsUnit (x i)) ∧ (∑ i, x i ^ 3) = a := by
  classical
  let j := (5 * a).val
  have hj : j < 9 := (5 * a).val_lt
  let x : Fin 9 → ZMod 9 := fun i => if i.val < j then 1 else -1
  refine ⟨x, ?_, ?_⟩
  · intro i
    dsimp only [x]
    split <;> simp
  · have hcube (i : Fin 9) : x i ^ 3 = (if i.val < j then 1 else 0) * 2 - 1 := by
      dsimp only [x]
      split <;> ring
    simp_rw [hcube]
    rw [sum_sub_distrib, ← sum_mul]
    have hones : (∑ i : Fin 9, if i.val < j then (1 : ZMod 9) else 0) = (j : ZMod 9) := by
      rw [← sum_filter]
      simp [Fin.card_filter_val_lt, Nat.min_eq_right hj.le]
    rw [hones]
    have hcast : (j : ZMod 9) = 5 * a := ZMod.natCast_zmod_val _
    rw [hcast]
    have h9 : ((9 : ℕ) : ZMod 9) = 0 := by decide
    have h10 : (10 : ZMod 9) = 1 := by decide
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_one, h9, sub_zero]
    calc
      5 * a * 2 = 10 * a := by ring
      _ = a := by rw [h10, one_mul]

/-- Odd targets have a representation by nine unit cubes modulo two. -/
theorem exists_units_cube_sum_mod_two (n : ℕ) (hn : Nat.mod n 2 = 1) :
    ∃ x : Fin 9 → ZMod 2, (∀ i, IsUnit (x i)) ∧ (∑ i, x i ^ 3) = n := by
  refine ⟨fun _ => 1, fun _ => isUnit_one, ?_⟩
  have h : (n : ZMod 2) = ((1 : ℕ) : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' n 1 2).mpr hn
  rw [h]
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_one]
  decide

/-- The complete cubic exponential sum over the reduced residue system. -/
def unitGauss (q a : ℕ) : ℂ :=
  ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
    phase ((a : ℝ) / (q : ℝ) * (r : ℝ) ^ 3)

/-- Normalized contribution of a single frequency. -/
def normalizedFrequency (q n a : ℕ) : ℂ :=
  (unitGauss q a / (q.totient : ℂ)) ^ 9 * phase (-(a : ℝ) * (n : ℝ) / (q : ℝ))

/-- Contribution of the primitive frequencies of a given denominator. -/
def singularTerm (q n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), normalizedFrequency q n a

@[simp] theorem singularTerm_one (n : ℕ) : singularTerm 1 n = 1 := by
  simp [singularTerm, normalizedFrequency, unitGauss]

/-- The same cubic sum expressed through the standard character of the residue ring. -/
def unitGaussChar {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 3)

theorem stdAddChar_eq_phase {q : ℕ} [NeZero q] (m : ℤ) :
    ZMod.stdAddChar (m : ZMod q) = phase ((m : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe, phase]
  push_cast
  congr 1
  ring

private theorem stdAddChar_nat_cube {q : ℕ} [NeZero q] (a r : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q) ^ 3) = phase ((a : ℝ) / q * (r : ℝ) ^ 3) := by
  rw [show (a : ZMod q) * (r : ZMod q) ^ 3 =
    (((a : ℤ) * (r : ℤ) ^ 3 : ℤ) : ZMod q) by simp, stdAddChar_eq_phase]
  push_cast
  congr 1
  ring

theorem unitGauss_eq_char {q : ℕ} [NeZero q] (a : ℕ) :
    unitGauss q a = unitGaussChar (a : ZMod q) := by
  classical
  symm
  unfold unitGauss unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (u : ZMod q).val_lt, ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro r hr
    obtain ⟨hr, hcop⟩ := mem_filter.mp hr
    refine ⟨ZMod.unitOfCoprime r hcop, mem_univ _, ?_⟩
    exact ZMod.val_natCast_of_lt (mem_range.mp hr)
  · intro u _
    simpa only [ZMod.natCast_zmod_val] using stdAddChar_nat_cube (q := q) a (u : ZMod q).val

/-- Ordered representations of a residue by nine cubes of units. -/
def unitCubeCount {q : ℕ} [NeZero q] (n : ZMod q) : ℕ :=
  (univ.filter (fun x : Fin 9 → (ZMod q)ˣ => ∑ i, (x i : ZMod q) ^ 3 = n)).card

theorem unitCubeCount_pos {q : ℕ} [NeZero q] {n : ZMod q}
    (h : ∃ x : Fin 9 → ZMod q, (∀ i, IsUnit (x i)) ∧ (∑ i, x i ^ 3) = n) :
    0 < unitCubeCount n := by
  obtain ⟨x, hx, hsum⟩ := h
  apply card_pos.mpr
  exact ⟨fun i => (hx i).unit, mem_filter.mpr ⟨mem_univ _, by simpa using hsum⟩⟩

/-- Complete Fourier inversion for the unit cube count. -/
theorem unitCubeCount_fourier {q : ℕ} [NeZero q] (n : ZMod q) :
    ∑ a : ZMod q, unitGaussChar a ^ 9 * ZMod.stdAddChar (-(a * n)) =
      (q : ℂ) * unitCubeCount n := by
  classical
  have hprod (a : ZMod q) (t : Finset (Fin 9)) (x : Fin 9 → (ZMod q)ˣ) :
      ∏ i ∈ t, ZMod.stdAddChar (a * (x i : ZMod q) ^ 3) =
        ZMod.stdAddChar (a * ∑ i ∈ t, (x i : ZMod q) ^ 3) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => rw [prod_insert hi, sum_insert hi, mul_add, AddChar.map_add_eq_mul, ih]
  simp_rw [unitGaussChar, Fintype.sum_pow, sum_mul, hprod,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, sub_eq_zero]
  rw [unitCubeCount, ← nsmul_eq_mul', ← sum_const, sum_filter]
  simp [apply_ite]

private theorem normalizedFrequency_scale {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (n a : ℕ) :
    normalizedFrequency (g * d) n (g * a) = normalizedFrequency d n a := by
  classical
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (g * d) := ⟨(Nat.mul_pos hg hd).ne'⟩
  let hdiv : d ∣ g * d := dvd_mul_left d g
  let f := ZMod.unitsMap hdiv
  have hsur := ZMod.unitsMap_surjective hdiv
  let F (u : (ZMod d)ˣ) := ((univ : Finset (ZMod (g * d))ˣ).filter fun x => f x = u)
  let K := (F 1).card
  have hcard (u : (ZMod d)ˣ) : (F u).card = K := by
    have h := MonoidHom.card_fiber_eq_of_mem_range f (hsur u) ⟨1, map_one f⟩
    simpa [Nat.card_eq_fintype_card, F, K] using h
  have htot : (g * d).totient = d.totient * K := by
    have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
      (f := f) (fun x _ => mem_univ (f x))
    change (univ : Finset (ZMod (g * d))ˣ).card = ∑ u, (F u).card at h
    simpa only [hcard, card_univ, ZMod.card_units_eq_totient, sum_const, smul_eq_mul] using h
  have hK : (K : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr fun h =>
      (Nat.totient_pos.mpr (Nat.mul_pos hg hd)).ne' (by simp [htot, h])
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hchar (x : (ZMod (g * d))ˣ) :
      ZMod.stdAddChar (((g * a : ℕ) : ZMod (g * d)) * (x : ZMod (g * d)) ^ 3) =
        ZMod.stdAddChar ((a : ZMod d) * ((f x) : ZMod d) ^ 3) := by
    let r := (x : ZMod (g * d)).val
    have hr : (r : ZMod (g * d)) = x := ZMod.natCast_zmod_val _
    have hr' : (r : ZMod d) = (f x : ZMod d) := by
      exact (map_natCast (ZMod.castHom hdiv (ZMod d)) r).symm.trans
        (congrArg (ZMod.castHom hdiv (ZMod d)) hr)
    rw [← hr, ← hr', stdAddChar_nat_cube, stdAddChar_nat_cube]
    push_cast
    rw [mul_div_mul_left _ _ hgR]
  have hgauss : unitGauss (g * d) (g * a) = (K : ℂ) * unitGauss d a := by
    rw [unitGauss_eq_char, unitGauss_eq_char]
    unfold unitGaussChar
    simp_rw [hchar]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun x _ => mem_univ (f x))]
    change (∑ u, ∑ x ∈ F u, ZMod.stdAddChar ((a : ZMod d) * ((f x) : ZMod d) ^ 3)) = _
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    calc
      _ = ∑ _x ∈ F u, ZMod.stdAddChar ((a : ZMod d) * (u : ZMod d) ^ 3) := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  rw [normalizedFrequency, normalizedFrequency, hgauss, htot, Nat.cast_mul, mul_comm (d.totient : ℂ),
    mul_div_mul_left _ _ hK]
  congr 2
  push_cast
  rw [show -(g * (a : ℝ)) * n = g * (-(a : ℝ) * n) by ring, mul_div_mul_left _ _ hgR]

private theorem sum_frequency_gcd {g d : ℕ} (hg : 0 < g) (hd : 0 < d) (n : ℕ) :
    ∑ a ∈ (range (g * d)).filter (fun a => (g * d).gcd a = g), normalizedFrequency (g * d) n a =
      singularTerm d n := by
  symm
  unfold singularTerm
  refine sum_bij (fun a _ => g * a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hlt, hcop⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hg).mpr (mem_range.mp hlt)), ?_⟩
    rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hg he
  · intro b hb
    obtain ⟨hbl, hgcd⟩ := mem_filter.mp hb
    have hbdiv : g ∣ b := hgcd ▸ Nat.gcd_dvd_right (g * d) b
    obtain ⟨a, rfl⟩ := hbdiv
    rw [Nat.gcd_mul_left, Nat.mul_eq_left hg.ne'] at hgcd
    exact ⟨a, mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hg).mp (mem_range.mp hbl)),
      Nat.Coprime.symm hgcd⟩, rfl⟩
  · intro a _
    exact (normalizedFrequency_scale hg hd n a).symm

/-- The normalized Fourier count is the divisor sum of the primitive terms. -/
theorem sum_divisors_singularTerm {q : ℕ} [NeZero q] (n : ℕ) :
    ∑ d ∈ q.divisors, singularTerm d n = (q : ℂ) * unitCubeCount (n : ZMod q) / (q.totient : ℂ) ^ 9 := by
  classical
  have htot : ∑ a ∈ range q, normalizedFrequency q n a =
      (q : ℂ) * unitCubeCount (n : ZMod q) / (q.totient : ℂ) ^ 9 := by
    rw [← unitCubeCount_fourier, sum_div]
    symm
    refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr a.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective q h) ?_ ?_
    · intro a ha
      exact ⟨(a : ZMod q), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
    · intro a _
      rw [normalizedFrequency, unitGauss_eq_char, ZMod.natCast_zmod_val, div_pow]
      rw [show -(a * (n : ZMod q)) = ((-((a.val : ℤ) * (n : ℤ)) : ℤ) : ZMod q) by simp,
        stdAddChar_eq_phase]
      push_cast
      ring_nf
  rw [← htot, ← Nat.sum_div_divisors q (fun d => singularTerm d n)]
  have hf : ∀ a ∈ range q, q.gcd a ∈ q.divisors := fun a _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne q⟩
  rw [← sum_fiberwise_of_maps_to hf (normalizedFrequency q n)]
  apply sum_congr rfl
  intro g hg
  obtain ⟨d, hqd⟩ := Nat.dvd_of_mem_divisors hg
  have hg' := Nat.pos_of_mem_divisors hg
  subst q
  rw [Nat.mul_div_cancel_left _ hg']
  exact (sum_frequency_gcd hg' (Nat.pos_of_mul_pos_left (NeZero.pos (g * d))) n).symm

section PrimeGauss

variable {p : ℕ} [Fact p.Prime]

private theorem unitGaussChar_eq_erase (a : ZMod p) :
    unitGaussChar a = ∑ x ∈ univ.erase 0, ZMod.stdAddChar (a * x ^ 3) := by
  classical
  unfold unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro x hx
    exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩

private theorem unitGaussChar_parseval_le :
    ∑ a : ZMod p, Complex.normSq (unitGaussChar a) ≤ 3 * (p : ℝ) * ((p : ℝ) - 1) := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  let ψ := ZMod.stdAddChar (N := p)
  have hS : S.card = p - 1 := by simp [S, card_erase_of_mem, ZMod.card]
  have hSreal : (S.card : ℝ) = (p : ℝ) - 1 := by
    rw [hS, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  have hnorm (a : ZMod p) : (Complex.normSq (unitGaussChar a) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ψ (a * (y ^ 3 - x ^ 3)) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, unitGaussChar_eq_erase]
    simp only [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hinner (x : ZMod p) :
      ∑ y ∈ S, ∑ a : ZMod p, ψ (a * (y ^ 3 - x ^ 3)) =
        (p : ℂ) * (S.filter (fun y => y ^ 3 = x ^ 3)).card := by
    dsimp only [ψ]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, sub_eq_zero]
    push_cast
    rw [sum_ite, sum_const, sum_const_zero, add_zero]
    simp [nsmul_eq_mul, mul_comm]
  have hiden : ∑ a : ZMod p, Complex.normSq (unitGaussChar a) =
      ∑ x ∈ S, (p : ℝ) * (S.filter (fun y => y ^ 3 = x ^ 3)).card := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hnorm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm, hinner]
  rw [hiden]
  calc
    _ ≤ ∑ _x ∈ S, (p : ℝ) * 3 := by
      apply sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_cube_fiber_le (A := S) (x ^ 3))
        (Nat.cast_nonneg p)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hSreal]; ring

private theorem unitGaussChar_mul_cube (a c : ZMod p) (hc : c ≠ 0) :
    unitGaussChar (a * c ^ 3) = unitGaussChar a := by
  classical
  rw [unitGaussChar_eq_erase, unitGaussChar_eq_erase]
  refine sum_bij (fun x _ => c * x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_erase.mpr ⟨mul_ne_zero hc (mem_erase.mp hx).1, mem_univ _⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ hc h
  · intro y hy
    refine ⟨c⁻¹ * y, mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hc) (mem_erase.mp hy).1,
      mem_univ _⟩, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · intro x _
    rw [mul_pow, mul_assoc]

/-- A cubic sum at a nonzero frequency has square-root cancellation at each prime. -/
theorem norm_unitGaussChar_prime_le (a : ZMod p) (ha : a ≠ 0) :
    ‖unitGaussChar a‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  classical
  let H := unitCubes (p := p)
  let B := H.image fun x => a * x
  have hcard : B.card = H.card := card_image_of_injective _ (mul_right_injective₀ ha)
  have hinv (b : ZMod p) (hb : b ∈ B) : unitGaussChar b = unitGaussChar a := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, rfl⟩ := mem_unitCubes.mp hc
    exact unitGaussChar_mul_cube a x hx
  have hsum : (H.card : ℝ) * Complex.normSq (unitGaussChar a) =
      ∑ b ∈ B, Complex.normSq (unitGaussChar b) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun b hb => congrArg Complex.normSq (hinv b hb).symm
  have hle : (H.card : ℝ) * Complex.normSq (unitGaussChar a) ≤
      3 * (p : ℝ) * ((p : ℝ) - 1) := by
    rw [hsum]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ B) ?_) unitGaussChar_parseval_le
    exact fun b _ _ => Complex.normSq_nonneg _
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hHp : (p : ℝ) - 1 ≤ 3 * (H.card : ℝ) := by
    have hh : ((p - 1 : ℕ) : ℝ) ≤ ((3 * H.card : ℕ) : ℝ) := by
      exact Nat.cast_le.mpr (card_unitCubes_bound (p := p))
    simpa only [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] using hh
  have hsq : Complex.normSq (unitGaussChar a) ≤ 9 * (p : ℝ) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hp)).mp
    calc
      _ ≤ (3 * (H.card : ℝ)) * Complex.normSq (unitGaussChar a) :=
        mul_le_mul_of_nonneg_right hHp (Complex.normSq_nonneg _)
      _ = 3 * ((H.card : ℝ) * Complex.normSq (unitGaussChar a)) := by ring
      _ ≤ _ := by nlinarith only [hle]
  rw [Complex.normSq_eq_norm_sq] at hsq
  have hs : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith only [hs, hsq, norm_nonneg (unitGaussChar a), Real.sqrt_nonneg (p : ℝ)]

theorem norm_unitGauss_prime_le {a : ℕ} (ha : Nat.Coprime a p) :
    ‖unitGauss p a‖ ≤ 3 * Real.sqrt (p : ℝ) := by
  rw [unitGauss_eq_char]
  apply norm_unitGaussChar_prime_le
  rwa [ne_eq, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm]

end PrimeGauss

section PrimePowers

variable {p : ℕ} [Fact p.Prime]

private theorem unitGaussChar_eq_filter {q : ℕ} [NeZero q] (a : ZMod q) :
    unitGaussChar a = ∑ x ∈ univ.filter IsUnit, ZMod.stdAddChar (a * x ^ 3) := by
  classical
  unfold unitGaussChar
  refine sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, u.isUnit⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro x hx
    exact ⟨(mem_filter.mp hx).2.unit, mem_univ _, (mem_filter.mp hx).2.unit_spec⟩

private theorem isUnit_iff_reduce_ne_zero {k : ℕ} (hk : 0 < k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast,
    ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hk, ne_eq, ZMod.natCast_eq_zero_iff]

private theorem stdAddChar_place {k : ℕ} (x : ZMod (p ^ (k + 1))) :
    ZMod.stdAddChar (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * x) =
      ZMod.stdAddChar (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x) := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul]
  have hphase {m : ℕ} [NeZero m] (j : ℕ) :
      ZMod.stdAddChar (j : ZMod m) = phase ((j : ℝ) / m) := by
    simpa only [Int.cast_natCast] using (stdAddChar_eq_phase (q := m) (j : ℤ))
  rw [hphase, hphase]
  push_cast
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_succ (p : ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hp)]

private theorem unitGaussChar_eq_zero_of_shift {k : ℕ}
    (a s c : ZMod (p ^ (k + 1))) (ha : IsUnit a)
    (hs : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) s = 0)
    (hc : ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) c ≠ 0)
    (hbin : ∀ (j : ℕ) (x : ZMod (p ^ (k + 1))),
      (x + (j : ZMod (p ^ (k + 1))) * s) ^ 3 = x ^ 3 +
        ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((j : ZMod (p ^ (k + 1))) * c * x ^ 2)) :
    unitGaussChar a = 0 := by
  classical
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  let ψ := ZMod.stdAddChar (N := p ^ (k + 1))
  let S := (univ : Finset (ZMod (p ^ (k + 1)))).filter IsUnit
  let shift (j : ZMod p) : ZMod (p ^ (k + 1)) := (j.val : ZMod (p ^ (k + 1))) * s
  have hr (j : ZMod p) : red (shift j) = 0 := by
    change red ((j.val : ZMod (p ^ (k + 1))) * s) = 0
    rw [map_mul, hs, mul_zero]
  have hunit (j : ZMod p) (x : ZMod (p ^ (k + 1))) :
      IsUnit (x + shift j) ↔ IsUnit x := by
    rw [isUnit_iff_reduce_ne_zero (Nat.succ_pos k), isUnit_iff_reduce_ne_zero (Nat.succ_pos k), map_add]
    change red x + red (shift j) ≠ 0 ↔ red x ≠ 0
    rw [hr, add_zero]
  have htranslate (j : ZMod p) : (∑ x ∈ S, ψ (a * (x + shift j) ^ 3)) = unitGaussChar a := by
    rw [unitGaussChar_eq_filter]
    refine sum_bij (fun x _ => x + shift j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (hunit j x).2 (mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact add_right_cancel h
    · intro y hy
      have he : y - shift j + shift j = y := sub_add_cancel _ _
      refine ⟨y - shift j, mem_filter.mpr ⟨mem_univ _, (hunit j _).1 ?_⟩, he⟩
      rw [he]
      exact (mem_filter.mp hy).2
  have hterm (x : ZMod (p ^ (k + 1))) (j : ZMod p) :
      ψ (a * (x + shift j) ^ 3) = ψ (a * x ^ 3) *
        ZMod.stdAddChar (j * (red a * red c * (red x) ^ 2)) := by
    change ψ (a * (x + (j.val : ZMod (p ^ (k + 1))) * s) ^ 3) = _
    rw [hbin, mul_add, AddChar.map_add_eq_mul]
    congr 1
    rw [show a * (((p ^ k : ℕ) : ZMod (p ^ (k + 1))) *
      ((j.val : ZMod (p ^ (k + 1))) * c * x ^ 2)) =
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) * ((j.val : ZMod (p ^ (k + 1))) * (a * c * x ^ 2)) by ring,
      stdAddChar_place]
    change ZMod.stdAddChar (red ((j.val : ZMod (p ^ (k + 1))) * (a * c * x ^ 2))) = _
    apply congrArg (fun z : ZMod p => ZMod.stdAddChar z)
    simp only [map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val]
  have hzero (x : ZMod (p ^ (k + 1))) (hx : x ∈ S) :
      ∑ j : ZMod p, ψ (a * (x + shift j) ^ 3) = 0 := by
    simp_rw [hterm]
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
      ite_eq_right (mul_ne_zero (mul_ne_zero ((isUnit_iff_reduce_ne_zero (Nat.succ_pos k) a).mp ha) hc)
        (pow_ne_zero _ ((isUnit_iff_reduce_ne_zero (Nat.succ_pos k) x).mp (mem_filter.mp hx).2))),
      Nat.cast_zero, mul_zero]
  have he : (p : ℂ) * unitGaussChar a = 0 := by
    calc
      _ = ∑ _j : ZMod p, unitGaussChar a := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod p, ∑ x ∈ S, ψ (a * (x + shift j) ^ 3) := by simp_rw [htranslate]
      _ = ∑ x ∈ S, ∑ j : ZMod p, ψ (a * (x + shift j) ^ 3) := sum_comm
      _ = 0 := sum_eq_zero hzero
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

private theorem unitGaussChar_prime_pow_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (hk3 : p ≠ 3 ∨ 2 ≤ k) (a : ZMod (p ^ (k + 1))) (ha : IsUnit a) :
    unitGaussChar a = 0 := by
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  by_cases hp3 : p = 3
  · have hk2 : 2 ≤ k := hk3.resolve_left (not_not_intro hp3)
    let s := ((p ^ (k - 1) : ℕ) : ZMod (p ^ (k + 1)))
    have hs : red s = 0 := by
      change red ((p ^ (k - 1) : ℕ) : ZMod (p ^ (k + 1))) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    have hcoeff : 3 * s = ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
      change ((3 : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ (k + 1))) = _
      rw [← Nat.cast_mul, ← hp3, ← pow_succ', Nat.sub_add_cancel hk]
    have hs2 : 3 * s ^ 2 = 0 := by
      change ((3 : ℕ) : ZMod (p ^ (k + 1))) * ((p ^ (k - 1) : ℕ) : ZMod (p ^ (k + 1))) ^ 2 = 0
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← hp3, ← pow_mul, ← pow_succ',
        ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    have hs3 : s ^ 3 = 0 := by
      dsimp only [s]
      rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    refine unitGaussChar_eq_zero_of_shift a s 1 ha hs (by simp) fun j x => ?_
    calc
      _ = x ^ 3 + (3 * s) * (j * x ^ 2) + (3 * s ^ 2) * (j ^ 2 * x) + s ^ 3 * j ^ 3 := by ring
      _ = _ := by rw [hcoeff, hs2, hs3]; simp
  · let s := ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))
    have hs : red s = 0 := by
      change red ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self p (by omega)
    have hc : red 3 ≠ 0 := by
      change red ((3 : ℕ) : ZMod (p ^ (k + 1))) ≠ 0
      rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h => hp3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
    have hs2 : s ^ 2 = 0 := by
      dsimp only [s]
      rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    have hs3 : s ^ 3 = 0 := by
      rw [show s ^ 3 = s ^ 2 * s by ring, hs2, zero_mul]
    refine unitGaussChar_eq_zero_of_shift a s 3 ha hs hc fun j x => ?_
    calc
      _ = x ^ 3 + s * (j * 3 * x ^ 2) + s ^ 2 * (3 * j ^ 2 * x) + s ^ 3 * j ^ 3 := by ring
      _ = _ := by rw [hs2, hs3]; simp [s]

/-- Primitive cubic sums vanish beyond the first power, or second power at three. -/
theorem unitGauss_prime_pow_eq_zero {k a : ℕ} (hk : 2 ≤ k) (hk3 : p ≠ 3 ∨ 3 ≤ k)
    (ha : Nat.Coprime a (p ^ k)) : unitGauss (p ^ k) a = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [unitGauss_eq_char]
  exact unitGaussChar_prime_pow_eq_zero (by omega) (by omega) _ (ZMod.isUnit_iff_coprime _ _ |>.mpr ha)

theorem singularTerm_prime_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) (hk3 : p ≠ 3 ∨ 3 ≤ k) (n : ℕ) :
    singularTerm (p ^ k) n = 0 := by
  unfold singularTerm
  refine sum_eq_zero fun a ha => ?_
  simp [normalizedFrequency, unitGauss_prime_pow_eq_zero hk hk3 (mem_filter.mp ha).2]

end PrimePowers

/-- Maximum exponent that can contribute a primitive term at a prime. -/
def primePowerCutoff (p : ℕ) : ℕ := if p = 3 then 2 else 1

/-- The local factor obtained by summing the terms up to the prime-power cutoff. -/
def cubeLocalFactor (p n : ℕ) : ℂ :=
  ∑ j ∈ range (primePowerCutoff p + 1), singularTerm (p ^ j) n

theorem singularTerm_prime_pow_eq_zero_of_cutoff {p k : ℕ} [Fact p.Prime]
    (hk : primePowerCutoff p < k) (n : ℕ) : singularTerm (p ^ k) n = 0 := by
  unfold primePowerCutoff at hk
  split at hk <;> exact singularTerm_prime_pow_eq_zero (by omega) (by omega) n

theorem summable_singularTerm_prime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Summable (fun j : ℕ => singularTerm (p ^ j) n) := by
  apply summable_of_ne_finset_zero (s := range (primePowerCutoff p + 1))
  intro j hj
  exact singularTerm_prime_pow_eq_zero_of_cutoff (by rw [mem_range] at hj; omega) n

theorem cubeLocalFactor_eq_tsum {p : ℕ} [Fact p.Prime] (n : ℕ) :
    cubeLocalFactor p n = ∑' j : ℕ, singularTerm (p ^ j) n := by
  symm
  apply tsum_eq_sum
  intro j hj
  exact singularTerm_prime_pow_eq_zero_of_cutoff (by rw [mem_range] at hj; omega) n

theorem cubeLocalFactor_eq_add {p : ℕ} (hp3 : p ≠ 3) (n : ℕ) :
    cubeLocalFactor p n = 1 + singularTerm p n := by
  simp [cubeLocalFactor, primePowerCutoff, hp3, sum_range_succ]

theorem cubeLocalFactor_eq_count {p : ℕ} [Fact p.Prime] (n : ℕ) :
    cubeLocalFactor p n = ((p ^ primePowerCutoff p : ℕ) : ℂ) *
      unitCubeCount (n : ZMod (p ^ primePowerCutoff p)) /
        (((p ^ primePowerCutoff p).totient : ℕ) : ℂ) ^ 9 := by
  unfold cubeLocalFactor
  exact (Nat.sum_divisors_prime_pow (k := primePowerCutoff p) (f := fun d => singularTerm d n)
    (Fact.out : p.Prime)).symm.trans (sum_divisors_singularTerm n)

theorem cubeLocalFactor_im {p : ℕ} [Fact p.Prime] (n : ℕ) : (cubeLocalFactor p n).im = 0 := by
  rw [cubeLocalFactor_eq_count]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_im]

private theorem nat_unitCubeCount_congr {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) (n : ℕ) :
    unitCubeCount (n : ZMod u) = unitCubeCount (n : ZMod v) := by
  subst v
  rfl

private theorem unitCubeCount_prime_cutoff_pos {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : Nat.mod n 2 = 1) :
    0 < unitCubeCount (n : ZMod (p ^ primePowerCutoff p)) := by
  by_cases h3 : p = 3
  · subst p
    exact unitCubeCount_pos (exists_units_cube_sum_mod_nine (n : ZMod 9))
  · have he : p ^ primePowerCutoff p = p := by simp [primePowerCutoff, h3]
    rw [nat_unitCubeCount_congr he n]
    by_cases h2 : p = 2
    · subst p
      exact unitCubeCount_pos (exists_units_cube_sum_mod_two n hn)
    · obtain ⟨x, hx, hsum⟩ := exists_units_cube_sum_prime h2 (n : ZMod p)
      exact unitCubeCount_pos ⟨x, fun i => isUnit_iff_ne_zero.mpr (hx i), hsum⟩

/-- A uniform, target-independent positive lower bound for each local factor. -/
theorem cubeLocalFactor_re_lower {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : Nat.mod n 2 = 1) :
    1 / (p : ℝ) ^ 18 ≤ (cubeLocalFactor p n).re := by
  rw [cubeLocalFactor_eq_count]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_re]
  let q := p ^ primePowerCutoff p
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqle : q ≤ p ^ 2 := by
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    unfold primePowerCutoff
    split <;> decide
  have hden : (q.totient : ℝ) ^ 9 ≤ (p : ℝ) ^ 18 := by
    have hb : (q.totient : ℝ) ≤ (p : ℝ) ^ 2 := by
      exact_mod_cast (Nat.totient_le q).trans hqle
    calc
      _ ≤ ((p : ℝ) ^ 2) ^ 9 := pow_le_pow_left₀ hφ.le hb _
      _ = _ := by rw [← pow_mul]
  have hcnt := unitCubeCount_prime_cutoff_pos (p := p) hn
  calc
    _ ≤ 1 / (q.totient : ℝ) ^ 9 := one_div_le_one_div_of_le (pow_pos hφ _) hden
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hφ.le _)
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (by exact_mod_cast hcnt)

section SingularSeries

open scoped ComplexOrder

theorem unitCubeCount_mul {u v : ℕ} [NeZero u] [NeZero v] (h : u.Coprime v) (n : ℕ) :
    unitCubeCount (n : ZMod (u * v)) =
      unitCubeCount (n : ZMod u) * unitCubeCount (n : ZMod v) := by
  classical
  let crt := ZMod.chineseRemainder h
  let e := (Units.mapEquiv crt.toMulEquiv).trans MulEquiv.prodUnits
  let Sol (R : Type) [CommSemiring R] := {x : Fin 9 → Rˣ // ∑ i, (x i : R) ^ 3 = n}
  have mapSol {R T : Type} [CommSemiring R] [CommSemiring T]
      (f : R →+* T) (x : Sol R) : ∑ i, f (x.val i : R) ^ 3 = n := by
    simpa only [map_sum, map_pow, map_natCast] using congrArg f x.property
  have he (x : (ZMod (u * v))ˣ) :
      ((↑(e x).1 : ZMod u), (↑(e x).2 : ZMod v)) = crt (↑x : ZMod (u * v)) := rfl
  have he' (x : (ZMod u)ˣ × (ZMod v)ˣ) :
      crt (↑(e.symm x) : ZMod (u * v)) = (↑x.1, ↑x.2) := by
    rw [← he, MulEquiv.apply_symm_apply]
  let solEquiv : Sol (ZMod (u * v)) ≃ Sol (ZMod u) × Sol (ZMod v) := {
    toFun := fun x =>
      (⟨fun i => (e (x.val i)).1, mapSol ((RingHom.fst _ _).comp crt.toRingHom) x⟩,
       ⟨fun i => (e (x.val i)).2, mapSol ((RingHom.snd _ _).comp crt.toRingHom) x⟩)
    invFun := fun (x, y) => ⟨fun i => e.symm (x.val i, y.val i), by
      apply crt.injective
      simp only [map_sum, map_pow, he', map_natCast]
      apply Prod.ext
      · simpa [Prod.fst_sum] using x.property
      · simpa [Prod.snd_sum] using y.property⟩
    left_inv := fun x => by
      apply Subtype.ext
      funext i
      exact e.symm_apply_apply (x.val i)
    right_inv := fun (x, y) => by
      apply Prod.ext <;> apply Subtype.ext <;> funext i
      · exact congrArg Prod.fst (e.apply_symm_apply (x.val i, y.val i))
      · exact congrArg Prod.snd (e.apply_symm_apply (x.val i, y.val i)) }
  simpa only [Sol, Fintype.card_prod, Fintype.card_subtype, unitCubeCount] using
    Fintype.card_congr solEquiv

def singularCoefficient (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q => singularTerm q n, by simp [singularTerm]⟩

theorem isMultiplicative_singularCoefficient (n : ℕ) :
    (singularCoefficient n).IsMultiplicative := by
  let A := singularCoefficient n
  let F := (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * A
  have hF {q : ℕ} [NeZero q] :
      F q = (q : ℂ) * unitCubeCount (n : ZMod q) / (q.totient : ℂ) ^ 9 := by
    rw [show F q = ∑ d ∈ q.divisors, A d from ArithmeticFunction.coe_zeta_mul_apply]
    exact sum_divisors_singularTerm n
  have hFmul : F.IsMultiplicative := by
    constructor
    · rw [show F 1 = ∑ d ∈ (1 : ℕ).divisors, A d from ArithmeticFunction.coe_zeta_mul_apply]
      simp [A, singularCoefficient]
    · intro u v huv
      obtain rfl | hu := Nat.eq_zero_or_pos u
      · simp
      obtain rfl | hv := Nat.eq_zero_or_pos v
      · simp
      let _ : NeZero u := ⟨hu.ne'⟩
      let _ : NeZero v := ⟨hv.ne'⟩
      rw [hF, hF, hF, unitCubeCount_mul huv, Nat.totient_mul huv, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul, mul_pow]
      ring
  have hA : A = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * F := by
    simp only [F, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  change A.IsMultiplicative
  rw [hA]
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.mul hFmul

private theorem card_coprime (q : ℕ) :
    ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
  simp [Nat.totient, Nat.coprime_comm]

theorem norm_unitGauss_le_totient (q a : ℕ) : ‖unitGauss q a‖ ≤ (q.totient : ℝ) := by
  unfold unitGauss
  exact (norm_sum_le _ _).trans_eq (by simp [norm_phase, card_coprime])

theorem norm_singularTerm_le (q n : ℕ) : ‖singularTerm q n‖ ≤ (q : ℝ) := by
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp [singularTerm]
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  calc
    _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖normalizedFrequency q n a‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ (range q).filter (fun a => Nat.Coprime a q), (1 : ℝ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [normalizedFrequency, norm_mul, norm_pow, norm_div, norm_phase, mul_one,
        Complex.norm_natCast, ← one_pow 9]
      exact pow_le_pow_left₀ (by positivity) ((div_le_one ht).mpr (norm_unitGauss_le_totient q a)) 9
    _ = (q.totient : ℝ) := by simp [card_coprime]
    _ ≤ _ := by exact_mod_cast Nat.totient_le q

theorem norm_singularTerm_prime_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ‖singularTerm p n‖ ≤ (3 : ℝ) ^ 9 * 2 ^ 8 / (p : ℝ) ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  let d : ℝ := (p : ℝ) - 1
  have hd : 0 < d := by dsimp [d]; linarith
  have htot : (p.totient : ℝ) = d := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hpow : (Real.sqrt (p : ℝ)) ^ 9 ≤ (p : ℝ) ^ 5 := by
    have hsqrt : Real.sqrt (p : ℝ) ≤ p := Real.sqrt_le_iff.mpr
      ⟨hp0.le, by nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp1)]⟩
    rw [show (9 : ℕ) = 2 * 4 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt hp0.le, pow_succ]
    exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
  calc
    _ ≤ ∑ a ∈ (range p).filter (fun a => Nat.Coprime a p), ‖normalizedFrequency p n a‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ (range p).filter (fun a => Nat.Coprime a p), (3 * Real.sqrt (p : ℝ) / d) ^ 9 := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [normalizedFrequency, norm_mul, norm_pow, norm_div, norm_phase, mul_one,
        Complex.norm_natCast, htot]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (norm_unitGauss_prime_le (mem_filter.mp ha).2) hd.le) 9
    _ = d * (3 * Real.sqrt (p : ℝ) / d) ^ 9 := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_coprime, htot]
    _ = 3 ^ 9 * (Real.sqrt (p : ℝ)) ^ 9 / d ^ 8 := by
      field_simp
    _ ≤ 3 ^ 9 * (p : ℝ) ^ 5 / ((p : ℝ) / 2) ^ 8 := by
      have hd' : (p : ℝ) / 2 ≤ d := by dsimp [d]; linarith
      gcongr
    _ = _ := by
      field_simp

theorem singularSeries_majorant : ∃ b : ℕ → ℝ, Summable b ∧
    ∀ q n : ℕ, ‖singularTerm q n‖ ≤ b q := by
  let L : ℕ := 3 ^ 9 * 2 ^ 8 + 4
  let B (p : ℕ) : ℝ := (p : ℝ) ^ 6 + 1
  let D := ∏ p ∈ range L, B p
  have hB p : 1 ≤ B p := by
    dsimp only [B]
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 6]
  have hD : 0 ≤ D := Finset.prod_nonneg fun p _ => zero_le_one.trans (hB p)
  refine ⟨fun q => D * (1 / (q : ℝ) ^ 2),
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left D, ?_⟩
  intro q n
  obtain rfl | hq := Nat.eq_zero_or_pos q
  · simp [singularTerm]
  let w (m : ℕ) := (m : ℝ) ^ 2 * ‖singularTerm m n‖
  have hmul x y (hxy : x.Coprime y) : w (x * y) = w x * w y := by
    have ha := (isMultiplicative_singularCoefficient n).2 hxy
    change singularTerm (x * y) n = singularTerm x n * singularTerm y n at ha
    simp only [w, Nat.cast_mul, mul_pow, ha, norm_mul]
    ring
  have hw1 : w 1 = 1 := by simp [w]
  have hsmall {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
      w (p ^ r) ≤ B p := by
    have : Fact p.Prime := ⟨hp⟩
    by_cases h : r ≤ 2
    · calc
        _ ≤ ((p ^ r : ℕ) : ℝ) ^ 2 * (↑(p ^ r) : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_singularTerm_le _ _) (by positivity)
        _ = (p : ℝ) ^ (3 * r) := by
          push_cast
          rw [mul_comm 3, pow_mul]
          ring
        _ ≤ (p : ℝ) ^ 6 :=
          pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
        _ ≤ _ := by simp [B]
    · simp [w, singularTerm_prime_pow_eq_zero (p := p) (by omega : 2 ≤ r)
        (Or.inr (by omega : 3 ≤ r)) n, (zero_le_one.trans (hB p))]
  have hlarge {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hpL : L ≤ p) :
      w (p ^ r) ≤ 1 := by
    have hp3 : p ≠ 3 := by
      intro he
      subst p
      norm_num [L] at hpL
    have : Fact p.Prime := ⟨hp⟩
    by_cases he : r = 1
    · subst r
      have hpR : 0 < (p : ℝ) := by positivity
      have hK : (3 : ℝ) ^ 9 * 2 ^ 8 ≤ p := by
        have h := Nat.cast_le (α := ℝ).mpr hpL
        push_cast [L] at h
        linarith
      calc
        w (p ^ 1) ≤ (p : ℝ) ^ 2 * ((3 : ℝ) ^ 9 * 2 ^ 8 / (p : ℝ) ^ 3) := by
          simpa only [pow_one, w] using mul_le_mul_of_nonneg_left (norm_singularTerm_prime_le hp n)
            (sq_nonneg (p : ℝ))
        _ = (3 : ℝ) ^ 9 * 2 ^ 8 / p := by field_simp
        _ ≤ 1 := (div_le_one hpR).mpr hK
    · simp [w, singularTerm_prime_pow_eq_zero (p := p) (by omega : 2 ≤ r) (Or.inl hp3) n]
  have hweight : w q ≤ D := by
    rw [Nat.multiplicative_factorization w hmul hw1 hq.ne',
      Nat.prod_factorization_eq_prod_primeFactors,
      ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p < L)]
    let S := q.primeFactors.filter (fun p => p < L)
    let T := q.primeFactors.filter (fun p => ¬p < L)
    change (∏ p ∈ S, w (p ^ q.factorization p)) * (∏ p ∈ T, w (p ^ q.factorization p)) ≤ D
    have hw0 (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
    have hS : (∏ p ∈ S, w (p ^ q.factorization p)) ≤ D := by
      refine (Finset.prod_le_prod₀ (g := B) (fun _ _ => hw0 _) (fun p hp => ?_)).trans ?_
      · have hmem : p ∈ q.primeFactors := (mem_filter.mp hp).1
        have hm : p ∈ q.factorization.support := by simpa using hmem
        exact hsmall (Nat.prime_of_mem_primeFactors hmem) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
      · exact Finset.prod_le_prod_of_subset_of_one_le₀
          (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
          (fun p _ => zero_le_one.trans (hB p)) (fun p _ _ => hB p)
    have hT : (∏ p ∈ T, w (p ^ q.factorization p)) ≤ 1 := by
      rw [← Finset.prod_const_one]
      refine Finset.prod_le_prod₀ (fun _ _ => hw0 _) (fun p hp => ?_)
      have hmem : p ∈ q.primeFactors := (mem_filter.mp hp).1
      exact hlarge (Nat.prime_of_mem_primeFactors hmem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (show p ∈ q.factorization.support by simpa using hmem))) (le_of_not_gt (mem_filter.mp hp).2)
    exact (mul_le_mul hS hT (Finset.prod_nonneg fun _ _ => hw0 _) hD).trans_eq (mul_one _)
  have hqR : 0 < (q : ℝ) ^ 2 := by positivity
  change ‖singularTerm q n‖ ≤ D * (1 / (q : ℝ) ^ 2)
  rw [mul_one_div, le_div_iff₀ hqR]
  simpa only [w, mul_comm] using hweight

def singularSeries (n : ℕ) : ℂ := ∑' q, singularTerm q n

theorem hasProd_cubeLocalFactor (n : ℕ) :
    HasProd (fun p : Nat.Primes => cubeLocalFactor p.val n) (singularSeries n) := by
  obtain ⟨b, hb, hb_le⟩ := singularSeries_majorant
  have hnorm : Summable fun q => ‖singularCoefficient n q‖ :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hb_le q n)
  have hp := (isMultiplicative_singularCoefficient n).eulerProduct_hasProd hnorm
  convert hp using 1
  · ext p
    have : Fact p.val.Prime := ⟨p.prop⟩
    exact cubeLocalFactor_eq_tsum n
  · rfl

theorem exists_singularSeries_re_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Nat.mod n 2 = 1 → c ≤ (singularSeries n).re := by
  classical
  obtain ⟨b, hb, hb_le⟩ := singularSeries_majorant
  let d (p : Nat.Primes) := b p.val + b (p.val ^ 2)
  have hd : Summable d :=
    (hb.comp_injective Subtype.val_injective).add
      (hb.comp_injective ((Nat.pow_left_injective (by decide : 2 ≠ 0)).comp Subtype.val_injective))
  have hnonneg q : 0 ≤ b q := (norm_nonneg _).trans (hb_le q 0)
  have hdev (p : Nat.Primes) (n : ℕ) : ‖cubeLocalFactor p.val n - 1‖ ≤ d p := by
    by_cases h3 : p.val = 3
    · have he : cubeLocalFactor p.val n - 1 =
          singularTerm p.val n + singularTerm (p.val ^ 2) n := by
        simp [cubeLocalFactor, primePowerCutoff, h3, Finset.sum_range_succ]
        ring
      rw [he]
      exact (norm_add_le _ _).trans
        ((add_le_add_left (hb_le _ _) _).trans (add_le_add_right (hb_le _ _) _))
    · rw [cubeLocalFactor_eq_add h3, add_sub_cancel_left]
      exact (hb_le _ _).trans (le_add_of_nonneg_right (hnonneg _))
  let l (p : Nat.Primes) := if d p < 1 / 2 then 1 - d p else 1 / (p.val : ℝ) ^ 18
  have hl (p : Nat.Primes) : 0 < l p := by
    dsimp only [l]
    split_ifs with h
    · linarith
    · have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
      positivity
  have hl_le (p : Nat.Primes) {n : ℕ} (hn : Nat.mod n 2 = 1) :
      l p ≤ ‖cubeLocalFactor p.val n‖ := by
    dsimp only [l]
    split_ifs
    · have ht := norm_sub_norm_le (1 : ℂ) (cubeLocalFactor p.val n)
      rw [norm_one, norm_sub_rev] at ht
      linarith [hdev p n]
    · have : Fact p.val.Prime := ⟨p.prop⟩
      exact (cubeLocalFactor_re_lower hn).trans (Complex.re_le_norm _)
  have hldev : Summable fun p => ‖l p - 1‖ := hd.congr_cofinite (by
    filter_upwards [hd.tendsto_cofinite_zero.eventually_lt_const (show 0 < (1 / 2 : ℝ) by norm_num)]
      with p hp
    rw [show l p = 1 - d p from ite_eq_left hp, show 1 - d p - 1 = -d p by ring,
      norm_neg, Real.norm_of_nonneg (add_nonneg (hnonneg _) (hnonneg _))])
  have hmp : Multipliable l := by simpa using multipliable_one_add_of_summable hldev
  have hne : (∏' p, l p) ≠ 0 := by
    simpa using tprod_one_add_ne_zero_of_summable (f := fun p => l p - 1)
      (fun p => by simpa using (hl p).ne') hldev
  refine ⟨∏' p, l p, lt_of_le_of_ne (tprod_nonneg fun p => (hl p).le) hne.symm, fun n hn => ?_⟩
  have hprod := hasProd_cubeLocalFactor n
  have hs : 0 ≤ singularSeries n := by
    apply ge_of_tendsto hprod
    exact .of_forall fun S => prod_nonneg fun p _ => by
      have : Fact p.val.Prime := ⟨p.prop⟩
      have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
      exact Complex.nonneg_iff.mpr
        ⟨(show 0 ≤ 1 / (p.val : ℝ) ^ 18 by positivity).trans (cubeLocalFactor_re_lower hn),
          (cubeLocalFactor_im n).symm⟩
  rw [Complex.re_eq_norm.mpr hs]
  exact le_of_tendsto_of_tendsto' hmp.hasProd hprod.norm
    (fun S => Finset.prod_le_prod₀ (fun p _ => (hl p).le) (fun p _ => hl_le p hn))

theorem eventually_truncated_singularSeries_re_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℝ in atTop, ∀ n : ℕ, Nat.mod n 2 = 1 →
      c ≤ (∑ q ∈ AnalyticNumberTheory.AdditiveNumberTheory.majorArcDenoms Q, singularTerm q n).re := by
  obtain ⟨c, hc, hpos⟩ := exists_singularSeries_re_lower
  obtain ⟨b, hb, hb_le⟩ := singularSeries_majorant
  have hU : TendstoUniformly (fun i n => ∑ q ∈ range i, singularTerm q n) singularSeries atTop :=
    tendstoUniformly_tsum_nat hb hb_le
  have hT : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [hT.eventually (Metric.tendstoUniformly_iff.mp hU _ (half_pos hc))] with Q hQ n hn
  have he : (∑ q ∈ range (⌊Q⌋₊ + 1), singularTerm q n) =
      ∑ q ∈ AnalyticNumberTheory.AdditiveNumberTheory.majorArcDenoms Q, singularTerm q n := by
    symm
    refine Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)
    · simp only [AnalyticNumberTheory.AdditiveNumberTheory.majorArcDenoms, mem_Icc] at hq
      exact mem_range.mpr (by omega)
    · have hq0 : q = 0 := by
        simp only [AnalyticNumberTheory.AdditiveNumberTheory.majorArcDenoms, mem_Icc] at hnot
        have hq' := mem_range.mp hq
        omega
      simp [hq0, singularTerm]
  have hh := hQ n
  rw [dist_eq_norm, he] at hh
  have hre := Complex.re_le_norm
    (singularSeries n -
      ∑ q ∈ AnalyticNumberTheory.AdditiveNumberTheory.majorArcDenoms Q, singularTerm q n)
  rw [Complex.sub_re] at hre
  linarith [hpos n hn]

end SingularSeries

end

end NinePrimeCubes
