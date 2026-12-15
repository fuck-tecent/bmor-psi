import Mathlib

namespace Phi12ShiftProof

-- 环分解及模 2、3 的排除沿用已核验的 Phi12Lift 证明。
-- 原环恒等式参考 fchvvjchvccj-cmyk 的 BitRace.Low：
-- https://github.com/fchvvjchvccj-cmyk/prime-certificates-bit-complexity/blob/main/tools/e0a/LoLift.lean
lemma factor {R : Type*} [CommRing R] (x : R) :
    x ^ 12 - 1 = (x ^ 4 - x ^ 2 + 1) * (x ^ 6 - 1) * (x ^ 2 + 1) := by
  ring

lemma cast_N {R : Type*} [Ring R] {H : ℕ} (hH : 1 ≤ H) :
    ((H ^ 4 - H ^ 2 + 1 : ℕ) : R) = (H : R) ^ 4 - (H : R) ^ 2 + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (pow_le_pow_right₀ hH (by decide : 2 ≤ 4))]
  push_cast
  rfl

lemma cast_C {R : Type*} [Ring R] {H : ℕ} (hH : 1 ≤ H) :
    (((H ^ 6 - 1) * (H ^ 2 + 1) : ℕ) : R) =
      ((H : R) ^ 6 - 1) * ((H : R) ^ 2 + 1) := by
  rw [Nat.cast_mul, Nat.cast_sub (one_le_pow₀ hH)]
  push_cast
  rfl

lemma coprime_six {t : ℕ} (ht : 1 ≤ t) :
    Nat.Coprime 6 ((3 * t ^ 2) ^ 4 - (3 * t ^ 2) ^ 2 + 1) := by
  let H := 3 * t ^ 2
  let N := H ^ 4 - H ^ 2 + 1
  have hH : 1 ≤ H := by
    have ht2 := one_le_pow₀ ht (n := 2)
    dsimp [H]
    omega
  have htwo : ¬2 ∣ N := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff N 2).mpr hd
    have hp (x : ZMod 2) : x ^ 4 - x ^ 2 + 1 = 1 := by
      fin_cases x <;> decide
    change ((H ^ 4 - H ^ 2 + 1 : ℕ) : ZMod 2) = 0 at hz
    rw [cast_N hH, hp] at hz
    norm_num at hz
  have hthree : ¬3 ∣ N := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff N 3).mpr hd
    have hh : (H : ZMod 3) = 0 := by
      have h3z : (3 : ZMod 3) = 0 := by decide
      simp only [H, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h3z, zero_mul]
    change ((H ^ 4 - H ^ 2 + 1 : ℕ) : ZMod 3) = 0 at hz
    rw [cast_N hH, hh] at hz
    norm_num at hz
  have h2 := (Nat.prime_two.coprime_iff_not_dvd).mpr htwo
  have h3 := (Nat.prime_three.coprime_iff_not_dvd).mpr hthree
  exact h2.mul_left h3

lemma add_pow_square_zero {R : Type*} [CommRing R] (x y : R) (hy : y ^ 2 = 0)
    (n : ℕ) : (x + y) ^ (n + 1) = x ^ (n + 1) + (n + 1 : R) * x ^ n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + y), ih]
    push_cast
    rw [pow_succ x]
    linear_combination ((n + 1 : R) * x ^ n) * hy

lemma one_add_pow_square_zero {R : Type*} [CommRing R] (y : R) (hy : y ^ 2 = 0)
    (n : ℕ) : (1 + y) ^ n = 1 + (n : R) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * hy

lemma count_zero_mul (N s : ℕ) [NeZero N] :
    ((Finset.univ : Finset (ZMod N)).filter (fun z => (s : ZMod N) * z = 0)).card =
      Nat.gcd s N := by
  classical
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod N) s
  have hc : Nat.card (ZMod N) = N := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hc, Nat.gcd_comm] at h
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, AddMonoidHom.mem_ker,
    nsmulAddMonoidHom_apply, nsmul_eq_mul] using h

lemma count_affine (N s : ℕ) [NeZero N] (K B : ZMod N) (hB : IsUnit B) :
    ((Finset.univ : Finset (ZMod N)).filter (fun z => (s : ZMod N) * (K + B * z) = 0)).card =
      Nat.gcd s N := by
  classical
  obtain ⟨u, hu⟩ := hB
  let e : ZMod N ≃ ZMod N :=
    { toFun := fun z => K + B * z
      invFun := fun z => ↑u⁻¹ * (z - K)
      left_inv := by intro z; simp [← hu]
      right_inv := by intro z; simp [← hu, ← mul_assoc] }
  calc
    _ = ((Finset.univ : Finset (ZMod N)).filter (fun z => (s : ZMod N) * z = 0)).card := by
      apply Finset.card_bij (fun z _ => e z)
      · intro z hz
        simpa [e] using hz
      · intro a ha b hb hab
        exact e.injective hab
      · intro z hz
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        have hz' : (s : ZMod N) * e (e.symm z) = 0 := by simpa using hz
        simpa [e] using hz'
    _ = _ := count_zero_mul N s

lemma range_card_eq (N : ℕ) [NeZero N] (P : ZMod N → Prop) [DecidablePred P] :
    ((Finset.range N).filter (fun c : ℕ => P (c : ZMod N))).card =
      ((Finset.univ : Finset (ZMod N)).filter P).card := by
  classical
  apply Finset.card_bij (fun (c : ℕ) _ => (c : ZMod N))
  · intro c hc
    simpa using (Finset.mem_filter.mp hc).2
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hv := congr_arg ZMod.val hab
    simpa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] using hv
  · intro z hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨z.val_lt, by simpa using (Finset.mem_filter.mp hz).2⟩

lemma shifted_power (H N C : ℕ) (hbase : H ^ 12 = 1 + N * C) (c s : ℕ) :
    Nat.ModEq (N ^ 2) ((H + c * N) ^ (12 * s))
      (1 + N * (s * (C + 12 * H ^ 11 * c))) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  let R := ZMod (N ^ 2)
  have hn : (N : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcn : ((c : R) * N) ^ 2 = 0 := by simp [mul_pow, hn]
  have hb : (H : R) ^ 12 = 1 + (N : R) * C := by
    have hh := congr_arg (fun n : ℕ => (n : R)) hbase
    push_cast at hh
    exact hh
  have h12 : ((H : R) + (c : R) * N) ^ 12 =
      1 + (N : R) * ((C : R) + 12 * (H : R) ^ 11 * c) := by
    have hh := add_pow_square_zero (H : R) ((c : R) * N) hcn 11
    norm_num at hh
    rw [hh, hb]
    ring
  have hy : ((N : R) * ((C : R) + 12 * (H : R) ^ 11 * c)) ^ 2 = 0 := by
    simp [mul_pow, hn]
  push_cast
  rw [pow_mul, h12, one_add_pow_square_zero _ hy]
  ring

lemma shifted_iff (H N C : ℕ) (hN : 0 < N) (hbase : H ^ 12 = 1 + N * C)
    (c s : ℕ) :
    Nat.ModEq (N ^ 2) ((H + c * N) ^ (12 * s)) 1 ↔
      (s : ZMod N) * ((C : ZMod N) + (12 : ZMod N) * (H : ZMod N) ^ 11 * c) = 0 := by
  have he := shifted_power H N C hbase c s
  have hi : Nat.ModEq (N ^ 2) 1 1 := Nat.ModEq.refl 1
  rw [show Nat.ModEq (N ^ 2) ((H + c * N) ^ (12 * s)) 1 ↔
      Nat.ModEq (N ^ 2) (1 + N * (s * (C + 12 * H ^ 11 * c))) 1 from
        ⟨fun h => he.symm.trans h, fun h => he.trans h⟩]
  change Nat.ModEq (N ^ 2) (1 + N * (s * (C + 12 * H ^ 11 * c))) (1 + 0) ↔ _
  rw [Nat.ModEq.add_iff_left hi]
  constructor
  · intro hm
    have hm' : Nat.ModEq (N * N) (N * (s * (C + 12 * H ^ 11 * c))) (N * 0) := by
      simpa [pow_two] using hm
    have hc := Nat.ModEq.mul_left_cancel' hN.ne' hm'
    have hc' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    simpa using hc'
  · intro hc
    have hc' : Nat.ModEq N (s * (C + 12 * H ^ 11 * c)) 0 := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using hc
    have hm := hc'.mul_left' N
    simpa [pow_two] using hm

lemma count_shift (H N C : ℕ) (hN : 0 < N) (hbase : H ^ 12 = 1 + N * C)
    (hcop : Nat.Coprime 6 N) (s : ℕ) :
    ((Finset.range N).filter (fun c => Nat.ModEq (N ^ 2) ((H + c * N) ^ (12 * s)) 1)).card =
      Nat.gcd s N := by
  classical
  let : NeZero N := ⟨hN.ne'⟩
  have hp : (H : ZMod N) ^ 12 = 1 := by
    have hb := congr_arg (fun n : ℕ => (n : ZMod N)) hbase
    simpa using hb
  have hu : IsUnit (H : ZMod N) := IsUnit.of_pow_eq_one hp (by decide)
  have h6 : IsUnit (6 : ZMod N) := (ZMod.isUnit_iff_coprime 6 N).mpr hcop
  have h23 : IsUnit ((2 : ZMod N) * 3) := by convert h6 using 1; norm_num
  have h2 : IsUnit (2 : ZMod N) := isUnit_of_mul_isUnit_left h23
  have h12 : IsUnit (12 : ZMod N) := by convert h2.mul h6 using 1; norm_num
  have hB : IsUnit ((12 : ZMod N) * (H : ZMod N) ^ 11) := h12.mul (hu.pow 11)
  simp_rw [shifted_iff H N C hN hbase]
  rw [range_card_eq N (fun z => (s : ZMod N) *
    ((C : ZMod N) + 12 * (H : ZMod N) ^ 11 * z) = 0)]
  exact count_affine N s C _ hB

end Phi12ShiftProof

theorem Conjectures.PrimeCertificates.Phi12Shift : (by
  classical
  exact
    ∀ (t s : ℕ), 1 ≤ t → 1 ≤ s →
      let H : ℕ := 3 * t ^ 2
      let N : ℕ := H ^ 4 - H ^ 2 + 1
      ((Finset.range N).filter (fun c => Nat.ModEq (N ^ 2) ((H + c * N) ^ (12 * s)) 1)).card =
        Nat.gcd s N) := by
  intro t s ht hs
  let H := 3 * t ^ 2
  let N := H ^ 4 - H ^ 2 + 1
  let C := (H ^ 6 - 1) * (H ^ 2 + 1)
  have hH : 1 ≤ H := by
    have ht2 := one_le_pow₀ ht (n := 2)
    dsimp [H]
    omega
  have hf : H ^ 12 - 1 = N * C := by
    have hi : ((H ^ 12 - 1 : ℕ) : ℤ) = (N : ℤ) * (C : ℤ) := by
      rw [Nat.cast_sub (one_le_pow₀ hH)]
      dsimp only [N, C]
      rw [Phi12ShiftProof.cast_N hH, Phi12ShiftProof.cast_C hH]
      simpa only [Nat.cast_pow, Nat.cast_one, mul_assoc] using Phi12ShiftProof.factor (H : ℤ)
    exact_mod_cast hi
  have hb : H ^ 12 = 1 + N * C := by
    have := one_le_pow₀ hH (n := 12)
    omega
  have hn : 0 < N := by dsimp [N]; omega
  exact Phi12ShiftProof.count_shift H N C hn hb (Phi12ShiftProof.coprime_six ht) s

