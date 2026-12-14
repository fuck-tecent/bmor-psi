import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoCostCore -/
section

/-! Finite core identities modulo 105 = 15 * 7 for the wheel comparison.
Using the Chinese Remainder Theorem, validity and shape factor cleanly into
independent mod-15 (period 4) and mod-7 (period 3) components. -/
namespace Lin2.Wheel
open Finset

private def shape15 (a : ℕ) : ℕ :=
  ([4, 2, 2, 3, 2, 2, 3, 1, 2, 3, 2, 1, 3, 1, 1] : List ℕ)[a]?.getD 1 - 1

private def shape7 (b : ℕ) : ℕ :=
  ([1, 0, 0, 1, 0, 1, 1] : List ℕ)[b]?.getD 0

private lemma shape15_lt {a : ℕ} (ha : a < 15) : shape15 a < 4 := by
  have h : ∀ k < 15, shape15 k < 4 := by decide
  exact h a ha

private lemma shape7_lt {b : ℕ} (hb : b < 7) : shape7 b < 2 := by
  have h : ∀ k < 7, shape7 k < 2 := by decide
  exact h b hb

theorem shape_lt (x : ℕ) : shape x < 8 := by
  have h15 : shape15 (x % 15) < 4 := shape15_lt (Nat.mod_lt x (by decide))
  have h7 : shape7 (x % 7) < 2 := shape7_lt (Nat.mod_lt x (by decide))
  change 2 * shape15 (x % 15) + shape7 (x % 7) < 8
  omega

private lemma shape_eq_iff (x q : ℕ) :
    shape x = q ↔ shape15 (x % 15) = q / 2 ∧ shape7 (x % 7) = q % 2 := by
  have h7 : shape7 (x % 7) < 2 := shape7_lt (Nat.mod_lt x (by decide))
  change 2 * shape15 (x % 15) + shape7 (x % 7) = q ↔ _
  omega

private lemma coprime_iff_of_mod_eq {a b m : ℕ} (h : a % m = b % m) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  have hgcd : Nat.gcd a m = Nat.gcd b m := by
    rw [Nat.gcd_comm a m, Nat.gcd_rec m a, h, ← Nat.gcd_rec m b, Nat.gcd_comm m b]
  simp only [Nat.Coprime, hgcd]

theorem atom_eq {x : ℕ} (hx : x < 105) (i : ℕ) :
    atom 105 i x = if valid x i then 35 / 16 else 0 := by
  have htot : (105 : ℕ).totient = 48 := by decide
  have hval : ((105 : ℕ) : ℝ) / ((105 : ℕ).totient : ℝ) = 35 / 16 := by
    rw [htot]
    norm_num
  have hlt : jump i % 105 < 105 := Nat.mod_lt (jump i) (by decide)
  have hcast :
      ((((x : ZMod 105) - (jump i : ZMod 105)).val : ℕ) : ZMod 105) =
        ((x + 105 - jump i % 105 : ℕ) : ZMod 105) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_sub (by omega : jump i % 105 ≤ x + 105),
      Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
  have hmod : (((x : ZMod 105) - (jump i : ZMod 105)).val) % 105 =
      (x + 105 - jump i % 105) % 105 :=
    (ZMod.natCast_eq_natCast_iff _ _ 105).mp hcast
  have hiff : Nat.Coprime (((x : ZMod 105) - (jump i : ZMod 105)).val) 105 ↔ valid x i :=
    coprime_iff_of_mod_eq hmod
  unfold atom LinnikK3Outside.SteppedVariance.model
  simp only [hiff, hval]

private def valid15 (a i : ℕ) : Prop := Nat.Coprime (a + 15 - jump i % 15) 15

private instance (a i : ℕ) : Decidable (valid15 a i) := by unfold valid15; infer_instance

private def valid7 (b i : ℕ) : Prop := Nat.Coprime (b + 7 - jump i % 7) 7

private instance (b i : ℕ) : Decidable (valid7 b i) := by unfold valid7; infer_instance

private lemma valid_iff_split (x i : ℕ) :
    valid x i ↔ valid15 (x % 15) i ∧ valid7 (x % 7) i := by
  unfold valid valid15 valid7
  have h105 : (105 : ℕ) = 15 * 7 := by decide
  rw [h105, Nat.coprime_mul_iff_right]
  have hr : jump i % 105 < 105 := Nat.mod_lt (jump i) (by decide)
  have h15 : (jump i % 105) % 15 = jump i % 15 := Nat.mod_mod_of_dvd (jump i) (by decide)
  have h7 : (jump i % 105) % 7 = jump i % 7 := Nat.mod_mod_of_dvd (jump i) (by decide)
  have hm15 : (x + 15 * 7 - jump i % 105) % 15 = (x % 15 + 15 - jump i % 15) % 15 := by omega
  have hm7 : (x + 15 * 7 - jump i % 105) % 7 = (x % 7 + 7 - jump i % 7) % 7 := by omega
  rw [coprime_iff_of_mod_eq hm15, coprime_iff_of_mod_eq hm7]

private lemma jump_mod_period {m p : ℕ} (h : 2 ^ p % m = 1) (i : ℕ) :
    jump i % m = jump (i % p) % m := by
  have hi : i + 1 = (i % p + 1) + p * (i / p) := by
    have := Nat.div_add_mod i p
    omega
  have h1 : 1 % m = 1 := by
    have := Nat.mod_mod (2 ^ p) m
    rw [h] at this
    exact this
  have hpow : (2 ^ p) ^ (i / p) % m = 1 := by
    rw [Nat.pow_mod, h, one_pow, h1]
  unfold jump
  rw [hi, pow_add, pow_mul, Nat.mul_mod, hpow, mul_one, Nat.mod_mod]

private lemma valid15_mod (a i : ℕ) : valid15 a i ↔ valid15 a (i % 4) := by
  unfold valid15
  rw [jump_mod_period (m := 15) (p := 4) (by decide) i]

private lemma valid7_mod (b i : ℕ) : valid7 b i ↔ valid7 b (i % 3) := by
  unfold valid7
  rw [jump_mod_period (m := 7) (p := 3) (by decide) i]

private lemma card_filter_105_split (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((range 105).filter (fun x => P (x % 15) ∧ Q (x % 7))).card =
      ((range 15).filter P).card * ((range 7).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % 15, x % 7)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, mem_range] at hx
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range]
    exact ⟨⟨Nat.mod_lt x (by decide), hx.2.1⟩, ⟨Nat.mod_lt x (by decide), hx.2.2⟩⟩
  · intro x hx y hy hxy
    rw [mem_filter, mem_range] at hx hy
    have h15 : x % 15 = y % 15 := congrArg Prod.fst hxy
    have h7 : x % 7 = y % 7 := congrArg Prod.snd hxy
    omega
  · intro ab hab
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range] at hab
    refine ⟨(91 * ab.1 + 15 * ab.2) % 105, ?_, ?_⟩
    · have h15 : (91 * ab.1 + 15 * ab.2) % 105 % 15 = ab.1 := by omega
      have h7 : (91 * ab.1 + 15 * ab.2) % 105 % 7 = ab.2 := by omega
      rw [mem_filter, mem_range, h15, h7]
      exact ⟨Nat.mod_lt _ (by decide), hab.1.2, hab.2.2⟩
    · have h15 : (91 * ab.1 + 15 * ab.2) % 105 % 15 = ab.1 := by omega
      have h7 : (91 * ab.1 + 15 * ab.2) % 105 % 7 = ab.2 := by omega
      exact Prod.ext h15 h7

private def countRange (n : ℕ) (p : ℕ → Bool) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => countRange k p + if p k then 1 else 0

private lemma card_filter_range_eq (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range n).filter p).card = countRange n (fun x => decide (p x)) := by
  induction n with
  | zero => simp [countRange]
  | succ k ih =>
    rw [range_add_one, filter_insert, countRange]
    by_cases h : p k
    · simp [h, ih]
    · simp [h, ih]

private def count15 (r' l : ℕ) : ℕ :=
  match r' with
  | 0 => if 4 ∣ l then 1 else 0
  | 1 => if 2 ∣ l then 3 else 0
  | 2 => 2 + if 4 ∣ l then 1 else 0
  | _ => 1

private def count7 (s' l : ℕ) : ℕ :=
  match s' with
  | 0 => 1 + if 3 ∣ l then 1 else 0
  | _ => 4

private lemma countRange15_eq :
    ∀ r' < 4, ∀ i < 4, ∀ j < 4,
      countRange 15 (fun a => decide (valid15 a i ∧ valid15 a j ∧ shape15 a = r')) =
        count15 r' (Nat.dist i j) := by
  decide

private lemma countRange7_eq :
    ∀ s' < 2, ∀ i < 3, ∀ j < 3,
      countRange 7 (fun b => decide (valid7 b i ∧ valid7 b j ∧ shape7 b = s')) =
        count7 s' (Nat.dist i j) := by
  decide

private lemma count15_dist_mod (r' i j : ℕ) :
    count15 r' (Nat.dist i j) = count15 r' (Nat.dist (i % 4) (j % 4)) := by
  have h2 : 2 ∣ Nat.dist i j ↔ 2 ∣ Nat.dist (i % 4) (j % 4) := by unfold Nat.dist; omega
  have h4 : 4 ∣ Nat.dist i j ↔ 4 ∣ Nat.dist (i % 4) (j % 4) := by unfold Nat.dist; omega
  unfold count15
  split <;> simp only [h2, h4]

private lemma count7_dist_mod (s' i j : ℕ) :
    count7 s' (Nat.dist i j) = count7 s' (Nat.dist (i % 3) (j % 3)) := by
  have h3 : 3 ∣ Nat.dist i j ↔ 3 ∣ Nat.dist (i % 3) (j % 3) := by unfold Nat.dist; omega
  unfold count7
  split <;> simp only [h3]

private lemma count_eq_mul_small :
    ∀ q < 8, ∀ l < 12, count q l = count15 (q / 2) l * count7 (q % 2) l := by
  decide

private lemma count_mod_12 (q l : ℕ) : count q l = count q (l % 12) := by
  have h2 : 2 ∣ l ↔ 2 ∣ l % 12 := by omega
  have h3 : 3 ∣ l ↔ 3 ∣ l % 12 := by omega
  have h4 : 4 ∣ l ↔ 4 ∣ l % 12 := by omega
  simp only [count, h2, h3, h4]

private lemma count15_mod_12 (r' l : ℕ) : count15 r' l = count15 r' (l % 12) := by
  have h2 : 2 ∣ l ↔ 2 ∣ l % 12 := by omega
  have h4 : 4 ∣ l ↔ 4 ∣ l % 12 := by omega
  unfold count15
  split <;> simp only [h2, h4]

private lemma count7_mod_12 (s' l : ℕ) : count7 s' l = count7 s' (l % 12) := by
  have h3 : 3 ∣ l ↔ 3 ∣ l % 12 := by omega
  unfold count7
  split <;> simp only [h3]

private lemma count_eq_mul {q : ℕ} (hq : q < 8) (l : ℕ) :
    count q l = count15 (q / 2) l * count7 (q % 2) l := by
  rw [count_mod_12, count15_mod_12, count7_mod_12]
  exact count_eq_mul_small q hq (l % 12) (Nat.mod_lt l (by decide))

private lemma card_core_eq (i j : ℕ) {q : ℕ} (hq : q < 8) :
    ((range 105).filter (fun x => valid x i ∧ valid x j ∧ shape x = q)).card =
      count q (Nat.dist i j) := by
  have hfilt :
      (range 105).filter (fun x => valid x i ∧ valid x j ∧ shape x = q) =
        (range 105).filter
          (fun x =>
            (valid15 (x % 15) i ∧ valid15 (x % 15) j ∧ shape15 (x % 15) = q / 2) ∧
            (valid7 (x % 7) i ∧ valid7 (x % 7) j ∧ shape7 (x % 7) = q % 2)) := by
    refine filter_congr fun x _ => ?_
    rw [valid_iff_split x i, valid_iff_split x j, shape_eq_iff x q]
    tauto
  rw [hfilt, card_filter_105_split
    (fun a => valid15 a i ∧ valid15 a j ∧ shape15 a = q / 2)
    (fun b => valid7 b i ∧ valid7 b j ∧ shape7 b = q % 2)]
  have h15 :
      ((range 15).filter (fun a => valid15 a i ∧ valid15 a j ∧ shape15 a = q / 2)).card =
        count15 (q / 2) (Nat.dist i j) := by
    have hf :
        (range 15).filter (fun a => valid15 a i ∧ valid15 a j ∧ shape15 a = q / 2) =
          (range 15).filter (fun a => valid15 a (i % 4) ∧ valid15 a (j % 4) ∧ shape15 a = q / 2) := by
      refine filter_congr fun a _ => ?_
      rw [valid15_mod a i, valid15_mod a j]
    rw [hf, card_filter_range_eq, count15_dist_mod]
    exact countRange15_eq (q / 2) (by omega) (i % 4) (Nat.mod_lt i (by decide))
      (j % 4) (Nat.mod_lt j (by decide))
  have h7 :
      ((range 7).filter (fun b => valid7 b i ∧ valid7 b j ∧ shape7 b = q % 2)).card =
        count7 (q % 2) (Nat.dist i j) := by
    have hf :
        (range 7).filter (fun b => valid7 b i ∧ valid7 b j ∧ shape7 b = q % 2) =
          (range 7).filter (fun b => valid7 b (i % 3) ∧ valid7 b (j % 3) ∧ shape7 b = q % 2) := by
      refine filter_congr fun b _ => ?_
      rw [valid7_mod b i, valid7_mod b j]
    rw [hf, card_filter_range_eq, count7_dist_mod]
    exact countRange7_eq (q % 2) (by omega) (i % 3) (Nat.mod_lt i (by decide))
      (j % 3) (Nat.mod_lt j (by decide))
  rw [h15, h7, count_eq_mul hq]

theorem core_rows (i j : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range 105, if valid x i ∧ valid x j then f (shape x) else 0)
      = ∑ q ∈ range 8, (count q (Nat.dist i j) : ℝ) * f q := by
  have hinner : ∀ x ∈ range 105,
      (if valid x i ∧ valid x j then f (shape x) else 0) =
        ∑ q ∈ range 8, if valid x i ∧ valid x j ∧ shape x = q then f q else 0 := by
    intro x _
    by_cases hv : valid x i ∧ valid x j
    · simp only [hv, true_and, ite_true]
      rw [Finset.sum_eq_single (shape x)]
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · intro hnot
        exact False.elim (hnot (mem_range.mpr (shape_lt x)))
    · simp only [hv, ite_false]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      have hnv : ¬ (valid x i ∧ valid x j ∧ shape x = q) := fun h => hv ⟨h.1, h.2.1⟩
      simp [hnv]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_core_eq i j (mem_range.mp hq)]

end Lin2.Wheel

end

/- TwoCostCRT -/
section

/-! Generic finite Chinese remainder decomposition for weighted wheel cells,
together with the specialization to single-shift and pair-shift moments. -/

namespace Lin2.Wheel
open Finset Filter LinnikK3Outside.SteppedVariance
noncomputable section

private theorem sum_range_zmod {H : ℕ} [NeZero H] (f : ℕ → ℝ) :
    (∑ x ∈ range H, f x) = ∑ x : ZMod H, f x.val := by
  symm
  refine sum_nbij' ZMod.val (fun x => (x : ZMod H))
    (fun x _ => mem_range.mpr x.val_lt) (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun x hx => ZMod.val_natCast_of_lt (mem_range.mp hx))
    (fun _ _ => rfl)

private def atomOpt (m : ℕ) (j : Option ℕ) (x : ℕ) : ℝ :=
  match j with
  | none => 1
  | some k => atom m k x

private theorem cell_eq_atomOpt (m : ℕ) (W : ℕ → ℝ) (i : ℕ) (j : Option ℕ) :
    cell m W i j = (m : ℝ)⁻¹ * ∑ x ∈ range m, W x * atom m i x * atomOpt m j x :=
  rfl

private theorem cell_congr {m : ℕ} {W₁ W₂ : ℕ → ℝ} (hW : ∀ x < m, W₁ x = W₂ x)
    (i : ℕ) (j : Option ℕ) :
    cell m W₁ i j = cell m W₂ i j := by
  unfold cell
  congr 1
  exact sum_congr rfl fun x hx => by rw [hW x (mem_range.mp hx)]

private theorem cell_const_mul (m : ℕ) (c : ℝ) (W : ℕ → ℝ) (i : ℕ) (j : Option ℕ) :
    cell m (fun x => c * W x) i j = c * cell m W i j := by
  simp only [cell_eq_atomOpt, mul_assoc, ← mul_sum]
  ring

private theorem natCast_mod_zmod (m x : ℕ) : ((x % m : ℕ) : ZMod m) = (x : ZMod m) := by
  conv_rhs => rw [← Nat.mod_add_div x m]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private theorem atom_mod (m i x : ℕ) : atom m i (x % m) = atom m i x := by
  simp only [atom, natCast_mod_zmod]

private theorem atomOpt_mod (m : ℕ) (j : Option ℕ) (x : ℕ) :
    atomOpt m j (x % m) = atomOpt m j x := by
  cases j with
  | none => rfl
  | some k => exact atom_mod m k x

private theorem atom_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n) (i x : ℕ) :
    atom (m * n) i x = atom m i x * atom n i x := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  let e := ZMod.chineseRemainder hmn
  let u : ZMod (m * n) := (x : ZMod (m * n)) - jump i
  let um : ZMod m := (x : ZMod m) - jump i
  let un : ZMod n := (x : ZMod n) - jump i
  have heu : e u = (um, un) := by
    dsimp only [u, um, un]
    rw [map_sub, map_natCast, map_natCast]
    rfl
  have hunit : IsUnit u ↔ IsUnit um ∧ IsUnit un := by
    have heq : IsUnit u ↔ IsUnit (e u) :=
      ⟨fun hu => hu.map e,
        fun hu => by simpa only [RingEquiv.symm_apply_apply] using hu.map e.symm⟩
    rw [heq, Prod.isUnit_iff, heu]
  have hcop : u.val.Coprime (m * n) ↔ um.val.Coprime m ∧ un.val.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hunit
  change model (m * n) u.val = model m um.val * model n un.val
  unfold model
  by_cases h1 : um.val.Coprime m
  · by_cases h2 : un.val.Coprime n
    · have h12 : u.val.Coprime (m * n) := hcop.mpr ⟨h1, h2⟩
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, Nat.totient_mul hmn]
      push_cast
      exact mul_div_mul_comm (m : ℝ) (n : ℝ) (m.totient : ℝ) (n.totient : ℝ)
    · have h12 : ¬ u.val.Coprime (m * n) := fun h => h2 (hcop.mp h).2
      rw [ite_eq_right h12, ite_eq_right h2, mul_zero]
  · have h12 : ¬ u.val.Coprime (m * n) := fun h => h1 (hcop.mp h).1
    rw [ite_eq_right h12, ite_eq_right h1, zero_mul]

private theorem atomOpt_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (j : Option ℕ) (x : ℕ) :
    atomOpt (m * n) j x = atomOpt m j x * atomOpt n j x := by
  cases j with
  | none => exact (mul_one 1).symm
  | some k => exact atom_mul hm hn hmn k x

private theorem crt_sum {M q : ℕ} (hM : 0 < M) (hq : 0 < q) (hMq : M.Coprime q)
    (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ range (M * q), g (n % M) (n % q)) =
      ∑ a ∈ range M, ∑ b ∈ range q, g a b := by
  have : NeZero M := ⟨hM.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (M * q) := ⟨(Nat.mul_pos hM hq).ne'⟩
  let e := ZMod.chineseRemainder hMq
  have he (z : ZMod (M * q)) : (e z).1.val = z.val % M ∧ (e z).2.val = z.val % q := by
    have hz : e z = ((z.val : ZMod M), (z.val : ZMod q)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast e z.val
    rw [hz]
    exact ⟨ZMod.val_natCast M z.val, ZMod.val_natCast q z.val⟩
  calc
    (∑ n ∈ range (M * q), g (n % M) (n % q))
      = ∑ z : ZMod (M * q), g (z.val % M) (z.val % q) := sum_range_zmod _
    _ = ∑ z : ZMod (M * q), g (e z).1.val (e z).2.val :=
        sum_congr rfl fun z _ => by rw [(he z).1, (he z).2]
    _ = ∑ uv : ZMod M × ZMod q, g uv.1.val uv.2.val :=
        Equiv.sum_comp e.toEquiv (fun uv : ZMod M × ZMod q => g uv.1.val uv.2.val)
    _ = ∑ u : ZMod M, ∑ v : ZMod q, g u.val v.val := Fintype.sum_prod_type _
    _ = ∑ a ∈ range M, ∑ b ∈ range q, g a b := by
        rw [sum_range_zmod]
        exact sum_congr rfl fun u _ => (sum_range_zmod (g u.val)).symm

private theorem cell_mul {M q : ℕ} (hM : 0 < M) (hq : 0 < q) (hMq : M.Coprime q)
    (F : ℕ → ℕ → ℝ) (i : ℕ) (j : Option ℕ) :
    cell (M * q) (fun n => F (n % M) (n % q)) i j =
      cell M (fun a => cell q (F a) i j) i j := by
  simp only [cell_eq_atomOpt]
  have hterm (n : ℕ) :
      F (n % M) (n % q) * atom (M * q) i n * atomOpt (M * q) j n =
        (F (n % M) (n % q) * atom q i (n % q) * atomOpt q j (n % q)) *
          atom M i (n % M) * atomOpt M j (n % M) := by
    rw [atom_mul hM hq hMq, atomOpt_mul hM hq hMq,
      ← atom_mod M i n, ← atom_mod q i n, ← atomOpt_mod M j n, ← atomOpt_mod q j n]
    ring
  simp_rw [hterm]
  rw [crt_sum hM hq hMq
    (fun a b => (F a b * atom q i b * atomOpt q j b) * atom M i a * atomOpt M j a)]
  rw [Nat.cast_mul, mul_inv, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul, ← sum_mul]
  ring

theorem cell_prod {m : ℕ} (hm : 0 < m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p.Coprime m)
    (w : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ) (i : ℕ) (j : Option ℕ) :
    cell (m * ∏ p ∈ P, p)
      (fun n => w (n % m) * ∏ p ∈ P, v p (n % m) (n % p)) i j =
    cell m (fun x => w x * ∏ p ∈ P, cell p (v p x) i j) i j := by
  induction P using Finset.induction_on generalizing w with
  | empty =>
    simp only [prod_empty, mul_one]
    exact cell_congr (fun x hx => by rw [Nat.mod_eq_of_lt hx]) i j
  | @insert q S hqS ih =>
    have hq : q.Prime ∧ q.Coprime m := hp q (mem_insert_self q S)
    have hS : ∀ p ∈ S, p.Prime ∧ p.Coprime m :=
      fun p hpS => hp p (mem_insert_of_mem hpS)
    let M : ℕ := m * ∏ p ∈ S, p
    have hM : 0 < M := Nat.mul_pos hm (prod_pos fun p hpS => (hS p hpS).1.pos)
    have hq0 : 0 < q := hq.1.pos
    have hMq : M.Coprime q := by
      refine hq.2.symm.mul_left (Nat.Coprime.prod_left fun p hpS => ?_)
      have hpq : p ≠ q := fun h => hqS (h ▸ hpS)
      exact (hS p hpS).1.coprime_iff_not_dvd.mpr fun hd =>
        hpq (((Nat.dvd_prime hq.1).mp hd).resolve_left (hS p hpS).1.ne_one)
    have hmod : m * ∏ p ∈ insert q S, p = M * q := by
      rw [prod_insert hqS]
      dsimp only [M]
      ring
    rw [hmod]
    let F : ℕ → ℕ → ℝ :=
      fun a b => (w (a % m) * ∏ p ∈ S, v p (a % m) (a % p)) * v q (a % m) b
    have hw :
        (fun n => w (n % m) * ∏ p ∈ insert q S, v p (n % m) (n % p)) =
          (fun n => F (n % M) (n % q)) := by
      funext n
      have hmM : (n % M) % m = n % m := Nat.mod_mod_of_dvd n (dvd_mul_right m _)
      have hprod :
          (∏ p ∈ S, v p (n % m) (n % p)) =
            ∏ p ∈ S, v p ((n % M) % m) ((n % M) % p) := by
        refine prod_congr rfl fun p hpS => ?_
        have hpM : (n % M) % p = n % p :=
          Nat.mod_mod_of_dvd n (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hpS) m)
        rw [hmM, hpM]
      rw [prod_insert hqS, hprod]
      dsimp only [F]
      rw [hmM]
      ring
    rw [hw, cell_mul hM hq0 hMq F i j]
    let w' : ℕ → ℝ := fun x => w x * cell q (v q x) i j
    have hF :
        (fun a => cell q (F a) i j) =
          (fun a => w' (a % m) * ∏ p ∈ S, v p (a % m) (a % p)) := by
      funext a
      dsimp only [F, w']
      rw [cell_const_mul]
      ring
    rw [hF, ih hS w']
    refine cell_congr (fun x _ => ?_) i j
    dsimp only [w']
    rw [prod_insert hqS]
    ring

theorem cell_one {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i : ℕ) :
    one H W i = cell H W i none := by
  unfold one cell atom
  rw [sum_range_zmod]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [ZMod.natCast_zmod_val, mul_one]

theorem cell_pair {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i j : ℕ) :
    pair H W i j = 1/2 * cell H (fun x => W x ^ 2) i (some j) := by
  unfold pair cell atom
  rw [sum_range_zmod]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [ZMod.natCast_zmod_val]

theorem pair_same {H : ℕ} [NeZero H] (W : ℕ → ℝ) (i : ℕ) :
    pair H W i i = (1/2 * ((H : ℝ) / H.totient)) * one H (fun x => W x ^ 2) i := by
  unfold pair one
  have hsq (n : ℕ) : model H n * model H n = ((H : ℝ) / H.totient) * model H n := by
    unfold model
    split_ifs <;> ring
  have hsum :
      (∑ x : ZMod H, W x.val ^ 2 * model H (x - jump i).val * model H (x - jump i).val) =
        ((H : ℝ) / H.totient) * ∑ x : ZMod H, W x.val ^ 2 * model H (x - jump i).val := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, hsq, ← mul_assoc, mul_comm (W x.val ^ 2), mul_assoc]
  rw [hsum]
  ring

end
end Lin2.Wheel

end

/- TwoCostRows -/
section

/-! Conditional on the first residue, the supplementary coordinates can
be summed independently. Their order periods need not be coprime. -/

namespace Lin2.Wheel
open Finset
noncomputable section

def joined (w : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  w (shape (n % 105)) * ∏ p ∈ suppPrimes, v p (n % 105) (n % p)

variable {E : Finset ℕ}

private theorem cell_split (hE : Extras E) (w : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ)
    (i : ℕ) (j : Option ℕ) :
    cell (ambient E) (joined w v) i j =
      cell 105 (fun x => w (shape x) * ((∏ p ∈ suppPrimes, cell p (v p x) i j)
        * ∏ p ∈ insert 2 E, cell p (fun _ => 1) i j)) i j := by
  let z (p x y : ℕ) : ℝ := if p ∈ suppPrimes then v p x y else 1
  have hw : joined w v =
      fun n => w (shape (n % 105)) * ∏ p ∈ pool E, z p (n % 105) (n % p) := by
    funext n
    rw [joined, pool, prod_union hE.disj']
    have ho : ∏ p ∈ insert 2 E, z p (n % 105) (n % p) = 1 :=
      prod_eq_one fun p hp => ite_eq_right fun h => disjoint_left.mp hE.disj' h hp
    rw [ho, mul_one]
    exact congrArg (fun t => w (shape (n % 105)) * t)
      (prod_congr rfl fun p hp => (ite_eq_left hp).symm)
  rw [hw, ambient, cell_prod (m:=105) (by decide) (pool E) hE.pool_info
    (fun x => w (shape x)) z i j]
  refine congrArg (fun f => cell 105 f i j) (funext fun x => ?_)
  rw [pool, prod_union hE.disj']
  refine congrArg (fun t => w (shape x) * t) (congrArg₂ (· * ·) ?_ ?_)
  · exact prod_congr rfl fun p hp => by simp only [z, hp, ite_true]
  · refine prod_congr rfl fun p hp => ?_
    have hn : p ∉ suppPrimes := fun h => disjoint_left.mp hE.disj' h hp
    simp only [z, hn, ite_false]

theorem cell_first_rows (hE : Extras E) (w : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ)
    (i : ℕ)
    (hv : ∀ p ∈ suppPrimes, ∀ x < 105, valid x i → cell p (v p x) i none = 1)
    (ho : ∀ p ∈ insert 2 E, cell p (fun _ => 1) i none = 1) :
    cell (ambient E) (joined w v) i none =
      (∑ q ∈ range 8, (count q 0:ℝ) * w q) * (35/16) / 105 := by
  rw [cell_split hE, prod_eq_one ho]
  let a := fun x => w (shape x) * ((∏ p ∈ suppPrimes, cell p (v p x) i none) * 1)
  change (↑(105:ℕ):ℝ)⁻¹ * ∑ x ∈ range 105, a x * atom 105 i x * 1 = _
  have ht : (∑ x ∈ range 105, a x * atom 105 i x * 1) =
      (∑ x ∈ range 105, if valid x i ∧ valid x i then w (shape x) else 0) * (35/16) := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    rw [atom_eq hx']
    by_cases h : valid x i
    · have hp : (∏ p ∈ suppPrimes, cell p (v p x) i none) = 1 :=
        prod_eq_one fun p hs => hv p hs x hx' h
      simp only [a,h,hp,and_self,ite_true,mul_one]
    · simp only [h,and_self,ite_false,mul_zero,zero_mul]
  rw [ht, core_rows, Nat.dist_self]
  push_cast
  ring

theorem cell_pair_rows (hE : Extras E) (w : ℕ → ℝ) (v : ℕ → ℕ → ℕ → ℝ)
    (i j : ℕ) (G : ℕ → ℕ → ℝ) (R : ℝ)
    (hv : ∀ p ∈ suppPrimes, ∀ x < 105, valid x i → valid x j →
      cell p (v p x) i (some j) = G (shape x) p)
    (ho : (∏ p ∈ insert 2 E, cell p (fun _ => 1) i (some j)) = 2 * R) :
    1/2 * cell (ambient E) (joined w v) i (some j) =
      (∑ q ∈ range 8, (count q (Nat.dist i j):ℝ) / 105 * (35/16)^2 *
        w q * ∏ p ∈ suppPrimes, G q p) * R := by
  rw [cell_split hE, ho]
  let a := fun x => w (shape x) * ((∏ p ∈ suppPrimes, cell p (v p x) i (some j)) * (2*R))
  let f := fun q => w q * ∏ p ∈ suppPrimes, G q p
  change 1/2 * ((↑(105:ℕ):ℝ)⁻¹ * ∑ x ∈ range 105, a x * atom 105 i x * atom 105 j x) = _
  have ht : (∑ x ∈ range 105, a x * atom 105 i x * atom 105 j x) =
      (∑ x ∈ range 105, if valid x i ∧ valid x j then f (shape x) else 0) *
        (2*R * (35/16)^2) := by
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    rw [atom_eq hx', atom_eq hx']
    by_cases hi : valid x i
    · by_cases hj : valid x j
      · have hp : (∏ p ∈ suppPrimes, cell p (v p x) i (some j)) =
            ∏ p ∈ suppPrimes, G (shape x) p :=
          prod_congr rfl fun p hs => hv p hs x hx' hi hj
        simp only [a,f,hi,hj,hp,and_self,ite_true]
        ring
      · simp [hj]
    · simp [hi]
  rw [ht, core_rows, sum_mul, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun q _ => ?_
  dsimp only [f]
  push_cast
  ring

end
end Lin2.Wheel

end

/- TwoCostNat -/
section

/-! Arithmetic checker for an upper rounded weighted moment and a lower
rounded multiple of the plain moment. All input values are integers. -/
namespace Lin2.Wheel
open Finset

def fracB (p a : ℕ) : ℕ := p * (a-1)^2
def fracA (p a l : ℕ) : ℕ := fracB p a + (if per p ∣ l then a^2 else 0) - a

def rowA (q l : ℕ) : ℕ :=
  1000000000 * count q l * (35 * 2974997025)^2 *
    ∏ p ∈ suppPrimes, fracA p (slots q p) l
def rowB (q : ℕ) : ℕ :=
  105 * (16 * 128260721 * (4 * nr q * ns q + 1))^2 *
    ∏ p ∈ suppPrimes, fracB p (slots q p)
def rowCharge (q l : ℕ) : ℕ := rowA q l / rowB q + 1

def baselineA (l : ℕ) : ℕ :=
  1000000000 * 135 * 35^2 * (∑ q ∈ range 8, count q l) *
    ∏ p ∈ suppPrimes, p * (p - 2 + if per p ∣ l then 1 else 0)
def baselineB : ℕ := 100 * 105 * 16^2 * ∏ p ∈ suppPrimes, (p-1)^2
def okLag (l : ℕ) : Prop :=
  (∑ q ∈ range 8, rowCharge q l) + lagPrice l ≤ baselineA l / baselineB
instance (l : ℕ) : Decidable (okLag l) := by unfold okLag; infer_instance

theorem okLag_all : ∀ l ∈ (360:ℕ).divisors, okLag l := by
  decide +kernel

theorem baselineB_pos : 0 < baselineB := by decide +kernel
theorem rowB_pos : ∀ q ∈ range 8, 0 < rowB q := by decide +kernel

end Lin2.Wheel

end
