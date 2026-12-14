import Mathlib

namespace Conjectures.Goldbach.Ogp16Exception3by3Aux

private def step1 (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 * (p.1 ^ 3 + 2 * p.2 ^ 3) / (p.1 ^ 3 - p.2 ^ 3),
   p.2 * (2 * p.1 ^ 3 + p.2 ^ 3) / (p.1 ^ 3 - p.2 ^ 3))

private def step2 (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 * (p.1 ^ 3 - 2 * p.2 ^ 3) / (p.1 ^ 3 + p.2 ^ 3),
   p.2 * (2 * p.1 ^ 3 - p.2 ^ 3) / (p.1 ^ 3 + p.2 ^ 3))

private def step (p : ℚ × ℚ) : ℚ × ℚ :=
  step2 (step1 p)

private lemma step1_spec (x y : ℚ) (hy : 0 < y) (h6 : 6 * y ≤ x) :
    let q := step1 (x, y)
    q.1 ^ 3 - q.2 ^ 3 = x ^ 3 + y ^ 3 ∧
    x < q.1 ∧ 2 * y < q.2 ∧ q.2 < 3 * y := by
  have hx : 0 < x := by linarith
  have hy3 : 0 < y ^ 3 := pow_pos hy 3
  have h63 : (6 * y) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) h6 3
  have hx3 : 216 * y ^ 3 ≤ x ^ 3 := by linarith [show (6 * y) ^ 3 = 216 * y ^ 3 by ring]
  have hden : 0 < x ^ 3 - y ^ 3 := by linarith
  have hden_ne : x ^ 3 - y ^ 3 ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [step1]
    field_simp [hden_ne]
    ring
  · simp only [step1]
    rw [lt_div_iff₀ hden]
    nlinarith
  · simp only [step1]
    rw [lt_div_iff₀ hden]
    nlinarith
  · simp only [step1]
    rw [div_lt_iff₀ hden]
    nlinarith

private lemma step2_spec (u w : ℚ) (hw : 0 < w) (h2w : 2 * w < u) :
    let q := step2 (u, w)
    q.1 ^ 3 + q.2 ^ 3 = u ^ 3 - w ^ 3 ∧
    0 < q.1 ∧ w < q.2 ∧ q.2 < 2 * w := by
  have hu : 0 < u := by linarith
  have hw3 : 0 < w ^ 3 := pow_pos hw 3
  have h23 : (2 * w) ^ 3 < u ^ 3 := pow_lt_pow_left₀ h2w (by linarith) (by norm_num)
  have hu3 : 8 * w ^ 3 < u ^ 3 := by linarith [show (2 * w) ^ 3 = 8 * w ^ 3 by ring]
  have hden : 0 < u ^ 3 + w ^ 3 := by linarith
  have hden_ne : u ^ 3 + w ^ 3 ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [step2]
    field_simp [hden_ne]
    ring
  · simp only [step2]
    exact div_pos (mul_pos hu (by linarith)) hden
  · simp only [step2]
    rw [lt_div_iff₀ hden]
    nlinarith
  · simp only [step2]
    rw [div_lt_iff₀ hden]
    nlinarith

private lemma step_spec (p : ℚ × ℚ) (hy : 0 < p.2) (h6 : 6 * p.2 ≤ p.1) :
    (step p).1 ^ 3 + (step p).2 ^ 3 = p.1 ^ 3 + p.2 ^ 3 ∧
    0 < (step p).1 ∧ p.2 < (step p).2 ∧ (step p).2 < 6 * p.2 := by
  rcases p with ⟨x, y⟩
  rcases step1_spec x y hy h6 with ⟨h1eq, h1x, h1wlo, h1whi⟩
  have hw : 0 < (step1 (x, y)).2 := by linarith
  have h2w : 2 * (step1 (x, y)).2 < (step1 (x, y)).1 := by linarith
  rcases step2_spec (step1 (x, y)).1 (step1 (x, y)).2 hw h2w with ⟨h2eq, h2x, h2ylo, h2yhi⟩
  change (step2 ((step1 (x, y)).1, (step1 (x, y)).2)).1 ^ 3 +
      (step2 ((step1 (x, y)).1, (step1 (x, y)).2)).2 ^ 3 = x ^ 3 + y ^ 3 ∧
    0 < (step2 ((step1 (x, y)).1, (step1 (x, y)).2)).1 ∧
    y < (step2 ((step1 (x, y)).1, (step1 (x, y)).2)).2 ∧
    (step2 ((step1 (x, y)).1, (step1 (x, y)).2)).2 < 6 * y
  exact ⟨by linarith, h2x, by linarith, by linarith⟩

private def seq (N : ℕ) (i : ℕ) : ℚ × ℚ :=
  step^[i] (12 * (6 : ℚ) ^ N, 1)

private lemma seq_succ (N i : ℕ) : seq N (i + 1) = step (seq N i) := by
  simp only [seq, Function.iterate_succ_apply']

private lemma seq_inv (N : ℕ) :
    ∀ i, i ≤ N →
      (seq N i).1 ^ 3 + (seq N i).2 ^ 3 = (12 * (6 : ℚ) ^ N) ^ 3 + 1 ∧
      1 ≤ (seq N i).2 ∧
      (seq N i).2 ≤ (6 : ℚ) ^ i ∧
      6 * (6 : ℚ) ^ N ≤ (seq N i).1 := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [seq, Function.iterate_zero, id_eq, pow_zero]
    have h6N : (1 : ℚ) ≤ (6 : ℚ) ^ N := one_le_pow₀ (by norm_num)
    exact ⟨by ring, le_refl 1, le_refl 1, by linarith⟩
  | succ i ih =>
    intro hi
    have hiN : i ≤ N := Nat.le_of_succ_le hi
    rcases ih hiN with ⟨heq, hy1, hyhi, hxlo⟩
    have hy0 : 0 < (seq N i).2 := by linarith
    have h6pow : (6 : ℚ) ^ i ≤ (6 : ℚ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hiN
    have h6 : 6 * (seq N i).2 ≤ (seq N i).1 := by linarith
    rcases step_spec (seq N i) hy0 h6 with ⟨hseq, hxpos, hylt, hy6⟩
    rw [seq_succ]
    have hyeq : (step (seq N i)).1 ^ 3 + (step (seq N i)).2 ^ 3 = (12 * (6 : ℚ) ^ N) ^ 3 + 1 := by
      linarith
    have hy_le : (step (seq N i)).2 ≤ (6 : ℚ) ^ (i + 1) := by
      rw [pow_succ']
      linarith
    have hy_leN : (step (seq N i)).2 ≤ (6 : ℚ) ^ N :=
      le_trans hy_le (pow_le_pow_right₀ (by norm_num) hi)
    have hx_ge : 6 * (6 : ℚ) ^ N ≤ (step (seq N i)).1 := by
      by_contra hnot
      have hlt : (step (seq N i)).1 < 6 * (6 : ℚ) ^ N := lt_of_not_ge hnot
      have hx3 : (step (seq N i)).1 ^ 3 < (6 * (6 : ℚ) ^ N) ^ 3 :=
        pow_lt_pow_left₀ hlt (le_of_lt hxpos) (by norm_num)
      have hy3 : (step (seq N i)).2 ^ 3 ≤ ((6 : ℚ) ^ N) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hy_leN 3
      have h6N3 : (0 : ℚ) < ((6 : ℚ) ^ N) ^ 3 := pow_pos (pow_pos (by norm_num) N) 3
      have h12 : (12 * (6 : ℚ) ^ N) ^ 3 = 1728 * ((6 : ℚ) ^ N) ^ 3 := by ring
      have h6c : (6 * (6 : ℚ) ^ N) ^ 3 = 216 * ((6 : ℚ) ^ N) ^ 3 := by ring
      linarith
    exact ⟨hyeq, by linarith, hy_le, hx_ge⟩

private lemma seq_snd_strict (N : ℕ) :
    ∀ i j, i < j → j ≤ N → (seq N i).2 < (seq N j).2 := by
  intro i j
  induction j with
  | zero =>
    intro hij
    omega
  | succ j ih =>
    intro hij hjN
    have hj_le : j ≤ N := Nat.le_of_succ_le hjN
    rcases seq_inv N j hj_le with ⟨_, hy1, hyhi, hxlo⟩
    have hy0 : 0 < (seq N j).2 := by linarith
    have h6pow : (6 : ℚ) ^ j ≤ (6 : ℚ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hj_le
    have hstep_lt : (seq N j).2 < (seq N (j + 1)).2 := by
      rw [seq_succ]
      exact (step_spec (seq N j) hy0 (by linarith)).2.2.1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
    · exact lt_trans (ih hlt hj_le) hstep_lt
    · exact hstep_lt

private def clearDen (r : ℚ) (M : ℕ) : ℕ :=
  r.num.toNat * (M / r.den)

private lemma clearDen_cast (r : ℚ) (M : ℕ) (hr : 0 ≤ r) (hd : r.den ∣ M) :
    (clearDen r M : ℚ) = (M : ℚ) * r := by
  unfold clearDen
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [Nat.cast_mul, Nat.cast_div hd hden]
  have htoNat : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    have h1 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum
    exact_mod_cast h1
  rw [htoNat]
  have hr_eq : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  calc
    (r.num : ℚ) * ((M : ℚ) / (r.den : ℚ)) = (M : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by ring
    _ = (M : ℚ) * r := by rw [hr_eq]

private lemma gcd_gcd_succ_prod_eq_one (x y P : ℕ) (hx : x ∣ P) :
    Nat.gcd (Nat.gcd x y) (P + 1) = 1 := by
  set d := Nat.gcd (Nat.gcd x y) (P + 1)
  have hd_xy : d ∣ Nat.gcd x y := Nat.gcd_dvd_left _ _
  have hd_x : d ∣ x := dvd_trans hd_xy (Nat.gcd_dvd_left x y)
  have hd_P : d ∣ P := dvd_trans hd_x hx
  have hd_P1 : d ∣ P + 1 := Nat.gcd_dvd_right _ _
  have hd_1 : d ∣ 1 := (Nat.dvd_add_right hd_P).mp hd_P1
  exact Nat.eq_one_of_dvd_one hd_1

end Conjectures.Goldbach.Ogp16Exception3by3Aux

theorem Conjectures.Goldbach.Ogp16Exception3by3 : (by
  classical
  exact
    ∀ k N : ℕ, 4 ≤ k → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (N : ENat) < Set.encard {u : ℕ × ℕ × ℕ | u.1+u.2.1=u.2.2 ∧ ∃ x y z : ℕ, 1 < x ∧ 1 < y ∧ 1 < z ∧ u = (a*x^3,b*y^3,c*z^k) ∧ Nat.gcd (Nat.gcd x y) z = 1}) := by
  intro k N _hk
  open Conjectures.Goldbach.Ogp16Exception3by3Aux in
  let D : ℕ := (12 * 6 ^ N) ^ 3 + 1
  let M : ℕ := 2 * ∏ i ∈ Finset.range (N + 1), ((seq N i).1.den * (seq N i).2.den)
  have hM_prod_pos : 0 < ∏ i ∈ Finset.range (N + 1), ((seq N i).1.den * (seq N i).2.den) :=
    Finset.prod_pos fun i _ => Nat.mul_pos (seq N i).1.den_pos (seq N i).2.den_pos
  have hM_ge2 : 2 ≤ M := by
    change 2 ≤ 2 * ∏ i ∈ Finset.range (N + 1), ((seq N i).1.den * (seq N i).2.den)
    omega
  have hM_pos : 0 < M := by omega
  let X : ℕ → ℕ := fun i => clearDen (seq N i).1 M
  let Y : ℕ → ℕ := fun i => clearDen (seq N i).2 M
  have hX_cast : ∀ i, i ≤ N → (X i : ℚ) = (M : ℚ) * (seq N i).1 := by
    intro i hi
    rcases seq_inv N i hi with ⟨_, _, _, hxlo⟩
    have h6N : (1 : ℚ) ≤ (6 : ℚ) ^ N := one_le_pow₀ (by norm_num)
    have hx0 : 0 ≤ (seq N i).1 := by linarith
    have hd1 : (seq N i).1.den ∣ (seq N i).1.den * (seq N i).2.den := dvd_mul_right _ _
    have hd2 : (seq N i).1.den * (seq N i).2.den ∣
        ∏ j ∈ Finset.range (N + 1), ((seq N j).1.den * (seq N j).2.den) :=
      Finset.dvd_prod_of_mem (fun j => (seq N j).1.den * (seq N j).2.den)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hd : (seq N i).1.den ∣ M := dvd_trans (dvd_trans hd1 hd2) (dvd_mul_left _ 2)
    exact clearDen_cast (seq N i).1 M hx0 hd
  have hY_cast : ∀ i, i ≤ N → (Y i : ℚ) = (M : ℚ) * (seq N i).2 := by
    intro i hi
    rcases seq_inv N i hi with ⟨_, hy1, _, _⟩
    have hy0 : 0 ≤ (seq N i).2 := by linarith
    have hd1 : (seq N i).2.den ∣ (seq N i).1.den * (seq N i).2.den := dvd_mul_left _ _
    have hd2 : (seq N i).1.den * (seq N i).2.den ∣
        ∏ j ∈ Finset.range (N + 1), ((seq N j).1.den * (seq N j).2.den) :=
      Finset.dvd_prod_of_mem (fun j => (seq N j).1.den * (seq N j).2.den)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hd : (seq N i).2.den ∣ M := dvd_trans (dvd_trans hd1 hd2) (dvd_mul_left _ 2)
    exact clearDen_cast (seq N i).2 M hy0 hd
  have hX_gt1 : ∀ i, i ≤ N → 1 < X i := by
    intro i hi
    rcases seq_inv N i hi with ⟨_, _, _, hxlo⟩
    have h6N : (1 : ℚ) ≤ (6 : ℚ) ^ N := one_le_pow₀ (by norm_num)
    have hM2 : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge2
    have hq : (1 : ℚ) < (X i : ℚ) := by
      rw [hX_cast i hi]
      nlinarith
    exact_mod_cast hq
  have hY_gt1 : ∀ i, i ≤ N → 1 < Y i := by
    intro i hi
    rcases seq_inv N i hi with ⟨_, hy1, _, _⟩
    have hM2 : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM_ge2
    have hq : (1 : ℚ) < (Y i : ℚ) := by
      rw [hY_cast i hi]
      nlinarith
    exact_mod_cast hq
  let S : ℕ := D * M ^ 3
  have hS_pos : 0 < S := Nat.mul_pos (Nat.succ_pos _) (pow_pos hM_pos 3)
  have hXY_eq : ∀ i, i ≤ N → (X i) ^ 3 + (Y i) ^ 3 = S := by
    intro i hi
    have hq : ((X i ^ 3 + Y i ^ 3 : ℕ) : ℚ) = (S : ℚ) := by
      push_cast
      rw [hX_cast i hi, hY_cast i hi]
      have hseq := (seq_inv N i hi).1
      have hD : (D : ℚ) = (12 * (6 : ℚ) ^ N) ^ 3 + 1 := by
        dsimp [D]
        push_cast
        ring
      dsimp [S]
      push_cast
      rw [hD]
      calc
        ((M : ℚ) * (seq N i).1) ^ 3 + ((M : ℚ) * (seq N i).2) ^ 3
            = ((seq N i).1 ^ 3 + (seq N i).2 ^ 3) * (M : ℚ) ^ 3 := by ring
        _ = ((12 * (6 : ℚ) ^ N) ^ 3 + 1) * (M : ℚ) ^ 3 := by rw [hseq]
    exact_mod_cast hq
  have hY_strict : ∀ i j, i < j → j ≤ N → Y i < Y j := by
    intro i j hij hjN
    have hlt := seq_snd_strict N i j hij hjN
    have hMq : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_pos
    have hq : (Y i : ℚ) < (Y j : ℚ) := by
      rw [hY_cast i (Nat.le_of_lt (lt_of_lt_of_le hij hjN)), hY_cast j hjN]
      exact mul_lt_mul_of_pos_left hlt hMq
    exact_mod_cast hq
  let P : ℕ := ∏ i ∈ Finset.range (N + 1), X i
  have hP_pos : 0 < P :=
    Finset.prod_pos fun i hi => lt_trans Nat.zero_lt_one (hX_gt1 i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  let z : ℕ := P + 1
  have hz_gt1 : 1 < z := by omega
  have hz_pos : 0 < z := by omega
  let a : ℕ := z ^ k
  let b : ℕ := z ^ k
  let c : ℕ := S
  have ha_pos : 0 < a := pow_pos hz_pos k
  have hb_pos : 0 < b := pow_pos hz_pos k
  refine ⟨a, b, c, ha_pos, hb_pos, hS_pos, ?_⟩
  let E : Set (ℕ × ℕ × ℕ) :=
    {u : ℕ × ℕ × ℕ | u.1 + u.2.1 = u.2.2 ∧ ∃ x y z' : ℕ,
      1 < x ∧ 1 < y ∧ 1 < z' ∧ u = (a * x ^ 3, b * y ^ 3, c * z' ^ k) ∧
      Nat.gcd (Nat.gcd x y) z' = 1}
  let f : Fin (N + 1) → ℕ × ℕ × ℕ := fun i => (a * (X i.1) ^ 3, b * (Y i.1) ^ 3, c * z ^ k)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h2 : b * (Y i.1) ^ 3 = b * (Y j.1) ^ 3 := congrArg (fun u => u.2.1) hij
    have h3 : (Y i.1) ^ 3 = (Y j.1) ^ 3 := Nat.eq_of_mul_eq_mul_left hb_pos h2
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have hylt : Y i.1 < Y j.1 := hY_strict i.1 j.1 hlt (Nat.le_of_lt_succ j.2)
      have h3lt : (Y i.1) ^ 3 < (Y j.1) ^ 3 := Nat.pow_lt_pow_left hylt (by norm_num)
      omega
    · exact Fin.ext heq
    · have hylt : Y j.1 < Y i.1 := hY_strict j.1 i.1 hgt (Nat.le_of_lt_succ i.2)
      have h3lt : (Y j.1) ^ 3 < (Y i.1) ^ 3 := Nat.pow_lt_pow_left hylt (by norm_num)
      omega
  have hf_sub : Set.range f ⊆ E := by
    rintro u ⟨i, rfl⟩
    have hiN : i.1 ≤ N := Nat.le_of_lt_succ i.2
    refine ⟨?_, X i.1, Y i.1, z, hX_gt1 i.1 hiN, hY_gt1 i.1 hiN, hz_gt1, rfl, ?_⟩
    · dsimp [f, a, b, c]
      calc
        z ^ k * (X i.1) ^ 3 + z ^ k * (Y i.1) ^ 3 = z ^ k * ((X i.1) ^ 3 + (Y i.1) ^ 3) := by ring
        _ = z ^ k * S := by rw [hXY_eq i.1 hiN]
        _ = S * z ^ k := by ring
    · have hdvd : X i.1 ∣ P :=
        Finset.dvd_prod_of_mem X (Finset.mem_range.mpr i.2)
      exact gcd_gcd_succ_prod_eq_one (X i.1) (Y i.1) P hdvd
  have hcard : ((N + 1 : ℕ) : ENat) ≤ E.encard := by
    calc
      ((N + 1 : ℕ) : ENat) = (Set.univ : Set (Fin (N + 1))).encard := by simp
      _ = (Set.range f).encard := by rw [← Set.image_univ, hf_inj.encard_image]
      _ ≤ E.encard := Set.encard_le_encard hf_sub
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self N)) hcard
