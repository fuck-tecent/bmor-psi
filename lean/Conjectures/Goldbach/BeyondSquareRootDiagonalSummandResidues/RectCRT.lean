import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RectFibers

/- CRT and scalar estimates adapted from the contributors of
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
   Here the sides have independent lengths and arbitrary signed endpoints. -/
namespace GBDiag
open Finset
open scoped BigOperators
noncomputable section

/-- Chinese remainder theorem for sums of products of local factors. -/
private theorem blk7_crt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (p : ℕ) → (ι → ZMod p) → ℝ) (S : ℕ → ℝ) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) →
      ∀ (D : ℕ) [NeZero D], D = ∏ p ∈ P, p →
        ∑ r : ι → ZMod D, ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p)) =
          ∏ p ∈ P, S p := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ D _ hD
    simp only [Finset.prod_empty] at hD ⊢
    subst hD
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow,
      one_smul]
  | insert p P hpP ih =>
    intro hP hS D _ hD
    rw [Finset.prod_insert hpP] at hD
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hS' : ∀ q ∈ P, ∀ [NeZero q], ∑ z : ι → ZMod q, c q z = S q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hSp : ∑ z : ι → ZMod p, c p z = S p := hS p (Finset.mem_insert_self p P)
    set D' := ∏ q ∈ P, q with hD'
    have hD'0 : D' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP' q hq).ne_zero)
    have : NeZero D' := ⟨hD'0⟩
    have hcop : Nat.Coprime p D' := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hP' q hq)).mpr (fun h => hpP (h ▸ hq))
    subst hD
    have hcrt : ∀ x : ZMod (p * D'),
        ZMod.chineseRemainder hcop x = (((x.val : ℕ) : ZMod p), ((x.val : ℕ) : ZMod D')) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
      exact Prod.ext (Prod.fst_natCast _) (Prod.snd_natCast _)
    let E : (ι → ZMod (p * D')) ≃ (ι → ZMod p) × (ι → ZMod D') :=
      (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder hcop).toEquiv)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ r : ι → ZMod (p * D'), E r =
        ((fun i => (((r i).val : ℕ) : ZMod p)), (fun i => (((r i).val : ℕ) : ZMod D'))) := by
      intro r
      ext i
      · show (ZMod.chineseRemainder hcop (r i)).1 = _
        rw [hcrt]
      · show (ZMod.chineseRemainder hcop (r i)).2 = _
        rw [hcrt]
    rw [Fintype.sum_equiv E _
      (fun w => c p w.1 * ∏ q ∈ P, c q (fun i => (((w.2 i).val : ℕ) : ZMod q)))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hSp, ih hP' hS' D' rfl, Finset.prod_insert hpP]
    · intro r
      rw [hE r, Finset.prod_insert hpP]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      congr 1
      funext i
      rw [ZMod.val_natCast]
      apply (ZMod.natCast_eq_natCast_iff' _ _ q).mpr
      have hqD : q ∣ D' := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
      exact (Nat.mod_mod_of_dvd _ hqD).symm

/-- `(1 + a)^n ≤ 1 + (2^n - 1) a` on `[0, 1]`. -/
private theorem blk7_pow_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n ≤ 1 + (2 ^ n - 1) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ha2 : a * a ≤ a := by nlinarith
    calc (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * a) * (1 + a) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * (a * a) := by ring
      _ ≤ 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * a := by nlinarith
      _ = 1 + (2 ^ (n + 1) - 1) * a := by rw [pow_succ]; ring

private theorem sideError {D M L : ℕ} (hD : 0 < D) (hM : 1 ≤ M) (hL : M ≤ L) :
    1 - (D : ℝ) / M ≤ ((L / D : ℕ) : ℝ) * D / L ∧
    ((((L / D : ℕ) : ℝ) + 1) * D / L) ≤ 1 + (D : ℝ) / M := by
  have hmp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlp : 0 < (L : ℝ) := by exact_mod_cast le_trans hM hL
  have hq1 : ((L / D : ℕ) : ℝ) * D ≤ L := by exact_mod_cast Nat.div_mul_le_self L D
  have hq2 : (L : ℝ) < ((L / D : ℕ) : ℝ) * D + D := by
    exact_mod_cast Nat.lt_div_mul_add (a := L) hD
  have hdl : (D : ℝ) / L ≤ (D : ℝ) / M :=
    div_le_div_of_nonneg_left (by positivity) hmp (by exact_mod_cast hL)
  constructor
  · refine (sub_le_sub_left hdl 1).trans ?_
    rw [le_div_iff₀ hlp, sub_mul, div_mul_cancel₀ _ hlp.ne']
    linarith
  · refine le_trans ?_ (add_le_add_right hdl 1)
    rw [div_le_iff₀ hlp, add_mul, add_mul, div_mul_cancel₀ _ hlp.ne']
    linarith

private theorem ratioProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (I : ι → Finset ℤ) (x : ℝ) (D : ℕ) :
    (∏ i, u i * (D : ℝ) / (I i).card) * x =
      (∏ i, u i) * ((D : ℝ) ^ Fintype.card ι * x) / (Fintype.piFinset I).card := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_piFinset, Nat.cast_prod]
  ring

/-- CRT error for independent translated intervals. -/
theorem rectCRT {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (c : (p : ℕ) → (ι → ZMod p) → ℝ)
    (hc : ∀ p z, 0 ≤ c p z ∧ c p z ≤ 1) (S : ℕ → ℝ)
    (hS : ∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ p ∈ P, c p (fun i => (y i : ZMod p))) -
        ∏ p ∈ P, (S p / (p : ℝ) ^ Fintype.card ι)| ≤
      2 ^ Fintype.card ι * (∏ p ∈ P, (p : ℝ)) / M := by
  rw [Finset.expect_eq_sum_div_card]
  set t := Fintype.card ι with ht
  set D := ∏ p ∈ P, p with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have : NeZero D := ⟨hD0⟩
  have hDR : (D : ℝ) = ∏ p ∈ P, (p : ℝ) := by rw [hD, Nat.cast_prod]
  rw [← hDR]
  set x := ∏ p ∈ P, (S p / (p : ℝ) ^ t) with hx
  have hpos : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ t := fun p hp => by
    have := (hP p hp).pos
    positivity
  have hsum_le : ∀ p ∈ P, 0 ≤ S p ∧ S p ≤ (p : ℝ) ^ t := by
    intro p hp
    have : NeZero p := ⟨(hP p hp).ne_zero⟩
    rw [← hS p hp]
    refine ⟨Finset.sum_nonneg (fun z _ => (hc p z).1), ?_⟩
    calc ∑ z : ι → ZMod p, c p z ≤ ∑ _z : ι → ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun z _ => (hc p z).2)
      _ = (p : ℝ) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one]
          push_cast
          rfl
  have hx0 : 0 ≤ x := Finset.prod_nonneg (fun p hp =>
    div_nonneg (hsum_le p hp).1 (hpos p hp).le)
  have hx1 : x ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact div_nonneg (hsum_le p hp).1 (hpos p hp).le
    · intro p hp
      rw [div_le_one (hpos p hp)]
      exact (hsum_le p hp).2
  set F : (ι → ZMod D) → ℝ := fun r => ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p))
    with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => Finset.prod_nonneg (fun p _ => (hc p _).1)
  have hFy : ∀ y : ι → ℤ, F (fun i => (y i : ZMod D)) =
      ∏ p ∈ P, c p (fun i => (y i : ZMod p)) := by
    intro y
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    funext i
    rw [ZMod.natCast_val, ZMod.cast_intCast (Finset.dvd_prod_of_mem _ hp)]
  have hFsum : ∑ r, F r = (D : ℝ) ^ t * x := by
    rw [hF, blk7_crt c S P hP hS D hD, hx, hDR, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [(hpos p hp).ne']
  obtain ⟨hlo, hhi⟩ := rectFibers D I hI F hF0
  set B := ∑ y ∈ Fintype.piFinset I, ∏ p ∈ P, c p (fun i => (y i : ZMod p)) with hB
  have hB' : ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) = B :=
    Finset.sum_congr rfl (fun y _ => hFy y)
  rw [hB', hFsum] at hlo hhi
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun y _ => Finset.prod_nonneg (fun p _ => (hc p _).1))
  have hBL : B ≤ ((Fintype.piFinset I).card : ℝ) := by
    calc B ≤ ∑ _y ∈ Fintype.piFinset I, (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ =>
            Finset.prod_le_one₀ (fun p _ => (hc p _).1) (fun p _ => (hc p _).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hdp := Nat.pos_of_ne_zero hD0
  have hcard : 0 < ((Fintype.piFinset I).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    apply Finset.prod_pos
    intro i _
    exact_mod_cast hM.trans (hl i)
  rw [abs_le, mul_div_assoc]
  rcases le_or_gt D M with hDM | hDM
  · have hy : (D : ℝ) / M ≤ 1 := (div_le_one hMp).mpr (by exact_mod_cast hDM)
    have hy0 : 0 ≤ (D : ℝ) / M := by positivity
    have htle : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have hsid := fun i => sideError hdp hM (hl i)
    constructor
    · have hb : 1 - t * ((D : ℝ) / M) ≤ (1 - (D : ℝ) / M) ^ t := by
        have := one_add_mul_le_pow (a := -((D : ℝ) / M)) (by linarith) t
        simp only [mul_neg, ← sub_eq_add_neg] at this
        exact this
      have el : (1 - (D : ℝ) / M) ^ t ≤
          ∏ i, (((I i).card / D : ℕ) : ℝ) * D / (I i).card := by
        rw [ht, ← Finset.card_univ (α := ι), ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun i _ => (hsid i).1)
      have bl := mul_le_mul_of_nonneg_right (hb.trans el) hx0
      rw [ratioProd (fun i => (((I i).card / D : ℕ) : ℝ)) I x D] at bl
      have bl' := bl.trans (div_le_div_of_nonneg_right hlo hcard.le)
      have hyx := mul_le_mul_of_nonneg_left hx1
        (show (0:ℝ) ≤ t * ((D:ℝ)/M) by positivity)
      linarith [mul_le_mul_of_nonneg_right htle hy0]
    · have eu : (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1) * D / (I i).card) ≤
          (1 + (D : ℝ) / M) ^ t := by
        rw [ht, ← Finset.card_univ (α := ι), ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hsid i).2)
      have bu := mul_le_mul_of_nonneg_right
        (eu.trans (blk7_pow_le ((D:ℝ)/M) hy0 hy t)) hx0
      rw [ratioProd (fun i => (((I i).card / D : ℕ) : ℝ) + 1) I x D] at bu
      have bu' := (div_le_div_of_nonneg_right hhi hcard.le).trans bu
      have hyx := mul_le_mul_of_nonneg_left hx1 (mul_nonneg (sub_nonneg.mpr h2t) hy0)
      linarith
  · have h1 : 1 ≤ (D : ℝ) / M := by
      rw [le_div_iff₀ hMp, one_mul]
      exact_mod_cast hDM.le
    have hb' := (div_le_one hcard).mpr hBL
    have hb0 := div_nonneg hB0 hcard.le
    have h2 := one_le_mul_of_one_le_of_one_le h2t h1
    constructor <;> linarith

end
end GBDiag
