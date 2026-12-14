import Conjectures.LonelyRunner.NineBlocksOverlapCoverBound
import Conjectures.LonelyRunner.Grid443ThirteenBlockCertificate
import Conjectures.LonelyRunner.StrictTimeFromModularStripSurplus
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Grid443ThreeSurvAux

private def S443 (d v : ZMod 443) : Finset (ZMod 443) :=
  Finset.univ.filter (fun x => (d * x - v).val < 43)

private def B443 : Fin 13 → Finset (ZMod 443) :=
  ![{161,121},{154,135},{200,43},{20,40},{21,42},{91,182},
    {68},{69},{116},{173},{196},{202},{205}]

private def A443 : Finset (ZMod 443) :=
  {20,21,40,42,43,68,69,91,116,121,135,154,161,173,182,196,200,202,205}

private def blkIdxNat (n : ℕ) : Fin 13 :=
  if n = 161 ∨ n = 121 then 0
  else if n = 154 ∨ n = 135 then 1
  else if n = 200 ∨ n = 43 then 2
  else if n = 20 ∨ n = 40 then 3
  else if n = 21 ∨ n = 42 then 4
  else if n = 91 ∨ n = 182 then 5
  else if n = 68 then 6
  else if n = 69 then 7
  else if n = 116 then 8
  else if n = 173 then 9
  else if n = 196 then 10
  else if n = 202 then 11
  else 12

private def blkIdx (x : ZMod 443) : Fin 13 := blkIdxNat x.val

private def A443Nat : List ℕ :=
  [20,21,40,42,43,68,69,91,116,121,135,154,161,173,182,196,200,202,205]

private lemma mem_A443_val (x : ZMod 443) (hx : x ∈ A443) : x.val ∈ A443Nat := by
  simp only [A443, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma mem_B443_blkIdx (x : ZMod 443) (hx : x ∈ A443) : x ∈ B443 (blkIdx x) := by
  simp only [A443, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma A443_ne_zero (x : ZMod 443) (hx : x ∈ A443) : x ≠ 0 := by
  have hv := mem_A443_val x hx
  have hpos : ∀ n ∈ A443Nat, 0 < n ∧ n < 443 := by decide
  obtain ⟨h1, _⟩ := hpos x.val hv
  intro h0
  rw [h0] at h1
  exact Nat.lt_irrefl 0 h1

private lemma blkIdx_conflict (x : ZMod 443) (hx : x ∈ A443) (y : ZMod 443) (hy : y ∈ A443)
    (hne : x ≠ y) (hblk : blkIdx x = blkIdx y) :
    2 * x = y ∨ 2 * x = -y ∨ 2 * y = x ∨ 2 * y = -x := by
  have hx' := mem_A443_val x hx
  have hy' := mem_A443_val y hy
  have hne' : x.val ≠ y.val := fun h => hne (by rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h])
  have hall : ∀ a ∈ A443Nat, ∀ b ∈ A443Nat, a ≠ b → blkIdxNat a = blkIdxNat b →
      (2 * a) % 443 = b ∨ (2 * a + b) % 443 = 0 ∨ (2 * b) % 443 = a ∨ (2 * b + a) % 443 = 0 := by
    decide
  rcases hall x.val hx' y.val hy' hne' hblk with h | h | h | h
  · left
    have hc : (((2 * x.val) % 443 : ℕ) : ZMod 443) = (y.val : ZMod 443) := congrArg Nat.cast h
    rw [ZMod.natCast_mod] at hc
    simpa [ZMod.natCast_zmod_val] using hc
  · right; left
    have hc : (((2 * x.val + y.val) % 443 : ℕ) : ZMod 443) = 0 := by rw [h]; simp
    rw [ZMod.natCast_mod] at hc
    push_cast at hc
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
    exact eq_neg_of_add_eq_zero_left hc
  · right; right; left
    have hc : (((2 * y.val) % 443 : ℕ) : ZMod 443) = (x.val : ZMod 443) := congrArg Nat.cast h
    rw [ZMod.natCast_mod] at hc
    simpa [ZMod.natCast_zmod_val] using hc
  · right; right; right
    have hc : (((2 * y.val + x.val) % 443 : ℕ) : ZMod 443) = 0 := by rw [h]; simp
    rw [ZMod.natCast_mod] at hc
    push_cast at hc
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
    exact eq_neg_of_add_eq_zero_left hc

private lemma card_S443 {d : ZMod 443} (hd : d ≠ 0) (v : ZMod 443) :
    (S443 d v).card = 43 := by
  have : Fact (Nat.Prime 443) := ⟨by norm_num⟩
  rw [← Finset.card_range 43]
  refine Finset.card_bij (fun x _ => (d * x - v).val) ?_ ?_ ?_
  · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ hxy
    have h1 : d * x - v = d * y - v := by
      rw [← ZMod.natCast_zmod_val (d * x - v), ← ZMod.natCast_zmod_val (d * y - v), hxy]
    exact mul_left_cancel₀ hd (sub_left_inj.mp h1)
  · intro r hr
    have hr' := Finset.mem_range.mp hr
    refine ⟨d⁻¹ * (v + (r : ZMod 443)), ?_, ?_⟩
    · simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : d * (d⁻¹ * (v + (r : ZMod 443))) - v = (r : ZMod 443) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel_left]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]; exact hr'
    · have heq : d * (d⁻¹ * (v + (r : ZMod 443))) - v = (r : ZMod 443) := by
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, add_sub_cancel_left]
      rw [heq, ZMod.val_natCast_of_lt (by omega)]

theorem survivors_ge_three
    (hcert : ∀ s t : ZMod 443, ∃ w : Fin 13 → ℕ,
      (∀ j, ∀ d ∈ B443 j, ∀ v : ZMod 443, w j ≤ ((S443 1 0 ∪ S443 133 s ∪ S443 165 t) ∩ S443 d v).card) ∧
      76 + (∑ j, (8 - w j)) ≤ (129 - (S443 1 0 ∪ S443 133 s ∪ S443 165 t).card) + 72)
    (d : Fin 12 → ZMod 443) (hinj : Function.Injective d)
    (hd0 : d 0 = 1) (hd1 : d 1 = 133) (hd2 : d 2 = 165)
    (hdA : ∀ i, 3 ≤ i.val → d i ∈ A443)
    (hd2x : ∀ i j, i ≠ j → 2 * d i ≠ d j ∧ 2 * d i ≠ -d j)
    (s : Fin 12 → ZMod 443) :
    3 ≤ (Finset.univ.filter (fun x : ZMod 443 =>
      ∀ i, 43 ≤ (d i * x - s i).val)).card := by
  classical
  -- Shift x by s 0 so that s' 0 = 0
  let s' : Fin 12 → ZMod 443 := fun i => s i - d i * s 0
  have hs'0 : s' 0 = 0 := by simp [s', hd0]
  have hshift :
      (Finset.univ.filter (fun x : ZMod 443 => ∀ i, 43 ≤ (d i * x - s i).val)).card =
      (Finset.univ.filter (fun x : ZMod 443 => ∀ i, 43 ≤ (d i * x - s' i).val)).card := by
    refine Finset.card_bij (fun x _ => x - s 0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i
      have heq : d i * (x - s 0) - s' i = d i * x - s i := by simp [s']; ring
      rw [heq]; exact hx i
    · intro x _ y _ hxy; exact sub_left_inj.mp hxy
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + s 0, ?_, add_sub_cancel_right y (s 0)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have heq : d i * (y + s 0) - s i = d i * y - s' i := by simp [s']; ring
      rw [heq]; exact hy i
  rw [hshift]
  let U : Finset (ZMod 443) := S443 1 0 ∪ S443 133 (s' 1) ∪ S443 165 (s' 2)
  let tail : Fin 9 → Fin 12 := fun k => ⟨k.val + 3, by omega⟩
  let strips : Fin 9 → Finset (ZMod 443) := fun k => S443 (d (tail k)) (s' (tail k))
  let jmap : Fin 9 → Fin 13 := fun k => blkIdx (d (tail k))
  have hj_inj : Function.Injective jmap := by
    intro k1 k2 hjk
    by_contra hne
    have htn : tail k1 ≠ tail k2 := by
      intro ht
      apply hne
      ext
      have := congrArg Fin.val ht
      dsimp [tail] at this
      omega
    have hdn : d (tail k1) ≠ d (tail k2) := fun he => htn (hinj he)
    have h1A : d (tail k1) ∈ A443 := hdA (tail k1) (by dsimp [tail]; omega)
    have h2A : d (tail k2) ∈ A443 := hdA (tail k2) (by dsimp [tail]; omega)
    rcases blkIdx_conflict _ h1A _ h2A hdn hjk with h | h | h | h
    · exact (hd2x (tail k1) (tail k2) htn).1 h
    · exact (hd2x (tail k1) (tail k2) htn).2 h
    · exact (hd2x (tail k2) (tail k1) htn.symm).1 h
    · exact (hd2x (tail k2) (tail k1) htn.symm).2 h
  have hU_card : U.card ≤ 129 := by
    have h0 : (S443 1 0).card = 43 := card_S443 (by decide) 0
    have h1 : (S443 133 (s' 1)).card = 43 := card_S443 (by decide) (s' 1)
    have h2 : (S443 165 (s' 2)).card = 43 := card_S443 (by decide) (s' 2)
    have hle1 := Finset.card_union_le (S443 1 0 ∪ S443 133 (s' 1)) (S443 165 (s' 2))
    have hle2 := Finset.card_union_le (S443 1 0) (S443 133 (s' 1))
    dsimp [U]; omega
  have hstrips_card : ∀ k : Fin 9, (strips k).card = 43 := by
    intro k
    have hA : d (tail k) ∈ A443 := hdA (tail k) (by dsimp [tail]; omega)
    exact card_S443 (A443_ne_zero _ hA) (s' (tail k))
  obtain ⟨w, hw_bd, hw_sum⟩ := hcert (s' 1) (s' 2)
  have hw_strips : ∀ k : Fin 9, w (jmap k) ≤ (U ∩ strips k).card := by
    intro k
    have hA : d (tail k) ∈ A443 := hdA (tail k) (by dsimp [tail]; omega)
    exact hw_bd (jmap k) (d (tail k)) (mem_B443_blkIdx _ hA) (s' (tail k))
  have hnine := Conjectures.LonelyRunner.NineBlocksOverlapCoverBound
    U strips jmap w 8 hU_card hj_inj hstrips_card hw_strips
  have hw_sum' : 76 + (∑ j, (8 - w j)) ≤ (129 - U.card) + 72 := hw_sum
  have hcov_le : (U ∪ Finset.univ.biUnion strips).card ≤ 440 := by omega
  have hcompl :
      Finset.univ \ (U ∪ Finset.univ.biUnion strips) ⊆
        Finset.univ.filter (fun x : ZMod 443 => ∀ i, 43 ≤ (d i * x - s' i).val) := by
    intro x hx
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, not_or, not_exists] at hx
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, hrest⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [hd0, hs'0]
      simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h0
      exact h0
    by_cases hi1 : i = 1
    · subst hi1; rw [hd1]
      simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1
      exact h1
    by_cases hi2 : i = 2
    · subst hi2; rw [hd2]
      simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2
      exact h2
    have hge3 : 3 ≤ i.val := by
      have hi_lt := i.isLt
      have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
      omega
    let k : Fin 9 := ⟨i.val - 3, by omega⟩
    have htk : tail k = i := by ext; dsimp [tail, k]; omega
    have hk := hrest k
    dsimp only [strips] at hk
    rw [htk] at hk
    simp only [S443, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact hk
  have hsub_card := Finset.card_le_card hcompl
  have hsdiff_card : (Finset.univ \ (U ∪ Finset.univ.biUnion strips)).card =
      443 - (U ∪ Finset.univ.biUnion strips).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  omega

end Grid443ThreeSurvAux

theorem Conjectures.LonelyRunner.Grid443ThreeSurvivorsAndStrictGoodTime : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let A : Finset (ZMod 443) :=
      {20,21,40,42,43,68,69,91,116,121,135,154,161,173,182,196,200,202,205}
    ∀ d : Fin 12 → ZMod 443, Function.Injective d →
      d 0 = 1 → d 1 = 133 → d 2 = 165 →
      (∀ i, 3 ≤ i.val → d i ∈ A) →
      (∀ i j, i ≠ j → 2 * d i ≠ d j ∧ 2 * d i ≠ -d j) →
      (∀ s : Fin 12 → ZMod 443, 3 ≤ (Finset.univ.filter (fun x : ZMod 443 =>
        ∀ i, 43 ≤ (d i * x - s i).val)).card) ∧
      ∀ (u : ZMod 443) (v : Fin 12 → ℤ) (b : Fin 8 → ℤ),
        IsUnit u → (∀ j, b j ≠ 0) → (∀ i, v i ≠ 0) →
        (∀ i, (v i : ZMod 443) = u * d i ∨ (v i : ZMod 443) = -(u * d i)) →
        ∀ (θ : Fin 12 → ℝ) (φ : Fin 8 → ℝ),
          (15 : ℝ) / 9303 ≤ MeasureTheory.volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
            (∀ i, 1 / 21 < ρ (θ i + (v i : ℝ) * t)) ∧
            (∀ j, 1 / 21 < ρ (φ j + 443 * (b j : ℝ) * t))}) := by
  classical
  intro ρ A d hinj hd0 hd1 hd2 hdA hd2x
  have hcert : ∀ s t : ZMod 443, ∃ w : Fin 13 → ℕ,
      (∀ j, ∀ a ∈ Grid443ThreeSurvAux.B443 j, ∀ v : ZMod 443,
        w j ≤ ((Grid443ThreeSurvAux.S443 1 0 ∪ Grid443ThreeSurvAux.S443 133 s ∪
          Grid443ThreeSurvAux.S443 165 t) ∩ Grid443ThreeSurvAux.S443 a v).card) ∧
      76 + (∑ j, (8 - w j)) ≤ (129 - (Grid443ThreeSurvAux.S443 1 0 ∪
        Grid443ThreeSurvAux.S443 133 s ∪ Grid443ThreeSurvAux.S443 165 t).card) + 72 := by
    intro s t
    obtain ⟨w, hw1, hw2⟩ := Conjectures.LonelyRunner.Grid443ThirteenBlockCertificate s t
    refine ⟨w, ?_, ?_⟩
    · intro j a ha v
      have hB : a ∈ (![{161,121},{154,135},{200,43},{20,40},{21,42},{91,182},
          {68},{69},{116},{173},{196},{202},{205}] : Fin 13 → Finset (ZMod 443)) j := by
        simpa [Grid443ThreeSurvAux.B443] using ha
      have hEq :
          ((Grid443ThreeSurvAux.S443 1 0 ∪ Grid443ThreeSurvAux.S443 133 s ∪
            Grid443ThreeSurvAux.S443 165 t) ∩ Grid443ThreeSurvAux.S443 a v).card =
          ((Finset.univ.filter (fun x : ZMod 443 => (1 * x - 0).val < 43) ∪
            Finset.univ.filter (fun x : ZMod 443 => (133 * x - s).val < 43) ∪
            Finset.univ.filter (fun x : ZMod 443 => (165 * x - t).val < 43)) ∩
            Finset.univ.filter (fun x : ZMod 443 => (a * x - v).val < 43)).card :=
        congrArg Finset.card (by ext x; simp [Grid443ThreeSurvAux.S443])
      rw [hEq]
      exact hw1 j a hB v
    · have hEq :
          (Grid443ThreeSurvAux.S443 1 0 ∪ Grid443ThreeSurvAux.S443 133 s ∪
            Grid443ThreeSurvAux.S443 165 t).card =
          (Finset.univ.filter (fun x : ZMod 443 => (1 * x - 0).val < 43) ∪
            Finset.univ.filter (fun x : ZMod 443 => (133 * x - s).val < 43) ∪
            Finset.univ.filter (fun x : ZMod 443 => (165 * x - t).val < 43)).card :=
        congrArg Finset.card (by ext x; simp [Grid443ThreeSurvAux.S443])
      rw [hEq]
      exact hw2
  have hdA' : ∀ i, 3 ≤ i.val → d i ∈ Grid443ThreeSurvAux.A443 := fun i hi => by
    have h := hdA i hi
    simpa [A, Grid443ThreeSurvAux.A443] using h
  have hsurv : ∀ s : Fin 12 → ZMod 443, 3 ≤ (Finset.univ.filter (fun x : ZMod 443 =>
      ∀ i, 43 ≤ (d i * x - s i).val)).card :=
    Grid443ThreeSurvAux.survivors_ge_three hcert d hinj hd0 hd1 hd2 hdA' hd2x
  refine ⟨hsurv, ?_⟩
  intro u v b hu hb0 hv0 hvpm θ φ
  have hdnz : ∀ i : Fin 12, d i ≠ 0 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; rw [hd0]; decide
    by_cases hi1 : i = 1
    · subst hi1; rw [hd1]; decide
    by_cases hi2 : i = 2
    · subst hi2; rw [hd2]; decide
    have hge3 : 3 ≤ i.val := by
      have hne0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hne1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hne2 : i.val ≠ 2 := fun h => hi2 (Fin.ext h)
      omega
    exact Grid443ThreeSurvAux.A443_ne_zero _ (hdA' i hge3)
  have hstrict := Conjectures.LonelyRunner.StrictTimeFromModularStripSurplus
    d 3 (by norm_num) hdnz (Or.inr hsurv) u v b hu hb0 hv0 hvpm θ φ (1 / 21) (by norm_num) (by norm_num)
  have hlhs : (((3 : ℕ) : ℝ) * (1 - 16 * ((1 : ℝ) / 21)) -
      12 * max (0 : ℝ) (886 * ((1 : ℝ) / 21) - 43)) / 443 = (15 : ℝ) / 9303 := by
    have hmax : max (0 : ℝ) (886 * ((1 : ℝ) / 21) - 43) = 0 :=
      max_eq_left (by norm_num)
    rw [hmax]
    norm_num
  rw [hlhs] at hstrict
  exact hstrict
