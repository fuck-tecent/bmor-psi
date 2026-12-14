import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.StageLow
import Conjectures.LonelyRunner.TwoFourAnchorSeparationCertificates.Value

/- The mask and block identities adapt the computation in
   Conjectures.LonelyRunner.ThreeAnchorShiftCertificate to direct phases. -/
namespace LR
open TF
open scoped Classical
noncomputable section

private def mem3 (w i j x : ℕ) : ℕ :=
  if Nat.mod (7*x) 401 < 41 ∨ Nat.mod (9*x+401-i) 401 < 41 ∨
    Nat.mod (w*x+401-j) 401 < 41 then 1 else 0

private def val3 (w y i j : ℕ) : ℕ :=
  let m := fee (mem3 w i j)
  123 - (∑ x ∈ Finset.range 401, mem3 w i j x) +
    (m 1 + m 201 + m 134 + m 301 + m 321 + m 67 + m 351 + m y)

private def un3 (w : ℕ) (s t : ZMod 401) :=
  arc 7 0 ∪ (arc 9 s ∪ arc w t)

private lemma mod3 (x : ℕ) : Nat.mod x 401 = (x : ZMod 401).val :=
  (ZMod.val_natCast 401 x).symm

private lemma diff3 (x : ℕ) (y : ZMod 401) :
    Nat.mod (x + 401 - y.val) 401 = ((x : ZMod 401) - y).val := by
  have h : y.val ≤ x + 401 := y.val_lt.le.trans (Nat.le_add_left _ _)
  rw [mod3, Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_zmod_val]

private lemma mem3_ok (w : ℕ) (s t : ZMod 401) (x : ℕ) :
    mem3 w s.val t.val x = if (x : ZMod 401) ∈ un3 w s t then 1 else 0 := by
  rw [mem3, diff3, diff3, mod3]
  simp only [un3, arc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, sub_zero, Nat.cast_mul, Nat.cast_ofNat]

private lemma count3 (w i j : ℕ) (hw : (w : ZMod 401) ≠ 0) (hi : i < 401) (hj : j < 401) :
    (∑ x ∈ Finset.range 401, mem3 w i j x) ≤ 123 := by
  have e := mem_card (mem3_ok w i j)
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at e
  rw [e, un3]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (arc_card (by decide) _)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (arc_card (by decide) _) (arc_card hw _))))

private lemma val3_bound (w y i j : ℕ) : val3 w y i j ≤ 451 := by
  have hf (k : ℕ) : fee (mem3 w i j) k ≤ 41 := by
    unfold fee taMinWin
    apply le_trans (Finset.inf'_le _ (Finset.mem_range.mpr (show 0 < 401 by decide)))
    unfold taWin
    apply le_trans (Finset.sum_le_sum (g := fun _ => (1:ℕ)) ?_)
    · simp
    intro x _
    simp only [mem3]
    split <;> decide
  unfold val3
  exact Nat.add_le_add (Nat.sub_le _ _)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (hf 1) (hf 201)) (hf 134)) (hf 301)) (hf 321))
        (hf 67)) (hf 351)) (hf y))

private theorem mask3_eq (w l b x : ℕ) (hb : l + b ≤ 401) :
    taMask w l b x = taPack (401*b) (fun i => mem3 w (l + i / 401) (Nat.mod i 401) x) := by
  simp only [taMask]
  split
  · rename_i h
    rw [taOnes_eq]
    exact taP_ext _ _ _ (fun i _ => by simp [mem3, h])
  · rename_i h
    have hr := taM_miss l b (9*x) (fun i => 1024 ^ (401 * i))
      (fun q => taRows (min b (q - l))) hb (fun _ => taM_rows _)
    have hc := taM_miss 0 401 (w*x) (fun j => 1024 ^ j)
      (fun q => taOnes (min 401 q)) (by decide) (fun q => by
        simp only [taOnes_eq, taPack, one_mul, Nat.sub_zero])
    simp only [Nat.zero_add] at hc
    rw [hr, hc, taOnes_eq, taM_prod b (fun i => taM_gap (9*x) (l+i)) (taM_gap (w*x)),
      taP_sub _ _ _ ?_]
    · apply taP_ext
      intro i _
      simp only [taM_gap, mem3, h, false_or]
      split_ifs <;> omega
    · intro i _
      unfold taM_gap
      split_ifs <;> decide

private theorem block3_eq (w y l b : ℕ) (hw : (w : ZMod 401) ≠ 0) (hb : l + b ≤ 401) :
    taBlock w y l b = taPack (401*b) (fun i => val3 w y (l + i / 401) (Nat.mod i 401)) := by
  let f := fun (i x : ℕ) => mem3 w (l + i / 401) (Nat.mod i 401) x
  have hf (i x : ℕ) : f i x ≤ 1 := by
    unfold f mem3
    split <;> decide
  have hu : taMask w l b = fun x => taPack (401*b) (fun i => f i x) := by
    funext x
    exact mask3_eq w l b x hb
  have hs : taSum (taMask w l b) 401 =
      taPack (401*b) (fun i => ∑ x ∈ Finset.range 401, f i x) := by
    rw [hu]
    exact taP_sum (401*b) 401 f
  have hm (a : ℕ) : taMinimum (401*b) (taMask w l b) a =
      taPack (401*b) (fun i => fee (mem3 w (l + i / 401) (Nat.mod i 401)) a) := by
    rw [hu]
    exact taMin_eq (401*b) a f hf
  have hle (i : ℕ) (hi : i < 401*b) : (∑ x ∈ Finset.range 401, f i x) ≤ 123 := by
    have hq : l + i / 401 < 401 := by omega
    exact count3 w _ _ hw hq (Nat.mod_lt i (by decide))
  dsimp only [taBlock]
  rw [taP_const, hs, taP_sub (401*b) (fun _ => 123)
    (fun i => ∑ x ∈ Finset.range 401, f i x) hle]
  simp only [hm, taP_add, val3, f]

private lemma score3_sum (v : Fin 11 → ZMod 401) (F : ZMod 401 → ℕ) :
    (∑ r : Fin 11, if r ∈ J then 0 else F (v r)) =
      F (v 0) + F (v 1) + F (v 2) + F (v 3) + F (v 4) + F (v 5) + F (v 7) + F (v 9) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

private lemma val3_score {w y : ℕ} {v : Fin 11 → ZMod 401}
    (hv : (v = v₁ ∧ w = 71 ∧ y = 234) ∨ (v = v₂ ∧ w = 150 ∧ y = 101))
    (s : Fin 11 → ZMod 401) (hs : s 6 = 0) :
    val3 w y (s 8).val (s 10).val = score v J s := by
  let U := un3 w (s 8) (s 10)
  let F := fun a => lo (fun h => (U ∩ arc a h).card)
  have he : J.biUnion (fun i => arc (v i) (s i)) = U := by
    simp only [J, Finset.biUnion_insert, Finset.singleton_biUnion, hs, U, un3]
    rcases hv with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> rfl
  have hm := mem3_ok w (s 8) (s 10)
  have ht (a : ZMod 401) (i : ℕ) (hi : a * (i : ZMod 401) = 1) :
      fee (mem3 w (s 8).val (s 10).val) i = F a := min_card hm a i hi
  have hy : v 9 * (y : ZMod 401) = 1 := by
    rcases hv with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> decide
  unfold score
  rw [he]
  change _ = 41 * J.card - U.card + ∑ r : Fin 11, if r ∈ J then 0 else F (v r)
  rw [score3_sum, show J.card = 3 by decide]
  dsimp only [val3]
  rw [mem_card hm, ht 1 1 (by decide), ht 2 201 (by decide), ht 3 134 (by decide),
    ht 4 301 (by decide), ht 5 321 (by decide), ht 6 67 (by decide), ht 8 351 (by decide),
    ht _ _ hy]
  rcases hv with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> rfl

theorem stage {w y l b : ℕ} {v : Fin 11 → ZMod 401}
    (L : List (ℕ × ℕ)) (hb : l+b ≤ 401) (hc : L.length < 1023)
    (hk : taFlags w y l b + lowBits l b L = taOnes (401*b))
    (hv : (v = v₁ ∧ w = 71 ∧ y = 234) ∨ (v = v₂ ∧ w = 150 ∧ y = 101))
    (s : Fin 11 → ZMod 401) (hs : s 6 = 0) (hr : l ≤ (s 8).val ∧ (s 8).val < l+b) :
    51 ≤ score v J s ∨ ((s 8).val, (s 10).val) ∈ L := by
  have hw : (w : ZMod 401) ≠ 0 := by
    rcases hv with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide
  obtain ⟨g, eg, ub, mem⟩ := lowBits_eq l b L
  let f := fun k => 461 + val3 w y (l+k/401) (Nat.mod k 401)
  have hf : ∀ k, k < 401*b → f k < 1024 := by
    intro k _
    unfold f
    have := val3_bound w y (l+k/401) (Nat.mod k 401)
    omega
  change taMark (401*b) (461 * taOnes (401*b) + taBlock w y l b) + _ = _ at hk
  rw [taP_const, block3_eq w y l b hw hb, taP_add, taMark_pack _ f hf, eg,
    taP_add, taOnes_eq] at hk
  have hg : ∀ k, k < 401*b → f k / 512 + g k < 1024 := by
    intro k hk'
    have := hf k hk'
    have := ub k
    omega
  let i := (s 10).val + 401 * ((s 8).val - l)
  have hj := (s 10).val_lt
  have hi : i < 401*b := by unfold i; omega
  have hd : l + i / 401 = (s 8).val := by unfold i; omega
  have hm : Nat.mod i 401 = (s 10).val :=
    Eq.trans (Nat.add_mul_mod_self_left _ _ _) (Nat.mod_eq_of_lt hj)
  by_cases hzero : g i = 0
  · left
    have he := taPack_inj (401*b) _ (fun _ => 1) hg (fun _ _ => by decide) hk i hi
    change (461 + val3 w y (l+i/401) (Nat.mod i 401)) / 512 + g i = 1 at he
    rw [hd, hm, val3_score hv s hs, hzero] at he
    omega
  · right
    have := mem i hzero
    rwa [hd, hm] at this

end
end LR
