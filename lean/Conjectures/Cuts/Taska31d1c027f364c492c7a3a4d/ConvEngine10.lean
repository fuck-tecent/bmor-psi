import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine7

open scoped BigOperators

namespace TA31D

/-! ### Part 8A: `eval_cH_bound`, `fastInitCursorOpt`, `rcmFastOK`, and `buildChunkHc16Fast` -/

theorem eval_cH_bound {rl N lN_lo lN_hi bSum nBinsP u v bLo bC : ℕ}
    (hrl18 : rl ≤ 18) (hN1 : 1 ≤ N)
    (hlog : (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) ∧ (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ))
    (hu : (bLo : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ))
    (hv : (bC : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (v : ℝ))
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u * v ≤ N)
    (hclip : bLo + bC < bSum + nBinsP ∨ lN_hi >>> (48 - rl) < bSum + nBinsP) :
    let K_hi := lN_hi >>> (48 - rl)
    let cH := if K_hi < bSum then 0 else min (K_hi - bSum + 1) nBinsP
    bLo + bC < bSum + cH := by
  intro K_hi cH
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hlog_le : Real.log ((u : ℝ) * (v : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (mul_pos hu0 hv0) (by exact_mod_cast huv)
  have hR_nn : (0 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) := by positivity
  have hsum_le : ((bLo + bC : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [Real.log_mul hu0.ne' hv0.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le hR_nn
    rw [mul_add] at hmul
    push_cast at hu hv hmul ⊢; linarith
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
  have hdiv_gt : (lN_hi : ℝ) < ((K_hi : ℝ) + 1) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    dsimp [K_hi]; rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul lN_hi (2 ^ (48 - rl)) (by positivity)
  have hltR : ((bLo + bC : ℕ) : ℝ) < (K_hi : ℝ) + 1 := by
    rw [hls] at hlog; have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
    nlinarith
  have hltN : bLo + bC < K_hi + 1 := by exact_mod_cast hltR
  dsimp [cH]; split_ifs with hlt
  · omega
  · rcases hclip with h1 | h2
    · by_cases hm : K_hi - bSum + 1 ≤ nBinsP
      · rw [Nat.min_eq_left hm]; omega
      · rw [Nat.min_eq_right (by omega)]; exact h1
    · rw [Nat.min_eq_left (by omega)]; omega



/-! ### Part 8B: `O(log N)` Fast Cursor Init (`fastInitCursorOpt`), `runChunkSweepFast`, `sweepHybridFinalFast` -/

noncomputable def forceSp {α : Type} : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b, c) :: rest, k =>
    forceNat a fun a' => forceNat b fun b' => forceNat c fun c' =>
      forceSp rest fun rest' => k ((a', b', c') :: rest')

theorem forceSp_eq {α : Type} (l : List (ℕ × ℕ × ℕ)) (k : List (ℕ × ℕ × ℕ) → α) :
    forceSp l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x rest ih => rcases x with ⟨a, b, c⟩; simp only [forceSp, forceNat_eq, ih]

noncomputable def mkFoldMasks (S : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => allBitsRaw (Nat.mul (Nat.shiftLeft 1 d) S) :: mkFoldMasks S d

noncomputable def forceNatList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k => forceNat x fun x' => forceNatList xs fun xs' => k (x' :: xs')

theorem forceNatList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) :
    forceNatList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [forceNatList, forceNat_eq, ih]

noncomputable def foldPow2M (S : ℕ) : ℕ → List ℕ → ℕ → ℕ → (ℕ × ℕ)
  | 0, _, C, W => (C, W)
  | d + 1, m :: ms, C, W =>
    let halfBits := Nat.mul (Nat.shiftLeft 1 d) S
    forceNat (Nat.land C m) fun loC =>
    forceNat (Nat.shiftRight C halfBits) fun hiC =>
    forceNat (Nat.land W m) fun loW =>
    forceNat (Nat.shiftRight W halfBits) fun hiW =>
    forceNat (Nat.add loC hiC) fun C' =>
    forceNat (Nat.add (Nat.add loW hiW) (Nat.shiftLeft hiC d)) fun W' =>
      foldPow2M S d ms C' W'
  | _, [], C, W => (C, W)

theorem packW_split_low_hi {W n m : ℕ} {f : ℕ → ℕ}
    (hm : m ≤ n) (hf : ∀ t < n, f t < 2 ^ W) :
    (packW W n f &&& allBits (m * W)) = packW W m f ∧
    (packW W n f >>> (m * W)) = packW W (n - m) (fun t => f (m + t)) := by
  have hde : packW W n f = packW W m f + packW W (n - m) (fun t => f (m + t)) * 2 ^ (m * W) := by
    rw [← Nat.shiftLeft_eq, show m * W = W * m by ring, packW_append, show m + (n - m) = n by omega]
    unfold packW; refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : i < m
    · simp [h1]
    · simp [h1, show m + (i - m) = i by omega]
  have hlt : packW W m f < 2 ^ (m * W) := by
    rw [show m * W = W * m by ring]
    exact packW_lt (fun t ht => hf t (lt_of_lt_of_le ht hm))
  constructor
  · rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, hde, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.shiftRight_eq_div_pow, hde, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]

private theorem foldPow2M_sound {phi : ℕ} :
    ∀ (d : ℕ) (fc fw : ℕ → ℕ → ℕ),
      (∀ t < 2 ^ d, ∀ j < phi, fc t j < 2 ^ 64) →
      (∀ t < 2 ^ d, ∀ j < phi, fw t j < 2 ^ 64) →
      (∀ j < phi, (∑ t ∈ Finset.range (2 ^ d), fc t j) < 2 ^ 64) →
      (∀ j < phi, (∑ t ∈ Finset.range (2 ^ d), (fw t j + t * fc t j)) < 2 ^ 64) →
      foldPow2M (64 * phi) d (mkFoldMasks (64 * phi) d)
        (packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fc t)))
        (packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fw t))) =
      (packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ d), fc t j),
       packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ d), (fw t j + t * fc t j))) := by
  intro d; induction d with
  | zero => intro fc fw _ _ _ _; unfold foldPow2M; simp [packW]
  | succ d ih =>
    intro fc fw hfc hfw hsumC hsumW
    unfold mkFoldMasks foldPow2M; dsimp only; simp only [forceNat_eq]
    have hsh1 : Nat.shiftLeft 1 d = 2 ^ d := by change 1 <<< d = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    have h2s : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, Nat.mul_two]
    have hfc_pk : ∀ t < 2 ^ (d + 1), packW 64 phi (fc t) < 2 ^ (64 * phi) := fun t ht => packW_lt (hfc t ht)
    have hfw_pk : ∀ t < 2 ^ (d + 1), packW 64 phi (fw t) < 2 ^ (64 * phi) := fun t ht => packW_lt (hfw t ht)
    have hspC := packW_split_low_hi (W := 64 * phi) (n := 2 ^ (d + 1)) (m := 2 ^ d) (by omega) hfc_pk
    have hspW := packW_split_low_hi (W := 64 * phi) (n := 2 ^ (d + 1)) (m := 2 ^ d) (by omega) hfw_pk
    have hsub : 2 ^ (d + 1) - 2 ^ d = 2 ^ d := by omega
    rw [hsub] at hspC hspW
    change foldPow2M (64 * phi) d (mkFoldMasks (64 * phi) d)
      ((packW (64 * phi) (2 ^ (d + 1)) (fun t => packW 64 phi (fc t)) &&& allBitsRaw (Nat.shiftLeft 1 d * (64 * phi))) +
       (packW (64 * phi) (2 ^ (d + 1)) (fun t => packW 64 phi (fc t)) >>> (Nat.shiftLeft 1 d * (64 * phi))))
      (((packW (64 * phi) (2 ^ (d + 1)) (fun t => packW 64 phi (fw t)) &&& allBitsRaw (Nat.shiftLeft 1 d * (64 * phi))) +
        (packW (64 * phi) (2 ^ (d + 1)) (fun t => packW 64 phi (fw t)) >>> (Nat.shiftLeft 1 d * (64 * phi)))) +
       ((packW (64 * phi) (2 ^ (d + 1)) (fun t => packW 64 phi (fc t)) >>> (Nat.shiftLeft 1 d * (64 * phi))) <<< d)) = _
    rw [hsh1, allBitsRaw_eq, hspC.1, hspC.2, hspW.1, hspW.2]
    have hshC : packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fc (2 ^ d + t))) <<< d =
        packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fun j => 2 ^ d * fc (2 ^ d + t) j)) := by
      rw [Nat.shiftLeft_eq]; unfold packW; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_right_comm]; congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hshC, packW_add, packW_add, packW_add]
    have hCeq : packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fc t) + packW 64 phi (fc (2 ^ d + t))) =
        packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fun j => fc t j + fc (2 ^ d + t) j)) := by
      unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) (packW_add _ _ _ _)
    have hWeq : packW (64 * phi) (2 ^ d) (fun t => (packW 64 phi (fw t) + packW 64 phi (fw (2 ^ d + t))) +
          packW 64 phi (fun j => 2 ^ d * fc (2 ^ d + t) j)) =
        packW (64 * phi) (2 ^ d) (fun t => packW 64 phi (fun j => fw t j + fw (2 ^ d + t) j + 2 ^ d * fc (2 ^ d + t) j)) := by
      exact Finset.sum_congr rfl fun t _ => congrArg (· * _) (by dsimp only; rw [packW_add, packW_add])
    rw [hCeq, hWeq]
    have hsumC' : ∀ j < phi, (∑ t ∈ Finset.range (2 ^ d), (fc t j + fc (2 ^ d + t) j)) =
        ∑ t ∈ Finset.range (2 ^ (d + 1)), fc t j := fun j _ => by rw [h2s, Finset.sum_range_add, Finset.sum_add_distrib]
    have hsumW' : ∀ j < phi, (∑ t ∈ Finset.range (2 ^ d), ((fw t j + fw (2 ^ d + t) j + 2 ^ d * fc (2 ^ d + t) j) +
          t * (fc t j + fc (2 ^ d + t) j))) =
        ∑ t ∈ Finset.range (2 ^ (d + 1)), (fw t j + t * fc t j) := fun j _ => by
      rw [h2s, Finset.sum_range_add, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    have hfc' : ∀ t < 2 ^ d, ∀ j < phi, fc t j + fc (2 ^ d + t) j < 2 ^ 64 := fun t ht j hj => by
      have hle : fc t j + fc (2 ^ d + t) j ≤ ∑ k ∈ Finset.range (2 ^ d), (fc k j + fc (2 ^ d + k) j) :=
        Finset.single_le_sum (f := fun k => fc k j + fc (2 ^ d + k) j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      rw [hsumC' j hj] at hle; exact lt_of_le_of_lt hle (hsumC j hj)
    have hfw' : ∀ t < 2 ^ d, ∀ j < phi, fw t j + fw (2 ^ d + t) j + 2 ^ d * fc (2 ^ d + t) j < 2 ^ 64 := fun t ht j hj => by
      have hle : (fw t j + fw (2 ^ d + t) j + 2 ^ d * fc (2 ^ d + t) j) ≤
          ∑ k ∈ Finset.range (2 ^ d), ((fw k j + fw (2 ^ d + k) j + 2 ^ d * fc (2 ^ d + k) j) + k * (fc k j + fc (2 ^ d + k) j)) :=
        le_trans (Nat.le_add_right _ _)
          (Finset.single_le_sum (f := fun k => (fw k j + fw (2 ^ d + k) j + 2 ^ d * fc (2 ^ d + k) j) + k * (fc k j + fc (2 ^ d + k) j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht))
      rw [hsumW' j hj] at hle; exact lt_of_le_of_lt hle (hsumW j hj)
    rw [ih _ _ hfc' hfw' (fun j hj => by rw [hsumC' j hj]; exact hsumC j hj)
      (fun j hj => by rw [hsumW' j hj]; exact hsumW j hj)]
    refine Prod.ext ?_ ?_
    · unfold packW; refine Finset.sum_congr rfl fun j hj => congrArg (· * _) (hsumC' j (Finset.mem_range.mp hj))
    · unfold packW; refine Finset.sum_congr rfl fun j hj => congrArg (· * _) (hsumW' j (Finset.mem_range.mp hj))

noncomputable def foldBlocks4096 (S mTop26 mTop2 : ℕ) (sp12 : List (ℕ × ℕ × ℕ)) (ms12 : List ℕ) (mask4096 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => some (0, 0)
  | 1, _, pos, X =>
    if Nat.beq X 0 then some (0, 0)
    else
      forceNat (spreadLanePre sp12 (Nat.land X mask4096)) fun X64 =>
      let r := foldPow2M S 12 ms12 X64 0
      forceNat r.1 fun cnt =>
      forceNat r.2 fun w0 =>
      if Nat.beq (Nat.land cnt mTop26) 0 then
        forceNat (Nat.add w0 (Nat.mul pos cnt)) fun w =>
          if Nat.beq (Nat.land w mTop2) 0 then some (cnt, w) else none
      else none
  | n + 2, fuel, pos, X =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if Nat.beq X 0 then some (0, 0)
      else
        let m := Nat.div (n + 2) 2
        let r := Nat.sub (n + 2) m
        let mBins := Nat.mul 4096 m
        let mBits := Nat.mul mBins S
        forceNat (Nat.land X (allBitsRaw mBits)) fun lo =>
        forceNat (Nat.shiftRight X mBits) fun hi =>
          match foldBlocks4096 S mTop26 mTop2 sp12 ms12 mask4096 m fuel' pos lo with
          | none => none
          | some (cL, wL) =>
            match foldBlocks4096 S mTop26 mTop2 sp12 ms12 mask4096 r fuel' (Nat.add pos mBins) hi with
            | none => none
            | some (cR, wR) =>
              forceNat (Nat.add cL cR) fun c =>
              forceNat (Nat.add wL wR) fun w =>
                if Nat.beq (Nat.land c mTop26) 0 && Nat.beq (Nat.land w mTop2) 0 then some (c, w) else none

private theorem foldBlocks4096_sound {phi d_phi : ℕ}
    (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi) :
    ∀ (fuel n pos : ℕ) (f : ℕ → ℕ → ℕ) {cOut wOut : ℕ},
      pos + 4096 * n < 2 ^ 24 →
      (∀ t < 4096 * n, ∀ j < phi, f (pos + t) j < 2 ^ 32) →
      foldBlocks4096 (64 * phi) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
        (mkLaneSpread 32 12 (64 * phi) phi d_phi) (mkFoldMasks (64 * phi) 12) (allBits (4096 * (64 * phi)))
        n fuel pos (packW (64 * phi) (4096 * n) (fun t => packW 32 phi (f (pos + t)))) = some (cOut, wOut) →
      cOut = packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * n), f (pos + t) j) ∧
      wOut = packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * n), (pos + t) * f (pos + t) j) ∧
      (∀ j < phi, (∑ t ∈ Finset.range (4096 * n), f (pos + t) j) < 2 ^ 38) ∧
      (∀ j < phi, (∑ t ∈ Finset.range (4096 * n), (pos + t) * f (pos + t) j) < 2 ^ 62) := by
  intro fuel; induction fuel with
  | zero =>
    intro n pos f cOut wOut hpos hf hok
    match n with
    | 0 =>
      unfold foldBlocks4096 at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      refine ⟨by simp [packW], by simp [packW], fun _ _ => by simp, fun _ _ => by simp⟩
    | 1 =>
      have hmul1 : 4096 * 1 = 4096 := rfl
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl
      unfold foldBlocks4096 at hok; simp only [forceNat_eq, hNA, hNM, hNL] at hok
      by_cases hz : packW (64 * phi) (4096 * 1) (fun t => packW 32 phi (f (pos + t))) = 0
      · rw [hz, show Nat.beq 0 0 = true from rfl] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        have hf0 : ∀ t < 4096, ∀ j < phi, f (pos + t) j = 0 := fun t ht j hj => by
          have hpk : ∀ k < 4096, packW 32 phi (f (pos + k)) < 2 ^ (64 * phi) := fun k hk =>
            lt_of_lt_of_le (packW_lt (hf k hk)) (Nat.pow_le_pow_right (by decide) (by omega))
          have hg1 := packW_get (w := 64 * phi) (L := 4096) ht hpk
          rw [hmul1] at hz; rw [hz] at hg1
          have hg2 := packW_get (w := 32) (L := phi) hj (hf t ht)
          rw [← hg1] at hg2; simpa using hg2.symm
        refine ⟨by rw [hmul1]; unfold packW; symm; apply Finset.sum_eq_zero; intro j hj; dsimp only; rw [Finset.sum_eq_zero (fun t ht => hf0 t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj)), Nat.zero_mul],
          by rw [hmul1]; unfold packW; symm; apply Finset.sum_eq_zero; intro j hj; dsimp only; rw [Finset.sum_eq_zero (fun t ht => by rw [hf0 t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj), Nat.mul_zero]), Nat.zero_mul],
          fun j hj => by rw [hmul1, Finset.sum_eq_zero (fun t ht => hf0 t (Finset.mem_range.mp ht) j hj)]; decide,
          fun j hj => by rw [hmul1, Finset.sum_eq_zero (fun t ht => by rw [hf0 t (Finset.mem_range.mp ht) j hj, Nat.mul_zero])]; decide⟩
      · have hbf : Nat.beq (packW (64 * phi) (4096 * 1) (fun t => packW 32 phi (f (pos + t)))) 0 = false := by
          cases h : Nat.beq (packW (64 * phi) (4096 * 1) (fun t => packW 32 phi (f (pos + t)))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
        have hltX : packW (64 * phi) 4096 (fun t => packW 32 phi (f (pos + t))) < 2 ^ (4096 * (64 * phi)) := by
          rw [show 4096 * (64 * phi) = (64 * phi) * 4096 by ring]
          exact packW_lt (fun t ht => lt_of_lt_of_le (packW_lt (hf t ht))
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hand : (packW (64 * phi) (4096 * 1) (fun t => packW 32 phi (f (pos + t))) &&& allBits (4096 * (64 * phi))) =
            packW (64 * phi) (2 ^ 12) (fun t => packW 32 phi (f (pos + t))) := by
          rw [hmul1, allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hltX]; rfl
        rw [hand, spreadLanePre_eq (by decide) hphi0 hdphi (by omega) (fun t ht j hj => hf t ht j hj)] at hok
        have hsumC64 : ∀ j < phi, (∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) < 2 ^ 64 := fun j hj => by
          have h1 : (∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) ≤ ∑ _ ∈ Finset.range (2 ^ 12), (2 ^ 32 - 1) :=
            Finset.sum_le_sum fun t ht => by have := hf t (Finset.mem_range.mp ht) j hj; omega
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1; omega
        have hsumW57 : ∀ j < phi, (∑ t ∈ Finset.range (2 ^ 12), (0 + t * f (pos + t) j)) < 2 ^ 57 := fun j hj => by
          have h1 : (∑ t ∈ Finset.range (2 ^ 12), (0 + t * f (pos + t) j)) ≤ ∑ _ ∈ Finset.range (2 ^ 12), (4096 * 2 ^ 32) :=
            Finset.sum_le_sum fun t ht => by
              have h2 := hf t (Finset.mem_range.mp ht) j hj; have h3 : t < 4096 := Finset.mem_range.mp ht
              have h4 := Nat.mul_le_mul (show t ≤ 4096 by omega) (show f (pos + t) j ≤ 2 ^ 32 by omega); omega
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1; omega
        have hzero_pk : packW (64 * phi) (2 ^ 12) (fun _ => packW 64 phi (fun _ => 0)) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro _ _; simp
        have hfold := foldPow2M_sound 12 (fun t j => f (pos + t) j) (fun _ _ => 0)
          (fun t ht j hj => lt_trans (hf t ht j hj) (by decide)) (fun _ _ _ _ => by decide)
          hsumC64 (fun j hj => lt_trans (hsumW57 j hj) (by decide))
        rw [hzero_pk] at hfold
        rw [hfold] at hok
        dsimp only at hok
        cases hc1 : Nat.beq (packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) &&&
            packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) 0 with
        | false => rw [hc1] at hok; simp at hok
        | true =>
          rw [hc1] at hok; simp only [ite_true] at hok
          have hpk1 : ∀ (w : ℕ) (g : ℕ → ℕ), packW w 1 g = g 0 := fun _ _ => by simp [packW]
          have hm1 : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j)) &&&
              packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))) = 0 := by
            rw [hpk1, hpk1]; exact Nat.beq_eq.mp hc1
          have hbc := packW64_topMask_zero (L := 1) (b := 38) hphi0 hdphi (by decide) (fun _ _ j hj => hsumC64 j hj) rfl hm1 0 (by decide)
          have hmulC : pos * packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) =
              packW 64 phi (fun j => pos * ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) := by
            unfold packW; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have haddW : packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), (0 + t * f (pos + t) j)) +
              pos * packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) =
              packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j) := by
            rw [hmulC, packW_add]; unfold packW
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum_j : (∑ t ∈ Finset.range (2 ^ 12), (0 + t * f (pos + t) j)) +
                pos * ∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j =
                ∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
            dsimp only; rw [hsum_j]
          rw [haddW] at hok
          cases hc2 : Nat.beq (packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j) &&&
              packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) 0 with
          | false => rw [hc2] at hok; simp at hok
          | true =>
            rw [hc2] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
            obtain ⟨rfl, rfl⟩ := hok
            have hwt64 : ∀ j < phi, (∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j) < 2 ^ 64 := fun j hj => by
              have h1 : (∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j) =
                  pos * (∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) + ∑ t ∈ Finset.range (2 ^ 12), (0 + t * f (pos + t) j) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
              rw [h1]; have hc' := hbc j hj; have hw' := hsumW57 j hj
              have hm' : pos * (∑ t ∈ Finset.range (2 ^ 12), f (pos + t) j) < 2 ^ 24 * 2 ^ 38 := Nat.mul_lt_mul'' (by omega) hc'
              omega
            have hm2 : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => ∑ t ∈ Finset.range (2 ^ 12), (pos + t) * f (pos + t) j)) &&&
                packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))) = 0 := by
              rw [hpk1, hpk1]; exact Nat.beq_eq.mp hc2
            exact ⟨rfl, rfl, hbc, packW64_topMask_zero (L := 1) (b := 62) hphi0 hdphi (by decide) (fun _ _ j hj => hwt64 j hj) rfl hm2 0 (by decide)⟩
    | n + 2 => unfold foldBlocks4096 at hok; cases hok
  | succ fuel ih =>
    intro n pos f cOut wOut hpos hf hok
    match n with
    | 0 =>
      unfold foldBlocks4096 at hok; simp only [Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      refine ⟨by simp [packW], by simp [packW], fun _ _ => by simp, fun _ _ => by simp⟩
    | 1 => exact ih 1 pos f hpos hf (by unfold foldBlocks4096 at hok ⊢; exact hok)
    | n + 2 =>
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl; have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      unfold foldBlocks4096 at hok; dsimp only at hok; simp only [forceNat_eq, hNA, hNM, hNL, hNR] at hok
      by_cases hz : packW (64 * phi) (4096 * (n + 2)) (fun t => packW 32 phi (f (pos + t))) = 0
      · rw [hz, show Nat.beq 0 0 = true from rfl] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        have hf0 : ∀ t < 4096 * (n + 2), ∀ j < phi, f (pos + t) j = 0 := fun t ht j hj => by
          have hpk : ∀ k < 4096 * (n + 2), packW 32 phi (f (pos + k)) < 2 ^ (64 * phi) := fun k hk =>
            lt_of_lt_of_le (packW_lt (hf k hk)) (Nat.pow_le_pow_right (by decide) (by omega))
          have hg1 := packW_get (w := 64 * phi) (L := 4096 * (n + 2)) ht hpk
          rw [hz] at hg1
          have hg2 := packW_get (w := 32) (L := phi) hj (hf t ht)
          rw [← hg1] at hg2; simpa using hg2.symm
        refine ⟨by unfold packW; symm; apply Finset.sum_eq_zero; intro j hj; dsimp only; rw [Finset.sum_eq_zero (fun t ht => hf0 t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj)), Nat.zero_mul],
          by unfold packW; symm; apply Finset.sum_eq_zero; intro j hj; dsimp only; rw [Finset.sum_eq_zero (fun t ht => by rw [hf0 t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj), Nat.mul_zero]), Nat.zero_mul],
          fun j hj => by rw [Finset.sum_eq_zero (fun t ht => hf0 t (Finset.mem_range.mp ht) j hj)]; decide,
          fun j hj => by rw [Finset.sum_eq_zero (fun t ht => by rw [hf0 t (Finset.mem_range.mp ht) j hj, Nat.mul_zero])]; decide⟩
      · have hbf : Nat.beq (packW (64 * phi) (4096 * (n + 2)) (fun t => packW 32 phi (f (pos + t)))) 0 = false := by
          cases h : Nat.beq (packW (64 * phi) (4096 * (n + 2)) (fun t => packW 32 phi (f (pos + t)))) 0 with
          | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
        rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
        set m := Nat.div (n + 2) 2; set r := Nat.sub (n + 2) m
        have hmr : m + r = n + 2 := by change (n + 2) / 2 + ((n + 2) - (n + 2) / 2) = n + 2; omega
        have hpk : ∀ k < 4096 * (n + 2), packW 32 phi (f (pos + k)) < 2 ^ (64 * phi) := fun k hk =>
          lt_of_lt_of_le (packW_lt (hf k hk)) (Nat.pow_le_pow_right (by decide) (by omega))
        have hsp := packW_split_low_hi (W := 64 * phi) (n := 4096 * (n + 2)) (m := 4096 * m) (by omega) hpk
        have hsub : 4096 * (n + 2) - 4096 * m = 4096 * r := by omega
        rw [hsub] at hsp
        have hlo_eq : (packW (64 * phi) (4096 * (n + 2)) (fun t => packW 32 phi (f (pos + t))) &&&
            allBitsRaw (4096 * m * (64 * phi))) =
            packW (64 * phi) (4096 * m) (fun t => packW 32 phi (f (pos + t))) := by
          rw [allBitsRaw_eq]; exact hsp.1
        have hhi_eq : (packW (64 * phi) (4096 * (n + 2)) (fun t => packW 32 phi (f (pos + t))) >>>
            (4096 * m * (64 * phi))) =
            packW (64 * phi) (4096 * r) (fun t => packW 32 phi (f ((pos + 4096 * m) + t))) := by
          rw [hsp.2]; unfold packW; refine Finset.sum_congr rfl fun t _ => by dsimp only; rw [Nat.add_assoc]
        rw [hlo_eq, hhi_eq] at hok
        cases hL : foldBlocks4096 (64 * phi) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
            (mkLaneSpread 32 12 (64 * phi) phi d_phi) (mkFoldMasks (64 * phi) 12) (allBits (4096 * (64 * phi)))
            m fuel pos (packW (64 * phi) (4096 * m) (fun t => packW 32 phi (f (pos + t)))) with
        | none => rw [hL] at hok; cases hok
        | some pL =>
          rcases pL with ⟨cL, wL⟩; rw [hL] at hok; dsimp only at hok
          cases hR : foldBlocks4096 (64 * phi) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
              (mkLaneSpread 32 12 (64 * phi) phi d_phi) (mkFoldMasks (64 * phi) 12) (allBits (4096 * (64 * phi)))
              r fuel (pos + 4096 * m) (packW (64 * phi) (4096 * r) (fun t => packW 32 phi (f ((pos + 4096 * m) + t)))) with
          | none => rw [hR] at hok; cases hok
          | some pR =>
            rcases pR with ⟨cR, wR⟩; rw [hR] at hok; dsimp only at hok
            obtain ⟨hcL, hwL, hbcL, hbwL⟩ := ih m pos f (by omega) (fun t ht => hf t (by omega)) hL
            obtain ⟨hcR, hwR, hbcR, hbwR⟩ := ih r (pos + 4096 * m) f (by omega)
              (fun t ht => by rw [Nat.add_assoc]; exact hf (4096 * m + t) (by omega)) hR
            have hcSum : cL + cR = packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), f (pos + t) j) := by
              rw [hcL, hcR, packW_add]; unfold packW
              refine Finset.sum_congr rfl fun j _ => ?_
              have h2 : (∑ t ∈ Finset.range (4096 * r), f (pos + 4096 * m + t) j) =
                  ∑ t ∈ Finset.range (4096 * r), f (pos + (4096 * m + t)) j :=
                Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
              have hj_eq : (∑ t ∈ Finset.range (4096 * m), f (pos + t) j) +
                  (∑ t ∈ Finset.range (4096 * r), f (pos + 4096 * m + t) j) =
                  ∑ t ∈ Finset.range (4096 * (n + 2)), f (pos + t) j := by
                rw [h2, show 4096 * (n + 2) = 4096 * m + 4096 * r by omega, Finset.sum_range_add]
              dsimp only; rw [hj_eq]
            have hwSum : wL + wR = packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), (pos + t) * f (pos + t) j) := by
              rw [hwL, hwR, packW_add]; unfold packW
              refine Finset.sum_congr rfl fun j _ => ?_
              have h2 : (∑ t ∈ Finset.range (4096 * r), (pos + 4096 * m + t) * f (pos + 4096 * m + t) j) =
                  ∑ t ∈ Finset.range (4096 * r), (pos + (4096 * m + t)) * f (pos + (4096 * m + t)) j :=
                Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
              have hj_eq : (∑ t ∈ Finset.range (4096 * m), (pos + t) * f (pos + t) j) +
                  (∑ t ∈ Finset.range (4096 * r), (pos + 4096 * m + t) * f (pos + 4096 * m + t) j) =
                  ∑ t ∈ Finset.range (4096 * (n + 2)), (pos + t) * f (pos + t) j := by
                rw [h2, show 4096 * (n + 2) = 4096 * m + 4096 * r by omega, Finset.sum_range_add]
              dsimp only; rw [hj_eq]
            rw [hcSum, hwSum] at hok
            cases hchk : (Nat.beq (packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), f (pos + t) j) &&& _) 0 &&
                Nat.beq (packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), (pos + t) * f (pos + t) j) &&& _) 0) with
            | false => rw [hchk] at hok; simp at hok
            | true =>
              rw [hchk] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
              obtain ⟨rfl, rfl⟩ := hok
              simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
              have hc64 : ∀ j < phi, (∑ t ∈ Finset.range (4096 * (n + 2)), f (pos + t) j) < 2 ^ 64 := fun j hj => by
                rw [show 4096 * (n + 2) = 4096 * m + 4096 * r by omega, Finset.sum_range_add]
                have h1 := hbcL j hj; have h2 := hbcR j hj
                have h3 : (∑ x ∈ Finset.range (4096 * r), f (pos + (4096 * m + x)) j) =
                    ∑ x ∈ Finset.range (4096 * r), f (pos + 4096 * m + x) j :=
                  Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
                rw [h3]; omega
              have hw64 : ∀ j < phi, (∑ t ∈ Finset.range (4096 * (n + 2)), (pos + t) * f (pos + t) j) < 2 ^ 64 := fun j hj => by
                rw [show 4096 * (n + 2) = 4096 * m + 4096 * r by omega, Finset.sum_range_add]
                have h1 := hbwL j hj; have h2 := hbwR j hj
                have h3 : (∑ x ∈ Finset.range (4096 * r), (pos + (4096 * m + x)) * f (pos + (4096 * m + x)) j) =
                    ∑ x ∈ Finset.range (4096 * r), (pos + 4096 * m + x) * f (pos + 4096 * m + x) j :=
                  Finset.sum_congr rfl fun t _ => by rw [Nat.add_assoc]
                rw [h3]; omega
              have hpk1 : ∀ (w : ℕ) (g : ℕ → ℕ), packW w 1 g = g 0 := fun _ _ => by simp [packW]
              have hm1 : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), f (pos + t) j)) &&&
                  packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))) = 0 := by
                rw [hpk1, hpk1]; exact hchk.1
              have hm2 : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => ∑ t ∈ Finset.range (4096 * (n + 2)), (pos + t) * f (pos + t) j)) &&&
                  packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))) = 0 := by
                rw [hpk1, hpk1]; exact hchk.2
              exact ⟨rfl, rfl,
                packW64_topMask_zero (L := 1) (b := 38) hphi0 hdphi (by decide) (fun _ _ j hj => hc64 j hj) rfl hm1 0 (by decide),
                packW64_topMask_zero (L := 1) (b := 62) hphi0 hdphi (by decide) (fun _ _ j hj => hw64 j hj) rfl hm2 0 (by decide)⟩

noncomputable def fastInitCursorOpt (S phi d_phi mTop26 mTop2 nBlk4096 X : ℕ) : Option BufCursorW :=
  if Nat.beq nBlk4096 0 then some ⟨0, 0, 0, 0, 0, 0, 0, X⟩
  else
    forceSp (mkLaneSpread 32 12 S phi d_phi) fun sp12 =>
    forceNatList (mkFoldMasks S 12) fun ms12 =>
    forceNat (allBitsRaw (Nat.mul 4096 S)) fun mask4096 =>
    let pos0 := Nat.mul 4096 nBlk4096
    let pBits := Nat.mul pos0 S
    forceNat (Nat.land X (allBitsRaw pBits)) fun pref =>
    forceNat (Nat.shiftRight X pBits) fun tail =>
      match foldBlocks4096 S mTop26 mTop2 sp12 ms12 mask4096 nBlk4096 nBlk4096 0 pref with
      | none => none
      | some (cnt0, wsum0) =>
        forceNat cnt0 fun c0 =>
        forceNat wsum0 fun w0 =>
          some ⟨pos0, c0, w0, 0, 0, 0, 0, tail⟩

theorem fastInitCursorOpt_ok {phi d_phi nBins nBlk : ℕ} {f : ℕ → ℕ → ℕ} {cur : BufCursorW}
    (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi) (hnBins24 : nBins < 2 ^ 24)
    (hle : 4096 * nBlk ≤ nBins)
    (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ 32)
    (hok : fastInitCursorOpt (64 * phi) phi d_phi
      (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) nBlk
      (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) = some cur) :
    BufCursorWOK 32 phi nBins f (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) cur := by
  unfold fastInitCursorOpt at hok
  by_cases hn0 : nBlk = 0
  · rw [hn0, show Nat.beq 0 0 = true from rfl] at hok; simp only [ite_true, Option.some.injEq] at hok
    subst hok; exact bufCursorWOK_init
  · have hbf : Nat.beq nBlk 0 = false := by
      cases h : Nat.beq nBlk 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hn0
    have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
    have hNL : ∀ a b, Nat.land a b = a &&& b := fun _ _ => rfl; have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
    rw [hbf] at hok
    simp only [Bool.false_eq_true, ite_false, forceSp_eq, forceNatList_eq, forceNat_eq, allBitsRaw_eq, hNM, hNL, hNR] at hok
    have hpk : ∀ t < nBins, packW 32 phi (f t) < 2 ^ (64 * phi) := fun t ht =>
      lt_of_lt_of_le (packW_lt (hf t ht)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hsp := packW_split_low_hi (W := 64 * phi) (n := nBins) (m := 4096 * nBlk) hle hpk
    have hpref : (packW (64 * phi) nBins (fun t => packW 32 phi (f t)) &&& allBits (4096 * nBlk * (64 * phi))) =
        packW (64 * phi) (4096 * nBlk) (fun t => packW 32 phi (f (0 + t))) := by
      rw [hsp.1]; simp
    rw [hpref] at hok
    cases hfb : foldBlocks4096 (64 * phi) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
        (mkLaneSpread 32 12 (64 * phi) phi d_phi) (mkFoldMasks (64 * phi) 12) (allBits (4096 * (64 * phi)))
        nBlk nBlk 0 (packW (64 * phi) (4096 * nBlk) (fun t => packW 32 phi (f (0 + t)))) with
    | none => rw [hfb] at hok; cases hok
    | some p =>
      rcases p with ⟨cnt0, wsum0⟩; rw [hfb] at hok; simp only [Option.some.injEq] at hok
      subst hok
      obtain ⟨hc, hw, hbc, hbw⟩ := foldBlocks4096_sound hphi0 hdphi nBlk nBlk 0 f (by omega)
        (fun t ht => by simpa using hf t (lt_of_lt_of_le ht hle)) hfb
      simp only [Nat.zero_add] at hc hw hbc hbw
      refine ⟨hle, hc, hw, hbc, hbw, by simp [allBits_eq], by simp [allBits_eq], ?_⟩
      simp only [Nat.add_zero, Nat.zero_mul]

theorem fastInitCursorOpt_miniLeft {S phi d_phi mTop26 mTop2 nBlk X : ℕ} {cur : BufCursorW}
    (hok : fastInitCursorOpt S phi d_phi mTop26 mTop2 nBlk X = some cur) : cur.miniLeft = 0 := by
  unfold fastInitCursorOpt at hok; split at hok
  · simp only [Option.some.injEq] at hok; subst hok; rfl
  · simp only [forceSp_eq, forceNatList_eq, forceNat_eq] at hok
    cases h : foldBlocks4096 S mTop26 mTop2 (mkLaneSpread 32 12 S phi d_phi) (mkFoldMasks S 12)
        (allBitsRaw (Nat.mul 4096 S)) nBlk nBlk 0 (Nat.land X (allBitsRaw (Nat.mul (Nat.mul 4096 nBlk) S))) with
    | none => rw [h] at hok; cases hok
    | some p => rw [h] at hok; simp only [forceNat_eq, Option.some.injEq] at hok; subst hok; rfl

def BufCursorW64OK (phi nBins : ℕ) (f : ℕ → ℕ → ℕ) (X : ℕ) (cur : BufCursorW) : Prop :=
  let S := 64 * phi
  let f0 : ℕ → ℕ → ℕ := fun t j => if t < nBins then f t j else 0
  cur.pos ≤ nBins ∧
  cur.cnt = packW 64 phi (fun j => ∑ t ∈ Finset.range cur.pos, f t j) ∧
  cur.wsum = packW 64 phi (fun j => ∑ t ∈ Finset.range cur.pos, t * f t j) ∧
  (∀ j < phi, (∑ t ∈ Finset.range cur.pos, f t j) < 2 ^ 38) ∧
  (∀ j < phi, (∑ t ∈ Finset.range cur.pos, t * f t j) < 2 ^ 62) ∧
  cur.mini = packW S cur.miniLeft (fun t => packW 64 phi (f0 (cur.pos + t))) ∧
  cur.mega = ((X >>> ((cur.pos + cur.miniLeft) * S)) &&& allBits (cur.megaLeft * 64 * S)) ∧
  cur.rest = (X >>> ((cur.pos + cur.miniLeft + cur.megaLeft * 64) * S))

theorem bufCursorWOK_to_64 {phi nBins : ℕ} {f : ℕ → ℕ → ℕ} {X : ℕ} {cur : BufCursorW}
    (h : BufCursorWOK 32 phi nBins f X cur) (hml : cur.miniLeft = 0) :
    BufCursorW64OK phi nBins f X cur := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8⟩
  rw [hml] at h6 ⊢; simpa [allBits_eq, packW] using h6

noncomputable def stepCursorAccW64 (mTop26_1 mTop2_1 pos cnt wsum v64 : ℕ) : Option (ℕ × ℕ) :=
  if Nat.beq v64 0 then some (cnt, wsum)
  else
    forceNat (Nat.add cnt v64) fun cnt' =>
    forceNat (Nat.add wsum (Nat.mul pos v64)) fun wsum' =>
      if Nat.beq (Nat.land cnt' mTop26_1) 0 && Nat.beq (Nat.land wsum' mTop2_1) 0 then
        some (cnt', wsum')
      else none

theorem stepCursorAccW64_sound {phi d_phi nBins : ℕ} {f : ℕ → ℕ → ℕ}
    {pos cnt wsum cnt' wsum' : ℕ}
    (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hpos_lt : pos < nBins)
    (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ 32)
    (hcnt : cnt = packW 64 phi (fun j => ∑ t ∈ Finset.range pos, f t j))
    (hwsum : wsum = packW 64 phi (fun j => ∑ t ∈ Finset.range pos, t * f t j))
    (hbc : ∀ j < phi, (∑ t ∈ Finset.range pos, f t j) < 2 ^ 38)
    (hbw : ∀ j < phi, (∑ t ∈ Finset.range pos, t * f t j) < 2 ^ 62)
    (hok : stepCursorAccW64 (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
      pos cnt wsum (packW 64 phi (f pos)) = some (cnt', wsum')) :
    cnt' = packW 64 phi (fun j => ∑ t ∈ Finset.range (pos + 1), f t j) ∧
    wsum' = packW 64 phi (fun j => ∑ t ∈ Finset.range (pos + 1), t * f t j) ∧
    (∀ j < phi, (∑ t ∈ Finset.range (pos + 1), f t j) < 2 ^ 38) ∧
    (∀ j < phi, (∑ t ∈ Finset.range (pos + 1), t * f t j) < 2 ^ 62) := by
  unfold stepCursorAccW64 at hok
  have hf64 : ∀ j < phi, f pos j < 2 ^ 64 := fun j hj => (hf pos hpos_lt j hj).trans (by decide)
  by_cases hz : packW 64 phi (f pos) = 0
  · rw [hz, show Nat.beq 0 0 = true from rfl] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hf0 : ∀ j < phi, f pos j = 0 := fun j hj => by
      have hg := packW_get (w := 64) (L := phi) hj hf64
      rw [hz] at hg; simpa using hg.symm
    refine ⟨?_, ?_, fun j hj => by rw [Finset.sum_range_succ, hf0 j hj, Nat.add_zero]; exact hbc j hj,
      fun j hj => by rw [Finset.sum_range_succ, hf0 j hj, Nat.mul_zero, Nat.add_zero]; exact hbw j hj⟩
    · rw [hcnt]; unfold packW; refine Finset.sum_congr rfl fun j hj => by dsimp only; rw [Finset.sum_range_succ, hf0 j (Finset.mem_range.mp hj), Nat.add_zero]
    · rw [hwsum]; unfold packW; refine Finset.sum_congr rfl fun j hj => by dsimp only; rw [Finset.sum_range_succ, hf0 j (Finset.mem_range.mp hj), Nat.mul_zero, Nat.add_zero]
  · have hbf : Nat.beq (packW 64 phi (f pos)) 0 = false := by
      cases h : Nat.beq (packW 64 phi (f pos)) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false, forceNat_eq] at hok
    cases hchk : (Nat.beq (Nat.land (Nat.add cnt (packW 64 phi (f pos))) _) 0 &&
        Nat.beq (Nat.land (Nat.add wsum (Nat.mul pos (packW 64 phi (f pos)))) _) 0) with
    | false => rw [hchk] at hok; simp at hok
    | true =>
      rw [hchk] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
      have hc_eq : cnt + packW 64 phi (f pos) = packW 64 phi (fun j => (∑ t ∈ Finset.range pos, f t j) + f pos j) := by
        rw [hcnt, packW_add]
      have hmul_eq : pos * packW 64 phi (f pos) = packW 64 phi (fun j => pos * f pos j) := by
        unfold packW; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hw_eq : wsum + pos * packW 64 phi (f pos) = packW 64 phi (fun j => (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j) := by
        rw [hwsum, hmul_eq, packW_add]
      have hc_lt64 : ∀ _ < 1, ∀ j < phi, (∑ t ∈ Finset.range pos, f t j) + f pos j < 2 ^ 64 := fun _ _ j hj => by
        have := hbc j hj; have := hf pos hpos_lt j hj; omega
      have hw_lt64 : ∀ _ < 1, ∀ j < phi, (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j < 2 ^ 64 := fun _ _ j hj => by
        have h1 := hbw j hj; have h2 := hf pos hpos_lt j hj
        have h3 : pos * f pos j < 2 ^ 24 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) h2; omega
      have hpk1 : ∀ (w : ℕ) (g : ℕ → ℕ), packW w 1 g = g 0 := fun _ _ => by simp [packW]
      have hm1' : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => (∑ t ∈ Finset.range pos, f t j) + f pos j)) &&&
          packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))) = 0 := by
        rw [hpk1, hpk1, ← hc_eq]; exact hchk.1
      have hm2' : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j)) &&&
          packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))) = 0 := by
        rw [hpk1, hpk1, ← hw_eq]; exact hchk.2
      have hb1 := packW64_topMask_zero (L := 1) (b := 38) hphi0 hphi (by decide) hc_lt64 rfl hm1' 0 (by decide)
      have hb2 := packW64_topMask_zero (L := 1) (b := 62) hphi0 hphi (by decide) hw_lt64 rfl hm2' 0 (by decide)
      refine ⟨by change cnt + _ = _; rw [hc_eq]; unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Finset.sum_range_succ],
        by change wsum + pos * _ = _; rw [hw_eq]; unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Finset.sum_range_succ],
        fun j hj => by rw [Finset.sum_range_succ]; exact hb1 j hj,
        fun j hj => by rw [Finset.sum_range_succ]; exact hb2 j hj⟩

private theorem packW_slice_pad {phi nBins pos k : ℕ} {f : ℕ → ℕ → ℕ}
    (hpos : pos ≤ nBins) (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ 32) :
    let S := 64 * phi
    let X := packW S nBins (fun t => packW 32 phi (f t))
    let f0 : ℕ → ℕ → ℕ := fun t j => if t < nBins then f t j else 0
    ((X >>> (pos * S)) &&& allBits (k * S)) = packW S k (fun t => packW 32 phi (f0 (pos + t))) := by
  intro S X f0
  have hpk : ∀ t < nBins, packW 32 phi (f t) < 2 ^ S := fun t ht =>
    lt_of_lt_of_le (packW_lt (hf t ht)) (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega))
  have hsh := (packW_split_low_hi (W := S) (n := nBins) (m := pos) hpos hpk).2
  dsimp only [X]; rw [hsh]
  by_cases hk : k ≤ nBins - pos
  · have hpk2 : ∀ t < nBins - pos, packW 32 phi (f (pos + t)) < 2 ^ S := fun t ht => hpk (pos + t) (by omega)
    rw [(packW_split_low_hi (W := S) (n := nBins - pos) (m := k) hk hpk2).1]
    unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
    have hlt : pos + t < nBins := by have := Finset.mem_range.mp ht; omega
    refine Finset.sum_congr rfl fun j _ => by dsimp [f0]; rw [if_pos hlt]
  · have hlt_all : packW S (nBins - pos) (fun t => packW 32 phi (f (pos + t))) < 2 ^ (k * S) := by
      have h1 : packW S (nBins - pos) (fun t => packW 32 phi (f (pos + t))) < 2 ^ (S * (nBins - pos)) :=
        packW_lt (fun t ht => hpk (pos + t) (by omega))
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm k S]; exact Nat.mul_le_mul_left S (by omega)))
    rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_all]
    unfold packW; conv_rhs => rw [show k = (nBins - pos) + (k - (nBins - pos)) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (k - (nBins - pos)),
        (∑ j ∈ Finset.range phi, f0 (pos + (nBins - pos + x)) j * (2 ^ 32) ^ j) * (2 ^ S) ^ (nBins - pos + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hnot : ¬ (pos + (nBins - pos + x) < nBins) := by omega
        have hs0 : ∑ j ∈ Finset.range phi, f0 (pos + (nBins - pos + x)) j * (2 ^ 32) ^ j = 0 :=
          Finset.sum_eq_zero fun j _ => by dsimp [f0]; rw [if_neg hnot, Nat.zero_mul]
        rw [hs0, Nat.zero_mul]
    rw [hz, Nat.add_zero]
    refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
    have hlt : pos + t < nBins := by have := Finset.mem_range.mp ht; omega
    refine Finset.sum_congr rfl fun j _ => by dsimp [f0]; rw [if_pos hlt]

noncomputable def stepCursor1W64 (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (sp64 : List (ℕ × ℕ × ℕ)) (cur : BufCursorW) : Option BufCursorW :=
  if Nat.beq cur.miniLeft 0 then
    if Nat.beq cur.megaLeft 0 then
      forceNat (Nat.land cur.rest mask4096S) fun mega' =>
      forceNat (Nat.shiftRight cur.rest (Nat.mul 4096 S)) fun rest' =>
      forceNat (spreadLanePre sp64 (Nat.land mega' mask64S)) fun mini' =>
      forceNat (Nat.shiftRight mega' (Nat.mul 64 S)) fun mega'' =>
      forceNat (Nat.land mini' maskS) fun v64 =>
      match stepCursorAccW64 mTop26_1 mTop2_1 cur.pos cur.cnt cur.wsum v64 with
      | none => none
      | some (cnt', wsum') =>
        forceNat (Nat.add cur.pos 1) fun pos' =>
        forceNat (Nat.shiftRight mini' S) fun mini'' =>
          some ⟨pos', cnt', wsum', mini'', 63, mega'', 63, rest'⟩
    else
      forceNat (spreadLanePre sp64 (Nat.land cur.mega mask64S)) fun mini' =>
      forceNat (Nat.shiftRight cur.mega (Nat.mul 64 S)) fun mega' =>
      forceNat (Nat.land mini' maskS) fun v64 =>
      match stepCursorAccW64 mTop26_1 mTop2_1 cur.pos cur.cnt cur.wsum v64 with
      | none => none
      | some (cnt', wsum') =>
        forceNat (Nat.add cur.pos 1) fun pos' =>
        forceNat (Nat.shiftRight mini' S) fun mini'' =>
        forceNat (Nat.sub cur.megaLeft 1) fun mgL' =>
          some ⟨pos', cnt', wsum', mini'', 63, mega', mgL', cur.rest⟩
  else
    forceNat (Nat.land cur.mini maskS) fun v64 =>
    match stepCursorAccW64 mTop26_1 mTop2_1 cur.pos cur.cnt cur.wsum v64 with
    | none => none
    | some (cnt', wsum') =>
      forceNat (Nat.add cur.pos 1) fun pos' =>
      forceNat (Nat.shiftRight cur.mini S) fun mini'' =>
      forceNat (Nat.sub cur.miniLeft 1) fun mnL' =>
        some ⟨pos', cnt', wsum', mini'', mnL', cur.mega, cur.megaLeft, cur.rest⟩

noncomputable def advanceCursorSmallW64 (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (sp64 : List (ℕ × ℕ × ℕ)) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match stepCursor1W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 cur with
    | none => none
    | some cur' => advanceCursorSmallW64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 n cur'

noncomputable def advanceCursor64W64 (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (sp64 : List (ℕ × ℕ × ℕ)) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match advanceCursorSmallW64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 64 cur with
    | none => none
    | some cur' => advanceCursor64W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 n cur'

noncomputable def advanceCursor4096W64 (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (sp64 : List (ℕ × ℕ × ℕ)) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match advanceCursor64W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 64 cur with
    | none => none
    | some cur' => advanceCursor4096W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 n cur'

noncomputable def advanceCursorToW64 (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (sp64 : List (ℕ × ℕ × ℕ))
    (target : ℕ) (cur : BufCursorW) : Option BufCursorW :=
  if Nat.ble cur.pos target then
    let d := Nat.sub target cur.pos
    let q4096 := Nat.div d 4096
    let rem4096 := Nat.mod d 4096
    let q64 := Nat.div rem4096 64
    let r64 := Nat.mod rem4096 64
    match advanceCursor4096W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 q4096 cur with
    | none => none
    | some c1 =>
    match advanceCursor64W64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 q64 c1 with
    | none => none
    | some c2 =>
      advanceCursorSmallW64 S maskS mask64S mask4096S mTop26_1 mTop2_1 sp64 r64 c2
  else none

theorem stepCursor1W64_sound {phi d_phi nBins : ℕ} {f : ℕ → ℕ → ℕ} {cur cur' : BufCursorW}
    (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hpos_lt : cur.pos < nBins)
    (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ 32)
    (hOK : BufCursorW64OK phi nBins f (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) cur)
    (hok : stepCursor1W64 (64 * phi) (allBits (64 * phi)) (allBits (64 * (64 * phi)))
      (allBits (4096 * (64 * phi))) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))
      (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) (mkLaneSpread 32 6 (64 * phi) phi d_phi) cur = some cur') :
    cur'.pos = cur.pos + 1 ∧
    BufCursorW64OK phi nBins f (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) cur' := by
  set S := 64 * phi
  set X := packW S nBins (fun t => packW 32 phi (f t))
  set f0 : ℕ → ℕ → ℕ := fun t j => if t < nBins then f t j else 0
  obtain ⟨_, hcnt, hwsum, hbc, hbw, hmini, hmega, hrest⟩ := hOK
  have hf0_32 : ∀ t, ∀ j < phi, f0 t j < 2 ^ 32 := fun t j hj => by
    dsimp [f0]; split_ifs with h; exact hf t h j hj; decide
  have hf0_64 : ∀ t, packW 64 phi (f0 t) < 2 ^ S := fun t =>
    packW_lt (fun j hj => (hf0_32 t j hj).trans (by decide))
  have hsp64 : spreadLanePre (mkLaneSpread 32 6 S phi d_phi) ((X >>> (cur.pos * S)) &&& allBits (64 * S)) =
      packW S 64 (fun t => packW 64 phi (f0 (cur.pos + t))) := by
    rw [packW_slice_pad (by omega : cur.pos ≤ nBins) hf]
    exact spreadLanePre_eq (wLane := 32) (D := 6) (S := S) (by decide) hphi0 hphi (by dsimp [S]; omega)
      (fun t _ j hj => hf0_32 (cur.pos + t) j hj)
  have hsp1_64 := packW_split_low_hi (W := S) (n := 64) (m := 1) (by decide) (fun t _ => hf0_64 (cur.pos + t))
  rw [Nat.one_mul, show 64 - 1 = 63 by decide] at hsp1_64
  have hpk1_pos : packW S 1 (fun t => packW 64 phi (f0 (cur.pos + t))) = packW 64 phi (f cur.pos) := by
    simp only [packW, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one]
    refine Finset.sum_congr rfl fun j _ => by dsimp [f0]; rw [if_pos hpos_lt]
  rw [hpk1_pos] at hsp1_64
  have hadd1 : ∀ t, cur.pos + (1 + t) = cur.pos + 1 + t := fun t => by omega
  unfold stepCursor1W64 at hok; simp only [forceNat_eq] at hok
  by_cases hml0 : cur.miniLeft = 0
  · rw [Nat.beq_eq.mpr hml0] at hok; simp only [ite_true] at hok
    by_cases hmg0 : cur.megaLeft = 0
    · rw [Nat.beq_eq.mpr hmg0] at hok; simp only [ite_true] at hok
      rw [hrest, hml0, hmg0] at hok; simp only [Nat.add_zero, Nat.zero_mul] at hok
      have hp1 := peel_bits (x := X) (a := cur.pos * S) (b := 63 * 64 * S) (w := 64 * S)
      rw [show 63 * 64 * S + 64 * S = 4096 * S by ring] at hp1
      change (match stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum
          (spreadLanePre (mkLaneSpread 32 6 S phi d_phi) (((X >>> (cur.pos * S)) &&& allBits (4096 * S)) &&& allBits (64 * S)) &&& allBits S) with
        | none => none
        | some (cnt', wsum') =>
          some ⟨cur.pos + 1, cnt', wsum',
            (spreadLanePre (mkLaneSpread 32 6 S phi d_phi) (((X >>> (cur.pos * S)) &&& allBits (4096 * S)) &&& allBits (64 * S)) >>> S), 63,
            (((X >>> (cur.pos * S)) &&& allBits (4096 * S)) >>> (64 * S)), 63,
            ((X >>> (cur.pos * S)) >>> (4096 * S))⟩) = some cur' at hok
      rw [hp1.1, hsp64, hsp1_64.1, hsp1_64.2, hp1.2] at hok
      cases ha : stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum (packW 64 phi (f cur.pos)) with
      | none => rw [ha] at hok; cases hok
      | some p =>
        rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
        obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW64_sound hphi0 hphi hnBins hpos_lt hf hcnt hwsum hbc hbw ha
        refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
          by dsimp only; simp only [hadd1]; rfl,
          by dsimp only; rw [show cur.pos * S + 64 * S = (cur.pos + 1 + 63) * S by ring], ?_⟩
        dsimp only
        have hsr : ∀ x a b, (x >>> a) >>> b = x >>> (a + b) := fun x a b => by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]
        rw [hsr, show cur.pos * S + 4096 * S = (cur.pos + 1 + 63 + 63 * 64) * S by ring]
    · have hbm : Nat.beq cur.megaLeft 0 = false := by cases h : Nat.beq cur.megaLeft 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hmg0
      rw [hbm] at hok; simp only [Bool.false_eq_true, ite_false] at hok
      rw [hmega, hml0] at hok; simp only [Nat.add_zero] at hok
      have hp1 := peel_bits (x := X) (a := cur.pos * S) (b := (cur.megaLeft - 1) * 64 * S) (w := 64 * S)
      have hmg_eq : (cur.megaLeft - 1) * 64 * S + 64 * S = cur.megaLeft * 64 * S := by
        have h1 : cur.megaLeft = (cur.megaLeft - 1) + 1 := by omega
        conv_rhs => rw [h1]
        ring
      rw [hmg_eq] at hp1
      change (match stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum
          (spreadLanePre (mkLaneSpread 32 6 S phi d_phi) (((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) &&& allBits (64 * S)) &&& allBits S) with
        | none => none
        | some (cnt', wsum') =>
          some ⟨cur.pos + 1, cnt', wsum',
            (spreadLanePre (mkLaneSpread 32 6 S phi d_phi) (((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) &&& allBits (64 * S)) >>> S), 63,
            (((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) >>> (64 * S)), cur.megaLeft - 1,
            cur.rest⟩) = some cur' at hok
      rw [hp1.1, hsp64, hsp1_64.1, hsp1_64.2, hp1.2] at hok
      cases ha : stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum (packW 64 phi (f cur.pos)) with
      | none => rw [ha] at hok; cases hok
      | some p =>
        rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
        obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW64_sound hphi0 hphi hnBins hpos_lt hf hcnt hwsum hbc hbw ha
        refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
          by dsimp only; simp only [hadd1]; rfl,
          by dsimp only; rw [show cur.pos * S + 64 * S = (cur.pos + 1 + 63) * S by ring],
          by dsimp only; rw [hrest, hml0, show cur.pos + 0 + cur.megaLeft * 64 = cur.pos + 1 + 63 + (cur.megaLeft - 1) * 64 by omega]⟩
  · have hbm : Nat.beq cur.miniLeft 0 = false := by cases h : Nat.beq cur.miniLeft 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hml0
    rw [hbm] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    rw [hmini] at hok
    have hsp1_m := packW_split_low_hi (W := S) (n := cur.miniLeft) (m := 1) (by omega) (fun t _ => hf0_64 (cur.pos + t))
    rw [Nat.one_mul, hpk1_pos] at hsp1_m
    change (match stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum
        (packW S cur.miniLeft (fun t => packW 64 phi (f0 (cur.pos + t))) &&& allBits S) with
      | none => none
      | some (cnt', wsum') =>
        some ⟨cur.pos + 1, cnt', wsum',
          (packW S cur.miniLeft (fun t => packW 64 phi (f0 (cur.pos + t))) >>> S), cur.miniLeft - 1,
          cur.mega, cur.megaLeft, cur.rest⟩) = some cur' at hok
    rw [hsp1_m.1, hsp1_m.2] at hok
    cases ha : stepCursorAccW64 _ _ cur.pos cur.cnt cur.wsum (packW 64 phi (f cur.pos)) with
    | none => rw [ha] at hok; cases hok
    | some p =>
      rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
      obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW64_sound hphi0 hphi hnBins hpos_lt hf hcnt hwsum hbc hbw ha
      refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
        by dsimp only; simp only [hadd1]; rfl,
        by dsimp only; rw [hmega, show cur.pos + cur.miniLeft = cur.pos + 1 + (cur.miniLeft - 1) by omega],
        by dsimp only; rw [hrest, show cur.pos + cur.miniLeft = cur.pos + 1 + (cur.miniLeft - 1) by omega]⟩

theorem advanceCursorToW64_sound {phi d_phi nBins target : ℕ} {f : ℕ → ℕ → ℕ} {cur cur' : BufCursorW}
    (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ 32)
    (htarg : target ≤ nBins)
    (hOK : BufCursorW64OK phi nBins f (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) cur)
    (hok : advanceCursorToW64 (64 * phi) (allBits (64 * phi)) (allBits (64 * (64 * phi)))
      (allBits (4096 * (64 * phi))) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))
      (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) (mkLaneSpread 32 6 (64 * phi) phi d_phi) target cur = some cur') :
    cur'.pos = target ∧
    BufCursorW64OK phi nBins f (packW (64 * phi) nBins (fun t => packW 32 phi (f t))) cur' := by
  set S := 64 * phi
  set m26 := packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)
  set m2 := packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)
  set sp64 := mkLaneSpread 32 6 S phi d_phi
  set X := packW S nBins (fun t => packW 32 phi (f t))
  have hSm : ∀ n c c', c.pos + n ≤ nBins → BufCursorW64OK phi nBins f X c →
      advanceCursorSmallW64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 n c = some c' →
      c'.pos = c.pos + n ∧ BufCursorW64OK phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursorSmallW64 at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursorSmallW64 at h
      cases hs : stepCursor1W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h
        obtain ⟨hp1, hO1⟩ := stepCursor1W64_sound hphi0 hphi hnBins (by omega) hf hO hs
        obtain ⟨hp2, hO2⟩ := ih c1 c' (by omega) hO1 h
        exact ⟨by omega, hO2⟩
  have h64 : ∀ n c c', c.pos + 64 * n ≤ nBins → BufCursorW64OK phi nBins f X c →
      advanceCursor64W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 n c = some c' →
      c'.pos = c.pos + 64 * n ∧ BufCursorW64OK phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursor64W64 at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursor64W64 at h
      cases hs : advanceCursorSmallW64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 64 c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h
        obtain ⟨hp1, hO1⟩ := hSm 64 c c1 (by omega) hO hs
        obtain ⟨hp2, hO2⟩ := ih c1 c' (by omega) hO1 h
        exact ⟨by omega, hO2⟩
  have h4096 : ∀ n c c', c.pos + 4096 * n ≤ nBins → BufCursorW64OK phi nBins f X c →
      advanceCursor4096W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 n c = some c' →
      c'.pos = c.pos + 4096 * n ∧ BufCursorW64OK phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursor4096W64 at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursor4096W64 at h
      cases hs : advanceCursor64W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 64 c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h; dsimp only at h
        obtain ⟨hp1, hO1⟩ := h64 64 c c1 (le_trans (Nat.add_le_add_left (show 64 * 64 ≤ 4096 * (k + 1) by nlinarith) _) hle) hO hs
        obtain ⟨hp2, hO2⟩ := ih c1 c' (by omega) hO1 h
        exact ⟨by omega, hO2⟩
  unfold advanceCursorToW64 at hok; dsimp only at hok
  split at hok; swap; · cases hok
  rename_i hle
  have hpos_le : cur.pos ≤ target := Nat.ble_eq.mp hle
  have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
  have hND : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
  have hNM : ∀ a b, Nat.mod a b = a % b := fun _ _ => rfl
  simp only [hNS, hND, hNM] at hok
  set d := target - cur.pos
  have hd_eq : 4096 * (d / 4096) + 64 * ((d % 4096) / 64) + (d % 4096) % 64 = d := by
    have h1 := Nat.div_add_mod d 4096
    have h2 := Nat.div_add_mod (d % 4096) 64
    omega
  cases h1 : advanceCursor4096W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 (d / 4096) cur with
  | none => rw [h1] at hok; cases hok
  | some c1 =>
    rw [h1] at hok; dsimp only at hok
    cases h2 : advanceCursor64W64 S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 sp64 ((d % 4096) / 64) c1 with
    | none => rw [h2] at hok; cases hok
    | some c2 =>
      rw [h2] at hok; dsimp only at hok
      obtain ⟨hp1, hO1⟩ := h4096 (d / 4096) cur c1 (by omega) hOK h1
      obtain ⟨hp2, hO2⟩ := h64 ((d % 4096) / 64) c1 c2 (by omega) hO1 h2
      obtain ⟨hp3, hO3⟩ := hSm ((d % 4096) % 64) c2 cur' (by omega) hO2 hok
      exact ⟨by omega, hO3⟩

def calcSkipBlk (first step rl bOff nBins subConst : ℕ) : ℕ :=
  let lg0 := fastLogWith mantissaPacked (Nat.mul first step)
  let K16_0 := Nat.shiftRight lg0.1 (Nat.sub 44 rl)
  let c0_raw := if Nat.blt K16_0 subConst then 0 else Nat.shiftRight (Nat.sub K16_0 subConst) 4
  let c0 := if Nat.blt c0_raw bOff then 0 else Nat.min (Nat.add (Nat.sub c0_raw bOff) 1) nBins
  Nat.min (Nat.div c0 4096) (Nat.div nBins 4096)

theorem calcSkipBlk_mul_le (first step rl bOff nBins subConst : ℕ) :
    4096 * calcSkipBlk first step rl bOff nBins subConst ≤ nBins := by
  unfold calcSkipBlk
  exact le_trans (Nat.mul_le_mul_left 4096 (Nat.min_le_right _ _)) (Nat.mul_div_le nBins 4096)

def optBindBool {α : Type} (o : Option α) (f : α → Bool) : Bool :=
  match o with
  | none => false
  | some x => f x

theorem optBindBool_eq_true {α : Type} {o : Option α} {f : α → Bool}
    (h : optBindBool o f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

end TA31D
