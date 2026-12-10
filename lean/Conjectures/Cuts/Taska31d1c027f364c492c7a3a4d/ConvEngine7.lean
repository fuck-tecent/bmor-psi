import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine6

open scoped BigOperators

namespace TA31D


noncomputable def expFastTile128 (sp0 sp1 sp2 : List (ℕ × ℕ × ℕ)) (lo64 hi64 : ℕ) : ℕ :=
  if Nat.beq lo64 0 && Nat.beq hi64 0 then 0
  else
    forceNat (if Nat.beq lo64 0 then 0 else spreadList sp0 lo64) fun a =>
    forceNat (if Nat.beq hi64 0 then 0 else spreadList sp0 hi64) fun b =>
    forceNat (Nat.add a (Nat.shiftLeft b 64)) fun t128 =>
    forceNat (spreadList sp1 t128) fun t32 =>
      spreadList sp2 t32

noncomputable def expFastRange128 (S : ℕ) (sp0 sp1 sp2 : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | 1, _, x0, x1 =>
    expFastTile128 sp0 sp1 sp2 (Nat.land x0 (allBitsRaw 16384)) (Nat.land x1 (allBitsRaw 16384))
  | n + 2, fuel, x0, x1 =>
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      if Nat.beq x0 0 && Nat.beq x1 0 then 0
      else
        let m := Nat.div (n + 2) 2
        let r := Nat.sub (n + 2) m
        let shIn := Nat.mul 16384 m
        forceNat (allBitsRaw shIn) fun mIn =>
        forceNat (Nat.land x0 mIn) fun x0L =>
        forceNat (Nat.shiftRight x0 shIn) fun x0R =>
        forceNat (Nat.land x1 mIn) fun x1L =>
        forceNat (Nat.shiftRight x1 shIn) fun x1R =>
        forceNat (expFastRange128 S sp0 sp1 sp2 m fuel' x0L x1L) fun yL =>
        forceNat (expFastRange128 S sp0 sp1 sp2 r fuel' x0R x1R) fun yR =>
          Nat.add yL (Nat.shiftLeft yR (Nat.mul S (Nat.mul 256 m)))

theorem expFastTile128_eq {S : ℕ} {f0 f1 : ℕ → ℕ → ℕ} (hS : 4096 ≤ S)
    (hf0 : ∀ t < 256, ∀ k < 64, f0 t k < 2) (hf1 : ∀ t < 256, ∀ k < 64, f1 t k < 2) :
    expFastTile128 (mkSpreadList 64 128 8 8) (mkSpreadList 1 32 15 15) (mkSpreadList 4096 S 8 8)
      (packW 64 256 (fun t => packW 1 64 (f0 t)))
      (packW 64 256 (fun t => packW 1 64 (f1 t))) =
      packW S 256 (fun t => packW 32 128 (fun k => if k < 64 then f0 t k else f1 t (k - 64))) := by
  set p0 := packW 64 256 (fun t => packW 1 64 (f0 t))
  set p1 := packW 64 256 (fun t => packW 1 64 (f1 t))
  set f128 : ℕ → ℕ → ℕ := fun t k => if k < 64 then f0 t k else f1 t (k - 64)
  have hf128 : ∀ t < 256, ∀ k < 128, f128 t k < 2 := fun t ht k hk => by
    dsimp [f128]; split_ifs with h; exact hf0 t ht k h; exact hf1 t ht (k - 64) (by omega)
  have hsp0 : ∀ (g : ℕ → ℕ → ℕ), (∀ t < 256, ∀ k < 64, g t k < 2) →
      (if Nat.beq (packW 64 256 (fun t => packW 1 64 (g t))) 0 = true then 0
       else spreadList (mkSpreadList 64 128 8 8) (packW 64 256 (fun t => packW 1 64 (g t)))) =
      packW 128 256 (fun t => packW 1 64 (g t)) := fun g hg => by
    have hse := spreadList_eq (w := 64) (S := 128) (D := 8) (f := fun t => packW 1 64 (g t))
      (by decide) (by decide) (fun t ht => packW_lt (w := 1) (L := 64) (hg t ht))
    by_cases hz : packW 64 256 (fun t => packW 1 64 (g t)) = 0
    · rw [hz, show Nat.beq 0 0 = true from rfl]; simp only [ite_true]
      symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
      have hgt := packW_get (w := 64) (L := 256) (Finset.mem_range.mp ht) (fun k hk => packW_lt (w := 1) (L := 64) (hg k hk))
      rw [hz] at hgt
      have hgt0 : packW 1 64 (g t) = 0 := by simpa using hgt.symm
      change packW 1 64 (g t) * _ = 0; rw [hgt0, Nat.zero_mul]
    · have hbf : Nat.beq (packW 64 256 (fun t => packW 1 64 (g t))) 0 = false := by
        cases h : Nat.beq (packW 64 256 (fun t => packW 1 64 (g t))) 0 with
        | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
      rw [hbf]; simp only [Bool.false_eq_true, ite_false]; exact hse
  unfold expFastTile128
  by_cases hz : p0 = 0 ∧ p1 = 0
  · obtain ⟨hz0, hz1⟩ := hz
    simp only [hz0, hz1, show (Nat.beq 0 0 && Nat.beq 0 0) = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
    have ht' := Finset.mem_range.mp ht
    have hg0 := packW_get (w := 64) (L := 256) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf0 k hk))
    have hg1 := packW_get (w := 64) (L := 256) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf1 k hk))
    dsimp [p0] at hz0; dsimp [p1] at hz1; rw [hz0] at hg0; rw [hz1] at hg1
    have hin : packW 32 128 (f128 t) = 0 := by
      unfold packW; apply Finset.sum_eq_zero; intro k hk
      have hk' := Finset.mem_range.mp hk
      have hfk : f128 t k = 0 := by
        dsimp [f128]; split_ifs with h64
        · have := packW_get (w := 1) (L := 64) h64 (hf0 t ht'); rw [← hg0] at this; simpa using this.symm
        · have := packW_get (w := 1) (L := 64) (show k - 64 < 64 by omega) (hf1 t ht'); rw [← hg1] at this; simpa using this.symm
      simp [hfk]
    change packW 32 128 (f128 t) * _ = 0; simp [hin]
  · have hbf : (Nat.beq p0 0 && Nat.beq p1 0) = false := by
      cases h : (Nat.beq p0 0 && Nat.beq p1 0) with
      | false => rfl
      | true => simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact absurd h hz
    rw [hbf]; simp only [Bool.false_eq_true, ite_false, forceNat_eq]
    rw [hsp0 f0 hf0, hsp0 f1 hf1]
    have h128 : Nat.add (packW 128 256 (fun t => packW 1 64 (f0 t)))
        (Nat.shiftLeft (packW 128 256 (fun t => packW 1 64 (f1 t))) 64) =
        packW 128 256 (fun t => packW 1 128 (f128 t)) := by
      change packW 128 256 _ + (packW 128 256 _ <<< 64) = _
      rw [Nat.shiftLeft_eq, packW_mul_const_lane, packW_add]
      unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * (2 ^ 128) ^ t) ?_
      dsimp only; rw [show (128 : ℕ) = 64 + 64 by decide, Finset.sum_range_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun k hk => by dsimp only [f128]; rw [if_pos (Finset.mem_range.mp hk)]
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [f128]; rw [if_neg (by omega : ¬ (64 + k < 64)), show 64 + k - 64 = k by omega, Nat.mul_assoc]
        apply congrArg (f1 t k * ·)
        rw [pow_one, pow_add, Nat.mul_comm]
    have h1 : packW 128 256 (fun t => packW 1 128 (f128 t)) = packW 1 (2 ^ 15) (fun i => f128 (i / 128) (i % 128)) := by
      simpa [show (1 : ℕ) * 128 = 128 by decide, show (256 : ℕ) * 128 = 2 ^ 15 by decide] using
        (packW_packW_eq (w := 1) (n := 256) (m := 128) (f := f128))
    have hsp1 := spreadList_eq (w := 1) (S := 32) (D := 15) (f := fun i => f128 (i / 128) (i % 128))
      (by decide) (by decide) (fun i hi => hf128 (i / 128) (by omega) (i % 128) (Nat.mod_lt i (by decide)))
    have h2 : packW 32 (2 ^ 15) (fun i => f128 (i / 128) (i % 128)) = packW 4096 256 (fun t => packW 32 128 (f128 t)) := by
      simpa [show (32 : ℕ) * 128 = 4096 by decide, show (256 : ℕ) * 128 = 2 ^ 15 by decide] using
        (packW_packW_eq (w := 32) (n := 256) (m := 128) (f := f128)).symm
    have hsp2 := spreadList_eq (w := 4096) (S := S) (D := 8) (f := fun t => packW 32 128 (f128 t))
      (by decide) hS (fun t ht => packW_lt (w := 32) (L := 128) (fun k hk => (hf128 t ht k hk).trans (by decide)))
    exact (congrArg (spreadList (mkSpreadList 4096 S 8 8))
      ((congrArg (spreadList (mkSpreadList 1 32 15 15)) (h128.trans h1)).trans (hsp1.trans h2))).trans hsp2

theorem expFastRange128_eq {S : ℕ} (hS : 4096 ≤ S) :
    ∀ fuel n (f0 f1 : ℕ → ℕ → ℕ), n ≤ 2 ^ fuel →
      (∀ t < 256 * n, ∀ k < 64, f0 t k < 2) → (∀ t < 256 * n, ∀ k < 64, f1 t k < 2) →
      expFastRange128 S (mkSpreadList 64 128 8 8) (mkSpreadList 1 32 15 15) (mkSpreadList 4096 S 8 8) n fuel
        (packW 64 (256 * n) (fun t => packW 1 64 (f0 t)))
        (packW 64 (256 * n) (fun t => packW 1 64 (f1 t))) =
      packW S (256 * n) (fun t => packW 32 128 (fun k => if k < 64 then f0 t k else f1 t (k - 64))) := by
  have hone : ∀ (fuel : ℕ) (f0 f1 : ℕ → ℕ → ℕ),
      (∀ t < 256, ∀ k < 64, f0 t k < 2) → (∀ t < 256, ∀ k < 64, f1 t k < 2) →
      expFastRange128 S (mkSpreadList 64 128 8 8) (mkSpreadList 1 32 15 15) (mkSpreadList 4096 S 8 8) 1 fuel
        (packW 64 (256 * 1) (fun t => packW 1 64 (f0 t)))
        (packW 64 (256 * 1) (fun t => packW 1 64 (f1 t))) =
      packW S (256 * 1) (fun t => packW 32 128 (fun k => if k < 64 then f0 t k else f1 t (k - 64))) := by
    intro fuel f0 f1 hf0 hf1; simp only [expFastRange128, Nat.mul_one, allBitsRaw_eq]
    have hlt : ∀ g : ℕ → ℕ → ℕ, (∀ t < 256, ∀ k < 64, g t k < 2) →
        Nat.land (packW 64 256 fun t => packW 1 64 (g t)) (allBits 16384) = packW 64 256 (fun t => packW 1 64 (g t)) := fun g hg => by
      change (_ &&& allBits 16384) = _; rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (packW_lt (w := 64) (L := 256) (fun t ht => packW_lt (w := 1) (L := 64) (hg t ht)))
    rw [hlt f0 hf0, hlt f1 hf1]; exact expFastTile128_eq hS hf0 hf1
  intro fuel; induction fuel with
  | zero =>
    intro n f0 f1 hn hf0 hf1
    match n with
    | 0 => simp [expFastRange128, packW]
    | 1 => exact hone 0 f0 f1 (by simpa using hf0) (by simpa using hf1)
    | n + 2 => omega
  | succ fuel ih =>
    intro n f0 f1 hn hf0 hf1
    match n with
    | 0 => simp [expFastRange128, packW]
    | 1 => exact hone (fuel + 1) f0 f1 (by simpa using hf0) (by simpa using hf1)
    | n + 2 =>
      unfold expFastRange128; dsimp only
      set p0 := packW 64 (256 * (n + 2)) (fun t => packW 1 64 (f0 t))
      set p1 := packW 64 (256 * (n + 2)) (fun t => packW 1 64 (f1 t))
      by_cases hz : p0 = 0 ∧ p1 = 0
      · obtain ⟨hz0, hz1⟩ := hz
        simp only [hz0, hz1, show (Nat.beq 0 0 && Nat.beq 0 0) = true from rfl, ite_true]
        symm; unfold packW; apply Finset.sum_eq_zero; intro t ht
        have ht' := Finset.mem_range.mp ht
        have hg0 := packW_get (w := 64) (L := 256 * (n + 2)) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf0 k hk))
        have hg1 := packW_get (w := 64) (L := 256 * (n + 2)) ht' (fun k hk => packW_lt (w := 1) (L := 64) (hf1 k hk))
        dsimp [p0] at hz0; dsimp [p1] at hz1; rw [hz0] at hg0; rw [hz1] at hg1
        have hin : packW 32 128 (fun k => if k < 64 then f0 t k else f1 t (k - 64)) = 0 := by
          unfold packW; apply Finset.sum_eq_zero; intro k hk
          have hk' := Finset.mem_range.mp hk
          have hfk : (if k < 64 then f0 t k else f1 t (k - 64)) = 0 := by
            split_ifs with h64
            · have := packW_get (w := 1) (L := 64) h64 (hf0 t ht'); rw [← hg0] at this; simpa using this.symm
            · have := packW_get (w := 1) (L := 64) (show k - 64 < 64 by omega) (hf1 t ht'); rw [← hg1] at this; simpa using this.symm
          simp [hfk]
        change packW 32 128 _ * _ = 0; simp [hin]
      · have hbf : (Nat.beq p0 0 && Nat.beq p1 0) = false := by
          cases h : (Nat.beq p0 0 && Nat.beq p1 0) with
          | false => rfl
          | true => simp only [Bool.and_eq_true, Nat.beq_eq] at h; exact absurd h hz
        rw [hbf]; simp only [Bool.false_eq_true, ite_false, forceNat_eq, allBitsRaw_eq]
        set m := (n + 2) / 2; set r := (n + 2) - m
        have hmr : m + r = n + 2 := by dsimp [m, r]; omega
        have h2f : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
        have hm_le : m ≤ 2 ^ fuel := by dsimp [m]; omega
        have hr_le : r ≤ 2 ^ fuel := by dsimp [m, r]; omega
        have hsp_pair : ∀ (g : ℕ → ℕ → ℕ), (∀ t < 256 * (n + 2), ∀ k < 64, g t k < 2) →
            Nat.land (packW 64 (256 * (n + 2)) (fun t => packW 1 64 (g t))) (allBits (Nat.mul 16384 m)) =
              packW 64 (256 * m) (fun t => packW 1 64 (g t)) ∧
            Nat.shiftRight (packW 64 (256 * (n + 2)) (fun t => packW 1 64 (g t))) (Nat.mul 16384 m) =
              packW 64 (256 * r) (fun t => packW 1 64 (g (256 * m + t))) := fun g hg => by
          have hsplit : packW 64 (256 * (n + 2)) (fun t => packW 1 64 (g t)) =
              packW 64 (256 * m) (fun t => packW 1 64 (g t)) +
              packW 64 (256 * r) (fun t => packW 1 64 (g (256 * m + t))) * 2 ^ (16384 * m) := by
            rw [← hmr, Nat.mul_add, ← Nat.shiftLeft_eq, show 16384 * m = 64 * (256 * m) by ring, packW_append]
            unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : t < 256 * m
            · simp [ht]
            · simp [ht, show 256 * m + (t - 256 * m) = t by omega]
          have hltL : packW 64 (256 * m) (fun t => packW 1 64 (g t)) < 2 ^ (16384 * m) := by
            rw [show 16384 * m = 64 * (256 * m) by ring]
            exact packW_lt (fun t ht => packW_lt (hg t (by omega)))
          constructor
          · change (_ &&& allBits (16384 * m)) = _
            rw [allBits_eq, Nat.and_two_pow_sub_one_eq_mod, hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltL]
          · change (_ >>> (16384 * m)) = _
            rw [Nat.shiftRight_eq_div_pow, hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hltL, Nat.zero_add]
        obtain ⟨hx0L, hx0R⟩ := hsp_pair f0 hf0
        obtain ⟨hx1L, hx1R⟩ := hsp_pair f1 hf1
        have hm_eq : Nat.div (n + 2) 2 = m := rfl
        have hr_eq : Nat.sub (n + 2) m = r := rfl
        rw [hm_eq, hr_eq, hx0L, hx0R, hx1L, hx1R]
        rw [ih m f0 f1 hm_le (fun t ht => hf0 t (by omega)) (fun t ht => hf1 t (by omega)),
            ih r (fun t => f0 (256 * m + t)) (fun t => f1 (256 * m + t)) hr_le
              (fun t ht => hf0 (256 * m + t) (by omega)) (fun t ht => hf1 (256 * m + t) (by omega))]
        change packW S (256 * m) _ + (packW S (256 * r) _ <<< (S * (256 * m))) = _
        rw [packW_append, ← Nat.mul_add, hmr]
        unfold packW; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t < 256 * m
        · simp [ht]
        · simp [ht, show 256 * m + (t - 256 * m) = t by omega]

noncomputable def buildHlo32StrideGrp (mm : ModMeta) (rough57 : ℕ) : ℕ :=
  let G := mm.G; let q := G.q; let rl := mm.rl; let M := grpM G
  let sh := Nat.sub 48 rl; let W := Nat.mul 64 M
  let bOffTail := Nat.sub (Nat.shiftRight (fastLog 49153).1 sh) 2
  let delta := Nat.sub bOffTail mm.b0
  forceNat (Nat.land rough57 (allBitsRaw splitSlot)) fun bitsAll =>
  forceNat (mkGrpTab16 G) fun dlogTab =>
  forceCubic64KCtx (mkCubic64KCtx 8 (Nat.sub rl 13) 2 10 rl bOffTail q) fun ctx8 =>
  forceCubic64KCtx (mkCubic64KCtx 10 (Nat.sub rl 15) 4 16 rl bOffTail q) fun ctx10 =>
  if Nat.ble M 64 then
    let tf := tagLo64 dlogTab
    forceNat (treeW 64 (leafExactDirect64 sh mm.b0 q mantissaPacked tf) 64 8 0 (Nat.land bitsAll (allBitsRaw 16384))) fun spHead =>
    forceNat (spanValW 64 spHead) fun head64 =>
    forceNat (mkTagVecW 64 q 256 tf) fun tv8 =>
    forceNat (mkTagVecW 64 q 1024 tf) fun tv10 =>
    forceNat (treeW 64 (leafCubic64KRW ctx8 mantissaPacked tv8) 256 7 64 (Nat.land (Nat.shiftRight bitsAll 16384) (allBitsRaw 32768))) fun sp2a =>
    forceNat (treeW 64 (leafCubic64KRW ctx8 mantissaPacked tv8) 256 6 192 (Nat.land (Nat.shiftRight bitsAll 49152) (allBitsRaw 16384))) fun sp2b =>
    forceNat (treeW 64 (leafCubic64KRW ctx10 mantissaPacked tv10) 1024 6 64 (Nat.shiftRight bitsAll 65536)) fun sp3 =>
    forceNat (spanValW 64 (mergeSpanW 64 (mergeSpanW 64 sp2a sp2b) sp3)) fun tail64 =>
    forceNat (Nat.add head64 (Nat.shiftLeft tail64 (Nat.mul 64 delta))) fun raw64 =>
    if Nat.ble 32 M then
      forceList3 (mkSpreadList 1 32 15 15) fun sp1 =>
      forceList3 (mkSpreadList 2048 W 9 9) fun sp2 =>
        expFastRange W sp1 sp2 mm.nTilesLo 12 raw64
    else
      forceExp64Ctx32 (mkExp64Ctx32 M mm.d_M) fun expCtx =>
        expandOne64Range32 expCtx mm.nTilesLo 12 raw64
  else
    let tf0 := tagLo64 dlogTab; let tf1 := tagHi64 dlogTab
    forceNat (treeW 64 (leafExactDirect64 sh mm.b0 q mantissaPacked tf0) 64 8 0 (Nat.land bitsAll (allBitsRaw 16384))) fun spH0 =>
    forceNat (treeW 64 (leafExactDirect64 sh mm.b0 q mantissaPacked tf1) 64 8 0 (Nat.land bitsAll (allBitsRaw 16384))) fun spH1 =>
    forceNat (spanValW 64 spH0) fun head0 =>
    forceNat (spanValW 64 spH1) fun head1 =>
    forceNat (mkTagVecW 64 q 256 tf0) fun tv8_0 =>
    forceNat (mkTagVecW 64 q 256 tf1) fun tv8_1 =>
    forceNat (mkTagVecW 64 q 1024 tf0) fun tv10_0 =>
    forceNat (mkTagVecW 64 q 1024 tf1) fun tv10_1 =>
    forceList (treeWList 64 2 (leafCubic64KRW2 ctx8 mantissaPacked tv8_0 tv8_1) 256 7 64 (Nat.land (Nat.shiftRight bitsAll 16384) (allBitsRaw 32768))) fun sp2a =>
    forceList (treeWList 64 2 (leafCubic64KRW2 ctx8 mantissaPacked tv8_0 tv8_1) 256 6 192 (Nat.land (Nat.shiftRight bitsAll 49152) (allBitsRaw 16384))) fun sp2b =>
    forceList (treeWList 64 2 (leafCubic64KRW2 ctx10 mantissaPacked tv10_0 tv10_1) 1024 6 64 (Nat.shiftRight bitsAll 65536)) fun sp3 =>
    forceList (mergeSpanWList 64 (mergeSpanWList 64 sp2a sp2b) sp3) fun spAll =>
    forceNat (Nat.add head0 (Nat.shiftLeft (spanValW 64 (spAll.getD 0 0)) (Nat.mul 64 delta))) fun raw0 =>
    forceNat (Nat.add head1 (Nat.shiftLeft (spanValW 64 (spAll.getD 1 0)) (Nat.mul 64 delta))) fun raw1 =>
    forceList3 (mkSpreadList 64 128 8 8) fun sp0 =>
    forceList3 (mkSpreadList 1 32 15 15) fun sp1 =>
    forceList3 (mkSpreadList 4096 W 8 8) fun sp2 =>
      expFastRange128 W sp0 sp1 sp2 (Nat.mul 2 mm.nTilesLo) 13 raw0 raw1

set_option maxHeartbeats 1600000 in
theorem buildHlo32StrideGrp_sound {mm : ModMeta} {rough57 : ℕ}
    (hm : modMetaOK mm = true)
    (hrough : ∀ s < 57 * blockLen, rough57.testBit s = true ↔ cutoff < (val6 0 s).minFac)
    (hM2 : 2 ≤ grpM mm.G) (hM133 : grpM mm.G < 133)
    (hk128 : grpKIdxLt128 mm.G = true)
    (hnTilesLo : mm.nTilesLo ≤ 2 ^ 12) :
    let G := mm.G; let M := grpM G
    buildHlo32StrideGrp mm rough57 =
      packW (64 * M) (512 * mm.nTilesLo) (fun t =>
        packW 32 M (liftGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride mm.rl)) t)) ∧
    (∀ t < 512 * mm.nTilesLo, ∀ j < G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride mm.rl) t j ≤ 1) := by
  obtain ⟨hq3, hq105, hrl12, hrl18, hdM, hnTilesLo', _, _, _, hK1, hb0_le, hb0_hi,
    _, _, _, _, _, _, _, _, _, _, _, _, hvd, _⟩ := modMetaOK_facts hm
  obtain ⟨hG, _, _, _, hinj_v, hcop_v, _⟩ := validDlog_facts hvd
  have hk128' := grpKIdxLt128_spec hk128
  set G := mm.G; set q := G.q; set rl := mm.rl; set M := grpM G; set W := 64 * M; set sh := 48 - rl
  have hM65536 : M < 65536 := by omega
  have hq0 : 0 < q := by omega
  have hsh30 : 30 ≤ sh := by omega
  have hV64 : ValidBinFn64 (2 ^ rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) (binHloStride rl) :=
    binHloStride_valid64 hrl18
  have hbnds : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → mm.b0 ≤ binHloStride rl u ∧ binHloStride rl u < mm.b0 + 512 * mm.nTilesLo :=
    fun u hu hru => binHloStride_bounds hrl18 hb0_le hb0_hi hu hru
  have hcnt_any_u : ∀ b_bin r, (((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac).filter fun u =>
      binHloStride rl u = b_bin ∧ u % q = r).card ≤ 1 := fun b_bin r =>
    bin_card_bound_of_valid (R := 2 ^ rl) (q := q) (M := splitMax) (K := 1)
      (S := (Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) (binFn := binHloStride rl)
      (by positivity) (by omega)
      (fun u hu => by obtain ⟨s, rfl⟩ := rough_is_val6 (Finset.mem_filter.mp hu).2; exact val6_odd s)
      (fun u hu => by have := rough_ge_563 (Finset.mem_filter.mp hu).2; omega)
      (fun u hu => Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hu).1))
      hV64.to32 (by simpa [Nat.mul_one] using hK1) b_bin r
  have hcnt_le1 : ∀ t < 512 * mm.nTilesLo, ∀ j < G.phi,
      roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride rl) t j ≤ 1 := fun t _ j _ => by
    unfold roughCountIn
    have heq : (Finset.range (splitMax + 1)).filter (fun u => cutoff < u.minFac ∧ binHloStride rl u = mm.b0 + t ∧ u % q = grpRes G j) =
        ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac).filter (fun u => binHloStride rl u = mm.b0 + t ∧ u % q = grpRes G j) := by
      ext u; simp only [Finset.mem_filter, and_assoc]
    rw [heq]; exact hcnt_any_u (mm.b0 + t) (grpRes G j)
  have hcnt_any_le1 : ∀ b_bin j, ((Finset.Ico 0 splitSlot).filter fun s => cutoff < (val6 0 s).minFac ∧
      binHloStride rl (val6 0 s) = b_bin ∧ val6 0 s % q = grpRes G j).card ≤ 1 := fun b_bin j => by
    have hinj : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
    rw [← Finset.card_image_of_injective _ hinj]
    have hsub : ((Finset.Ico 0 splitSlot).filter fun s => cutoff < (val6 0 s).minFac ∧
        binHloStride rl (val6 0 s) = b_bin ∧ val6 0 s % q = grpRes G j).image (val6 0) ⊆
        ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac).filter fun u => binHloStride rl u = b_bin ∧ u % q = grpRes G j := by
      intro u hu; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hsi, hru, hb, hm'⟩ := Finset.mem_filter.mp hs
      have hslt := (Finset.mem_Ico.mp hsi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold splitSlot at hslt; unfold val6 splitMax; omega), hru⟩, hb, hm'⟩
    exact (Finset.card_le_card hsub).trans (hcnt_any_u b_bin (grpRes G j))
  have hcnt_any_k_le1 : ∀ a b bOff k t, a ≤ b → b ≤ splitSlot →
      liftGrp G (aBinCountRangeGrp a b bOff G (binHloStride rl)) t k ≤ 1 := fun a b bOff k t hab hbs => by
    unfold liftGrp; split_ifs with hc
    · unfold aBinCountRangeGrp
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (Nat.zero_le _) hbs))).trans (hcnt_any_le1 (bOff + t) _)
    · exact Nat.zero_le 1
  set bOffTail := (fastLog 49153).1 >>> sh - 2
  set nTilesTail := ((fastLog splitMax).2 >>> sh - bOffTail) / 512 + 1
  have hbOff_ge_b0 : mm.b0 ≤ bOffTail := by
    have hfl563 := (fastLog_gap (by decide : 1 ≤ 563) (by unfold upper; decide)).1
    have hfl49 := (fastLog_gap (by decide : 1 ≤ 49153) (by unfold upper; decide)).2
    have hlog : Real.log (563 : ℝ) + 4 ≤ Real.log (49153 : ℝ) := by
      have : (563 : ℝ) * Real.exp 4 ≤ 49153 := by
        have he4 : Real.exp 4 ≤ 55 := by
          have h1 : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          have h2 : (Real.exp 1) ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
          rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]; linarith [show (2.72 : ℝ) ^ 4 ≤ 55 by norm_num]
        linarith [mul_le_mul_of_nonneg_left he4 (by norm_num : (0 : ℝ) ≤ 563)]
      have h1 := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
    have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) := by
      unfold logScale; push_cast; rw [← pow_add, show rl + sh = 48 by omega]; norm_num
    have h4m : (4195000 : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
      exact_mod_cast le_trans (by decide : 4195000 ≤ 2 ^ 30) (Nat.pow_le_pow_right (by decide) hsh30)
    have hcmpR : ((fastLog 563).1 : ℝ) + 3 * ((2 ^ sh : ℕ) : ℝ) ≤ ((fastLog 49153).1 : ℝ) := by
      have h12 : (4 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) := by exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hrl12)
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ))
      rw [hls] at hfl563 hfl49; push_cast at h4m h12 hmul hfl563 hfl49 ⊢; nlinarith
    have hgapN : (fastLog 563).1 + 3 * 2 ^ sh ≤ (fastLog 49153).1 := by exact_mod_cast hcmpR
    have hdiv : (fastLog 563).1 >>> sh + 3 ≤ (fastLog 49153).1 >>> sh := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have h1 := Nat.div_le_div_right (c := 2 ^ sh) hgapN
      rwa [Nat.add_mul_div_right _ _ (by positivity)] at h1
    dsimp [bOffTail]; omega
  have htail_ge : ∀ s, 16384 ≤ s → s < splitSlot → bOffTail ≤ binHloStride rl (val6 0 s) := fun s hs1 hs2 => by
    have hv49 : 49153 ≤ val6 0 s := by unfold val6; omega
    have hfl49 := (fastLog_bounds (by decide : 1 ≤ 49153)).1
    have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) := by
      unfold logScale; push_cast; rw [← pow_add, show rl + sh = 48 by omega]; norm_num
    have h2sh : (0 : ℝ) < ((2 ^ sh : ℕ) : ℝ) := by positivity
    have hVs : ((binHloStride rl (val6 0 s) : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) ∧
        ((2 ^ rl : ℕ) : ℝ) * Real.log ((val6 0 s : ℕ) : ℝ) < ((binHloStride rl (val6 0 s) : ℕ) : ℝ) + 1 + 1 / 64 := by
      unfold binHloStride; rw [val6_slot_recover, if_neg (by omega : ¬ s < 16384)]
      by_cases h65 : s < 65536
      · rw [if_pos h65]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tier8_props hrl18 (w := s / 256) (by omega) (by omega)
        have hpr := cubic_hlo_lane_props (d := 8) (s2 := 2) (s3 := 10) (w := s / 256) (rl := rl)
          (by decide) (by decide) hrl18 (by simpa using a1) (by simpa using a2) (by simpa using a3)
          (by simpa using a4) (by simpa using a5) (by simpa using a6) (by simpa using a7) (by simpa using a8)
        simpa [show 256 * (s / 256) + s % 256 = s by omega] using (hpr.1 (s % 256) (Nat.mod_lt s (by decide))).2.2.2.2
      · rw [if_neg h65]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tier10_props hrl18 (w := s / 1024) (by omega) (by unfold splitSlot at hs2; omega)
        have hpr := cubic_hlo_lane_props (d := 10) (s2 := 4) (s3 := 16) (w := s / 1024) (rl := rl)
          (by decide) (by decide) hrl18 (by simpa using a1) (by simpa using a2) (by simpa using a3)
          (by simpa using a4) (by simpa using a5) (by simpa using a6) (by simpa using a7) (by simpa using a8)
        simpa [show 1024 * (s / 1024) + s % 1024 = s by omega] using (hpr.1 (s % 1024) (Nat.mod_lt s (by decide))).2.2.2.2
    have hlog_le : Real.log (49153 : ℝ) ≤ Real.log ((val6 0 s : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hv49)
    have h49R : (((fastLog 49153).1 >>> sh : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (49153 : ℝ) := by
      have h1 : (((fastLog 49153).1 >>> sh : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) ≤ ((fastLog 49153).1 : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self _ _
      rw [hls] at hfl49; push_cast at h1 h2sh hfl49
      have h2 : (((fastLog 49153).1 >>> sh : ℕ) : ℝ) * (2 : ℝ) ^ sh ≤ (2 : ℝ) ^ rl * Real.log (49153 : ℝ) * (2 : ℝ) ^ sh := by rw [mul_right_comm]; linarith
      exact le_of_mul_le_mul_right (by push_cast; exact h2) (by push_cast; exact h2sh)
    have hltN : (fastLog 49153).1 >>> sh < binHloStride rl (val6 0 s) + 2 := by
      have hR : (((fastLog 49153).1 >>> sh : ℕ) : ℝ) < ((binHloStride rl (val6 0 s) + 2 : ℕ) : ℝ) := by
        push_cast; linarith [hVs.2, h49R, mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ))]
      exact_mod_cast hR
    dsimp [bOffTail]; omega
  have htail_lt : ∀ s, 16384 ≤ s → s < splitSlot → cutoff < (val6 0 s).minFac →
      binHloStride rl (val6 0 s) - bOffTail < 512 * nTilesTail := fun s hs1 hs2 hru => by
    have hv_le : val6 0 s ≤ splitMax := by unfold splitSlot at hs2; unfold val6 splitMax; omega
    have hfl_sp := (fastLog_bounds (by unfold splitMax; decide : 1 ≤ splitMax)).2
    have hV := hV64 (val6 0 s) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hru⟩)
    have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) := by
      unfold logScale; push_cast; rw [← pow_add, show rl + sh = 48 by omega]; norm_num
    have h2sh : (0 : ℝ) < ((2 ^ sh : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((val6 0 s : ℕ) : ℝ) ≤ Real.log (splitMax : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < val6 0 s by unfold val6; omega)) (by exact_mod_cast hv_le)
    have hlt1 : ((fastLog splitMax).2 : ℝ) < ((((fastLog splitMax).2 >>> sh) + 1 : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul (fastLog splitMax).2 (2 ^ sh) (by positivity)
    have hlt2 : ((binHloStride rl (val6 0 s) : ℕ) : ℝ) < ((((fastLog splitMax).2 >>> sh) + 1 : ℕ) : ℝ) := by
      have h1 : ((binHloStride rl (val6 0 s) : ℕ) : ℝ) * ((2 ^ sh : ℕ) : ℝ) ≤ ((fastLog splitMax).2 : ℝ) := by
        rw [hls] at hfl_sp
        have h2 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ))
        have h3 := mul_le_mul_of_nonneg_right (le_trans hV.1 h2) h2sh.le
        linarith
      exact lt_of_mul_lt_mul_right (by linarith) h2sh.le
    have hltN : binHloStride rl (val6 0 s) ≤ (fastLog splitMax).2 >>> sh := by
      have : binHloStride rl (val6 0 s) < (fastLog splitMax).2 >>> sh + 1 := by exact_mod_cast hlt2
      omega
    have hge := htail_ge s hs1 hs2
    dsimp [nTilesTail]; omega
  have hnTilesTail_le : nTilesTail ≤ 2 ^ 12 := by
    have hsh_eq : sh = 30 ∨ sh = 31 ∨ sh = 32 ∨ sh = 33 ∨ sh = 34 ∨ sh = 35 ∨ sh = 36 := by omega
    dsimp [nTilesTail, bOffTail]
    rcases hsh_eq with h | h | h | h | h | h | h <;> (rw [h]; decide)
  refine ⟨?_, hcnt_le1⟩
  unfold buildHlo32StrideGrp; simp only [forceNat_eq, forceCubic64KCtx_eq, forceList_eq, forceList3_eq, forceExp64Ctx32_eq]
  change (if Nat.ble M 64 = true then _ else _) = _
  set bitsAll := rough57 &&& allBitsRaw splitSlot
  have hbits_lt : bitsAll < 2 ^ splitSlot := by dsimp [bitsAll]; rw [allBitsRaw_eq]; exact subF_lt
  have hbits_tb : ∀ s, bitsAll.testBit s = true ↔ s < splitSlot ∧ cutoff < (val6 0 s).minFac := fun s => by
    dsimp [bitsAll]; rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one]
    constructor
    · rintro ⟨h1, h2⟩; have hlt : s < splitSlot := by simpa using h2
      exact ⟨hlt, (hrough s (lt_trans hlt (by unfold splitSlot blockLen; decide))).mp h1⟩
    · rintro ⟨hlt, hru⟩; exact ⟨(hrough s (lt_trans hlt (by unfold splitSlot blockLen; decide))).mpr hru, by simpa using hlt⟩
  -- 1) Evaluate 64-bit head ([0, 16384))
  have hhead_eval : ∀ (tagFn : ℕ → ℕ) (kOff m : ℕ),
      (∀ s ∈ Finset.Ico 0 16384, cutoff < (val6 0 s).minFac →
        tagFn (val6 0 s % q) = ∑ k ∈ Finset.range m,
          if grpIsCanon G (kOff + k) = true ∧ val6 0 s % q = grpRes G (grpJOfK G (kOff + k)) then 2 ^ k else 0) →
      spanValW 64 (treeW 64 (leafExactDirect64 sh mm.b0 q mantissaPacked tagFn) 64 8 0 (Nat.land bitsAll (allBitsRaw 16384))) =
      packW 64 (512 * mm.nTilesLo) (fun t => packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 0 16384 mm.b0 G (binHloStride rl)) t (kOff + k))) := by
    intro tagFn kOff m htag_eq
    set bitsH := Nat.land bitsAll (allBitsRaw 16384)
    have hbitsH_lt : bitsH < 2 ^ (64 * 2 ^ 8) := by dsimp [bitsH]; rw [allBitsRaw_eq]; exact subF_lt
    have hbitsH_tb : ∀ s, bitsH.testBit s = true ↔ s < 16384 ∧ cutoff < (val6 0 s).minFac := fun s => by
      dsimp [bitsH]; change (bitsAll &&& allBitsRaw 16384).testBit s = true ↔ _
      rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, hbits_tb]
      constructor
      · rintro ⟨⟨_, hru⟩, h16⟩; exact ⟨h16, hru⟩
      · rintro ⟨h16, hru⟩; exact ⟨⟨lt_trans h16 (by unfold splitSlot; decide), hru⟩, h16⟩
    rw [treeW_val_bits (W := 64) (L := 64) (d := 8) (val := fun s =>
      tagFn (val6 0 s % q) * (2 ^ 64) ^ ((fastLog (val6 0 s)).1 >>> sh - mm.b0)) 0 bitsH
      (fun w' _ hw' => by
        dsimp only; rw [Nat.sub_zero]
        apply leafExactDirect64_sound hsh30 (by omega)
        intro k hk htk
        rw [allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true] at htk
        have htb := (hbitsH_tb (64 * w' + k)).mp htk.1
        have hsp_lt : 64 * w' + k < splitSlot := lt_trans htb.1 (by unfold splitSlot; decide)
        have hbu := (hbnds (val6 0 (64 * w' + k)) (Finset.mem_range.mpr (by unfold splitSlot at hsp_lt; unfold val6 splitMax; omega)) htb.2).1
        unfold binHloStride at hbu; rw [val6_slot_recover, if_pos htb.1] at hbu; exact hbu) hbitsH_lt]
    simp only [Nat.mul_zero, Nat.zero_add, show 64 * 2 ^ 8 = 16384 by decide]
    have hflt : (∑ i ∈ Finset.range 16384, if bitsH.testBit i = true then
        tagFn (val6 0 i % q) * (2 ^ 64) ^ ((fastLog (val6 0 i)).1 >>> sh - mm.b0) else 0) =
        ∑ s ∈ (Finset.Ico 0 16384).filter (fun s => cutoff < (val6 0 s).minFac),
          tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - mm.b0) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range 16384).filter (fun i => bitsH.testBit i = true) = (Finset.Ico 0 16384).filter (fun s => cutoff < (val6 0 s).minFac) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.zero_le, true_and, hbitsH_tb]; exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩
      rw [hset]; refine Finset.sum_congr rfl fun s hs => ?_
      have hs16 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).2
      have hbin : binHloStride rl (val6 0 s) = (fastLog (val6 0 s)).1 >>> sh := by
        unfold binHloStride; rw [val6_slot_recover, if_pos hs16]
      rw [hbin]
    rw [hflt]
    exact sum_ico_to_packW_grp (a := 0) (b := 16384) (bOff := mm.b0) (nBins := 512 * mm.nTilesLo)
      (G := G) (W := 64) (wLane := 1) (kOff := kOff) (m := m) (binFn := binHloStride rl) (tagFn := tagFn)
      (fun s hs hru => by simpa [pow_one] using htag_eq s hs hru)
      (fun s hs hru => by
        have hs16 := (Finset.mem_Ico.mp hs).2
        have hsp : s < splitSlot := lt_trans hs16 (by unfold splitSlot; decide)
        have hbu := hbnds (val6 0 s) (Finset.mem_range.mpr (by unfold splitSlot at hsp; unfold val6 splitMax; omega)) hru
        exact ⟨hbu.1, by omega⟩)
  -- 2) Shared tail evaluation
  have htail_eval : ∀ (tagFn : ℕ → ℕ) (kOff m : ℕ), m ≤ 64 → kOff + m ≤ M →
      (∀ r < q, tagFn r < 2 ^ 64) →
      (∀ s ∈ Finset.Ico 16384 splitSlot, cutoff < (val6 0 s).minFac →
        tagFn (val6 0 s % q) = ∑ k ∈ Finset.range m,
          if grpIsCanon G (kOff + k) = true ∧ val6 0 s % q = grpRes G (grpJOfK G (kOff + k)) then 2 ^ k else 0) →
      let ctx8 := mkCubic64KCtx 8 (rl - 13) 2 10 rl bOffTail q
      let ctx10 := mkCubic64KCtx 10 (rl - 15) 4 16 rl bOffTail q
      let tv8 := mkTagVecW 64 q 256 tagFn
      let tv10 := mkTagVecW 64 q 1024 tagFn
      let sp2a := treeW 64 (leafCubic64KRW ctx8 mantissaPacked tv8) 256 7 64 (Nat.land (Nat.shiftRight bitsAll 16384) (allBitsRaw 32768))
      let sp2b := treeW 64 (leafCubic64KRW ctx8 mantissaPacked tv8) 256 6 192 (Nat.land (Nat.shiftRight bitsAll 49152) (allBitsRaw 16384))
      let sp3 := treeW 64 (leafCubic64KRW ctx10 mantissaPacked tv10) 1024 6 64 (Nat.shiftRight bitsAll 65536)
      spanValW 64 (mergeSpanW 64 (mergeSpanW 64 sp2a sp2b) sp3) =
      packW 64 (512 * nTilesTail) (fun t => packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k))) := by
    intro tagFn kOff m hm64 hkm htag_lt htag_eq ctx8 ctx10 tv8 tv10 sp2a sp2b sp3
    have hwin_sum : ∀ (L w b : ℕ) (bitsW : ℕ) (binW : ℕ → ℕ),
        (∀ i < L, bitsW.testBit i = true → 16384 ≤ L * w + i ∧ L * w + i < splitSlot ∧ cutoff < (val6 0 (L * w + i)).minFac ∧ binW i = binHloStride rl (val6 0 (L * w + i))) →
        (∑ i ∈ Finset.range L, if binW i = b then if bitsW.testBit i = true then tagFn (val6 0 (L * w + i) % q) else 0 else 0) < 2 ^ 64 := by
      intro L w b bitsW binW hbw
      calc (∑ i ∈ Finset.range L, if binW i = b then if bitsW.testBit i = true then tagFn (val6 0 (L * w + i) % q) else 0 else 0)
          = ∑ i ∈ (Finset.range L).filter (fun i => bitsW.testBit i = true ∧ binW i = b),
              ∑ k ∈ Finset.range m, if grpIsCanon G (kOff + k) = true ∧ val6 0 (L * w + i) % q = grpRes G (grpJOfK G (kOff + k)) then 2 ^ k else 0 := by
            trans (∑ i ∈ Finset.range L, if bitsW.testBit i = true ∧ binW i = b then tagFn (val6 0 (L * w + i) % q) else 0)
            · refine Finset.sum_congr rfl fun i _ => by by_cases h1 : binW i = b <;> by_cases h2 : bitsW.testBit i = true <;> simp [h1, h2]
            · rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi => ?_
              obtain ⟨hiL, hti, hbi⟩ := Finset.mem_filter.mp hi
              obtain ⟨h16, hsp, hru, _⟩ := hbw i (Finset.mem_range.mp hiL) hti
              exact htag_eq (L * w + i) (Finset.mem_Ico.mpr ⟨h16, hsp⟩) hru
        _ = ∑ k ∈ Finset.range m,
              ((Finset.range L).filter (fun i => bitsW.testBit i = true ∧ binW i = b ∧ grpIsCanon G (kOff + k) = true ∧ val6 0 (L * w + i) % q = grpRes G (grpJOfK G (kOff + k)))).card * 2 ^ k := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 2
            ext i; simp only [Finset.mem_filter, and_assoc]
        _ ≤ ∑ k ∈ Finset.range m, 1 * 2 ^ k := by
            refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_
            by_cases hc : grpIsCanon G (kOff + k) = true
            · have hinj : Function.Injective (fun i => L * w + i) := fun a c h => Nat.add_left_cancel h
              have hsub : ((Finset.range L).filter (fun i => bitsW.testBit i = true ∧ binW i = b ∧ grpIsCanon G (kOff + k) = true ∧ val6 0 (L * w + i) % q = grpRes G (grpJOfK G (kOff + k)))).image (fun i => L * w + i) ⊆
                  (Finset.Ico 0 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac ∧ binHloStride rl (val6 0 s) = b ∧ val6 0 s % q = grpRes G (grpJOfK G (kOff + k))) := by
                intro s hs; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
                obtain ⟨hiL, hti, hbi, _, hmod⟩ := Finset.mem_filter.mp hi
                obtain ⟨_, hsp, hru, hbw_eq⟩ := hbw i (Finset.mem_range.mp hiL) hti
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hsp⟩, hru, by rw [← hbw_eq]; exact hbi, hmod⟩
              rw [← Finset.card_image_of_injective _ hinj]
              exact (Finset.card_le_card hsub).trans (hcnt_any_le1 b _)
            · simp [hc]
        _ < 2 ^ 64 := by
            simp only [Nat.one_mul]
            have hgp := packW_lt (w := 1) (L := m) (f := fun _ => 1) (fun _ _ => by decide)
            unfold packW at hgp; simp only [pow_one, Nat.one_mul] at hgp
            exact hgp.trans_le (Nat.pow_le_pow_right (by decide) hm64)

    have hsp_tier8 : ∀ dT w0 : ℕ, 64 ≤ w0 → w0 + 2 ^ dT ≤ 256 →
        spanValW 64 (treeW 64 (leafCubic64KRW ctx8 mantissaPacked tv8) 256 dT w0
          (Nat.land (Nat.shiftRight bitsAll (256 * w0)) (allBitsRaw (256 * 2 ^ dT)))) =
        ∑ s ∈ (Finset.Ico (256 * w0) (256 * (w0 + 2 ^ dT))).filter (fun s => cutoff < (val6 0 s).minFac),
          tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail) := fun dT w0 hw0 hwEnd => by
      set bT := Nat.land (Nat.shiftRight bitsAll (256 * w0)) (allBitsRaw (256 * 2 ^ dT))
      have hbT_lt : bT < 2 ^ (256 * 2 ^ dT) := by dsimp [bT]; rw [allBitsRaw_eq]; exact subF_lt
      rw [treeW_val_bits (W := 64) (L := 256) (d := dT) (val := fun s => tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail)) w0 bT
        (fun w' hw1 hw2 => by
          dsimp only; set b := (bT >>> (256 * (w' - w0))) &&& allBits 256
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tier8_props hrl18 (w := w') (by omega) (by omega)
          have hbin_eq : ∀ i < 256, (laneValCubic 2 10 (fastLog (3 * 256 * w')).1 (3 * 256 * w') (3 * i + 1 + i % 2)) >>> sh = binHloStride rl (val6 0 (256 * w' + i)) := fun i hi => by
            unfold binHloStride; rw [val6_slot_recover, if_neg (by omega), if_pos (by omega)]
            simp [show (256 * w' + i) / 256 = w' by omega, show (256 * w' + i) % 256 = i by omega, sh]
          have hboff' : bOffTail ≤ (laneValCubic 2 10 (fastLog (3 * 256 * w')).1 (3 * 256 * w') 1) >>> sh := by
            have := htail_ge (256 * w') (by omega) (by unfold splitSlot; omega)
            simpa [hbin_eq 0 (by decide)] using this
          have hbtb : ∀ i < 256, b.testBit i = true → 16384 ≤ 256 * w' + i ∧ 256 * w' + i < splitSlot ∧ cutoff < (val6 0 (256 * w' + i)).minFac ∧
              (laneValCubic 2 10 (fastLog (3 * 256 * w')).1 (3 * 256 * w') (3 * i + 1 + i % 2)) >>> sh = binHloStride rl (val6 0 (256 * w' + i)) := fun i hi hti => by
            dsimp [b, bT] at hti; change (((bitsAll >>> (256 * w0) &&& allBitsRaw (256 * 2 ^ dT)) >>> (256 * (w' - w0))) &&& allBits 256).testBit i = true at hti
            rw [allBitsRaw_eq, allBits_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and,
                Nat.testBit_shiftRight, Bool.and_eq_true, Bool.and_eq_true] at hti
            have h1 := (hbits_tb (256 * w0 + (256 * (w' - w0) + i))).mp hti.1.1
            rw [show 256 * w0 + (256 * (w' - w0) + i) = 256 * w' + i by omega] at h1
            exact ⟨by omega, h1.1, h1.2, hbin_eq i hi⟩
          have hlf := leafCubic64KRW_sound (d := 8) (kShift := rl - 13) (s2 := 2) (s3 := 10) (rl := rl) (bOff := bOffTail) (q := q) (w := w') (bits := b) (tagFn := tagFn)
            (by decide) (by decide) (by omega) hq0 hrl12 hrl18 rfl (by simpa using a1) (by simpa using a2) (by simpa using a3)
            (by simpa using a4) (by simpa using a5) (by simpa using a6) (by simpa using a7) (by simpa using a8)
            subF_lt hboff' htag_lt (fun b_off _ => hwin_sum 256 w' ((laneValCubic 2 10 (fastLog (3 * 2 ^ 8 * w')).1 (3 * 2 ^ 8 * w') 1) >>> (48 - rl) + b_off) b _ hbtb)
          dsimp only [ctx8, tv8]
          have hlf' : spanValW 64 (leafCubic64KRW (mkCubic64KCtx 8 (rl - 13) 2 10 rl bOffTail q) mantissaPacked (mkTagVecW 64 q 256 tagFn) w' b) = _ := hlf
          rw [hlf']; refine Finset.sum_congr rfl fun i hi => ?_; by_cases hti : b.testBit i = true
          · simp only [hti, ite_true]; rw [show (2 ^ 8 : ℕ) = 256 by decide, hbin_eq i (Finset.mem_range.mp hi)]
          · simp [hti]) hbT_lt]
      rw [← Finset.sum_filter]
      have hbij : ((Finset.range (256 * 2 ^ dT)).filter (fun i => bT.testBit i = true)).image (fun i => 256 * w0 + i) =
          (Finset.Ico (256 * w0) (256 * (w0 + 2 ^ dT))).filter (fun s => cutoff < (val6 0 s).minFac) := by
        ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨hi, hti⟩, rfl⟩
          dsimp [bT] at hti; change (bitsAll >>> (256 * w0) &&& allBitsRaw (256 * 2 ^ dT)).testBit i = true at hti
          rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hti
          exact ⟨⟨by omega, by omega⟩, ((hbits_tb (256 * w0 + i)).mp hti.1).2⟩
        · rintro ⟨⟨h1, h2⟩, hru⟩; refine ⟨s - 256 * w0, ⟨by omega, ?_⟩, by omega⟩
          dsimp [bT]; change (bitsAll >>> (256 * w0) &&& allBitsRaw (256 * 2 ^ dT)).testBit (s - 256 * w0) = true
          rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(hbits_tb _).mpr ⟨by unfold splitSlot; omega, by rwa [show 256 * w0 + (s - 256 * w0) = s by omega]⟩, by omega⟩
      rw [← hbij, Finset.sum_image (fun a _ b _ h => by omega)]
    have hsp2a : spanValW 64 sp2a = ∑ s ∈ (Finset.Ico 16384 49152).filter (fun s => cutoff < (val6 0 s).minFac),
        tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail) := by
      have h := hsp_tier8 7 64 le_rfl (by decide); dsimp [sp2a]
      rw [show 256 * 64 = 16384 by decide, show 256 * 2 ^ 7 = 32768 by decide, show 256 * (64 + 2 ^ 7) = 49152 by decide] at h; exact h
    have hsp2b : spanValW 64 sp2b = ∑ s ∈ (Finset.Ico 49152 65536).filter (fun s => cutoff < (val6 0 s).minFac),
        tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail) := by
      have h := hsp_tier8 6 192 (by decide) (by decide); dsimp [sp2b]
      rw [show 256 * 192 = 49152 by decide, show 256 * 2 ^ 6 = 16384 by decide, show 256 * (192 + 2 ^ 6) = 65536 by decide] at h; exact h
    have hsp3 : spanValW 64 sp3 = ∑ s ∈ (Finset.Ico 65536 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac),
        tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail) := by
      dsimp [sp3]
      set b3 := Nat.shiftRight bitsAll 65536
      have hb3_lt : b3 < 2 ^ (1024 * 2 ^ 6) := by
        dsimp [b3]; change bitsAll >>> 65536 < _; rw [Nat.shiftRight_eq_div_pow]
        have hsp_le : splitSlot ≤ 65536 + 1024 * 2 ^ 6 := by unfold splitSlot; decide
        apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact lt_of_lt_of_le hbits_lt (Nat.pow_le_pow_right (by decide) hsp_le)
      change spanValW 64 (treeW 64 (leafCubic64KRW ctx10 mantissaPacked tv10) 1024 6 64 b3) = _
      rw [treeW_val_bits (W := 64) (L := 1024) (d := 6) (val := fun s => tagFn (val6 0 s % q) * (2 ^ 64) ^ (binHloStride rl (val6 0 s) - bOffTail)) 64 b3
        (fun w' hw1 hw2 => by
          dsimp only; set b := (b3 >>> (1024 * (w' - 64))) &&& allBits 1024
          by_cases hw103 : w' < 103
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := tier10_props hrl18 (w := w') hw1 hw103
            have hbin_eq : ∀ i < 1024, (laneValCubic 4 16 (fastLog (3 * 1024 * w')).1 (3 * 1024 * w') (3 * i + 1 + i % 2)) >>> sh = binHloStride rl (val6 0 (1024 * w' + i)) := fun i hi => by
              unfold binHloStride; rw [val6_slot_recover, if_neg (by omega), if_neg (by omega)]
              simp [show (1024 * w' + i) / 1024 = w' by omega, show (1024 * w' + i) % 1024 = i by omega, sh]
            have hboff' : bOffTail ≤ (laneValCubic 4 16 (fastLog (3 * 1024 * w')).1 (3 * 1024 * w') 1) >>> sh := by
              have := htail_ge (1024 * w') (by omega) (by unfold splitSlot; omega)
              simpa [hbin_eq 0 (by decide)] using this
            have hbtb : ∀ i < 1024, b.testBit i = true → 16384 ≤ 1024 * w' + i ∧ 1024 * w' + i < splitSlot ∧ cutoff < (val6 0 (1024 * w' + i)).minFac ∧
                (laneValCubic 4 16 (fastLog (3 * 1024 * w')).1 (3 * 1024 * w') (3 * i + 1 + i % 2)) >>> sh = binHloStride rl (val6 0 (1024 * w' + i)) := fun i hi hti => by
              dsimp [b, b3] at hti; change (((bitsAll >>> 65536) >>> (1024 * (w' - 64))) &&& allBits 1024).testBit i = true at hti
              rw [allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.and_eq_true] at hti
              have h1 := (hbits_tb (65536 + (1024 * (w' - 64) + i))).mp hti.1
              rw [show 65536 + (1024 * (w' - 64) + i) = 1024 * w' + i by omega] at h1
              exact ⟨by omega, h1.1, h1.2, hbin_eq i hi⟩
            have hlf := leafCubic64KRW_sound (d := 10) (kShift := rl - 15) (s2 := 4) (s3 := 16) (rl := rl) (bOff := bOffTail) (q := q) (w := w') (bits := b) (tagFn := tagFn)
              (by decide) (by decide) (by omega) hq0 hrl12 hrl18 rfl (by simpa using a1) (by simpa using a2) (by simpa using a3)
              (by simpa using a4) (by simpa using a5) (by simpa using a6) (by simpa using a7) (by simpa using a8)
              subF_lt hboff' htag_lt (fun b_off _ => hwin_sum 1024 w' ((laneValCubic 4 16 (fastLog (3 * 2 ^ 10 * w')).1 (3 * 2 ^ 10 * w') 1) >>> (48 - rl) + b_off) b _ hbtb)
            dsimp only [ctx10, tv10]
            have hlf' : spanValW 64 (leafCubic64KRW (mkCubic64KCtx 10 (rl - 15) 4 16 rl bOffTail q) mantissaPacked (mkTagVecW 64 q 1024 tagFn) w' b) = _ := hlf
            rw [hlf']; refine Finset.sum_congr rfl fun i hi => ?_; by_cases hti : b.testBit i = true
            · simp only [hti, ite_true]; rw [show (2 ^ 10 : ℕ) = 1024 by decide, hbin_eq i (Finset.mem_range.mp hi)]
            · simp [hti]
          · have hb0 : b = 0 := by
              apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
              by_cases htk : b.testBit k = true
              · exfalso; dsimp [b, b3] at htk; change (((bitsAll >>> 65536) >>> (1024 * (w' - 64))) &&& allBits 1024).testBit k = true at htk
                rw [allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Bool.and_eq_true] at htk
                have := ((hbits_tb _).mp htk.1).1; unfold splitSlot at this; omega
              · exact Bool.eq_false_iff.mpr htk
            rw [hb0]; unfold leafCubic64KRW; simp only [show Nat.beq 0 0 = true from rfl, ite_true, spanValW_zero]
            symm; apply Finset.sum_eq_zero; intro i _; simp [Nat.zero_testBit]) hb3_lt]
      rw [← Finset.sum_filter, show 1024 * 2 ^ 6 = 65536 by decide, show 1024 * 64 = 65536 by decide]
      have hbij : ((Finset.range 65536).filter (fun i => b3.testBit i = true)).image (fun i => 65536 + i) =
          (Finset.Ico 65536 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac) := by
        ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨hi, hti⟩, rfl⟩
          dsimp [b3] at hti; change (bitsAll >>> 65536).testBit i = true at hti
          rw [Nat.testBit_shiftRight] at hti
          have h1 := (hbits_tb (65536 + i)).mp hti
          exact ⟨⟨by omega, h1.1⟩, h1.2⟩
        · rintro ⟨⟨h1, h2⟩, hru⟩; refine ⟨s - 65536, ⟨by unfold splitSlot at h2; omega, ?_⟩, by omega⟩
          dsimp [b3]; change (bitsAll >>> 65536).testBit (s - 65536) = true
          rw [Nat.testBit_shiftRight, show 65536 + (s - 65536) = s by omega]
          exact (hbits_tb s).mpr ⟨h2, hru⟩
      rw [← hbij, Finset.sum_image (fun a _ b _ h => by omega)]; simp only [show (2 ^ 64 : ℕ) = 18446744073709551616 by decide]
    rw [spanValW_merge, spanValW_merge, hsp2a, hsp2b, hsp3]
    have hdisj1 : Disjoint ((Finset.Ico 16384 49152).filter (fun s => cutoff < (val6 0 s).minFac))
        ((Finset.Ico 49152 65536).filter (fun s => cutoff < (val6 0 s).minFac)) := by
      rw [Finset.disjoint_left]; intro s h1 h2; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hu1 : (Finset.Ico 16384 49152).filter (fun s => cutoff < (val6 0 s).minFac) ∪
        (Finset.Ico 49152 65536).filter (fun s => cutoff < (val6 0 s).minFac) =
        (Finset.Ico 16384 65536).filter (fun s => cutoff < (val6 0 s).minFac) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; constructor
      · rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> exact ⟨⟨by omega, by omega⟩, by assumption⟩
      · rintro ⟨⟨_, _⟩, _⟩; by_cases h49 : s < 49152 <;> [left; right] <;> exact ⟨⟨by omega, by omega⟩, by assumption⟩
    have hdisj2 : Disjoint ((Finset.Ico 16384 65536).filter (fun s => cutoff < (val6 0 s).minFac))
        ((Finset.Ico 65536 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac)) := by
      rw [Finset.disjoint_left]; intro s h1 h2; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hu2 : (Finset.Ico 16384 65536).filter (fun s => cutoff < (val6 0 s).minFac) ∪
        (Finset.Ico 65536 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac) =
        (Finset.Ico 16384 splitSlot).filter (fun s => cutoff < (val6 0 s).minFac) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; constructor
      · rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> exact ⟨⟨by omega, by unfold splitSlot at *; omega⟩, by assumption⟩
      · rintro ⟨⟨_, _⟩, _⟩; by_cases h65 : s < 65536 <;> [left; right] <;> exact ⟨⟨by omega, by omega⟩, by assumption⟩
    rw [← Finset.sum_union hdisj1, hu1, ← Finset.sum_union hdisj2, hu2]
    exact sum_ico_to_packW_grp (a := 16384) (b := splitSlot) (bOff := bOffTail) (nBins := 512 * nTilesTail)
      (G := G) (W := 64) (wLane := 1) (kOff := kOff) (m := m) (binFn := binHloStride rl)
      (tagFn := tagFn) (fun s hs hru => by simpa [pow_one] using htag_eq s hs hru)
      (fun s hs hru => ⟨htail_ge s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2, htail_lt s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2 hru⟩)


  have hcombine64 : ∀ (kOff m head64 tail64 : ℕ),
      head64 = packW 64 (512 * mm.nTilesLo) (fun t => packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 0 16384 mm.b0 G (binHloStride rl)) t (kOff + k))) →
      tail64 = packW 64 (512 * nTilesTail) (fun t => packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k))) →
      Nat.add head64 (Nat.shiftLeft tail64 (Nat.mul 64 (Nat.sub bOffTail mm.b0))) =
      packW 64 (512 * mm.nTilesLo) (fun t =>
        packW 1 m (fun k => liftGrp G (roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride rl)) t (kOff + k))) := by
    intro kOff m head64 tail64 hhead64 htail64
    rw [hhead64, htail64]
    set delta := bOffTail - mm.b0
    have htail_zero : ∀ t, 512 * mm.nTilesLo ≤ delta + t →
        packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) = 0 := fun t ht => by
      unfold packW; apply Finset.sum_eq_zero; intro k _
      have hz : liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k) = 0 := by
        unfold liftGrp; split_ifs with hc
        · unfold aBinCountRangeGrp; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s hs hprop
          have hslt := (Finset.mem_Ico.mp hs).2
          have hbu := (hbnds (val6 0 s) (Finset.mem_range.mpr (by unfold splitSlot at hslt; unfold val6 splitMax; omega)) hprop.1).2
          omega
        · rfl
      simp [hz]
    have htail_shift : (packW 64 (512 * nTilesTail) (fun t => packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k))) <<< (64 * delta)) =
        packW 64 (512 * mm.nTilesLo) (fun t => if delta ≤ t then packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k)) else 0) := by
      rw [Nat.shiftLeft_eq, packW, Finset.sum_mul]
      have hre : ∀ t, (packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) * (2 ^ 64) ^ t) * 2 ^ (64 * delta) =
          packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) * (2 ^ 64) ^ (delta + t) := fun t => by
        rw [Nat.mul_assoc]; congr 1
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      have hsum_re : (∑ t ∈ Finset.range (512 * nTilesTail),
          packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) * (2 ^ 64) ^ t * 2 ^ (64 * delta)) =
          ∑ t ∈ Finset.range (512 * nTilesTail),
            packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) * (2 ^ 64) ^ (delta + t) :=
        Finset.sum_congr rfl fun t _ => hre t
      rw [hsum_re]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (512 * nTilesTail)) (fun t => delta + t < 512 * mm.nTilesLo)]
      have hz_hi : (∑ t ∈ (Finset.range (512 * nTilesTail)).filter (fun t => ¬ delta + t < 512 * mm.nTilesLo),
          packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) t (kOff + k)) * (2 ^ 64) ^ (delta + t)) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have hge : 512 * mm.nTilesLo ≤ delta + t := by have := (Finset.mem_filter.mp ht).2; omega
          rw [htail_zero t hge, Nat.zero_mul]
      rw [hz_hi, Nat.add_zero]
      have hrhs_f : (∑ t ∈ Finset.range (512 * mm.nTilesLo),
            (if delta ≤ t then packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k)) else 0) * (2 ^ 64) ^ t) =
          ∑ t ∈ (Finset.range (512 * mm.nTilesLo)).filter (fun t => delta ≤ t ∧ t - delta < 512 * nTilesTail),
            packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k)) * (2 ^ 64) ^ t := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (512 * mm.nTilesLo)) (fun t => delta ≤ t ∧ t - delta < 512 * nTilesTail)]
        have hz2 : (∑ t ∈ (Finset.range (512 * mm.nTilesLo)).filter (fun t => ¬ (delta ≤ t ∧ t - delta < 512 * nTilesTail)),
            (if delta ≤ t then packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k)) else 0) * (2 ^ 64) ^ t) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hnot := (Finset.mem_filter.mp ht).2
            by_cases hd : delta ≤ t
            · rw [if_pos hd]
              have hge_nt : 512 * nTilesTail ≤ t - delta := by omega
              have hz : packW 1 m (fun k => liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k)) = 0 := by
                unfold packW; apply Finset.sum_eq_zero; intro k _
                have hc0 : liftGrp G (aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl)) (t - delta) (kOff + k) = 0 := by
                  unfold liftGrp; split_ifs with hc
                  · unfold aBinCountRangeGrp; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro s hs hprop
                    have hlt := htail_lt s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2 hprop.1; omega
                  · rfl
                simp [hc0]
              rw [hz, Nat.zero_mul]
            · rw [if_neg hd, Nat.zero_mul]
        rw [hz2, Nat.add_zero]; refine Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_filter.mp ht).2.1]
      conv_rhs => rw [packW]
      rw [hrhs_f]
      refine Finset.sum_bij (fun t _ => delta + t) ?_ ?_ ?_ ?_
      · intro t ht; obtain ⟨htr, hlt⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega, by rw [Nat.add_sub_cancel_left]; exact Finset.mem_range.mp htr⟩
      · intro _ _ _ _ h; omega
      · intro t ht; obtain ⟨htr, hd, hlt⟩ := Finset.mem_filter.mp ht
        exact ⟨t - delta, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by have := Finset.mem_range.mp htr; omega⟩, by omega⟩
      · intro t _; rw [Nat.add_sub_cancel_left]
    change packW 64 (512 * mm.nTilesLo) _ + (packW 64 (512 * nTilesTail) _ <<< (64 * delta)) = _
    rw [htail_shift, packW_add]
    unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
    have hsplit_ab : ∀ j, aBinCountRangeGrp 0 16384 mm.b0 G (binHloStride rl) t j +
        (if delta ≤ t then aBinCountRangeGrp 16384 splitSlot bOffTail G (binHloStride rl) (t - delta) j else 0) =
        roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride rl) t j := fun j => by
      have hrc_eq : roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride rl) t j =
          aBinCountRangeGrp 0 splitSlot mm.b0 G (binHloStride rl) t j := by
        unfold roughCountIn aBinCountRangeGrp
        have hinj : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
        conv_rhs => rw [← Finset.card_image_of_injective _ hinj]
        apply congrArg Finset.card
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico, Nat.zero_le, true_and]
        constructor
        · rintro ⟨hu, hru, hb, hm'⟩
          obtain ⟨s, rfl⟩ := rough_is_val6 hru
          exact ⟨s, ⟨splitSlot_lt_of_le_splitMax (Nat.lt_succ_iff.mp hu), hru, hb, hm'⟩, rfl⟩
        · rintro ⟨s, ⟨hslt, hru, hb, hm'⟩, rfl⟩
          exact ⟨by unfold splitSlot at hslt; unfold val6 splitMax; omega, hru, hb, hm'⟩
      rw [hrc_eq, aBinCountRangeGrp_add (sA := 0) (sB := 16384) (sC := splitSlot) (Nat.zero_le 16384) (by unfold splitSlot; decide)]
      by_cases hd : delta ≤ t
      · rw [if_pos hd]; apply congrArg (aBinCountRangeGrp 0 16384 mm.b0 G (binHloStride rl) t j + ·)
        unfold aBinCountRangeGrp; apply congrArg Finset.card; ext s
        have hbt : bOffTail + (t - delta) = mm.b0 + t := by dsimp [delta]; omega
        simp [hbt]
      · rw [if_neg hd, Nat.add_zero]; symm; rw [Nat.add_eq_left]
        unfold aBinCountRangeGrp; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs hprop
        have hge := htail_ge s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2
        dsimp [delta] at hd; omega
    dsimp only; by_cases hd : delta ≤ t
    · rw [if_pos hd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Nat.add_mul]; congr 1
        unfold liftGrp; split_ifs with hc
        · have := hsplit_ab (grpJOfK G (kOff + k)); rwa [if_pos hd] at this
        · simp
    · rw [if_neg hd, Nat.add_zero]
      refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
      unfold liftGrp; split_ifs with hc
      · have := hsplit_ab (grpJOfK G (kOff + k)); rwa [if_neg hd, Nat.add_zero] at this
      · simp
  set fFull := roughCountIn (Finset.range (splitMax + 1)) mm.b0 G (binHloStride rl)
  have hfFull_lt : ∀ t < 512 * mm.nTilesLo, ∀ k, liftGrp G fFull t k < 2 := fun t ht k => by
    unfold liftGrp; split_ifs with hc
    · exact lt_of_le_of_lt (hcnt_le1 t ht _ (grpKIdx_grpJOfK hG hc).2) (by decide)
    · decide
  by_cases hM64 : M ≤ 64
  · rw [if_pos (Nat.ble_eq.mpr hM64)]
    obtain ⟨ht0, htp, htlt⟩ := tagLo64_grp_spec hvd hM65536
    have htag_m : ∀ s, tagLo64 (mkGrpTab16 G) (val6 0 s % q) = ∑ k ∈ Finset.range M,
        if grpIsCanon G (0 + k) = true ∧ val6 0 s % q = grpRes G (grpJOfK G (0 + k)) then 2 ^ k else 0 := fun s => by
      by_cases hcp : (val6 0 s % q).Coprime q
      · obtain ⟨j0, hj0, heq⟩ := validDlog_surj hvd (Nat.mod_lt _ hq0) hcp
        have hk0 : grpKIdx G j0 < M := grpKIdx_lt hG hj0
        rw [← heq, htp j0 hj0, if_pos (by omega)]
        symm; rw [Finset.sum_eq_single (grpKIdx G j0)]
        · rw [Nat.zero_add, if_pos ⟨grpIsCanon_grpKIdx hG hj0, by rw [grpJOfK_grpKIdx hG hj0]⟩]
        · intro k _ hne; rw [Nat.zero_add, if_neg]; rintro ⟨hc, hres⟩
          exact hne (by rw [← (grpKIdx_grpJOfK hG hc).1, hinj_v _ (grpKIdx_grpJOfK hG hc).2 j0 hj0 hres.symm])
        · intro h; exact absurd (Finset.mem_range.mpr hk0) h
      · rw [ht0 _ (Nat.mod_lt _ hq0) hcp]; symm; apply Finset.sum_eq_zero; intro k _
        rw [Nat.zero_add, if_neg]; rintro ⟨hc, hres⟩; exact hcp (by rw [hres]; exact hcop_v _ (grpKIdx_grpJOfK hG hc).2)
    have hhead := hhead_eval (tagLo64 (mkGrpTab16 G)) 0 M (fun s _ _ => htag_m s)
    have htail := htail_eval (tagLo64 (mkGrpTab16 G)) 0 M hM64 (by omega) htlt (fun s _ _ => htag_m s)
    have hraw := hcombine64 0 M _ _ hhead htail
    simp_rw [Nat.zero_add] at hraw
    by_cases hM32 : 32 ≤ M
    · rw [if_pos (Nat.ble_eq.mpr hM32)]
      set fPad := fun t k => if k < M then liftGrp G fFull t k else 0
      have hpad : packW 64 (512 * mm.nTilesLo) (fun t => packW 1 M (liftGrp G fFull t)) =
          packW 64 (512 * mm.nTilesLo) (fun t => packW 1 64 (fPad t)) := by
        unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
        dsimp only; conv_rhs => rw [show (64 : ℕ) = M + (64 - M) by omega, Finset.sum_range_add]
        have hz : (∑ k ∈ Finset.range (64 - M), fPad t (M + k) * (2 ^ 1) ^ (M + k)) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [fPad]
        rw [hz, Nat.add_zero]; refine Finset.sum_congr rfl fun k hk => by simp [fPad, show k < M from Finset.mem_range.mp hk]
      have hfPad_lt : ∀ t < 512 * mm.nTilesLo, ∀ k < 64, fPad t k < 2 := fun t ht k _ => by
        dsimp [fPad]; split_ifs; exact hfFull_lt t ht k; decide
      have hW_nm : Nat.mul 64 M = W := rfl
      rw [hW_nm]
      refine (congrArg (expFastRange W (mkSpreadList 1 32 15 15) (mkSpreadList 2048 W 9 9) mm.nTilesLo 12) (hraw.trans hpad)).trans ?_
      rw [expFastRange_eq (S := W) (by dsimp [W]; omega) 12 mm.nTilesLo fPad hnTilesLo hfPad_lt]
      rw [packW, packW]; refine Finset.sum_congr rfl fun t _ => congrArg (· * (2 ^ W) ^ t) ?_
      rw [packW, packW]; conv_lhs => rw [show (64 : ℕ) = M + (64 - M) by omega, Finset.sum_range_add]
      have hz : (∑ k ∈ Finset.range (64 - M), fPad t (M + k) * (2 ^ 32) ^ (M + k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [fPad]
      rw [hz, Nat.add_zero]; refine Finset.sum_congr rfl fun k hk => by simp [fPad, show k < M from Finset.mem_range.mp hk]
    · rw [if_neg (by rw [Nat.ble_eq]; omega)]
      have hexp := expandOne64Range32_eq (phi := M) (d_phi := mm.d_M) hM2 hM64 hdM 12 mm.nTilesLo
        (liftGrp G fFull) hnTilesLo (fun t ht k _ => hfFull_lt t ht k)
      rw [← hraw] at hexp; exact hexp
  · rw [if_neg (by rw [Nat.ble_eq]; omega)]
    have hM64' : 64 ≤ M := by omega
    obtain ⟨ht0a, htpa, htlta⟩ := tagLo64_grp_spec hvd hM65536
    obtain ⟨ht0b, htpb, htltb⟩ := tagHi64_grp_spec hvd hM65536 hk128'
    have htw2 : ∀ (ctx : Cubic64KCtx) (tv0 tv1 L d w bits : ℕ),
        treeWList 64 2 (leafCubic64KRW2 ctx mantissaPacked tv0 tv1) L d w bits =
          [treeW 64 (leafCubic64KRW ctx mantissaPacked tv0) L d w bits,
           treeW 64 (leafCubic64KRW ctx mantissaPacked tv1) L d w bits] := fun ctx tv0 tv1 L d w bits => by
      have h1 := treeWList_eq (α := ℕ) 64 [tv0, tv1] (fun tv w' b' => leafCubic64KRW ctx mantissaPacked tv w' b') L d w bits
      have hfn : (fun w' b' => [tv0, tv1].map fun tv => leafCubic64KRW ctx mantissaPacked tv w' b') =
          leafCubic64KRW2 ctx mantissaPacked tv0 tv1 := by
        funext w' b'; exact (leafCubic64KRW2_eq ctx mantissaPacked tv0 tv1 w' b').symm
      rw [hfn] at h1; simpa using h1
    simp only [htw2, mergeSpanWList_eq, List.zipWith_cons_cons, List.zipWith_nil_left, List.getD_cons_zero, List.getD_cons_succ]
    set m1 := min (M - 64) 64
    have hm1_64 : m1 ≤ 64 := Nat.min_le_right _ _
    have hm1_M : 64 + m1 ≤ M := by dsimp [m1]; omega
    have htag0 : ∀ s, tagLo64 (mkGrpTab16 G) (val6 0 s % q) = ∑ k ∈ Finset.range 64,
        if grpIsCanon G (0 + k) = true ∧ val6 0 s % q = grpRes G (grpJOfK G (0 + k)) then 2 ^ k else 0 := fun s => by
      by_cases hcp : (val6 0 s % q).Coprime q
      · obtain ⟨j0, hj0, heq⟩ := validDlog_surj hvd (Nat.mod_lt _ hq0) hcp
        rw [← heq, htpa j0 hj0]
        by_cases hk64 : grpKIdx G j0 < 64
        · rw [if_pos hk64]; symm; rw [Finset.sum_eq_single (grpKIdx G j0)]
          · rw [Nat.zero_add, if_pos ⟨grpIsCanon_grpKIdx hG hj0, by rw [grpJOfK_grpKIdx hG hj0]⟩]
          · intro k _ hne; rw [Nat.zero_add, if_neg]; rintro ⟨hc, hres⟩
            exact hne (by rw [← (grpKIdx_grpJOfK hG hc).1, hinj_v _ (grpKIdx_grpJOfK hG hc).2 j0 hj0 hres.symm])
          · intro h; exact absurd (Finset.mem_range.mpr hk64) h
        · rw [if_neg hk64]; symm; apply Finset.sum_eq_zero; intro k hk
          rw [Nat.zero_add, if_neg]; rintro ⟨hc, hres⟩
          have he : grpKIdx G j0 = k := by rw [← (grpKIdx_grpJOfK hG hc).1, hinj_v _ (grpKIdx_grpJOfK hG hc).2 j0 hj0 hres.symm]
          have := Finset.mem_range.mp hk; omega
      · rw [ht0a _ (Nat.mod_lt _ hq0) hcp]; symm; apply Finset.sum_eq_zero; intro k _
        rw [Nat.zero_add, if_neg]; rintro ⟨hc, hres⟩; exact hcp (by rw [hres]; exact hcop_v _ (grpKIdx_grpJOfK hG hc).2)
    have htag1 : ∀ s, tagHi64 (mkGrpTab16 G) (val6 0 s % q) = ∑ k ∈ Finset.range m1,
        if grpIsCanon G (64 + k) = true ∧ val6 0 s % q = grpRes G (grpJOfK G (64 + k)) then 2 ^ k else 0 := fun s => by
      by_cases hcp : (val6 0 s % q).Coprime q
      · obtain ⟨j0, hj0, heq⟩ := validDlog_surj hvd (Nat.mod_lt _ hq0) hcp
        have hk0_lt : grpKIdx G j0 < M := grpKIdx_lt hG hj0
        have hk0_128 : grpKIdx G j0 < 128 := hk128' j0 hj0
        rw [← heq, htpb j0 hj0]
        by_cases hk64 : 64 ≤ grpKIdx G j0
        · rw [if_pos hk64]; symm; rw [Finset.sum_eq_single (grpKIdx G j0 - 64)]
          · rw [if_pos ⟨by rw [show 64 + (grpKIdx G j0 - 64) = grpKIdx G j0 by omega]; exact grpIsCanon_grpKIdx hG hj0,
              by rw [show 64 + (grpKIdx G j0 - 64) = grpKIdx G j0 by omega, grpJOfK_grpKIdx hG hj0]⟩]
          · intro k _ hne; rw [if_neg]; rintro ⟨hc, hres⟩
            have he : grpKIdx G j0 = 64 + k := by rw [← (grpKIdx_grpJOfK hG hc).1, hinj_v _ (grpKIdx_grpJOfK hG hc).2 j0 hj0 hres.symm]
            omega
          · intro h; exact absurd (Finset.mem_range.mpr (by dsimp [m1]; omega)) h
        · rw [if_neg hk64]; symm; apply Finset.sum_eq_zero; intro k _
          rw [if_neg]; rintro ⟨hc, hres⟩
          have he : grpKIdx G j0 = 64 + k := by rw [← (grpKIdx_grpJOfK hG hc).1, hinj_v _ (grpKIdx_grpJOfK hG hc).2 j0 hj0 hres.symm]
          omega
      · rw [ht0b _ (Nat.mod_lt _ hq0) hcp]; symm; apply Finset.sum_eq_zero; intro k _
        rw [if_neg]; rintro ⟨hc, hres⟩; exact hcp (by rw [hres]; exact hcop_v _ (grpKIdx_grpJOfK hG hc).2)
    have hraw0 := hcombine64 0 64 _ _ (hhead_eval (tagLo64 (mkGrpTab16 G)) 0 64 (fun s _ _ => htag0 s))
      (htail_eval (tagLo64 (mkGrpTab16 G)) 0 64 le_rfl (by omega) htlta (fun s _ _ => htag0 s))
    have hraw1 := hcombine64 64 m1 _ _ (hhead_eval (tagHi64 (mkGrpTab16 G)) 64 m1 (fun s _ _ => htag1 s))
      (htail_eval (tagHi64 (mkGrpTab16 G)) 64 m1 hm1_64 hm1_M htltb (fun s _ _ => htag1 s))
    set f0 := fun t k => liftGrp G fFull t k
    set f1 := fun t k => if k < m1 then liftGrp G fFull t (64 + k) else 0
    simp_rw [Nat.zero_add] at hraw0
    have hraw1_pad : packW 64 (512 * mm.nTilesLo) (fun t => packW 1 m1 (fun k => liftGrp G fFull t (64 + k))) =
        packW 64 (512 * mm.nTilesLo) (fun t => packW 1 64 (f1 t)) := by
      unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
      dsimp only; conv_rhs => rw [show (64 : ℕ) = m1 + (64 - m1) by omega, Finset.sum_range_add]
      have hz : (∑ k ∈ Finset.range (64 - m1), f1 t (m1 + k) * (2 ^ 1) ^ (m1 + k)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [f1]
      rw [hz, Nat.add_zero]; refine Finset.sum_congr rfl fun k hk => by simp [f1, Finset.mem_range.mp hk]
    have hraw1' := hraw1.trans hraw1_pad
    have hf0_lt : ∀ t < 512 * mm.nTilesLo, ∀ k < 64, f0 t k < 2 := fun t ht k _ => hfFull_lt t ht k
    have hf1_lt : ∀ t < 512 * mm.nTilesLo, ∀ k < 64, f1 t k < 2 := fun t ht k _ => by
      dsimp [f1]; split_ifs; exact hfFull_lt t ht (64 + k); decide
    have hW_nm : Nat.mul 64 M = W := rfl
    have h256 : 256 * (2 * mm.nTilesLo) = 512 * mm.nTilesLo := by ring
    have h2n_le : 2 * mm.nTilesLo ≤ 2 ^ 13 := by omega
    rw [hW_nm]
    refine (congrArg₂ (expFastRange128 W (mkSpreadList 64 128 8 8) (mkSpreadList 1 32 15 15) (mkSpreadList 4096 W 8 8) (2 * mm.nTilesLo) 13)
      (hraw0.trans (by rw [← h256])) (hraw1'.trans (by rw [← h256]))).trans ?_
    rw [expFastRange128_eq (S := W) (by dsimp [W]; omega) 13 (2 * mm.nTilesLo) f0 f1 h2n_le (by rw [h256]; exact hf0_lt) (by rw [h256]; exact hf1_lt), h256]
    rw [packW, packW]; refine Finset.sum_congr rfl fun t _ => congrArg (· * (2 ^ W) ^ t) ?_
    rw [packW, packW]
    have hM_split : grpM G = (64 + m1) + (M - (64 + m1)) := by omega
    have h128_split : (128 : ℕ) = (64 + m1) + (64 - m1) := by omega
    conv_lhs => rw [h128_split, Finset.sum_range_add]
    conv_rhs => rw [hM_split, Finset.sum_range_add]
    have hz_lhs : (∑ k ∈ Finset.range (64 - m1),
        (if 64 + m1 + k < 64 then f0 t (64 + m1 + k) else f1 t (64 + m1 + k - 64)) * (2 ^ 32) ^ (64 + m1 + k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [f1, show ¬ (64 + m1 + k < 64) by omega, show ¬ (64 + m1 + k - 64 < m1) by omega]
    have hz_rhs : (∑ k ∈ Finset.range (M - (64 + m1)),
        liftGrp G fFull t (64 + m1 + k) * (2 ^ 32) ^ (64 + m1 + k)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk' := Finset.mem_range.mp hk
        have hge128 : 128 ≤ 64 + m1 + k := by dsimp [m1] at hk' ⊢; omega
        unfold liftGrp; rw [grpIsCanon_false_of_ge128 hG hk128' hge128]; simp
    rw [hz_lhs, hz_rhs, Nat.add_zero, Nat.add_zero]
    refine Finset.sum_congr rfl fun k hk => congrArg (· * (2 ^ 32) ^ k) ?_
    have hk' := Finset.mem_range.mp hk
    by_cases h64 : k < 64
    · simp [h64, f0]
    · simp [h64, f1, show k - 64 < m1 by omega, show 64 + (k - 64) = k by omega]


private theorem foldl_add_shift {α : Type*} (f : α → ℕ) : ∀ (l : List α) (a : ℕ),
    l.foldl (fun s p => s + f p) a = a + l.foldl (fun s p => s + f p) 0
  | [], a => by simp
  | x :: xs, a => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (a + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

theorem remapCompactGo_wBin_eq {G : GrpDesc} {qEff dLane kMain wBin N : ℕ}
    (hG : GrpOK G) (hd : 0 < dLane) (hk0 : 0 < kMain) (hdk : dLane * kMain ≤ 2 * qEff)
    (hN : N ≤ 512) (hwBin_d : dLane * (2 * qEff) ≤ wBin) (h8w : 8 * grpM G ≤ wBin)
    {cnt : ℕ → ℕ → ℕ} (hcnt : ∀ k < N, ∀ r < 2 * qEff, cnt k r < 2 ^ dLane) :
    let M := grpM G
    let Btree := packW wBin N (fun k => packW dLane (2 * qEff) (fun slot => cnt k (rcmInv dLane kMain slot)))
    ∀ (dlog : List (ℕ × ℕ)) (accFn : ℕ → ℕ → ℕ),
      (∀ p ∈ dlog, p.1 < 2 * qEff ∧ p.2 < G.phi) →
      (∀ k < N, ∀ j < M, accFn k j + (dlog.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0 < 2 ^ 8) →
      remapCompactGo (repK 9 (2 ^ dLane - 1) wBin)
        (dlog.map fun p => (rcmBitPos dLane kMain p.1, 8 * grpKIdx G p.2))
        Btree (packW wBin N (fun k => packW 8 M (accFn k))) =
        packW wBin N (fun k => packW 8 M (fun j =>
          accFn k j + (dlog.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0)) := by
  have hq : 0 < qEff := by
    by_contra h0; have h0' : qEff = 0 := by omega
    subst h0'; simp at hdk; have := Nat.mul_pos hd hk0; omega
  intro M Btree dlog
  induction dlog with
  | nil => intro accFn _ _; simp [remapCompactGo]
  | cons p rest ih =>
    rcases p with ⟨r, j0⟩
    intro accFn hp hlt
    have hr : r < 2 * qEff := (hp (r, j0) List.mem_cons_self).1
    have hj0_phi : j0 < G.phi := (hp (r, j0) List.mem_cons_self).2
    have hk0_M : grpKIdx G j0 < M := grpKIdx_lt hG hj0_phi
    have hslot_lt : rcmSlotOf dLane kMain r < 2 * qEff := rcmSlotOf_lt hd hdk hr
    have hB_lt : ∀ k < N, packW dLane (2 * qEff) (fun slot => cnt k (rcmInv dLane kMain slot)) < 2 ^ wBin := fun k hk =>
      (packW_lt (fun slot hs => hcnt k hk _ (rcmInv_lt hk0 hdk hs))).trans_le (Nat.pow_le_pow_right (by decide) hwBin_d)
    have hch : Nat.land (Nat.shiftRight Btree (rcmBitPos dLane kMain r)) (repK 9 (2 ^ dLane - 1) wBin) =
        packW wBin N (fun k => cnt k r) := by
      have hpos_le : rcmBitPos dLane kMain r + dLane ≤ wBin := by
        unfold rcmBitPos
        have h1 : dLane * (rcmSlotOf dLane kMain r + 1) ≤ dLane * (2 * qEff) := Nat.mul_le_mul_left dLane (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1; omega
      change ((Btree >>> rcmBitPos dLane kMain r) &&& repK 9 (2 ^ dLane - 1) wBin) = _
      rw [packW_shiftRight_and_repK_eq (by omega) hpos_le (by omega) hB_lt]
      unfold packW; refine Finset.sum_congr rfl fun k hk => ?_
      congr 1; unfold rcmBitPos
      have hg := packW_get (w := dLane) (L := 2 * qEff) hslot_lt
        (fun slot hs => hcnt k (Finset.mem_range.mp hk) _ (rcmInv_lt hk0 hdk hs))
      dsimp only; change (packW dLane (2 * qEff) fun slot => cnt k (rcmInv dLane kMain slot)) >>> (dLane * rcmSlotOf dLane kMain r) &&& 2 ^ dLane - 1 = _
      rw [hg, rcmInv_rcmSlotOf hd hk0]
    have hsh : Nat.shiftLeft (packW wBin N (fun k => cnt k r)) (8 * grpKIdx G j0) =
        packW wBin N (fun k => packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0)) := by
      change (packW wBin N (fun k => cnt k r) <<< (8 * grpKIdx G j0)) = _
      rw [Nat.shiftLeft_eq]; unfold packW; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsingle : (∑ j ∈ Finset.range M, (if j = grpKIdx G j0 then cnt k r else 0) * (2 ^ 8) ^ j) =
          cnt k r * (2 ^ 8) ^ (grpKIdx G j0) := by
        rw [Finset.sum_eq_single (grpKIdx G j0)]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk0_M) h
      dsimp only; rw [hsingle, ← pow_mul, Nat.mul_right_comm, pow_mul]
    simp only [List.map_cons, remapCompactGo, forceNat_eq]
    rw [hch, hsh]
    change remapCompactGo (repK 9 (2 ^ dLane - 1) wBin)
      (rest.map fun p => (rcmBitPos dLane kMain p.1, 8 * grpKIdx G p.2)) Btree
      (packW wBin N (fun k => packW 8 M (accFn k)) +
       packW wBin N (fun k => packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0))) = _
    rw [packW_add]
    have hinner : packW wBin N (fun k => packW 8 M (accFn k) +
        packW 8 M (fun j => if j = grpKIdx G j0 then cnt k r else 0)) =
        packW wBin N (fun k => packW 8 M (fun j => accFn k j + if j = grpKIdx G j0 then cnt k r else 0)) := by
      unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) (packW_add _ _ _ _)
    rw [hinner]
    have hlt' : ∀ k < N, ∀ j < M,
        (accFn k j + if j = grpKIdx G j0 then cnt k r else 0) +
          (rest.filter (fun p => grpKIdx G p.2 == j)).foldl (fun s p => s + cnt k p.1) 0 < 2 ^ 8 := fun k hk j hj => by
      have h0 := hlt k hk j hj
      by_cases hjeq : j = grpKIdx G j0
      · subst hjeq; simp only [ite_true, List.filter_cons, beq_self_eq_true, List.foldl_cons, Nat.zero_add] at h0 ⊢
        rw [foldl_add_shift] at h0; omega
      · have hbf : (grpKIdx G j0 == j) = false := beq_false_of_ne (Ne.symm hjeq)
        simp only [hjeq, ite_false, Nat.add_zero, List.filter_cons, hbf] at h0 ⊢; exact h0
    rw [ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hlt']
    unfold packW; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
    by_cases hjeq : j = grpKIdx G j0
    · subst hjeq; simp only [ite_true, List.filter_cons, beq_self_eq_true, List.foldl_cons, Nat.zero_add]
      rw [Nat.add_assoc]; congr 1
      exact (foldl_add_shift (fun p : ℕ × ℕ => cnt k p.1) _ (cnt k r)).symm
    · have hbf : (grpKIdx G j0 == j) = false := beq_false_of_ne (Ne.symm hjeq)
      simp [hjeq, hbf]

def validDlogEff (G : GrpDesc) (qEff : ℕ) (dlogP : List (ℕ × ℕ)) : Bool :=
  Nat.beq (Nat.mod (Nat.mul 6 qEff) G.q) 0 &&
  Nat.blt 0 qEff &&
  Nat.ble dlogP.length (Nat.mul 2 qEff) &&
  dlogP.all (fun p => Nat.blt p.1 (Nat.mul 2 qEff) && Nat.blt p.2 G.phi &&
    Nat.beq (Nat.mod (val6 0 p.1) G.q) (grpRes G p.2) &&
    Nat.beq (Nat.gcd (val6 0 p.1) G.q) 1) &&
  natEvery (fun r =>
    if Nat.beq (Nat.gcd (val6 0 r) G.q) 1 then
      Nat.beq (dlogP.countP (fun p => Nat.beq p.1 r)) 1
    else true) (Nat.mul 2 qEff) 0

theorem val6_mod_qEff {q qEff s : ℕ}
    (hdiv : (6 * qEff) % q = 0) (hqEff : 0 < qEff) :
    val6 0 s % q = val6 0 (s % (2 * qEff)) % q := by
  have hP0 : 0 < 2 * qEff := by omega
  have hdm := Nat.div_add_mod s (2 * qEff)
  have hpar : s % 2 = (s % (2 * qEff)) % 2 := by
    conv_lhs => rw [← hdm]
    rw [show 2 * qEff * (s / (2 * qEff)) = 2 * (qEff * (s / (2 * qEff))) by ring, Nat.mul_add_mod]
  rw [show val6 0 s = 3 * s + 1 + s % 2 by unfold val6; omega,
      show val6 0 (s % (2 * qEff)) = 3 * (s % (2 * qEff)) + 1 + (s % (2 * qEff)) % 2 by unfold val6; omega, hpar]
  set qd := s / (2 * qEff); set rm := s % (2 * qEff)
  have hs : s = 2 * qEff * qd + rm := hdm.symm
  rw [hs]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
  rw [show 3 * (2 * qEff * qd + rm) + 1 + rm % 2 = (3 * rm + 1 + rm % 2) + (6 * qEff) * qd by ring,
      hk, show q * k * qd = q * (k * qd) by ring, Nat.add_mul_mod_self_left]

private theorem list_count_map_fst (l : List (ℕ × ℕ)) (r : ℕ) :
    (l.map Prod.fst).count r = l.countP (fun q => Nat.beq q.1 r) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, ih]
    by_cases h : a.1 = r <;> simp [h]

theorem dlogEff_foldl_eq_binRoughCountRange {G : GrpDesc} {qEff R bStart sMin sCap s0 s1 t : ℕ}
    {dlog dlogP : List (ℕ × ℕ)} (hv : validDlog G dlog = true) (hve : validDlogEff G qEff dlogP = true)
    (hs0 : sMin ≤ s0) (hs01 : s0 ≤ s1) (hs1 : s1 ≤ sCap)
    (hIco : ∀ m ∈ Finset.Ico sMin sCap, cutoff < (val6 0 m).minFac → (logBin R (val6 0 m) = bStart + t ↔ m ∈ Finset.Ico s0 s1))
    {k : ℕ} (hk : k < grpM G) :
    (dlogP.filter (fun p => grpKIdx G p.2 == k)).foldl (fun acc p => acc + binSlotModCount s0 s1 qEff p.1) 0 =
      liftGrp G (binRoughCountRange sMin sCap R bStart G) t k := by
  obtain ⟨hG, _, _, _, hinj, hcop, _⟩ := validDlog_facts hv
  unfold validDlogEff at hve
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hve
  obtain ⟨⟨⟨⟨hdiv, hqEff⟩, _⟩, hall⟩, huniq⟩ := hve
  have hP0 : 0 < 2 * qEff := by omega
  rw [foldl_add_eq_sum_map, Nat.zero_add]
  have hmem : ∀ p ∈ dlogP, p.1 < 2 * qEff ∧ p.2 < G.phi ∧ val6 0 p.1 % G.q = grpRes G p.2 ∧ Nat.Coprime (val6 0 p.1) G.q := fun p hp => by
    have h := hall p hp; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hcount1 : ∀ r < 2 * qEff, Nat.Coprime (val6 0 r) G.q → dlogP.countP (fun p => Nat.beq p.1 r) = 1 := fun r hr hcp => by
    have h := natEvery_cover _ (2 * qEff) 0 huniq r (Nat.zero_le _) (by omega)
    dsimp only at h; have h1 : Nat.gcd (val6 0 r) G.q = 1 := hcp
    rw [if_pos h1] at h; exact Nat.eq_of_beq_eq_true h
  have hnodup_r : (dlogP.map Prod.fst).Nodup := by
    rw [List.nodup_iff_count_le_one]; intro r
    by_cases hmem_r : r ∈ dlogP.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem_r
      have h1 := hcount1 p.1 (hmem p hp).1 (hmem p hp).2.2.2
      rw [list_count_map_fst, h1]
    · rw [List.count_eq_zero.mpr hmem_r]; exact Nat.zero_le 1
  have hnodup_f : ((dlogP.filter (fun p => grpKIdx G p.2 == k)).map Prod.fst).Nodup :=
    hnodup_r.sublist ((List.filter_sublist).map Prod.fst)
  have hsum_eq : ((dlogP.filter (fun p => grpKIdx G p.2 == k)).map (fun p => binSlotModCount s0 s1 qEff p.1)).sum =
      ∑ r ∈ ((dlogP.filter (fun p => grpKIdx G p.2 == k)).map Prod.fst).toFinset, binSlotModCount s0 s1 qEff r := by
    rw [show (fun p : ℕ × ℕ => binSlotModCount s0 s1 qEff p.1) = binSlotModCount s0 s1 qEff ∘ Prod.fst from rfl,
      ← List.map_map, ← List.sum_toFinset _ hnodup_f]
  rw [hsum_eq]; unfold binSlotModCount; rw [← Finset.card_biUnion]
  · unfold liftGrp
    by_cases hc : grpIsCanon G k = true
    · rw [if_pos hc]; unfold binRoughCountRange; congr 1
      set j := grpJOfK G k
      have hj : j < G.phi := (grpKIdx_grpJOfK hG hc).2
      have hkj : grpKIdx G j = k := (grpKIdx_grpJOfK hG hc).1
      ext m; simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq, Finset.mem_filter]
      constructor
      · rintro ⟨r, ⟨p, ⟨hp, hpk⟩, rfl⟩, hmI, hru, hmr⟩
        have hm_all : m ∈ Finset.Ico sMin sCap := Finset.mem_Ico.mpr ⟨le_trans hs0 (Finset.mem_Ico.mp hmI).1, lt_of_lt_of_le (Finset.mem_Ico.mp hmI).2 hs1⟩
        refine ⟨hm_all, hru, (hIco m hm_all hru).mpr hmI, ?_⟩
        rw [val6_mod_qEff hdiv hqEff, hmr, (hmem p hp).2.2.1]
        have hpj : p.2 = j := by
          have : grpKIdx G p.2 = grpKIdx G j := by rw [hpk, hkj]
          rw [← grpJOfK_grpKIdx hG (hmem p hp).2.1, ← grpJOfK_grpKIdx hG hj, this]
        rw [hpj]
      · rintro ⟨hm_all, hru, hlog, hmod⟩
        have hmI : m ∈ Finset.Ico s0 s1 := (hIco m hm_all hru).mp hlog
        set r := m % (2 * qEff)
        have hr_lt : r < 2 * qEff := Nat.mod_lt m hP0
        have hr_mod : val6 0 r % G.q = grpRes G j := by rw [← val6_mod_qEff hdiv hqEff, hmod]
        have hr_cop : Nat.Coprime (val6 0 r) G.q := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr_mod]
          exact (hcop j hj).gcd_eq_one
        have hc1 := hcount1 r hr_lt hr_cop
        have hex : ∃ p ∈ dlogP, p.1 = r := by
          by_contra hne; push Not at hne
          have hz : dlogP.countP (fun p => Nat.beq p.1 r) = 0 := List.countP_eq_zero.mpr (fun p hp => by
            cases hb : Nat.beq p.1 r with | false => simp | true => exact absurd (Nat.eq_of_beq_eq_true hb) (hne p hp))
          omega
        obtain ⟨p, hp, hp1r⟩ := hex
        have hpj : p.2 = j := hinj p.2 (hmem p hp).2.1 j hj (by rw [← (hmem p hp).2.2.1, hp1r, hr_mod])
        exact ⟨p.1, ⟨p, ⟨hp, by rw [hpj, hkj]⟩, rfl⟩, hmI, hru, hp1r.symm⟩
    · rw [if_neg hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm; obtain ⟨r, hr, _⟩ := Finset.mem_biUnion.mp hm
      rw [List.mem_toFinset, List.mem_map] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      have hkeq : grpKIdx G p.2 = k := by simpa using hp2
      exact absurd (hkeq ▸ grpIsCanon_grpKIdx hG (hmem p hp1).2.1) hc
  · intro r1 _ r2 _ hne; show Disjoint _ _
    rw [Finset.disjoint_left]; intro m h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

structure RcmFastCtx where
  G : GrpDesc
  qEff : ℕ
  rl : ℕ
  dLane : ℕ
  kMain : ℕ
  remCnt : ℕ
  nRep : ℕ
  d_M : ℕ
  sMin : ℕ
  sCap : ℕ
  wBin : ℕ
  sp1 : ℕ
  sp2 : ℕ
  M_L : ℕ
  M_H : ℕ
  stepL : ℕ
  stepH : ℕ
  pad256 : ℕ
  mask64 : ℕ
  ones320 : ℕ
  comb : ℕ
  comb1 : ℕ
  modP : ℕ
  maskLaneRaw : ℕ
  dlogBits : List (ℕ × ℕ)
  tParams : List (ℕ × ℕ × ℕ)
  binSpread : List (ℕ × ℕ × ℕ)
  laneSpread : List (ℕ × ℕ × ℕ)

noncomputable def mkRcmFastCtx (G : GrpDesc) (rl d_M sMin sCap : ℕ) (rp : RcmFastParams) : RcmFastCtx :=
  let M := grpM G; let P := Nat.mul 2 rp.qEff
  let wBin := Nat.max (Nat.mul rp.dLane P) (Nat.mul 8 M)
  let S := Nat.mul 32 M; let sp := stepPair rl
  let t := mkTile320 sp.1 sp.2
  { G, qEff := rp.qEff, rl, dLane := rp.dLane, kMain := rp.kMain, remCnt := rp.remCnt, nRep := rp.nRep,
    d_M, sMin, sCap, wBin, sp1 := sp.1, sp2 := sp.2,
    M_L := t.1, M_H := t.2.1, stepL := t.2.2.1, stepH := t.2.2.2,
    pad256 := repK 9 (allBits 256) 320, mask64 := repK 9 (allBits 64) 320, ones320 := repK 9 1 320,
    comb := repK rp.nRep (packW rp.dLane rp.kMain (fun _ => 1)) P,
    comb1 := repK rp.nRep 1 P, modP := Nat.sub (Nat.shiftLeft 1 P) 1,
    maskLaneRaw := repK 9 (Nat.sub (Nat.shiftLeft 1 rp.dLane) 1) wBin,
    dlogBits := rp.dlogP.map fun p => (rcmBitPos rp.dLane rp.kMain p.1, Nat.mul 8 (grpKIdx G p.2)),
    tParams := mkTreeParams wBin 9,
    binSpread := mkSpreadList wBin S 9 9,
    laneSpread := mkLaneSpread 8 9 S M d_M }

noncomputable def forceRcmFastCtx {α : Sort*} (c : RcmFastCtx) (k : RcmFastCtx → α) : α :=
  match c with
  | ⟨G, qEff, rl, dLane, kMain, remCnt, nRep, d_M, sMin, sCap, wBin, sp1, sp2, M_L, M_H, stepL, stepH,
     pad256, mask64, ones320, comb, comb1, modP, maskLaneRaw, dlogBits, tParams, binSpread, laneSpread⟩ =>
    forceNat wBin fun fw => forceNat sp1 fun fs1 => forceNat sp2 fun fs2 =>
    forceNat M_L fun f1 => forceNat M_H fun f2 => forceNat stepL fun f3 => forceNat stepH fun f4 =>
    forceNat pad256 fun f5 => forceNat mask64 fun f6 => forceNat ones320 fun f7 =>
    forceNat comb fun f8 => forceNat comb1 fun f9 => forceNat modP fun f10 =>
    forceNat maskLaneRaw fun f11 => forceList2 dlogBits fun l0 =>
    forceList3P tParams fun lt => forceList3P binSpread fun l1 => forceList3P laneSpread fun l2 =>
      k ⟨G, qEff, rl, dLane, kMain, remCnt, nRep, d_M, sMin, sCap, fw, fs1, fs2, f1, f2, f3, f4,
         f5, f6, f7, f8, f9, f10, f11, l0, lt, l1, l2⟩

theorem forceRcmFastCtx_eq {α : Sort*} (c : RcmFastCtx) (k : RcmFastCtx → α) : forceRcmFastCtx c k = k c := by
  cases c; unfold forceRcmFastCtx; simp only [forceNat_eq, forceList2_eq, forceList3P_eq]

noncomputable def buildTileFast (ctx : RcmFastCtx) (sBase sLim rSlice ePrev cL cH : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let P := Nat.mul 2 ctx.qEff
  let wPass := Nat.mul ctx.dLane ctx.kMain
  match evalTile320 ctx.M_L ctx.M_H ctx.pad256 ctx.mask64 ctx.ones320 cL cH with
  | none => none
  | some B =>
    forceNat (Nat.shiftRight B (Nat.mul 320 511)) fun eEnd =>
    forceNat (Nat.max ctx.sMin (minRaw (slotOfRaw ePrev) ctx.sCap)) fun sStart =>
    forceNat (Nat.max ctx.sMin (minRaw (slotOfRaw eEnd) ctx.sCap)) fun sEnd =>
    if Nat.ble sBase sStart && Nat.ble sStart sEnd && Nat.ble sEnd sLim then
      forceNat (Nat.land (Nat.shiftRight rSlice (Nat.sub sStart sBase)) (allBitsRaw (Nat.sub sEnd sStart))) fun bits =>
      if Nat.beq bits 0 then
        forceNat (mulLo128 cL ctx.stepL) fun cL' =>
        forceNat (mulHi128 cH ctx.stepH) fun cH' =>
          some (0, eEnd, cL', cH')
      else
        forceNat (fTreeFast P ctx.dLane ctx.remCnt wPass ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap ctx.tParams B sStart bits) fun Btree =>
        forceNat (remapCompactGo ctx.maskLaneRaw ctx.dlogBits Btree 0) fun B8 =>
        forceNat (spreadList ctx.binSpread B8) fun B8S =>
        forceNat (spreadLanePre ctx.laneSpread B8S) fun B16 =>
        forceNat (mulLo128 cL ctx.stepL) fun cL' =>
        forceNat (mulHi128 cH ctx.stepH) fun cH' =>
          some (B16, eEnd, cL', cH')
    else none

noncomputable def buildRangeFast (ctx : RcmFastCtx) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _, ePrev, cL, cH => some (0, ePrev, cL, cH)
  | 1, _, _, sBase, sLim, rSlice, ePrev, cL, cH => buildTileFast ctx sBase sLim rSlice ePrev cL cH
  | n + 2, fuel, bStart, sBase, sLim, rSlice, ePrev, cL, cH =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let m := Nat.div (n + 2) 2; let r := Nat.sub (n + 2) m
      let S := Nat.mul 32 (grpM ctx.G)
      let bMid := Nat.add bStart (Nat.mul 512 m)
      let pMid := powLHFast ctx.sp1 ctx.sp2 bMid
      forceNat (minRaw sLim (Nat.max ctx.sMin (minRaw (slotOfRaw (Nat.add (Nat.shiftRight pMid.2 128) 2)) ctx.sCap))) fun sHiL =>
      if Nat.ble sBase sHiL then
        forceNat (Nat.land rSlice (allBitsRaw (Nat.sub sHiL sBase))) fun rLeft =>
        match buildRangeFast ctx m fuel' bStart sBase sHiL rLeft ePrev cL cH with
        | none => none
        | some (accL, eMid, cLm, cHm) =>
          forceNat (Nat.max ctx.sMin (minRaw (slotOfRaw eMid) ctx.sCap)) fun sMid =>
          if Nat.ble sBase sMid && Nat.ble sMid sLim then
            forceNat (Nat.shiftRight rSlice (Nat.sub sMid sBase)) fun rRight =>
            match buildRangeFast ctx r fuel' bMid sMid sLim rRight eMid cLm cHm with
            | none => none
            | some (accR, eEnd, cLe, cHe) =>
              forceNat (Nat.add accL (Nat.shiftLeft accR (Nat.mul S (Nat.mul 512 m)))) fun res =>
                some (res, eEnd, cLe, cHe)
          else none
      else none

private theorem slot_step_lt_of_exp {R b e0 e1 sMin sCap : ℕ}
    (hR : 4096 ≤ R) (hsCap : sCap ≤ 57 * blockLen)
    (he0a : ((e0 - 1 : ℕ) : ℝ) < Real.exp ((b : ℝ) / (R : ℝ))) (he0b : Real.exp ((b : ℝ) / (R : ℝ)) < (e0 : ℝ))
    (he1a : ((e1 - 1 : ℕ) : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ))) :
    max sMin (min (slotOf e1) sCap) - max sMin (min (slotOf e0) sCap) ≤ 33 * 179306497 / (96 * R) + 3 := by
  by_cases hcap : sCap ≤ slotOf e0
  · have h1 : min (slotOf e0) sCap = sCap := Nat.min_eq_right hcap
    have h2 : min (slotOf e1) sCap ≤ sCap := Nat.min_le_right _ _
    have h3 : max sMin (min (slotOf e1) sCap) ≤ max sMin sCap := max_le_max_left _ h2
    rw [h1, Nat.sub_eq_zero_of_le h3]; exact Nat.zero_le _
  · push Not at hcap
    have he0_le : e0 ≤ 179306497 := by
      have hs57 : slotOf e0 < 57 * blockLen := lt_of_lt_of_le hcap hsCap
      unfold slotOf blockLen at hs57; omega
    have hR0 : (0 : ℝ) < (R : ℝ) := by positivity
    have hx : (1 : ℝ) / (R : ℝ) ≤ 1 / 4096 := by
      rw [one_div_le_one_div hR0 (by norm_num)]; exact_mod_cast hR
    have hexp1 : Real.exp ((1 : ℝ) / (R : ℝ)) ≤ 1 + 33 / (32 * (R : ℝ)) := by
      have hb := Real.exp_bound (x := (1 : ℝ) / (R : ℝ)) (n := 2) (by rw [abs_of_nonneg (by positivity)]; linarith) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hb
      have h1 := (abs_le.mp hb).2
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (R : ℝ))] at h1
      have hsq : ((R : ℝ) ^ 2)⁻¹ ≤ (4096 * (R : ℝ))⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        have : (4096 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        nlinarith
      norm_num at h1
      have hgoal : (1 : ℝ) / (R : ℝ) = (R : ℝ)⁻¹ := one_div _
      have h33 : (33 : ℝ) / (32 * (R : ℝ)) = (R : ℝ)⁻¹ + (32 * (R : ℝ))⁻¹ := by field_simp; ring
      have h34 : ((4096 * (R : ℝ))⁻¹ : ℝ) * (3 / 4) ≤ (32 * (R : ℝ))⁻¹ := by
        have : (0 : ℝ) < (R : ℝ) := hR0
        rw [← one_div, ← one_div]; field_simp; norm_num
      rw [hgoal, h33]; linarith
    have he1_lt : ((e1 - 1 : ℕ) : ℝ) < (e0 : ℝ) * (1 + 33 / (32 * (R : ℝ))) := by
      have hsum : (((b + 1 : ℕ) : ℝ) / (R : ℝ)) = (b : ℝ) / (R : ℝ) + (1 : ℝ) / (R : ℝ) := by push_cast; ring
      rw [hsum, Real.exp_add] at he1a
      have he0p : (0 : ℝ) < (e0 : ℝ) := lt_trans (Real.exp_pos _) he0b
      exact lt_of_lt_of_le he1a (le_trans (mul_lt_mul_of_pos_right he0b (Real.exp_pos _)).le (mul_le_mul_of_nonneg_left hexp1 he0p.le))
    have hdiff_R : ((e1 : ℝ) - (e0 : ℝ)) < 33 * (179306497 : ℝ) / (32 * (R : ℝ)) + 1 := by
      have he0R : (e0 : ℝ) ≤ 179306497 := by exact_mod_cast he0_le
      have h1 : (e1 : ℝ) - 1 ≤ ((e1 - 1 : ℕ) : ℝ) := by
        by_cases h0 : e1 = 0
        · subst h0; norm_num
        · rw [Nat.cast_sub (Nat.pos_of_ne_zero h0)]; norm_num
      have h2 : (e0 : ℝ) * (33 / (32 * (R : ℝ))) ≤ 33 * (179306497 : ℝ) / (32 * (R : ℝ)) := by
        have := mul_le_mul_of_nonneg_right he0R (by positivity : (0 : ℝ) ≤ 33 / (32 * (R : ℝ)))
        linarith [show (179306497 : ℝ) * (33 / (32 * (R : ℝ))) = 33 * 179306497 / (32 * (R : ℝ)) by ring]
      linarith
    have hdiff_N : e1 - e0 ≤ 33 * 179306497 / (32 * R) + 1 := by
      set qd := 33 * 179306497 / (32 * R)
      have hdiv : (33 * 179306497 : ℝ) / (32 * (R : ℝ)) < ((qd + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        exact_mod_cast nat_lt_succ_div_mul (33 * 179306497) (32 * R) (by omega)
      have hlt : (e1 : ℝ) < ((e0 + qd + 2 : ℕ) : ℝ) := by push_cast at hdiv ⊢; linarith
      have hltN : e1 < e0 + qd + 2 := by exact_mod_cast hlt
      exact Nat.sub_le_of_le_add (by rw [Nat.add_comm (qd + 1), ← Nat.add_assoc]; exact Nat.lt_succ_iff.mp hltN)
    have hslot_d : slotOf e1 - slotOf e0 ≤ (e1 - e0) / 3 + 2 := by
      unfold slotOf
      by_cases hle : e1 ≤ e0
      · have h1 : e1 / 6 ≤ e0 / 6 := Nat.div_le_div_right hle
        by_cases h2 : e1 / 6 = e0 / 6
        · have hm : e1 % 6 ≤ e0 % 6 := by omega
          split_ifs <;> omega
        · split_ifs <;> omega
      · push Not at hle
        have h1 : e1 = e0 + (e1 - e0) := by omega
        have hd1 := Nat.div_add_mod e1 6
        have hd0 := Nat.div_add_mod e0 6
        have hdd := Nat.div_add_mod (e1 - e0) 3
        split_ifs <;> omega
    have hdiv3 : (33 * 179306497 / (32 * R) + 1) / 3 ≤ 33 * 179306497 / (96 * R) + 1 := by
      have h1 : (33 * 179306497 / (32 * R)) / 3 = 33 * 179306497 / (96 * R) := by
        rw [Nat.div_div_eq_div_mul, show 32 * R * 3 = 96 * R by ring]
      omega
    have hle1 : (e1 - e0) / 3 ≤ (33 * 179306497 / (32 * R) + 1) / 3 := Nat.div_le_div_right hdiff_N
    have hmin_d : max sMin (min (slotOf e1) sCap) - max sMin (min (slotOf e0) sCap) ≤ slotOf e1 - slotOf e0 := by omega
    omega

private theorem logBin_eq_iff_mem_slot {R b e0 e1 : ℕ} (hR : 0 < R)
    (he0a : ((e0 - 1 : ℕ) : ℝ) < Real.exp ((b : ℝ) / (R : ℝ))) (he0b : Real.exp ((b : ℝ) / (R : ℝ)) < (e0 : ℝ))
    (he1a : ((e1 - 1 : ℕ) : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ))) (he1b : Real.exp (((b + 1 : ℕ) : ℝ) / (R : ℝ)) < (e1 : ℝ))
    (m : ℕ) : logBin R (val6 0 m) = b ↔ slotOf e0 ≤ m ∧ m < slotOf e1 := by
  have hm1 : 1 ≤ val6 0 m := by unfold val6; omega
  rw [logBin_eq_iff hR hm1 he0a he0b he1a he1b]
  have hlt0 := val6_lt_iff_slotOf m e0
  have hlt1 := val6_lt_iff_slotOf m e1
  exact ⟨fun h => ⟨by by_contra hc; exact absurd (hlt0.mpr (by omega)) (by omega), hlt1.mp h.2⟩,
         fun h => ⟨by by_contra hc; exact absurd (hlt0.mp (by omega)) (by omega), hlt1.mpr h.2⟩⟩

theorem buildTileFast_sound {G : GrpDesc} {rl d_M sMin sCap : ℕ} {rp : RcmFastParams}
    {dlog : List (ℕ × ℕ)} {bStart sBase sLim rSlice ePrev cL cH out eEnd cL' cH' : ℕ}
    (hrl12 : 12 ≤ rl) (hrl18 : rl ≤ 18)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ rl * cap255Of G.q)
    (hSlots : 33 * 179306497 / (96 * 2 ^ rl) + 3 < (2 ^ rp.dLane - 2) * (2 * rp.qEff))
    (hd6 : 6 ≤ rp.dLane) (hd8 : rp.dLane ≤ 8) (hk0 : 0 < rp.kMain)
    (hrem : rp.dLane * rp.kMain + rp.remCnt = 2 * rp.qEff)
    (hrep : (2 ^ rp.dLane - 2) * (2 * rp.qEff) + 2 * rp.qEff ≤ 2 * rp.qEff * 2 ^ rp.nRep)
    (hdM : grpM G ≤ 2 ^ d_M)
    (hwBin_le : max (rp.dLane * (2 * rp.qEff)) (8 * grpM G) ≤ 32 * grpM G)
    (hsm : sMin ≤ sCap) (hsCap : sCap ≤ 57 * blockLen)
    (hstepH : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 < 2 ^ 130)
    (hv : validDlog G dlog = true) (hve : validDlogEff G rp.qEff rp.dlogP = true)
    (hslice : ∀ i < sLim - sBase, rSlice.testBit i = true ↔ cutoff < (val6 0 (sBase + i)).minFac)
    (hePrev_a : ((ePrev - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)))
    (hePrev_b : Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (ePrev : ℝ))
    (hcL : (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)))
    (hcH : Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ))
    (hcle : cL ≤ cH)
    (hok : buildTileFast (mkRcmFastCtx G rl d_M sMin sCap rp) sBase sLim rSlice ePrev cL cH = some (out, eEnd, cL', cH')) :
    out = packW (32 * grpM G) 512 (fun k =>
      packW 16 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k)) ∧
    ((eEnd - 1 : ℕ) : ℝ) < Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (eEnd : ℝ) ∧
    (cL' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
    cL' ≤ cH' := by
  obtain ⟨hG, _, _, _, _, _, _⟩ := validDlog_facts hv
  have hve' := hve; unfold validDlogEff at hve'
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hve'
  obtain ⟨⟨⟨⟨hdiv, hqEff⟩, _⟩, hallP⟩, _⟩ := hve'
  have hM0 : 0 < grpM G := grpM_pos hG
  have hq2 := hG.1
  have hR4096 : 4096 ≤ 2 ^ rl := le_trans (by decide : 4096 ≤ 2 ^ 12) (Nat.pow_le_pow_right (by decide) hrl12)
  set ctx := mkRcmFastCtx G rl d_M sMin sCap rp
  set wBin := max (rp.dLane * (2 * rp.qEff)) (8 * grpM G)
  have hwBin_eq : ctx.wBin = wBin := rfl
  obtain ⟨mL, mH, hmL_eq, hmH_eq, hm_ok, hsL_b, hsH_b⟩ := mkTile320_spec hrl18
  have hst_le : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 ≤ (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 := by
    have hleR : ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ≤
        ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := le_trans hsL_b hsH_b
    have hleR' : ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.1 : ℝ) ≤
        ((mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 : ℝ) :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ))).mp hleR
    exact_mod_cast hleR'
  have hctx_ML : ctx.M_L = packW 320 512 mL := by dsimp [ctx, mkRcmFastCtx]; exact hmL_eq
  have hctx_MH : ctx.M_H = packW 320 512 mH := by dsimp [ctx, mkRcmFastCtx]; exact hmH_eq
  unfold buildTileFast at hok; dsimp only at hok
  cases hev : evalTile320 ctx.M_L ctx.M_H ctx.pad256 ctx.mask64 ctx.ones320 cL cH with
  | none => rw [hev] at hok; cases hok
  | some B =>
    rw [hev] at hok
    have hev' : evalTile320 (packW 320 512 mL) (packW 320 512 mH)
        (repK 9 (allBits 256) 320) (repK 9 (allBits 64) 320) (repK 9 1 320) cL cH = some B := by
      rw [← hctx_ML, ← hctx_MH]; simpa only [ctx, mkRcmFastCtx, allBitsRaw_eq] using hev
    obtain ⟨E, hB_eq, hE_ok⟩ := evalTile320_sound hstepH hm_ok hcL hcH hcle hev'
    have hE64 : ∀ k < 512, E k < 2 ^ 64 := fun k hk => (hE_ok k hk).1
    have hE_a : ∀ k < 512, ((E k - 1 : ℕ) : ℝ) < Real.exp (((bStart + k + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := fun k hk => by
      simpa [show bStart + 1 + k = bStart + k + 1 by omega] using (hE_ok k hk).2.1
    have hE_b : ∀ k < 512, Real.exp (((bStart + k + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (E k : ℝ) := fun k hk => by
      simpa [show bStart + 1 + k = bStart + k + 1 by omega] using (hE_ok k hk).2.2
    have hE_mono : ∀ i j, i ≤ j → j < 512 → E i ≤ E j := fun i j hij hj => by
      have ha := hE_a i (by omega); have hb := hE_b j hj
      have hexp : Real.exp (((bStart + i + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ≤
          Real.exp (((bStart + j + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (show bStart + i + 1 ≤ bStart + j + 1 by omega)) (by positivity))
      have hltN : E i - 1 < E j := by exact_mod_cast (lt_trans (lt_of_lt_of_le ha hexp) hb)
      omega
    have heEnd_eq : B >>> (320 * 511) = E 511 := by
      rw [hB_eq]
      have hlt : packW 320 512 E >>> (320 * 511) < 2 ^ 320 := by
        rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_lt_of_lt_mul
        have := packW_lt (w := 320) (L := 512) (fun k hk => (hE64 k hk).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
        rwa [show 2 ^ (320 * 511) * 2 ^ 320 = 2 ^ (320 * 512) by rw [← pow_add]]
      rw [← Nat.mod_eq_of_lt hlt, ← Nat.and_two_pow_sub_one_eq_mod]
      exact packW_get (w := 320) (L := 512) (i := 511) (by decide) (fun k hk => (hE64 k hk).trans (Nat.pow_lt_pow_right (by decide) (by decide)))
    simp only [forceNat_eq, slotOfRaw_eq, minRaw_eq, show Nat.mul 320 511 = 320 * 511 from rfl,
      show Nat.shiftRight B (320 * 511) = B >>> (320 * 511) from rfl, heEnd_eq] at hok
    set clamp := fun e => max sMin (min (slotOf e) sCap)
    set sStart := clamp ePrev; set sEnd := clamp (E 511)
    have hsStart_eq : ctx.sMin.max (min (slotOf ePrev) ctx.sCap) = sStart := rfl
    have hsEnd_eq : ctx.sMin.max (min (slotOf (E 511)) ctx.sCap) = sEnd := rfl
    rw [hsStart_eq, hsEnd_eq] at hok
    split at hok; swap; · cases hok
    rename_i hcond
    have hstep_ok : (mulLo128 cL ctx.stepL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
        Real.exp (((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (mulHi128 cH ctx.stepH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
        mulLo128 cL ctx.stepL ≤ mulHi128 cH ctx.stepH := by
      have hexp513 : ((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ) + (512 : ℝ) / ((2 ^ rl : ℕ) : ℝ) =
          ((bStart + 513 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ) := by
        rw [← add_div]; push_cast; ring_nf
      refine ⟨?_, ?_, ?_⟩
      · have h := mulLo128_lt (le_of_lt hcL) hsL_b (Or.inl hcL); rwa [hexp513] at h
      · have h := mulHi128_gt (le_of_lt hcH) hsH_b (Or.inl hcH); rwa [hexp513] at h
      · unfold mulLo128 mulHi128
        have h1 : cL * ctx.stepL ≤ cH * ctx.stepH := Nat.mul_le_mul hcle hst_le
        change (cL * ctx.stepL) >>> 128 ≤ (cH * ctx.stepH + (scale128 - 1)) >>> 128
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (by omega)
    have heEnd_a : ((E 511 - 1 : ℕ) : ℝ) < Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
      simpa [show bStart + 511 + 1 = bStart + 512 by omega] using hE_a 511 (by decide)
    have heEnd_b : Real.exp (((bStart + 512 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (E 511 : ℝ) := by
      simpa [show bStart + 511 + 1 = bStart + 512 by omega] using hE_b 511 (by decide)
    have hsStart_le : sStart ≤ clamp (E 0) := by
      have hE0_ge : ePrev ≤ E 0 := by
        have hlt_b : (bStart : ℝ) < ((bStart + 0 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h1 : ((ePrev - 1 : ℕ) : ℝ) < (E 0 : ℝ) := lt_trans (lt_trans hePrev_a (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hlt_b (by positivity)))) (hE_b 0 (by decide))
        have h2 : ePrev - 1 < E 0 := by exact_mod_cast h1
        omega
      have := slotOf_mono hE0_ge; dsimp [sStart, clamp]; omega
    have hIco_bin : ∀ k < 512, ∀ m ∈ Finset.Ico sMin sCap, cutoff < (val6 0 m).minFac →
        (logBin (2 ^ rl) (val6 0 m) = bStart + k ↔ m ∈ Finset.Ico (if k = 0 then sStart else clamp (E (k - 1))) (clamp (E k))) := by
      intro k hk m hm hru
      have hm_b := Finset.mem_Ico.mp hm
      have hhi_a : ((E k - 1 : ℕ) : ℝ) < Real.exp (((bStart + k + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := hE_a k hk
      have hhi_b : Real.exp (((bStart + k + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (E k : ℝ) := hE_b k hk
      by_cases hk0' : k = 0
      · subst hk0'; simp only [ite_true, Nat.add_zero]
        rw [logBin_eq_iff_mem_slot (by positivity : 0 < 2 ^ rl) hePrev_a hePrev_b (by simpa using hhi_a) (by simpa using hhi_b) m]
        simp only [Finset.mem_Ico]; dsimp [sStart, clamp]; omega
      · simp only [hk0', ite_false]
        have hlo_a : ((E (k - 1) - 1 : ℕ) : ℝ) < Real.exp (((bStart + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
          simpa [show bStart + (k - 1) + 1 = bStart + k by omega] using hE_a (k - 1) (by omega)
        have hlo_b : Real.exp (((bStart + k : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (E (k - 1) : ℝ) := by
          simpa [show bStart + (k - 1) + 1 = bStart + k by omega] using hE_b (k - 1) (by omega)
        rw [logBin_eq_iff_mem_slot (by positivity : 0 < 2 ^ rl) hlo_a hlo_b hhi_a hhi_b m]
        simp only [Finset.mem_Ico]; dsimp [clamp]; omega
    have hcnt_lt256 : ∀ k < 512, ∀ j < grpM G, liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k j < 256 := fun k hk j hj => by
      unfold liftGrp; split_ifs with hc
      · unfold binRoughCountRange
        set S_u := (Finset.Ico sMin sCap).image (val6 0)
        have hinj : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
        rw [← Finset.card_image_of_injective _ hinj]
        have hsub : ((Finset.Ico sMin sCap).filter fun m => cutoff < (val6 0 m).minFac ∧ logBin (2 ^ rl) (val6 0 m) = bStart + k ∧ val6 0 m % G.q = grpRes G (grpJOfK G j)).image (val6 0) ⊆
            S_u.filter fun u => logBin (2 ^ rl) u = bStart + k ∧ u % G.q = grpRes G (grpJOfK G j) := by
          intro u hu; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hmI, _, hlb, hmd⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, hmI, rfl⟩, hlb, hmd⟩
        have hbd := bin_card_bound_val6_255 (R := 2 ^ rl) (q := G.q) (M := 179306496) (S := S_u)
          (by positivity) (by omega)
          (fun u hu => by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu; exact val6_mod6 m)
          (fun u hu => by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu; unfold val6; omega)
          (fun u hu => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu; have := (Finset.mem_Ico.mp hm).2; unfold blockLen at hsCap; unfold val6; omega)
          (validBinFn64_logBin (fun u hu => by obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu; unfold val6; omega)).to32
          hK255 (bStart + k) (grpRes G (grpJOfK G j))
        exact lt_of_le_of_lt ((Finset.card_le_card hsub).trans hbd) (by decide)
      · decide
    set bits := Nat.land (Nat.shiftRight rSlice (Nat.sub sStart sBase)) (allBitsRaw (Nat.sub sEnd sStart))
    have hbits_lt : bits < 2 ^ (sEnd - sStart) := by dsimp [bits]; rw [allBitsRaw_eq]; exact subF_lt
    have hbits_tb : ∀ i < sEnd - sStart, bits.testBit i = true ↔ cutoff < (val6 0 (sStart + i)).minFac := fun i hi => by
      dsimp [bits]; change ((rSlice >>> (sStart - sBase)) &&& allBitsRaw (sEnd - sStart)).testBit i = true ↔ _
      rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
      have hcond' : (sBase ≤ sStart ∧ sStart ≤ sEnd) ∧ sEnd ≤ sLim := by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hcond; exact hcond
      have hle_e : sStart - sBase + i < sLim - sBase := by omega
      have := hslice (sStart - sBase + i) hle_e
      rwa [show sBase + (sStart - sBase + i) = sStart + i by omega] at this
    by_cases hb0 : bits = 0
    · have hbt : Nat.beq bits 0 = true := Nat.beq_eq.mpr hb0
      rw [if_pos hbt] at hok; injection hok with hpair; rcases hpair with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, heEnd_a, heEnd_b, hstep_ok⟩
      symm; unfold packW; apply Finset.sum_eq_zero; intro k hk; rw [Nat.mul_eq_zero]; left
      apply Finset.sum_eq_zero; intro j _; rw [Nat.mul_eq_zero]; left
      have hk' := Finset.mem_range.mp hk
      unfold liftGrp; split_ifs with hc
      · unfold binRoughCountRange; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m hm hprop
        have hmI := (hIco_bin k hk' m hm hprop.1).mp hprop.2.1
        have hge_s : sStart ≤ m := by
          obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hmI
          by_cases hk0' : k = 0
          · simpa [hk0'] using h1
          · simp only [hk0', ite_false] at h1
            have := slotOf_mono (hE_mono 0 (k - 1) (Nat.zero_le _) (by omega)); dsimp [sStart, clamp] at hsStart_le h1 ⊢; omega
        have hlt_e : m < sEnd := by
          obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hmI
          have := slotOf_mono (hE_mono k 511 (by omega) (by decide)); dsimp [sEnd, clamp] at h2 ⊢; omega
        have htb := (hbits_tb (m - sStart) (by omega)).mpr (by rw [Nat.add_sub_cancel' hge_s]; exact hprop.1)
        rw [hb0, Nat.zero_testBit] at htb; exact Bool.noConfusion htb
      · rfl
    · have hbf : Nat.beq bits 0 = false := by
        cases h : Nat.beq bits 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
      rw [if_neg (by rw [hbf]; exact Bool.false_ne_true)] at hok
      injection hok with hpair; rcases hpair with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨?_, heEnd_a, heEnd_b, hstep_ok⟩
      have hlen_all : ∀ k < 2 ^ 9, clamp (E (0 + k)) - (if k = 0 then sStart else clamp (E (0 + k - 1))) < (2 ^ rp.dLane - 2) * (2 * rp.qEff) := fun k hk => by
        simp only [Nat.zero_add]
        by_cases hk0' : k = 0
        · subst hk0'; simp only [ite_true]
          have hst := slot_step_lt_of_exp (R := 2 ^ rl) (b := bStart) (e0 := ePrev) (e1 := E 0) (sMin := sMin) (sCap := sCap)
            hR4096 hsCap hePrev_a hePrev_b (by simpa using hE_a 0 (by decide))
          exact lt_of_le_of_lt hst hSlots
        · simp only [hk0', ite_false]
          have hst := slot_step_lt_of_exp (R := 2 ^ rl) (b := bStart + k) (e0 := E (k - 1)) (e1 := E k) (sMin := sMin) (sCap := sCap)
            hR4096 hsCap (by simpa [show bStart + (k - 1) + 1 = bStart + k by omega] using hE_a (k - 1) (by omega))
            (by simpa [show bStart + (k - 1) + 1 = bStart + k by omega] using hE_b (k - 1) (by omega)) (hE_a k hk)
          exact lt_of_le_of_lt hst hSlots
      have hft := fTreeFast_eq (qEff := rp.qEff) (dLane := rp.dLane) (kMain := rp.kMain) (remCnt := rp.remCnt)
        (nRep := rp.nRep) (wBin := wBin) (sMin := sMin) (sCap := sCap)
        hqEff (by omega) hk0 hrem (Nat.le_max_left _ _) hrep hE64 hE_mono 9 0 sStart bits (by decide) hsStart_le
        hlen_all (by simpa [sEnd, clamp] using hbits_lt) (by simpa [sEnd, clamp] using hbits_tb)
      have hcnt_dL : ∀ k < 512, ∀ r < 2 * rp.qEff,
          binSlotModCount (if k = 0 then sStart else clamp (E (k - 1))) (clamp (E k)) rp.qEff r < 2 ^ rp.dLane := fun k hk r _ => by
        set s0k := if k = 0 then sStart else clamp (E (k - 1)); set s1k := clamp (E k)
        have hlenk : s1k - s0k < (2 ^ rp.dLane - 2) * (2 * rp.qEff) := by simpa [s0k, s1k] using hlen_all k hk
        have hsub : ((Finset.Ico s0k s1k).filter fun x => cutoff < (val6 0 x).minFac ∧ x % (2 * rp.qEff) = r) ⊆
            (Finset.range (2 ^ rp.dLane - 2)).image (fun u => s0k + (r + 2 * rp.qEff - s0k % (2 * rp.qEff)) % (2 * rp.qEff) + 2 * rp.qEff * u) := by
          intro x hx; obtain ⟨hxI, _, hxm⟩ := Finset.mem_filter.mp hx; obtain ⟨hge, hlt⟩ := Finset.mem_Ico.mp hxI
          have hP0 : 0 < 2 * rp.qEff := by omega
          set d := (r + 2 * rp.qEff - s0k % (2 * rp.qEff)) % (2 * rp.qEff)
          have hxs0_mod : (x - s0k) % (2 * rp.qEff) = d := by
            have h1 : (s0k + (x - s0k)) % (2 * rp.qEff) = r := by rwa [Nat.add_sub_cancel' hge]
            rw [Nat.add_mod] at h1
            have hs0m := Nat.mod_lt s0k hP0; have hxm' := Nat.mod_lt (x - s0k) hP0
            dsimp [d]; by_cases hsum : s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) < 2 * rp.qEff
            · rw [Nat.mod_eq_of_lt hsum] at h1
              rw [← h1, show s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) + 2 * rp.qEff - s0k % (2 * rp.qEff) = (x - s0k) % (2 * rp.qEff) + 2 * rp.qEff by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hxm']
            · have h2 : (s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff)) % (2 * rp.qEff) = s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) - 2 * rp.qEff := by
                have : (s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) - 2 * rp.qEff) + 2 * rp.qEff = s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) := by omega
                conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h2] at h1; rw [← h1, show s0k % (2 * rp.qEff) + (x - s0k) % (2 * rp.qEff) - 2 * rp.qEff + 2 * rp.qEff - s0k % (2 * rp.qEff) = (x - s0k) % (2 * rp.qEff) by omega, Nat.mod_eq_of_lt hxm']
          refine Finset.mem_image.mpr ⟨(x - s0k) / (2 * rp.qEff), Finset.mem_range.mpr ?_, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          · have hdm := Nat.div_add_mod (x - s0k) (2 * rp.qEff); rw [hxs0_mod] at hdm; omega
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
        have h4 : 4 ≤ 2 ^ rp.dLane := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hd6; omega
        unfold binSlotModCount; omega
      have hrm := remapCompactGo_wBin_eq (G := G) (qEff := rp.qEff) (dLane := rp.dLane) (kMain := rp.kMain) (wBin := wBin) (N := 512)
        hG (by omega) hk0 (by omega) le_rfl (Nat.le_max_left _ _) (Nat.le_max_right _ _) hcnt_dL
        rp.dlogP (fun _ _ => 0)
        (fun p hp => ⟨(hallP p hp).1.1.1, (hallP p hp).1.1.2⟩)
        (fun k hk j hj => by
          rw [Nat.zero_add, dlogEff_foldl_eq_binRoughCountRange hv hve
            (by by_cases hk0' : k = 0
                · simp [hk0', sStart, clamp]
                · simp [hk0', clamp])
            (by by_cases hk0' : k = 0
                · simpa [hk0'] using hsStart_le
                · simp only [hk0', ite_false]; have := slotOf_mono (hE_mono (k - 1) k (by omega) hk); dsimp [clamp]; omega)
            (by dsimp [clamp]; omega) (hIco_bin k hk) hj]
          exact hcnt_lt256 k hk j hj)
      have h0pack : (0 : ℕ) = packW wBin 512 (fun _ => packW 8 (grpM G) (fun _ => 0)) := by simp [packW]
      have hBtree_eq : fTreeFast (Nat.mul 2 ctx.qEff) ctx.dLane ctx.remCnt (Nat.mul ctx.dLane ctx.kMain)
          ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap ctx.tParams B sStart bits =
          packW wBin 512 (fun k => packW rp.dLane (2 * rp.qEff) (fun slot =>
            binSlotModCount (if k = 0 then sStart else clamp (E (k - 1))) (clamp (E k)) rp.qEff (rcmInv rp.dLane rp.kMain slot))) := by
        rw [hB_eq]
        simpa [ctx, mkRcmFastCtx, wBin, Nat.shiftLeft_eq, Nat.one_mul, show ∀ a b, Nat.max a b = max a b from fun _ _ => rfl] using hft
      have hB8_eq : remapCompactGo ctx.maskLaneRaw ctx.dlogBits
          (fTreeFast (Nat.mul 2 ctx.qEff) ctx.dLane ctx.remCnt (Nat.mul ctx.dLane ctx.kMain)
            ctx.comb ctx.comb1 ctx.modP ctx.sMin ctx.sCap ctx.tParams B sStart bits) 0 =
          packW wBin 512 (fun k => packW 8 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k)) := by
        have hmk : ctx.maskLaneRaw = repK 9 (2 ^ rp.dLane - 1) wBin := by
          dsimp [ctx, mkRcmFastCtx, wBin]
          simp only [show ∀ a b, Nat.shiftLeft a b = a <<< b from fun _ _ => rfl,
            show ∀ a b, Nat.sub a b = a - b from fun _ _ => rfl,
            show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl,
            show ∀ a b, Nat.max a b = max a b from fun _ _ => rfl, Nat.shiftLeft_eq, Nat.one_mul]
        have hdb : ctx.dlogBits = rp.dlogP.map fun p => (rcmBitPos rp.dLane rp.kMain p.1, 8 * grpKIdx G p.2) := rfl
        rw [hBtree_eq, hmk, hdb]
        conv_lhs => arg 4; rw [h0pack]
        rw [hrm]; unfold packW; refine Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_
        refine Finset.sum_congr rfl fun j hj => congrArg (· * _) ?_
        dsimp only; rw [Nat.zero_add, dlogEff_foldl_eq_binRoughCountRange hv hve
          (by by_cases hk0' : k = 0
              · simp [hk0', sStart, clamp]
              · simp [hk0', clamp])
          (by by_cases hk0' : k = 0
              · simpa [hk0'] using hsStart_le
              · simp only [hk0', ite_false]; have := slotOf_mono (hE_mono (k - 1) k (by omega) (Finset.mem_range.mp hk)); dsimp [clamp]; omega)
          (by dsimp [clamp]; omega) (hIco_bin k (Finset.mem_range.mp hk)) (Finset.mem_range.mp hj)]
      rw [hB8_eq]
      have hsp1 := spreadList_eq (w := wBin) (S := 32 * grpM G) (D := 9)
        (f := fun k => packW 8 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k))
        (by omega) hwBin_le
        (fun k hk => (packW_lt (fun j hj => hcnt_lt256 k hk j hj)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))
      have hsp2 := spreadLanePre_eq (wLane := 8) (D := 9) (S := 32 * grpM G) (phi := grpM G) (d_phi := d_M)
        (f := liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G))
        (by decide) hM0 hdM (by omega) (fun k hk j hj => hcnt_lt256 k hk j hj)
      simpa [ctx, mkRcmFastCtx, wBin] using hsp1.symm ▸ hsp2

theorem buildRangeFast_sound {G : GrpDesc} {rl d_M sMin sCap : ℕ} {rp : RcmFastParams}
    {dlog : List (ℕ × ℕ)} (hrl12 : 12 ≤ rl) (hrl18 : rl ≤ 18)
    (hK255 : 33 * 179306496 ≤ 32 * 2 ^ rl * cap255Of G.q)
    (hSlots : 33 * 179306497 / (96 * 2 ^ rl) + 3 < (2 ^ rp.dLane - 2) * (2 * rp.qEff))
    (hd6 : 6 ≤ rp.dLane) (hd8 : rp.dLane ≤ 8) (hk0 : 0 < rp.kMain)
    (hrem : rp.dLane * rp.kMain + rp.remCnt = 2 * rp.qEff)
    (hrep : (2 ^ rp.dLane - 2) * (2 * rp.qEff) + 2 * rp.qEff ≤ 2 * rp.qEff * 2 ^ rp.nRep)
    (hdM : grpM G ≤ 2 ^ d_M)
    (hwBin_le : max (rp.dLane * (2 * rp.qEff)) (8 * grpM G) ≤ 32 * grpM G)
    (hsm : sMin ≤ sCap) (hsCap : sCap ≤ 57 * blockLen)
    (hstepH : (mkTile320 (stepPair rl).1 (stepPair rl).2).2.2.2 < 2 ^ 130)
    (hv : validDlog G dlog = true) (hve : validDlogEff G rp.qEff rp.dlogP = true) :
    ∀ (fuel nTiles bStart sBase sLim rSlice ePrev cL cH out eEnd cL' cH' : ℕ),
      (∀ i < sLim - sBase, rSlice.testBit i = true ↔ cutoff < (val6 0 (sBase + i)).minFac) →
      ((ePrev - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) →
      Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (ePrev : ℝ) →
      (cL : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) →
      Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH : ℝ) / ((2 ^ 128 : ℕ) : ℝ) →
      cL ≤ cH →
      buildRangeFast (mkRcmFastCtx G rl d_M sMin sCap rp) nTiles fuel bStart sBase sLim rSlice ePrev cL cH =
        some (out, eEnd, cL', cH') →
      out = packW (32 * grpM G) (512 * nTiles) (fun k =>
        packW 16 (grpM G) (liftGrp G (binRoughCountRange sMin sCap (2 ^ rl) bStart G) k)) ∧
      ((eEnd - 1 : ℕ) : ℝ) < Real.exp (((bStart + 512 * nTiles : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp (((bStart + 512 * nTiles : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (eEnd : ℝ) ∧
      (cL' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 512 * nTiles + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
      Real.exp (((bStart + 512 * nTiles + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH' : ℝ) / ((2 ^ 128 : ℕ) : ℝ) ∧
      cL' ≤ cH' := by
  intro fuel; induction fuel with
  | zero =>
    intro nTiles bStart sBase sLim rSlice ePrev cL cH out eEnd cL' cH' hslice he1 he2 hcL hcH hcle hok
    match nTiles with
    | 0 =>
      unfold buildRangeFast at hok; injection hok with hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by simp [packW], by simpa only [Nat.mul_zero, Nat.add_zero] using he1,
        by simpa only [Nat.mul_zero, Nat.add_zero] using he2,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hcL,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hcH, hcle⟩
    | 1 =>
      unfold buildRangeFast at hok
      simpa only [Nat.mul_one] using buildTileFast_sound hrl12 hrl18 hK255 hSlots hd6 hd8 hk0 hrem hrep hdM hwBin_le hsm hsCap hstepH hv hve hslice he1 he2 hcL hcH hcle hok
    | n + 2 => unfold buildRangeFast at hok; cases hok
  | succ fuel' ih =>
    intro nTiles bStart sBase sLim rSlice ePrev cL cH out eEnd cL' cH' hslice he1 he2 hcL hcH hcle hok
    match nTiles with
    | 0 =>
      unfold buildRangeFast at hok; injection hok with hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by simp [packW], by simpa only [Nat.mul_zero, Nat.add_zero] using he1,
        by simpa only [Nat.mul_zero, Nat.add_zero] using he2,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hcL,
        by simpa only [Nat.mul_zero, Nat.add_zero] using hcH, hcle⟩
    | 1 =>
      unfold buildRangeFast at hok
      simpa only [Nat.mul_one] using buildTileFast_sound hrl12 hrl18 hK255 hSlots hd6 hd8 hk0 hrem hrep hdM hwBin_le hsm hsCap hstepH hv hve hslice he1 he2 hcL hcH hcle hok
    | n + 2 =>
      unfold buildRangeFast at hok; dsimp only at hok
      have hNA : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
      have hNS : ∀ a b, Nat.sub a b = a - b := fun _ _ => rfl
      have hNM : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
      have hND : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
      have hNR : ∀ a b, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
      have hMX : ∀ a b, Nat.max a b = max a b := fun _ _ => rfl
      simp only [forceNat_eq, slotOfRaw_eq, minRaw_eq, hNA, hNS, hNM, hND, hNR, hMX] at hok
      set ctx := mkRcmFastCtx G rl d_M sMin sCap rp
      have hsp1 : ctx.sp1 = (stepPair rl).1 := rfl
      have hsp2 : ctx.sp2 = (stepPair rl).2 := rfl
      have hsMin_c : ctx.sMin = sMin := rfl
      have hsCap_c : ctx.sCap = sCap := rfl
      rw [hsp1, hsp2, hsMin_c, hsCap_c] at hok
      set m := (n + 2) / 2; set r := (n + 2) - m
      have hmr : m + r = n + 2 := by dsimp [m, r]; omega
      set sHiL := min sLim (max sMin (min (slotOf ((powLHFast (stepPair rl).1 (stepPair rl).2 (bStart + 512 * m)).2 >>> 128 + 2)) sCap))
      split at hok; swap; · cases hok
      rename_i hsHiL_ge
      have hsHiL_le : sHiL ≤ sLim := Nat.min_le_left _ _
      cases hL : buildRangeFast ctx m fuel' bStart sBase sHiL (Nat.land rSlice (allBitsRaw (sHiL - sBase))) ePrev cL cH with
      | none => rw [hL] at hok; cases hok
      | some resL =>
        rcases resL with ⟨accL, eMid, cLm, cHm⟩; rw [hL] at hok
        simp only [forceNat_eq, slotOfRaw_eq, minRaw_eq, hNA, hNS, hNM, hND, hNR, hMX, hsMin_c, hsCap_c] at hok
        set sMid := max sMin (min (slotOf eMid) sCap)
        split at hok; swap; · cases hok
        rename_i hsMid_bds
        have hsMid_bds' : sBase ≤ sMid ∧ sMid ≤ sLim := by simp only [Bool.and_eq_true, Nat.ble_eq] at hsMid_bds; exact hsMid_bds
        cases hR : buildRangeFast ctx r fuel' (bStart + 512 * m) sMid sLim (rSlice >>> (sMid - sBase)) eMid cLm cHm with
        | none => rw [hR] at hok; cases hok
        | some resR =>
          rcases resR with ⟨accR, eEnd', cLe, cHe⟩; rw [hR] at hok
          simp only [forceNat_eq, Option.some.injEq, Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
          have hsliceL : ∀ i < sHiL - sBase, (Nat.land rSlice (allBitsRaw (sHiL - sBase))).testBit i = true ↔ cutoff < (val6 0 (sBase + i)).minFac := fun i hi => by
            change (rSlice &&& allBitsRaw (sHiL - sBase)).testBit i = true ↔ _
            rw [allBitsRaw_eq, allBits_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
            exact hslice i (by omega)
          have hsliceR : ∀ i < sLim - sMid, (rSlice >>> (sMid - sBase)).testBit i = true ↔ cutoff < (val6 0 (sMid + i)).minFac := fun i hi => by
            rw [Nat.testBit_shiftRight, hslice (sMid - sBase + i) (by omega), show sBase + (sMid - sBase + i) = sMid + i by omega]
          obtain ⟨haccL, heM1, heM2, hcLm, hcHm, hcm_le⟩ := ih m bStart sBase sHiL _ ePrev cL cH accL eMid cLm cHm hsliceL he1 he2 hcL hcH hcle hL
          obtain ⟨haccR, heE1, heE2, hcLe, hcHe, hce_le⟩ := ih r (bStart + 512 * m) sMid sLim _ eMid cLm cHm accR eEnd' cLe cHe hsliceR heM1 heM2 hcLm hcHm hcm_le hR
          have h512 : 512 * (n + 2) = 512 * m + 512 * r := by omega
          refine ⟨?_, ?_, ?_, ?_, ?_, hce_le⟩
          · rw [haccL, haccR]
            change packW (32 * grpM G) (512 * m) _ + (packW (32 * grpM G) (512 * r) _ <<< (32 * grpM G * (512 * m))) = _
            rw [packW_append, ← h512]; unfold packW
            refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
            dsimp only; by_cases hkm : k < 512 * m
            · rw [if_pos hkm]
            · rw [if_neg hkm]; refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
              unfold liftGrp; split_ifs with hc
              · unfold binRoughCountRange; congr 1; ext x
                simp [show bStart + 512 * m + (k - 512 * m) = bStart + k by omega]
              · rfl
          · simpa [show bStart + 512 * m + 512 * r = bStart + 512 * (n + 2) by omega] using heE1
          · simpa [show bStart + 512 * m + 512 * r = bStart + 512 * (n + 2) by omega] using heE2
          · simpa [show bStart + 512 * m + 512 * r + 1 = bStart + 512 * (n + 2) + 1 by omega] using hcLe
          · simpa [show bStart + 512 * m + 512 * r + 1 = bStart + 512 * (n + 2) + 1 by omega] using hcHe


end TA31D
