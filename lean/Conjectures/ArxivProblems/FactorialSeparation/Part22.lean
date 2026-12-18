import Conjectures.ArxivProblems.FactorialSeparation.Part21

namespace FactorialSeparation
open Nat

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma cubeMaskOK_correct (d : ℕ) : cubeMaskOK d = cubeEllOK d := by
  unfold cubeMaskOK cubeEllOK
  have H (p z : ℕ) (h : (p,z) ∈ cubicMasks) :
      (Nat.powMod d ((p-1)/3) p == 1) = z.testBit (d % p) := by
    have ⟨hp, hspec⟩ := cubicMasks_spec p z h
    have he : Nat.powMod (d % p) ((p-1)/3) p = Nat.powMod d ((p-1)/3) p := by
      simp only [Nat.powMod_def]
      exact (show d % p ≡ d [MOD p] from Nat.mod_mod _ _).pow _
    rw [← he]
    exact hspec ⟨d % p, Nat.mod_lt _ hp⟩
  have hall : (cubicMasks.all fun (p,z) => z.testBit (d % p)) =
      cubeModuli.all (fun p => Nat.powMod d ((p-1)/3) p == 1) := by
    rw [← cubicMasks_moduli, List.all_map]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true]
    constructor
    · intro hh e he
      obtain ⟨p,z⟩ := e
      exact (H p z he).trans (hh (p,z) he)
    · intro hh e he
      obtain ⟨p,z⟩ := e
      exact (H p z he).symm.trans (hh (p,z) he)
  rw [hall]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma seed_of_all {d : ℕ}
    (h : (cubeModuli.all fun q => Nat.powMod d ((q-1)/3) q == 1) = true) :
    d % 1729 ∈ cubeSeeds := by
  have good := List.all_eq_true.1 h
  have mod_eq {q : ℕ} (hq : q ∣ 1729) : (d % 1729)^((q-1)/3) % q = d^((q-1)/3) % q := by
    exact (show d % 1729 ≡ d [MOD q] from Nat.mod_mod_of_dvd _ hq).pow _
  rw [← cubeSeeds_eq]
  apply List.mem_filter.2
  refine ⟨List.mem_range.2 (Nat.mod_lt _ (by decide)), List.all_eq_true.2 ?_⟩
  intro q hq
  have hd : q ∣ 1729 := by
    simp at hq
    rcases hq with rfl | rfl | rfl <;> decide
  simp only [Nat.powMod_def] at good ⊢
  rw [mod_eq hd]
  apply good
  have : q ∈ [7,13,19] ++ [31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199] :=
    List.mem_append_left _ hq
  exact this


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def fastCubeOK (d : ℕ) : Bool :=
  !(cubicMasks.all fun (p,z) => z.testBit (d % p)) || (Nat.gcd d 471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000 != 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma fastCubeOK_correct {d : ℕ} (hd : 200 ≤ d) (h : fastCubeOK d = true) :
    cubeEllOK d = true := by
  rw [← cubeMaskOK_correct]
  simp only [fastCubeOK,Bool.or_eq_true, bne_iff_ne] at h
  unfold cubeMaskOK
  rcases h with h | h
  · simp [h]
  · have hp : ¬ d.Prime := by
      intro hp
      have hc : d.Coprime (160:ℕ).factorial := hp.coprime_iff_not_dvd.2 (fun hv => by
        have := (hp.dvd_factorial).1 hv
        omega)
      have he : (160:ℕ).factorial = 471472363599206132240694321176194377951192623045460204976904578317542573467421580346978030238114995699562728104819596262106947389303901748942909887857509625114880781313585012959529941660203611234871833992565791817698209861793313332044734813700096000000000000000000000000000000000000000 := by decide +kernel
      exact h (by simpa only [Nat.Coprime,he] using hc)
    simp [hp]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubeAtSeedPart (r a : ℕ) : Bool :=
    let x := r+1729*a
    if Nat.powMod (x % 31) 10 31 == 1 then
      (List.range 37).all fun b =>
        let y := x+53599*b
        if Nat.powMod (y % 37) 12 37 == 1 then
          (List.range 3).all fun t =>
            let d := y+1983163*t
            decide (d < 200 ∨ 4000000 ≤ d) || fastCubeOK d
        else true
    else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cubeAtSeed (r : ℕ) : Bool :=
  (List.range 31).all fun a => cubeAtSeedPart r a

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma split_mod (n B q : ℕ) (hB : 0 < B) (hq : 0 < q) :
    n % B + B*(n/B % q) = n % (B*q) := by
  have hlt : n % B + B*(n/B % q) < B*q := calc
    _ < B + B*(n/B % q) := Nat.add_lt_add_right (Nat.mod_lt _ hB) _
    _ = B*(n/B % q+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ B*q := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (Nat.mod_lt _ hq))
  calc
    _ = (n % B + B*(n/B % q)) % (B*q) := (Nat.mod_eq_of_lt hlt).symm
    _ = (n % B + (B*(n/B)) % (B*q)) % (B*q) := by rw [Nat.mul_mod_mul_left]
    _ = (n % B + B*(n/B)) % (B*q) := Nat.add_mod_mod _ _ _
    _ = _ := by rw [Nat.mod_add_div]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma cubePart (d : ℕ) (hd : 200 ≤ d) (hhi : d < 4000000)
    (h : cubeAtSeed (d % 1729) = true) : cubeEllOK d = true := by
  by_cases he : (cubeModuli.all fun q => Nat.powMod d ((q-1)/3) q == 1) = true
  · have hM := List.all_eq_true.1 he
    have H (q : ℕ) (hq : q ∈ cubeModuli) : Nat.powMod (d % q) ((q-1)/3) q = 1 := by
      have h0 := beq_iff_eq.mp (hM q hq)
      simp only [Nat.powMod_def] at h0 ⊢
      have hmod : (d % q)^((q-1)/3) % q = d^((q-1)/3) % q :=
        (show d % q ≡ d [MOD q] from Nat.mod_mod _ _).pow _
      exact hmod.trans h0
    let a := d/1729 % 31
    let b := d/53599 % 37
    have ha : a ∈ List.range 31 := List.mem_range.2 (Nat.mod_lt _ (by decide))
    have hb : b ∈ List.range 37 := List.mem_range.2 (Nat.mod_lt _ (by decide))
    have hX : d % 1729+1729*a = d % 53599 := split_mod d 1729 31 (by decide) (by decide)
    have hY : d % 53599+53599*b = d % 1983163 := split_mod d 53599 37 (by decide) (by decide)
    have hxResid : (d % 53599) % 31 = d % 31 := Nat.mod_mod_of_dvd _ (by decide)
    have hyResid : (d % 1983163) % 37 = d % 37 := Nat.mod_mod_of_dvd _ (by decide)
    have h31 : (Nat.powMod (d % 31) 10 31 == 1) = true := by
      exact beq_iff_eq.mpr (H 31 (by decide))
    have h37 : (Nat.powMod (d % 37) 12 37 == 1) = true := by
      exact beq_iff_eq.mpr (H 37 (by decide))
    have h1 := List.all_eq_true.1 h _ ha
    unfold cubeAtSeedPart at h1
    dsimp only at h1
    rw [hX,hxResid,h31] at h1
    simp only [if_true] at h1
    have h2 := List.all_eq_true.1 h1 _ hb
    rw [hY,hyResid,h37] at h2
    simp only [if_true] at h2
    have ht : d / 1983163 ∈ List.range 3 := List.mem_range.2 ((Nat.div_lt_iff_lt_mul (by decide : 0 < 1983163)).2 (hhi.trans (by decide)))
    have h3 := List.all_eq_true.1 h2 _ ht
    try dsimp only at h3
    rw [Nat.mod_add_div d 1983163] at h3
    apply fastCubeOK_correct hd
    simpa only [Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hd, not_le.mpr hhi,
      false_or] using h3
  · have hn : (cubeModuli.all fun q => Nat.powMod d ((q-1)/3) q == 1) = false := by simpa using he
    simp [cubeEllOK, hn]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1 : cubeAtSeed 1 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed8 : cubeAtSeed 8 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed27 : cubeAtSeed 27 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed64 : cubeAtSeed 64 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed83 : cubeAtSeed 83 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed125 : cubeAtSeed 125 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed183 : cubeAtSeed 183 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed216 : cubeAtSeed 216 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed239 : cubeAtSeed 239 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed246 : cubeAtSeed 246 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed265 : cubeAtSeed 265 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed274 : cubeAtSeed 274 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed330 : cubeAtSeed 330 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed372 : cubeAtSeed 372 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed391 : cubeAtSeed 391 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed398 : cubeAtSeed 398 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed463 : cubeAtSeed 463 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed482 : cubeAtSeed 482 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed512 : cubeAtSeed 512 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed638 : cubeAtSeed 638 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed645 : cubeAtSeed 645 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed664 : cubeAtSeed 664 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed729 : cubeAtSeed 729 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed818 : cubeAtSeed 818 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed911 : cubeAtSeed 911 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1000 : cubeAtSeed 1000 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1065 : cubeAtSeed 1065 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1084 : cubeAtSeed 1084 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1091 : cubeAtSeed 1091 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1217 : cubeAtSeed 1217 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1247 : cubeAtSeed 1247 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1266 : cubeAtSeed 1266 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1331 : cubeAtSeed 1331 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1338 : cubeAtSeed 1338 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1357 : cubeAtSeed 1357 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1399 : cubeAtSeed 1399 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1455 : cubeAtSeed 1455 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1464 : cubeAtSeed 1464 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1483 : cubeAtSeed 1483 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1490 : cubeAtSeed 1490 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1513 : cubeAtSeed 1513 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1546 : cubeAtSeed 1546 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1604 : cubeAtSeed 1604 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1646 : cubeAtSeed 1646 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1665 : cubeAtSeed 1665 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1702 : cubeAtSeed 1702 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1721 : cubeAtSeed 1721 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeSeed1728 : cubeAtSeed 1728 = true := by
  apply List.all_eq_true.2
  intro a ha
  have h := List.mem_range.1 ha
  interval_cases a <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem everyCubeSeed {r : ℕ} (hr : r ∈ cubeSeeds) : cubeAtSeed r = true := by
  simp only [cubeSeeds,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cubeSeed1
  · exact cubeSeed8
  · exact cubeSeed27
  · exact cubeSeed64
  · exact cubeSeed83
  · exact cubeSeed125
  · exact cubeSeed183
  · exact cubeSeed216
  · exact cubeSeed239
  · exact cubeSeed246
  · exact cubeSeed265
  · exact cubeSeed274
  · exact cubeSeed330
  · exact cubeSeed372
  · exact cubeSeed391
  · exact cubeSeed398
  · exact cubeSeed463
  · exact cubeSeed482
  · exact cubeSeed512
  · exact cubeSeed638
  · exact cubeSeed645
  · exact cubeSeed664
  · exact cubeSeed729
  · exact cubeSeed818
  · exact cubeSeed911
  · exact cubeSeed1000
  · exact cubeSeed1065
  · exact cubeSeed1084
  · exact cubeSeed1091
  · exact cubeSeed1217
  · exact cubeSeed1247
  · exact cubeSeed1266
  · exact cubeSeed1331
  · exact cubeSeed1338
  · exact cubeSeed1357
  · exact cubeSeed1399
  · exact cubeSeed1455
  · exact cubeSeed1464
  · exact cubeSeed1483
  · exact cubeSeed1490
  · exact cubeSeed1513
  · exact cubeSeed1546
  · exact cubeSeed1604
  · exact cubeSeed1646
  · exact cubeSeed1665
  · exact cubeSeed1702
  · exact cubeSeed1721
  · exact cubeSeed1728

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubeEllOK_finite {d : ℕ} (hd : 200 ≤ d) (hhi : d < 4000000) :
    cubeEllOK d = true := by
  by_cases he : (cubeModuli.all fun q => Nat.powMod d ((q-1)/3) q == 1) = true
  · exact cubePart d hd hhi (everyCubeSeed (seed_of_all he))
  · have hn : (cubeModuli.all fun q => Nat.powMod d ((q-1)/3) q == 1) = false := by simpa using he
    simp [cubeEllOK, hn]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cubePrimeFinite {n d m : ℕ} (hn : 400 ≤ n) (hn4 : n < 4000000)
    (hwide : n < 2*d) (hsmall : d ≤ n) (hp : d.Prime)
    (hh : m^3 = n.factorial+d ∨ n.factorial = m^3+d) : False :=
  no_cube_prime_displacement hn hwide hp hh (cubeEllOK_finite (by omega) (by omega))

end FactorialSeparation

namespace FactorialSeparation
open Nat Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def rangeProductMod (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => (∏ i ∈ Finset.range len, (a+i)) % q
  | fuel+1, a, len =>
    if len ≤ 1 then (if len = 0 then 1 else a) % q
    else let left := len/2
         (rangeProductMod q fuel a left * rangeProductMod q fuel (a+left) (len-left)) % q

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma rangeProductMod_sound (q fuel a len : ℕ) :
    rangeProductMod q fuel a len = (∏ i ∈ Finset.range len, (a+i)) % q := by
  induction fuel generalizing a len with
  | zero => rfl
  | succ f ih =>
    rw [rangeProductMod]
    split
    · rename_i h
      interval_cases len <;> simp
    · simp only [ih, Nat.mod_mul_mod, Nat.mul_mod_mod]
      have he : len/2 + (len-len/2) = len := by omega
      have hp := Finset.prod_range_add (fun i => a+i) (len/2) (len-len/2)
      simpa only [he, Nat.add_assoc] using congrArg (fun t : ℕ => t % q) hp.symm

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma factorialModFast (q n : ℕ) :
    rangeProductMod q 14 1 n = n.factorial % q := by
  rw [rangeProductMod_sound, Nat.factorial_eq_prod_range_add_one]
  simp only [Nat.add_comm]


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def primeGroup (lo count : ℕ) : List ℕ :=
  (List.range' lo count).filter fun p => (p≤13 ∨ p.Coprime 30030)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma prime_mem_group {lo count q : ℕ} (hp : q.Prime) (hl : lo ≤ q) (hr : q < lo+count) :
    q ∈ primeGroup lo count := by
  apply List.mem_filter.2
  refine ⟨List.mem_range'.2 ⟨q-lo,by omega,by omega⟩, decide_eq_true ?_⟩
  by_cases h : q≤13
  · exact Or.inl h
  · apply Or.inr
    exact hp.coprime_iff_not_dvd.2 fun hd => h ((hp.dvd_factorial).1 (hd.trans (by decide)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def highTest (ps : List ℕ) (n f : ℕ) : Bool :=
  ps.all fun q =>
    if q ≤ n ∧ n < 2*q then
      let r := f % q^4
      r != q && ((r+q) % q^4 != 0)
    else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def highSweep (ps : List ℕ) (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, f => f+1
  | k+1, n, f =>
    if highTest ps n f then
      highSweep ps modulus k (n+1) ((n+1)*f % modulus)
    else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def HighWindow (ps : List ℕ) (modulus lo hi f g : ℕ) : Prop :=
  lo.factorial % modulus = f →
    hi.factorial % modulus = g ∧
    ∀ n q : ℕ, lo ≤ n → n < hi → q ∈ ps → q ≤ n → n < 2*q →
      (n.factorial % modulus) % q^4 ≠ q ∧
        (((n.factorial % modulus) % q^4 + q) % q^4 ≠ 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma highJoin {ps : List ℕ} {M lo mid hi f g t : ℕ}
    (hL : HighWindow ps M lo mid f g) (hR : HighWindow ps M mid hi g t) :
    HighWindow ps M lo hi f t := by
  intro hf
  have hh := hL hf
  have hs := hR hh.1
  exact ⟨hs.1, fun n q hn hhi hq hqn hnq =>
    if hm : n < mid then hh.2 n q hn hm hq hqn hnq else hs.2 n q (by omega) hhi hq hqn hnq⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma highWindowOfSweep {ps : List ℕ} {M count lo f g : ℕ}
    (hc : highSweep ps M count lo f = g+1) : HighWindow ps M lo (lo+count) f g := by
  induction count generalizing lo f with
  | zero =>
    simp only [highSweep,Nat.succ.injEq] at hc
    intro hf
    exact ⟨by simpa [hc] using hf,by omega⟩
  | succ k ih =>
    rw [highSweep] at hc
    split at hc
    next h =>
      intro hf
      have hnext : (lo+1).factorial % M = (lo+1)*f % M := by
        rw [Nat.factorial_succ, ← hf, Nat.mul_mod_mod]
      have hh := ih hc hnext
      rw [show lo+(k+1)=lo+1+k by omega]
      refine ⟨hh.1,?_⟩
      intro n q hn hhi hq hqn hnq
      rcases eq_or_lt_of_le hn with rfl|hn'
      · have ht := List.all_eq_true.1 h q hq
        rw [← hf] at ht
        simpa only [hq, hqn, hnq, true_and, if_true, Bool.and_eq_true, bne_iff_ne] using ht
      · exact hh.2 n q (by omega) hhi hq hqn hnq
    next h => omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma highGroup_sound {ps : List ℕ} {M lo hi f g n m k q : ℕ}
    (h : HighWindow ps M lo hi f g) (hM : M = (ps.map fun r => r^4).prod)
    (hf : lo.factorial % M=f) (hn : lo≤n) (hhi : n<hi) (hqp : q.Prime) (hq : q∈ps)
    (hqN : q≤n) (hnP : n<2*q) (hk : 4≤k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False := by
  have hdM : q^4 ∣ M := by
    rw [hM]
    exact List.dvd_prod (List.mem_map.2 ⟨q,hq,rfl⟩)
  obtain ⟨h₀,h₁⟩ := (h hf).2 n q hn hhi hq hqN hnP
  rw [Nat.mod_mod_of_dvd _ hdM] at h₀ h₁
  have hdiv := Nat.dvd_factorial hqp.pos hqN
  have hpm : q ∣ m := hqp.dvd_of_dvd_pow (by
    rcases he with h|h
    · rw [h]; exact Nat.dvd_add hdiv (dvd_refl _)
    · rw [show m^k=n.factorial-q by omega]; exact Nat.dvd_sub hdiv (dvd_refl _))
  have hkmod : m^k % q^4=0 :=
    Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow q hk).trans (pow_dvd_pow_of_dvd hpm k))
  have hsmall : q < q^4 := by
    have he' := Nat.pow_lt_pow_right hqp.one_lt (by decide : 1<4)
    simpa using he'
  rcases he with h|h
  · rw [h,Nat.add_mod] at hkmod
    exact h₁ (by simpa only [Nat.mod_eq_of_lt hsmall] using hkmod)
  · rw [h,Nat.add_mod,hkmod,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hsmall] at h₀
    exact h₀ rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps5 := primeGroup 5 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M5 : ℕ := 6160264821280376789816235860429115379171320927110422317416737283910079301934627026018356747641393591921933375301811280756863561486659364182090849607920181622209832569115913674133490237192939987250148531907951424998981001799245332151794356070737948656594128574873600000000
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM5 : M5 = (ps5.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed5 : (5:ℕ).factorial % M5 = 120 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_5 : HighWindow ps5 M5 5 69 120 171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_69 : HighWindow ps5 M5 69 133 171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000 14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000000 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_133 : HighWindow ps5 M5 133 197 14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000000 1773521538428018043673902768472952426201106892102824670019889808344826579507385809129516653519275065736538132900935729215030264189357459704038575090441519148011176511570510801667488331639590485438274869742234278525673543530389719167203766022987806263047232893747200000000 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_197 : HighWindow ps5 M5 197 261 1773521538428018043673902768472952426201106892102824670019889808344826579507385809129516653519275065736538132900935729215030264189357459704038575090441519148011176511570510801667488331639590485438274869742234278525673543530389719167203766022987806263047232893747200000000 3330321162247774630088456182508182923621012169188041306686010628329386087251037247276688150428474607939450566995789063190940713920034199944462943904093816030645427404525071685401655955414582104532165130133809681786643372664017369804076829982669694792477859486105600000000 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_261 : HighWindow ps5 M5 261 325 3330321162247774630088456182508182923621012169188041306686010628329386087251037247276688150428474607939450566995789063190940713920034199944462943904093816030645427404525071685401655955414582104532165130133809681786643372664017369804076829982669694792477859486105600000000 3760094603194481310769474827858773853783769158651765067183415894609205166549608445817103179976803169257344991963976561982897374148409372309869645976565336081276147239050300821159793324864165308994674981372726747334033479814051672512928794301703532321347754314956800000000 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB5_325 : HighWindow ps5 M5 325 330 3760094603194481310769474827858773853783769158651765067183415894609205166549608445817103179976803169257344991963976561982897374148409372309869645976565336081276147239050300821159793324864165308994674981372726747334033479814051672512928794301703532321347754314956800000000 4312078505788275409396576578613320926823887940549759852171645074215264621534850629552112264285369888788860787639179582478966633571609204122945608502163633164821771957762520434390442926789339427005497813600934546994380078974507101693524196353764948318736703763251200000000 :=
  highWindowOfSweep (count:=5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion5 {n m k q : ℕ} (hlo : 5 ≤ q) (hhi : q < 165)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin highB5_5 (highJoin highB5_69 highB5_133)) (highJoin highB5_197 (highJoin highB5_261 highB5_325))) hM5 highSeed5
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps165 := primeGroup 165 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M165 : ℕ := 9651679212038182481196942070400476949659918296126699911288995539600463617731692830213283130852895023924457903445277125866063223594486865570366373165838552073075221766787366622064192073822681838590882778638769818217594383561721102281810829653607741913306881339818729210661066897017069361
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM165 : M165 = (ps165.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed165 : (165:ℕ).factorial % M165 = 4258679433185104816474913144108475652848007577588202603590970112533686267581254181994992058487997573644677413342882566927528343161001422119173310332138887514079375186673259344953680543707939799953278010777562076971600365152786519636967648804865253589069554424792256063779290768321469631 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_165 : HighWindow ps165 M165 165 229 4258679433185104816474913144108475652848007577588202603590970112533686267581254181994992058487997573644677413342882566927528343161001422119173310332138887514079375186673259344953680543707939799953278010777562076971600365152786519636967648804865253589069554424792256063779290768321469631 2565901974254202405293050182719963110395140022542671430104954248711562271360469743776135095767740534240626107204585799787119303137297363248074815919589026238614460524281002621826522413059679843965828740845813487018912042944566744194308462722523384249042530355174117806984080101133063119 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_229 : HighWindow ps165 M165 229 293 2565901974254202405293050182719963110395140022542671430104954248711562271360469743776135095767740534240626107204585799787119303137297363248074815919589026238614460524281002621826522413059679843965828740845813487018912042944566744194308462722523384249042530355174117806984080101133063119 9339098861194360730909927908647301377867376983720813518963928188492036606751696942125462139300335781403039049556529428946580785835856433687705869861240197261643560276399721768099993583649829703161264038992494104997109390059049008609526081716521671038851079410109447753966441631154159875 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_293 : HighWindow ps165 M165 293 357 9339098861194360730909927908647301377867376983720813518963928188492036606751696942125462139300335781403039049556529428946580785835856433687705869861240197261643560276399721768099993583649829703161264038992494104997109390059049008609526081716521671038851079410109447753966441631154159875 6711855762131559569065058849042817547612327075613616925846558469312932045772551069715385827449400850663102796060087687864732726972714817775881333274574046746960300530534942270619580818681335896472438765876383617258965736076970601012557551076054585261893103660896923319348226469074073233 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_357 : HighWindow ps165 M165 357 421 6711855762131559569065058849042817547612327075613616925846558469312932045772551069715385827449400850663102796060087687864732726972714817775881333274574046746960300530534942270619580818681335896472438765876383617258965736076970601012557551076054585261893103660896923319348226469074073233 5299605722126408683921964794407729612286074753635367751707657026331066887278624955823374547191847260683311327905486174559677188861621705433874500599639913974808800673805584239731161208760570639992505608570641980299302866421238465737738209004574466022909600336789287733892351875661556714 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_421 : HighWindow ps165 M165 421 485 5299605722126408683921964794407729612286074753635367751707657026331066887278624955823374547191847260683311327905486174559677188861621705433874500599639913974808800673805584239731161208760570639992505608570641980299302866421238465737738209004574466022909600336789287733892351875661556714 9237625790844117134014676668997832207346265668252856705783480044616681749605652456834989780894436951092178179300916851550744866891593757016566888343963942952382758227671823353170815813633996901593509187851713707193167964714050088320278886922626101041999392636409840894285908422749109531 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_485 : HighWindow ps165 M165 485 549 9237625790844117134014676668997832207346265668252856705783480044616681749605652456834989780894436951092178179300916851550744866891593757016566888343963942952382758227671823353170815813633996901593509187851713707193167964714050088320278886922626101041999392636409840894285908422749109531 7145558287735095247154775085699000399964352316323583327252955721062227038527440880975935478424230151208922986232189142925199484907140343561815775303448284636061967780656044796224532284597923531040077313246422306286411893356698674654383838974162542574781391548770024572156535057916954786 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_549 : HighWindow ps165 M165 549 613 7145558287735095247154775085699000399964352316323583327252955721062227038527440880975935478424230151208922986232189142925199484907140343561815775303448284636061967780656044796224532284597923531040077313246422306286411893356698674654383838974162542574781391548770024572156535057916954786 5865235961561450615370291450549610090393187222036059082109146711463020196602400499853129981746296103320644551318028405416685511196663082070981205050572760766525757115823900184248829867730865997660317441422958394546648016375474895116591639640495395998021492884320586557685906866620889695 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB165_613 : HighWindow ps165 M165 613 650 5865235961561450615370291450549610090393187222036059082109146711463020196602400499853129981746296103320644551318028405416685511196663082070981205050572760766525757115823900184248829867730865997660317441422958394546648016375474895116591639640495395998021492884320586557685906866620889695 7896349640848601299073518129539218404327053443782195812438755844767848809714827798388001976097013333157164157274229273828068824731848169368995468814876740645199539025776944547429536531868635092416528903273266492121207361862712650398606621899654059943524550473964847961176285243676843825 :=
  highWindowOfSweep (count:=37) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion165 {n m k q : ℕ} (hlo : 165 ≤ q) (hhi : q < 325)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin (highJoin highB165_165 highB165_229) (highJoin highB165_293 highB165_357)) (highJoin (highJoin highB165_421 highB165_485) (highJoin highB165_549 highB165_613))) hM165 highSeed165
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps325 := primeGroup 325 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M325 : ℕ := 123474590459149218748561157444791655423596840782334188247532022900545058526253595382531513565629629129552438901720328069856721444275033900836739923839462785670945909434799621769152991966516309656349925286426640291729789640961573119878323301623120247851489697953300211925278950999224219522312804887617681
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM325 : M325 = (ps325.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed325 : (325:ℕ).factorial % M325 = 24046642553687794915745533917449578861093873043637263892235687915842766959726562347345617842780036567750334887008426698333469511647174620315837834719782346279176677080231940295223135100407810849424134610068198221536721789384691276964096781198286399103146514400639525653571861946971634849166625494620508 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_325 : HighWindow ps325 M325 325 389 24046642553687794915745533917449578861093873043637263892235687915842766959726562347345617842780036567750334887008426698333469511647174620315837834719782346279176677080231940295223135100407810849424134610068198221536721789384691276964096781198286399103146514400639525653571861946971634849166625494620508 15077320193191809252567968421480141446522613085445380951030770079888264053013205676212507031279749527735511483506929237910047604898981708036658754479816913145386000520243518995543422243827189373840876564531128341552661746359585741424241805535450216949004928126073082523511870092984916224575246311413803 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_389 : HighWindow ps325 M325 389 453 15077320193191809252567968421480141446522613085445380951030770079888264053013205676212507031279749527735511483506929237910047604898981708036658754479816913145386000520243518995543422243827189373840876564531128341552661746359585741424241805535450216949004928126073082523511870092984916224575246311413803 75522202905794806075285366721893370235739928787310130877573785619598982585438795611882101404152746008733992859924004253447382260003100385469416539396626129999702051591357567016706843649123190315225854237563740648045310855215748803546314913921740678353677527563260717537863786466169113022987998286015586 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_453 : HighWindow ps325 M325 453 517 75522202905794806075285366721893370235739928787310130877573785619598982585438795611882101404152746008733992859924004253447382260003100385469416539396626129999702051591357567016706843649123190315225854237563740648045310855215748803546314913921740678353677527563260717537863786466169113022987998286015586 62447179002262883320175854542166840840812582579532638611355467685974513570160591549771046924978033478960366020913977919459168411602689283856835336248424715081277455642108369178730706644591330386383429069539085389675102771678333222799571228594764463693259572912138059375851098534451170467237712736555315 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_517 : HighWindow ps325 M325 517 581 62447179002262883320175854542166840840812582579532638611355467685974513570160591549771046924978033478960366020913977919459168411602689283856835336248424715081277455642108369178730706644591330386383429069539085389675102771678333222799571228594764463693259572912138059375851098534451170467237712736555315 78862141619734128696443766226639908990550321898614758497239067327906892071583529705453217293774669601291474155205122941525449929016664538584727886692486848877333226884828970319951255538223652559167184488171985378225422609617338431120353388104935549288187207998619250928267964613344696165026116935468915 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_581 : HighWindow ps325 M325 581 645 78862141619734128696443766226639908990550321898614758497239067327906892071583529705453217293774669601291474155205122941525449929016664538584727886692486848877333226884828970319951255538223652559167184488171985378225422609617338431120353388104935549288187207998619250928267964613344696165026116935468915 69292493617359019854812571520877738014988818877656191708488593321692013719628733843339044439403682152893285909691017208889583699104070670109454881816620614708685521629477951296845291429738313599460325020349693972549177733477205503205381999425792656398300019381032818130102544024399803253225211643650254 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_645 : HighWindow ps325 M325 645 709 69292493617359019854812571520877738014988818877656191708488593321692013719628733843339044439403682152893285909691017208889583699104070670109454881816620614708685521629477951296845291429738313599460325020349693972549177733477205503205381999425792656398300019381032818130102544024399803253225211643650254 102522267442033665606572535091272680724609501592433963796658796425512147254180898636028002510778672670901204718049647481939209445405994237392659789528382881114009293155620247908851389092064394207362617375760372488450541214163942538381355460659638678841606738039354114515644226153992428568635949934298280 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_709 : HighWindow ps325 M325 709 773 102522267442033665606572535091272680724609501592433963796658796425512147254180898636028002510778672670901204718049647481939209445405994237392659789528382881114009293155620247908851389092064394207362617375760372488450541214163942538381355460659638678841606738039354114515644226153992428568635949934298280 73871194069376861710700897347187409805320748265635800353470896945104692143039320472086471840654944425337374140257564752082511232469708318095338036119933697418034021597870077338022878304433375898034306173155500258783415052144656844165879241236162840754119309635482901352182839763476068060961176827569061 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_773 : HighWindow ps325 M325 773 837 73871194069376861710700897347187409805320748265635800353470896945104692143039320472086471840654944425337374140257564752082511232469708318095338036119933697418034021597870077338022878304433375898034306173155500258783415052144656844165879241236162840754119309635482901352182839763476068060961176827569061 20113735489794731850489906807323411645943277500513517031146386099581553865440682448458206577969453295779504882009965242424275403871732480312458037796027045898333869640556963452811517440269675506150749234175860654762084446048950115762099781274408965181969549422361298299142015385983006171813580081991221 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_837 : HighWindow ps325 M325 837 901 20113735489794731850489906807323411645943277500513517031146386099581553865440682448458206577969453295779504882009965242424275403871732480312458037796027045898333869640556963452811517440269675506150749234175860654762084446048950115762099781274408965181969549422361298299142015385983006171813580081991221 68333074146054211911000955234502996626577239302914848305346869189074697191516743376549708136998289628193904697208850234923086563427612188025900836044344910796731999469164287714562689145539413233369205870457352544482739878327003458930141991543036970390503912691485565219877549319587901872337745306359235 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_901 : HighWindow ps325 M325 901 965 68333074146054211911000955234502996626577239302914848305346869189074697191516743376549708136998289628193904697208850234923086563427612188025900836044344910796731999469164287714562689145539413233369205870457352544482739878327003458930141991543036970390503912691485565219877549319587901872337745306359235 47321618067303527120297091641387975238687238738389163389384267516273461248966635518506775498924236387204091410369075438191849154598021764012657721708036328306215022695135446441506206567404439435234117491686301957473489779035368223896530119864985920350111606548884208022519874904441169575972276320188488 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB325_965 : HighWindow ps325 M325 965 970 47321618067303527120297091641387975238687238738389163389384267516273461248966635518506775498924236387204091410369075438191849154598021764012657721708036328306215022695135446441506206567404439435234117491686301957473489779035368223896530119864985920350111606548884208022519874904441169575972276320188488 94960253064930242215269704676513550483076892582263057778405490231352078208943131690057480071009657010123889378335404982836188799522530580606279666908576866221282098298903847539880286566190434994170772924745749232097805041978306934750036732828111838688450426604483306944911795549450902433155354482748768 :=
  highWindowOfSweep (count:=5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion325 {n m k q : ℕ} (hlo : 325 ≤ q) (hhi : q < 485)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin (highJoin highB325_325 highB325_389) (highJoin highB325_453 (highJoin highB325_517 highB325_581))) (highJoin (highJoin highB325_645 (highJoin highB325_709 highB325_773)) (highJoin highB325_837 (highJoin highB325_901 highB325_965)))) hM325 highSeed325
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps485 := primeGroup 485 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M485 : ℕ := 125379603160490233049908061475126184382129094298029529703952528092033653425753826483920335133691152930972051922046573790456647933195999101962309583369866304990207509276632969822876414955084794400937906640998604302581218514426848491195816716914144131992472160471166810215992212331107639554092944865466358446176815473469663391684040743015790401
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM485 : M485 = (ps485.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed485 : (485:ℕ).factorial % M485 = 31151051095549011377213540372686007601580192086093336364019553321703279901091222151253246557039464587024285649859967550913403906918299436909138716982332523808965581405824798920337601806652351454063932438551004441157391935484139197830750965805660986451640634574344885423214491869458519050477521661769484248139735684513046645623075881666503000 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_485 : HighWindow ps485 M485 485 549 31151051095549011377213540372686007601580192086093336364019553321703279901091222151253246557039464587024285649859967550913403906918299436909138716982332523808965581405824798920337601806652351454063932438551004441157391935484139197830750965805660986451640634574344885423214491869458519050477521661769484248139735684513046645623075881666503000 99100398440186542084280760719502158188825349734946780854624787659756277393423188572257802765131917448032396252655863624596200289743179456253462411089706192744702818687918449091246802310963611143994008126042972404350803986680081295966750207526976959115084795556066739866805228915935693117068836186425441051603674437519208590439753939824386662 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_549 : HighWindow ps485 M485 549 613 99100398440186542084280760719502158188825349734946780854624787659756277393423188572257802765131917448032396252655863624596200289743179456253462411089706192744702818687918449091246802310963611143994008126042972404350803986680081295966750207526976959115084795556066739866805228915935693117068836186425441051603674437519208590439753939824386662 46834976861789128526706383901861111304647709013657994087375769891100708891558285026903350968552587066728051160364773284672423391863395916496408725758123397089289588507045403870533475346622655319497915409662066134211149496928055753947084144223429551131738902529999934909699038875131393918888579950710353894272767213229099504877435150913075991 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_613 : HighWindow ps485 M485 613 677 46834976861789128526706383901861111304647709013657994087375769891100708891558285026903350968552587066728051160364773284672423391863395916496408725758123397089289588507045403870533475346622655319497915409662066134211149496928055753947084144223429551131738902529999934909699038875131393918888579950710353894272767213229099504877435150913075991 9818911818410313049180108522896386071337180115877056609458589317932527231361499794158032769293954913802557064927107585525140015167452207805422844730817096811162587325071754257901745503975492474394190232473191713667066417788864623709093851741155713966178282658374962484236929918203488968762584425915081161438886992640158504112908319386371631 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_677 : HighWindow ps485 M485 677 741 9818911818410313049180108522896386071337180115877056609458589317932527231361499794158032769293954913802557064927107585525140015167452207805422844730817096811162587325071754257901745503975492474394190232473191713667066417788864623709093851741155713966178282658374962484236929918203488968762584425915081161438886992640158504112908319386371631 82029838388334351159740717467710996325733859676812347597619015162703763285421638622642103919475463368246625760070241953328070329893217534094947874552853108842915060848098597645984542884780404596223648236725615263251265507979482585414816313555257958930734512896002925958014766521026789741984468271069409465131612089351853523232357479027225170 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_741 : HighWindow ps485 M485 741 805 82029838388334351159740717467710996325733859676812347597619015162703763285421638622642103919475463368246625760070241953328070329893217534094947874552853108842915060848098597645984542884780404596223648236725615263251265507979482585414816313555257958930734512896002925958014766521026789741984468271069409465131612089351853523232357479027225170 84964778899124396361902401053307053612122847329244038932921950912197428819009031092749680955436443957067766608409020607833821658189177983413881494580959517175833322281281936079819565559061789496555932438886516806488636132613852120606861474894852609800640211159393175211894662284755517446588231777870055630523326905513578929248208758098130509 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_805 : HighWindow ps485 M485 805 869 84964778899124396361902401053307053612122847329244038932921950912197428819009031092749680955436443957067766608409020607833821658189177983413881494580959517175833322281281936079819565559061789496555932438886516806488636132613852120606861474894852609800640211159393175211894662284755517446588231777870055630523326905513578929248208758098130509 63068083318449541507695072393541736177542699442197417463210516757518608030061303961049294636141294981838255353880322221705053778747978613788224108440235749436862056462466537147518693451368817829148939263544440167416970562208343444503053808937393562379753834899967470665013134117740394494318616964249371102874875059950916563298783118368607294 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_869 : HighWindow ps485 M485 869 933 63068083318449541507695072393541736177542699442197417463210516757518608030061303961049294636141294981838255353880322221705053778747978613788224108440235749436862056462466537147518693451368817829148939263544440167416970562208343444503053808937393562379753834899967470665013134117740394494318616964249371102874875059950916563298783118368607294 18482959290130247931823120614809399733466046955635879939333106847301560671402085122383268154275549082970065880217551336011956849538387013645938264073930628797155832125655758433139232743726751427953923208186681131417288213543932263460513539018882207576808002269558510706125289638496450686286899041055680547676804731368357834174852993215430784 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_933 : HighWindow ps485 M485 933 997 18482959290130247931823120614809399733466046955635879939333106847301560671402085122383268154275549082970065880217551336011956849538387013645938264073930628797155832125655758433139232743726751427953923208186681131417288213543932263460513539018882207576808002269558510706125289638496450686286899041055680547676804731368357834174852993215430784 122677217825877271544162316837138344547004990452144351772646693260412336554764435269271101217671662453231974323143880601630723224739175222444983117587507983781612207996205851466640076723071542844046400756645085256227351859232115736574631393448917944955600986223673635971142584047169647587297986721024477695353592402477135905966843167686750391 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_997 : HighWindow ps485 M485 997 1061 122677217825877271544162316837138344547004990452144351772646693260412336554764435269271101217671662453231974323143880601630723224739175222444983117587507983781612207996205851466640076723071542844046400756645085256227351859232115736574631393448917944955600986223673635971142584047169647587297986721024477695353592402477135905966843167686750391 61954002256323927748164436851257015793998837242979949084916905896389647566462022551082842746270975860471123037224693928650786988417811344413723663698534655087100819180511496256315981887470974601125775319601665873728921749566505080871675313530911263089926127671733795054694905330665712594390212122631250563718229821847418946553450412305556835 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_1061 : HighWindow ps485 M485 1061 1125 61954002256323927748164436851257015793998837242979949084916905896389647566462022551082842746270975860471123037224693928650786988417811344413723663698534655087100819180511496256315981887470974601125775319601665873728921749566505080871675313530911263089926127671733795054694905330665712594390212122631250563718229821847418946553450412305556835 79668670223171892143176302649988791130223833491350673453628823026241914072155836500711246455079941959303973829971049892855395555651588070390092404627937790610243166789024507736891440482892140226188999661854971255715079885454646500817077770917247737854007626296209647238882828776184835744739710144088456053523961916251790713935910246874860271 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_1125 : HighWindow ps485 M485 1125 1189 79668670223171892143176302649988791130223833491350673453628823026241914072155836500711246455079941959303973829971049892855395555651588070390092404627937790610243166789024507736891440482892140226188999661854971255715079885454646500817077770917247737854007626296209647238882828776184835744739710144088456053523961916251790713935910246874860271 123991146065414196252474082672014175512186339482417100435358068873832210021474499755418224318992271332640221331824831262498011272396031178361339379631300419444963819233159314428016044920993853797191470092441386510716567431042760986173726339930600296680656552972491026923756571917752972639959771642289389901181490905906612723240919200555236208 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_1189 : HighWindow ps485 M485 1189 1253 123991146065414196252474082672014175512186339482417100435358068873832210021474499755418224318992271332640221331824831262498011272396031178361339379631300419444963819233159314428016044920993853797191470092441386510716567431042760986173726339930600296680656552972491026923756571917752972639959771642289389901181490905906612723240919200555236208 44180957507175450877361070080762724283657216139247531977390335868938101468752013284392690498555607980468195747348870346360486701459224382288682486864568235017067054638931981589500733169392074553984048314324273017131680504252102252503572463250142346761549598785290865787928569899782209115074552038843097577097305023107564068430745515932673980 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB485_1253 : HighWindow ps485 M485 1253 1290 44180957507175450877361070080762724283657216139247531977390335868938101468752013284392690498555607980468195747348870346360486701459224382288682486864568235017067054638931981589500733169392074553984048314324273017131680504252102252503572463250142346761549598785290865787928569899782209115074552038843097577097305023107564068430745515932673980 83277001566374549631726160712125677748379508646346810347077885235474599988912725201566470924840435359445135595814224945512703745021435850325040103671764051815676851098213195283591829697998928083572498483914779786757014720763845629058691954510034425446560105427261865383737079740704258308820616308546849113161280873310821528694497957199752248 :=
  highWindowOfSweep (count:=37) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion485 {n m k q : ℕ} (hlo : 485 ≤ q) (hhi : q < 645)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin (highJoin highB485_485 (highJoin highB485_549 highB485_613)) (highJoin highB485_677 (highJoin highB485_741 highB485_805))) (highJoin (highJoin highB485_869 (highJoin highB485_933 highB485_997)) (highJoin (highJoin highB485_1061 highB485_1125) (highJoin highB485_1189 highB485_1253)))) hM485 highSeed485
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps645 := primeGroup 645 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M645 : ℕ := 25080960893679703233738165940092937399181398599689479911810567913101696822566239976171946778344909429162024994276050858131964428049111441478640883279777615427467677179054877707053721212738189773521651434055364651812676377784179680282696659213365614532845598617963155859938812885811609390046440924377650473078746346536342922610200881
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM645 : M645 = (ps645.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed645 : (645:ℕ).factorial % M645 = 10062784655529883634390239670476772758733965936126243001021354332625279459234617835099881483318328282413549425306245029165294261197956479252492435659513972959281740314950157923213429255132360250323264784823887144833782413400225105180037255278289909077662009003348494599691939825559667484985047919984767033187623535321698375583337278 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_645 : HighWindow ps645 M645 645 709 10062784655529883634390239670476772758733965936126243001021354332625279459234617835099881483318328282413549425306245029165294261197956479252492435659513972959281740314950157923213429255132360250323264784823887144833782413400225105180037255278289909077662009003348494599691939825559667484985047919984767033187623535321698375583337278 14664423626304301752827654583305134334478083538254128850311305174335316229893773644073104943698913129668818206851543116182480291266870516281892669251270906314770844468755531960343677557159156588959837472230356039471744727566096434446624586547127036201269906680993055065631820091684915893967667413644193057777006222500042272892943154 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_709 : HighWindow ps645 M645 709 773 14664423626304301752827654583305134334478083538254128850311305174335316229893773644073104943698913129668818206851543116182480291266870516281892669251270906314770844468755531960343677557159156588959837472230356039471744727566096434446624586547127036201269906680993055065631820091684915893967667413644193057777006222500042272892943154 21265938082255449092524011379773684960846981092303255424990327614762422690567287300168132343356954028739058157514543508405213864759643858335858119551591442370158447552662608324936757978550360917413029670340635274164599964365700297571576372783298933521508651917757247125874698434263891567612212918948993015041616468315493925427727044 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_773 : HighWindow ps645 M645 773 837 21265938082255449092524011379773684960846981092303255424990327614762422690567287300168132343356954028739058157514543508405213864759643858335858119551591442370158447552662608324936757978550360917413029670340635274164599964365700297571576372783298933521508651917757247125874698434263891567612212918948993015041616468315493925427727044 19792787102948642760533097470206006368585037661880462995698433339978231821456377509393669393592228698199721791530254455551977888350039241767531651388496430958871666628774588589052063560393340589266182581585370673937808978559369205458042749474987359755340062553580951249741007834119246835061456819112903887390714528912910929515814383 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_837 : HighWindow ps645 M645 837 901 19792787102948642760533097470206006368585037661880462995698433339978231821456377509393669393592228698199721791530254455551977888350039241767531651388496430958871666628774588589052063560393340589266182581585370673937808978559369205458042749474987359755340062553580951249741007834119246835061456819112903887390714528912910929515814383 20660672318326552435765987366363327892697249297987873266358943062615624997112457957364139223451225846511715363807374355189637015675996563568425140364445530653068214611851096470055251325583269346877149252137924326276464771797402538691641699945424011399185778036545469931373026479666125423484423632867712836828372470494277848183878475 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_901 : HighWindow ps645 M645 901 965 20660672318326552435765987366363327892697249297987873266358943062615624997112457957364139223451225846511715363807374355189637015675996563568425140364445530653068214611851096470055251325583269346877149252137924326276464771797402538691641699945424011399185778036545469931373026479666125423484423632867712836828372470494277848183878475 13078454539309344178308857992218302021041950748104196635976289700139577111632189323440694840938664883964012534278041880292224377203205796945195531922683567171554485828886331186278219185304670340595181473744786387838271652049667948764535721117352036707090901331393758639140916277737028000951641551709692712813671183461388372197114506 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_965 : HighWindow ps645 M645 965 1029 13078454539309344178308857992218302021041950748104196635976289700139577111632189323440694840938664883964012534278041880292224377203205796945195531922683567171554485828886331186278219185304670340595181473744786387838271652049667948764535721117352036707090901331393758639140916277737028000951641551709692712813671183461388372197114506 4432290560688063416479643987366831776809871925015094317498014756954244799160132633329140744259443746531039273183214917266281583048432294671316871952009982728345348831507144753786181722056397045598687756382027186038602181882303813019691422856003358089993061065677607716121831083568947516238593341887399753672138738642763891695803083 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1029 : HighWindow ps645 M645 1029 1093 4432290560688063416479643987366831776809871925015094317498014756954244799160132633329140744259443746531039273183214917266281583048432294671316871952009982728345348831507144753786181722056397045598687756382027186038602181882303813019691422856003358089993061065677607716121831083568947516238593341887399753672138738642763891695803083 18071400087425334700639080168339038649736782160978176557438373558936975040766696424145540428760267163792716769416052244477469864032938931045146333079630437534229310585261967631176520966414762832761226183496986992352077534222795830920821344424957948576406417802488951284085994489849557337299439202510878455594742403654312843062424806 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1093 : HighWindow ps645 M645 1093 1157 18071400087425334700639080168339038649736782160978176557438373558936975040766696424145540428760267163792716769416052244477469864032938931045146333079630437534229310585261967631176520966414762832761226183496986992352077534222795830920821344424957948576406417802488951284085994489849557337299439202510878455594742403654312843062424806 20583274937617724576520658290298680609476065172757523107703411355162389171444452609042637026446606281640858922398812654884920176798409375682103788735888709000832223331788028959130421568564051924752130164082551285158910576856675883813888092852571616268761961997157647646576411769362219681189225288461176779105292632102230699941891879 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1157 : HighWindow ps645 M645 1157 1221 20583274937617724576520658290298680609476065172757523107703411355162389171444452609042637026446606281640858922398812654884920176798409375682103788735888709000832223331788028959130421568564051924752130164082551285158910576856675883813888092852571616268761961997157647646576411769362219681189225288461176779105292632102230699941891879 13136869538708885898688266418084174572955761665189623451350532765237449106098553654217463227121559881973768596313505648446482436153541808797786555304952743731149756094483899511692537271042206309051626231911944812116631012777402364024545267457731158175378515704001002588144708132640999957985200489733897930993120528719402643412944245 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1221 : HighWindow ps645 M645 1221 1285 13136869538708885898688266418084174572955761665189623451350532765237449106098553654217463227121559881973768596313505648446482436153541808797786555304952743731149756094483899511692537271042206309051626231911944812116631012777402364024545267457731158175378515704001002588144708132640999957985200489733897930993120528719402643412944245 9288944323493704844132122789203521742674009192385247680053422464368929296496128384295578519404920061433784139198333039832998611829319398092471449308555059621992800777475528226498795309060324376761140578945105061792541876927267019291800037210449034153905161909699380207930665555396316057278081329935754937327158532130865365737899950 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1285 : HighWindow ps645 M645 1285 1349 9288944323493704844132122789203521742674009192385247680053422464368929296496128384295578519404920061433784139198333039832998611829319398092471449308555059621992800777475528226498795309060324376761140578945105061792541876927267019291800037210449034153905161909699380207930665555396316057278081329935754937327158532130865365737899950 20884471498712312892735875210660832989587887083307177025334930835173222596191018588651378119165164177368362218961924972564519580975005880200537147976811979756591805468897830451725470346409246074871072310036268641167926392381685104413519242726210222827232515154693105238066921925710914017990077221599757646835070454903784637922637907 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1349 : HighWindow ps645 M645 1349 1413 20884471498712312892735875210660832989587887083307177025334930835173222596191018588651378119165164177368362218961924972564519580975005880200537147976811979756591805468897830451725470346409246074871072310036268641167926392381685104413519242726210222827232515154693105238066921925710914017990077221599757646835070454903784637922637907 14190945552793025412965706749775050999497550866807662784503234189809621924912522706409527940418893923007531510266062967625846598450709164410900883507629320401233404804460977116142833859671464784177547823078078268972888313359677692512418953099862806124971551012267084578266282919021921140187129105749357876843128875879908453930378378 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1413 : HighWindow ps645 M645 1413 1477 14190945552793025412965706749775050999497550866807662784503234189809621924912522706409527940418893923007531510266062967625846598450709164410900883507629320401233404804460977116142833859671464784177547823078078268972888313359677692512418953099862806124971551012267084578266282919021921140187129105749357876843128875879908453930378378 15719916722558721219527185688838767958535275929625731083694444435696843276136789122545455175870101286468583025651230563886518369242524469751268765208473875108847216766366676152450414014009457136198840194719349498102786311457872345555370475577293142120134642117782401162034409643506186801207032638953727920803090466058779302798718524 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1477 : HighWindow ps645 M645 1477 1541 15719916722558721219527185688838767958535275929625731083694444435696843276136789122545455175870101286468583025651230563886518369242524469751268765208473875108847216766366676152450414014009457136198840194719349498102786311457872345555370475577293142120134642117782401162034409643506186801207032638953727920803090466058779302798718524 9012910782485204162027778695947742624149143070602670961383478482812507824999100262110836376353104844477810619207207214206387060479455040243038827566917919977215493877302637025724732578984916779021600287863980647187430401983255630912807602453584976951104395131810126744300305679551093247770697580285823754760714632407020373786409268 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1541 : HighWindow ps645 M645 1541 1605 9012910782485204162027778695947742624149143070602670961383478482812507824999100262110836376353104844477810619207207214206387060479455040243038827566917919977215493877302637025724732578984916779021600287863980647187430401983255630912807602453584976951104395131810126744300305679551093247770697580285823754760714632407020373786409268 22419670070796414447327984569773708132251669532544263457200761192726390396644997344379772889000673535741552155953918376233043138834133238343640699663123135134491762958595646164385780223626051618431774465781762696164193689984055694343969508129269915226597654498022181164269923817663453828685324388476910372045137312968599178483750352 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB645_1605 : HighWindow ps645 M645 1605 1610 22419670070796414447327984569773708132251669532544263457200761192726390396644997344379772889000673535741552155953918376233043138834133238343640699663123135134491762958595646164385780223626051618431774465781762696164193689984055694343969508129269915226597654498022181164269923817663453828685324388476910372045137312968599178483750352 6495877936128224735533572206830801292182903948060798263419472529847590518895223243537712267135333947500189940085081512736860614263651879182820814431138074750873746423147094814981133855835864862486328455945793759742032765257602165230351669223599595694776797255822779524783282222573587002558424314157812545398985203320577920106240874 :=
  highWindowOfSweep (count:=5) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion645 {n m k q : ℕ} (hlo : 645 ≤ q) (hhi : q < 805)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin (highJoin (highJoin highB645_645 highB645_709) (highJoin highB645_773 highB645_837)) (highJoin (highJoin highB645_901 highB645_965) (highJoin highB645_1029 highB645_1093))) (highJoin (highJoin (highJoin highB645_1157 highB645_1221) (highJoin highB645_1285 highB645_1349)) (highJoin (highJoin highB645_1413 highB645_1477) (highJoin highB645_1541 highB645_1605)))) hM645 highSeed645
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps805 := primeGroup 805 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M805 : ℕ := 104785815777977951046627589043254801001575274450908593534068003603303784511698646042923905119306934055729640274049525824935041617449546033125669306504929827455339689597359604253358373585312948529352027003093004010959531111128396216159112003890819933894204206778359622171218720483918301820783614115513034573400225104592058854359443466021022347518407355866185366112561
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM805 : M805 = (ps805.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed805 : (805:ℕ).factorial % M805 = 103320894474398377570977033458084239041722856535477537115567352038814166253913902616488806939684676351159100604119904220974040133193636033855136499924596203806448088721076944969268006409956479954603851691839720484209364508649601289322755917831346790074903453995431309954257249858050036575846641732498947920910916395627224883676451700779374910988042379976161425667247 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_805 : HighWindow ps805 M805 805 869 103320894474398377570977033458084239041722856535477537115567352038814166253913902616488806939684676351159100604119904220974040133193636033855136499924596203806448088721076944969268006409956479954603851691839720484209364508649601289322755917831346790074903453995431309954257249858050036575846641732498947920910916395627224883676451700779374910988042379976161425667247 101227005453770933908467447991939096197135288603680489447175761353902778761134321831862601867690200534105328222388210297890028566593277496842555873268349340954939302998429605283282563242190413923062842397609304395171057502551558513780664338876754999715547295886347632093932411448033644459132644110172103813053598133169345242318712502501919001191895597683238567820713 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_869 : HighWindow ps805 M805 869 933 101227005453770933908467447991939096197135288603680489447175761353902778761134321831862601867690200534105328222388210297890028566593277496842555873268349340954939302998429605283282563242190413923062842397609304395171057502551558513780664338876754999715547295886347632093932411448033644459132644110172103813053598133169345242318712502501919001191895597683238567820713 68862240638571867721101494616918885382683603269872878193844670287359982911611982375644444042915046336909392165423246905325515845882772757103578805511577580917367647509731173164115561473661181433554085305822173124093469109045831322960114119388192112588437688097456797422855130330372443839677406092859238856741832192627330687442790082004906563802553794033635937221874 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_933 : HighWindow ps805 M805 933 997 68862240638571867721101494616918885382683603269872878193844670287359982911611982375644444042915046336909392165423246905325515845882772757103578805511577580917367647509731173164115561473661181433554085305822173124093469109045831322960114119388192112588437688097456797422855130330372443839677406092859238856741832192627330687442790082004906563802553794033635937221874 62891312734000067699878508553733374293002012474418404729011940746098637343438881618626649817756404729391960372098847383564234738680960166662246320770843032348207663339704559800633201681540707839430004038262059099885453818303492591476778732499631560771968367476537119585928556699391027887056436159624761859582460087906724460862300190185551256694102135568506559175887 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_997 : HighWindow ps805 M805 997 1061 62891312734000067699878508553733374293002012474418404729011940746098637343438881618626649817756404729391960372098847383564234738680960166662246320770843032348207663339704559800633201681540707839430004038262059099885453818303492591476778732499631560771968367476537119585928556699391027887056436159624761859582460087906724460862300190185551256694102135568506559175887 58269380758027327502585594597760010939729384070750215272935163629018332984802614934435552158655828143439692530691606778453702295912449097671855419029487241174728035788383584788548707546469036989453163540888714848970833656911894404385869936018225275957366496557669236585821708607022212266946091723236937027790548110847454061649886170913864062328028103301324390079318 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1061 : HighWindow ps805 M805 1061 1125 58269380758027327502585594597760010939729384070750215272935163629018332984802614934435552158655828143439692530691606778453702295912449097671855419029487241174728035788383584788548707546469036989453163540888714848970833656911894404385869936018225275957366496557669236585821708607022212266946091723236937027790548110847454061649886170913864062328028103301324390079318 81010242176423538086092114328689083157634527315584136298089328051665314215255140780104022991656123197608454289148826498578924246926769497408603077965196698706781239075302702633194122966780333627585945737400976576458188577568713030864949477394563799852427960167381137862710083001684418720915378350183707902504230968517756088993121181807837041714812651705853938779160 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1125 : HighWindow ps805 M805 1125 1189 81010242176423538086092114328689083157634527315584136298089328051665314215255140780104022991656123197608454289148826498578924246926769497408603077965196698706781239075302702633194122966780333627585945737400976576458188577568713030864949477394563799852427960167381137862710083001684418720915378350183707902504230968517756088993121181807837041714812651705853938779160 52813087276001145239741639478894892241577169127769137168319002790830744965761084387040446363065362367520364076727797860453877724994557726654512468670663296540013921597543177352078622085818106089846664557554603403465083818607397635919531617989019491467298070463679232776045645380419691269318080683559688704867056576560562314814166911929834147627330443392511736411131 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1189 : HighWindow ps805 M805 1189 1253 52813087276001145239741639478894892241577169127769137168319002790830744965761084387040446363065362367520364076727797860453877724994557726654512468670663296540013921597543177352078622085818106089846664557554603403465083818607397635919531617989019491467298070463679232776045645380419691269318080683559688704867056576560562314814166911929834147627330443392511736411131 62831536514125312499155152948156235994697277987072987179314372091210906583796986206088362691509122222374886867907582757012339626923503227559001603831129869366129381273074762073479421532268093463627293243656403918254002218678814390201243911563193390131530173446513831577881173529736966411338840936377619402631374187863107012186480842638242970593518478950329284659042 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1253 : HighWindow ps805 M805 1253 1317 62831536514125312499155152948156235994697277987072987179314372091210906583796986206088362691509122222374886867907582757012339626923503227559001603831129869366129381273074762073479421532268093463627293243656403918254002218678814390201243911563193390131530173446513831577881173529736966411338840936377619402631374187863107012186480842638242970593518478950329284659042 63864744369198340673641510839992769538345172075941822955434114042399062658684822809874873121757982389356295726354059646787128935647392905268009809648351445273698936518263085182111937991881669839900711825100970516070523322510216336687858179384867676155304688955780611747690659447839839164422456497297642617730858125298123911372122456336925242124946410454370034240684 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1317 : HighWindow ps805 M805 1317 1381 63864744369198340673641510839992769538345172075941822955434114042399062658684822809874873121757982389356295726354059646787128935647392905268009809648351445273698936518263085182111937991881669839900711825100970516070523322510216336687858179384867676155304688955780611747690659447839839164422456497297642617730858125298123911372122456336925242124946410454370034240684 22013013793340188452053483252865686160836633805874096943842722442494366734028223906063808985809648635548466347394575993612251556323395383739206101657286996937109244504975054634491862905318099581675693421606064334104037287305615264931382186400504534836124747440814694638332614437537893330728135435421587650451653010917386606800986623007755985789712189757198102124365 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1381 : HighWindow ps805 M805 1381 1445 22013013793340188452053483252865686160836633805874096943842722442494366734028223906063808985809648635548466347394575993612251556323395383739206101657286996937109244504975054634491862905318099581675693421606064334104037287305615264931382186400504534836124747440814694638332614437537893330728135435421587650451653010917386606800986623007755985789712189757198102124365 53885938388165222226316591273123273264624986106106930888994872350255465457969785300227383465924663304581267558936114247491598832210581548675305824766663596875019164803009304390289000158936655381327701573116796137459109960039811560897125846692573252083416898328448354391396392039387062469689228880196869924516746550039437520297503497418347567278538400547345286518848 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1445 : HighWindow ps805 M805 1445 1509 53885938388165222226316591273123273264624986106106930888994872350255465457969785300227383465924663304581267558936114247491598832210581548675305824766663596875019164803009304390289000158936655381327701573116796137459109960039811560897125846692573252083416898328448354391396392039387062469689228880196869924516746550039437520297503497418347567278538400547345286518848 80676968789837495907883396136381201638309504671028273783336966069982616506361962613666102220034602819335346306756787206402689009945246684080973046515055217043939170470015353475298526240697858124656887817025477618466372723677100582059319678935462208864718007028029154890587334154959448255707349783613652345403226476472110447449342165879512048948405163371908971745351 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1509 : HighWindow ps805 M805 1509 1573 80676968789837495907883396136381201638309504671028273783336966069982616506361962613666102220034602819335346306756787206402689009945246684080973046515055217043939170470015353475298526240697858124656887817025477618466372723677100582059319678935462208864718007028029154890587334154959448255707349783613652345403226476472110447449342165879512048948405163371908971745351 77068173106607414329300136214914121228865708173836353388729455338323035501672844587329650339448728822798727661165741904593528267182142479887355507524543994731417743122029579315491482474807751420899882533613317671619121017577671788551935596566832885828900350434301920727716567749526361110962292743918983634338235082698304976463384530580266775707217841861719988620940 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1573 : HighWindow ps805 M805 1573 1637 77068173106607414329300136214914121228865708173836353388729455338323035501672844587329650339448728822798727661165741904593528267182142479887355507524543994731417743122029579315491482474807751420899882533613317671619121017577671788551935596566832885828900350434301920727716567749526361110962292743918983634338235082698304976463384530580266775707217841861719988620940 41677787868212867019552046183614182384088173035409824256012182356211655313771310886779537637724209507381710075227849476989956001995905925077027948148903147036624677115078814903730127466689640549816147877489556354101118032623708719212049391108809086457331363630653157167758482830135804506904801209975512840133143780063514663310255289942011946101554978755945528029468 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1637 : HighWindow ps805 M805 1637 1701 41677787868212867019552046183614182384088173035409824256012182356211655313771310886779537637724209507381710075227849476989956001995905925077027948148903147036624677115078814903730127466689640549816147877489556354101118032623708719212049391108809086457331363630653157167758482830135804506904801209975512840133143780063514663310255289942011946101554978755945528029468 38006610850603168263623703337796241079044712777528022088037718769068511314981359188830331943719678689308437211862443502062647642964389332162389450876311477341528978846965020347242439372444234191608479110551771874897593579041486282604566775105582224215375710634064584210067556014053521529945579047748664142148035024967772495037988268609984357350727401141653107757047 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1701 : HighWindow ps805 M805 1701 1765 38006610850603168263623703337796241079044712777528022088037718769068511314981359188830331943719678689308437211862443502062647642964389332162389450876311477341528978846965020347242439372444234191608479110551771874897593579041486282604566775105582224215375710634064584210067556014053521529945579047748664142148035024967772495037988268609984357350727401141653107757047 29669850806418614950484018255778665164616384507781170512626355838387440192320969156294561691043126771165904374667735878922537608738838262136364245028688220309650277879567635157054079820956816958163965193663670148389530911665302899581794491609814436374757873474267162568248743602754385476319860004833216113681883093734892884893724001839662129214604078561501052557244 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1765 : HighWindow ps805 M805 1765 1829 29669850806418614950484018255778665164616384507781170512626355838387440192320969156294561691043126771165904374667735878922537608738838262136364245028688220309650277879567635157054079820956816958163965193663670148389530911665302899581794491609814436374757873474267162568248743602754385476319860004833216113681883093734892884893724001839662129214604078561501052557244 52578639518109878926464497313674484146706882319666618484392003316886265409542156429361545844977125203501560845008160843867273609178449957852710313441644344453486475683311246566772891412054659928192036105210652490483216720314284424933617436532967623505282507000870320681482446838690212516923035195197700868216079337188937014445606415581768496262754121094105753370152 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1829 : HighWindow ps805 M805 1829 1893 52578639518109878926464497313674484146706882319666618484392003316886265409542156429361545844977125203501560845008160843867273609178449957852710313441644344453486475683311246566772891412054659928192036105210652490483216720314284424933617436532967623505282507000870320681482446838690212516923035195197700868216079337188937014445606415581768496262754121094105753370152 45025695944213199440190533803356809014656117401616042971875150122868524412949435293128374952228372662563262965127232685903616590544563409732758345849630348414270756324526513854844165879427609078674805979011271757569292833855537682532541679392710167692151236586340769173010531226172669367616470992169493380490245579159346401486048884581450787591056634246937437716716 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB805_1893 : HighWindow ps805 M805 1893 1930 45025695944213199440190533803356809014656117401616042971875150122868524412949435293128374952228372662563262965127232685903616590544563409732758345849630348414270756324526513854844165879427609078674805979011271757569292833855537682532541679392710167692151236586340769173010531226172669367616470992169493380490245579159346401486048884581450787591056634246937437716716 77385988667325604673004252224343079149470806072575233758836577773193985655499043877204058667353227061273826573434041841001135054617127105908826779529235341564040813479022607355825187448220538044649878871224524823984027436811721584656792482644789287005195611498746929991230152756229957846804789112571838234539262018366312334125688506588469360743216041260453230042867 :=
  highWindowOfSweep (count:=37) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highRegion805 {n m k q : ℕ} (hlo : 805 ≤ q) (hhi : q < 965)
    (hn : n < 2500) (hq : q.Prime) (hqn : q ≤ n) (hnq : n < 2*q) (hk : 4 ≤ k)
    (he : m^k=n.factorial+q ∨ n.factorial=m^k+q) : False :=
  highGroup_sound (highJoin (highJoin (highJoin (highJoin highB805_805 highB805_869) (highJoin highB805_933 highB805_997)) (highJoin (highJoin highB805_1061 highB805_1125) (highJoin highB805_1189 (highJoin highB805_1253 highB805_1317)))) (highJoin (highJoin (highJoin highB805_1381 highB805_1445) (highJoin highB805_1509 highB805_1573)) (highJoin (highJoin highB805_1637 highB805_1701) (highJoin highB805_1765 (highJoin highB805_1829 highB805_1893))))) hM805 highSeed805
    (by omega) (by omega) hq (prime_mem_group hq hlo (by omega)) hqn hnq hk he


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def ps965 := primeGroup 965 160
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def M965 : ℕ := 281319036906023885377533029729978245916708753514263155569189374736391329993559053601051957340209548789643515080468374362037992560748105038810344959430891512263135974472818636772101916789764917068722635128047078135640271066366836358430281848157544156517299597014709771865767534843935842537443801561055752561585373896650333568391574601202649420393742065239349418299230939406511094610151443808367382241
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem hM965 : M965 = (ps965.map fun q => q^4).prod := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highSeed965 : (965:ℕ).factorial % M965 = 270525500327213970374732937111429235515824646187849911740957896365022979616964836520127375274316483257423837532287377406949830576232551321671957574281276789977878476805215709449612761658767142703658007722487633992568792784935641836330110595027832354890953560392916739304531285909485034802292907129201162866869016023901668476187565777883750086254940858383133255178293858376756020662990376396052269641 := by
  rw [← factorialModFast]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB965_965 : HighWindow ps965 M965 965 1029 270525500327213970374732937111429235515824646187849911740957896365022979616964836520127375274316483257423837532287377406949830576232551321671957574281276789977878476805215709449612761658767142703658007722487633992568792784935641836330110595027832354890953560392916739304531285909485034802292907129201162866869016023901668476187565777883750086254940858383133255178293858376756020662990376396052269641 103388111889192309442765048688843014100800359223702425902851547610039413733132008135355212013109378143671764365748970168849363299901554266070520491925574072003042641545832460098361925360068367801329504703805832672157753085098509250458961495019018742381325309893503686109222183715556510083510746703696928989270092894852991692303136293265453763877027132685797446459679587105201715901403102809944250102 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB965_1029 : HighWindow ps965 M965 1029 1093 103388111889192309442765048688843014100800359223702425902851547610039413733132008135355212013109378143671764365748970168849363299901554266070520491925574072003042641545832460098361925360068367801329504703805832672157753085098509250458961495019018742381325309893503686109222183715556510083510746703696928989270092894852991692303136293265453763877027132685797446459679587105201715901403102809944250102 153384682535304736775165735599509509802810030700591023364959688389724609971237259278455829646520532032461046485900723519739980984495258608910020571847321870077265215784072610445265860481769087258221801706252224295446985894710970212136704662113260186718184359852857516628950100798798084517314824443545309217102345244961958619237669972582208168709565034021669143419077110791782065505691417198949822541 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highB965_1093 : HighWindow ps965 M965 1093 1157 153384682535304736775165735599509509802810030700591023364959688389724609971237259278455829646520532032461046485900723519739980984495258608910020571847321870077265215784072610445265860481769087258221801706252224295446985894710970212136704662113260186718184359852857516628950100798798084517314824443545309217102345244961958619237669972582208168709565034021669143419077110791782065505691417198949822541 151068487720440700271015376824189123211047707312684722046706623403068730679545681463116046473863651464659098136066966137261833985048344579444839327877578467436911392435144807826146691835838285386780623242113186491566135382419309157427823791501457679486812579922707022799081833774472039794932598858826963997228768771965447422570708328237629238289201554581729813356017110012940679924897384785408457309 :=
  highWindowOfSweep (count:=64) (by decide +kernel)
end FactorialSeparation
