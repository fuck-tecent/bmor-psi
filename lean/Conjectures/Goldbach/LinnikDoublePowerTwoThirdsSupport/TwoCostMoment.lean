import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPlaces
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostNat

/- TwoCostLocal -/
section

/-! Local coordinate moments for plain and adjusted prime factors in the wheel weight. -/

namespace Lin2.Wheel
open Finset LinnikK3Outside.SteppedVariance

private theorem val_sub_jump_coprime_iff {p i y : ℕ} (hp : p.Prime) (hy : y < p) :
    Nat.Coprime (((y : ZMod p) - (jump i : ZMod p)).val) p ↔ y ≠ jump i % p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set z : ZMod p := (y : ZMod p) - (jump i : ZMod p)
  have hzlt : z.val < p := ZMod.val_lt z
  have hcop : Nat.Coprime z.val p ↔ z.val ≠ 0 := by
    constructor
    · intro hc h0
      rw [h0, Nat.coprime_zero_left] at hc
      exact hp.ne_one hc
    · intro hne
      exact (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hzlt)).symm
  have hzero : z.val = 0 ↔ y = jump i % p := by
    rw [ZMod.val_eq_zero]
    dsimp only [z]
    rw [sub_eq_zero]
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy] at hv
      exact hv
    · intro h
      rw [h, ZMod.natCast_mod]
  rw [hcop, ne_eq, hzero]

private theorem atom_of_lt {p i y : ℕ} (hp : p.Prime) (hy : y < p) :
    atom p i y = if y = jump i % p then 0 else (p : ℝ) / ((p : ℝ) - 1) := by
  unfold atom model
  have hphi : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hphi]
  by_cases h : y = jump i % p
  · have hnc : ¬ Nat.Coprime (((y : ZMod p) - (jump i : ZMod p)).val) p := by
      rw [val_sub_jump_coprime_iff hp hy]
      exact not_not.mpr h
    rw [ite_eq_right hnc, ite_eq_left h]
  · have hc : Nat.Coprime (((y : ZMod p) - (jump i : ZMod p)).val) p :=
      (val_sub_jump_coprime_iff hp hy).mpr h
    rw [ite_eq_left hc, ite_eq_right h]

private theorem sum_ite_mem_zero {S B : Finset ℕ} (hBS : B ⊆ S) (c : ℝ) :
    (∑ y ∈ S, if y ∈ B then (0 : ℝ) else c) = ((S.card : ℝ) - (B.card : ℝ)) * c := by
  have hsplit := (Finset.sum_sdiff hBS (f := fun y => if y ∈ B then (0 : ℝ) else c)).symm
  have h1 : (∑ y ∈ S \ B, if y ∈ B then (0 : ℝ) else c) = ((S \ B).card : ℝ) * c := by
    have hcongr : (∑ y ∈ S \ B, if y ∈ B then (0 : ℝ) else c) = ∑ _y ∈ S \ B, c :=
      sum_congr rfl fun y hy => ite_eq_right (mem_sdiff.mp hy).2
    rw [hcongr, sum_const, nsmul_eq_mul]
  have h2 : (∑ y ∈ B, if y ∈ B then (0 : ℝ) else c) = 0 := by
    have hcongr : (∑ y ∈ B, if y ∈ B then (0 : ℝ) else c) = ∑ _y ∈ B, (0 : ℝ) :=
      sum_congr rfl fun y hy => ite_eq_left hy
    rw [hcongr, sum_const_zero]
  have hcard : ((S \ B).card : ℝ) + (B.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hBS
  rw [hsplit, h1, h2, add_zero]
  have hsub : ((S \ B).card : ℝ) = (S.card : ℝ) - (B.card : ℝ) := by linarith
  rw [hsub]

private theorem card_pair_real (u v : ℕ) :
    (({u, v} : Finset ℕ).card : ℝ) = 2 - (if u = v then 1 else 0) := by
  by_cases h : u = v
  · subst h
    rw [ite_eq_left rfl]
    simp only [mem_singleton, insert_eq_of_mem, card_singleton, Nat.cast_one]
    norm_num
  · rw [ite_eq_right h, card_pair h]
    norm_num

theorem atom_one {p : ℕ} (hp : p.Prime) (i : ℕ) :
    cell p (fun _ => 1) i none = 1 := by
  unfold cell
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  let r := jump i % p
  have hr : ({r} : Finset ℕ) ⊆ range p :=
    singleton_subset_iff.mpr (mem_range.mpr (Nat.mod_lt _ hp.pos))
  have hsum : (∑ x ∈ range p, (1 : ℝ) * atom p i x * 1) =
      ∑ x ∈ range p, if x ∈ ({r} : Finset ℕ) then (0 : ℝ) else (p : ℝ) / ((p : ℝ) - 1) := by
    refine sum_congr rfl fun x hx => ?_
    rw [one_mul, mul_one, atom_of_lt hp (mem_range.mp hx)]
    simp only [mem_singleton, r]
  rw [hsum, sum_ite_mem_zero hr, card_range, card_singleton, Nat.cast_one]
  field_simp [hp0, hp1]

theorem atom_pair {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    cell p (fun _ => 1) i (some j) = rawFactor p i j := by
  unfold cell rawFactor
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  let ri := jump i % p
  let rj := jump j % p
  let B : Finset ℕ := {ri, rj}
  have hB : B ⊆ range p := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [mem_singleton.mp hy']
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hsum : (∑ x ∈ range p, (1 : ℝ) * atom p i x * atom p j x) =
      ∑ x ∈ range p, if x ∈ B then (0 : ℝ) else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    refine sum_congr rfl fun x hx => ?_
    have hlt := mem_range.mp hx
    rw [one_mul, atom_of_lt hp hlt, atom_of_lt hp hlt]
    have hmem : x ∈ B ↔ x = ri ∨ x = rj := by
      simp only [B, mem_insert, mem_singleton]
    by_cases hi : x = ri
    · have hxB : x ∈ B := hmem.mpr (Or.inl hi)
      rw [ite_eq_left hxB, ite_eq_left hi, zero_mul]
    · by_cases hj : x = rj
      · have hxB : x ∈ B := hmem.mpr (Or.inr hj)
        rw [ite_eq_left hxB, ite_eq_left hj, mul_zero]
      · have hxB : x ∉ B := fun hm => (hmem.mp hm).elim hi hj
        rw [ite_eq_right hxB, ite_eq_right hi, ite_eq_right hj, sq]
  rw [hsum, sum_ite_mem_zero hB, card_range]
  have hBc : (B.card : ℝ) = 2 - (if ri = rj then 1 else 0) := card_pair_real ri rj
  rw [hBc]
  dsimp only [ri, rj]
  field_simp [hp0, hp1]
  ring

private theorem adjust_one_of_spec {p x i : ℕ}
    (hp : p.Prime) (ha2 : 2 ≤ slots (shape x) p)
    (hsub : places p x ⊆ range p) (hcard : (places p x).card = slots (shape x) p)
    (hi : jump i % p ∈ places p x) :
    cell p (adjust p x) i none = 1 := by
  unfold cell
  set S := places p x
  set a : ℝ := (slots (shape x) p : ℝ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have ha2' : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast ha2
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  let f : ℕ → ℝ := fun y => adjust p x y * atom p i y * 1
  have hsplit := (Finset.sum_sdiff hsub (f := f)).symm
  have hout : (∑ y ∈ range p \ S, f y) = (p : ℝ) - a := by
    have hcongr : (∑ y ∈ range p \ S, f y) = ∑ _y ∈ range p \ S, (1 : ℝ) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hyr, hyS⟩ := mem_sdiff.mp hy
      have hne : y ≠ jump i % p := fun heq => hyS (heq ▸ hi)
      dsimp only [f]
      unfold adjust
      change (((p : ℝ) - 1) / (p : ℝ) * (a / (a - if y ∈ S then 1 else 0))) *
        atom p i y * 1 = 1
      rw [ite_eq_right hyS, sub_zero, atom_of_lt hp (mem_range.mp hyr), ite_eq_right hne]
      field_simp [hp0, hp1, ha0]
    have hscard : ((range p \ S).card : ℝ) + (S.card : ℝ) = ((range p).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [card_range, hcard] at hscard
    rw [hcongr, sum_const, nsmul_eq_mul, mul_one]
    change ((range p \ S).card : ℝ) = (p : ℝ) - a
    dsimp only [a]
    linarith
  have hin : (∑ y ∈ S, f y) = a := by
    let r := jump i % p
    have hrS : ({r} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hi
    have hcongr : (∑ y ∈ S, f y) =
        ∑ y ∈ S, if y ∈ ({r} : Finset ℕ) then (0 : ℝ) else a / (a - 1) := by
      refine sum_congr rfl fun y hy => ?_
      have hyr := mem_range.mp (hsub hy)
      dsimp only [f]
      unfold adjust
      change (((p : ℝ) - 1) / (p : ℝ) * (a / (a - if y ∈ S then 1 else 0))) *
        atom p i y * 1 = _
      rw [ite_eq_left hy, atom_of_lt hp hyr]
      simp only [mem_singleton]
      by_cases he : y = r
      · rw [ite_eq_left he, ite_eq_left he]
        ring
      · rw [ite_eq_right he, ite_eq_right he, mul_one]
        field_simp [hp0, hp1, ha1]
    rw [hcongr, sum_ite_mem_zero hrS, hcard, card_singleton, Nat.cast_one]
    change (a - 1) * (a / (a - 1)) = a
    field_simp [ha1]
  change (p : ℝ)⁻¹ * (∑ y ∈ range p, f y) = 1
  rw [hsplit, hout, hin]
  field_simp [hp0]
  ring

private theorem adjust_pair_of_spec {p x i j : ℕ}
    (hp : p.Prime) (ha2 : 2 ≤ slots (shape x) p)
    (hsub : places p x ⊆ range p) (hcard : (places p x).card = slots (shape x) p)
    (hi : jump i % p ∈ places p x) (hj : jump j % p ∈ places p x)
    (hper : jump i % p = jump j % p ↔ per p ∣ Nat.dist i j) :
    cell p (fun y => adjust p x y ^ 2) i (some j) =
      factor p (slots (shape x) p) (Nat.dist i j) := by
  unfold cell factor
  set S := places p x
  set a : ℝ := (slots (shape x) p : ℝ)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have ha2' : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast ha2
  have ha0 : a ≠ 0 := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  let f : ℕ → ℝ := fun y => adjust p x y ^ 2 * atom p i y * atom p j y
  have hsplit := (Finset.sum_sdiff hsub (f := f)).symm
  have hout : (∑ y ∈ range p \ S, f y) = (p : ℝ) - a := by
    have hcongr : (∑ y ∈ range p \ S, f y) = ∑ _y ∈ range p \ S, (1 : ℝ) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hyr, hyS⟩ := mem_sdiff.mp hy
      have hnei : y ≠ jump i % p := fun heq => hyS (heq ▸ hi)
      have hnej : y ≠ jump j % p := fun heq => hyS (heq ▸ hj)
      dsimp only [f]
      unfold adjust
      change (((p : ℝ) - 1) / (p : ℝ) * (a / (a - if y ∈ S then 1 else 0))) ^ 2 *
        atom p i y * atom p j y = 1
      rw [ite_eq_right hyS, sub_zero, atom_of_lt hp (mem_range.mp hyr),
        atom_of_lt hp (mem_range.mp hyr), ite_eq_right hnei, ite_eq_right hnej]
      field_simp [hp0, hp1, ha0]
    have hscard : ((range p \ S).card : ℝ) + (S.card : ℝ) = ((range p).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    rw [card_range, hcard] at hscard
    rw [hcongr, sum_const, nsmul_eq_mul, mul_one]
    change ((range p \ S).card : ℝ) = (p : ℝ) - a
    dsimp only [a]
    linarith
  let ri := jump i % p
  let rj := jump j % p
  let B : Finset ℕ := {ri, rj}
  have hBS : B ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · exact hi
    · rw [mem_singleton.mp hy']
      exact hj
  have hin : (∑ y ∈ S, f y) =
      (a - 2 + (if ri = rj then 1 else 0)) * (a / (a - 1)) ^ 2 := by
    have hcongr : (∑ y ∈ S, f y) =
        ∑ y ∈ S, if y ∈ B then (0 : ℝ) else (a / (a - 1)) ^ 2 := by
      refine sum_congr rfl fun y hy => ?_
      have hyr := mem_range.mp (hsub hy)
      dsimp only [f]
      unfold adjust
      change (((p : ℝ) - 1) / (p : ℝ) * (a / (a - if y ∈ S then 1 else 0))) ^ 2 *
        atom p i y * atom p j y = _
      rw [ite_eq_left hy, atom_of_lt hp hyr, atom_of_lt hp hyr]
      have hmem : y ∈ B ↔ y = ri ∨ y = rj := by
        simp only [B, mem_insert, mem_singleton]
      by_cases hei : y = ri
      · have hyB : y ∈ B := hmem.mpr (Or.inl hei)
        rw [ite_eq_left hyB, ite_eq_left hei]
        ring
      · by_cases hej : y = rj
        · have hyB : y ∈ B := hmem.mpr (Or.inr hej)
          rw [ite_eq_left hyB, ite_eq_left hej]
          ring
        · have hyB : y ∉ B := fun hm => (hmem.mp hm).elim hei hej
          rw [ite_eq_right hyB, ite_eq_right hei, ite_eq_right hej]
          field_simp [hp0, hp1, ha1]
    rw [hcongr, sum_ite_mem_zero hBS, hcard, card_pair_real ri rj]
    dsimp only [a]
    ring
  change (p : ℝ)⁻¹ * (∑ y ∈ range p, f y) =
    (((p : ℝ) * (a - 1) ^ 2 + (if per p ∣ Nat.dist i j then a ^ 2 else 0)) - a) /
      ((p : ℝ) * (a - 1) ^ 2)
  rw [hsplit, hout, hin]
  by_cases hd : per p ∣ Nat.dist i j
  · have hrij : ri = rj := hper.mpr hd
    rw [ite_eq_left hd, ite_eq_left hrij]
    field_simp [hp0, ha1]
    ring
  · have hrij : ri ≠ rj := fun he => hd (hper.mp he)
    rw [ite_eq_right hd, ite_eq_right hrij]
    field_simp [hp0, ha1]
    ring

theorem adjust_one {p x i : ℕ} (hp : p ∈ suppPrimes) (hx : x < 105) (hi : valid x i) :
    cell p (adjust p x) i none = 1 := by
  obtain ⟨hprime, ha2, hsub, hcard, hmem, _⟩ := places_spec hp hx
  exact adjust_one_of_spec hprime ha2 hsub hcard (hmem i hi)

theorem adjust_pair {p x i j : ℕ} (hp : p ∈ suppPrimes) (hx : x < 105)
    (hi : valid x i) (hj : valid x j) :
    cell p (fun y => adjust p x y ^ 2) i (some j) =
      factor p (slots (shape x) p) (Nat.dist i j) := by
  obtain ⟨hprime, ha2, hsub, hcard, hmem, hper⟩ := places_spec hp hx
  exact adjust_pair_of_spec hprime ha2 hsub hcard (hmem i hi) (hmem j hj) (hper i j)

end Lin2.Wheel

end

/- TwoCostMoment -/
section

/-! First, second and paired evaluations for all squarefree extensions of
the working period. The odd residue restriction exactly cancels a factor
two in the paired evaluation. -/
namespace Lin2.Wheel
open Finset
noncomputable section

variable {E : Finset ℕ}

private theorem outside_first (hE : Extras E) (i : ℕ) :
    ∀ p ∈ insert 2 E, cell p (fun _ => 1) i none = 1 := by
  exact fun p hp => atom_one (hE.pool_info p (mem_union_right _ hp)).1 i

private theorem outside_pair (hE : Extras E) (i j : ℕ) :
    (∏ p ∈ insert 2 E, cell p (fun _ => 1) i (some j)) =
      2 * ∏ p ∈ E, rawFactor p i j := by
  have h2 (i : ℕ) : jump i % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero i))
  have h : rawFactor 2 i j = 2 := by norm_num [rawFactor,h2]
  rw [prod_insert hE.two, atom_pair Nat.prime_two,h]
  exact congrArg (fun x : ℝ => 2*x)
    (prod_congr rfl fun p hp => atom_pair (hE.primes p hp).1 i j)

private theorem raw_bare {p : ℕ} (hp : p ∈ suppPrimes) (i j : ℕ) :
    rawFactor p i j = bare p (Nat.dist i j) := by
  have h := (places_spec hp (x:=0) (by decide)).2.2.2.2.2
  simp only [rawFactor, bare, h]

private theorem join_const : (fun _ : ℕ => (1:ℝ)) =
    joined (fun _ => 1) (fun _ _ _ => 1) := by
  funext x
  simp only [joined, prod_const_one, mul_one]

private theorem join_sq : (fun n => W n ^ 2) =
    joined (fun q => baseWeight q ^ 2) (fun p x y => adjust p x y ^ 2) := by
  funext x
  rw [joined, W, mul_pow, prod_pow]

variable [NeZero (ambient E)]

theorem one_W (hE : Extras E) (i : ℕ) : one (ambient E) W i = 1 := by
  rw [cell_one]
  exact (cell_first_rows hE baseWeight adjust i (fun _ hp _ hx hi =>
    adjust_one hp hx hi) (outside_first hE i)).trans weighted_first

private theorem unit_first (hE : Extras E) (i : ℕ) :
    one (ambient E) (fun _ => 1) i = 1 := by
  rw [cell_one, join_const]
  refine (cell_first_rows hE _ _ i (fun _ hp _ _ _ =>
    atom_one (supp_info _ hp).1 i) (outside_first hE i)).trans ?_
  simpa only [mul_one] using plain_first

private theorem pair_W (hE : Extras E) (i j : ℕ) :
    pair (ambient E) W i j = weightedLag (Nat.dist i j) *
        ∏ p ∈ E, rawFactor p i j := by
  rw [cell_pair, join_sq]
  exact cell_pair_rows hE _ _ i j (fun q p => factor p (slots q p) (Nat.dist i j)) _
    (fun _ hp _ hx hi hj => adjust_pair hp hx hi hj) (outside_pair hE i j)

private theorem pair_unit (hE : Extras E) (i j : ℕ) :
    pair (ambient E) (fun _ => 1) i j =
      plainLag (Nat.dist i j) * ∏ p ∈ E, rawFactor p i j := by
  rw [cell_pair]
  simp only [one_pow]
  rw [join_const]
  refine (cell_pair_rows hE _ _ i j (fun _ p => bare p (Nat.dist i j)) _
    (fun _ hp _ _ _ _ => (atom_pair (supp_info _ hp).1 i j).trans (raw_bare hp i j))
    (outside_pair hE i j)).trans ?_
  simp only [plainLag,sum_mul,sum_div,mul_one]

omit [NeZero (ambient E)] in
theorem raw_nonneg (hE : Extras E) (i j : ℕ) : 0 ≤ ∏ p ∈ E, rawFactor p i j := by
  refine prod_nonneg fun p hp => ?_
  have hp' : 2 ≤ (p:ℝ) := by
    exact_mod_cast (show 2 ≤ p from le_trans (by decide : 2 ≤ 7) (hE.primes p hp).2.le)
  unfold rawFactor
  have hn : 0 ≤ (p:ℝ) - 2 := sub_nonneg.mpr hp'
  split <;> positivity

theorem pair_bound (hE : Extras E) (i j : ℕ) :
    pair (ambient E) W i j +
      lag ((Nat.dist i j).gcd 360) * (∏ p ∈ E, rawFactor p i j)
        ≤ 1.35 * pair (ambient E) (fun _ => 1) i j := by
  rw [pair_W hE, pair_unit hE, ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lag_bound _) (raw_nonneg hE i j)

theorem squared_W (hE : Extras E) (i : ℕ) :
    one (ambient E) (fun n => W n ^ 2) i ≤ 1.35 := by
  have h := (le_add_of_nonneg_right (mul_nonneg (lag_nonneg _) (raw_nonneg hE i i))).trans
    (pair_bound hE i i)
  rw [pair_same,pair_same] at h
  simp only [one_pow, unit_first hE,mul_one] at h
  have hp : 0 < ambient E := NeZero.pos _
  have ht : 0 < (ambient E).totient := Nat.totient_pos.mpr hp
  rw [mul_comm (1.35:ℝ)] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end Lin2.Wheel

end
