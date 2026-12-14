import Mathlib

section
/- The sumset construction adapts the verified NinePrimeCubes.Local module.
Each nonzero fourth power has at most four preimages. Cauchy-Davenport
then shows that repeated addition fills the prime field. -/
namespace KawadaQuarticLocal

open Finset Polynomial
open scoped Pointwise

noncomputable section
variable {p : ℕ} [Fact p.Prime]

private def quartics : Finset (ZMod p) :=
  (univ.erase 0).image fun x => x ^ 4

private theorem mem_quartics {a : ZMod p} :
    a ∈ quartics ↔ ∃ x : ZMod p, x ≠ 0 ∧ x ^ 4 = a := by
  simp [quartics]

private theorem card_quartic_fiber_le {A : Finset (ZMod p)} (b : ZMod p) :
    (A.filter (fun x => x ^ 4 = b)).card ≤ 4 := by
  classical
  calc
    _ ≤ (nthRoots 4 b).toFinset.card := by
      apply card_le_card
      intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide)).mpr (mem_filter.mp hx).2)
    _ ≤ _ := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

private theorem card_quartics_bound : p - 1 ≤ 4 * (quartics (p := p)).card := by
  classical
  let A := (univ : Finset (ZMod p)).erase 0
  let F (b : ZMod p) := A.filter fun x => x ^ 4 = b
  have hcard : A.card = ∑ b ∈ quartics, (F b).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem _ hx
  calc
    p - 1 = A.card := by simp [A, card_erase_of_mem, ZMod.card]
    _ = ∑ b ∈ quartics, (F b).card := hcard
    _ ≤ ∑ _b ∈ quartics (p := p), 4 := sum_le_sum fun b _ => card_quartic_fiber_le b
    _ = 4 * (quartics (p := p)).card := by simp [mul_comm]

private def quarticSums (s : ℕ) : Finset (ZMod p) :=
  (univ.filter (fun x : Fin s → ZMod p => ∀ i, x i ≠ 0)).image (fun x => ∑ i, x i ^ 4)

private theorem mem_quarticSums {s : ℕ} {a : ZMod p} :
    a ∈ quarticSums s ↔
      ∃ x : Fin s → ZMod p, (∀ i, x i ≠ 0) ∧ (∑ i, x i ^ 4) = a := by
  simp [quarticSums]

private theorem quarticSums_succ (s : ℕ) :
    quarticSums (p := p) (s + 1) = quartics + quarticSums s := by
  ext a
  simp only [Finset.mem_add, mem_quartics, mem_quarticSums]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x 0, hx _, rfl⟩, _, ⟨fun i => x i.succ, fun i => hx _, rfl⟩,
      (Fin.sum_univ_succ (fun i => x i ^ 4)).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨Fin.cons u x, ?_, ?_⟩
    · intro i
      exact Fin.cases hu hx i
    · simp [Fin.sum_univ_succ]

private theorem card_quarticSums_lower (s : ℕ) :
    min p (1 + s * ((quartics (p := p)).card - 1)) ≤ (quarticSums (p := p) s).card := by
  have hA : (quartics (p := p)).Nonempty := ⟨1, mem_quartics.mpr ⟨1, one_ne_zero, by simp⟩⟩
  have hS (r : ℕ) : (quarticSums (p := p) r).Nonempty :=
    ⟨_, mem_quarticSums.mpr ⟨fun _ => 1, fun _ => one_ne_zero, rfl⟩⟩
  induction s with
  | zero => simpa using (min_le_right p 1).trans (card_pos.mpr (hS 0))
  | succ s ih =>
    rw [quarticSums_succ]
    refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hA (hS s))
    have hle := card_pos.mpr hA
    rw [Nat.succ_mul]
    omega

theorem exists_quartic_representation (hp : 7 ≤ p) (a : ZMod p) :
    ∃ x : Fin 14 → ZMod p, (∀ i, x i ≠ 0) ∧ (∑ i, x i ^ 4) = a := by
  have hsize := card_quartics_bound (p := p)
  have henough : p ≤ 1 + 14 * ((quartics (p := p)).card - 1) := by omega
  have hall := card_quarticSums_lower (p := p) 14
  rw [min_eq_left henough] at hall
  have he : quarticSums (p := p) 14 = univ := by
    apply eq_univ_of_card
    simpa only [ZMod.card] using hall.antisymm' (by
      simpa only [ZMod.card] using card_le_univ (quarticSums (p := p) 14))
  exact mem_quarticSums.mp (he ▸ mem_univ a)

end
end KawadaQuarticLocal
end

section
open Finset Polynomial
open scoped Pointwise

namespace KawadaWooley

variable {p : ℕ} [Fact p.Prime]

private def unitFifths (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.image (fun x : (ZMod p)ˣ => x.val ^ 5)

private theorem unitFifths_card_bound :
    p - 1 ≤ (unitFifths p).card * 5 := by
  classical
  let F (b : ZMod p) := univ.filter (fun x : (ZMod p)ˣ => x.val ^ 5 = b)
  have hcard : p - 1 = ∑ b ∈ unitFifths p, (F b).card := by
    calc
      p - 1 = (univ : Finset (ZMod p)ˣ).card := by
        simp [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
      _ = _ := card_eq_sum_card_fiberwise (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hroot (b : ZMod p) : (F b).card ≤ 5 := by
    calc
      (F b).card ≤ (nthRoots 5 b).toFinset.card := by
        apply card_le_card_of_injOn Units.val
        · intro x hx
          exact Multiset.mem_toFinset.mpr ((mem_nthRoots (by decide : 0 < 5)).mpr
            (mem_filter.mp hx).2)
        · intro x _ y _ hxy
          exact Units.ext hxy
      _ ≤ 5 := (nthRoots 5 b).toFinset_card_le.trans (card_nthRoots 5 b)
  rw [hcard]
  simpa using sum_le_sum (s := unitFifths p) (fun b _ => hroot b)

private def quinticSums (p s : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.image (fun x : Fin s → (ZMod p)ˣ => ∑ i, (x i).val ^ 5)

private theorem quinticSums_succ (s : ℕ) :
    quinticSums p (s + 1) = unitFifths p + quinticSums p s := by
  ext b
  simp only [quinticSums, unitFifths, mem_image, mem_univ, true_and, mem_add]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x 0, rfl⟩, _, ⟨fun i => x i.succ, rfl⟩,
      (Fin.sum_univ_succ (fun i => (x i).val ^ 5)).symm⟩
  · rintro ⟨a, ⟨u, rfl⟩, b, ⟨x, rfl⟩, rfl⟩
    exact ⟨Fin.cons u x, by simp [Fin.sum_univ_succ]⟩

private theorem quinticSums_card (s : ℕ) :
    min p (1 + s * ((unitFifths p).card - 1)) ≤ (quinticSums p s).card := by
  have hA : (unitFifths p).Nonempty := ⟨_, mem_image_of_mem _ (mem_univ 1)⟩
  have hS (r : ℕ) : (quinticSums p r).Nonempty :=
    ⟨_, mem_image_of_mem _ (mem_univ (fun _ : Fin r => (1 : (ZMod p)ˣ)))⟩
  induction s with
  | zero => simpa using (min_le_right p 1).trans (card_pos.mpr (hS 0))
  | succ s ih =>
    rw [quinticSums_succ]
    refine le_trans ?_ (ZMod.cauchy_davenport Fact.out hA (hS s))
    have hle := card_pos.mpr hA
    rw [Nat.succ_mul]
    omega

/-- At each odd prime, every residue is a sum of twenty-one fifth powers of units. -/
theorem twentyOne_fifth_powers_units_mod_prime (hp : p ≠ 2) (n : ZMod p) :
    ∃ x : Fin 21 → (ZMod p)ˣ, ∑ i, (x i).val ^ 5 = n := by
  classical
  have hp' := (Fact.out : p.Prime).two_le
  have hone : (1 : ZMod p) ∈ unitFifths p :=
    mem_image.mpr ⟨1, mem_univ _, by simp⟩
  have hneg : (-1 : ZMod p) ∈ unitFifths p :=
    mem_image.mpr ⟨-1, mem_univ _, by norm_num⟩
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have hz : ((2 : ℕ) : ZMod p) = 0 := by linear_combination h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have htwo := Finset.one_lt_card.mpr ⟨1, hone, -1, hneg, hne⟩
  have hf := unitFifths_card_bound (p := p)
  have hcover : p ≤ 1 + 21 * ((unitFifths p).card - 1) := by omega
  have hs := quinticSums_card (p := p) 21
  rw [min_eq_left hcover] at hs
  have he : quinticSums p 21 = univ := eq_univ_of_card _ (by
    rw [ZMod.card]
    exact le_antisymm (by simpa [ZMod.card] using card_le_univ (quinticSums p 21)) hs)
  obtain ⟨x, _, hx⟩ := mem_image.mp (show n ∈ quinticSums p 21 from he ▸ mem_univ n)
  exact ⟨x, hx⟩

end KawadaWooley
end

section
namespace KawadaWooley

/-- A digit correction to the root, starting at precision 25. -/
private theorem principal_fifth_precision (B : ℤ) (hB : 25 ∣ B - 1) (j : ℕ) :
    ∃ a c : ℤ, B = (1 + 5*a)^5 + 5^(j+2)*c := by
  induction j with
  | zero =>
    obtain ⟨c, hc⟩ := hB
    exact ⟨0, c, by norm_num; linarith⟩
  | succ j ih =>
    obtain ⟨a, c, hc⟩ := ih
    let u : ℤ := 5^j
    let z : ℤ := 1+5*a
    refine ⟨a+u*c, -c*a*(z+1)*(z^2+1) - 2*u*c^2*z^3 -
      10*u^2*c^3*z^2 - 25*u^3*c^4*z - 25*u^4*c^5, ?_⟩
    rw [hc, show j+1+2 = j+3 by omega, pow_add, pow_add]
    dsimp only [u, z]
    ring

/-- Every integer that is 1 modulo 25 has a fifth root at every 5-adic precision.
The root is itself 1 modulo 5. -/
theorem principal_fifth_root_mod_five_pow {B : ℤ} (hB : 25 ∣ B-1) (r : ℕ) :
    ∃ a : ℤ, (5 : ℤ)^r ∣ B - (1+5*a)^5 := by
  obtain ⟨a, c, hc⟩ := principal_fifth_precision B hB r
  exact ⟨a, 25*c, by rw [hc, pow_add]; ring⟩

private def quinticTail (j : Fin 20) (b : Bool) (i : Fin 20) : ℤ :=
  if i.val = 19 then (if b then 2 else -2) else (if i.val < j.val then 1 else -1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Nineteen signs and one signed two suffice to cover every residue modulo 25
when the remaining coordinate is fixed to one. -/
private theorem tail_residues :
    ∀ t : Fin 25, ∃ j : Fin 20, ∃ b : Bool,
      (1 + ∑ i, quinticTail j b i ^ 5) % 25 = (t.val : ℤ) := by
  decide

private theorem quinticTail_coprime (j : Fin 20) (b : Bool) (i : Fin 20) :
    IsCoprime (5 : ℤ) (quinticTail j b i) := by
  unfold quinticTail
  split_ifs
  · exact ⟨1, -2, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨0, -1, by norm_num⟩

/-- Every residue modulo a power of five is a sum of twenty-one fifth powers of units.
Twenty fixed units cover the complementary class modulo 25, and one unit absorbs the lift. -/
theorem twentyOne_fifth_powers_units_mod_five_pow (r : ℕ) (n : ZMod (5^r)) :
    ∃ x : Fin 21 → (ZMod (5^r))ˣ, ∑ i, (x i).val ^ 5 = n := by
  let T : ℤ := n.val
  obtain ⟨j, b, hjb⟩ := tail_residues ⟨n.val % 25, Nat.mod_lt _ (by decide)⟩
  let S : ℤ := ∑ i, quinticTail j b i ^ 5
  have hmod : 1+S ≡ T [ZMOD 25] := by
    change (1+S) % 25 = (n.val : ℤ) % 25
    simpa only [S, Int.natCast_emod, Nat.cast_ofNat] using hjb
  have hdvd : 25 ∣ (T-S)-1 := by
    convert hmod.dvd using 1
    ring
  obtain ⟨a, c, hc⟩ := principal_fifth_root_mod_five_pow hdvd r
  let x : Fin 21 → ℤ := Fin.cons (1+5*a) (quinticTail j b)
  have hcop (i : Fin 21) : IsCoprime (5 : ℤ) (x i) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ⟨-a, 1, by simp [x]; ring⟩
    · exact quinticTail_coprime j b k
  have hu (i : Fin 21) : IsUnit (x i : ZMod (5^r)) := by
    apply (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
    simpa using (hcop i).pow_left (m := r)
  refine ⟨fun i => (hu i).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  have hsum : ∑ i, x i^5 = (1+5*a)^5 + S := by
    simp [x, S, Fin.sum_univ_succ]
  have he : ((∑ i, x i ^ 5 : ℤ) : ZMod (5^r)) = (T : ZMod (5^r)) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    refine ⟨c, ?_⟩
    rw [hsum, Nat.cast_pow]
    norm_num at *
    linarith only [hc]
  simpa [T] using he

end KawadaWooley
end

section
namespace KawadaWooley

private theorem power_increment (m : ℕ) (x d : ℤ) :
    ∃ c : ℤ, (x+d)^(m+1) = x^(m+1) + (m+1 : ℤ)*x^m*d + d^2*c := by
  induction m with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(x+d) + (m+1 : ℤ)*x^m, ?_⟩
    rw [pow_succ (x+d) (m+1), hc]
    push_cast
    ring

/-- Lift a unit power to every prime power when the exponent is invertible.
The construction also works for a composite base coprime to the derivative. -/
theorem lift_unit_power {p n u : ℤ} (m : ℕ)
    (hk : IsCoprime (m+1 : ℤ) p) (hu : IsCoprime u p)
    (hn : p ∣ n-u^(m+1)) (j : ℕ) :
    ∃ x q : ℤ, IsCoprime x p ∧ x ≡ u [ZMOD p] ∧ n=x^(m+1)+p^(j+1)*q := by
  induction j with
  | zero =>
    obtain ⟨q,hq⟩ := hn
    exact ⟨u,q,hu,Int.ModEq.refl _,by simpa using (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)⟩
  | succ j ih =>
    obtain ⟨x,q,hx,hxu,hq⟩ := ih
    obtain ⟨r,s,hrs⟩ := hk.mul_left (hx.pow_left (m := m))
    let b : ℤ := p^j
    let t : ℤ := b*q*r
    obtain ⟨c,hc⟩ := power_increment m x (t*p)
    refine ⟨x+t*p, q*s-b*q^2*r^2*c, hx.add_mul_right_left _, ?_, ?_⟩
    · exact (Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩ : x+t*p ≡ x [ZMOD p]).trans hxu
    · rw [hq,hc]
      have hp : p^(j+1) = b*p := pow_succ _ _
      rw [pow_succ p (j+1), hp]
      dsimp only [t]
      linear_combination -(b*p*q)*hrs

/-- Any lifts of the last coordinates of a nonsingular solution are permitted.
Only the first coordinate needs adjustment to attain a prescribed higher digit. -/
theorem lift_unit_tuple {p : ℕ} [Fact p.Prime] {n : ℤ} {s m : ℕ}
    (hk : IsCoprime (m+1 : ℤ) (p : ℤ))
    (u : Fin (s+1) → ZMod p) (hu : ∀ i, u i ≠ 0)
    (hn : ∑ i, u i^(m+1) = (n : ZMod p))
    (v : Fin s → ℤ) (hv : ∀ i, (v i : ZMod p) = u i.succ) (j : ℕ) :
    ∃ x : ℤ, (x : ZMod p) = u 0 ∧ IsCoprime x (p : ℤ) ∧
      x^(m+1) + ∑ i, (v i)^(m+1) ≡ n [ZMOD (p : ℤ)^(j+1)] := by
  let a : ℤ := (u 0).val
  have ha : (a : ZMod p) = u 0 := by simp [a]
  have hu' := ((ZMod.isUnit_intCast_iff_isCoprime a p).mp
    (ha ▸ isUnit_iff_ne_zero.mpr (hu 0))).symm
  let S : ℤ := ∑ i, (v i)^(m+1)
  have hS : (S : ZMod p) = ∑ i : Fin s, (u i.succ)^(m+1) := by simp [S, hv]
  have he : ((n-S-a^(m+1) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hS,ha,← hn,Fin.sum_univ_succ]
    ring
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  obtain ⟨x,q,hx,hxa,heq⟩ := lift_unit_power m hk hu' hd j
  refine ⟨x,?_,hx,Int.modEq_iff_dvd.mpr ⟨q,?_⟩⟩
  · exact ((ZMod.intCast_eq_intCast_iff ..).mpr hxa).trans ha
  · change n - (x^(m+1) + S) = _
    linarith

end KawadaWooley
end

section
namespace KawadaWooley

/-- Every class congruent to one modulo sixteen has an odd fourth root
modulo every power of two. The stronger conclusion exhibits the quotient. -/
theorem lift_fourth_root_two (n : ℤ) (h : (16 : ℤ) ∣ n - 1) (j : ℕ) :
    ∃ x q : ℤ, Odd x ∧ n = x ^ 4 + 2 ^ (j + 4) * q := by
  induction j with
  | zero =>
    obtain ⟨q, hq⟩ := h
    exact ⟨1, q, by decide, by norm_num at *; omega⟩
  | succ j ih =>
    obtain ⟨x, q, ⟨u, hu⟩, hn⟩ := ih
    let b : ℤ := 2 ^ j
    have hpow : (2 : ℤ) ^ (j + 4) = 16 * b := by dsimp [b]; ring
    have hnext : (2 : ℤ) ^ (j + 1 + 4) = 32 * b := by dsimp [b]; ring
    rw [hpow] at hn
    refine ⟨x + 4*b*q,
      -q*(4*u^3 + 6*u^2 + 3*u) - 3*b*q^2*x^2 - 8*b^2*q^3*x - 8*b^3*q^4,
      ⟨u + 2*b*q, by rw [hu]; ring⟩, ?_⟩
    rw [hn, hnext, hu]
    ring

private theorem odd_fourth_mod_sixteen (x : ℤ) (hx : Odd x) :
    x ^ 4 ≡ 1 [ZMOD 16] := by
  obtain ⟨u, rfl⟩ := hx
  have h : ∀ r : Fin 16, (2 * (r.val : ℤ) + 1)^4 % 16 = 1 := by decide
  change (2 * u + 1)^4 % 16 = 1 % 16
  have hu : (u % 16).toNat < 16 := by omega
  have hr := h ⟨(u % 16).toNat, hu⟩
  have hc : ((u % 16).toNat : ℤ) = u % 16 := by omega
  rw [hc] at hr
  have hu' : u ≡ u % 16 [ZMOD 16] := by simp [Int.ModEq]
  have ht := ((Int.ModEq.refl (n := (16 : ℤ)) 2).mul hu').add (Int.ModEq.refl 1)
  exact (ht.pow 4).trans (show (2 * (u % 16) + 1)^4 ≡ 1 [ZMOD 16] from hr)

/-- Each choice of the other thirteen odd coordinates extends to a solution. -/
theorem complete_quartic_tuple_two (N : ℤ) (hN : N ≡ 14 [ZMOD 16])
    (v : Fin 13 → ℤ) (hv : ∀ i, Odd (v i)) (j : ℕ) :
    ∃ x : ℤ, Odd x ∧ x^4 + ∑ i, v i ^ 4 ≡ N [ZMOD (2 : ℤ) ^ (j+4)] := by
  have hs : (∑ i, v i ^ 4) ≡ ∑ _i : Fin 13, (1 : ℤ) [ZMOD 16] :=
    Int.ModEq.sum fun i _ => odd_fourth_mod_sixteen _ (hv i)
  simp at hs
  have hd : 16 ∣ (N - ∑ i, v i ^ 4) - 1 := by
    have hh := hN.sub hs
    norm_num at hh
    exact Int.modEq_zero_iff_dvd.mp (by simpa using hh.sub (Int.ModEq.refl (1 : ℤ)))
  obtain ⟨x,q,hx,he⟩ := lift_fourth_root_two _ hd j
  refine ⟨x,hx, Int.modEq_iff_dvd.mpr ⟨q, ?_⟩⟩
  linarith

end KawadaWooley
end

section
namespace KawadaWooley

private theorem units_of_int_tuple {k s p r : ℕ} {n : ℤ}
    (x : Fin s → ℤ) (hx : ∀ i, IsCoprime (x i) (p : ℤ))
    (hn : (∑ i, x i^k) ≡ n [ZMOD (p : ℤ)^r]) :
    ∃ y : Fin s → (ZMod (p^r))ˣ, ∑ i, (y i).val^k = (n : ZMod (p^r)) := by
  have hunit (i) : IsUnit (x i : ZMod (p^r)) := by
    apply (ZMod.isUnit_intCast_iff_isCoprime ..).mpr
    simpa using (hx i).symm.pow_left (m := r)
  refine ⟨fun i => (hunit i).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  have hcast := (ZMod.intCast_eq_intCast_iff (∑ i, x i^k) n (p^r)).mpr
    (by simpa using hn)
  simpa using hcast

private theorem units_of_field_tuple {p : ℕ} [Fact p.Prime] {n : ℤ} {s m : ℕ}
    (hk : IsCoprime (m+1 : ℤ) (p : ℤ))
    (u : Fin (s+1) → ZMod p) (hu : ∀ i, u i ≠ 0)
    (hn : ∑ i, u i^(m+1) = (n : ZMod p)) (r : ℕ) :
    ∃ y : Fin (s+1) → (ZMod (p^r))ˣ, ∑ i, (y i).val^(m+1) = (n : ZMod (p^r)) := by
  let v (i : Fin s) : ℤ := (u i.succ).val
  have hv (i) : (v i : ZMod p) = u i.succ := by simp [v]
  obtain ⟨x,_,hx,he⟩ := lift_unit_tuple hk u hu hn v hv r
  apply units_of_int_tuple (Fin.cons x v)
  · intro i
    refine Fin.cases hx (fun t => ?_) i
    exact ((ZMod.isUnit_intCast_iff_isCoprime (v t) p).mp
      ((hv t) ▸ isUnit_iff_ne_zero.mpr (hu t.succ))).symm
  · simpa [Fin.sum_univ_succ] using he.of_dvd (pow_dvd_pow (p : ℤ) (by omega : r ≤ r+1))

/-- Admissibility modulo 240 gives unit representations at every prime power. -/
theorem fourteen_quartic_units_all_powers {n : ℤ} (hn : n ≡ 14 [ZMOD 240])
    (p r : ℕ) [hp : Fact p.Prime] :
    ∃ y : Fin 14 → (ZMod (p^r))ˣ, ∑ i, (y i).val^4 = (n : ZMod (p^r)) := by
  by_cases h2 : p = 2
  · subst p
    let v (_ : Fin 13) : ℤ := 1
    obtain ⟨x,hx,he⟩ := complete_quartic_tuple_two n (hn.of_dvd (by decide)) v
      (fun _ => by decide) r
    apply units_of_int_tuple (Fin.cons x v)
    · intro i
      exact Fin.cases hx.isCoprime_two (fun _ => isCoprime_one_left) i
    · simpa [Fin.sum_univ_succ] using he.of_dvd (pow_dvd_pow (2 : ℤ) (by omega : r ≤ r+4))
  have h4 : IsCoprime (3+1 : ℤ) (p : ℤ) := by
    have hcop := (hp.out.coprime_iff_not_dvd.mpr
      (show ¬p ∣ 4 from fun h => h2 (by
        have hh := hp.out.dvd_of_dvd_pow (show p ∣ 2^2 from h)
        exact (Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.out.ne_one))).symm
    exact hcop.cast
  by_cases h7 : 7 ≤ p
  · obtain ⟨u,hu,he⟩ := KawadaQuarticLocal.exists_quartic_representation h7 (n : ZMod p)
    exact units_of_field_tuple (s := 13) h4 u hu he r
  have hd : (p : ℤ) ∣ 240 := by
    have := hp.out.two_le
    interval_cases p <;> decide
  apply units_of_field_tuple (s := 13) h4 (fun _ => 1) (fun _ => one_ne_zero) _ r
  have he := (ZMod.intCast_eq_intCast_iff n 14 p).mpr (hn.of_dvd hd)
  simpa using he.symm

/-- Odd targets have unit representations by twenty-one fifth powers at every prime power. -/
theorem twentyOne_quintic_units_all_powers {n : ℤ} (hn : n ≡ 1 [ZMOD 2])
    (p r : ℕ) [hp : Fact p.Prime] :
    ∃ y : Fin 21 → (ZMod (p^r))ˣ, ∑ i, (y i).val^5 = (n : ZMod (p^r)) := by
  by_cases h5 : p = 5
  · subst p
    exact twentyOne_fifth_powers_units_mod_five_pow r _
  have h5' : IsCoprime (4+1 : ℤ) (p : ℤ) :=
    (hp.out.coprime_iff_not_dvd.mpr (fun h =>
      h5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hp.out.ne_one))).symm.cast
  by_cases h2 : p = 2
  · subst p
    apply units_of_field_tuple (s := 20) h5' (fun _ => 1) (fun _ => one_ne_zero) _ r
    have he := (ZMod.intCast_eq_intCast_iff n 1 2).mpr hn
    norm_num at he ⊢
    rw [he]
    exact (ZMod.natCast_eq_natCast_iff 21 1 2).mpr (by decide)
  obtain ⟨u,he⟩ := twentyOne_fifth_powers_units_mod_prime h2 (n : ZMod p)
  exact units_of_field_tuple (s := 20) h5' (fun i => (u i).val) (fun i => (u i).ne_zero) he r

end KawadaWooley
end
