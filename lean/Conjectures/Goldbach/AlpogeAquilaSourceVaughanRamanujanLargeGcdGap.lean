import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Inner

/- The CRT and divisor estimates are imported from the verified Ramanujan cutoff proof
   by @zc635, goldbach-proofs commit 2fac6a7d4e22b0f71800888c0686b929710c3fec. -/

namespace TwoSidedMajorant

noncomputable def allowance (N a g q t r : ℕ) : ℝ :=
  if g.Coprime N ∧ a*t*r < N ∧ Nat.ModEq g q t then
    (g.gcd (N-a*t*r):ℝ) / g else 0

theorem allowance_nonneg (N a g q t r : ℕ) : 0 ≤ allowance N a g q t r := by
  unfold allowance
  split_ifs <;> positivity

end TwoSidedMajorant

namespace TwoSidedMajorant
open Finset

def source (N a q J : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc (J+1) N) ×ˢ (Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
    x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))

def indexG (x y : ℕ × ℕ) := (x.1*x.2).gcd (y.1*y.2)
def selected (N a q J K : ℕ) := (source N a q J).filter (fun x => K < x.1*x.2)
def partners (N a q t J K R lo hi : ℕ) (x : ℕ × ℕ) :=
  (source N a t J).filter (fun y =>
    K < y.1*y.2 ∧ R ≤ hi * (x.1*x.2).lcm (y.1*y.2) ∧ lo < indexG x y ∧
    indexG x y ≤ hi ∧ indexG x y ∣ max q t - min q t)

noncomputable def mods (N B k l : ℕ) :=
  (k.lcm l).divisors.filter (fun m =>
    B < m ∧ ⌊(N:ℝ)^(21/200000:ℝ)⌋₊ <
      (∏ p ∈ m.primeFactors.filter (fun p => ¬ p^m.factorization p ∣ l), p^m.factorization p) ∧
    ⌊(N:ℝ)^(21/200000:ℝ)⌋₊ <
      (∏ p ∈ m.primeFactors.filter (fun p => ¬ p^m.factorization p ∣ k), p^m.factorization p))

noncomputable def originalKernel (N a q t D k l B : ℕ) (I : Finset ℕ) : ℝ :=
  (∑ b ∈ (range (k.lcm l)).filter (fun b =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
    ∑ m ∈ mods N B k l, ∑ d ∈ m.divisors, (d:ℝ) * (ArithmeticFunction.moebius (m/d):ℝ) *
       (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
        ((I.card : ℝ) * D.totient) / ((D:ℝ)*d))) / (k.lcm l : ℝ)

theorem source_props {N a q J : ℕ} {x : ℕ × ℕ} (hx : x ∈ source N a q J) :
    x ∈ (Icc 1 N) ×ˢ (Icc 1 N) ∧ x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N) := by
  obtain ⟨hbox,hs,hcop⟩ := mem_filter.mp hx
  obtain ⟨hx1,hx2⟩ := mem_product.mp hbox
  obtain ⟨h1,h1'⟩ := mem_Icc.mp hx1
  obtain ⟨h2,h2'⟩ := mem_Icc.mp hx2
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,h1'⟩,mem_Icc.mpr ⟨by omega,h2'⟩⟩,hs,hcop⟩

theorem gap_modEq {g q t : ℕ} (h : g ∣ max q t - min q t) : Nat.ModEq g q t := by
  rcases le_total q t with hqt|htq
  · rw [max_eq_right hqt, min_eq_left hqt] at h
    exact (Nat.modEq_iff_dvd' hqt).mpr h
  · rw [max_eq_left htq, min_eq_right htq] at h
    exact ((Nat.modEq_iff_dvd' htq).mpr h).symm

end TwoSidedMajorant

namespace TwoSidedMajorant
open Finset

private def size (x : ℕ × ℕ) := x.1*x.2
private noncomputable def absWeight (x : ℕ × ℕ) :=
  |(ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2| / (size x : ℝ)

/-- A fixed-gcd source costs at most τ(z) times two logarithms, and yields
the gcd(g,z)/g factor needed to cancel the shared divisor in 1/lcm(k,l).
The source can be any subset satisfying its original conditions. -/
theorem gcd_weighted_source (N g z : ℕ) (hN : 3 ≤ N) (hg : 1 ≤ g) (hz : 1 ≤ z)
    (S : Finset (ℕ × ℕ)) (hS : ∀ x ∈ S, x ∈ (Icc 1 N) ×ˢ (Icc 1 N) ∧
      x.1*x.2 ≤ N ∧ g ∣ x.1*x.2) :
    (∑ x ∈ S, (Nat.gcd (x.1*x.2) z : ℝ) *
      (|(ArithmeticFunction.moebius x.1 : ℝ)*ArithmeticFunction.vonMangoldt x.2| /
        ((x.1*x.2 : ℕ) : ℝ))) ≤
       (z.divisors.card : ℝ) * ((2*(Real.log N)^2) * (g.gcd z : ℝ)/(g:ℝ)) := by
  classical
  have per (d : ℕ) (hd : d ∈ z.divisors) :
      (∑ x ∈ S.filter (fun x => (size x).gcd z = d), (d:ℝ)*absWeight x) ≤
          (2*(Real.log N)^2) * (g.gcd z : ℝ)/(g:ℝ) := by
    have hd' := Nat.dvd_of_mem_divisors hd
    have hdpos := Nat.pos_of_dvd_of_pos hd' hz
    have hm := Nat.lcm_pos hg hdpos
    have hsub : S.filter (fun x => (size x).gcd z = d) ⊆
        ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun x : ℕ × ℕ => size x ≤ N ∧ g.lcm d ∣ size x) := by
      intro x hx
      obtain ⟨hs,he⟩ := mem_filter.mp hx
      obtain ⟨hbox,hn,hgk⟩ := hS x hs
      exact mem_filter.mpr ⟨hbox,hn,Nat.lcm_dvd hgk (he ▸ Nat.gcd_dvd_left (size x) z)⟩
    rw [← mul_sum]
    calc
      _ ≤ (d:ℝ)*((2*(Real.log N)^2)/(g.lcm d : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold absWeight; positivity)).trans
          (AlpogeAquilaCutoffGap.sum_y_dvd_w_le (g.lcm d) N hm hN)
      _ = (2*(Real.log N)^2)*(g.gcd d : ℝ)/(g:ℝ) := by
        have hgl : (g.gcd d : ℝ)*(g.lcm d : ℝ) = (g:ℝ)*d := by exact_mod_cast Nat.gcd_mul_lcm g d
        have hg0 : (g:ℝ) ≠ 0 := by positivity
        have hm0 : (g.lcm d : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        linear_combination -(Real.log N)^2*hgl
      _ ≤ _ := by
        gcongr
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left z hg)
          (Nat.dvd_gcd (Nat.gcd_dvd_left g d) ((Nat.gcd_dvd_right g d).trans hd'))
  have hmaps : ∀ x ∈ S, (size x).gcd z ∈ z.divisors :=
    fun x _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩
  change (∑ x ∈ S, ((size x).gcd z : ℝ) * absWeight x) ≤ _
  rw [← sum_fiberwise_of_maps_to (g := fun x => (size x).gcd z) hmaps]
  calc
    _ = ∑ d ∈ z.divisors, ∑ x ∈ S.filter (fun x => (size x).gcd z = d), (d:ℝ)*absWeight x := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum per

end TwoSidedMajorant

namespace TwoSidedMajorant

private theorem gcd_lcm_right_distrib (k l d : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (k.lcm l).gcd d = (k.gcd d).lcm (l.gcd d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hkl := (Nat.lcm_pos hk hl).ne'
  have hkd := (Nat.gcd_pos_of_pos_left d hk).ne'
  have hld := (Nat.gcd_pos_of_pos_left d hl).ne'
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left d (Nat.lcm_pos hk hl)).ne'
    (Nat.lcm_ne_zero hkd hld)
  rw [Nat.factorization_gcd hkl hd, Nat.factorization_lcm hk.ne' hl.ne',
    Nat.factorization_lcm hkd hld, Nat.factorization_gcd hk.ne' hd,
    Nat.factorization_gcd hl.ne' hd]
  ext p
  exact inf_sup_right (k.factorization p) (l.factorization p) (d.factorization p)

/-- The normalized common-divisor weight factors with a single overlap correction. -/
theorem gcd_lcm_ratio (k l d : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ((k.lcm l).gcd d : ℝ) / (k.lcm l : ℝ) =
      (k.gcd l : ℝ) / ((k.gcd l).gcd d : ℝ) *
      ((k.gcd d : ℝ) / k) * ((l.gcd d : ℝ) / l) := by
  have hinf : (k.gcd d).gcd (l.gcd d) = (k.gcd l).gcd d := by
    simp only [Nat.gcd_assoc, Nat.gcd_left_comm d l, Nat.gcd_self]
  have hnum : (((k.gcd l).gcd d : ℕ) : ℝ) * ((k.lcm l).gcd d : ℝ) =
      (k.gcd d : ℝ) * (l.gcd d : ℝ) := by
    have h := Nat.gcd_mul_lcm (k.gcd d) (l.gcd d)
    rw [hinf, ← gcd_lcm_right_distrib k l d hk hl] at h
    exact_mod_cast h
  have hden : (k.gcd l : ℝ) * (k.lcm l : ℝ) = (k : ℝ) * l := by
    exact_mod_cast Nat.gcd_mul_lcm k l
  have hs : (k.lcm l : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hk hl).ne'
  have hj : ((k.gcd l).gcd d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left d (Nat.gcd_pos_of_pos_left l hk)).ne'
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hl' : (l : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (k : ℝ) * l * hnum - (k.gcd d : ℝ) * (l.gcd d : ℝ) * hden

/-- Turn a CRT root into the common divisor of the reflected source value. -/
theorem gcd_crt_reflection {k c b r N : ℕ} (hc : k.Coprime c)
    (hroot : c*b ≡ N [MOD k]) (hr : c*r ≤ N) :
    k.gcd (((b : ℤ) - r).natAbs) = k.gcd (N - c*r) := by
  have hroot' : (c : ℤ) * b ≡ N [ZMOD k] := by
    simpa using Int.natCast_modEq_iff.mpr hroot
  have hsub : (c : ℤ) * ((b : ℤ) - r) ≡ ((N-c*r : ℕ) : ℤ) [ZMOD k] := by
    rw [Int.natCast_sub hr, Int.natCast_mul, mul_sub]
    exact hroot'.sub (Int.ModEq.refl _)
  have h : (((c : ℤ) * ((b : ℤ) - r)).gcd k) = ((N-c*r : ℕ) : ℤ).gcd k := by
    rw [← Int.gcd_emod _ (k : ℤ), ← Int.gcd_emod ((N-c*r : ℕ) : ℤ) (k : ℤ)]
    rw [show ((c : ℤ) * ((b : ℤ) - r)) % k = ((N-c*r : ℕ) : ℤ) % k from hsub]
  simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.gcd_comm _ k, Nat.gcd_mul_right_right_of_gcd_eq_one hc.gcd_eq_one] using h

/-- Pointwise factorization in the original CRT variables. The two source weights
use exactly the gcd factors entering the separate weighted source estimates. -/
theorem crt_gcd_lcm_ratio (N a q t k l b r : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hq : k.Coprime (a*q)) (ht : l.Coprime (a*t))
    (hbq : a*q*b ≡ N [MOD k]) (hbt : a*t*b ≡ N [MOD l])
    (hrq : a*q*r ≤ N) (hrt : a*t*r ≤ N) :
    ((k.lcm l).gcd (((b : ℤ) - r).natAbs) : ℝ) / (k.lcm l : ℝ) =
      (k.gcd l : ℝ) / ((k.gcd l).gcd (N-a*q*r) : ℝ) *
      ((k.gcd (N-a*q*r) : ℝ) / k) * ((l.gcd (N-a*t*r) : ℝ) / l) := by
  have hkg := Nat.gcd_dvd_left k l
  rw [gcd_lcm_ratio k l _ hk hl, gcd_crt_reflection hq hbq hrq,
    gcd_crt_reflection ht hbt hrt,
    gcd_crt_reflection (hq.of_dvd_left hkg) (hbq.of_dvd hkg) hrq]

end TwoSidedMajorant

namespace TwoSidedTail

/-- Any subcollection of the frozen row moduli, with both nesting levels and the
normalizing reciprocal included. This majorant also permits r=b. -/
theorem filtered_ramanujan_majorant (s r b : ℕ) (hs : 0 < s) (S : Finset ℕ)
    (hS : S ⊆ s.divisors) :
    |(∑ m ∈ S, ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (if r % d = b % d then 1 else 0)) / (s : ℝ)| ≤
      (s.divisors.card : ℝ)^2 * (s.gcd ((b : ℤ)-(r : ℤ)).natAbs : ℝ) / (s : ℝ) := by
  let G := s.gcd ((b : ℤ)-(r : ℤ)).natAbs
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hs
  let f (m d : ℕ) : ℝ := (d : ℝ)*(ArithmeticFunction.moebius (m/d) : ℝ) *
    (if r % d = b % d then 1 else 0)
  have hf {m d : ℕ} (hm : m ∈ S) (hd : d ∈ m.divisors) : |f m d| ≤ (G : ℝ) := by
    dsimp only [f]
    split_ifs with h
    · have hmod : Nat.ModEq d r b := h
      have hdg : d ∣ G := Nat.dvd_gcd
        ((Nat.dvd_of_mem_divisors hd).trans (Nat.dvd_of_mem_divisors (hS hm)))
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hmod)))
      have hmu : |(ArithmeticFunction.moebius (m/d) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m/d)
      rw [mul_one, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      calc
        _ ≤ (d : ℝ)*1 := mul_le_mul_of_nonneg_left hmu (Nat.cast_nonneg d)
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hG hdg)
    · simp
  simp only [abs_div, abs_of_nonneg (show 0 ≤ (s : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg s)
  change |∑ m ∈ S, ∑ d ∈ m.divisors, f m d| ≤ (s.divisors.card : ℝ)^2 * (G : ℝ)
  calc
    _ ≤ ∑ m ∈ S, |∑ d ∈ m.divisors, f m d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ S, (s.divisors.card : ℝ) * (G : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      calc
        _ ≤ ∑ d ∈ m.divisors, |f m d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ m.divisors, (G : ℝ) := Finset.sum_le_sum fun _ hd => hf hm hd
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg G)
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hs.ne' (Nat.dvd_of_mem_divisors (hS hm)))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hS

end TwoSidedTail

namespace TwoSidedMajorant
open Finset

/-- The frozen kernel at a single row, with an arbitrary sieve of divisors. -/
noncomputable def fixedRow (N a q t r k l : ℕ) (mods : Finset ℕ) : ℝ :=
  (∑ b ∈ (range (k.lcm l)).filter (fun b : ℕ =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
    ∑ m ∈ mods, ∑ d ∈ m.divisors,
      (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (if r % d = b % d then 1 else 0)) / (k.lcm l : ℝ)

theorem fixedRow_le (N a q t r k l : ℕ) (mods : Finset ℕ)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hq : k.Coprime (a*q)) (ht : l.Coprime (a*t))
    (hgap : k.gcd l ∣ max q t - min q t) (hrq : a*q*r ≤ N) (hrt : a*t*r ≤ N)
    (hmods : mods ⊆ (k.lcm l).divisors) :
    |fixedRow N a q t r k l mods| ≤ ((k.lcm l).divisors.card : ℝ)^2 *
      ((k.gcd l : ℝ) / ((k.gcd l).gcd (N-a*q*r) : ℝ) *
        ((k.gcd (N-a*q*r) : ℝ) / k) * ((l.gcd (N-a*t*r) : ℝ) / l)) := by
  obtain ⟨b, hb, hu⟩ := AlpogeAquilaCutoffGap.crt_system_unique_and_exists N a q t k l
    hk hl hq ht hgap
  have hsingle : (range (k.lcm l)).filter (fun j : ℕ =>
      (a*q*j) % k = N % k ∧ (a*t*j) % l = N % l) = {b} := by
    ext j
    simp only [mem_singleton]
    exact ⟨hu j, fun h => h ▸ hb⟩
  obtain ⟨hbq,hbt⟩ := (mem_filter.mp hb).2
  rw [fixedRow, hsingle, sum_singleton,
    ← crt_gcd_lcm_ratio N a q t k l b r hk hl hq ht hbq hbt hrq hrt, ← mul_div_assoc]
  exact TwoSidedTail.filtered_ramanujan_majorant _ _ _ (Nat.lcm_pos hk hl) _ hmods

def sourceSize (x : ℕ × ℕ) : ℕ := x.1*x.2
noncomputable def sourceWeight (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
private noncomputable def density (z : ℕ) (x : ℕ × ℕ) : ℝ :=
  ((sourceSize x).gcd z : ℝ) * (|sourceWeight x| / (sourceSize x : ℝ))

/-- An arbitrary subset of the frozen source, already restricted to multiples of g. -/
def sourceSupported (N g : ℕ) (X : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ X, x ∈ (Icc 1 N) ×ˢ (Icc 1 N) ∧ sourceSize x ≤ N ∧ g ∣ sourceSize x

private theorem density_sum_le (N g z : ℕ) (E : ℝ) (X : Finset (ℕ × ℕ))
    (hN : 3 ≤ N) (hg : 1 ≤ g) (hz : 1 ≤ z) (hX : sourceSupported N g X)
    (he : 0 ≤ E) (hzE : (z.divisors.card : ℝ) ≤ E) (hlog : 2*(Real.log N)^2 ≤ E) :
    ∑ x ∈ X, density z x ≤ E^2 * ((g.gcd z : ℝ) / g) := by
  apply (gcd_weighted_source N g z hN hg hz X hX).trans
  calc
    _ = ((z.divisors.card : ℝ)*(2*(Real.log N)^2))*((g.gcd z : ℝ)/g) := by ring
    _ ≤ (E*E)*((g.gcd z : ℝ)/g) := by gcongr
    _ = _ := by ring

/-- The full absolute mass of a fixed-gcd fiber at one row. Each left source
can have its own set of permitted right partners and its own divisor sieve. -/
theorem fixed_pair_mass (N a q t r g : ℕ) (E : ℝ) (X Y : Finset (ℕ × ℕ))
    (partners : (ℕ × ℕ) → Finset (ℕ × ℕ)) (mods : ℕ → ℕ → Finset ℕ)
    (hN : 3 ≤ N) (hg : 1 ≤ g) (he : 1 ≤ E) (hgap : g ∣ max q t - min q t)
    (hrq : a*q*r < N) (hrt : a*t*r < N)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ N^2 → (n.divisors.card : ℝ) ≤ E)
    (hlog : 2*(Real.log N)^2 ≤ E)
    (hX : sourceSupported N g X) (hY : sourceSupported N g Y)
    (hp : ∀ x ∈ X, partners x ⊆ Y)
    (hpair : ∀ x ∈ X, ∀ y ∈ partners x,
      (sourceSize x).gcd (sourceSize y) = g ∧ (sourceSize x).Coprime (a*q) ∧
      (sourceSize y).Coprime (a*t) ∧ mods (sourceSize x) (sourceSize y) ⊆
      ((sourceSize x).lcm (sourceSize y)).divisors) :
    ∑ x ∈ X, ∑ y ∈ partners x,
      |sourceWeight x * sourceWeight y * fixedRow N a q t r (sourceSize x) (sourceSize y)
        (mods (sourceSize x) (sourceSize y))| ≤
        E^6 * ((g.gcd (N-a*t*r) : ℝ) / g) := by
  let zq := N-a*q*r
  let zt := N-a*t*r
  let K := E^2 * ((g : ℝ) / (g.gcd zq : ℝ))
  have hE : 0 ≤ E := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hn2 : N ≤ N^2 := by nlinarith
  have hzq : 1 ≤ zq := by dsimp [zq]; omega
  have hzt : 1 ≤ zt := by dsimp [zt]; omega
  have hleft := density_sum_le N g zq E X hN hg hzq hX hE
    (hdiv zq hzq ((Nat.sub_le _ _).trans hn2)) hlog
  have hright := density_sum_le N g zt E Y hN hg hzt hY hE
    (hdiv zt hzt ((Nat.sub_le _ _).trans hn2)) hlog
  have hn (z : ℕ) (x : ℕ × ℕ) : 0 ≤ density z x := by unfold density; positivity
  have point (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ partners x) :
      |sourceWeight x * sourceWeight y * fixedRow N a q t r (sourceSize x) (sourceSize y)
        (mods (sourceSize x) (sourceSize y))| ≤ K * density zq x * density zt y := by
    obtain ⟨hgxy,hcopq,hcopt,hm⟩ := hpair x hx y hy
    obtain ⟨hboxx,hxN,_⟩ := hX x hx
    obtain ⟨hboxy,hyN,_⟩ := hY y (hp x hx hy)
    have pos {u : ℕ × ℕ} (hu : u ∈ (Icc 1 N) ×ˢ (Icc 1 N)) : 0 < sourceSize u := by
      obtain ⟨h1,h2⟩ := mem_product.mp hu
      exact Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1
    have hs := Nat.lcm_pos (pos hboxx) (pos hboxy)
    have hsn : (sourceSize x).lcm (sourceSize y) ≤ N^2 :=
      (Nat.lcm_le_mul (pos hboxx) (pos hboxy)).trans (by simpa [sq] using Nat.mul_le_mul hxN hyN)
    have htau := hdiv _ hs hsn
    have hrow := fixedRow_le N a q t r _ _ _ (pos hboxx) (pos hboxy) hcopq hcopt
      (hgxy ▸ hgap) hrq.le hrt.le hm
    rw [hgxy] at hrow
    rw [abs_mul, abs_mul]
    apply (mul_le_mul_of_nonneg_left hrow (by positivity)).trans
    calc
      _ ≤ (|sourceWeight x| * |sourceWeight y|) * (E^2 * ((g : ℝ)/(g.gcd zq : ℝ) *
        (((sourceSize x).gcd zq : ℝ)/(sourceSize x : ℝ)) *
        (((sourceSize y).gcd zt : ℝ)/(sourceSize y : ℝ)))) := by gcongr
      _ = _ := by dsimp only [K,density]; ring
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ partners x, K * density zq x * density zt y :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => point x hx y hy
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y, K * density zq x * density zt y := by
      apply sum_le_sum
      intro x hx
      exact sum_le_sum_of_subset_of_nonneg (hp x hx)
        (fun y _ _ => mul_nonneg (mul_nonneg hK (hn _ _)) (hn _ _))
    _ = K * (∑ x ∈ X, density zq x) * (∑ y ∈ Y, density zt y) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ K * (E^2 * ((g.gcd zq : ℝ) / g)) * (E^2 * ((g.gcd zt : ℝ) / g)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hleft hK) hright
        (sum_nonneg (fun y _ => hn _ y)) (by positivity)
    _ = _ := by
      have hg0 : (g:ℝ) ≠ 0 := by positivity
      have hd0 : (g.gcd zq : ℝ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left zq hg).ne'
      dsimp only [K]
      change _ = E^6 * ((g.gcd zt : ℝ) / g)
      field_simp

/-- One may use the original unfiltered source sets when the partner relation
fixes the gcd. Empty partner fibers contribute zero on the outer complement. -/
theorem fixed_pair_unrestricted (N a q t r g : ℕ) (E : ℝ) (X Y : Finset (ℕ × ℕ))
    (partners : (ℕ × ℕ) → Finset (ℕ × ℕ)) (mods : ℕ → ℕ → Finset ℕ)
    (hN : 3 ≤ N) (hg : 1 ≤ g) (he : 1 ≤ E) (hgap : g ∣ max q t - min q t)
    (hrq : a*q*r < N) (hrt : a*t*r < N)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ N^2 → (n.divisors.card : ℝ) ≤ E)
    (hlog : 2*(Real.log N)^2 ≤ E)
    (hX : sourceSupported N 1 X) (hY : sourceSupported N 1 Y)
    (hp : ∀ x ∈ X, partners x ⊆ Y)
    (hpair : ∀ x ∈ X, ∀ y ∈ partners x,
      (sourceSize x).gcd (sourceSize y) = g ∧ (sourceSize x).Coprime (a*q) ∧
      (sourceSize y).Coprime (a*t) ∧ mods (sourceSize x) (sourceSize y) ⊆
        ((sourceSize x).lcm (sourceSize y)).divisors) :
    ∑ x ∈ X, ∑ y ∈ partners x,
      |sourceWeight x * sourceWeight y * fixedRow N a q t r (sourceSize x) (sourceSize y)
        (mods (sourceSize x) (sourceSize y))| ≤
        E^6 * ((g.gcd (N-a*t*r) : ℝ) / g) := by
  let Xg := X.filter (fun x => g ∣ sourceSize x)
  let Yg := Y.filter (fun y => g ∣ sourceSize y)
  have fiber {Z : Finset (ℕ × ℕ)} (hZ : sourceSupported N 1 Z) :
      sourceSupported N g (Z.filter (fun x => g ∣ sourceSize x)) := by
    intro x hx
    obtain ⟨hxZ,hgx⟩ := mem_filter.mp hx
    exact ⟨(hZ x hxZ).1, (hZ x hxZ).2.1, hgx⟩
  have hpg : ∀ x ∈ Xg, partners x ⊆ Yg := by
    intro x hx y hy
    have hxX := (mem_filter.mp hx).1
    have hxy := (hpair x hxX y hy).1
    exact mem_filter.mpr ⟨hp x hxX hy, hxy ▸ Nat.gcd_dvd_right _ _⟩
  have hmass := fixed_pair_mass N a q t r g E Xg Yg partners mods hN hg he hgap
    hrq hrt hdiv hlog (fiber hX) (fiber hY) hpg
    (fun x hx => hpair x (mem_filter.mp hx).1)
  apply le_trans (le_of_eq ?_) hmass
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hnot
  have hempty : partners x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hnot (mem_filter.mpr ⟨hx, (hpair x hx y hy).1 ▸ Nat.gcd_dvd_left _ _⟩)
  simp [hempty]

end TwoSidedMajorant

namespace TwoSidedMajorant
open Finset

theorem sum_bound_by_rows_and_fibers {α β : Type*} (S : Finset α) (Y : α → Finset β)
    (I I' G G' : Finset ℕ) (idx : α → β → ℕ) (f : α → β → ℕ → ℝ)
    (B : ℕ → ℕ → ℝ) (hI : I ⊆ I') (hG : G ⊆ G')
    (hmap : ∀ x ∈ S, ∀ y ∈ Y x, idx x y ∈ G) (hB : ∀ r g, 0 ≤ B r g)
    (hf : ∀ r ∈ I, ∀ g ∈ G,
      |∑ x ∈ S, ∑ y ∈ (Y x).filter (fun y => idx x y = g), f x y r| ≤ B r g) :
    |∑ x ∈ S, ∑ y ∈ Y x, ∑ r ∈ I, f x y r| ≤ ∑ r ∈ I', ∑ g ∈ G', B r g := by
  have rows (x : α) (hx : x ∈ S) (r : ℕ) :
      ∑ y ∈ Y x, f x y r =
        ∑ g ∈ G, ∑ y ∈ (Y x).filter (fun y => idx x y = g), f x y r :=
    (sum_fiberwise_of_maps_to (g := idx x) (hmap x hx) _).symm
  have swap : (∑ x ∈ S, ∑ y ∈ Y x, ∑ r ∈ I, f x y r) =
      ∑ r ∈ I, ∑ g ∈ G, ∑ x ∈ S, ∑ y ∈ (Y x).filter (fun y => idx x y = g), f x y r := by
    calc
      _ = ∑ x ∈ S, ∑ r ∈ I, ∑ y ∈ Y x, f x y r := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ r ∈ I, ∑ x ∈ S, ∑ y ∈ Y x, f x y r := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro r _
        exact (sum_congr rfl (fun x hx => rows x hx r)).trans sum_comm
  rw [swap]
  exact (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum (fun r hr => (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (fun g hg => hf r hr g hg)).trans <|
        sum_le_sum_of_subset_of_nonneg hG (fun g _ _ => hB r g))).trans <|
      sum_le_sum_of_subset_of_nonneg hI (fun r _ _ => sum_nonneg (fun g _ => hB r g))

end TwoSidedMajorant

namespace TwoSidedRows

/-- The density contribution of the exact kernel vanishes on each retained
modulus, before summing over rows or coefficients. -/
theorem centered_row (m D b : ℕ) (hm : 1 < m) (I : Finset ℕ) :
    (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
      (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
       ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) =
    ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
      ((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) := by
  have hμ : (∑ d ∈ m.divisors, ArithmeticFunction.moebius (m/d)) = 0 := by
    rw [Nat.sum_div_divisors m ArithmeticFunction.moebius, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)]
  have hμR : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ)) = 0 := by
    exact_mod_cast hμ
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, sub_eq_self]
  calc
    _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ) *
        ((I.card : ℝ) * (D.totient : ℝ) / D) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [div_mul_eq_div_div]
      field_simp
    _ = 0 := by rw [← Finset.sum_mul, hμR, zero_mul]


end TwoSidedRows

namespace TwoSidedMajorant
open Finset

/-- Expand the centered frozen kernel in the row variable before summing the
Vaughan weights. The CRT roots and the collection of retained moduli can vary. -/
theorem expand_rows (s D : ℕ) (roots S I : Finset ℕ) (hS : ∀ m ∈ S, 1 < m) :
    (∑ b ∈ roots, ∑ m ∈ S, ∑ d ∈ m.divisors,
      (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
            ((I.card : ℝ) * D.totient) / ((D : ℝ) * d))) / s =
    ∑ r ∈ I.filter (fun r => r.Coprime D), ∑ b ∈ roots,
      (∑ m ∈ S, ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
          (if r % d = b % d then 1 else 0)) / (s : ℝ) := by
  classical
  let V := I.filter (fun r => r.Coprime D)
  have row (b m : ℕ) (hm : m ∈ S) :
      (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
            ((I.card : ℝ) * D.totient) / ((D : ℝ) * d))) =
      ∑ r ∈ V, ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
          (if r % d = b % d then 1 else 0) := by
    rw [TwoSidedRows.centered_row m D b (hS m hm) I, Finset.sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← mul_sum]
    congr 1
    simp only [V, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  let f := fun (b m r : ℕ) => ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
          (if r % d = b % d then 1 else 0)
  have hb (b : ℕ) :
      (∑ m ∈ S, ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
            ((I.card : ℝ) * D.totient) / ((D : ℝ) * d))) =
      ∑ r ∈ V, ∑ m ∈ S, f b m r :=
    (sum_congr rfl (fun m hm => row b m hm)).trans sum_comm
  simp_rw [hb]
  rw [Finset.sum_comm]
  simp only [sum_div, f, V]

end TwoSidedMajorant

namespace TwoSidedMajorant
open Finset

theorem local_bound (N a q t J K R lo hi B D : ℕ) (E A1 A2 : ℝ) (I : Finset ℕ)
    (hN : 3 ≤ N) (he : 1 ≤ E) (hB : 1 ≤ B)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ N^2 → (n.divisors.card : ℝ) ≤ E)
    (hlog : 2 * (Real.log N)^2 ≤ E) (h1 : |A1| ≤ E) (h2 : |A2| ≤ E)
    (hI : I ⊆ Ico R (2*R)) (hR : ∀ r ∈ I, a*q*r < N ∧ a*t*r < N) :
    |∑ x ∈ selected N a q J K, ∑ y ∈ partners N a q t J K R lo hi x,
      A1*A2*sourceWeight x*sourceWeight y*
        originalKernel N a q t D (sourceSize x) (sourceSize y) B I| ≤
      E^8 * (∑ r ∈ Ico R (2*R), ∑ g ∈ Ioc lo hi, allowance N a g q t r) := by
  classical
  let X := selected N a q J K
  let Y := source N a t J
  let P := partners N a q t J K R lo hi
  let I' := I.filter (fun r => r.Coprime D)
  let G := (Ioc lo hi).filter (fun g => g.Coprime N ∧ g ∣ max q t - min q t)
  let f := fun x y r => sourceWeight x * sourceWeight y *
    fixedRow N a q t r (sourceSize x) (sourceSize y) (mods N B (sourceSize x) (sourceSize y))
  have hE : 0 ≤ E := by linarith
  have hxS {x : ℕ × ℕ} (hx : x ∈ X) : x ∈ source N a q J := (mem_filter.mp hx).1
  have hyS {x y : ℕ × ℕ} (hy : y ∈ P x) : y ∈ Y := (mem_filter.mp hy).1
  have hsupX : sourceSupported N 1 X := by
    intro x hx
    have h := source_props (hxS hx)
    exact ⟨h.1,h.2.1,one_dvd _⟩
  have hsupY : sourceSupported N 1 Y := by
    intro y hy
    have h := source_props hy
    exact ⟨h.1,h.2.1,one_dvd _⟩
  have hmap (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ P x) : indexG x y ∈ G := by
    have hh := (mem_filter.mp hy).2
    have hc := ((source_props (hxS hx)).2.2.of_dvd_right (dvd_mul_left N (a*q))).of_dvd_left
      (Nat.gcd_dvd_left (sourceSize x) (sourceSize y))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh.2.2.1,hh.2.2.2.1⟩,hc,hh.2.2.2.2⟩
  have fiber (r : ℕ) (hr : r ∈ I') (g : ℕ) (hg : g ∈ G) :
      |∑ x ∈ X, ∑ y ∈ (P x).filter (fun y => indexG x y = g), f x y r| ≤
        E^6 * allowance N a g q t r := by
    have hrg := hR r (mem_filter.mp hr).1
    obtain ⟨hgr,hgN,hgap⟩ := mem_filter.mp hg
    have hgpos : 1 ≤ g := by have := (mem_Ioc.mp hgr).1; omega
    rw [allowance,ite_eq_left ⟨hgN,hrg.2,gap_modEq hgap⟩]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun x (_ : x ∈ X) => abs_sum_le_sum_abs _ _)).trans
    apply fixed_pair_unrestricted N a q t r g E X Y _ (mods N B)
      hN hgpos he hgap hrg.1 hrg.2 hdiv hlog hsupX hsupY
    · intro x _ y hy
      exact hyS (mem_filter.mp hy).1
    · intro x hx y hy
      obtain ⟨hyp,hgxy⟩ := mem_filter.mp hy
      exact ⟨hgxy,(source_props (hxS hx)).2.2.of_dvd_right (dvd_mul_right (a*q) N),
        (source_props (hyS hyp)).2.2.of_dvd_right (dvd_mul_right (a*t) N),filter_subset _ _⟩
  have converted (x y : ℕ × ℕ) :
      originalKernel N a q t D (sourceSize x) (sourceSize y) B I =
        ∑ r ∈ I', fixedRow N a q t r (sourceSize x) (sourceSize y)
          (mods N B (sourceSize x) (sourceSize y)) := by
    unfold originalKernel
    rw [expand_rows _ _ _ _ _ (fun m hm => lt_of_le_of_lt hB (mem_filter.mp hm).2.1)]
    simp only [fixedRow, sum_div, I']
  have hrewrite : (∑ x ∈ X, ∑ y ∈ P x,
      A1*A2*sourceWeight x*sourceWeight y*originalKernel N a q t D (sourceSize x) (sourceSize y) B I) =
      (A1*A2) * (∑ x ∈ X, ∑ y ∈ P x, ∑ r ∈ I', f x y r) := by
    simp only [Finset.mul_sum,converted,f,mul_assoc]
  change |∑ x ∈ X, ∑ y ∈ P x, _| ≤ _
  rw [hrewrite, abs_mul, abs_mul]
  have hb := sum_bound_by_rows_and_fibers X P I' (Ico R (2*R)) G (Ioc lo hi) indexG f
    (fun r g => E^6 * allowance N a g q t r) ((filter_subset _ _).trans hI)
    (filter_subset _ _) hmap (fun r g => mul_nonneg (by positivity) (allowance_nonneg ..)) fiber
  have hc : |A1| * |A2| ≤ E*E := mul_le_mul h1 h2 (abs_nonneg _) hE
  apply (mul_le_mul hc hb (abs_nonneg _) (mul_self_nonneg E)).trans
  simp only [← mul_sum]
  exact le_of_eq (by ring)

end TwoSidedMajorant

namespace TwoSidedTail

/-- An arbitrary set of positive integers at most X contained in a single residue class. -/
theorem bucket_budget {X d : ℕ} (_hd : 0 < d) (hdX : d ≤ X) (S : Finset ℕ)
    (hX : ∀ t ∈ S, t ≤ X) (hmod : ∀ t ∈ S, ∀ u ∈ S, Nat.ModEq d t u) :
    d * S.card ≤ 2 * X := by
  have hcard : S.card ≤ X/d+1 := by
    simpa using (Finset.card_le_card_of_injOn (t := Finset.range (X/d+1)) (fun t => t/d)
      (by intro t ht; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hX t ht))))
      (by
        intro t ht u hu h
        dsimp at h
        have hres : t % d = u % d := hmod t ht u hu
        calc
          t = t % d + d*(t/d) := (Nat.mod_add_div t d).symm
          _ = u % d + d*(u/d) := by rw [hres,h]
          _ = u := Nat.mod_add_div u d) : S.card ≤ (Finset.range (X/d+1)).card)
  have hpart : d*(X/d) ≤ X := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self X d
  calc
    _ ≤ d*(X/d+1) := Nat.mul_le_mul_left d hcard
    _ ≤ 2*X := by rw [Nat.mul_add,Nat.mul_one]; omega

theorem valid_t_gcd_budget (g N a r X : ℕ) (hg : 0 < g) (hgX : g ≤ X)
    (hcop : g.Coprime N) :
    ∑ t ∈ (Finset.Icc 1 X).filter (fun t => a*t*r<N), g.gcd (N-a*t*r) ≤
      2*X*g.divisors.card := by
  let S := (Finset.Icc 1 X).filter (fun t => a*t*r<N)
  have budget {d : ℕ} (hd : d ∈ g.divisors) :
      (∑ t ∈ S, if d ∣ N-a*t*r then d else 0) ≤ 2*X := by
    let F := S.filter (fun t => d ∣ N-a*t*r)
    have htmod (t : ℕ) (ht : t ∈ F) : Nat.ModEq d (a*r*t) N := by
      have hh := Finset.mem_filter.mp ht
      have hlt := (Finset.mem_filter.mp hh.1).2
      rw [mul_right_comm]
      exact (Nat.modEq_iff_dvd' hlt.le).mpr hh.2
    have hX : ∀ t ∈ F, t ≤ X := by
      intro t ht
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
    have hmod : ∀ t ∈ F, ∀ u ∈ F, Nat.ModEq d t u := by
      intro t ht u hu
      have he := htmod t ht
      have hNd := hcop.symm.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      have H : (a*r*t).Coprime d := he.gcd_eq.trans hNd
      exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_mul_iff_left.mp H).1).symm
        (he.trans (htmod u hu).symm)
    have h := bucket_budget (Nat.pos_of_mem_divisors hd)
      ((Nat.le_of_dvd hg (Nat.dvd_of_mem_divisors hd)).trans hgX) F hX hmod
    rw [← Finset.sum_filter]
    simpa only [F, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using h
  change ∑ t ∈ S, _ ≤ _
  calc
    _ ≤ ∑ t ∈ S, ∑ d ∈ g.divisors, if d ∣ N-a*t*r then d else 0 := by
      apply Finset.sum_le_sum
      intro t _
      let k := g.gcd (N-a*t*r)
      have hk : k ∈ g.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hg.ne'⟩
      have hk' : k ∣ N-a*t*r := Nat.gcd_dvd_right _ _
      simpa only [ite_eq_left hk'] using Finset.single_le_sum
        (f := fun d => if d ∣ N-a*t*r then d else 0) (fun _ _ => Nat.zero_le _) hk
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _d ∈ g.divisors, 2*X := Finset.sum_le_sum fun _ hd => budget hd
    _ = _ := by simp [Nat.mul_comm]

/-- Ordered pair estimate for the exact congruence q=t mod g. Keeping further
conditions on the two variables can only decrease this nonnegative sum. -/
theorem normalized_pair_budget (g N a r X : ℕ) (hg : 0 < g) (hgX : g ≤ X)
    (hcop : g.Coprime N) :
    ∑ t ∈ (Finset.Icc 1 X).filter (fun t => a*t*r<N),
      ∑ _q ∈ (Finset.Icc 1 X).filter (fun q => Nat.ModEq g q t),
        (g.gcd (N-a*t*r) : ℝ)/(g : ℝ) ≤
      4*(X : ℝ)^2*(g.divisors.card : ℝ)/(g : ℝ)^2 := by
  let S := (Finset.Icc 1 X).filter (fun t => a*t*r<N)
  let Q (t : ℕ) := (Finset.Icc 1 X).filter (fun q => Nat.ModEq g q t)
  let f (t : ℕ) := g.gcd (N-a*t*r)
  have hq (t : ℕ) : g*(Q t).card ≤ 2*X :=
    bucket_budget hg hgX _ (fun q h => (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2)
      (fun q h u h' => (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm)
  have h : g*(∑ t ∈ S, (Q t).card*f t) ≤ 4*X^2*g.divisors.card := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ S, (2*X)*f t := Finset.sum_le_sum fun t _ => by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (hq t)
      _ = (2*X)*(∑ t ∈ S, f t) := (Finset.mul_sum ..).symm
      _ ≤ (2*X)*(2*X*g.divisors.card) := Nat.mul_le_mul_left _ (valid_t_gcd_budget g N a r X hg hgX hcop)
      _ = _ := by ring
  have hh : (g:ℝ)*(∑ t ∈ S, ((Q t).card : ℝ)*(f t : ℝ)) ≤ 4*(X:ℝ)^2*(g.divisors.card:ℝ) := by
    exact_mod_cast h
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  change ∑ t ∈ S, ∑ _q ∈ Q t, (f t : ℝ)/(g : ℝ) ≤ _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', ← Finset.sum_div]
  apply (div_le_div_iff₀ hg' (sq_pos_of_pos hg')).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) hg'.le]

end TwoSidedTail

namespace TwoSidedMajorant
open Finset

theorem inv_sq_tail (lo hi : ℕ) (hlo : 1 ≤ lo) :
    ∑ g ∈ Ioc lo hi, 1 / (g:ℝ)^2 ≤ 1 / (lo:ℝ) := by
  by_cases hh : lo ≤ hi
  · have strong (n : ℕ) (hn : lo ≤ n) :
        ∑ g ∈ Ioc lo n, 1 / (g:ℝ)^2 ≤ 1 / (lo:ℝ) - 1 / (n:ℝ) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [sum_Ioc_succ_top hn]
        have hp : 0 < (n:ℝ) := by exact_mod_cast hlo.trans hn
        have hs : 0 < (n:ℝ)+1 := by positivity
        have step : 1 / ((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact (strong hi hh).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty]
    positivity

end TwoSidedMajorant

namespace TwoSidedMajorant
open Finset
noncomputable section
open scoped Classical

private theorem allowance_pairs (N a g r X : ℕ) (hg : 0 < g) (hgX : g ≤ X) :
    ∑ t ∈ Icc 1 X, ∑ q ∈ Icc 1 X, allowance N a g q t r ≤
      4*(X:ℝ)^2*(g.divisors.card:ℝ)/(g:ℝ)^2 := by
  by_cases hc : g.Coprime N
  · refine le_trans (le_of_eq ?_) (TwoSidedTail.normalized_pair_budget g N a r X hg hgX hc)
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : a*t*r < N
    · rw [ite_eq_left ht]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hqt : Nat.ModEq g q t
      · rw [allowance, ite_eq_left ⟨hc,ht,hqt⟩, ite_eq_left hqt]
      · rw [allowance, ite_eq_right (fun u => hqt u.2.2), ite_eq_right hqt]
    · rw [ite_eq_right ht]
      apply sum_eq_zero
      intro q _
      exact ite_eq_right (fun u => ht u.2.1)
  · simp only [allowance, hc, false_and, ite_false, sum_const_zero]
    positivity

private theorem abs_fibre {s : Finset ℕ} {f : ℕ → ℝ} {E K : ℝ} (hK : 0 ≤ K)
    (hcard : (s.card:ℝ) ≤ E) (h : ∀ v ∈ s, |f v| ≤ K) :
    |∑ v ∈ s, f v| ≤ E*K := by
  calc
    _ ≤ ∑ v ∈ s, |f v| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _v ∈ s, K := Finset.sum_le_sum h
    _ = (s.card:ℝ)*K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hK

private theorem interchange (s p u : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ s, ∑ t ∈ s, ∑ r ∈ p, ∑ g ∈ u, f q t r g) =
      ∑ r ∈ p, ∑ g ∈ u, ∑ t ∈ s, ∑ q ∈ s, f q t r g := by
  calc
    _ = ∑ q ∈ s, ∑ r ∈ p, ∑ t ∈ s, ∑ g ∈ u, f q t r g :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ p, ∑ q ∈ s, ∑ t ∈ s, ∑ g ∈ u, f q t r g := sum_comm
    _ = ∑ r ∈ p, ∑ q ∈ s, ∑ g ∈ u, ∑ t ∈ s, f q t r g :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ p, ∑ g ∈ u, ∑ q ∈ s, ∑ t ∈ s, f q t r g :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem outer_budget {N a R X G₀ G : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hG₀ : 1 ≤ G₀) (hG : G ≤ X)
    (hτ : ∀ g ∈ Ioc G₀ G, (g.divisors.card:ℝ) ≤ E)
    (Q : Finset ℕ) (T V : ℕ → Finset ℕ)
    (hQ : Q ⊆ Icc 1 X) (hT : ∀ q ∈ Q, T q ⊆ Icc 1 X)
    (hV : ∀ q ∈ Icc 1 X, ((V q).card:ℝ) ≤ E)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t,
      |f q t v z| ≤ E^8*(∑ r ∈ Ico R (2*R), ∑ g ∈ Ioc G₀ G, allowance N a g q t r)) :
    |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, f q t v z| ≤
      4*E^11/(G₀:ℝ)*((R:ℝ)*(X:ℝ)^2) := by
  let B (q t : ℕ) := ∑ r ∈ Ico R (2*R), ∑ g ∈ Ioc G₀ G, allowance N a g q t r
  have hB (q t : ℕ) : 0 ≤ B q t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => allowance_nonneg ..
  have hinner (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) :
      |∑ v ∈ V q, ∑ z ∈ V t, f q t v z| ≤ E^10 * B q t := by
    have k₀ : 0 ≤ E^8 * B q t := mul_nonneg (pow_nonneg hE _) (hB ..)
    have hv (v : ℕ) (hv : v ∈ V q) :
        |∑ z ∈ V t, f q t v z| ≤ E*(E^8 * B q t) :=
      abs_fibre k₀ (hV t (hT q hq ht)) (hf q hq t ht v hv)
    exact (abs_fibre (mul_nonneg hE k₀) (hV q (hQ hq)) hv).trans_eq (by ring)
  have subsum : (∑ q ∈ Q, ∑ t ∈ T q, B q t) ≤
      ∑ q ∈ Icc 1 X, ∑ t ∈ Icc 1 X, B q t := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ t ∈ Icc 1 X, B q t :=
        sum_le_sum fun q hq => sum_le_sum_of_subset_of_nonneg (hT q hq) (fun t _ _ => hB q t)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ => sum_nonneg fun t _ => hB q t)
  have hglobal : |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, f q t v z| ≤
      E^10 * (∑ q ∈ Icc 1 X, ∑ t ∈ Icc 1 X, B q t) := by
    calc
      _ ≤ ∑ q ∈ Q, |∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, f q t v z| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ q ∈ Q, ∑ t ∈ T q, |∑ v ∈ V q, ∑ z ∈ V t, f q t v z| :=
        sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ q ∈ Q, ∑ t ∈ T q, E^10 * B q t :=
        sum_le_sum fun q hq => sum_le_sum (hinner q hq)
      _ = E^10 * (∑ q ∈ Q, ∑ t ∈ T q, B q t) := by simp only [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left subsum (pow_nonneg hE _)
  have pair (r g : ℕ) (hg : g ∈ Ioc G₀ G) :
      ∑ t ∈ Icc 1 X, ∑ q ∈ Icc 1 X, allowance N a g q t r ≤
        (4*(X:ℝ)^2*E)*(1/(g:ℝ)^2) := by
    obtain ⟨hg₀,hg'⟩ := mem_Ioc.mp hg
    calc
      _ ≤ _ := allowance_pairs N a g r X (by omega) (hg'.trans hG)
      _ ≤ 4*(X:ℝ)^2*E/(g:ℝ)^2 := by gcongr; exact hτ g hg
      _ = _ := by ring
  have hr_budget (r : ℕ) : ∑ g ∈ Ioc G₀ G,
      ∑ t ∈ Icc 1 X, ∑ q ∈ Icc 1 X, allowance N a g q t r ≤
        (4*(X:ℝ)^2*E)*(1/(G₀:ℝ)) := by
    calc
      _ ≤ ∑ g ∈ Ioc G₀ G, (4*(X:ℝ)^2*E)*(1/(g:ℝ)^2) :=
        sum_le_sum fun g hg => pair r g hg
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_sq_tail G₀ G hG₀) (by positivity)
  have bound : (∑ q ∈ Icc 1 X, ∑ t ∈ Icc 1 X, B q t) ≤
      (R:ℝ)*((4*(X:ℝ)^2*E)*(1/(G₀:ℝ))) := by
    unfold B
    rw [interchange]
    calc
      _ ≤ ∑ _r ∈ Ico R (2*R), (4*(X:ℝ)^2*E)*(1/(G₀:ℝ)) :=
        sum_le_sum fun r _ => hr_budget r
      _ = _ := by simp [show 2*R-R = R by omega]
  exact (hglobal.trans (mul_le_mul_of_nonneg_left bound (pow_nonneg hE _))).trans_eq (by ring)

end
end TwoSidedMajorant

namespace TwoSidedMajorant

/-- The same envelope bounds divisors up to N² and the logarithmic source weight.
Eleven copies still leave power saving past the large-g threshold. -/
theorem large_g_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ E : ℝ, 1 ≤ E ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N^2 → (n.divisors.card : ℝ) ≤ E) ∧
        2 * (Real.log (N : ℝ))^2 ≤ E ∧
        4 * E^11 / (⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ : ℝ) ≤
          C * (N : ℝ)^(-(1/25000 : ℝ)) := by
  let δ : ℝ := 1/2200000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨B,hB,hdiv⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow δ hδ
  let K := B + 2*(1/δ)^2 + 1
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [sq_nonneg (1/δ)]
  have hKlog : 2*(1/δ)^2 ≤ K := by dsimp [K]; linarith
  have hKB : B ≤ K := by dsimp [K]; nlinarith [sq_nonneg (1/δ)]
  refine ⟨8*K^11, by positivity, 4, le_rfl, ?_⟩
  intro N hN
  have hx : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hx0 := (zero_lt_one.trans_le hx)
  let X := (N : ℝ)^δ
  have hX : 1 ≤ X := Real.one_le_rpow hx hδ.le
  have hX2 : 0 ≤ X^2 := sq_nonneg _
  refine ⟨K*X^2, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hX), ?_, ?_, ?_⟩
  · intro n hn hnN
    calc
      _ ≤ B*(n:ℝ)^δ := hdiv n hn
      _ ≤ B*((N:ℝ)^2)^δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) hδ.le) hB.le
      _ = B*X^2 := by
        dsimp [X]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
          ← Real.rpow_mul hx0.le, mul_comm _ δ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKB hX2
  · have hlog := AlpogeAquilaCutoffGap.log_le_inv_mul_rpow δ hδ hx
    calc
      2*(Real.log (N : ℝ))^2 ≤ 2*((1/δ)*X)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx) hlog _) (by norm_num)
      _ = (2*(1/δ)^2)*X^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKlog hX2
  · let Z := (N : ℝ)^(1/20000 : ℝ)
    have hz : 1 ≤ Z := Real.one_le_rpow hx (by norm_num)
    have hf' : 1 ≤ ⌊Z⌋₊ := (Nat.one_le_floor_iff Z).mpr hz
    have hf : (1:ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hf'
    have hfloor : Z ≤ 2*(⌊Z⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one Z]
    have hexp : (X^2)^11 = (N:ℝ)^(-(1/25000:ℝ))*Z := by
      dsimp [X,Z]
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1
      norm_num [δ]
    change 4*(K*X^2)^11 / (⌊Z⌋₊ : ℝ) ≤ _
    apply (div_le_iff₀ (zero_lt_one.trans_le hf)).mpr
    rw [mul_pow, hexp]
    calc
      _ = (4*K^11*(N:ℝ)^(-(1/25000:ℝ)))*Z := by ring
      _ ≤ (4*K^11*(N:ℝ)^(-(1/25000:ℝ)))*(2*(⌊Z⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hfloor (by positivity)
      _ = _ := by ring

end TwoSidedMajorant

namespace TwoSidedOuter
open Finset
noncomputable def weight (N h U q v : ℕ) : ℝ :=
  ∑ d ∈ (q/v).divisors.filter (fun d => U < d ∧ U < (q/v)/d ∧
    d.Coprime h ∧ ((q/v)/d).Coprime h ∧ (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ)),
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)

theorem weight_le (N h U q v : ℕ) : |weight N h U q v| ≤ ((q/v).divisors.card : ℝ) := by
  unfold weight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ (q/v).divisors.filter _, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      have ha : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hb : |(ArithmeticFunction.moebius ((q/v)/d):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ ≤ _ := by simpa using (show (((q/v).divisors.filter _).card:ℝ) ≤ ((q/v).divisors.card:ℝ) by exact_mod_cast Finset.card_filter_le _ _)


end TwoSidedOuter

open Finset TwoSidedMajorant
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLargeGcdGap : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l B : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ s.divisors.filter (fun m =>
          B < m ∧
            ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ <
              (∏ p ∈ m.primeFactors.filter (fun p => ¬ p^m.factorization p ∣ l),
                p^m.factorization p) ∧
            ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ <
              (∏ p ∈ m.primeFactors.filter (fun p => ¬ p^m.factorization p ∣ k),
                p^m.factorization p)),
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let B := max ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
          ⌊min ((N : ℝ)^(1/5000 : ℝ))
            ((N : ℝ)^(3/50000 : ℝ) * (R : ℝ)^(2/5 : ℝ))⌋₊
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                G₀ < (x.1*x.2).gcd (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) B I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/25000 : ℝ))) := by
  classical
  intro A S w F
  obtain ⟨C, hC, N₀, hN₀, asymp⟩ := large_g_asymptotic
  refine ⟨C,hC,N₀,hN₀,?_⟩
  intro N hN _even L U M J K G G₀ H a h V W R ha _hh _hd _hc _haL _hhL _hV _hVW _hW hR _hRN
  intro B Q VQ
  have hN3 : 3 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨E, he, hdiv, hlog, hfin⟩ := asymp N hN
  let X := (N-1)/(a*R)
  let T (q : ℕ) := Q.filter (fun t => q.gcd t ≤ U ∧ (q+H<t ∨ t+H<q))
  let I (q t v z : ℕ) := (Ico R (2*R)).filter (fun r =>
    M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q<N ∧ a*r*t<N)
  let f (q t v z : ℕ) :=
    ∑ x ∈ selected N a q J K, ∑ y ∈ partners N a q t J K R G₀ G x,
       A N h U q v * A N h U t z * sourceWeight x * sourceWeight y *
         originalKernel N a q t (h*N) (sourceSize x) (sourceSize y) B (I q t v z)
  change |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t, f q t v z| ≤ _
  by_cases hQempty : Q = ∅
  · rw [hQempty, sum_empty, abs_zero]
    positivity
  have hQ : Q ⊆ Icc 1 X := filter_subset _ _
  have hT : ∀ q ∈ Q, T q ⊆ Icc 1 X := fun _ _ => (filter_subset _ _).trans hQ
  have hG₀ : 1 ≤ G₀ := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx (by norm_num))
  have hB : 1 ≤ B := (show 1 ≤ ⌊(N:ℝ)^(21/200000:ℝ)⌋₊ from
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx (by norm_num))).trans (le_max_left _ _)
  have hGX : G ≤ X := by
    obtain ⟨q,hq⟩ := Finset.nonempty_iff_ne_empty.mpr hQempty
    have hpow : (N:ℝ)^(49/100:ℝ) < q := (mem_filter.mp hq).2.2
    have hg : (G:ℝ) ≤ (q:ℝ) := calc
      _ ≤ (N:ℝ)^(1/10000:ℝ) := Nat.floor_le (by positivity)
      _ ≤ (N:ℝ)^(49/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ ≤ _ := hpow.le
    exact (show G ≤ q by exact_mod_cast hg).trans (mem_Icc.mp (hQ hq)).2
  have hXR : X*R ≤ N := by
    have hw : X*(a*R) ≤ N-1 := Nat.div_mul_le_self _ _
    have hRa : R ≤ a*R := by simpa using Nat.mul_le_mul_right R ha
    exact ((Nat.mul_le_mul_left X hRa).trans hw).trans (Nat.sub_le _ _)
  have hXN : X ≤ N := (Nat.le_mul_of_pos_right X hR).trans hXR
  have hXsq : X ≤ N^2 := hXN.trans (Nat.le_self_pow (by decide) N)
  have hgc : ∀ g ∈ Ioc G₀ G, (g.divisors.card:ℝ) ≤ E := by
    intro g hg
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hg
    exact hdiv g (by omega) ((hu.trans hGX).trans hXsq)
  have hvc : ∀ q ∈ Icc 1 X, ((VQ q).card:ℝ) ≤ E := by
    intro q hq
    exact (show ((VQ q).card:ℝ) ≤ (q.divisors.card:ℝ) by
      exact_mod_cast Finset.card_filter_le _ _).trans
        (hdiv q (mem_Icc.mp hq).1 ((mem_Icc.mp hq).2.trans hXsq))
  have hA (q : ℕ) (hq : q ∈ Icc 1 X) (v : ℕ) (hv : v ∈ VQ q) : |A N h U q v| ≤ E := by
    have hv' := (Finset.mem_filter.mp hv).1
    have hvq := Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.dvd_of_mem_divisors hv')
    exact (TwoSidedOuter.weight_le N h U q v).trans (hdiv _ (Nat.div_pos hvq (Nat.pos_of_mem_divisors hv'))
      ((Nat.div_le_self q v).trans ((mem_Icc.mp hq).2.trans hXsq)))
  have hf (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) (v : ℕ) (hv : v ∈ VQ q)
      (z : ℕ) (hz : z ∈ VQ t) : |f q t v z| ≤ E^8*
        (∑ r ∈ Ico R (2*R), ∑ g ∈ Ioc G₀ G, allowance N a g q t r) := by
    apply local_bound N a q t J K R G₀ G B (h*N) E _ _ (I q t v z) hN3 he hB hdiv hlog
      (hA q (hQ hq) v hv) (hA t (hT q hq ht) z hz) (filter_subset _ _)
    intro r hr
    have H := (Finset.mem_filter.mp hr).2
    simpa only [mul_right_comm a r] using H.2.2
  have bound := outer_budget (zero_le_one.trans he) hG₀ hGX hgc Q T VQ hQ hT hvc f hf
  apply bound.trans
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hXR' : (X:ℝ)*(R:ℝ) ≤ N := by exact_mod_cast hXR
  have hscale : (R:ℝ)*(X:ℝ)^2 ≤ (N:ℝ)^2/(R:ℝ) := by
    apply (le_div_iff₀ hR').mpr
    calc
      _ = ((X:ℝ)*(R:ℝ))^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hXR' 2
  calc
    _ ≤ (C*(N:ℝ)^(-(1/25000:ℝ)))*((N:ℝ)^2/(R:ℝ)) :=
      mul_le_mul hfin hscale (by positivity) (by positivity)
    _ = _ := by ring
