import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighPhysical
import Conjectures.Goldbach.RefinedChenCount17693.DuetLowGeometry

/-!
# Two-prime rectangles

A side of this box always consists of one prime interval. We take the
singleton first set in the coefficient packet of ChenHighTwist, so the
same moving GRH estimate works whichever side is shorter.

The final change from a rectangle to the centered error uses the
conventions in logtrusoul's Dyadic2kLitHighModulusGhClosure, Part011,
and nnzphy's PortWangSieveS1BaseCountLowerPremise/ArithmeticSums.lean,
Goldbach-Proofs (Apache-2.0).
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/
-/
noncomputable section
namespace DuetBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open ChenBox (packet packet_bound packet_witness packet_short radius_one)
open scoped Classical

structure Side (k : ℕ) where
  D : ℕ
  X : ℕ
  lo : 2 ≤ D
  ord : D ≤ X
  hi : X ≤ 2^k
  span : 4*X ≤ 5*D
  size : ((2^k:ℕ):ℝ)^(333/1000:ℝ) ≤ D

namespace Side
variable {k : ℕ} (S : Side k)

def primes := primeInterval S.D S.X

def coeff : ArithmeticFunction ℝ := ⟨packet {1} S.primes, by
  by_contra hz
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness hz
  rw [mem_singleton.mp hp,one_mul] at h
  exact (ChenBox.prime_packet_mem S.lo hq).2.2.1.ne_zero h⟩

theorem mem_of_ne {n : ℕ} (hn : S.coeff n ≠ 0) : n ∈ S.primes := by
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness (show packet {1} S.primes n ≠ 0 from hn)
  rw [mem_singleton.mp hp,one_mul] at h
  exact h ▸ hq

theorem interval {q : ℕ} (hq : q ∈ S.primes) : q ∈ Ioc S.D (2*S.D) ∧ Odd q := by
  obtain ⟨hd,hx,_,hoq⟩ := ChenBox.prime_packet_mem S.lo hq
  have hs := S.span
  exact ⟨mem_Ioc.mpr ⟨hd,by omega⟩,hoq⟩

theorem support (n : ℕ) (hn : S.coeff n ≠ 0) : n ∈ Ioc S.D (2*S.D) :=
  (S.interval (S.mem_of_ne hn)).1

theorem bound (n : ℕ) : |S.coeff n| ≤ 2 :=
  packet_bound (E := {1}) (Q := S.primes) (.inl rfl)
    (fun _ hp => (ChenBox.prime_packet_mem S.lo hp).2.2.1) n

theorem rough (hz : (ablRoughPrimeBound ((2^k:ℕ):ℝ):ℝ) ≤ ((2^k:ℕ):ℝ)^(9/100:ℝ))
    (n : ℕ) (hn : S.coeff n ≠ 0) (p : ℕ) (hp : p ∈ r3Primes (2^k)) : ¬p ∣ n := by
  obtain ⟨hp₀,hpp⟩ := Nat.mem_primesLE.mp hp
  have h : ((2^k:ℕ):ℝ)^(9/100:ℝ) ≤ ((2^k:ℕ):ℝ)^(333/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (radius_one k) (by norm_num)
  have hcast : (p:ℝ) ≤ S.D := (Nat.cast_le.mpr hp₀).trans (hz.trans (h.trans S.size))
  have hd : p ≤ S.D := Nat.cast_le.mp hcast
  obtain ⟨hl,_,hn',_⟩ := ChenBox.prime_packet_mem S.lo (S.mem_of_ne hn)
  rw [Nat.prime_dvd_prime_iff_eq hpp hn']
  omega

theorem rect (T : Side k) (L r : ℕ) :
    r4Rect L S.D T.D S.coeff T.coeff r =
      ∑ q ∈ S.primes, ∑ s ∈ T.primes, hbKernel L r (q*s) := by
  refine (ChenBox.Box.packet_rect (L := L) (M := S.D) (N := T.D)
    {1} S.primes {1} T.primes r ?_ ?_).trans ?_
  · intro p hp q hq
    rw [mem_singleton.mp hp,one_mul]
    exact S.interval hq
  · intro p hp q hq
    rw [mem_singleton.mp hp,one_mul]
    exact T.interval hq
  · simp only [sum_singleton,one_mul]

end Side

namespace Box
variable {k L : ℕ} (B : Box k L)

def second : Side k := ⟨B.D₂,B.X₂,B.lo₂,B.ord₂,B.hi₂,B.span₂,B.size₂⟩
def third : Side k := ⟨B.D₃,B.X₃,B.lo₃,B.ord₃,B.hi₃,B.span₃,B.size₃⟩
def minor := if B.D₂ ≤ B.D₃ then B.second else B.third
def major := if B.D₂ ≤ B.D₃ then B.third else B.second

theorem minor_eq : B.minor.D = min B.D₂ B.D₃ := by
  unfold minor
  split
  · next h => exact (min_eq_left h).symm
  · next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem major_eq : B.major.D = max B.D₂ B.D₃ := by
  unfold major
  split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

theorem cap : B.major.X*B.minor.X < L := by
  unfold minor major
  split
  · exact (mul_comm _ _).trans_lt B.inside
  · exact B.inside

theorem sides_inside (n m : ℕ) (hn : B.minor.coeff n ≠ 0) (hm : B.major.coeff m ≠ 0) :
    m*n < L := by
  have h₁ := (ChenBox.prime_packet_mem B.major.lo (B.major.mem_of_ne hm)).2.1
  have h₂ := (ChenBox.prime_packet_mem B.minor.lo (B.minor.mem_of_ne hn)).2.1
  exact (Nat.mul_le_mul h₁ h₂).trans_lt B.cap

theorem rect_eq (r : ℕ) :
    r4Rect L B.major.D B.minor.D B.major.coeff B.minor.coeff r = B.err r := by
  rw [B.major.rect]
  unfold major minor
  split
  · rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by rw [mul_comm s]
  · rfl

theorem sizes_product : B.major.D * B.minor.D = B.D₂*B.D₃ := by
  rw [B.major_eq,B.minor_eq,max_mul_min]

theorem sizes_cap : B.major.D * B.minor.D ≤ 2^k :=
  (Nat.mul_le_mul B.major.ord B.minor.ord).trans (B.cap.le.trans B.upper)

theorem physical : ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
    R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hl := Real.tendsto_log_atTop.comp hp
  filter_upwards [eventually_gt_atTop 0, ht.eventually ChenBox.Box.rough_cut,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 333/1000) |>.comp hp).eventually_ge_atTop 4,
    hl.eventually_ge_atTop 2] with k hk hz hs hlo
  intro L B
  have hlog : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hlo
  have hn : 4 ≤ B.minor.D := by exact_mod_cast hs.trans B.minor.size
  have ho : B.minor.D ≤ B.major.D := by
    rw [B.minor_eq,B.major_eq]
    exact (min_le_left _ _).trans (le_max_left _ _)
  have hlower := B.thick
  have hm : ((B.major.D:ℝ)*B.minor.D) = (B.D₂:ℝ)*B.D₃ := by
    exact_mod_cast B.sizes_product
  have he := B.nu_bounds hk
  rw [B.nu_eq,← B.minor_eq] at he
  have hh := B.short_le
  rw [← B.minor_eq] at hh
  refine ⟨hn,ho,?_,B.sizes_cap,he,hh,B.major.support,B.minor.support,
    fun n m h h' => (B.sides_inside n m h h').trans_le B.upper,B.minor.rough hz,
    ChenBox.packet_weight hlog (by decide) B.major.support B.major.bound,
    ChenBox.packet_weight hlog (by decide) B.minor.support B.minor.bound⟩
  rw [mul_assoc 4,hm,← mul_assoc]
  exact hlower

theorem short_at (hgrh : DirichletGRH) (u J : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ L, ∀ B : Box k L, R4ShortAt (2^k) B.minor.D u 3 J (fun n => (B.minor.coeff n : ℂ)) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (packet_short hgrh u J)] with k hk
  intro L B
  refine hk {1} _ _ _ (by simp) B.minor.lo B.minor.hi
    (B.minor.size.trans (Nat.cast_le.mpr B.minor.ord)) ?_
  rw [card_singleton,one_mul]
  have := B.minor.span
  omega

theorem centered_eq (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff) (r : ℕ) :
    hbCentered L r (B.major.coeff * B.minor.coeff) = B.err r := by
  have hM : 4*B.major.D ≤ 2^k :=
    (Nat.mul_le_mul_right _ hp.short).trans ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 4*B.minor.D ≤ 2^k := (Nat.mul_le_mul_left _ hp.order).trans hM
  have hlo := B.lower
  have ho : ∀ n, B.minor.coeff n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  exact (r4_rect_eq (by omega : 2*B.major.D ≤ L) (by omega : 2*B.minor.D ≤ L)
    hp.right hp.left ho B.sides_inside r).trans (B.rect_eq r)

end Box
end DuetBox
end
