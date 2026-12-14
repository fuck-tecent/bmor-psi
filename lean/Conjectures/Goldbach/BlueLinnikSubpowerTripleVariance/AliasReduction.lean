import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrbitControl
import Mathlib

/- AliasInterpBaseDefs -/
section

/-!
The four local walks for the base modulus. The shared slots are grouped
by sign pair. Positive and negative shifts are averaged independently.
-/
noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators
open Classical

def walk {q : ℕ} [NeZero q] (h a b : ℕ) (F : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  𝔼 u : Fin a → Fin h, 𝔼 v : Fin b → Fin h,
    F (x + (∑ i, (2 : ZMod q)^(u i).val) - (∑ i, (2 : ZMod q)^(v i).val))

def baseWeight (q : ℕ) [NeZero q] (x : ZMod q) : ℝ :=
  if IsUnit x then (q:ℝ)/(q.totient:ℝ) else 0

def localGram (q : ℕ) [NeZero q] (h j : ℕ) (s : FourCounts) (x : ZMod q) : ℝ :=
  let (a,b,c,d) := s
  walk h a d (fun y => walk h b c (fun t =>
      walk h (j-a-b) (j-c-d) (baseWeight q) (y+t) *
      walk h (j-a-c) (j-b-d) (baseWeight q) (y-t)) 0) x

def jointGram (r j : ℕ) (s : FourCounts) : ℝ :=
   localGram 255 8 j s r * localGram 7 3 j s r *
   localGram 31 5 j s r * localGram 127 7 j s r

def rawMoment (r j A i : ℕ) : ℝ :=
  ∑ s ∈ fourCounts A i, countWeight A i s * jointGram r j s

def projectedMoment (r j A i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (i+1), (-1:ℝ)^(i-k) * Nat.choose i k * rawMoment r j A k

end GBLin.Alias

end

end

/- AliasInterpSigns -/
section

/-! Counting pairs of subsets of the marked positions by their four joint signs. -/
noncomputable section
namespace GBLin.Alias
open Finset
variable {i A : ℕ}

/-- A subset indicates the positions bearing a plus sign. The four counts
are ++, +-, -+, and --, respectively. -/
def signCounts (S T : Finset (Fin i)) : FourCounts :=
  ((S ∩ T).card, (S \ T).card, (T \ S).card, (S ∪ T)ᶜ.card)

theorem signCounts_fst (S T : Finset (Fin i)) :
    (signCounts S T).1 + (signCounts S T).2.1 = S.card :=
  card_inter_add_card_sdiff _ _

theorem signCounts_snd (S T : Finset (Fin i)) :
    (signCounts S T).1 + (signCounts S T).2.2.1 = T.card := by
  simp only [signCounts]
  rw [inter_comm, card_inter_add_card_sdiff]

theorem signCounts_total (S T : Finset (Fin i)) :
    (signCounts S T).1 + (signCounts S T).2.1 +
      (signCounts S T).2.2.1 + (signCounts S T).2.2.2 = i := by
  have hle : (S ∪ T).card ≤ i := by simpa using card_le_univ (S ∪ T)
  have hu : (T \ S).card + S.card = (S ∪ T).card := by
    rw [card_sdiff_add_card, union_comm]
  rw [signCounts_fst]
  simp only [signCounts, card_compl, Fintype.card_fin]
  omega

theorem signCounts_mem (S T : Finset (Fin i)) :
    signCounts S T ∈ fourCounts A i ↔
      S.card ≤ A ∧ T.card ≤ A ∧ i - T.card ≤ A ∧ i - S.card ≤ A := by
  have ht := signCounts_total S T
  have hs := signCounts_fst S T
  have ht' := signCounts_snd S T
  simp only [signCounts] at *
  rw [mem_fourCounts]
  omega

theorem signWeight_zero {n : ℕ} (h : A < n ∨ A < i-n) : signWeight A i n = 0 := by
  rcases h with h | h <;> simp [signWeight, Nat.choose_eq_zero_of_lt h]

theorem signCounts_vanish {S T : Finset (Fin i)} (h : signCounts S T ∉ fourCounts A i) :
    signWeight A i S.card * signWeight A i T.card = 0 := by
  rw [signCounts_mem] at h
  by_cases hs : A < S.card ∨ A < i - S.card
  · rw [signWeight_zero hs, zero_mul]
  · have ht : A < T.card ∨ A < i - T.card := by omega
    rw [signWeight_zero ht, mul_zero]

private lemma signCounts_eq {a b c d : ℕ} (hi : a+b+c+d=i) (S T : Finset (Fin i)) :
    signCounts S T = (a,b,c,d) ↔ S.card = a+b ∧ (S ∩ T).card = a ∧ (T \ S).card = c := by
  have h := signCounts_total S T
  have h' := signCounts_fst S T
  simp only [signCounts, Prod.mk.injEq] at *
  omega

private lemma fiber_card {a b c d : ℕ} (hi : a+b+c+d=i)
    (S : Finset (Fin i)) (hS : S.card = a+b) :
    ((univ : Finset (Finset (Fin i))).filter (fun T => signCounts S T = (a,b,c,d))).card =
      Nat.choose (a+b) a * Nat.choose (c+d) c := by
  let U := (S.powersetCard a) ×ˢ (Sᶜ.powersetCard c)
  have hc : U.card = Nat.choose (a+b) a * Nat.choose (c+d) c := by
    unfold U
    rw [card_product, card_powersetCard, card_powersetCard,
      card_compl, Fintype.card_fin, hS, show i-(a+b)=c+d by omega]
  refine Eq.trans ?_ hc
  apply card_bij' (fun T _ => (S ∩ T, T \ S)) (fun p _ => p.1 ∪ p.2)
  · intro T hT
    have h := (signCounts_eq hi S T).mp (mem_filter.mp hT).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, h.2.1⟩,
      mem_powersetCard.mpr ⟨?_, h.2.2⟩⟩
    intro x hx
    exact mem_compl.mpr (mem_sdiff.mp hx).2
  · rintro ⟨X,Y⟩ hp
    simp only [U, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hx,hX⟩,hy,hY⟩ := hp
    refine mem_filter.mpr ⟨mem_univ _, (signCounts_eq hi _ _).mpr ⟨hS, ?_, ?_⟩⟩
    · change (S ∩ (X ∪ Y)).card = a
      suffices S ∩ (X ∪ Y) = X by rw [this, hX]
      ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.2.resolve_right (fun hy' => mem_compl.mp (hy hy') h.1),
        fun h => ⟨hx h, Or.inl h⟩⟩
    · change ((X ∪ Y) \ S).card = c
      suffices (X ∪ Y) \ S = Y by rw [this, hY]
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx' => h.2 (hx hx')),
        fun h => ⟨Or.inr h, mem_compl.mp (hy h)⟩⟩
  · intro T _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨X,Y⟩ hp
    simp only [U, mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hx,-⟩,hy,-⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun h => h.2.resolve_right (fun hy' => mem_compl.mp (hy hy') h.1),
        fun h => ⟨hx h, Or.inl h⟩⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hx' => h.2 (hx hx')),
        fun h => ⟨Or.inr h, mem_compl.mp (hy h)⟩⟩

def signFiber (i : ℕ) (s : FourCounts) : Finset (Finset (Fin i) × Finset (Fin i)) :=
  univ.filter fun p => signCounts p.1 p.2 = s

theorem signFiber_card {a b c d : ℕ} (hi : a+b+c+d=i) :
    (signFiber i (a,b,c,d)).card =
      Nat.choose i (a+b) * (Nat.choose (a+b) a * Nat.choose (c+d) c) := by
  let g := fun S : Finset (Fin i) =>
    ((univ : Finset (Finset (Fin i))).filter (fun T => signCounts S T = (a,b,c,d))).card
  have hg : (signFiber i (a,b,c,d)).card = ∑ S, g S := by
    simp only [signFiber, g, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  rw [hg, ← sum_subset (subset_univ ((univ : Finset (Fin i)).powersetCard (a+b))) ?_]
  · rw [sum_congr rfl (g := fun _ => Nat.choose (a+b) a * Nat.choose (c+d) c)
      (fun S hS => fiber_card hi S (mem_powersetCard.mp hS).2)]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S _ hS
    rw [mem_powersetCard] at hS
    have hne : S.card ≠ a+b := fun h => hS ⟨subset_univ _, h⟩
    simp [g, signCounts_eq hi, hne]

theorem signFiber_factor {a b c d : ℕ} (hi : a+b+c+d=i) :
    ((signFiber i (a,b,c,d)).card : ℝ) = (Nat.factorial i : ℝ) /
      ((Nat.factorial a : ℝ) * Nat.factorial b * Nat.factorial c * Nat.factorial d) := by
  rw [signFiber_card hi, eq_div_iff (by positivity)]
  norm_cast
  have hii : a+b+(c+d)=i := by omega
  rw [← hii]
  calc
    _ = Nat.choose (a+b+(c+d)) (a+b) *
        (Nat.choose (a+b) a * Nat.factorial a * Nat.factorial b) *
        (Nat.choose (c+d) c * Nat.factorial c * Nat.factorial d) := by ring
    _ = _ := by
      have cf (x y : ℕ) :
          (x+y).choose x * x.factorial * y.factorial = (x+y).factorial := by
        simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y)
      rw [cf, cf, cf]

theorem sum_sign_counts {M : Type*} [AddCommMonoid M] [Module ℝ M] (A i : ℕ)
    (f : FourCounts → M) :
    (∑ S : Finset (Fin i), ∑ T : Finset (Fin i),
      (signWeight A i S.card * signWeight A i T.card) • f (signCounts S T)) =
    ∑ s ∈ fourCounts A i, countWeight A i s • f s := by
  let k : FourCounts → ℝ := fun s => signWeight A i (s.1 + s.2.1) *
    signWeight A i (s.1 + s.2.2.1)
  let L := fun s : FourCounts => ∑ p : Finset (Fin i) × Finset (Fin i),
    if signCounts p.1 p.2 = s then k s • f s else 0
  calc
    _ = ∑ s ∈ fourCounts A i, L s := by
      unfold L
      conv_rhs => rw [sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      rw [sum_ite_eq]
      split
      · unfold k
        rw [signCounts_fst, signCounts_snd]
      · rename_i h
        rw [signCounts_vanish h, zero_smul]
    _ = _ := by
      refine sum_congr rfl ?_
      rintro ⟨a,b,c,d⟩ hs
      unfold L
      rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      change (((signFiber i (a,b,c,d)).card:ℝ) * k (a,b,c,d)) • f (a,b,c,d) = _
      rw [signFiber_factor (mem_fourCounts.mp hs).1, mul_comm]
      rfl

theorem rawMoment_signs (r j A i : ℕ) :
    (∑ S : Finset (Fin i), ∑ T : Finset (Fin i),
      signWeight A i S.card * signWeight A i T.card * jointGram r j (signCounts S T)) =
    rawMoment r j A i := by
  simpa only [rawMoment, smul_eq_mul] using sum_sign_counts A i (jointGram r j)

theorem contraction_signs (z : ℂ) (j A i : ℕ) :
    (∑ S : Finset (Fin i), ∑ T : Finset (Fin i),
      (signWeight A i S.card:ℂ) * signWeight A i T.card * crossTerm z j (signCounts S T)) =
    contraction z j A i := by
  simpa only [contraction, Complex.real_smul, Complex.ofReal_mul] using
    sum_sign_counts A i (crossTerm z j)

theorem signWeight_nonneg (A i n : ℕ) : 0 ≤ signWeight A i n := by
  unfold signWeight
  positivity

theorem signWeight_sum (hi : i ≤ A+A) :
    ∑ S : Finset (Fin i), signWeight A i S.card = 1 := by
  rw [← powerset_univ, sum_powerset]
  simp only [sum_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : 0 < ((A+A).choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  calc
    _ = ∑ n ∈ range (i+1), (A.choose n:ℝ) * A.choose (i-n) / (A+A).choose i := by
      refine sum_congr rfl fun n hn => ?_
      have hi' : n ≤ i := mem_range_succ_iff.mp hn
      have hp' : 0 < (Nat.choose i n:ℝ) := by exact_mod_cast Nat.choose_pos hi'
      unfold signWeight
      field_simp
    _ = 1 := by
      rw [← sum_div, div_eq_iff hp.ne', one_mul, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      simp only [Nat.cast_mul]

theorem signWeight_desc {n : ℕ} (hi : i ≤ A+A) (hn : n ≤ i) :
    signWeight A i n =
      (A.descFactorial n : ℝ) * A.descFactorial (i-n) / (A+A).descFactorial i := by
  have hp : 0 < ((A+A).choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hp' : 0 < (Nat.choose i n:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hf : 0 < (i.factorial:ℝ) := by positivity
  unfold signWeight
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp
  have hh : (i.choose n:ℝ) * n.factorial * (i-n).factorial = i.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  rw [← hh]
  ring

theorem signWeight_succ {n : ℕ} (hi : i < A+A) (hn : n ≤ i) :
    signWeight A (i+1) n + signWeight A (i+1) (n+1) = signWeight A i n := by
  by_cases h : A < n ∨ A < i-n
  · rw [signWeight_zero h,
      signWeight_zero (show A < n ∨ A < i+1-n by omega),
      signWeight_zero (show A < n+1 ∨ A < i+1-(n+1) by omega), add_zero]
  have hp : 0 < ((A+A-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  rw [signWeight_desc hi (by omega), signWeight_desc hi (by omega),
    signWeight_desc hi.le hn]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right, show i+1-n=i-n+1 by omega,
    Nat.descFactorial_succ]
  simp only [Nat.cast_mul]
  have he : ((A+A-i:ℕ):ℝ) = (A-n:ℕ) + ((A-(i-n):ℕ):ℝ) := by exact_mod_cast
    (show A+A-i = (A-n) + (A-(i-n)) by omega)
  rw [← add_div, div_mul_eq_div_div_swap, div_eq_iff hp.ne']
  rw [he]
  ring

end GBLin.Alias

end

end

/- AliasKernelDefs -/
section

/-! Symmetrized kernels with a prescribed number of active labels. -/

noncomputable section
namespace GBLin.Alias
open Finset GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators ComplexConjugate

def rawSlot {Q : ℕ} [NeZero Q] (d j i : ℕ) (r : ZMod Q) (S : Finset (Fin i))
    (x : Fin i → Fin d) : ℝ :=
  walk d (j-S.card) (j-(i-S.card)) (baseWeight Q)
    (r + (∑ k ∈ S, (2:ZMod Q)^(x k).val) - ∑ k ∈ Sᶜ, (2:ZMod Q)^(x k).val)

def rawK {Q : ℕ} [NeZero Q] (d j A i : ℕ) (r : ZMod Q) (x : Fin i → Fin d) : ℝ :=
  ∑ S : Finset (Fin i), signWeight A i S.card * rawSlot d j i r S x

def symbolK {d : ℕ} (j A i : ℕ) (z : ℂ) (e : Fin d → ℂ) (x : Fin i → Fin d) : ℂ :=
  ∑ S : Finset (Fin i), (signWeight A i S.card:ℂ) *
    (z^(j-S.card) * (conj z)^(j-(i-S.card)) *
      ∏ k, if k ∈ S then e (x k) else conj (e (x k)))

def pairForm (j A i : ℕ) (z z' w w' a b c d : ℂ) : ℂ :=
  ∑ s ∈ fourCounts A i, (countWeight A i s:ℂ) *
    (z^(j-s.1-s.2.1) * z'^(j-s.2.2.1-s.2.2.2) * w^(j-s.1-s.2.2.1) *
      w'^(j-s.2.1-s.2.2.2) * a^s.1 * b^s.2.1 * c^s.2.2.1 * d^s.2.2.2)

def orbitChar (d q a : ℕ) (t : Fin d) : ℂ :=
  phase ((2:ℝ)^t.val * ((a:ℝ)/q))

def kernelCoeff (q a r : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q:ℂ) / (q.totient:ℂ)) * phase ((r:ℝ)*((a:ℝ)/q))

def freqK (Q d j A i : ℕ) (center : Bool) (r : ℕ) (x : Fin i → Fin d) : ℂ :=
  ∑ q ∈ Q.divisors, ∑ a ∈ openNumerators q, kernelCoeff q a r *
    symbolK j A i (oddOrbitLimit q a)
      (fun t => orbitChar d q a t - if center then oddOrbitLimit q a else 0) x

def labelPairing (Q d j A i : ℕ) (r : ℕ) (v : Fin d → ℝ) : ℝ :=
  𝔼 x, (freqK Q d j A i true r x).re * (∏ k, v (x k))

def labelTail (Q d j A i : ℕ) (r : ℕ) : ℝ :=
  Real.sqrt (𝔼 x, ‖freqK Q d j A i true r x -
    freqK (255*7*31*127) d j A i true r x‖^2)

def aliasD (Q : ℕ) [NeZero Q] (d j r : ℕ) : ℝ :=
  walk d j j (baseWeight Q) r

def residual (Q : ℕ) [NeZero Q] (d r : ℕ) : Fin 9 → ℝ :=
  let R₀ := aliasD (255*7*31*127) d 3 r - aliasD Q d 3 r
  ![R₀, labelTail Q d 3 3 1 r, labelTail Q d 3 3 2 r, labelTail Q d 3 3 3 r,
    labelTail Q d 3 3 4 r, labelTail Q d 3 3 5 r,
    aliasD Q d 2 r - aliasD (255*7*31*127) d 2 r + 7/5 * R₀,
    labelTail Q d 2 1 1 r, labelTail Q d 2 1 2 r]

end GBLin.Alias

end

end

/- AliasSchurDefs -/
section

/-! Translation by a finite family of labels, with uniform averaging over the labels. -/

noncomputable section
namespace GBLin.Alias
open scoped BigOperators

def T {G H : Type*} [AddCommGroup G] [Fintype H] (z : H → G) (h : H → ℝ)
    (g : G → ℝ) (r : G) : ℝ := 𝔼 a, h a * g (r + z a)

end GBLin.Alias

end

end

/- AliasSchur -/
section

/-!
Two copies of the same nonnegative translation average are dominated
by a translation with the squared weights followed by an unweighted
average. Normalization of the squares then gives an L² contraction.
-/

namespace GBLin.Alias
open Finset
open scoped BigOperators
variable {G H : Type*} [AddCommGroup G] [Fintype H]

theorem T_nonneg (z : H → G) {h : H → ℝ} {g : G → ℝ}
    (hh : ∀ a, 0 ≤ h a) (hg : ∀ r, 0 ≤ g r) (r : G) : 0 ≤ T z h g r :=
  expect_nonneg fun a _ => mul_nonneg (hh a) (hg _)

theorem T_comm (z : H → G) (h k : H → ℝ) (g : G → ℝ) :
    T z h (T z k g) = T z k (T z h g) := by
  funext r
  simp only [T,mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  rw [add_right_comm r,mul_left_comm]

theorem T_average (z : H → G) [Fintype G] (h : H → ℝ) (g : G → ℝ) :
    (𝔼 r, T z h g r) = (𝔼 a, h a) * (𝔼 r, g r) := by
  unfold T
  rw [expect_comm,expect_mul]
  refine expect_congr rfl fun a _ => ?_
  rw [← mul_expect,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  exact congrArg (fun y : ℝ => h a * (y / (Fintype.card G:ℝ)))
    (Fintype.sum_equiv (Equiv.addRight (z a)) _ _ fun _ => rfl)

theorem T_square_weight (z : H → G) (h : H → ℝ) {g : G → ℝ}
    (hg : ∀ r, 0 ≤ g r) (r : G) :
    T z h (T z h g) r ≤ T z (fun a => h a ^ 2) (T z (fun _ => 1) g) r := by
  have hsum : T z h (T z h g) r + T z h (T z h g) r ≤
      T z (fun a => h a ^ 2) (T z (fun _ => 1) g) r +
      T z (fun _ => 1) (T z (fun a => h a ^ 2) g) r := by
    simp only [T,mul_expect,← expect_add_distrib,one_mul]
    refine expect_le_expect fun a _ => expect_le_expect fun b _ => ?_
    linarith only [mul_nonneg (sq_nonneg (h a - h b)) (hg (r + z a + z b))]
  rw [T_comm z (fun _ => 1) (fun a => h a ^ 2)] at hsum
  linarith only [hsum]

theorem T_sq_le (z : H → G) (h : H → ℝ) (f : G → ℝ)
    (hh : ∀ a, 0 ≤ h a) (hu : (𝔼 a, h a) = 1) (r : G) :
    (T z h f r)^2 ≤ T z h (fun x => f x ^ 2) r := by
  let m := T z h f r
  have hl : (𝔼 a, (2*m) * (h a * f (r + z a))) ≤
      𝔼 a, (h a * f (r + z a)^2 + h a * m^2) := by
    refine expect_le_expect fun a _ => ?_
    linarith only [mul_nonneg (hh a) (sq_nonneg (f (r+z a) - m))]
  rw [← mul_expect,expect_add_distrib,← expect_mul,hu,one_mul] at hl
  change 2*m*m ≤ T z h (fun x => f x ^ 2) r + m^2 at hl
  change m^2 ≤ _
  linarith

theorem T_contraction [Fintype G] (z : H → G) (h : H → ℝ) (f : G → ℝ)
    (hh : ∀ a, 0 ≤ h a) (hu : (𝔼 a, h a) = 1) :
    (𝔼 r, (T z h f r)^2) ≤ 𝔼 r, f r ^ 2 := by
  refine le_trans (expect_le_expect (fun r _ => T_sq_le z h f hh hu r)) ?_
  rw [T_average,hu,one_mul]

theorem schur_low [Fintype G] (z : H → G) (h : H → ℝ) (g : G → ℝ)
    (hh : ∀ a, 0 ≤ h a) (hg : ∀ r, 0 ≤ g r) (hu : (𝔼 a, h a ^ 2) = 1) :
    (𝔼 r, (T z h (T z h (T z h g)) r)^2) ≤
      𝔼 r, (T z (fun _ => 1) (T z h g) r)^2 := by
  have hf := T_nonneg z hh hg
  apply le_trans _ (T_contraction z (fun a => h a^2) (T z (fun _ => 1) (T z h g))
    (fun _ => sq_nonneg _) hu)
  exact expect_le_expect fun r _ => pow_le_pow_left₀
    (T_nonneg z hh (T_nonneg z hh hf) r) (T_square_weight z h hf r) 2

end GBLin.Alias

end

/- AliasStationaryMax -/
section

/-! Compactness and nonnegative maximizers for the triple translation energy. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped BigOperators
variable {G H : Type*} [AddCommGroup G] [Fintype G] [Fintype H]

def tripleEnergy (z : H → G) (g : G → ℝ) (h : H → ℝ) : ℝ :=
  𝔼 r, (T z h (T z h (T z h g)) r)^2

omit [Fintype G] in
private theorem abs_T_le (z : H → G) (h : H → ℝ) {f g : G → ℝ}
    (hf : ∀ r, |f r| ≤ g r) (r : G) :
    |T z h f r| ≤ T z (fun a => |h a|) g r := by
  rw [T,T,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

private theorem energy_abs (z : H → G) (h : H → ℝ) {g : G → ℝ} (hg : ∀ r, 0 ≤ g r) :
    tripleEnergy z g h ≤ tripleEnergy z g (fun a => |h a|) := by
  have h1 := abs_T_le z h (f := g) (g := g) (fun r => (abs_of_nonneg (hg r)).le)
  refine expect_le_expect fun r _ => ?_
  exact (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (abs_T_le z h (abs_T_le z h h1) r) 2)

private theorem unit_compact [Nonempty H] :
    IsCompact {h : H → ℝ | (𝔼 a, h a ^ 2) = 1} := by
  let c : ℝ := Real.sqrt (Fintype.card H)
  have h1 : Continuous (fun h : H → ℝ => 𝔼 a, h a^2) := by
    simp only [Fintype.expect_eq_sum_div_card]
    fun_prop
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : H => -c) (b := fun _ => c)) (isClosed_eq h1 continuous_const)
  intro h hh
  change (𝔼 a, h a^2) = 1 at hh
  rw [Fintype.expect_eq_sum_div_card,div_eq_iff (by positivity),one_mul] at hh
  have hb (a : H) : |h a| ≤ c := by
    apply Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _) |>.mpr
    rw [sq_abs,← hh]
    exact single_le_sum (fun i _ => sq_nonneg (h i)) (mem_univ a)
  exact ⟨fun a => (abs_le.mp (hb a)).1,fun a => (abs_le.mp (hb a)).2⟩

theorem triple_max [Nonempty H] (z : H → G) (g : G → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∃ u : H → ℝ, (∀ a, 0 ≤ u a) ∧ (𝔼 a, u a ^ 2) = 1 ∧
      ∀ h : H → ℝ, (𝔼 a, h a ^ 2) = 1 → tripleEnergy z g h ≤ tripleEnergy z g u := by
  have hc : Continuous (tripleEnergy z g) := by
    unfold tripleEnergy
    simp only [T,Fintype.expect_eq_sum_div_card]
    fun_prop
  obtain ⟨u,hu,hmax⟩ := (unit_compact (H := H)).exists_isMaxOn
    ⟨fun _ => 1,by simp⟩ hc.continuousOn
  change (𝔼 a, u a^2) = 1 at hu
  exact ⟨fun a => |u a|,fun a => abs_nonneg _,by simpa only [sq_abs] using hu,
    fun _ hh => (hmax hh).trans (energy_abs z u hg)⟩

omit [Fintype G] in
theorem T_scale (z : H → G) (u : H → ℝ) (f : G → ℝ) (a b : ℝ) :
    T z (fun i => a * u i) (fun r => b * f r) = fun r => (a*b) * T z u f r := by
  funext r
  rw [T,T,mul_expect]
  exact expect_congr rfl fun _ _ => by ring

theorem triple_scale (z : H → G) (u : H → ℝ) (g : G → ℝ) (a : ℝ) :
    tripleEnergy z g (fun i => a*u i) = (a^2)^3 * tripleEnergy z g u := by
  have he : T z (fun i => a*u i) g = fun r => a * T z u g r := by
    simpa only [one_mul,mul_one] using T_scale z u g a 1
  unfold tripleEnergy
  rw [he,T_scale,T_scale,mul_expect]
  exact expect_congr rfl fun _ _ => by ring

theorem triple_raw_bound (z : H → G) (u : H → ℝ) (g : G → ℝ)
    (hmax : ∀ h : H → ℝ, (𝔼 a, h a ^ 2) = 1 → tripleEnergy z g h ≤ tripleEnergy z g u)
    (f : H → ℝ) (hf : 0 < 𝔼 a, f a^2) :
    tripleEnergy z g f ≤ (𝔼 a, f a^2)^3 * tripleEnergy z g u := by
  let m := 𝔼 a, f a ^ 2
  let c := (Real.sqrt m)⁻¹
  have hsq : c^2 = m⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt hf.le]
  have hu : (𝔼 a, (c*f a)^2) = 1 := by
    simp only [mul_pow, ← mul_expect,hsq]
    exact inv_mul_cancel₀ hf.ne'
  have h := hmax (fun a => c*f a) hu
  rw [triple_scale,hsq,inv_pow,inv_mul_le_iff₀ (pow_pos hf 3)] at h
  exact h

end GBLin.Alias

end

end

/- AliasStationary -/
section

/-! The derivative at a maximizing vector in the direction of the constant
one. Homogeneity moves the normalization to the right of the inequality. -/

noncomputable section
namespace GBLin.Alias
open Finset Filter
open scoped BigOperators Topology
variable {G H : Type*} [AddCommGroup G] [Fintype H]

private theorem deriv_expect {I : Type*} [Fintype I] {f : I → ℝ → ℝ} {v : I → ℝ}
    (h : ∀ i, HasDerivAt (f i) (v i) 0) :
    HasDerivAt (fun t => 𝔼 i, f i t) (𝔼 i, v i) 0 := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum (u := univ) (fun i _ => h i)).div_const _

private def line (u : H → ℝ) (t : ℝ) : H → ℝ := fun a => u a + t

omit [Fintype H] in
private theorem line_zero (u : H → ℝ) : line u 0 = u := by
  funext a
  exact add_zero _

omit [Fintype H] in
private theorem line_deriv (u : H → ℝ) (a : H) :
    HasDerivAt (fun t => line u t a) 1 0 := (hasDerivAt_id' 0).const_add (u a)

private theorem T_step (z : H → G) (u : H → ℝ) (f : ℝ → G → ℝ) (v : G → ℝ)
    (h : ∀ x, HasDerivAt (fun t => f t x) (v x) 0) (r : G) :
    HasDerivAt (fun t => T z (line u t) (f t) r)
      (T z (fun _ => 1) (f 0) r + T z u v r) 0 := by
  simp only [T,← expect_add_distrib]
  refine deriv_expect (f := fun a t => line u t a * f t (r + z a)) (fun a => ?_)
  simpa only [line_zero] using! (line_deriv u a).mul (h (r+z a))

private theorem T_first (z : H → G) (u : H → ℝ) (g : G → ℝ) (r : G) :
    HasDerivAt (fun t => T z (line u t) g r) (T z (fun _ => 1) g r) 0 := by
  unfold T
  exact deriv_expect (f := fun a t => line u t a * g (r + z a))
    (fun a => (line_deriv u a).mul_const _)

private theorem T_second (z : H → G) (u : H → ℝ) (g : G → ℝ) (r : G) :
    HasDerivAt (fun t => T z (line u t) (T z (line u t) g) r)
      (2 * T z (fun _ => 1) (T z u g) r) 0 := by
  have h := T_step z u (fun t => T z (line u t) g)
    (T z (fun _ => 1) g) (T_first z u g) r
  rw [line_zero,T_comm z u (fun _ => 1),← two_mul] at h
  exact h

private theorem T_third (z : H → G) (u : H → ℝ) (g : G → ℝ) (r : G) :
    HasDerivAt (fun t => T z (line u t) (T z (line u t) (T z (line u t) g)) r)
      (3 * T z (fun _ => 1) (T z u (T z u g)) r) 0 := by
  have h := T_step z u (fun t => T z (line u t) (T z (line u t) g))
    (fun x => 2 * T z (fun _ => 1) (T z u g) x) (T_second z u g) r
  have h2 : T z u (fun x => 2 * T z (fun _ => 1) (T z u g) x) =
      fun x => 2 * T z u (T z (fun _ => 1) (T z u g)) x := by
    simpa only [one_mul] using T_scale z u (T z (fun _ => 1) (T z u g)) 1 2
  rw [line_zero,h2,T_comm z u (fun _ => 1)] at h
  convert h using 1
  ring

private theorem deriv_mass (u : H → ℝ) :
    HasDerivAt (fun t => 𝔼 a, line u t a ^ 2) (2 * 𝔼 a, u a) 0 := by
  rw [mul_expect]
  refine deriv_expect (f := fun a t => line u t a ^ 2) fun a => ?_
  simpa only [line_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    (line_deriv u a).pow 2

variable [Fintype G]

private theorem deriv_energy (z : H → G) (u : H → ℝ) (g : G → ℝ) :
    HasDerivAt (fun t => tripleEnergy z g (line u t))
      (6 * 𝔼 r, T z u (T z u (T z u g)) r * T z (fun _ => 1) (T z u (T z u g)) r) 0 := by
  unfold tripleEnergy
  rw [mul_expect]
  refine deriv_expect (f := fun r t =>
    T z (line u t) (T z (line u t) (T z (line u t) g)) r ^ 2) fun r => ?_
  have h := (T_third z u g r).pow 2
  rw [line_zero] at h
  convert h using 1
  norm_num
  ring

theorem triple_stationary (z : H → G) (u : H → ℝ) (g : G → ℝ)
    (hu : (𝔼 a, u a ^ 2) = 1)
    (hmax : ∀ h : H → ℝ, (𝔼 a, h a ^ 2) = 1 → tripleEnergy z g h ≤ tripleEnergy z g u) :
    (𝔼 a, u a) * tripleEnergy z g u =
      𝔼 r, T z u (T z u (T z u g)) r * T z (fun _ => 1) (T z u (T z u g)) r := by
  let m (t : ℝ) := 𝔼 a, line u t a ^ 2
  have hm : m 0 = 1 := by unfold m; rw [line_zero,hu]
  have hn : ∀ᶠ t in 𝓝 0, 0 < m t :=
    (deriv_mass u).continuousAt.eventually (lt_mem_nhds (show 0 < m 0 by rw [hm];norm_num))
  have hp : IsLocalMax (fun t => tripleEnergy z g (line u t) - m t ^ 3 * tripleEnergy z g u) 0 := by
    filter_upwards [hn] with t ht
    rw [line_zero,hm,one_pow,one_mul,sub_self]
    exact sub_nonpos.mpr (triple_raw_bound z u g hmax (line u t) ht)
  have hd := hp.hasDerivAt_eq_zero ((deriv_energy z u g).sub
    (((deriv_mass u).pow 3).mul_const (tripleEnergy z g u)))
  rw [line_zero,hu] at hd
  norm_num at hd
  linarith only [hd]

theorem stationary [Nonempty H] (z : H → G) (g : G → ℝ) (hg : ∀ r, 0 ≤ g r) :
    ∃ u : H → ℝ, (∀ a, 0 ≤ u a) ∧ (𝔼 a, u a ^ 2) = 1 ∧
      (∀ h : H → ℝ, (𝔼 a, h a ^ 2) = 1 →
        (𝔼 r, (T z h (T z h (T z h g)) r)^2) ≤
          𝔼 r, (T z u (T z u (T z u g)) r)^2) ∧
      (𝔼 a, u a) * (𝔼 r, (T z u (T z u (T z u g)) r)^2) =
        𝔼 r, T z u (T z u (T z u g)) r * T z (fun _ => 1) (T z u (T z u g)) r := by
  obtain ⟨u,h0,hu,hmax⟩ := triple_max z g hg
  exact ⟨u,h0,hu,hmax,triple_stationary z u g hu hmax⟩

end GBLin.Alias

end

end
