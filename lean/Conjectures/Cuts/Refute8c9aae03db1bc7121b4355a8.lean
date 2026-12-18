import Mathlib
import Main
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.GRHPrimeClass

/-!
# Failure of the two-ended factor expansion

Take an odd squarefree W with K+4 prime factors and a large exponent n.
For each divisor e of W^n collect primes p with p-2 = W e t, where t is
at most H and coprime to W. The gcd with W^(n+1) determines the label e.
Multiplication retains two prime labels, up to order. In contrast, the
shifted product has just one divisor label, now dividing W^(2(n+1)).

Averaging supplies a common even N such that N-pq is prime for many
products. This removes every reflected edge. The unshifted destinations
lie in a short initial interval. Comparing cardinalities leaves a power
of n beyond the proposed expansion factor.
-/

namespace FactorFlow

def ps (M q : ℕ) := (Finset.Ioc (M/4) (2*(M/4))).filter (fun p => p.Prime ∧ p % q = M % q)

def Rich (M₀ : ℕ) : Prop :=
  ∀ M q : ℕ, M₀ ≤ M → 0 < q → q^8 ≤ M → M.Coprime q →
    M ≤ 32 * (1 + Nat.log 2 M) * q * (ps M q).card

def cap (W n : ℕ) := W^(32*(n+1))
def bandVal (W H e : ℕ) := W * e * (H+1) + 2
def pool (W H e : ℕ) := ps (bandVal W H e) (W*e*W)
def poolAll (W n H : ℕ) := ((W^n).divisors).biUnion (pool W H)
def dest (W n H : ℕ) := Finset.image₂ (· * ·) (W^(2*(n+1))).divisors (Finset.Icc 1 (H^2))

end FactorFlow

namespace FactorFlow
open Filter Real

private theorem cost_eventually (A : ℝ) (hA : 0 < A) :
    ∀ᶠ M : ℕ in atTop, A * Real.log M ^ 2 ≤ √(√(M : ℝ)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).bound
    (show 0 < 1/A by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with M hM
  have hb : Real.log M ^ 2 ≤ 1/A * (M:ℝ)^(1/4:ℝ) := by
    simpa only [Real.norm_of_nonneg (sq_nonneg (Real.log M)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _), Real.rpow_two] using hM
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg M), show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  calc
    _ ≤ A * (1/A * (M:ℝ)^(1/4:ℝ)) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_one_div_cancel hA.ne', one_mul]

private theorem bound_error {M q U : ℕ} {C : ℝ} (hc : 0 < C)
    (hU : 2 ≤ U) (hu : U ≤ M) (hq : 0 < q) (hqm : q^8 ≤ M)
    (hl : 1 ≤ Real.log M)
    (hs : 16 * (18*C + 2) * Real.log M ^ 2 ≤ √(√(M:ℝ))) :
    (q:ℝ) * (2*C*√(U:ℝ)*Real.log (2*(q:ℝ)*U)^2 +
        2*√(U:ℝ)*Real.log U) ≤ (M:ℝ)/16 := by
  have h2 : (2:ℝ) ≤ U := by exact_mod_cast hU
  have h2m : (2:ℝ) ≤ M := by exact_mod_cast hU.trans hu
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqM : q ≤ M := (Nat.le_self_pow (by decide : 8 ≠ 0) q).trans hqm
  have hq4 : (q:ℝ)^4 ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_right hq (by decide : 4 ≤ 8)).trans hqm
  have hqroot : (q:ℝ) ≤ √(√(M:ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact hq4
  have hpos : 0 < (U:ℝ) := by linarith
  have hlo : Real.log U ≤ Real.log M :=
    Real.log_le_log hpos (by exact_mod_cast hu)
  have hll : Real.log U ≤ Real.log M ^ 2 := by nlinarith
  have hlog : Real.log (2*(q:ℝ)*U) ≤ 3*Real.log M := by
    rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (by norm_num) (by positivity)]
    linarith only [hlo,Real.log_le_log (by norm_num : (0:ℝ)<2) h2m,
      Real.log_le_log (by positivity : (0:ℝ)<q) (by exact_mod_cast hqM : (q:ℝ) ≤ M)]
  have hnonneg : 0 ≤ Real.log (2*(q:ℝ)*U) :=
    Real.log_nonneg (by nlinarith [mul_le_mul hq1 h2 (by norm_num) (by positivity)])
  have hsq := pow_le_pow_left₀ hnonneg hlog 2
  calc
    _ ≤ (q:ℝ) * ((18*C+2) * √(U:ℝ) * Real.log M ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*C*√(U:ℝ) by positivity),
        mul_le_mul_of_nonneg_left hll (show 0 ≤ 2*√(U:ℝ) by positivity)]
    _ = (q:ℝ) * √(U:ℝ) * (16 * (18*C+2) * Real.log M ^ 2) /16 := by ring
    _ ≤ √(√(M:ℝ)) * √(M:ℝ) * √(√(M:ℝ)) / 16 := by gcongr
    _ = _ := by
      rw [mul_right_comm, Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]

private theorem bound_nat_log {M U : ℕ} (hU : 2 ≤ U) (hu : U ≤ M) :
    Real.log (U : ℝ) ≤ 1 + (Nat.log 2 M : ℝ) := by
  have hp : U ≤ (2:ℕ)^(1+Nat.log 2 M) :=
    hu.trans (Nat.lt_pow_of_log_lt (by decide) (by omega)).le
  have hu0 : 0 < U := by omega
  have h := Real.log_le_log (by positivity : 0 < (U:ℝ))
    (show (U:ℝ) ≤ (2:ℝ)^(1+Nat.log 2 M) by exact_mod_cast hp)
  rw [Real.log_pow] at h
  push_cast at h
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact h.trans (mul_le_of_le_one_right (by positivity) ht)

theorem abundant
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ M₀ : ℕ, Rich M₀ := by
  obtain ⟨C,hc,hcount⟩ := Goldbach.IsolatedLoggap.exists_grhPrimeClassLower hGRH
  have hlog : Tendsto (fun M : ℕ => Real.log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ M : ℕ in atTop, ∀ q : ℕ, 0 < q → q^8 ≤ M → M.Coprime q →
      M ≤ 32 * (1 + Nat.log 2 M) * q * (ps M q).card := by
    filter_upwards [eventually_ge_atTop (8:ℕ), hlog.eventually_ge_atTop 1,
      cost_eventually (16 * (18*C+2)) (by positivity)] with M hM hl hs
    intro q hq hqm hco
    let L := M/4
    let U := 2*L
    have hL : 2 ≤ L := by dsimp [L]; omega
    have hLU : L ≤ U := by dsimp [U]; omega
    have hU := hL.trans hLU
    have hu : U ≤ M := by dsimp [U,L]; omega
    have hlogU : 0 < Real.log U := Real.log_pos (by exact_mod_cast hU)
    have hn : (M:ℝ)/8 ≤ (U:ℝ)-L := by
      have h : M + 8*L ≤ 8*U := by dsimp [U,L]; omega
      have ht : (M:ℝ) + 8*L ≤ 8*U := by exact_mod_cast h
      linarith
    have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
    have htq : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hmain : (M:ℝ)/8 ≤ (q:ℝ) * (((U:ℝ)-L) / q.totient) := by
      calc
        _ ≤ (U:ℝ)-L := hn
        _ = (q.totient:ℝ) * (((U:ℝ)-L) / q.totient) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right htq
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hLU)) ht.le)
    have hbound := (div_le_iff₀ hlogU).mp (hcount q M L U hq hco hL hLU)
    have heq : Goldbach.IsolatedLoggap.primeClass q M L U = ps M q := by
      ext p
      simp only [Goldbach.IsolatedLoggap.primeClass, ps, L, U, Finset.mem_filter, and_comm]
    rw [heq] at hbound
    have herr := bound_error hc hU hu hq hqm hl hs
    have hcard := mul_le_mul_of_nonneg_left (bound_nat_log hU hu)
      (show 0 ≤ (q:ℝ) * (ps M q).card by positivity)
    have hfinal : (M:ℝ) ≤ 32 * (1 + (Nat.log 2 M : ℝ)) * q * (ps M q).card := by
      linarith only [hmain,herr,hcard,
        mul_le_mul_of_nonneg_left hbound (show 0 ≤ (q:ℝ) by positivity),
        (show 0 ≤ (M:ℝ) by positivity)]
    exact_mod_cast hfinal
  obtain ⟨M₀,h⟩ := eventually_atTop.1 hev
  exact ⟨M₀, fun M q hm => h M hm q⟩

end FactorFlow

namespace FactorFlow

open scoped Classical

def shrink (m u : ℕ) : Prop :=
  3 ≤ u ∧ ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ m = a*b ∧
    (u = a ∨ u = b ∨ u = a+b-1 ∨ u = (a-2)*(b-2))

theorem prime_no_shrink {m u : ℕ} (hm : m.Prime) : ¬ shrink m u := by
  rintro ⟨_, a, b, ha, hb, h, _⟩
  have ha' := (Nat.dvd_prime hm).mp (show a ∣ m from ⟨b, h⟩)
  have ham : a = m := ha'.resolve_left (by omega)
  have he : a * 1 = a * b := by rw [mul_one, ← h, ham]
  have hb' := mul_left_cancel₀ (show a ≠ 0 by omega) he
  omega

private theorem pq_left {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : 3 ≤ b) (h : p*q = a*b) (hd : p ∣ a) : a = p ∧ b = q := by
  obtain ⟨t, ht⟩ := hd
  have hq' : q = t*b := mul_left_cancel₀ hp.ne_zero (by rw [h, ht, mul_assoc])
  have hbq : b = q := ((Nat.dvd_prime hq).mp
    (show b ∣ q from ⟨t, hq'.trans (mul_comm t b)⟩)).resolve_left (by omega)
  have hpa : p = a := mul_right_cancel₀ hq.ne_zero (by rw [h, hbq])
  exact ⟨hpa.symm, hbq⟩

theorem shrink_pq {p q u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : shrink (p*q) u) :
    u = p ∨ u = q ∨ u = p+q-1 ∨ u = (p-2)*(q-2) := by
  obtain ⟨_, a, b, ha, hb, he, hu⟩ := h
  have hdiv : p ∣ a*b := ⟨q, he.symm⟩
  rcases hp.dvd_mul.mp hdiv with hpa | hpb
  · obtain ⟨rfl, rfl⟩ := pq_left hp hq hb he hpa
    exact hu
  · obtain ⟨rfl, rfl⟩ := pq_left hp hq ha (he.trans (mul_comm a b)) hpb
    rcases hu with hu | hu | hu | hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inl hu
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (hu.trans (mul_comm _ _))))

/-- For semiprimes with prime reflections, every edge is a factor shrink.
Only the product of the two shifted primes may exceed the small interval. -/
theorem flow_bounds {N B : ℕ} {S D : Finset ℕ}
    (hS : S ⊆ (Finset.Icc 3 (N-3)).filter (fun x => Odd x))
    (hfac : ∀ x ∈ S, ∃ p q : ℕ, 3 ≤ p ∧ p ≤ B ∧ 3 ≤ q ∧ q ≤ B ∧
      p.Prime ∧ q.Prime ∧ x = p*q ∧ (N-x).Prime ∧ (p-2)*(q-2) ∈ D) :
    let V := (Finset.Icc 3 (N-3)).filter (fun x => Odd x)
    let edge := fun x y : ℕ => shrink x y ∨ shrink (N-x) (N-y)
    (∀ x ∈ S, ∃ y ∈ V, edge x y) ∧
      ((V \ S).filter (fun y => ∃ x ∈ S, edge x y)) ⊆ Finset.Icc 0 (2*B) ∪ D := by
  intro V edge
  constructor
  · intro x hx
    obtain ⟨p, q, hp, _, hq, _, hp', _, hx', _, _⟩ := hfac x hx
    have hxn := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS hx)).1).2
    have hpx : p ≤ x := hx' ▸ Nat.le_mul_of_pos_right p (by omega)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hpx.trans hxn⟩,
      hp'.odd_of_ne_two (by omega)⟩, Or.inl ⟨hp, p, q, hp, hq, hx', Or.inl rfl⟩⟩
  · intro y hy
    obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨p, q, _, hp, _, hq, hp', hq', hx', hnx, hd⟩ := hfac x hx
    have hs : shrink x y := he.resolve_right (prime_no_shrink hnx)
    rw [hx'] at hs
    apply Finset.mem_union.mpr
    rcases shrink_pq hp' hq' hs with h | h | h | h
    · exact Or.inl (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    · exact Or.inl (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    · exact Or.inl (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    · exact Or.inr (h.symm ▸ hd)

end FactorFlow

namespace FactorFlow

open Finset

def products (A : Finset ℕ) : Finset ℕ := image₂ (· * ·) A A

def sectionAt (X : Finset ℕ) (N : ℕ) : Finset ℕ := X.filter fun x => (N - x).Prime

theorem products_nonempty {A : Finset ℕ} (hA : A.Nonempty) : (products A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a * a, mem_image₂.mpr ⟨a, ha, a, ha, rfl⟩⟩

theorem products_spec {B : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, a.Prime ∧ 3 ≤ a ∧ a ≤ B) :
    ∀ x ∈ products A, Odd x ∧ 3 ≤ x ∧ x ≤ B^2 := by
  intro x hx
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_image₂.mp hx
  obtain ⟨h1, h2, h3⟩ := hA p hp
  obtain ⟨h4, h5, h6⟩ := hA q hq
  exact ⟨(h1.odd_of_ne_two (by omega)).mul (h4.odd_of_ne_two (by omega)),
    by nlinarith, by rw [sq]; exact Nat.mul_le_mul h3 h6⟩

theorem products_card {A : Finset ℕ} (hA : ∀ a ∈ A, a.Prime) :
    A.card^2 ≤ 2 * (products A).card := by
  rw [sq, ← card_product]
  apply card_le_mul_card_image_of_maps_to (f := fun z : ℕ × ℕ => z.1 * z.2)
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_product.mp hz
    exact mem_image₂.mpr ⟨z.1, h1, z.2, h2, rfl⟩
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_image₂.mp hm
  have hcard : (insert (a,b) ({(b,a)} : Finset (ℕ × ℕ))).card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  refine le_trans (card_le_card ?_) hcard
  rintro ⟨p, q⟩ hz
  obtain ⟨hpq, he⟩ := mem_filter.mp hz
  change p * q = a * b at he
  have hp : p.Prime := hA p (mem_product.mp hpq).1
  have hd : p ∣ a * b := ⟨q, he.symm⟩
  rcases hp.dvd_mul.mp hd with h | h
  · have hpa := (Nat.prime_dvd_prime_iff_eq hp (hA a ha)).mp h
    subst p
    have hqb := Nat.eq_of_mul_eq_mul_left (hA a ha).pos he
    simp [hqb]
  · have hpb := (Nat.prime_dvd_prime_iff_eq hp (hA b hb)).mp h
    subst p
    rw [mul_comm a b] at he
    have hqa := Nat.eq_of_mul_eq_mul_left (hA b hb).pos he
    simp [hqa]

theorem average {B : ℕ} {X Q : Finset ℕ}
    (hX : ∀ x ∈ X, Odd x ∧ 3 ≤ x ∧ x ≤ B^2)
    (hQ : ∀ q ∈ Q, Odd q ∧ q.Prime ∧ B^2 < q ∧ q ≤ 3*B^2)
    (hnX : X.Nonempty) (hnQ : Q.Nonempty) :
    ∃ N : ℕ, Even N ∧ B^2 ≤ N ∧ N ≤ 4*B^2 ∧
        (sectionAt X N).card * (4*B^2+1) ≥ X.card * Q.card := by
  let T := image₂ (· + ·) X Q
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hnX
    obtain ⟨q,hq⟩ := hnQ
    exact ⟨x+q, mem_image₂.mpr ⟨x,hx,q,hq,rfl⟩⟩
  have hspec : ∀ n ∈ T, Even n ∧ B^2 ≤ n ∧ n ≤ 4*B^2 := by
    intro n hn
    obtain ⟨x,hx,q,hq,rfl⟩ := mem_image₂.mp hn
    obtain ⟨ho,_,hu⟩ := hX x hx
    obtain ⟨ho',_,hl',hu'⟩ := hQ q hq
    exact ⟨ho.add_odd ho', by omega, by omega⟩
  have hc : T.card ≤ 4*B^2+1 := by
    have hs : T ⊆ range (4*B^2+1) := fun n hn => mem_range.mpr
      (Nat.lt_succ_of_le (hspec n hn).2.2)
    simpa only [card_range] using card_le_card hs
  obtain ⟨N,hN,hmax⟩ := T.exists_max_image (fun n => (sectionAt X n).card) hT
  obtain ⟨he,hl,hu⟩ := hspec N hN
  refine ⟨N,he,hl,hu,?_⟩
  rw [← card_product]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
  apply card_le_mul_card_image_of_maps_to (f := fun z : ℕ × ℕ => z.1 + z.2)
  · intro z hz
    obtain ⟨hx,hq⟩ := mem_product.mp hz
    exact mem_image₂.mpr ⟨z.1,hx,z.2,hq,rfl⟩
  intro n hn
  refine le_trans ?_ (hmax n hn)
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hp,hs⟩ := mem_filter.mp hz
    obtain ⟨hx,hq⟩ := mem_product.mp hp
    change z.1 + z.2 = n at hs
    refine mem_filter.mpr ⟨hx, ?_⟩
    rw [show n - z.1 = z.2 by omega]
    exact (hQ _ hq).2.1
  · intro z hz w hw heq
    have hs := (mem_filter.mp hz).2
    have hs' := (mem_filter.mp hw).2
    change z.1 + z.2 = n at hs
    change w.1 + w.2 = n at hs'
    exact Prod.ext heq (by omega)

end FactorFlow

namespace FactorFlow

open Finset
open scoped Classical

theorem graph {B : ℕ} {A D Q : Finset ℕ}
    (hA : ∀ a ∈ A, a.Prime ∧ 3 ≤ a ∧ a ≤ B)
    (hD : ∀ a ∈ A, ∀ b ∈ A, (a-2)*(b-2) ∈ D)
    (hQ : ∀ q ∈ Q, Odd q ∧ q.Prime ∧ B^2 < q ∧ q ≤ 3*B^2)
    (hnA : A.Nonempty) (hnQ : Q.Nonempty) (hb : 3 ≤ B) :
    ∃ (N : ℕ) (S : Finset ℕ),
      let V := (Finset.Icc 3 (N-3)).filter (fun x => Odd x)
      let edge := fun x y : ℕ => shrink x y ∨ shrink (N-x) (N-y)
      Even N ∧ B^2 ≤ N ∧ N ≤ 4*B^2 ∧ S ⊆ V ∧ S.Nonempty ∧
        (∀ x ∈ S, ∃ y ∈ V, edge x y) ∧
        ((V \ S).filter (fun y => ∃ x ∈ S, edge x y)).card ≤ 2*B+1+D.card ∧
        A.card^2*Q.card ≤ 2*S.card*(4*B^2+1) := by
  obtain ⟨N, he, hl, hu, hc⟩ :=
    average (products_spec hA) hQ (products_nonempty hnA) hnQ
  let S := sectionAt (products A) N
  have hs : S ⊆ (Finset.Icc 3 (N-3)).filter (fun x => Odd x) := by
    intro x hx
    obtain ⟨hx', hp⟩ := mem_filter.mp hx
    obtain ⟨ho, hxl, hxu⟩ := products_spec hA x hx'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hxl, ?_⟩, ho⟩
    have ht := hp.two_le
    have hb' : 9 ≤ B^2 := by nlinarith
    obtain ⟨k, hk⟩ := ho
    obtain ⟨j, hj⟩ := he
    omega
  have hf : ∀ x ∈ S, ∃ p q : ℕ, 3 ≤ p ∧ p ≤ B ∧ 3 ≤ q ∧ q ≤ B ∧
      p.Prime ∧ q.Prime ∧ x = p*q ∧ (N-x).Prime ∧ (p-2)*(q-2) ∈ D := by
    intro x hx
    obtain ⟨hx', hp'⟩ := mem_filter.mp hx
    obtain ⟨p, hp, q, hq, heq⟩ := mem_image₂.mp hx'
    obtain ⟨h1, h2, h3⟩ := hA p hp
    obtain ⟨h4, h5, h6⟩ := hA q hq
    exact ⟨p, q, h2, h3, h5, h6, h1, h4, heq.symm, hp', hD p hp q hq⟩
  obtain ⟨hedge, hbd⟩ := flow_bounds hs hf
  have hnS : S.Nonempty := by
    have hprod := Nat.mul_pos (card_pos.mpr (products_nonempty hnA)) (card_pos.mpr hnQ)
    exact card_pos.mp (Nat.pos_of_mul_pos_right (hprod.trans_le hc))
  refine ⟨N, S, he, hl, hu, hs, hnS, hedge, ?_, ?_⟩
  · refine (card_le_card hbd).trans ((card_union_le ..).trans ?_)
    simp [Nat.card_Icc]
  · calc
      _ ≤ 2 * (products A).card * Q.card :=
        Nat.mul_le_mul_right _ (products_card fun a ha => (hA a ha).1)
      _ = 2 * ((products A).card * Q.card) := mul_assoc _ _ _
      _ ≤ 2 * (S.card * (4*B^2+1)) := Nat.mul_le_mul_left _ hc
      _ = _ := (mul_assoc _ _ _).symm

end FactorFlow

namespace FactorFlow

private theorem box_aux (m : ℕ) :
    ∃ W : ℕ, 0 < W ∧ (0 < m → 3 ≤ W) ∧ Odd W ∧
      ∀ n : ℕ, ((W^n).divisors).card = (n+1)^m := by
  induction m with
  | zero => exact ⟨1, by decide, by simp, odd_one, by simp⟩
  | succ m ih =>
    obtain ⟨W, hW, _, ho, hc⟩ := ih
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (W + 3)
    have hcop : W.Coprime p :=
      (Nat.coprime_of_lt_prime hW.ne' (by omega) hprime).symm
    refine ⟨W*p, Nat.mul_pos hW hprime.pos, ?_,
      ho.mul (hprime.odd_of_ne_two (by omega)), ?_⟩
    · intro _
      exact le_trans (show 3 ≤ p by omega) (Nat.le_mul_of_pos_left p hW)
    · intro n
      have hcop' : (W^n).Coprime (p^n) := (hcop.pow_left n).pow_right n
      rw [mul_pow, hcop'.card_divisors_mul, hc n, Nat.divisors_prime_pow hprime,
        Finset.card_map, Finset.card_range, pow_succ]

/-- Using a product of distinct odd primes gives a divisor box of rank m. -/
theorem box {m : ℕ} (hm : 0 < m) :
    ∃ W : ℕ, 3 ≤ W ∧ Odd W ∧ ∀ n : ℕ, ((W^n).divisors).card = (n+1)^m := by
  obtain ⟨W, _, hW, ho, hc⟩ := box_aux m
  exact ⟨W, hW hm, ho, hc⟩

end FactorFlow

namespace FactorFlow

def loss (W H : ℕ) := 32 * (1 + Nat.log 2 (5*(H^2)^2)) * W

private theorem loss_linear (W n : ℕ) :
    loss W (cap W n) ≤ 32 * (4 + 128*W) * W * (n+1) := by
  have hw : W ≤ 2^W := (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
  have hpow : 5*((cap W n)^2)^2 ≤ 2^(3 + W*(32*(n+1))*2*2) := by
    rw [pow_add, pow_mul, pow_mul, pow_mul]
    exact Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left hw (32*(n+1))) 2) 2)
  have hl := Nat.log_mono_right (b := 2) hpow
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at hl
  have hlin : 1 + Nat.log 2 (5*((cap W n)^2)^2) ≤ (4+128*W)*(n+1) := by
    nlinarith only [hl, Nat.zero_le n]
  unfold loss
  exact (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 32 hlin)).trans_eq (by ring)

theorem choose_scale (C K M₀ W : ℕ) (hw : 3 ≤ W) :
    ∃ n H : ℕ, H = cap W n ∧ M₀ ≤ H ∧
      10 * (C * (loss W H)^K) * (3 + 3^(K+4)) * (loss W H)^3 < (n+1)^(K+4) := by
  let R := 32 * (4 + 128*W) * W
  let A := 10 * (C * R^K) * (3 + 3^(K+4)) * R^3
  let n := A + M₀
  have ha : A < n+1 := by omega
  refine ⟨n, cap W n, rfl, ?_, ?_⟩
  · exact (show M₀ ≤ 32*(n+1) by omega).trans (Nat.lt_pow_self
      (show 1 < W by omega)).le
  have h : loss W (cap W n) ≤ R*(n+1) := loss_linear W n
  calc
    _ ≤ 10 * (C * (R*(n+1))^K) * (3 + 3^(K+4)) * (R*(n+1))^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h K)))) (Nat.pow_le_pow_left h 3)
    _ = A * (n+1)^(K+3) := by
      unfold A
      rw [mul_pow R (n+1) K, mul_pow R (n+1) 3, pow_add (n+1) K 3]
      ac_rfl
    _ < (n+1) * (n+1)^(K+3) := Nat.mul_lt_mul_of_pos_right ha (by positivity)
    _ = (n+1)^(K+4) := (pow_succ' (n+1) (K+3)).symm

end FactorFlow

namespace FactorFlow

theorem cap_large {W n H : ℕ} (hw : 3 ≤ W) (hh : H = cap W n) :
    3 ≤ H ∧ n+1 ≤ H := by
  have hw' : 0 < W := by omega
  rw [hh, cap]
  constructor
  · calc
      3 ≤ W := hw
      _ = W^1 := (pow_one _).symm
      _ ≤ W^(32*(n+1)) := Nat.pow_le_pow_right hw' (by omega)
  · have h : n < W^n := Nat.lt_pow_self (by omega)
    exact h.trans_le (Nat.pow_le_pow_right hw' (by omega))

theorem one_pool {M₀ W n H e : ℕ} (hrich : Rich M₀) (hw : 3 ≤ W) (ho : Odd W)
    (hh : H = cap W n) (hm : M₀ ≤ H) (he : e ∈ (W^n).divisors) :
    H ≤ 32 * (1 + Nat.log 2 (H^2)) * W * (pool W H e).card := by
  have hH := (cap_large hw hh).1
  have hw' : 0 < W := by omega
  have he' : 0 < e := Nat.pos_of_mem_divisors he
  have hwe : 0 < W * e := Nat.mul_pos hw' he'
  have hePow : e ∣ W^n := (Nat.mem_divisors.mp he).1
  have hcop2 : Nat.Coprime 2 (W * e) :=
    Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_left,
      Nat.Coprime.of_dvd_right hePow (ho.coprime_two_left.pow_right n)⟩
  have hcop : Nat.Coprime (bandVal W H e) (W * e) :=
    (Nat.coprime_mul_left_add_left 2 (W * e) (H+1)).mpr hcop2
  have hcopq : Nat.Coprime (bandVal W H e) (W * e * W) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨hcop, Nat.Coprime.of_dvd_right (dvd_mul_right W e) hcop⟩
  have hq : W * e * W ≤ W^(n+2) := by
    calc
      W * e * W ≤ W * W^n * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left W (Nat.divisor_le he))
      _ = W^(n+2) := by rw [pow_succ, pow_succ, mul_comm W (W^n)]
  have hq8 : (W * e * W)^8 ≤ H := by
    calc
      _ ≤ (W^(n+2))^8 := Nat.pow_le_pow_left hq 8
      _ = W^((n+2)*8) := (pow_mul ..).symm
      _ ≤ H := by
        rw [hh, cap]
        exact Nat.pow_le_pow_right hw' (by omega)
  have hwe3 : W * e * 3 ≤ H := by
    calc
      _ ≤ W * e * W := Nat.mul_le_mul_left _ hw
      _ ≤ W^(n+2) := hq
      _ ≤ H := by
        rw [hh, cap]
        exact Nat.pow_le_pow_right hw' (by omega)
  have hlo : W * e * H ≤ bandVal W H e := by
    unfold bandVal
    rw [Nat.mul_succ]
    omega
  have hHM : H ≤ bandVal W H e := (Nat.le_mul_of_pos_left H hwe).trans hlo
  have hhi : bandVal W H e ≤ H^2 := by
    unfold bandVal
    nlinarith only [hH, Nat.mul_le_mul_right H hH, Nat.mul_le_mul_right (H+1) hwe3]
  have hb := hrich (bandVal W H e) (W * e * W) (hm.trans hHM)
    (Nat.mul_pos hwe hw') (hq8.trans hHM) hcopq
  have hlog := Nat.log_mono_right (b := 2) hhi
  refine Nat.le_of_mul_le_mul_left ?_ hwe
  calc
    W * e * H ≤ _ := hlo.trans hb
    _ ≤ 32 * (1 + Nat.log 2 (H^2)) * (W * e * W) * (pool W H e).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog 1)))
    _ = W * e * (32 * (1 + Nat.log 2 (H^2)) * W * (pool W H e).card) := by ring

end FactorFlow

namespace FactorFlow

/-- The progression fixes the part of p−2 supported on primes dividing W. -/
theorem pool_spec {W n H e p : ℕ} (hw : 3 ≤ W) (he : e ∈ (W^n).divisors)
    (hh : H = cap W n) (hp : p ∈ pool W H e) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ H^2 ∧
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ H ∧ Nat.Coprime t W ∧ p - 2 = W*e*t := by
  have hw0 : 0 < W := by omega
  have hd : e ∣ W^n := (Nat.mem_divisors.mp he).1
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd (pow_pos hw0 n)
  have hwe : 3 ≤ W*e := hw.trans (Nat.le_mul_of_pos_right _ he0)
  have hbound : W*e ≤ H := by
    rw [hh, cap]
    calc
      W*e ≤ W * W^n := Nat.mul_le_mul_left W (Nat.le_of_dvd (pow_pos hw0 n) hd)
      _ = W^(n+1) := (pow_succ' W n).symm
      _ ≤ W^(32*(n+1)) := Nat.pow_le_pow_right hw0 (by omega)
  have hcap : W ∣ H := by
    rw [hh, cap]
    exact dvd_pow_self _ (by omega)
  obtain ⟨v, hv⟩ := hcap
  have hband : bandVal W H e = W*e + 2 + W*e*W*v := by
    rw [bandVal, hv]
    ring
  have hlt : W*e + 2 < W*e*W := by nlinarith
  obtain ⟨hI, hprime, hres⟩ := Finset.mem_filter.mp hp
  have hupper := (Finset.mem_Ioc.mp hI).2
  rw [hband, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hres
  let t := 1 + W * (p / (W*e*W))
  have heq : W*e*t + 2 = p := by
    have hm := Nat.mod_add_div p (W*e*W)
    rw [hres] at hm
    dsimp [t]
    convert hm using 1
    ring
  have hpos : 1 ≤ t := by dsimp [t]; omega
  have hp3 : 3 ≤ p := by nlinarith
  have htwice : 2*p ≤ W*e*(H+1) + 2 := by
    change p ≤ 2 * (bandVal W H e / 4) at hupper
    unfold bandVal at hupper
    omega
  have ht : t ≤ H := by
    by_contra! h
    have hmul : W*e*(H+1) ≤ W*e*t := Nat.mul_le_mul_left (W*e) h
    omega
  have hc : Nat.Coprime t W := by
    rw [show t = 1 + W * (p / (W*e*W)) from rfl, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  exact ⟨hprime, hp3, by nlinarith, t, hpos, ht, hc, by omega⟩

private theorem pool_gcd {W n H e p : ℕ} (hw : 3 ≤ W) (he : e ∈ (W^n).divisors)
    (hh : H = cap W n) (hp : p ∈ pool W H e) :
    Nat.gcd (p-2) (W^(n+1)) = W*e := by
  obtain ⟨_, _, _, t, _, _, hc, ht⟩ := pool_spec hw he hh hp
  rw [ht, Nat.gcd_mul_left_left_of_gcd_eq_one (hc.pow_right (n+1)).gcd_eq_one]
  exact Nat.gcd_eq_left (by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp he).1)

theorem pools_disjoint {W n H : ℕ} (hw : 3 ≤ W) (hh : H = cap W n) :
    Set.PairwiseDisjoint (↑(W^n).divisors : Set ℕ) (pool W H) := by
  intro e he f hf hne
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  have h1 := pool_gcd hw he hh hp
  have h2 := pool_gcd hw hf hh hq
  exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < W) (h1.symm.trans h2))

end FactorFlow

namespace FactorFlow

theorem size_dest {W n H m : ℕ}
    (hk : ∀ t : ℕ, ((W^t).divisors).card = (t+1)^m) (hh : 3 ≤ H) :
    2*H^2 + 1 + (dest W n H).card ≤ (3+3^m)*(n+1)^m*H^2 := by
  have hc : (dest W n H).card ≤ (3^m*(n+1)^m)*H^2 := by
    unfold dest
    refine (Finset.card_image₂_le _ _ _).trans ?_
    rw [hk, Nat.card_Icc, Nat.add_sub_cancel, ← mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hs : 2*H^2 + 1 ≤ 3*(n+1)^m*H^2 := by
    have hH : 0 < H^2 := by positivity
    have hn : 1 ≤ (n+1)^m := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 3*1*H^2 := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
  rw [add_mul, add_mul]
  exact Nat.add_le_add hs hc

theorem in_dest {W n H e f t u : ℕ} (hw : 3 ≤ W)
    (he : e ∈ (W^n).divisors) (hf : f ∈ (W^n).divisors)
    (ht : 1 ≤ t) (ht' : t ≤ H) (hu : 1 ≤ u) (hu' : u ≤ H) :
    (W*e*t)*(W*f*u) ∈ dest W n H := by
  have hdiv : W*e*(W*f) ∣ W^(2*(n+1)) := by
    rw [two_mul, pow_add, pow_succ']
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl W) (Nat.mem_divisors.mp he).1)
      (mul_dvd_mul (dvd_refl W) (Nat.mem_divisors.mp hf).1)
  refine Finset.mem_image₂.mpr ⟨W*e*(W*f), Nat.mem_divisors.mpr ⟨hdiv, ?_⟩,
    t*u, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · exact pow_ne_zero _ (by omega)
  · simpa only [one_mul] using Nat.mul_le_mul ht hu
  · rw [sq]
    exact Nat.mul_le_mul ht' hu'
  · ac_rfl

end FactorFlow

namespace FactorFlow

theorem other {W H M₀ : ℕ} (hr : Rich M₀) (hw : 3 ≤ W) (hh : 3 ≤ H) (hm : M₀ ≤ H) :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, Odd q ∧ q.Prime ∧ (H^2)^2 < q ∧ q ≤ 3*(H^2)^2) ∧
      (H^2)^2 ≤ (32 * (1 + Nat.log 2 (5*(H^2)^2)) * W) * Q.card := by
  let T := (H^2)^2
  have hT : H ≤ T := by
    change H ≤ (H^2)^2
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (H^2))
  refine ⟨ps (4*T) 1, ?_, ?_⟩
  · intro q hq
    obtain ⟨hq', hp, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hq'
    change Odd q ∧ q.Prime ∧ T < q ∧ q ≤ 3*T
    exact ⟨hp.odd_of_ne_two (by omega), hp, by omega, by omega⟩
  · have hl := hr (4*T) 1 (by omega) (by decide) (by simp; omega) (Nat.coprime_one_right _)
    have hlog : Nat.log 2 (4*T) ≤ Nat.log 2 (5*T) := Nat.log_mono_right (by omega)
    refine le_trans (show T ≤ 4*T by omega) (hl.trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog 1)) (by omega))

end FactorFlow

namespace FactorFlow

/-- Cancel the common multiplicative scale in the lower and upper counts. -/
theorem cancel {a b h p j z s r : ℕ} (hh : 0 < h) (hp : 0 < p)
    (ha : h*p ≤ j*a) (hb : (h^2)^2 ≤ j*b)
    (hg : a^2*b ≤ 2*s*(4*(h^2)^2+1)) (hs : s ≤ r*z*p*h^2) :
    p ≤ 10 * r * z * j^3 := by
  have ht : 4*(h^2)^2+1 ≤ 5*(h^2)^2 := by
    have : 0 < (h^2)^2 := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < h^6*p by positivity)
  calc
    h^6*p*p = (h*p)^2 * (h^2)^2 := by ring
    _ ≤ (j*a)^2 * (j*b) := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
    _ = j^3 * (a^2*b) := by ring
    _ ≤ j^3 * (2*s*(4*(h^2)^2+1)) := Nat.mul_le_mul_left _ hg
    _ ≤ j^3 * (2*(r*z*p*h^2)*(5*(h^2)^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) ht)
    _ = h^6*p*(10*r*z*j^3) := by ring

end FactorFlow

namespace FactorFlow

open Finset
open scoped Classical

theorem pool_lower {W n H m M₀ : ℕ} (hr : Rich M₀)
    (hw : 3 ≤ W) (ho : Odd W) (hh : H = cap W n) (hm : M₀ ≤ H)
    (hcard : ∀ t : ℕ, ((W^t).divisors).card = (t+1)^m) :
    H*(n+1)^m ≤ loss W H * (poolAll W n H).card := by
  have ht : H^2 ≤ 5*(H^2)^2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) (H^2)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hlog := Nat.log_mono_right (b := 2) ht
  unfold poolAll
  rw [card_biUnion (pools_disjoint hw hh), Finset.mul_sum]
  calc
    H*(n+1)^m = ∑ _e ∈ (W^n).divisors, H := by
      rw [sum_const, smul_eq_mul, hcard, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun e he => (one_pool hr hw ho hh hm he).trans ?_
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right W
        (Nat.mul_le_mul_left 32 (Nat.add_le_add_left hlog 1)))

theorem pool_members {W n H : ℕ} (hw : 3 ≤ W) (hh : H = cap W n) :
    (∀ a ∈ poolAll W n H, a.Prime ∧ 3 ≤ a ∧ a ≤ H^2) ∧
    (∀ a ∈ poolAll W n H, ∀ b ∈ poolAll W n H, (a-2)*(b-2) ∈ dest W n H) := by
  constructor
  · intro a ha
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp ha
    obtain ⟨pa,hl,hu,_⟩ := pool_spec hw he hh hp
    exact ⟨pa,hl,hu⟩
  · intro a ha b hb
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp ha
    obtain ⟨f,hf,hq⟩ := mem_biUnion.mp hb
    obtain ⟨_,_,_,t,ht,ht',_,hat⟩ := pool_spec hw he hh hp
    obtain ⟨_,_,_,u,hu,hu',_,hbu⟩ := pool_spec hw hf hh hq
    rw [hat, hbu]
    exact in_dest hw he hf ht ht' hu hu'

/-- The forced size of a vertex set exceeds the proposed expansion bound. -/
theorem violates {M₀ : ℕ} (hr : Rich M₀) :
    ¬ (by
  classical
  exact
    let shrink := fun m u : ℕ => 3 ≤ u ∧ ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ m = a*b ∧
      (u = a ∨ u = b ∨ u = a+b-1 ∨ u = (a-2)*(b-2))
    ∃ C K N₀ : ℕ, 0 < C ∧ 0 < K ∧ 6 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let V := (Finset.Icc 3 (N-3)).filter (fun x => Odd x)
    let edge := fun x y : ℕ => shrink x y ∨ shrink (N-x) (N-y)
    ∀ S : Finset ℕ, S ⊆ V → S.Nonempty → (∀ x ∈ S, ∃ y ∈ V, edge x y) →
    S.card ≤ C * (1 + Nat.log 2 N)^K * ((V \ S).filter (fun y => ∃ x ∈ S, edge x y)).card) := by
  rintro ⟨C,K,N₀,_,_,_,expand⟩
  obtain ⟨W,hw,ho,hcard⟩ := box (m := K+4) (by omega)
  obtain ⟨n,H,hh,hm,hlt⟩ := choose_scale C K (max M₀ N₀) W hw
  have ht := (cap_large hw hh).1
  have ht' : 0 < H := by omega
  have hm' : M₀ ≤ H := (le_max_left _ _).trans hm
  have ha := pool_lower hr hw ho hh hm' hcard
  obtain ⟨hA,hD⟩ := pool_members hw hh
  obtain ⟨Q,hQ,hb⟩ := other hr hw ht hm'
  have ha' : (poolAll W n H).Nonempty := by
    have : 0 < loss W H * (poolAll W n H).card := lt_of_lt_of_le (by positivity) ha
    exact card_pos.mp (Nat.pos_of_mul_pos_left this)
  have hb' : Q.Nonempty := by
    have : 0 < loss W H * Q.card := lt_of_lt_of_le (by positivity) hb
    exact card_pos.mp (Nat.pos_of_mul_pos_left this)
  have hsq : H ≤ H^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  obtain ⟨N,S,he,hl,hu,hV,hs,hout,hbdy,hg⟩ := graph hA hD hQ ha' hb' (ht.trans hsq)
  have hl' : N₀ ≤ N := (le_max_right _ _).trans <| hm.trans <| hsq.trans <|
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hl
  have hlog : 1 + Nat.log 2 N ≤ loss W H := by
    have h := Nat.log_mono_right (b := 2)
      (hu.trans (Nat.mul_le_mul_right ((H^2)^2) (by decide : 4 ≤ 5)))
    unfold loss
    exact (show 1 + Nat.log 2 N ≤ 32 * (1 + Nat.log 2 (5*(H^2)^2)) by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hS : S.card ≤ (C * (loss W H)^K) * (3+3^(K+4)) * (n+1)^(K+4) * H^2 := by
    refine (expand N hl' he S hV hs hout).trans ?_
    rw [mul_assoc (C * _), mul_assoc (C * _)]
    refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog K))
      (le_trans (card_le_card ?_) (hbdy.trans (size_dest hcard ht)))
    intro y hy
    exact mem_filter.mpr (mem_filter.mp hy)
  exact hlt.not_ge (cancel ht' (by positivity) ha hb hg hS)

end FactorFlow

theorem Conjectures.Cuts.Refute8c9aae03db1bc7121b4355a8 : ¬ (by
  classical
  exact
    let shrink := fun m u : ℕ => 3 ≤ u ∧ ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ m = a*b ∧
      (u = a ∨ u = b ∨ u = a+b-1 ∨ u = (a-2)*(b-2))
    ∃ C K N₀ : ℕ, 0 < C ∧ 0 < K ∧ 6 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    let V := (Finset.Icc 3 (N-3)).filter (fun x => Odd x)
    let edge := fun x y : ℕ => shrink x y ∨ shrink (N-x) (N-y)
    ∀ S : Finset ℕ, S ⊆ V → S.Nonempty → (∀ x ∈ S, ∃ y ∈ V, edge x y) →
    S.card ≤ C * (1 + Nat.log 2 N)^K * ((V \ S).filter (fun y => ∃ x ∈ S, edge x y)).card) := by
  obtain ⟨M₀, h⟩ := FactorFlow.abundant LFunction_eq_zero_re
  exact FactorFlow.violates h
