import Mathlib
import Conjectures.TriangleLogSaving.Ix6.Primes

-- Short secants, sparse integer labels, twisted Fourier analysis, and separation of modes.

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


/-! A graph of small integer values on rational points has many short secants.
The secants impose arithmetic progressions on its rows. -/

def det (x y : ℕ × ℕ) : ℤ := (x.1:ℤ)*y.2 - y.1*x.2

structure Codes (P J : ℕ) (s : Finset (ℕ × ℕ)) (k : ℕ × ℕ → ℤ) : Prop where
  pBand : ∀ x ∈ s, P ≤ x.1 ∧ x.1 ≤ 2*P
  qBand : ∀ x ∈ s, P ≤ x.2 ∧ x.2 ≤ 2*P
  ord : ∀ x ∈ s, x.1 < x.2
  primes : ∀ x ∈ s, x.1.Prime ∧ x.2.Prime
  size : ∀ x ∈ s, k x ≠ 0 ∧ |k x| < x.1
  mult : ∀ x ∈ s, (J:ℤ) ∣ k x
  slope : ∀ x ∈ s, ∀ y ∈ s, |(x.1:ℤ)*k y - y.1*k x| ≤ 2 * |det x y|

lemma prime_cross {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    ¬(p:ℤ) ∣ (q:ℤ) := by
  rw [Int.natCast_dvd_natCast]
  intro h'
  exact h.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h')

lemma det_ne {x y : ℕ × ℕ} (hxp : x.1.Prime) (hxq : x.2.Prime) (hx : x.1 < x.2)
    (hyp : y.1.Prime) (hn : x ≠ y) : det x y ≠ 0 := by
  unfold det
  intro hh
  have eq := sub_eq_zero.mp hh
  have hm : x.1 * y.2 = y.1 * x.2 := by exact_mod_cast eq
  have hd : x.1 ∣ y.1 * x.2 := hm ▸ (dvd_mul_right x.1 y.2)
  have he := (Nat.prime_dvd_prime_iff_eq hxp hyp).mp
    ((hxp.dvd_mul.mp hd).resolve_right (by
      rw [Nat.prime_dvd_prime_iff_eq hxp hxq]; exact hx.ne))
  rw [← he] at hm
  exact hn (Prod.ext he (Nat.eq_of_mul_eq_mul_left hxp.pos hm).symm)

structure Line (N p q : ℕ) (z A B D : ℤ) : Prop where
  d0 : D ≠ 0
  d : |D| ≤ (N:ℤ)
  b0 : B ≠ 0
  b : |B| ≤ 2 * |D|
  a : |A| ≤ 6 * (N:ℤ)
  eqn : D*z = A*p+B*q

def rich (s : Finset (ℕ × ℕ)) (N : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ y ∈ s, x ≠ y ∧ |det x y| ≤ (N:ℤ)

lemma make_line {P J N : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hs : Codes P J s k) (hNP : N < P) {x : ℕ × ℕ} (hx : x ∈ s) (hr : rich s N x) :
    ∃ A B D, Line N x.1 x.2 (k x) A B D := by
  obtain ⟨y, hy, hxy, hdet⟩ := hr
  let A := (y.2:ℤ) * k x - x.2 * k y
  let B := (x.1:ℤ) * k y - y.1 * k x
  let D := det x y
  have hp := (hs.primes x hx).1
  have hq := (hs.primes x hx).2
  have hD : D ≠ 0 :=
    det_ne hp hq (hs.ord x hx) (hs.primes y hy).1 hxy
  have hB : |B| ≤ 2 * |D| := hs.slope x hx y hy
  have he : D * k x = A * (x.1:ℤ) + B * x.2 := by
    unfold A B D det; ring
  have hxpos : 0 < (x.1:ℤ) := by exact_mod_cast hp.pos
  have hb : B ≠ 0 := by
    intro hh
    have hk : (x.1:ℤ) ∣ (y.1:ℤ)*k x := by
      unfold B at hh
      rw [← sub_eq_zero.mp hh]
      exact dvd_mul_right _ _
    have hdk : x.1 ∣ y.1 * (k x).natAbs := by
      simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr hk)
    rcases hp.dvd_mul.mp hdk with h | h
    · have hp' := (Nat.prime_dvd_prime_iff_eq hp (hs.primes y hy).1).mp h
      have hpx := (hs.pBand x hx).1
      have hcoords : x.2 ≠ y.2 := fun e => hxy (Prod.ext hp' e)
      have hden : (x.1:ℤ) ≤ (N:ℤ) := by
        have hx2 : 1 ≤ |(y.2:ℤ) - x.2| := by rw [← Int.natCast_natAbs]; omega
        have hx3 := mul_le_mul_of_nonneg_left hx2 hxpos.le
        rw [show det x y = (x.1:ℤ)*((y.2:ℤ)-x.2) by unfold det; rw [hp']; ring,
          abs_mul,abs_of_pos hxpos] at hdet
        linarith
      exact False.elim (by omega)
    · obtain ⟨hn, ha⟩ := hs.size x hx
      rw [← Int.natCast_natAbs] at ha
      have := Nat.le_of_dvd (by omega : 0 < (k x).natAbs) h
      omega
  refine ⟨A, B, D, hD, hdet, hb, hB, ?_, he⟩
  have hq' : (x.2:ℤ) ≤ 2 * x.1 := by
    have h₁ := (hs.qBand x hx).2
    have h₂ := (hs.pBand x hx).1
    omega
  have h₁ : |D| ≤ (N:ℤ) := hdet
  have h₂ := (hs.size x hx).2
  have h₃ : |B| ≤ 2 * (N:ℤ) := by omega
  apply le_of_mul_le_mul_right _ hxpos
  calc
    |A| * (x.1:ℤ) = |D*k x - B*x.2| := by
      rw [he, add_sub_cancel_right, abs_mul, abs_of_pos hxpos]
    _ ≤ |D*k x| + |B*x.2| := abs_sub _ _
    _ ≤ (N:ℤ)*x.1 + 2*(N:ℤ)*(2*x.1) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact add_le_add (mul_le_mul h₁ h₂.le (abs_nonneg _) (by positivity))
        (mul_le_mul h₃ hq' (by positivity) (by positivity))
    _ ≤ 6*(N:ℤ)*x.1 := by nlinarith [mul_nonneg (Int.natCast_nonneg N) hxpos.le]

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma lower_gap {P M N : ℕ} {x y : ℕ × ℕ}
    (hp : 0 < x.1) (hp' : 0 < y.1) (hx : x.1 ≤ 2*P) (hy : y.1 ≤ 2*P)
    (hm : 4*P^2 ≤ M*N) (hm' : 0 < M)
    (he : M*x.2 / x.1 = M*y.2 / y.1) :
    (x.1:ℤ)*y.2 - y.1*x.2 ≤ (N:ℤ) := by
  let u := M*x.2/x.1
  have ha : u*x.1 ≤ M*x.2 := Nat.div_mul_le_self _ _
  have hb : M*y.2 < (u+1)*y.1 := (Nat.div_lt_iff_lt_mul hp').mp (by unfold u; omega)
  have hc := Nat.mul_le_mul_right y.1 ha
  have hd := Nat.mul_lt_mul_of_pos_right hb hp
  have hf := Nat.mul_le_mul hx hy
  have hh : M * (x.1*y.2) ≤ M * (N + y.1*x.2) := by
    linarith only [hc,hd,hf,hm]
  have hv := Nat.le_of_mul_le_mul_left hh hm'
  rw [sub_le_iff_le_add]
  exact_mod_cast hv

lemma sparse_card {P J N M : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hs : Codes P J s k) (hm : 4*P^2 ≤ M*N) (hm' : 0 < M) :
    (s.filter (fun x => ¬ rich s N x)).card ≤ 2*M+1 := by
  rw [← card_range (2*M+1)]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => M*x.2 / x.1)
  · intro x hx
    have h := (mem_filter.mp hx).1
    simp only [mem_coe, mem_range]
    apply (Nat.div_lt_iff_lt_mul (hs.primes x h).1.pos).mpr
    have hp := (hs.pBand x h).1
    have hq := (hs.qBand x h).2
    have he := Nat.mul_le_mul_left M (show x.2 ≤ 2*x.1 by omega)
    linarith [(hs.primes x h).1.pos]
  · intro x hx y hy he
    obtain ⟨h,hx'⟩ := mem_filter.mp hx
    obtain ⟨h',-⟩ := mem_filter.mp hy
    by_contra hh
    refine hx' ⟨y,h',hh,abs_le.mpr ⟨?_,?_⟩⟩
    · have a := lower_gap (x := y) (y := x) (hs.primes y h').1.pos (hs.primes x h).1.pos
        (hs.pBand y h').2 (hs.pBand x h).2 hm hm' he.symm
      unfold det
      linarith
    · exact lower_gap (hs.primes x h).1.pos (hs.primes y h').1.pos
        (hs.pBand x h).2 (hs.pBand y h').2 hm hm' he

lemma diameter_card (s : Finset ℕ) (D : ℕ)
    (h : ∀ x ∈ s, ∀ y ∈ s, (x:ℤ)-y ≤ (D:ℤ)) :
    s.card ≤ D+1 := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  have hsub : s ⊆ Icc (s.min' hs) (s.min' hs+D) := by
    intro x hx
    refine mem_Icc.mpr ⟨min'_le _ _ hx, ?_⟩
    have hh := h x hx _ (min'_mem _ hs)
    omega
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

lemma cover_card {α β : Type} [DecidableEq α] {s : Finset α} {t : Finset β}
    (f : β → Finset α) (D : ℕ)
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hb : ∀ i ∈ t, (f i).card ≤ D) :
    s.card ≤ t.card * D := by
  have hsub : s ⊆ t.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum hb).trans (by simp)

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


def singular (p q N W : ℕ) : Prop :=
  ∃ a b : ℤ, |a| ≤ 20*(N:ℤ)^2 ∧ |b| ≤ 20*(N:ℤ)^2 ∧ b ≠ 0 ∧
    |a*p+b*q| ≤ 4*(N:ℤ)^2*W

lemma line_stable {N p q r W : ℕ} {z w A B D a b d : ℤ}
    (h : Line N p q z A B D) (h' : Line N p r w a b d)
    (hN : 20*N^2*W < p)
    (hw : |(r:ℤ)-q| ≤ (W:ℤ)) (ht : |w-z| ≤ 2*W)
    (hreg : ¬ singular p q N W) :
    D*(w-z) = B*((r:ℤ)-q) := by
  have hm : d * (D*(w-z) - B*((r:ℤ)-q)) =
      (D*a-d*A)*p+(D*b-d*B)*r := by
    linear_combination D*h'.eqn - d*h.eqn
  have hm' : D * (d*(z-w) - b*((q:ℤ)-r)) =
      (d*A-D*a)*p+(d*B-D*b)*q := by
    linear_combination d*h.eqn - D*h'.eqn
  have da := h.d
  have db := h'.d
  have hu : |D * (d*(z-w)-b*((q:ℤ)-r))| ≤ 4*(N:ℤ)^2*W := by
    rw [abs_mul]
    have hbb : |b| ≤ 2 * (N:ℤ) := h'.b.trans (by omega)
    have ht' : |z-w| ≤ 2*(W:ℤ) := by rwa [abs_sub_comm]
    have hw' : |(q:ℤ)-r| ≤ W := by rwa [abs_sub_comm]
    refine le_trans (b := (N:ℤ)*((N:ℤ)*(2*W)+2*(N:ℤ)*W))
      (mul_le_mul da ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)) ?_
    · rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul db ht' (abs_nonneg _) (by positivity))
        (mul_le_mul hbb hw' (abs_nonneg _) (by positivity))
    · exact le_of_eq (by ring)
  rw [hm'] at hu
  have hβ : d*B-D*b = 0 := by
    by_contra hh
    refine hreg ⟨d*A-D*a,d*B-D*b,?_,?_,hh,hu⟩
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine (add_le_add (mul_le_mul db h.a (abs_nonneg _) (by positivity))
        (mul_le_mul da h'.a (abs_nonneg _) (by positivity))).trans ?_
      nlinarith [sq_nonneg (N:ℤ)]
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul]
      have hbb := h.b.trans (mul_le_mul_of_nonneg_left da (by decide))
      have hbb' := h'.b.trans (mul_le_mul_of_nonneg_left db (by decide))
      refine (add_le_add (mul_le_mul db hbb (abs_nonneg _) (by positivity))
        (mul_le_mul da hbb' (abs_nonneg _) (by positivity))).trans ?_
      nlinarith [sq_nonneg (N:ℤ)]
  have hα : d*A-D*a = 0 := by
    rw [hβ, zero_mul, add_zero, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hu
    by_contra hne
    have hx : (20:ℤ)*(N:ℤ)^2*W < p := by exact_mod_cast hN
    have hv := mul_le_mul_of_nonneg_right
      (show 1 ≤ |d*A-D*a| by rw [← Int.natCast_natAbs]; omega) (Int.natCast_nonneg p)
    have hw0 : 0 ≤ (N:ℤ)^2*W := by positivity
    linarith
  rw [sub_eq_zero.mpr (sub_eq_zero.mp hα).symm, sub_eq_zero.mpr (sub_eq_zero.mp hβ).symm, zero_mul, zero_mul, add_zero] at hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h'.d0)

def step (J : ℕ) (B D : ℤ) : ℕ :=
  let n := D.natAbs * J
  n / Nat.gcd n B.natAbs

lemma step_lb {N p q J : ℕ} {z A B D : ℤ} (h : Line N p q z A B D) :
    J ≤ 2 * step J B D := by
  have hd : 0 < D.natAbs := Int.natAbs_pos.mpr h.d0
  have hb : B.natAbs ≤ 2*D.natAbs := by
    have h₁ := h.b; simp only [← Int.natCast_natAbs] at h₁; omega
  have hg := (Nat.gcd_le_right (D.natAbs*J) (Int.natAbs_pos.mpr h.b0)).trans hb
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    D.natAbs*J = Nat.gcd (D.natAbs*J) B.natAbs * step J B D :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    _ ≤ 2*D.natAbs * step J B D := Nat.mul_le_mul_right _ hg
    _ = D.natAbs * (2 * step J B D) := by ring

lemma step_class {q r J : ℕ} {z w B D : ℤ} (hb : B ≠ 0)
    (hj : (J:ℤ) ∣ z) (hl : (J:ℤ) ∣ w) (he : D*(w-z) = B*((r:ℤ)-q)) :
    Nat.ModEq (step J B D) q r := by
  have hv : D*(J:ℤ) ∣ B*((r:ℤ)-q) := by
    rw [← he]
    exact mul_dvd_mul_left _ (dvd_sub hl hj)
  have hv' := Int.natAbs_dvd_natAbs.mpr hv
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hv'
  let n := D.natAbs * J
  let g := Nat.gcd n B.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hr : g * (n/g) ∣ g * (B.natAbs/g * ((r:ℤ)-q).natAbs) := by
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right n B.natAbs),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left n B.natAbs)]
    exact hv'
  have h := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left hg hr)
  rw [Nat.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact h

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma singular_count (p N W : ℕ) (s : Finset ℕ) :
    (s.filter (fun q => singular p q N W)).card ≤
      (40*N^2+1)^2 * (8*N^2*W+1) := by
  let box : Finset ℤ := Icc (-(20*(N:ℤ)^2)) (20*(N:ℤ)^2)
  let f : ℤ × ℤ → Finset ℕ :=
    fun u => s.filter (fun q => u.2 ≠ 0 ∧ |u.1*p+u.2*q| ≤ 4*(N:ℤ)^2*W)
  have ht : (box ×ˢ box).card = (40*N^2+1)^2 := by
    have hbox : box.card = 40*N^2+1 := by
      rw [show box = Icc (-(20*(N:ℤ)^2)) (20*(N:ℤ)^2) from rfl, Int.card_Icc]
      have h : 20*(N:ℤ)^2+1- -(20*(N:ℤ)^2) = ((40*N^2+1:ℕ):ℤ) := by push_cast; ring
      rw [h, Int.toNat_natCast]
    rw [card_product,hbox,sq (40*N^2+1)]
  rw [← ht]
  refine cover_card f _ ?_ ?_
  · intro q hq
    obtain ⟨hq,a,b,ha,hb,hb0,he⟩ := mem_filter.mp hq
    exact ⟨(a,b), mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp ha),mem_Icc.mpr (abs_le.mp hb)⟩,
      mem_filter.mpr ⟨hq,hb0,he⟩⟩
  · intro u _
    refine diameter_card _ _ ?_
    intro x hx y hy
    obtain ⟨_,hb,hx⟩ := mem_filter.mp hx
    obtain ⟨_,_,hy⟩ := mem_filter.mp hy
    have hb' : 1 ≤ |u.2| := by rw [← Int.natCast_natAbs]; omega
    have ht := mul_le_mul_of_nonneg_right hb' (abs_nonneg ((x:ℤ)-y))
    rw [← abs_mul,show u.2*((x:ℤ)-y) = u.1*p+u.2*x-(u.1*p+u.2*y) by ring] at ht
    have he := ht.trans (abs_sub _ _)
    push_cast
    linarith only [he,hx,hy,le_abs_self ((x:ℤ)-y)]

lemma row_class {P J N W p : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hs : Codes P J s k) (hn : N < P) (hw : 20*N^2*W < P)
    (U : Finset ℕ) (hu : U.Nonempty)
    (hreg : ∀ q ∈ U, (p,q) ∈ s ∧ rich s N (p,q) ∧ ¬ singular p q N W)
    (hl : ∀ q ∈ U, ∀ r ∈ U, |(r:ℤ)-q| ≤ W) :
    ∃ m a : ℕ, J ≤ 2*m ∧ ∀ q ∈ U, Nat.ModEq m q a := by
  obtain ⟨q,hq⟩ := hu
  obtain ⟨hx,hr,hrg⟩ := hreg q hq
  obtain ⟨A,B,D,hd⟩ := make_line hs hn hx hr
  refine ⟨step J B D,q,step_lb hd,fun r hr' => ?_⟩
  obtain ⟨hy,hy',_⟩ := hreg r hr'
  obtain ⟨a,b,d,hd'⟩ := make_line hs hn hy hy'
  have hp : 0 < (p:ℤ) := by exact_mod_cast (hs.primes _ hx).1.pos
  have H := hl q hq r hr'
  have he := hs.slope _ hx _ hy
  change |(p:ℤ)*k (p,r)-p*k (p,q)| ≤ 2*|(p:ℤ)*r-p*q| at he
  rw [← mul_sub,← mul_sub,abs_mul,abs_mul, abs_of_pos hp, mul_left_comm] at he
  have hg := le_of_mul_le_mul_left he hp
  exact (step_class hd.b0 (hs.mult _ hx) (hs.mult _ hy)
    (line_stable hd hd' (hw.trans_le (hs.pBand _ hx).1) H
      (hg.trans (mul_le_mul_of_nonneg_left H (by decide))) hrg)).symm

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


def APcap (C : ℝ) (P : ℕ) : Prop :=
  ∀ m a A B : ℕ, 1 ≤ m → P ≤ A → A ≤ B → B ≤ 2*P →
    (((Icc A B).filter (fun q => q.Prime ∧ Nat.ModEq m q a)).card : ℝ) ≤
      C * ((B:ℝ)-A+1) / (Real.sqrt m * Real.log P) + Real.sqrt P

lemma real_cover {α β : Type} [DecidableEq α] {s : Finset α} {t : Finset β}
    (f : β → Finset α) (D : ℝ)
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hb : ∀ i ∈ t, ((f i).card:ℝ) ≤ D) :
    (s.card:ℝ) ≤ t.card * D := by
  have hsub : s ⊆ t.biUnion f := fun x hx => mem_biUnion.mpr (h x hx)
  have h' : s.card ≤ ∑ i ∈ t, (f i).card := (card_le_card hsub).trans card_biUnion_le
  have h'' : (s.card:ℝ) ≤ ∑ i ∈ t, ((f i).card:ℝ) := by exact_mod_cast h'
  exact h''.trans ((sum_le_sum hb).trans (by simp))

lemma box_cap {C η : ℝ} {P J N W p : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hc : APcap C P) (hη : 0 < η) (hp : 1 < P)
    (hj : ∀ m : ℕ, J ≤ 2*m → 1 ≤ m ∧ C / Real.sqrt m ≤ η)
    (hs : Codes P J s k) (hn : N < P) (hw : 20*N^2*W < P)
    (U : Finset ℕ) (hreg : ∀ q ∈ U, (p,q) ∈ s ∧ rich s N (p,q) ∧ ¬ singular p q N W)
    (hl : ∀ q ∈ U, ∀ r ∈ U, |(r:ℤ)-q| ≤ W) :
    (U.card:ℝ) ≤ η * (W+1) / Real.log P + Real.sqrt P := by
  have hlog : 0 < Real.log P := Real.log_pos (by exact_mod_cast hp)
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,card_empty, Nat.cast_zero]; positivity
  obtain ⟨m,a,hm,ha⟩ := row_class hs hn hw U h hreg hl
  obtain ⟨hm',hc'⟩ := hj m hm
  let A := U.min' h
  let B := U.max' h
  have hA := min'_mem U h
  have hB := max'_mem U h
  have hAB : A ≤ B := min'_le _ _ hB
  have hb := hl A hA B hB
  have hb' : (B:ℝ)-A+1 ≤ W+1 := by
    have ht : B ≤ W+A := by have := (abs_le.mp hb).2; omega
    have : (B:ℝ) ≤ (W:ℝ)+A := by exact_mod_cast ht
    linarith
  have hsub : U ⊆ (Icc A B).filter (fun q => q.Prime ∧ Nat.ModEq m q a) := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hq,le_max' _ _ hq⟩,
      (hs.primes _ (hreg _ hq).1).2,ha q hq⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ((hc m a A B hm'
    (hs.qBand _ (hreg _ hA).1).1 hAB (hs.qBand _ (hreg _ hB).1).2).trans ?_)
  apply add_le_add_left
  rw [← div_div, mul_div_right_comm]
  have he : (A:ℝ) ≤ B := by exact_mod_cast hAB
  exact div_le_div_of_nonneg_right (mul_le_mul hc' hb' (by linarith) hη.le) hlog.le

def Loss (P N W : ℕ) (η : ℝ) : ℝ :=
  (40*(N:ℝ)^2+1)^2*(8*(N:ℝ)^2*W+1) +
  (2*(N:ℝ)^10+1)*(η*(W+1) / Real.log P + Real.sqrt P)

lemma row_cap {C η : ℝ} {P J N W p : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hc : APcap C P) (hη : 0 < η) (hp : 1 < P)
    (hj : ∀ m : ℕ, J ≤ 2*m → 1 ≤ m ∧ C / Real.sqrt m ≤ η)
    (hs : Codes P J s k) (hn : N < P) (hw : 20*N^2*W < P)
    (hl : P ≤ N^10*W)
    (U : Finset ℕ) (hu : ∀ q ∈ U, (p,q) ∈ s ∧ rich s N (p,q)) :
    (U.card:ℝ) ≤ Loss P N W η := by
  let f := fun q => singular p q N W
  let r := U.filter (fun q => ¬f q)
  have hr : ∀ q ∈ r, (p,q) ∈ s ∧ rich s N (p,q) ∧ ¬ singular p q N W := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    exact ⟨(hu q h).1,(hu q h).2,h'⟩
  let t := range (2*N^10+1)
  let u := fun i => r.filter (fun q => q/W = i)
  have hW : 0 < W := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hl; omega)
  have hi : (r.card:ℝ) ≤ t.card * (η*(W+1)/Real.log P+Real.sqrt P) := by
    refine real_cover u _ ?_ ?_
    · intro q hq
      refine ⟨q/W,mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr ?_),mem_filter.mpr ⟨hq,rfl⟩⟩
      have hx : q ≤ 2*P := (hs.qBand _ (hr q hq).1).2
      linarith
    · intro i _
      refine box_cap hc hη hp hj hs hn hw (u i) (fun q hq => hr q (mem_filter.mp hq).1) ?_
      intro q hq a ha
      have hq' := Nat.div_add_mod q W
      have ha' := Nat.div_add_mod a W
      rw [(mem_filter.mp hq).2] at hq'
      rw [(mem_filter.mp ha).2] at ha'
      exact abs_le.mpr (by have := Nat.mod_lt q hW; have := Nat.mod_lt a hW; omega)
  have ha : (U.filter f).card + r.card = U.card := card_filter_add_card_filter_not f
  have hg := singular_count p N W U
  unfold Loss
  rw [← ha,Nat.cast_add]
  apply add_le_add
  · exact_mod_cast hg
  · simpa [t] using hi

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma slow (ε : ℝ) (hε : 0 < ε) : ∀ᶠ P : ℕ in atTop,
    ∃ N : ℕ, 50 ≤ N ∧ N^40 ≤ P ∧ Real.log P ^ 2 ≤ ε * N := by
  have h₁ := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/40)).bound
    (show 0 < ε/2 by positivity)
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40)).eventually_ge_atTop 50
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₁,
    tendsto_natCast_atTop_atTop.eventually h₂, eventually_gt_atTop 1] with P h k hp
  let x := (P:ℝ)^(1/40:ℝ)
  have hx : 50 ≤ x := k
  have hx' : x^40 = (P:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hfl : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by positivity)
  refine ⟨⌊x⌋₊, Nat.le_floor (by norm_num; exact hx), ?_, ?_⟩
  · have hxt := (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 40).trans hx'.le
    exact_mod_cast hxt
  · change ‖Real.log P ^ (2:ℝ)‖ ≤ ε / 2 * ‖x‖ at h
    rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by linarith : 0 < x)] at h
    have hmid : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
    nlinarith [mul_le_mul_of_nonneg_left hmid hε.le]

lemma loss_est {P N W : ℕ} {η : ℝ} (hP : 1 < P) (hη : 0 < η) (hN : 1 ≤ N)
    (hW : 1 ≤ W) (h₁ : N^10 * W ≤ 2*P) (h₂ : N^40 ≤ P) :
    Loss P N W η ≤ 40000*(P:ℝ)/N + 12*η*(P:ℝ)/Real.log P := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast hW
  have hp : 0 < (P:ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hlog : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP)
  have h₃ : (N:ℝ)^10*W ≤ 2*P := by exact_mod_cast h₁
  have h₄ : (N:ℝ)^40 ≤ P := by exact_mod_cast h₂
  have hn2 : 1 ≤ (N:ℝ)^2 := one_le_pow₀ hn
  have hn10 : 1 ≤ (N:ℝ)^10 := one_le_pow₀ hn
  have hnw : 1 ≤ (N:ℝ)^2*W := one_le_mul_of_one_le_of_one_le hn2 hw
  have a : (40*(N:ℝ)^2+1)^2*(8*(N:ℝ)^2*W+1) ≤ 31000*(P:ℝ)/N := by
    have h₅ := pow_le_pow_right₀ hn (by decide : 7 ≤ 10)
    calc
      _ ≤ (41*(N:ℝ)^2)^2*(9*(N:ℝ)^2*W) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (by linarith) (by positivity) (by positivity)
      _ ≤ 31000*(P:ℝ)/N := by
        rw [le_div_iff₀ hn0]
        linarith only [h₃,mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg W),hp]
  have b : (2*(N:ℝ)^10+1)*Real.sqrt P ≤ 3*(P:ℝ)/N := by
    have hn11 : (N:ℝ)^11 ≤ Real.sqrt P := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hn (by decide : 11*2 ≤ 40)).trans h₄
    rw [le_div_iff₀ hn0]
    have ht := mul_le_mul_of_nonneg_right
      (show 2*(N:ℝ)^10+1 ≤ 3*(N:ℝ)^10 by linarith) (by positivity : 0 ≤ Real.sqrt P * N)
    linarith only [ht,mul_le_mul_of_nonneg_right hn11 (Real.sqrt_nonneg P),
      Real.mul_self_sqrt hp.le]
  have c : (2*(N:ℝ)^10+1)*(η*(W+1)/Real.log P) ≤ 12*η*P/Real.log P := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hlog.le
    have ht := mul_le_mul (show 2*(N:ℝ)^10+1 ≤ 3*(N:ℝ)^10 by linarith)
      (show (W:ℝ)+1 ≤ 2*W by linarith) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht hη.le, mul_le_mul_of_nonneg_left h₃ hη.le]
  unfold Loss
  rw [mul_add (2*(N:ℝ)^10+1)]
  have h0 : 0 ≤ (P:ℝ)/N := by positivity
  simp only [div_eq_mul_inv] at a b c h0 ⊢
  linarith only [a,b,c,h0]

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


lemma row_sum {C η : ℝ} {P J N W : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hc : APcap C P) (hη : 0 < η) (hp : 1 < P)
    (hj : ∀ m : ℕ, J ≤ 2*m → 1 ≤ m ∧ C / Real.sqrt m ≤ η)
    (hs : Codes P J s k) (hn : N < P) (hw : 20*N^2*W < P)
    (hl : P ≤ N^10*W)
    {A B : Finset ℕ} (hu : s ⊆ A ×ˢ B) :
    ((s.filter (rich s N)).card:ℝ) ≤ A.card * Loss P N W η := by
  let U := fun p => B.filter fun q => (p,q) ∈ s ∧ rich s N (p,q)
  let f := fun p => (U p).image (fun q => (p,q))
  refine real_cover f _ ?_ ?_
  · rintro ⟨p,q⟩ h
    obtain ⟨hm,hr⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp (hu hm)
    exact ⟨p,ha,mem_image.mpr ⟨q,mem_filter.mpr ⟨hb,hm,hr⟩,rfl⟩⟩
  · intro p _
    have he : (f p).card ≤ (U p).card := card_image_le
    exact (Nat.cast_le.mpr he).trans (row_cap hc hη hp hj hs hn hw hl (U p)
      (fun q hq => (mem_filter.mp hq).2))

set_option maxHeartbeats 600000 in
lemma total_count {C η : ℝ} {P J N : ℕ} {s : Finset (ℕ × ℕ)} {k : ℕ × ℕ → ℤ}
    (hc : APcap C P) (hη : 0 < η) (hp : 1 < P)
    (hj : ∀ m : ℕ, J ≤ 2*m → 1 ≤ m ∧ C / Real.sqrt m ≤ η)
    (hs : Codes P J s k) (hn : 50 ≤ N) (hn' : N^40 ≤ P)
    {A B : Finset ℕ} (hu : s ⊆ A ×ˢ B) :
    (s.card:ℝ) ≤ 12*(P:ℝ)^2/N + A.card*(40000*(P:ℝ)/N + 12*η*P/Real.log P) := by
  have hn0 : 1 ≤ N := by omega
  have hn1 : N < P := (show N < N^40 from by
    simpa using Nat.pow_lt_pow_right (by omega : 1 < N) (by decide : 1 < 40)).trans_le hn'
  have hn10 := (Nat.pow_le_pow_right hn0 (by decide : 10 ≤ 40)).trans hn'
  let W := P/N^10+1
  have hw : 1 ≤ W := Nat.succ_pos _
  have hq : N^10*W ≤ 2*P := by
    unfold W
    rw [mul_add,mul_one]
    have h := Nat.mul_div_le P (N^10)
    omega
  have hl : P ≤ N^10*W := by
    unfold W
    rw [mul_add,mul_one]
    have h := Nat.div_add_mod P (N^10)
    have ht := Nat.mod_lt P (by positivity : 0 < N^10)
    omega
  have hw' : 20*N^2*W < P := by
    have ha : 40 < N^8 := by
      have := Nat.pow_le_pow_left hn 8; norm_num at this; omega
    have hh := Nat.mul_lt_mul_of_pos_right ha (by positivity : 0 < N^2*W)
    linarith only [hh,hq]
  have hr := (row_sum hc hη hp hj hs hn1 hw' hl hu).trans
    (mul_le_mul_of_nonneg_left (loss_est hp hη hn0 hw hq hn') (Nat.cast_nonneg _))
  let M := 4*P^2/N+1
  have hm : 4*P^2 ≤ M*N := by
    have := Nat.div_add_mod (4*P^2) N
    have := Nat.mod_lt (4*P^2) (by omega : 0 < N)
    unfold M
    rw [add_mul,one_mul,mul_comm (4*P^2/N)]
    omega
  have hc₁ := sparse_card hs hm (Nat.succ_pos _)
  have htm : (2*M+1)*N ≤ 12*P^2 := by
    have hg : N ≤ P^2 := by nlinarith
    unfold M
    linarith only [hg,Nat.div_mul_le_self (4*P^2) N]
  have hc₂ : ((2*M+1:ℕ):ℝ) ≤ 12*(P:ℝ)^2/N := by
    rw [le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact_mod_cast htm
  rw [← card_filter_add_card_filter_not (s := s) (rich s N), Nat.cast_add,add_comm]
  exact add_le_add ((Nat.cast_le.mpr hc₁).trans hc₂) hr

lemma relative_count {P N a b δ η : ℝ}
    (hp : 0 < P) (hn : 0 < N) (hl : 1 ≤ Real.log P)
    (he : 0 < η) (_hd : 0 < δ) (hd' : 1000000000000*η ≤ δ)
    (hN : Real.log P^2 ≤ η*N)
    (ha : P/(10000*Real.log P) ≤ a) (hb : P/(10000*Real.log P) ≤ b) :
    12*P^2/N + a*(40000*P/N + 12*η*P/Real.log P) ≤ δ*(a*b) := by
  have hp' : 0 < Real.log P := by linarith
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ : P ≤ a*(10000*Real.log P) := (div_le_iff₀ (by positivity)).mp ha
  have h₂ : P ≤ b*(10000*Real.log P) := (div_le_iff₀ (by positivity)).mp hb
  have hb₁ : 12*P^2/N ≤ 1200000000*η*(a*b) := by
    rw [div_le_iff₀ hn,sq]
    have h₃ := mul_le_mul h₁ h₂ hp.le (by positivity)
    linarith only [h₃, mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ a*b)]
  have hb₂ : 40000*P/N ≤ 400000000*η*b := by
    rw [div_le_iff₀ hn]
    have h₃ : Real.log P ≤ η*N := by nlinarith
    linarith only [h₂, mul_le_mul_of_nonneg_left h₃ hb'.le]
  have hb₃ : 12*η*P/Real.log P ≤ 120000*η*b := by
    rw [div_le_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_left h₂ he.le]
  linarith only [hb₁,mul_le_mul_of_nonneg_left (add_le_add hb₂ hb₃) ha'.le,
    mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ a*b),
    show 0 < η*a*b by positivity]

end Scan.Grid
end

noncomputable section
namespace Scan.Grid
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


theorem rare_codes (δ : ℝ) (hd : 0 < δ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ᶠ P : ℕ in atTop,
      ∀ (A B : Finset ℕ), (P:ℝ)/(10000*Real.log P) ≤ A.card →
        (P:ℝ)/(10000*Real.log P) ≤ B.card →
      ∀ (s : Finset (ℕ × ℕ)) (k : ℕ × ℕ → ℤ),
        s ⊆ A ×ˢ B → Codes P J s k →
        (s.card:ℝ) ≤ δ * ((A.card:ℝ)*B.card) := by
  obtain ⟨C,hC,hc⟩ := ix_ap
  let η := δ / 1000000000000
  have he : 0 < η := by unfold η; positivity
  obtain ⟨m₀,hm⟩ := exists_nat_gt ((C/η)^2)
  refine ⟨2*m₀+1, fun J hJ => ?_⟩
  have hh : ∀ m : ℕ, J ≤ 2*m → 1 ≤ m ∧ C / Real.sqrt m ≤ η := by
    intro m h
    have hmp : 1 ≤ m := by omega
    have hlt : (m₀:ℝ) ≤ m := by exact_mod_cast (show m₀ ≤ m by omega)
    have hs := Real.le_sqrt_of_sq_le (hm.le.trans hlt)
    exact ⟨hmp,(div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm]; exact (div_le_iff₀ he).mp hs)⟩
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hc, slow η he, eventually_gt_atTop 1,hlog] with P hcap hN hP hl
  obtain ⟨N,h1,h2,h3⟩ := hN
  have hcap' : APcap C P := by
    unfold APcap
    simpa only [Real.sqrt_eq_rpow] using hcap
  intro A B hA hB s k hu hs
  have ht := total_count hcap' he hP hh hs h1 h2 hu
  exact ht.trans (relative_count (by positivity) (by positivity) hl he hd
    (by unfold η; linarith) h3 hA hB)

end Scan.Grid
end

noncomputable section
namespace Scan
open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate


def charI (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

def Apart (γ : ℝ) (N : ℕ) (Q : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ T : ℝ, 100 ≤ T → T ≤ γ*N →
    γ*(Q.card:ℝ) ≤ ∑ q ∈ Q, ‖charI (T * r q / N) - 1‖^2

def ShiftError (u : ℕ → ℂ) (M h : ℕ) (z : ℂ) : ℝ :=
  ∑ j ∈ Icc 0 (M-h), ‖u (j+h) - z*u j‖^2

def GridRecovery : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ C : ℝ, 1 ≤ C ∧
  ∀ᶠ R : ℕ in atTop, ∀ (N M : ℕ) (Q : Finset ℕ) (r : ℕ → ℕ) (z u : ℕ → ℂ),
    10000*R^2 ≤ N → N ≤ 6*M → 3*M ≤ N → Q.Nonempty →
    (∀ j ≤ M, ‖u j‖ = 1) →
    (∀ j < M, ‖u (j+1) - u j‖ ≤ 1/(R:ℝ)) →
    (∀ q ∈ Q, N ≤ 250*r q ∧ 40*r q ≤ N ∧ ‖z q‖ = 1 ∧
      ShiftError u M (r q) (z q) ≤ 100*(N:ℝ)/(R:ℝ)^2) →
    Apart γ N Q r →
    ∃ θ b : ℝ, |θ| ≤ 4/(R:ℝ) ∧
      (∑ j ∈ Icc 0 M, ‖u j - charI (b+θ*j)‖^2) ≤ C*N/(R:ℝ)^2

end Scan
end

noncomputable section
namespace Scan.Dft
open Finset
open scoped Real ComplexConjugate

lemma char_norm (x : ℝ) : ‖charI x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

lemma char_add (x y : ℝ) : charI (x+y) = charI x * charI y := by
  simp only [charI, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma char_pow (x : ℝ) (k : ℕ) : charI x ^ k = charI (x*k) := by
  rw [charI, charI, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma arg_identity (z : ℂ) : (‖z‖:ℂ) * charI (Complex.arg z) = z := by
  rw [charI,mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

lemma char_arg {z : ℂ} (hz : ‖z‖ = 1) : charI (Complex.arg z) = z := by
  simpa only [hz,Complex.ofReal_one,one_mul] using arg_identity z

lemma arg_bound {z : ℂ} (hz : ‖z‖ = 1) :
    |Complex.arg z| ≤ 2 * ‖z-1‖ := by
  have hb : |Complex.arg z/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Complex.abs_arg_le_pi z]
  have h := Real.mul_abs_le_abs_sin hb
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have hs : ‖z-1‖ = 2 * |Real.sin (Complex.arg z / 2)| := by
    calc
      _ = ‖charI (Complex.arg z) - 1‖ := by rw [char_arg hz]
      _ = _ := by
        rw [charI,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hs]
  have hπ : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  linarith only [h,mul_le_mul_of_nonneg_right hπ (show 0 ≤ |Complex.arg z|/2 by positivity)]

lemma prod_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

lemma one_diff {x y : ℂ} (hy : ‖y‖ = 1) : ‖x * conj y - 1‖ = ‖x-y‖ := by
  rw [show x * conj y - 1 = (x-y)*conj y by rw [sub_mul,prod_conj hy],
    norm_mul,Complex.norm_conj,hy,mul_one]

lemma diff_bound (x y z : ℂ) :
    ‖x-y‖^2 ≤ 2 * (‖x-z‖^2 + ‖y-z‖^2) := by
  have h : ‖x-y‖ ≤ ‖x-z‖ + ‖y-z‖ := by
    simpa only [dist_eq_norm, norm_sub_rev z y] using dist_triangle x z y
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x-z‖-‖y-z‖)]

lemma diff_sq (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x * conj y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def root (m : ℕ) : ℂ := charI (2*π/m)
def mode (m : ℕ) (z : ℂ) (i : ℕ) : ℂ :=
  charI (Complex.arg z / m) * root m ^ i

lemma root_prim {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) m := by
  rw [root,charI,show Complex.I * ((2*π/m:ℝ):ℂ) =
    2*(π:ℂ)*Complex.I/m by push_cast; ring]
  exact Complex.isPrimitiveRoot_exp m hm.ne'

lemma root_norm (m : ℕ) : ‖root m‖ = 1 := char_norm _

lemma mode_norm (m : ℕ) (z : ℂ) (i : ℕ) : ‖mode m z i‖ = 1 := by
  rw [mode,norm_mul,char_norm,norm_pow,root_norm,one_pow,mul_one]

lemma mode_period {m : ℕ} {z : ℂ} (hm : 0 < m) (hz : ‖z‖ = 1) (i : ℕ) :
    mode m z i ^ m = z := by
  rw [mode,mul_pow,char_pow,div_mul_cancel₀ _ (by positivity),
    char_arg hz, ← pow_mul,mul_comm i m,pow_mul,(root_prim hm).pow_eq_one,
    one_pow,mul_one]

lemma mode_inj {m : ℕ} (hm : 0 < m) (z : ℂ) :
    Set.InjOn (mode m z) (↑(range m) : Set ℕ) := by
  intro i hi j hj he
  apply (root_prim hm).pow_inj (mem_range.mp hi) (mem_range.mp hj)
  have hn : charI (Complex.arg z / m) ≠ 0 :=
    norm_pos_iff.mp (by rw [char_norm]; norm_num)
  exact mul_left_cancel₀ hn he

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset
open scoped ComplexConjugate

variable {m j k : ℕ}

private lemma roots_ortho (hm : 0 < m) (hj : j < m) (hk : k < m) (he : j ≠ k) :
    ∑ i ∈ range m, (conj (root m ^ j) * root m ^ k)^i = 0 := by
  let t := conj (root m ^ j) * root m ^ k
  have hn : t ≠ 1 := by
    intro h
    apply he
    apply (root_prim hm).pow_inj hj hk
    have hx : ‖root m ^ j‖ = 1 := by rw [norm_pow,root_norm,one_pow]
    calc
      _ = root m ^ j * t := by rw [h,mul_one]
      _ = _ := by rw [show t = _ from rfl,← mul_assoc,prod_conj hx,one_mul]
  have ht : t^m = 1 := by
    unfold t
    rw [mul_pow,← map_pow, ← pow_mul,mul_comm j m,pow_mul,
      (root_prim hm).pow_eq_one,one_pow,map_one,← pow_mul,mul_comm k m,
      pow_mul,(root_prim hm).pow_eq_one,one_pow,one_mul]
  rw [geom_sum_eq hn,ht,sub_self,zero_div]

lemma ortho (hm : 0 < m) (z : ℂ) (hj : j < m) (hk : k < m) :
    ∑ i ∈ range m, conj (mode m z i ^ j) * mode m z i ^ k =
      if k = j then (m:ℂ) else 0 := by
  by_cases he : k = j
  · subst k
    rw [ite_eq_left rfl]
    have hc (i : ℕ) : conj (mode m z i ^ j) * mode m z i ^ j = 1 := by
      rw [mul_comm]
      exact prod_conj (by rw [norm_pow,mode_norm,one_pow])
    simp only [hc,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right he]
  let b := charI (Complex.arg z / m)
  calc
    _ = ∑ i ∈ range m, (conj (b^j)*b^k)*(conj (root m ^ j)*root m ^ k)^i := by
      apply sum_congr rfl
      intro i _
      change conj ((b * root m^i)^j) * (b * root m^i)^k = _
      rw [mul_pow,mul_pow,map_mul,← pow_mul,mul_comm i j,pow_mul,
        ← pow_mul (root m) i k,mul_comm i k,pow_mul,
        mul_pow (conj (root m ^ j)),map_pow (starRingEnd ℂ) (root m ^ j)]
      ring
    _ = _ := by rw [← mul_sum,roots_ortho hm hj hk (Ne.symm he),mul_zero]

def coef (m : ℕ) (z : ℂ) (u : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range m, u j * conj (mode m z i ^ j)

private lemma coef_pair (m : ℕ) (z : ℂ) (u : ℕ → ℂ) (i : ℕ) :
    coef m z u i * conj (coef m z u i) =
      ∑ j ∈ range m, ∑ k ∈ range m,
        u j * conj (u k) * (conj (mode m z i ^ j) * mode m z i ^ k) := by
  rw [coef,map_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [map_mul, starRingEnd_self_apply]
  ring

lemma parseval (hm : 0 < m) (z : ℂ) (u : ℕ → ℂ) :
    ∑ i ∈ range m, ‖coef m z u i‖^2 = (m:ℝ)* ∑ j ∈ range m, ‖u j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,coef_pair]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range m, u j * conj (u k) * (if k = j then (m:ℂ) else 0) := by
      apply sum_congr rfl
      intro k hk
      rw [← mul_sum,ortho hm z (mem_range.mp hj) (mem_range.mp hk)]
    _ = _ := by simp [hj,mul_comm]

def weight (m : ℕ) (z : ℂ) (u : ℕ → ℂ) (i : ℕ) : ℝ := ‖coef m z u i‖^2 / (m:ℝ)^2

lemma weight_nn (m : ℕ) (z : ℂ) (u : ℕ → ℂ) (i : ℕ) :
    0 ≤ weight m z u i := by unfold weight; positivity

lemma weight_sum (hm : 0 < m) (z : ℂ) {u : ℕ → ℂ} (hu : ∀ j < m, ‖u j‖ = 1) :
    ∑ i ∈ range m, weight m z u i = 1 := by
  unfold weight
  rw [← sum_div,parseval hm]
  have h : ∑ j ∈ range m, ‖u j‖^2 = (m:ℝ) := by
    rw [sum_congr rfl (show ∀ j ∈ range m, ‖u j‖^2 = (1:ℝ) from
      fun j hj => by rw [hu j (mem_range.mp hj),one_pow])]
    simp
  rw [h,← sq,div_self (by positivity)]

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset
open scoped ComplexConjugate

variable {m h : ℕ} {z : ℂ}

private lemma shift_range (m h : ℕ) (F : ℕ → ℂ) :
    ∑ j ∈ range m, F (j+h) =
      (∑ j ∈ range m, F j) + ∑ j ∈ range h, (F (j+m) - F j) := by
  have he : (∑ i ∈ range (h+m), F i) = ∑ i ∈ range (m+h), F i := by rw [add_comm h m]
  rw [sum_range_add,sum_range_add] at he
  simp_rw [add_comm h _, add_comm m _] at he
  rw [sum_sub_distrib]
  linear_combination (norm := ring) he

def err (u : ℕ → ℂ) (h : ℕ) (w : ℂ) (j : ℕ) := u (j+h) - w * u j

private def edge (m h : ℕ) (u : ℕ → ℂ) (z : ℂ) (j : ℕ) :=
  if j < h then err u m z j else 0

private lemma truncate (hh : h ≤ m) : ((range m).filter fun j => j < h) = range h := by
  ext j
  simp only [mem_filter,mem_range]
  omega

private lemma shifted (hm : 0 < m) (hz : ‖z‖ = 1) (hh : h ≤ m) (u : ℕ → ℂ) (i : ℕ) :
    coef m z (fun j => u (j+h)) i =
      mode m z i ^ h * (coef m z u i + conj z * coef m z (edge m h u z) i) := by
  let a := mode m z i
  let F := fun j => u j * conj (a^j)
  have he : a^m = z := mode_period hm hz i
  have ha : a^h * conj (a^h) = 1 := prod_conj (by rw [norm_pow, mode_norm, one_pow])
  calc
    _ = a^h * (∑ j ∈ range m, F (j+h)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change u (j+h)*conj (a^j) = a^h * (u (j+h) * conj (a^(j+h)))
      rw [pow_add,map_mul]
      calc
        _ = u (j+h)*conj (a^j)*(a^h * conj (a^h)) := by rw [ha,mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [shift_range]
      congr 2
      unfold coef edge
      simp only [ite_mul,zero_mul]
      rw [← sum_filter,truncate hh,mul_sum]
      apply sum_congr rfl
      intro j _
      change u (j+m) * conj (a^(j+m)) - u j * conj (a^j) =
        conj z * ((u (j+m) - z * u j) * conj (a ^ j))
      rw [pow_add,he,map_mul]
      calc
        _ = u (j+m)*(conj (a^j)*conj z) - u j * conj (a^j) * (z*conj z) := by
          rw [prod_conj hz,mul_one]
        _ = _ := by ring

private lemma diff_coef (m h : ℕ) (z w : ℂ) (u : ℕ → ℂ) (i : ℕ) :
    coef m z (err u h w) i = coef m z (fun j => u (j+h)) i - w * coef m z u i := by
  simp only [coef,err,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]

private lemma shift_sq (hm : 0 < m) (hz : ‖z‖ = 1) (hh : h ≤ m) (u : ℕ → ℂ)
    (w : ℂ) (i : ℕ) :
    ‖coef m z u i‖^2 * ‖mode m z i ^ h - w‖^2 ≤
      2 * (‖coef m z (err u h w) i‖^2 + ‖coef m z (edge m h u z) i‖^2) := by
  have he : coef m z u i * (mode m z i ^ h - w) =
      coef m z (err u h w) i - mode m z i ^ h * conj z * coef m z (edge m h u z) i := by
    rw [diff_coef,shifted hm hz hh]
    ring
  rw [← mul_pow,← norm_mul,he]
  refine (diff_bound _ _ 0).trans ?_
  rw [sub_zero,sub_zero,norm_mul,norm_mul,norm_pow,mode_norm,one_pow,Complex.norm_conj,
    hz,one_mul,one_mul]

lemma shift_energy (hm : 0 < m) (hz : ‖z‖ = 1) (hh : h ≤ m) (u : ℕ → ℂ) (w : ℂ) :
    ∑ i ∈ range m, weight m z u i * ‖mode m z i ^ h - w‖^2 ≤
      2 * ((∑ j ∈ range m, ‖err u h w j‖^2) + ∑ j ∈ range h, ‖err u m z j‖^2) / m := by
  have hedge : ∑ j ∈ range m, ‖edge m h u z j‖^2 = ∑ j ∈ range h, ‖err u m z j‖^2 := by
    rw [← truncate hh, sum_filter]
    apply sum_congr rfl
    intro j _
    unfold edge
    split <;> simp
  calc
    _ = (∑ i ∈ range m, ‖coef m z u i‖^2 * ‖mode m z i ^ h - w‖^2) / (m:ℝ)^2 := by
      simp only [weight,div_mul_eq_mul_div, sum_div]
    _ ≤ (∑ i ∈ range m, 2 * (‖coef m z (err u h w) i‖^2 +
         ‖coef m z (edge m h u z) i‖^2)) / (m:ℝ)^2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => shift_sq hm hz hh u w i) (by positivity)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,parseval hm,parseval hm,hedge]
      field_simp

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset
open scoped Real ComplexConjugate

def cost (Q : Finset ℕ) (r : ℕ → ℕ) (z : ℕ → ℂ) (x : ℂ) :=
  ∑ q ∈ Q, ‖x^(r q) - z q‖^2

def loss (Q : Finset ℕ) (r : ℕ → ℕ) (z : ℕ → ℂ) (x : ℂ) :=
  ‖x-1‖^2 + cost Q r z x / (400000*Q.card)

variable {γ : ℝ} {N m : ℕ} {Q : Finset ℕ} {r : ℕ → ℕ} {z : ℕ → ℂ} {x y : ℂ}

lemma norm_le_loss : ‖x-1‖^2 ≤ loss Q r z x := by
  unfold loss cost
  exact le_add_of_nonneg_right (by positivity)

lemma loss_nonneg : 0 ≤ loss Q r z x := (sq_nonneg _).trans norm_le_loss

private lemma char_sub (s t : ℝ) : charI (s-t) = charI s * conj (charI t) := by
  rw [charI,charI,charI,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp
  ring

private lemma angle_diff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (k : ℕ) :
    charI ((Complex.arg x - Complex.arg y)*k) = x^k * conj (y^k) := by
  rw [← char_pow,char_sub,char_arg hx,char_arg hy,mul_pow,map_pow]

private lemma char_min {a : ℝ} (ha : 0 < a) (hc : charI a = 1) : 2*π ≤ a := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hc
  have he : a = k * (2*π) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [mul_comm (a:ℂ),hk]
    push_cast
    ring
  have hp : 0 < (k:ℝ) := pos_of_mul_pos_left (he ▸ ha) (by positivity)
  have hh : (1:ℝ) ≤ k := by
    have hh' : (0:ℤ) < k := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ k by omega)
  rw [he]
  exact le_mul_of_one_le_left (by positivity) hh

private lemma low_gap (hm : 0 < m) (hmN : 40*m ≤ N) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : x^m = y^m) (hl : Complex.arg y < Complex.arg x)
    (hu : Complex.arg x - Complex.arg y ≤ γ)
    (ha : Apart γ N Q r) (z : ℕ → ℂ) :
    γ*Q.card ≤ 2 * (cost Q r z x + cost Q r z y) := by
  let d := Complex.arg x - Complex.arg y
  have hd : 0 < d := sub_pos.mpr hl
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdn : 2*π ≤ d*m := by
    apply char_min (by positivity)
    rw [show d = _ from rfl,angle_diff hx hy,he,prod_conj (by rw [norm_pow,hy,one_pow])]
  have h₁ : 100 ≤ d*N := by
    have hn' : 40*(m:ℝ) ≤ N := by exact_mod_cast hmN
    linarith only [hdn,Real.pi_gt_three,mul_le_mul_of_nonneg_left hn' hd.le]
  have h₂ : d*N ≤ γ*N := mul_le_mul_of_nonneg_right hu hn.le
  refine (ha _ h₁ h₂).trans ?_
  unfold cost
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  rw [show d*N*r q/N = d*r q by field_simp,
    show d = Complex.arg x - Complex.arg y from rfl, angle_diff hx hy,
    one_diff (by rw [norm_pow,hy,one_pow])]
  exact diff_bound _ _ _

private lemma small_cost (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hQ : Q.Nonempty)
    (hc : γ*Q.card ≤ 2 * (cost Q r z x + cost Q r z y)) :
    γ^2/1000000 ≤ loss Q r z x + loss Q r z y := by
  have hq : 0 < (Q.card:ℝ) := by exact_mod_cast card_pos.mpr hQ
  have hw : γ/800000 ≤ (cost Q r z x + cost Q r z y) / (400000*Q.card) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hc]
  rw [add_div] at hw
  unfold loss
  nlinarith only [hw,sq_nonneg ‖x-1‖,sq_nonneg ‖y-1‖,
    mul_le_mul_of_nonneg_right hγ₁ hγ.le,hγ]

theorem separated (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hQ : Q.Nonempty)
    (hm : 0 < m) (hmN : 40*m ≤ N) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : x^m = y^m) (hne : x ≠ y) (ha : Apart γ N Q r) (z : ℕ → ℂ) :
    γ^2/1000000 ≤ loss Q r z x + loss Q r z y := by
  by_cases h : γ ≤ 2*(‖x-1‖ + ‖y-1‖)
  · have ht : γ^2 ≤ 8 * (‖x-1‖^2 + ‖y-1‖^2) := by
      nlinarith only [pow_le_pow_left₀ hγ.le h 2,sq_nonneg (‖x-1‖-‖y-1‖)]
    have hx' : ‖x-1‖^2 ≤ loss Q r z x := norm_le_loss
    have hy' : ‖y-1‖^2 ≤ loss Q r z y := norm_le_loss
    linarith only [ht,hx',hy',sq_nonneg γ]
  apply small_cost hγ hγ₁ hQ
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (arg_bound hx)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (arg_bound hy)
  rcases lt_trichotomy (Complex.arg y) (Complex.arg x) with hl | hl | hl
  · exact low_gap hm hmN hx hy he hl (by linarith) ha z
  · exact (hne (by rw [← char_arg hx,← hl,char_arg hy])).elim
  · rw [add_comm (cost Q r z x)]
    exact low_gap hm hmN hy hx he.symm hl (by linarith) ha z

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset

structure Ready (R N M m : ℕ) (Q : Finset ℕ) (r : ℕ → ℕ) (z u : ℕ → ℂ) (b : ℂ) : Prop where
  hR : 0 < R
  hm : 0 < m
  hRR : 40*R^2 ≤ m
  hM : 2*m ≤ M
  hN : N ≤ 250*m
  hmN : 40*m ≤ N
  hMN : 3*M ≤ N
  hQ : Q.Nonempty
  hb : ‖b‖ = 1
  hu : ∀ j ≤ M, ‖u j‖ = 1
  adj : ∀ j < M, ‖u (j+1) - u j‖ ≤ 1/(R:ℝ)
  edge : ShiftError u M m b ≤ 100*(N:ℝ)/(R:ℝ)^2
  rows : ∀ q ∈ Q, r q ≤ m ∧ ShiftError u M (r q) (z q) ≤ 100*(N:ℝ)/(R:ℝ)^2

variable {R N M m : ℕ} {Q : Finset ℕ} {r : ℕ → ℕ} {z u : ℕ → ℂ} {b : ℂ}

lemma Ready.unit (h : Ready R N M m Q r z u b) : ∀ j < m, ‖u j‖ = 1 := by
  intro j hj
  have := h.hM
  exact h.hu _ (by omega)

private lemma short {h n : ℕ} {w : ℂ} (hle : n+h ≤ M) :
    ∑ j ∈ range n, ‖err u h w j‖^2 ≤ ShiftError u M h w := by
  unfold ShiftError err
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro i hi
  have := mem_range.mp hi
  exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩

private lemma step_mean (h : Ready R N M m Q r z u b) :
    ∑ i ∈ range m, weight m b u i * ‖mode m b i - 1‖^2 ≤ 5/(2*(R:ℝ)^2) := by
  have hm := h.hm
  have hM := h.hM
  have hR := h.hR
  have hr : 40*(R:ℝ)^2 ≤ m := by exact_mod_cast h.hRR
  have hs : ∑ j ∈ range m, ‖err u 1 1 j‖^2 ≤ (m:ℝ)*(1/(R:ℝ))^2 := by
    calc
      _ ≤ ∑ _j ∈ range m, (1/(R:ℝ))^2 := by
        apply sum_le_sum
        intro j hj
        have := mem_range.mp hj
        rw [err,one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (h.adj j (by omega)) 2
      _ = _ := by simp
  have ht : ∑ j ∈ range 1, ‖err u m b j‖^2 ≤ 4 := by
    rw [sum_range_one]
    have he : ‖err u m b 0‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_mul,h.hb,h.hu 0 (Nat.zero_le _),h.hu _ (by omega)]
      norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by norm_num)
  have ha := shift_energy hm h.hb (show 1 ≤ m from hm) u 1
  simp only [pow_one] at ha
  refine ha.trans ?_
  calc
    _ ≤ 2*((m:ℝ)*(1/(R:ℝ))^2 + 4)/m := by gcongr
    _ ≤ _ := by field_simp; linarith

private lemma row_mean (h : Ready R N M m Q r z u b) (q : ℕ) (hq : q ∈ Q) :
    ∑ i ∈ range m, weight m b u i * ‖mode m b i ^ (r q) - z q‖^2 ≤ 100000/(R:ℝ)^2 := by
  have hm := h.hm
  have hM := h.hM
  have hR := h.hR
  obtain ⟨hr,hs⟩ := h.rows q hq
  have hn : (N:ℝ) ≤ 250*m := by exact_mod_cast h.hN
  have he := (short (n := m) (by omega : m + r q ≤ M)).trans hs
  have hf := (short (n := r q) (by omega : r q + m ≤ M)).trans h.edge
  refine (shift_energy hm h.hb hr u (z q)).trans ?_
  calc
    _ ≤ 2*(100*(N:ℝ)/(R:ℝ)^2 + 100*(N:ℝ)/(R:ℝ)^2)/m := by gcongr
    _ ≤ _ := by field_simp; linarith

theorem mean_loss (h : Ready R N M m Q r z u b) :
    ∑ i ∈ range m, weight m b u i * loss Q r z (mode m b i) ≤ 3/(R:ℝ)^2 := by
  have hR := h.hR
  have hQ := card_pos.mpr h.hQ
  have hc : ∑ i ∈ range m, weight m b u i * cost Q r z (mode m b i) ≤
      (Q.card:ℝ)*(100000/(R:ℝ)^2) := by
    unfold cost
    simp_rw [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (row_mean h)).trans ?_
    rw [sum_const,nsmul_eq_mul]
  simp only [loss,mul_add,← mul_div_assoc,sum_add_distrib,← sum_div]
  calc
    _ ≤ 5/(2*(R:ℝ)^2) + ((Q.card:ℝ)*(100000/(R:ℝ)^2)) / (400000*Q.card) :=
      (add_le_add (step_mean h) (div_le_div_of_nonneg_right hc (by positivity)))
    _ ≤ _ := by field_simp; norm_num

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset
open scoped ComplexConjugate Classical

private lemma concentrate {m : ℕ} (hm : 0 < m) (p D : ℕ → ℝ) {a s : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hD : ∀ i, 0 ≤ D i)
    (hs : ∑ i ∈ range m, p i = 1)
    (ha : ∑ i ∈ range m, p i * D i ≤ a)
    (hsep : ∀ i ∈ range m, ∀ j ∈ range m, i ≠ j → s ≤ D i + D j) :
    ∃ i ∈ range m, D i ≤ a ∧ (1-p i)*s ≤ 2*a := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (range m) D (nonempty_range_iff.mpr hm.ne')
  have he : D i ≤ a := by
    calc
      _ = ∑ j ∈ range m, p j * D i := by rw [← sum_mul,hs,one_mul]
      _ ≤ _ := (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin _ hj) (hp _)).trans ha
  refine ⟨i,hi,he,?_⟩
  have h : (∑ j ∈ range m, (p j*s - if j=i then p j*s else 0)) ≤
      ∑ j ∈ range m, (p j * D i + p j * D j) := by
    apply sum_le_sum
    intro j hj
    rw [← mul_add]
    by_cases he' : j=i
    · rw [ite_eq_left he',sub_self]
      exact mul_nonneg (hp _) (add_nonneg (hD _) (hD _))
    · rw [ite_eq_right he',sub_zero]
      exact mul_le_mul_of_nonneg_left (hsep i hi j hj (Ne.symm he')) (hp j)
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left hi,sum_add_distrib,← sum_mul,← sum_mul,hs] at h
  linarith only [h,he,ha]

variable {R N M m : ℕ} {Q : Finset ℕ} {r : ℕ → ℕ} {z u : ℕ → ℂ} {b : ℂ} {γ : ℝ}

def budget (γ : ℝ) : ℝ := 6000000 / γ^2

lemma choose_mode (h : Ready R N M m Q r z u b)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : Apart γ N Q r) :
    ∃ i ∈ range m, |Complex.arg (mode m b i)| ≤ 4/(R:ℝ) ∧
      1 - weight m b u i ≤ budget γ/(R:ℝ)^2 := by
  have hR := h.hR
  obtain ⟨i,hi,he,hf⟩ := concentrate h.hm (weight m b u)
    (fun i => loss Q r z (mode m b i)) (s := γ^2/1000000)
    (weight_nn m b u) (fun _ => loss_nonneg) (weight_sum h.hm b h.unit)
    (mean_loss h) (fun i hi j hj hij =>
      separated hγ hγ₁ h.hQ h.hm h.hmN (mode_norm _ _ _) (mode_norm _ _ _)
        ((mode_period h.hm h.hb i).trans (mode_period h.hm h.hb j).symm)
        (fun hne => hij (mode_inj h.hm b hi hj hne)) ha z)
  refine ⟨i,hi,(arg_bound (mode_norm _ _ _)).trans ?_,?_⟩
  · have ht : ‖mode m b i - 1‖^2 ≤ 3/(R:ℝ)^2 := norm_le_loss.trans he
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow]
    field_simp at ht ⊢
    linarith only [ht]
  · rw [budget,div_right_comm]
    field_simp at hf ⊢
    linarith only [hf]

private lemma coef_le (m : ℕ) (b : ℂ) (hu : ∀ j < m, ‖u j‖ = 1) (i : ℕ) :
    ‖coef m b u i‖ ≤ (m:ℝ) := by
  unfold coef
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ _j ∈ range m, (1:ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [norm_mul,hu _ (mem_range.mp hj),Complex.norm_conj,norm_pow,
        mode_norm,one_pow,one_mul]
    _ ≤ (m:ℝ) := by simp

private lemma coef_real (c : ℂ) : (c * conj (charI (Complex.arg c))).re = ‖c‖ := by
  have h : c * conj (charI (Complex.arg c)) = (‖c‖:ℂ) := by
    nth_rw 1 [← arg_identity c]
    rw [mul_assoc,prod_conj (char_norm _),mul_one]
  rw [h,Complex.ofReal_re]

lemma one_period (h : Ready R N M m Q r z u b) (i : ℕ) :
    ∑ j ∈ range m, ‖u j - charI (Complex.arg (coef m b u i)) * mode m b i ^ j‖^2 ≤
      2*m*(1 - weight m b u i) := by
  let c := coef m b u i
  let w := charI (Complex.arg c)
  let p := mode m b i
  have hp : ‖p‖ = 1 := mode_norm _ _ _
  have hw : ‖w‖ = 1 := char_norm _
  have hm := h.hm
  calc
    _ = ∑ j ∈ range m, (2 - 2*((u j * conj (p^j)) * conj w).re) := by
      apply sum_congr rfl
      intro j hj
      change ‖u j - w*p^j‖^2 = _
      rw [diff_sq,h.unit _ (mem_range.mp hj),norm_mul,hw,norm_pow,hp,
        one_pow,one_mul,map_mul,mul_comm (conj w),← mul_assoc]
      ring
    _ = 2*(m:ℝ) - 2*‖c‖ := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
        ← mul_sum,← Complex.re_sum,← sum_mul]
      change (m:ℝ)*2 - 2*(c * conj (charI (Complex.arg c))).re = _
      rw [coef_real,mul_comm (m:ℝ)]
    _ ≤ _ := by
      change 2*(m:ℝ) - 2*‖c‖ ≤ 2*m*(1-‖c‖^2/(m:ℝ)^2)
      have hc : ‖c‖ ≤ (m:ℝ) := coef_le m b h.unit i
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hc (norm_nonneg c)]

end Scan.Dft
end

noncomputable section
namespace Scan.Dft
open Finset

private lemma iterate_blocks {m M : ℕ} {D e : ℕ → ℝ} {E J : ℝ}
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hd : ∀ j, 0 ≤ D j) (he : ∀ j, 0 ≤ e j)
    (hs : ∑ j ∈ range m, D j ≤ E) (ht : ∑ j ∈ Icc 0 (M-m), e j ≤ J)
    (ha : ∀ j, D (m+j) ≤ 2 * (e j + D j)) (k n : ℕ) (hk : n ≤ k*m) (hn : n ≤ M+1) :
    ∑ j ∈ range n, D j ≤ 5^k * (E+J) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hk
    subst n
    rw [range_zero,sum_empty]
    positivity
  | succ k ih =>
    by_cases h : n ≤ m
    · have h₁ : ∑ j ∈ range n, D j ≤ E :=
        (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hd i)).trans hs
      exact (h₁.trans (le_add_of_nonneg_right hJ)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    rw [Nat.succ_mul] at hk
    have h₂ : ∑ j ∈ range (n-m), D j ≤ 5^k * (E+J) := ih _ (by omega) (by omega)
    have h₃ : ∑ j ∈ range (n-m), e j ≤ J := by
      apply le_trans _ ht
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => he i)
      intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
    have h₄ : ∑ j ∈ range (n-m), D (m+j) ≤ 2 * (J + 5^k*(E+J)) := by
      refine (sum_le_sum fun j (_ : j ∈ range (n-m)) => ha j).trans ?_
      rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (by norm_num)
    rw [← Nat.add_sub_of_le (by omega : m ≤ n),sum_range_add]
    apply (add_le_add hs h₄).trans
    have h₅ : E+J ≤ 5^k*(E+J) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith only [h₅,hE,hJ]

variable {R N M m : ℕ} {Q : Finset ℕ} {r : ℕ → ℕ} {z u : ℕ → ℂ} {b : ℂ} {γ : ℝ}

lemma recover (h : Ready R N M m Q r z u b)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : Apart γ N Q r) :
    ∃ θ β : ℝ, |θ| ≤ 4/(R:ℝ) ∧
      (∑ j ∈ Icc 0 M, ‖u j - charI (β+θ*j)‖^2) ≤
        (5^250*(2*budget γ+100))*N/(R:ℝ)^2 := by
  obtain ⟨i,_,hi,hmass⟩ := choose_mode h hγ hγ₁ ha
  let p := mode m b i
  let β := Complex.arg (coef m b u i)
  let D := fun j : ℕ => ‖u j - charI β * p^j‖^2
  let e := fun j : ℕ => ‖err u m b j‖^2
  have hm := h.hm
  have hR := h.hR
  have hn : (m:ℝ) ≤ N := by
    have := h.hmN
    exact_mod_cast (show m ≤ N by omega)
  have hB : 0 ≤ budget γ := by unfold budget; positivity
  have hs : ∑ j ∈ range m, D j ≤ 2*budget γ*N/(R:ℝ)^2 := by
    calc
      _ ≤ _ := one_period h i
      _ ≤ 2*m*(budget γ/(R:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ 2*N*(budget γ/(R:ℝ)^2) := by gcongr
      _ = _ := by ring
  have hp : p^m = b := mode_period h.hm h.hb i
  have hstep (j : ℕ) : D (m+j) ≤ 2 * (e j + D j) := by
    unfold D e err
    rw [pow_add,hp,add_comm m j]
    refine (diff_bound _ _ (b*u j)).trans ?_
    rw [show charI β * (b*p^j) - b*u j = b*(charI β*p^j - u j) by ring,
      norm_mul,h.hb,one_mul,norm_sub_rev (charI β*p^j) (u j)]
  have hM : M+1 ≤ 250*m := by
    have := h.hN
    have := h.hMN
    omega
  have hsum := iterate_blocks (D := D) (e := e)
    (by positivity) (by positivity) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hs h.edge hstep 250 (M+1) hM le_rfl
  refine ⟨Complex.arg p,β,hi,?_⟩
  have he : Icc 0 M = range (M+1) := by ext j; simp
  calc
    _ = ∑ j ∈ range (M+1), D j := by
      rw [he]
      apply sum_congr rfl
      intro j _
      rw [char_add,← char_pow,char_arg (show ‖p‖ = 1 from mode_norm _ _ _)]
    _ ≤ _ := hsum
    _ = _ := by ring

end Scan.Dft
end

noncomputable section
namespace Scan
open Finset Filter

theorem ix_recover : GridRecovery := by
  intro γ hγ hγ₁
  refine ⟨5^250 * (2*Dft.budget γ + 100),?_,?_⟩
  · have h₁ : 0 ≤ Dft.budget γ := by unfold Dft.budget; positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with R hR
  intro N M Q r z u hN hM₁ hM₂ hQ hu hd hr ha
  obtain ⟨p,hp,hmax⟩ := exists_max_image Q r hQ
  obtain ⟨h₁,h₂,hz,he⟩ := hr p hp
  have hR' : 0 < R^2 := by positivity
  have h : Dft.Ready R N M (r p) Q r z u (z p) := by
    refine ⟨hR,by omega,by omega,by omega,h₁,h₂,hM₂,hQ,hz,hu,hd,he,?_⟩
    exact fun q hq => ⟨hmax q hq,(hr q hq).2.2.2⟩
  exact Dft.recover h hγ hγ₁ ha

end Scan
end

noncomputable section
namespace Scan
open Finset Filter

namespace Fq

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phase_gap (x y : ℝ) :
    ‖phase x - phase y‖ = ‖phase (x-y) - 1‖ := by
  have he : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, phase_norm, mul_one]

lemma phase_upper {x y γ : ℝ} (hl : y ≤ x) (hh : x-y ≤ γ) (hg : γ ≤ 1) :
    ‖phase x - phase y‖ ≤ 2*γ := by
  have hn : ‖Complex.I * ((x-y:ℝ):ℂ)‖ ≤ γ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hl)]
    exact hh
  rw [phase_gap]
  exact (Complex.norm_exp_sub_one_le (hn.trans hg)).trans
    (mul_le_mul_of_nonneg_left hn (by norm_num))

set_option maxHeartbeats 400000 in
lemma rounded {N : ℕ} {T γ x : ℝ} (hN : 1 ≤ N)
    (ht : 100 ≤ T) (hT : T ≤ γ*N) (hg : γ ≤ 1) (hx : 0 ≤ x) :
    ‖phase (T*x) - phase (T*⌊(N:ℝ)*x⌋₊/N)‖ ≤ 2*γ := by
  have hN' : 0 < (N:ℝ) := by positivity
  have ht' : 0 < T := by linarith
  have hf := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ (N:ℝ)*x by positivity)) ht'.le
  have hf' := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((N:ℝ)*x)) ht'
  apply phase_upper _ _ hg
  · rw [div_le_iff₀ hN']
    linarith
  · rw [sub_le_comm, le_div_iff₀ hN']
    linarith

set_option maxHeartbeats 500000 in
lemma round_far {P N p q : ℕ} {c γ T : ℝ}
    (hN : 1 ≤ N) (ht : 100 ≤ T) (hT : T ≤ γ*N)
    (hg : γ ≤ 1) (hc : γ ≤ c/4)
    (hp : 1 ≤ p) (hq : q.Prime ∧ P ≤ q ∧ q ≤ 2*P ∧ p < q)
    (ha : q ∉ arc P T (phase (T*Real.log p)) c) :
    c/2 ≤ ‖charI (T * ⌊(N:ℝ) * Real.log ((q:ℝ)/p)⌋₊ / N) - 1‖ := by
  have hpr : 0 < (p:ℝ) := by positivity
  have hqr : (p:ℝ) < q := by exact_mod_cast hq.2.2.2
  have he : c < ‖phase (T*Real.log q) - phase (T*Real.log p)‖ :=
    lt_of_not_ge (fun h => ha (mem_arc.mpr ⟨⟨hq.2.1,hq.2.2.1⟩,hq.1,h⟩))
  rw [phase_gap, ← mul_sub, ← Real.log_div (hpr.trans hqr).ne' hpr.ne'] at he
  have hx := Real.log_nonneg ((one_le_div hpr).mpr hqr.le)
  have hh := rounded hN ht hT hg hx
  let x := Real.log ((q:ℝ)/p)
  have htri := dist_triangle (phase (T*x)) (phase (T * ⌊(N:ℝ)*x⌋₊ / N)) (1:ℂ)
  simp only [dist_eq_norm] at htri
  change c/2 ≤ ‖phase (T * ⌊(N:ℝ)*x⌋₊ / N) - 1‖
  unfold x at htri ⊢
  linarith

end Fq

set_option maxHeartbeats 750000 in
theorem ix_apart (hv : VBound) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ P : ℕ in atTop,
    ∀ (N p : ℕ) (Q : Finset ℕ), 1 ≤ N → (N:ℝ) ≤ (P:ℝ)^(13/2:ℝ) → 1 ≤ p →
      (∀ q ∈ Q, q.Prime ∧ P ≤ q ∧ q ≤ 2*P ∧ p < q) →
      (P:ℝ)/(20000*Real.log P) ≤ Q.card →
      Apart γ N Q (fun q => ⌊(N:ℝ) * Real.log ((q:ℝ)/p)⌋₊) := by
  obtain ⟨c,hc,ha⟩ := ix_arc hv
  let γ := min 1 (min (c/4) (c^2/8))
  have hg : 0 < γ := by unfold γ; positivity
  have h1 : γ ≤ 1 := min_le_left _ _
  have h2 : γ ≤ c/4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : γ ≤ c^2/8 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨γ, hg, h1, ?_⟩
  filter_upwards [ha, eventually_gt_atTop (1:ℕ)] with P hA hp'
  intro N p Q hN hN' hp hq hQ T ht hT
  let A := Fq.arc P T (Fq.phase (T*Real.log p)) c
  have hfr : T ≤ (P:ℝ)^(13/2:ℝ) := hT.trans ((mul_le_of_le_one_left
    (Nat.cast_nonneg N) h1).trans hN')
  have hsmall : (A.card:ℝ) ≤ (P:ℝ)/(1000000*Real.log P) :=
    hA T _ ht hfr (Fq.phase_norm _)
  have hlog := Real.log_pos (show 1 < (P:ℝ) by exact_mod_cast hp')
  have hrel : (P:ℝ)/(20000*Real.log P) = 50*((P:ℝ)/(1000000*Real.log P)) := by
    field_simp
    ring
  have hbig : (Q.card:ℝ) ≤ 2*((Q \ A).card:ℝ) := by
    have hs : (Q.card:ℝ) ≤ ((Q \ A).card:ℝ) + (A.card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=Q) (t:=A)
    linarith [Nat.cast_nonneg (α:=ℝ) A.card]
  let f := fun q : ℕ => ‖charI (T * ⌊(N:ℝ) * Real.log ((q:ℝ)/p)⌋₊ / N) - 1‖^2
  have hf (q : ℕ) (h : q ∈ Q \ A) : 2*γ ≤ f q := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have hw := Fq.round_far hN ht hT h1 h2 hp (hq q h₁) h₂
    unfold f
    nlinarith
  calc
    _ ≤ γ * (2*((Q \ A).card:ℝ)) := mul_le_mul_of_nonneg_left hbig hg.le
    _ = ∑ _ ∈ Q \ A, 2*γ := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ q ∈ Q \ A, f q := sum_le_sum hf
    _ ≤ ∑ q ∈ Q, f q :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)

end Scan
end
