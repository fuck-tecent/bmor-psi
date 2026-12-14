import Mathlib
import Conjectures.Goldbach.TgfqtSplit
import Conjectures.Goldbach.TgfqtDrop
import Conjectures.Goldbach.TgfqtPowersError
import Conjectures.Goldbach.TgfqtMainTerm
import Conjectures.Goldbach.TgfqtShort
import Conjectures.Goldbach.TgfqtLong

section

/- Adapted for unequal degrees from TgfqtLong.LocalAverages in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/
namespace TgfqtLongProof
noncomputable section
namespace DerSigns
open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
lemma add_deg_bound {Q u y : F[X]} {d : ℕ} (hu : u.natDegree ≤ Q.natDegree + d + 1)
    (hy : y ∈ low d) : (D Q u y).natDegree ≤ 2*Q.natDegree+d := by
  have hy' : y.natDegree ≤ d := by
    by_cases hz : y=0
    · simp [hz]
    · have hd := mem_low_iff_degree_lt.mp hy
      rw [degree_eq_natDegree hz] at hd
      exact le_of_lt (by exact_mod_cast hd)
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) ?_)
  · rw [natDegree_pow]; omega
  · have := natDegree_derivative_le u; omega
  · by_cases hq : Q.natDegree = 0
    · rw [derivative_of_natDegree_zero hq,zero_mul,natDegree_zero]
      omega
    · exact natDegree_mul_le.trans (by have := natDegree_derivative_le Q; omega)

lemma add_deg_rad {Q u h y : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u.natDegree ≤ Q.natDegree + d + 1) (hy : y ∈ low d) (ht : D Q u y ≠ 0) :
    (rad Q u h y).natDegree ≤ 2*(Q.natDegree+d) := by
  obtain ⟨a,_,U,_,Y,_,he⟩ := split_square ht (mul_ne_zero hq.ne_zero hh)
  have hd : rad Q u h y ∣ D Q u y := he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (natDegree_le_of_dvd hd ht).trans ((add_deg_bound hu hy).trans (by omega))

lemma add_count_A {Q u h : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u.natDegree ≤ Q.natDegree + d + 1) (A : F[X]) :
    ((sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)).card ≤
    (Fintype.card F-1) * 2^(primes (Q*h)).card * (2^(primes Q).card * (Fintype.card F)^(d/2+1)) := by
  let S := (sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)
  let T := ((Finset.univ : Finset F).erase 0) ×ˢ (primes (Q*h)).powerset
  let r := Q * u.derivative - Q.derivative * u
  let sol := fun z : F × Finset F[X] =>
    if Squarefree (A * z.2.prod id) then (sel (low (Q.natDegree+d/2+1))
      (fun Y => Q^2 ∣ C z.1 * A * z.2.prod id * Y^2 - r)).image
        (fun Y => C z.1 * A * z.2.prod id * Y^2) else ∅
  have hc : T.card = (Fintype.card F-1) * 2^(primes (Q*h)).card := by
    simp [T,card_erase_of_mem]
  rw [← hc]
  refine le_trans (le_of_eq (card_image_of_injective S (d_inj (u:=u) hq)).symm)
    ((card_le_card (t:=T.biUnion sol) ?_).trans ((card_biUnion_le).trans ?_))
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hA⟩ := mem_filter.mp hy
    obtain ⟨hl,hne⟩ := mem_sel.mp hs
    obtain ⟨a,ha,U,hU,Y,hsq,he⟩ := split_square hne (mul_ne_zero hq.ne_zero hh)
    change radP (D Q u y) (Q*h) = A at hA
    rw [hA] at hsq he
    refine mem_biUnion.mpr ⟨(a,U),mem_product.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,hU⟩,?_⟩
    dsimp only [sol]
    rw [ite_eq_left hsq]
    refine mem_image.mpr ⟨Y,mem_sel.mpr ⟨deg_halves hne he (add_deg_bound hu hl),?_⟩,he⟩
    rw [he]
    refine ⟨y,?_⟩
    unfold D r
    ring
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨ha,_⟩ := mem_erase.mp (mem_product.mp hz).1
    dsimp only [sol]
    split
    · exact card_image_le.trans (signed_card hq ‹Squarefree _› ha (d/2))
    · simp

lemma add_mass_bound {Q u h : F[X]} (d : ℕ) (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u.natDegree ≤ Q.natDegree + d + 1) :
    (sel (low d) (fun y => D Q u y ≠ 0)).sum (mass Q u h) ≤ budget Q h d := by
  let q := Fintype.card F
  let x : ℝ := q
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hq1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let S := sel (low d) (fun y => D Q u y ≠ 0)
  let m := 2*(Q.natDegree+d)+1
  let T := (range m).biUnion (mon (F:=F))
  let N := (q-1)*2^(primes (Q*h)).card*(2^(primes Q).card*q^(d/2+1))
  have hmap : ∀ y ∈ S, rad Q u h y ∈ T := by
    intro y hy
    obtain ⟨hl,hn⟩ := mem_sel.mp hy
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (add_deg_rad (h:=h) hq hh hu hl hn)),?_⟩
    exact mem_mon_iff.mpr ⟨radP_monic hn _,rfl⟩
  have hb : ∀ A ∈ T, (∑ y ∈ S with rad Q u h y=A, mass Q u h y) ≤
      N * x^(-(A.natDegree:ℤ)) := by
    intro A _
    trans ∑ _y ∈ S with rad Q u h _y=A, x^(-(A.natDegree:ℤ))
    · apply le_of_eq
      refine sum_congr rfl fun y hy => ?_
      rw [mass,(mem_filter.mp hy).2]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (add_count_A (d:=d) hq hh hu A)) (by positivity)
  have hpair : Set.PairwiseDisjoint (↑(range m)) (mon (F:=F)) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun a hi hj =>
      hne ((mem_mon_iff.mp hi).2.symm.trans (mem_mon_iff.mp hj).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum hb).trans ?_
  unfold T
  rw [sum_biUnion hpair]
  trans ∑ _i ∈ range m, (N:ℝ)
  · refine sum_le_sum fun i _ => ?_
    trans ∑ _a ∈ mon (F:=F) i, (N:ℝ)*x^(-(i:ℤ))
    · exact le_of_eq (sum_congr rfl fun a ha => by rw [(mem_mon_iff.mp ha).2])
    · rw [sum_const, nsmul_eq_mul, card_mon, Nat.cast_pow]
      change x^i * ((N:ℝ)*x^(-(i:ℤ))) ≤ (N:ℝ)
      rw [zpow_neg,zpow_natCast]
      exact le_of_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul,card_range]
    have hpow : x^(d/2) ≤ x^((d:ℝ)/2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (Nat.div_mul_le_self d 2))
    have hloss : 0 ≤ loss Q h := by unfold loss; positivity
    trans (m:ℝ) * (x-1) * x * loss Q h * x^(d/2)
    · apply le_of_eq
      dsimp only [N,loss]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1]
      push_cast
      rw [pow_succ, pow_add]
      change _ = (m:ℝ) * ((q:ℝ)-1) * (q:ℝ) * _ * (q:ℝ)^(d/2)
      ring
    · have hsub : 0 ≤ x-1 := sub_nonneg.mpr hx1
      have hm : (m:ℝ) = 2*((Q.natDegree:ℝ)+d)+1 := by dsimp [m]; push_cast; ring
      rw [hm]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

end DerSigns
end

end TgfqtLongProof

/- Adapted for unequal degrees from FqtPelletDerivativeFiber in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace FqtPellet
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma reflected_denominator {A a r s : Polynomial F} (hm : A.Monic ∨ (-A).Monic)
    (hr : (a+A*r).Monic) (hf : (a+A*(r+s)).Monic)
    (h : (a + A * r).natDegree = (a + A * (r + s)).natDegree) :
    (a + A * (r + s)).resultant A = (a + A * r).resultant A := by
  rcases hm with hm|hm
  · exact denominator hm h
  have he := res_congr hm (show -A ∣ (a + A * (r + s)) - (a + A * r) from ⟨-s,by ring⟩)
  have he' : (a+A*(r+s)).resultant (-A) = (a+A*r).resultant (-A) := by
    rw [resultant_comm, resultant_comm (a + A*r),he,h]
  have neg (f : F[X]) (hmon : f.Monic) :
      f.resultant A = (-1:F)^f.natDegree * f.resultant (-A) := by
    have hy := res_mul hmon (C (-1)) (-A)
    rw [show C (-1:F) * -A = A by rw [map_neg,map_one];ring] at hy
    simpa [resultant_C_right] using hy
  rw [neg _ hf,neg _ hr]
  exact congrArg₂ (· * ·) (congrArg (fun n : ℕ => (-1:F)^n) h.symm) he'

lemma add_nonzero (ho : Odd (Fintype.card F)) {A a r s : Polynomial F}
    (hm : A.Monic ∨ (-A).Monic) (hr : (a + A*r).Monic) (hx : IsCoprime a A) :
    let f := a + A * (r + s ^ ringChar F)
    let m := f.natDegree
    let D := A * f.derivative - A.derivative * f
    f.Monic → (a + A * r).natDegree = m → D ≠ 0 →
      ∀ c, good D A r a c →
        mu f = (-1) ^ m * quadraticChar F
          (((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
            Polynomial.resultant (a + A * r) A) *
          (∏ P ∈ primes D, eta P (base A a P) ^ ord P D) *
          (∏ P ∈ avoid D A, eta P (s + c P) ^ ord P D) := by
  intro f m D hf he hd c hc
  have hfa : IsCoprime f A := hx.add_mul_left_left _
  have hden : f.resultant A = (a + A * r).resultant A :=
    reflected_denominator hm hr hf he
  have hre : f.discr = (eps F m * f.resultant D) / f.resultant A := deriv_relation hf hfa
  let u := ((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
    (a + A * r).resultant A
  have hdsc : f.discr = u * ∏ P ∈ primes D, (P.resultant f) ^ ord P D := by
    rw [hre,hden,resultant_comm f D,res_primes hd]
    unfold u eps m
    rw [pow_add]
    ring
  rw [pellet ho f hf,hdsc,map_mul,local_product ho hd s hc]
  change (-1 : ℤ)^m * (quadraticChar F u * _) = (-1 : ℤ)^m * quadraticChar F u * _ * _
  ring


end
end FqtPellet

/- A fibre with one specified next-to-leading coefficient, adapted from
   FqtPelletDerivativeFiber and TgfqtLong.DivisorSums (goldbach-proofs, Apache-2.0). -/
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j k d : ℕ} {h B Q u v C Z A a W : K[X]}

lemma diff_small {r s : K[X]} (hr : r ∈ mon d) (hs : s ∈ mon d) (hz : r-s ≠ 0) :
    (r-s).natDegree < d := by
  obtain ⟨rm,rd⟩ := mem_mon_iff.mp hr
  obtain ⟨sm,sd⟩ := mem_mon_iff.mp hs
  have hd : r.degree = s.degree := by rw [degree_eq_natDegree rm.ne_zero,
    degree_eq_natDegree sm.ne_zero,rd,sd]
  have ht := degree_sub_lt_left hd rm.ne_zero (rm.trans sm.symm)
  rw [degree_eq_natDegree hz,degree_eq_natDegree rm.ne_zero,rd] at ht
  exact_mod_cast ht

structure Frame (n j k : ℕ) (h B Q u v : K[X]) : Prop where
  nonzero : h ≠ 0
  size : h.natDegree = n+1
  long : 101*(n+6)/200 ≤ j
  top : j ≤ n
  half : 2*k ≤ n
  monB : -B ∈ mon (n-j)
  monQ : Q ∈ mon k
  cop : IsCoprime B Q
  copH : IsCoprime (B*Q) h
  first : u + Q*X^(j-k) ∈ mon (j+1)
  next : v + B*X^(j-k) ∈ mon (n-k)
  rel : Q*v = h + B*u

lemma Frame.dpos (g : Frame n j k h B Q u v) : 0 < j-k := by
  have := g.long
  have := g.half
  omega

lemma Frame.bdeg (g : Frame n j k h B Q u v) : B.natDegree = n-j := by
  simpa using (mem_mon_iff.mp g.monB).2

lemma Frame.bn (g : Frame n j k h B Q u v) : B ≠ 0 := by
  simpa using (mem_mon_iff.mp g.monB).1.ne_zero

lemma Frame.param (g : Frame n j k h B Q u v) :
    (∀ W ∈ mon (j-k), u + Q*W ∈ mon (j+1) ∧ v+B*W ∈ mon (n-k) ∧
      B*(u+Q*W)+h = Q*(v+B*W)) ∧
    (∀ C ∈ mon (j+1), ∀ Z ∈ mon (n-k), B*C+h=Q*Z →
      ∃ W : K[X], W ∈ mon (j-k) ∧ C = u+Q*W ∧ Z = v+B*W) ∧
    IsCoprime u Q ∧ IsCoprime v B := by
  obtain ⟨qm,qd⟩ := mem_mon_iff.mp g.monQ
  have hd := g.dpos
  have hj := g.top
  have bd := g.bdeg
  have hv := g.rel
  let R : K[X] := X^(j-k)
  have hr : R ∈ mon (j-k) := mem_mon_iff.mpr ⟨monic_X_pow _,natDegree_X_pow _⟩
  refine ⟨?_,?_,?_⟩
  · intro W hw
    have he : W-R = 0 ∨ (W-R).natDegree < j-k := by
      by_cases he : W-R=0
      · exact Or.inl he
      · exact Or.inr (diff_small hw hr he)
    have H {P : K[X]} {m : ℕ} (hm : P.natDegree + (j-k) ≤ m) :
        P*(W-R) = 0 ∨ (P*(W-R)).natDegree < m := by
      rcases he with he|he
      · left; rw [he,mul_zero]
      · right; exact (natDegree_mul_le).trans_lt (by omega)
    refine ⟨?_,?_,by linear_combination -hv⟩
    · rw [show u + Q*W = Q*(W-R) + (u+Q*R) by ring]
      exact FqtPellet.shift_mon g.first (H (by omega))
    · rw [show v + B*W = B*(W-R) + (v+B*R) by ring]
      exact FqtPellet.shift_mon g.next (H (by omega))
  · intro C _ Z hz he
    have hw : Q ∣ C - u := g.cop.symm.dvd_of_dvd_mul_left
      ⟨Z-v, by linear_combination he + hv⟩
    obtain ⟨W,hW⟩ := hw
    have hC : C = u + Q*W := by rw [← hW]; ring
    have hZ : Z = v + B*W := by
      apply mul_left_cancel₀ qm.ne_zero
      linear_combination -he - hv + B*hW
    refine ⟨W,?_,hC,hZ⟩
    by_cases he' : W-R = 0
    · rwa [sub_eq_zero.mp he']
    have eq : Z - (v+B*R) = B*(W-R) := by rw [hZ];ring
    have hsmall := diff_small hz g.next (by rw [eq]; exact mul_ne_zero g.bn he')
    rw [eq,natDegree_mul g.bn he'] at hsmall
    have hm := FqtPellet.shift_mon hr (Or.inr (show (W-R).natDegree < j-k by omega))
    rwa [sub_add_cancel] at hm
  · obtain ⟨hb',hq'⟩ := IsCoprime.mul_left_iff.mp g.copH
    have hc1 := hq'.symm.add_mul_left_left (-v)
    have hc2 := hb'.symm.add_mul_left_left u
    rw [mul_neg,hv,show h + -(h + B * u) = -(B*u) by ring, IsCoprime.neg_left_iff,
      IsCoprime.mul_left_iff] at hc1
    rw [← hv,IsCoprime.mul_left_iff] at hc2
    exact ⟨hc1.2,hc2.2⟩

end
end PolyGold
/- Adapted for unequal degrees from TgfqtLong.DivisorSums in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof hiding Frame Fit
open TgfqtLongProof.Shift FqtPellet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j k d m : ℕ} {A a W h B Q u v r s D D' : K[X]}

structure Fit (A a : K[X]) (d m : ℕ) : Prop where
  monic : A.Monic ∨ (-A).Monic
  cop : IsCoprime a A
  bound : a.natDegree ≤ A.natDegree + d + 1
  dim : 0 < m
  eval : ∀ W ∈ mon d, a+A*W ∈ mon m

lemma Frame.fits (g : Frame n j k h B Q u v) :
    Fit Q u (j-k) (j+1) ∧ Fit B v (j-k) (n-k) := by
  have hp := g.dpos
  have hj := g.top
  have hq := (mem_mon_iff.mp g.monQ).2
  have hb := g.bdeg
  have grow {A a : K[X]} {t : ℕ} (hz : a+A*X^(j-k) ∈ mon t)
      (ht : t ≤ A.natDegree+(j-k)+1) : a.natDegree ≤ A.natDegree+(j-k)+1 := by
    have he := (mem_mon_iff.mp hz).2
    have hh := natDegree_sub_le (a+A*X^(j-k)) (A*X^(j-k))
    rw [add_sub_cancel_right,he] at hh
    exact hh.trans (max_le ht (natDegree_mul_le.trans (by rw [natDegree_X_pow];omega)))
  exact ⟨⟨Or.inl (mem_mon_iff.mp g.monQ).1,g.param.2.2.1,grow g.first (by omega),
    by omega,fun W hw => (g.param.1 W hw).1⟩,⟨Or.inr (mem_mon_iff.mp g.monB).1,
    g.param.2.2.2,grow g.next (by omega),by omega,fun W hw => (g.param.1 W hw).2.1⟩⟩

lemma Fit.degree_D (hf : Fit A a d m) {r : K[X]} (hr : r ∈ mon d) :
    (DerSigns.D A a r.derivative).natDegree ≤ d + 2*A.natDegree := by
  have hy : r.derivative ∈ low d := by
    rw [mem_low_iff_degree_lt,← (mem_mon_iff.mp hr).2]
    exact (degree_derivative_lt (mem_mon_iff.mp hr).1.ne_zero).trans_eq
      (degree_eq_natDegree (mem_mon_iff.mp hr).1.ne_zero)
  exact (DerSigns.add_deg_bound hf.bound hy).trans (by omega)

theorem Fit.zero (ho : Odd (Fintype.card K)) (hf : Fit A a d m) (hW : W ∈ mon d)
    (hz : DerSigns.D A a W.derivative = 0) : mob (a+A*W) = 0 := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp (hf.eval W hW)
  have hn : 1 ≤ (a+A*W).natDegree := by rw [hd]; exact hf.dim
  have h0 := FqtPellet.deriv_zero ho hm (hf.cop.add_mul_left_left W) hn
    ((derivative_rel A a W).trans hz)
  rw [mob_pellet,h0,Int.cast_zero]

theorem Fit.prod (ho : Odd (Fintype.card K)) (hf : Fit A a d m)
    (hr : r ∈ mon d) (hd : D ≠ 0) (he : D = DerSigns.D A a r.derivative)
    {c : K[X] → K[X]} (hc : good D A r a c) (hs : s ∈ low (width K d)) :
    mob (a + A*(r+s^ringChar K)) =
      (constantPart A a r D m : ℝ) * factors D A c s := by
  obtain ⟨hw,hy⟩ := mem_sel.mp (fiber_mem hr hs)
  obtain ⟨hm,hm'⟩ := mem_mon_iff.mp (hf.eval _ hw)
  have hr' := (mem_mon_iff.mp (hf.eval _ hr)).2
  have ht := FqtPellet.add_nonzero (r:=r) (s:=s) ho hf.monic (mem_mon_iff.mp (hf.eval r hr)).1 hf.cop
  dsimp only at ht
  rw [derivative_rel, hy, ← he, hm'] at ht
  have hEq := ht hm hr' hd c hc
  rw [mob_pellet,hEq]
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_pow,constantPart,factors,TgfqtLongProof.factor]

theorem Frame.marks (g : Frame n j k h B Q u v)
    (hd : D ≠ 0) (hd' : D' ≠ 0) (h₁ : D.natDegree ≤ j-k+2*Q.natDegree)
    (h₂ : D'.natDegree ≤ j-k+2*B.natDegree) :
    weighted (allSet D D' Q B h) (marks D D' Q B h) < 3*(n+1) := by
  have hdQ := (mem_mon_iff.mp g.monQ).2
  have hdB := g.bdeg
  have hj := g.top
  have hh := g.size
  have hk := g.dpos
  exact (marks_degree hd hd' g.nonzero Q B).trans_lt (by omega)
theorem Frame.vanish (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {y : K[X]} (hd : DerSigns.D Q u y = 0 ∨ secondD two B v y = 0) :
    fiberTotal (j-k) (U two B Q u v h) y = 0 := by
  apply sum_eq_zero
  intro W hw
  obtain ⟨hW,rfl⟩ := mem_sel.mp hw
  rw [U]
  rcases hd with h₁|h₂
  · simp [g.fits.1.zero ho hW h₁]
  · cases two with
    | false => simp [secondD] at h₂
    | true =>
      have he : DerSigns.D B v W.derivative = 0 := h₂
      simp [g.fits.2.zero ho hW he]

theorem Frame.deg_second (g : Frame n j k h B Q u v) (two : Bool) (hr : r ∈ mon (j-k)) :
    (secondD two B v r.derivative).natDegree ≤ j-k+2*B.natDegree := by
  cases two
  · simp [secondD]
  · exact g.fits.2.degree_D hr

theorem Frame.second_part (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative)
    {b : K[X] → K[X]} (hb : good D' B r v b) :
    ∃ β : ℝ, |β| ≤ 1 ∧ ∀ x ∈ low (width K (j-k)),
      (if two then mob (v + B*(r+x^ringChar K)) else 1) = β * factors D' B b x := by
  cases two
  · refine ⟨1,by norm_num,fun x _ => ?_⟩
    simp [he',secondD,factors_one]
  · refine ⟨_,constant_bound ho hd' B v r (n-k),fun x hx => ?_⟩
    exact g.fits.2.prod ho hr hd' he' hb hx

theorem Frame.rep (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd : D ≠ 0) (he : D = DerSigns.D Q u r.derivative)
    (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative) :
    ∃ (c b : K[X] → K[X]) (γ : ℝ), good D Q r u c ∧ good D' B r v b ∧ |γ| ≤ 1 ∧
      ∀ x ∈ low (width K (j-k)),
      U two B Q u v h (r+x^ringChar K) =
      γ * value (allSet D D' Q B h) (signedAt D D' Q B h c b) x := by
  have hq := (IsCoprime.mul_left_iff.mp g.copH).2
  obtain ⟨c,hc,hc'⟩ := combined_shift hd g.nonzero hq r u
  obtain ⟨b,hb⟩ := good_exists hd' B r v
  obtain ⟨β,hβ,hβ'⟩ := g.second_part ho two hr hd' he' hb
  let α : ℝ := (constantPart Q u r D (j+1) : ℝ)
  have hα : |α| ≤ 1 := constant_bound ho hd Q u r _
  refine ⟨c,b,α*β,hc,hb,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα).trans hβ
  intro x hx
  have hh := holes_eq g.nonzero hq hc' x
  have h₁ := g.fits.1.prod ho hr hd he hc hx
  have h₂ := hβ' x hx
  rw [U,value,all_prod,← hh,h₁,h₂]
  unfold α
  split <;> ring

theorem Frame.witness (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd : D ≠ 0) (he : D = DerSigns.D Q u r.derivative)
    (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative) :
    let t := width K (j-k)
    let S := allSet D D' Q B h
    ∃ (s : K[X] → ℕ) (z : K[X] → K[X] → ℝ),
      Inputs t S (TgfqtLongProof.marks D D' Q B h) s z ∧
      |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      (Fintype.card K : ℝ)^t * (DerSigns.mass Q u h r.derivative + err t S z) := by
  intro t S
  obtain ⟨c,b,γ,hc,hb,hγ,hval⟩ := g.rep ho two hr hd he hd' he'
  obtain ⟨s,hs,hs'⟩ := all_marked hd g.rel hc hb
  have hn := all_nice hd hd' g.nonzero Q B
  let z := signedAt D D' Q B h c b
  have hm := g.marks hd hd' (he.symm ▸ g.fits.1.degree_D hr)
    (he'.symm ▸ g.deg_second two hr)
  have hw := tail_width (show n+1 < 200*(j-k) by have := g.long; have := g.half; omega)
    (CharP.char_is_prime K (ringChar K)).pos hm
  refine ⟨s,z,⟨hw.1,hn,fun _ hp => marks_pos hp,hs,hw.2⟩,?_⟩
  have ht : activeSet D Q h ⊆ S := fun _ hp =>
    mem_union_left _ (mem_union_left _ (active_mem hp).1)
  have hprod : |∏ P ∈ S, avg P.natDegree (z P)| ≤ DerSigns.mass Q u h r.derivative := by
    rw [DerSigns.mass, DerSigns.rad, ← he, active_degree hd]
    exact complete_bound ho hn hs ht hs'
  apply (unnorm hr hγ hval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |avg t (value S z)| ≤ _
  let a := avg t (value S z)
  let b' := ∏ P ∈ S, avg P.natDegree (z P)
  change |a| ≤ DerSigns.mass Q u h r.derivative + |a-b'|
  exact (show |a| ≤ |b'| + |a-b'| by
    simpa only [add_sub_cancel] using abs_add_le b' (a-b')).trans
      (add_le_add_left hprod _)

theorem Frame.fiber_bound (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound K ε E)
    (hr : r ∈ mon (j-k)) (hd : DerSigns.D Q u r.derivative ≠ 0) :
    |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      fiberCap h Q u r.derivative (j-k) ε E := by
  by_cases he : secondD two B v r.derivative = 0
  · rw [g.vanish ho two (Or.inr he),abs_zero]
    unfold fiberCap DerSigns.mass
    dsimp only
    positivity
  obtain ⟨s,z,hi,hb⟩ := g.witness ho two hr hd rfl he rfl
  apply hb.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hs _ _ _ _ _ hi) _) (by positivity)

theorem Frame.accumulate (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E)
    (hf : ∀ r ∈ mon (j-k), DerSigns.D Q u r.derivative ≠ 0 →
        |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
          fiberCap h Q u r.derivative (j-k) ε E) :
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E := by
  have hu := g.fits.1.bound
  have hmass := DerSigns.add_mass_bound (j-k) (mem_mon_iff.mp g.monQ).1 g.nonzero hu
  apply FqtGauss.sum_fibers K _ _ _ _ ε (fun y => by unfold DerSigns.mass; positivity)
    hmass _ E hE
  · exact fun _ _ hz => g.vanish ho two (Or.inl hz)
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact hf r hr

theorem Frame.sum_bound (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound K ε E) :
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E :=
  g.accumulate ho two hE fun _ hr hd => g.fiber_bound ho two hE hs hr hd

end
end PolyGold
/- Adapted for unequal degrees from TgfqtLong.DivisorSums in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof hiding Frame Fit cell
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j k : ℕ} {B Q h u v : K[X]} {ε E : ℝ}

def addTerm (n : ℕ) (h : K[X]) (j : ℕ) : ℝ :=
  (j:ℝ) * ∑ C ∈ units j h, mob C *
    ∑ b ∈ units (n+1-j) h, if h-C*b ∈ mon n then mang (h-C*b) else 0

def cell (n j k : ℕ) (h B Q : K[X]) : ℝ :=
  ∑ C ∈ units (j+1) h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then mob C * weight n k Q Z else 0

theorem Frame.change_sum (g : Frame n j k h B Q u v) (f : K[X] → K[X] → ℝ) :
    (∑ C ∈ units (j+1) h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then f C Z else 0) =
    ∑ W ∈ mon (j-k), if IsCoprime (u+Q*W) h then f (u+Q*W) (v+B*W) else 0 := by
  let X := (units (j+1) h ×ˢ mon (n-k)).filter (fun p => B*p.1+h = Q*p.2)
  have he : (∑ p ∈ X, f p.1 p.2) =
      ∑ C ∈ units (j+1) h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then f C Z else 0 := by
    unfold X
    rw [sum_filter, sum_product]
  rw [← he,← sum_filter]
  symm
  apply sum_bij (fun W _ => (u+Q*W,v+B*W))
  · intro W hw
    obtain ⟨hW,hc⟩ := mem_filter.mp hw
    obtain ⟨hc',hz,he⟩ := g.param.1 W hW
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sel.mpr ⟨hc',hc⟩,hz⟩,he⟩
  · intro W _ Y _ he
    exact mul_left_cancel₀ (mem_mon_iff.mp g.monQ).1.ne_zero
      (add_left_cancel (congrArg Prod.fst he))
  · rintro ⟨C,Z⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hc := mem_sel.mp (mem_product.mp hp).1
    obtain ⟨W,hW,hc',hz⟩ := g.param.2.1 C hc.1 Z (mem_product.mp hp).2 he
    refine ⟨W,mem_filter.mpr ⟨hW,?_⟩,Prod.ext hc'.symm hz.symm⟩
    rw [← hc']
    exact hc.2
  · intros; rfl

theorem Frame.cell_eq (g : Frame n j k h B Q u v) :
    cell n j k h B Q =
    (k:ℝ) * mob Q * (∑ W ∈ mon (j-k), U false B Q u v h W) +
    (if 2*k < n then ((n-k:ℕ):ℝ) else 0) * ∑ W ∈ mon (j-k), U true B Q u v h W := by
  rw [cell, g.change_sum (fun C Z => mob C * weight n k Q Z),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun W _ => ?_
  by_cases hl : 2*k < n <;> by_cases hc : IsCoprime (u+Q*W) h <;>
    simp [U,weight,hc,hl] <;> ring

theorem Frame.cell_bound (g : Frame n j k h B Q u v) (ho : Odd (Fintype.card K)) (hE : 0 ≤ E) (hs : ShortBound K ε E) :
    |cell n j k h B Q| ≤ (n:ℝ) * upper n (j-k) Q h ε E := by
  have hk := g.half
  have h0 := g.dpos
  have hn := g.top
  have hq := (mem_mon_iff.mp g.monQ).2
  have hb (two : Bool) := (g.sum_bound ho two hE hs).trans
    (cap_le (n:=n) (by omega))
  have h1 : |(k:ℝ) * mob Q| ≤ k := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (abs_mob_le Q)
  have h2 : |(if 2*k < n then ((n-k:ℕ):ℝ) else 0)| ≤ (n:ℝ)-k := by
    rw [← Nat.cast_sub (by omega)]
    split <;> simp
  rw [g.cell_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (if 2*k < n then ((n-k:ℕ):ℝ) else 0)]
  apply (add_le_add (mul_le_mul h1 (hb false) (abs_nonneg _) (by positivity))
    (mul_le_mul h2 (hb true) (abs_nonneg _) ((abs_nonneg _).trans h2))).trans
  exact le_of_eq (by ring)


lemma cell_limit (ho : Odd (Fintype.card K)) (hE : 0 ≤ E) (hs : ShortBound K ε E)
    (hh : h ≠ 0) (hd : h.natDegree = n+1)
    (hl : 101*(n+6)/200 ≤ j) (ht : j ≤ n) (hk : 2*k ≤ n)
    (hB : B ∈ units (n-j) h) (hQ : Q ∈ mon k) :
    |cell n j k h (-B) Q| ≤ (n:ℝ) * upper n (j-k) Q h ε E := by
  by_cases hex : ∃ C ∈ units (j+1) h, ∃ Z ∈ mon (n-k), -B*C+h=Q*Z
  · obtain ⟨C,hC,Z,hZ,he⟩ := hex
    have hb' : IsCoprime (-B) h := by rw [IsCoprime.neg_left_iff];exact (mem_units.mp hB).2
    have hc := cp_needed hb'
      (mem_units.mp hC).2 he
    let R : K[X] := X^(j-k)
    have g : Frame n j k h (-B) Q (C-Q*R) (Z- -B*R) :=
      ⟨hh,hd,hl,ht,hk,by rw [neg_neg]; exact (mem_sel.mp hB).1,hQ,hc.1,hc.2,
        by unfold R; rw [sub_add_cancel];exact (mem_sel.mp hC).1,
        by unfold R; rw [sub_add_cancel];exact hZ,
        by linear_combination -he⟩
    exact g.cell_bound ho hE hs
  · have he : cell n j k h (-B) Q = 0 :=
      sum_eq_zero fun C hC => sum_eq_zero fun Z hZ => ite_eq_right
        (fun h => hex ⟨C,hC,Z,hZ,h⟩)
    rw [he,abs_zero]
    exact mul_nonneg (by positivity) (upper_nn hE)
theorem term_cells (hj : j ≤ n) (hh : h ∈ mon (n+1)) :
    addTerm n h (j+1) =
      -(((j+1:ℕ):ℝ) * ∑ k ∈ Icc 0 (n/2), ∑ B ∈ units (n-j) h, ∑ Q ∈ mon k, cell n j k h (-B) Q) := by
  let G (C B : K[X]) (k : ℕ) (Q Z : K[X]) :=
    if -B*C+h = Q*Z then mob C * weight n k Q Z else 0
  have hc (C) (hC : C ∈ units (j+1) h) (B) (hB : B ∈ units (n-j) h) :
      mob C * (if h-C*B ∈ mon n then mang (h-C*B) else 0) =
      -(∑ k ∈ Icc 0 (n/2), ∑ Q ∈ mon k, ∑ Z ∈ mon (n-k), G C B k Q Z) := by
    have eq : -B*C+h = h-C*B := by ring
    by_cases hf : h-C*B ∈ mon n
    · rw [ite_eq_left hf,mang_pairs hf,mul_neg]
      simp only [G,eq,mul_sum,mul_ite,mul_zero]
    · rw [ite_eq_right hf,mul_zero,eq_comm,neg_eq_zero]
      refine sum_eq_zero fun k hk => sum_eq_zero fun Q hQ => sum_eq_zero fun Z hZ => ite_eq_right ?_
      intro hbad
      apply hf
      rw [← eq,hbad]
      obtain ⟨qm,qd⟩ := mem_mon_iff.mp hQ
      obtain ⟨zm,zd⟩ := mem_mon_iff.mp hZ
      exact mem_mon_iff.mpr ⟨qm.mul zm,by
        rw [natDegree_mul qm.ne_zero zm.ne_zero,qd,zd]
        have := (mem_Icc.mp hk).2
        omega⟩
  rw [addTerm, show n+1-(j+1)=n-j by omega,← mul_neg]
  congr 1
  simp only [mul_sum]
  rw [sum_congr rfl (fun C hC => sum_congr rfl (fun B hB => hc C hC B hB))]
  simp only [sum_neg_distrib]
  congr 1
  rw [sum_comm (s:=units (j+1) h)]
  have hB (B : K[X]) :
      (∑ C ∈ units (j+1) h, ∑ i ∈ Icc 0 (n/2), ∑ Q ∈ mon i, ∑ Z ∈ mon (n-i), G C B i Q Z) =
      ∑ i ∈ Icc 0 (n/2), ∑ Q ∈ mon i, cell n j i h (-B) Q := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hB]
  exact sum_comm

lemma term_bound (ho : Odd (Fintype.card K)) (hE : 0 ≤ E) (hs : ShortBound K ε E)
    (hh : h ∈ mon (n+1)) (hj : j ∈ Icc (101*(n+6)/200) n) :
    |addTerm n h (j+1)| ≤ 2 * ∑ k ∈ Icc 0 (n/2), ∑ _B ∈ mon (F:=K) (n-j),
      ∑ Q ∈ mon k, (j:ℝ)*n*upper n (j-k) Q h ε E := by
  obtain ⟨hl,ht⟩ := mem_Icc.mp hj
  rw [term_cells ht hh,abs_neg,abs_mul,Nat.abs_cast]
  have hj2 : ((j+1:ℕ):ℝ) ≤ 2*j := by exact_mod_cast (show j+1 ≤ 2*j by omega)
  refine (mul_le_mul hj2 (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := (mem_Icc.mp hk).2
  have hb : units (n-j) h ⊆ mon (n-j) := fun _ hx => (mem_sel.mp hx).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hb (fun B _ _ =>
    sum_nonneg fun Q _ => mul_nonneg (by positivity) (upper_nn hE)))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun B hB => ?_
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact cell_limit ho hE hs (mem_mon_iff.mp hh).1.ne_zero (mem_mon_iff.mp hh).2
    hl ht (by omega) hB hQ

lemma long_add (ho : Odd (Fintype.card K)) (hp : 3 ≤ ringChar K)
    (he : 0 < ε) (hE : 0 < E) (hs : ShortBound K ε E) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (n : ℕ) (h : K[X]), 1 ≤ n → h ∈ mon (n+1) →
      |∑ j ∈ Icc (101*(n+6)/200) n, addTerm n h (j+1)| ≤
      C*(n:ℝ)^4*(Fintype.card K:ℝ)^((1-a)*n) := by
  let M : ℝ := ((2*(Fintype.card K)^5000:ℕ):ℝ) + 1
  have hlo (n k : ℕ) (_hn : 1 ≤ n) (hk : k ≤ n/2) (h : K[X])
      (hh : h ∈ mon (n+1)) (Q : K[X]) (hq : Q ∈ mon k) :
      (((primes (Q*h)).card+(primes Q).card : ℕ):ℝ) ≤ M+(n:ℝ)/2400 := by
    obtain ⟨hm,hd⟩ := mem_mon_iff.mp hh
    obtain ⟨qm,qd⟩ := mem_mon_iff.mp hq
    have hb := FqtGauss.omega_bound (n:=n+2) qm.ne_zero hm.ne_zero (by omega) (by omega)
    rw [Nat.cast_add n,Nat.cast_ofNat] at hb
    unfold M
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨a,C,ha,hC,hb⟩ := FqtDerivativeTail.long_sum_bound (mon (F:=K)) (Fintype.card K)
    (ringChar K) (fun Q h => (primes (Q*h)).card+(primes Q).card)
    (fun n h => h ∈ mon (n+1)) Fintype.one_lt_card hp M card_mon hlo ε (coef K) E he (coef_pos K) hE
  refine ⟨a,2*C,ha,by positivity,?_⟩
  intro n h hn hh
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun j hj => term_bound ho hE.le hs hh hj)).trans ?_)
  rw [← mul_sum, mul_assoc 2 C, mul_assoc 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (hb n hn h hh)
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_Icc.mpr (by have := mem_Icc.mp hj; omega))
    (fun j _ _ => sum_nonneg fun k _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (upper_nn hE.le))

end
end PolyGold
end

section



/- Adapted for unequal degrees from TgfqtDrop, TgfqtSplit in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/

open UniqueFactorizationMonoid Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j : ℕ} {f h c : K[X]}

def ap (n : ℕ) (c h : K[X]) : ℝ :=
  ∑ f ∈ units n h, if c ∣ f-h then mang f else 0

lemma back (hh : h ∈ mon (n+1)) (hf : f ∈ mon n) : h-f ∈ mon (n+1) := by
  rw [sub_eq_neg_add]
  exact FqtPellet.shift_mon hh (Or.inr (by rw [natDegree_neg,(mem_mon_iff.mp hf).2];omega))

lemma cpm : IsCoprime (h-f) h ↔ IsCoprime f h := by
  have he : h-f = -f + h*1 := by ring
  rw [he]
  constructor
  · intro hh
    have hn : IsCoprime (-f) h := hh.of_add_mul_left_left
    rwa [IsCoprime.neg_left_iff] at hn
  · intro hh
    have hn : IsCoprime (-f) h := by rwa [IsCoprime.neg_left_iff]
    exact hn.add_mul_left_left _

lemma dv : c ∣ f-h ↔ c ∣ h-f := dvd_sub_comm

lemma unit_eq (n : ℕ) (h : K[X]) : units n h = TGS.good n h := by
  ext
  rw [mem_units,TGS.in_good]

lemma ap_eq (hh : h ∈ mon (n+1)) :
    ap n c h = ∑ G ∈ units (n+1) h,
      if c ∣ G then (if h-G ∈ mon n then mang (h-G) else 0) else 0 := by
  let F := fun G : K[X] => if c ∣ G then (if h-G ∈ mon n then mang (h-G) else 0) else 0
  trans ∑ G ∈ (units (n+1) h).filter (fun G => h-G ∈ mon n), F G
  · refine sum_bij (fun f _ => h-f) ?_ ?_ ?_ ?_
    · intro f hf
      have hm := (mem_sel.mp hf).1
      exact mem_filter.mpr ⟨mem_sel.mpr ⟨back hh hm,cpm.mpr (mem_units.mp hf).2⟩,
        by rwa [sub_sub_cancel]⟩
    · intro x _ y _ he
      exact sub_right_injective he
    · intro G hG
      obtain ⟨hG,hm⟩ := mem_filter.mp hG
      exact ⟨h-G,mem_sel.mpr ⟨hm,cpm.mpr (mem_units.mp hG).2⟩,sub_sub_cancel _ _⟩
    · intro f hf
      unfold F
      rw [sub_sub_cancel,ite_eq_left (mem_sel.mp hf).1,dv]
  · apply sum_subset (filter_subset _ _)
    intro G hg hn
    have hn' : h-G ∉ mon n := fun h' => hn (mem_filter.mpr ⟨hg,h'⟩)
    simp [F,hn']

lemma row_ap (hh : h ∈ mon (n+1)) (hj : j ≤ n+1) (hc : c ∈ units j h) :
    (∑ b ∈ units (n+1-j) h, if h-c*b ∈ mon n then mang (h-c*b) else 0) =
      ap n c h := by
  rw [ap_eq hh, ← sum_filter (s := units (n+1) h)]
  obtain ⟨⟨mc,dc⟩,cp⟩ := mem_units.mp hc
  refine sum_bij (fun b _ => c*b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨⟨mb,db⟩,bp⟩ := mem_units.mp hb
    exact mem_filter.mpr ⟨mem_units.mpr ⟨⟨mc.mul mb, by
      rw [mc.natDegree_mul mb,dc,db,Nat.add_sub_of_le hj]⟩,cp.mul_left bp⟩, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => mul_left_cancel₀ mc.ne_zero e
  · intro f hf
    obtain ⟨hf,b,rfl⟩ := mem_filter.mp hf
    obtain ⟨⟨mf,df⟩,fp⟩ := mem_units.mp hf
    have mb := mc.of_mul_monic_left mf
    rw [mc.natDegree_mul mb,dc] at df
    exact ⟨b,mem_units.mpr ⟨⟨mb,by omega⟩,fp.of_mul_left_right⟩,rfl⟩

lemma missing (hh : h ∈ mon (n+1)) :
    (∑ f ∈ mon n, if ¬ IsCoprime f h then mang f else 0) < (n:ℝ)+2 := by
  have hn : h.natDegree < n+2 := by rw [(mem_mon_iff.mp hh).2];omega
  have hnz := (mem_mon_iff.mp hh).1.ne_zero
  let S := (normalizedFactors h).toFinset
  have mem (P : Polynomial K) : P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ h :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hnz)
  have bound : (∑ P ∈ S, (P.natDegree : ℝ)) < (n:ℝ)+2 := by
    have hd : (∏ P ∈ S, P) ∣ h := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
        (prod_normalizedFactors hnz).dvd
    have ht := (natDegree_le_of_dvd hd hnz).trans_lt hn
    rw [natDegree_prod_of_monic _ _ (fun P hP => ((mem P).mp hP).2.1)] at ht
    exact_mod_cast ht

  let B := fun (b P : K[X]) =>
    P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ b = P^a
  have row (b : K[X]) (hmn : b ∈ mon n) :
      (if ¬ IsCoprime b h then mang b else 0) =
      ∑ P ∈ S, if ¬ IsCoprime b h ∧ b.natDegree = n ∧ B b P then (P.natDegree : ℝ) else 0 := by
    by_cases hb : ¬ IsCoprime b h
    · simp only [hb, (mem_mon_iff.mp hmn).2, not_false_eq_true, ite_true, true_and]
      change (∑ᶠ P, if B b P then (P.natDegree : ℝ) else 0) = _
      apply finsum_eq_sum_of_support_subset
      intro P hP
      have ht : B b P := by
        by_contra ht
        exact hP (ite_eq_right ht)
      obtain ⟨hm, hi, a, _, he⟩ := ht
      refine (mem P).mpr ⟨hi, hm, hi.dvd_iff_not_isCoprime.mpr ?_⟩
      intro hc
      exact hb (he.symm ▸ hc.pow_left)
    · simp only [hb,ite_false,false_and,sum_const_zero]
  rw [sum_congr rfl (fun b hb => row b hb),sum_comm]
  refine lt_of_le_of_lt (sum_le_sum ?_) bound
  intro P hP
  apply Conjectures.Goldbach.TgfqtDrop_aux.single_bound _ _ _ (by positivity)
  rintro b c ⟨_, he, _, hi, a, _, e⟩ ⟨_, hf, _, _, d, _, f⟩
  rw [e,natDegree_pow] at he
  rw [f,natDegree_pow] at hf
  have had := Nat.eq_of_mul_eq_mul_right hi.natDegree_pos (he.trans hf.symm)
  subst d
  exact e.trans f.symm

lemma ap_error (hh : h ∈ mon (n+1)) :
    |(∑ᶠ f : K[X], if (f.Monic ∧ f.natDegree = n) ∧ c ∣ f-h then mang f else 0)
       - ap n c h| ≤ (n:ℝ)+2 := by
  have hnon (f : K[X]) : 0 ≤ mang f := by
    unfold mang
    rw [finsum_def]
    split
    · exact sum_nonneg fun _ _ => by split <;> positivity
    · exact le_rfl
  rw [finsum_eq_sum_of_support_subset _ (s := mon n)]
  · rw [ap,units,sel,sum_filter,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (missing hh).le)
    intro f hf
    have hm := mem_mon_iff.mp hf
    by_cases ha : IsCoprime f h <;> by_cases hd : c ∣ f-h <;>
      simp [hm,ha,hd,hnon,abs_of_nonneg (hnon f)]
  · intro f hf
    refine mem_mon_iff.mpr ?_
    by_contra hn
    exact hf (ite_eq_right (fun h => hn h.1))
end
end PolyGold
/- Adapted for unequal degrees from TgfqtMainTerm in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/

section
open Polynomial Finset Filter TgfqtM
open scoped Classical
namespace PolyGold
noncomputable section
variable {K : Type} [Field K] [Fintype K]

lemma local_sum (hq : 128 ≤ q K) (h : K[X]) (hh : h ≠ 0) :
    Summable (fun p => localF h p - 1) := by
  apply Summable.of_norm
  apply summable_of_sum_le (c := h.natDegree + (8:ℝ)) (fun i => norm_nonneg _)
  intro u
  have hv : Valid (u.filter Good) := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ (bsum hq hv h hh)
  rw [← sum_filter_of_ne (s := u) (p := Good) (by
    intro p _ hn
    by_contra he
    simp [localF,he] at hn)]
  apply sum_le_sum
  intro p hp
  have hg := hv p hp
  have hr := hr128 hq hg
  have hr' : 0 < q K ^ p.natDegree - 1 := by linarith
  have hq' := qp K
  rw [Real.norm_eq_abs, localF, if_pos hg, fac, add_sub_cancel_left, abs_div, abs_of_pos hr', b]
  have he : (1:ℝ) ≤ 64 ^ p.natDegree := one_le_pow₀ (by norm_num)
  rw [div_eq_mul_one_div, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [z, ← mul_div_assoc, div_le_div_iff₀ hr' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right he hr'.le]

lemma positive_min (hq : 128 ≤ q K) (h p : K[X]) :
    0 < localF (1 : K[X]) p ∧ localF (1 : K[X]) p ≤ localF h p := by
  rw [← factor_eq hq,← factor_eq hq]
  by_cases hp : Good p
  · have hr := hr128 hq hp
    have hr' : 1 < q K ^ p.natDegree - 1 := by linarith
    have hp1 : ¬ p ∣ (1:K[X]) := fun h => hp.2.not_isUnit (isUnit_of_dvd_one h)
    unfold Good at hp
    rw [if_pos hp,if_neg hp1,if_pos hp]
    have hh := one_lt_pow₀ hr' (by decide : (2:ℕ) ≠ 0)
    refine ⟨sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (q K ^ p.natDegree - 1)^2)).mpr
      (by linarith)),?_⟩
    split
    · refine (sub_le_self _ (by positivity : 0 ≤ 1 / (q K ^ p.natDegree - 1)^2)).trans ?_
      exact (le_div_iff₀ (by linarith : 0 < q K ^ p.natDegree - 1)).mpr (by linarith)
    · exact le_rfl
  · unfold Good at hp
    simp [hp]

lemma lower_product (hq : 128 ≤ q K) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : K[X], h ≠ 0 → c ≤ ∏' p, localF h p := by
  let e := (1 : K[X])
  have ht : Summable fun p => Real.log (localF e p) := by
    refine (Real.summable_log_one_add_of_summable (local_sum hq e one_ne_zero)).congr ?_
    intro p
    rw [show 1 + (localF e p - 1) = localF e p by ring]
  have hp (p : K[X]) : 0 < localF e p := (positive_min hq e p).1
  refine ⟨∏' p, localF e p,?_,?_⟩
  · rw [← Real.rexp_tsum_eq_tprod hp ht]
    exact Real.exp_pos _
  · intro h hh
    refine le_of_tendsto_of_tendsto (mult hq e one_ne_zero).hasProd (mult hq h hh).hasProd ?_
    exact Eventually.of_forall fun s => Finset.prod_le_prod₀ (fun p _ => (hp p).le)
      (fun p _ => (positive_min hq h p).2)
end
end PolyGold
end

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j : ℕ} {f h c : K[X]}

def corr (n : ℕ) (h : K[X]) :=
  ∑ f ∈ units (n+1) h, mang f * (if h-f ∈ mon n then mang (h-f) else 0)

lemma ap_term (hh : h ∈ mon (n+1)) (hj : j ≤ n+1) :
    addTerm n h j = (j:ℝ) * ∑ c ∈ units j h, mob c * ap n c h := by
  unfold addTerm
  refine congrArg _ (sum_congr rfl fun c hc => ?_)
  rw [row_ap hh hj hc]

lemma total (hh : h ∈ mon (n+1)) :
    (∑ j ∈ range (n+1+1), addTerm n h j) = -corr n h := by
  let w := fun f : K[X] => if h-f ∈ mon n then mang (h-f) else 0
  let e := fun c f : K[X] => (if c ∣ f then (c.natDegree:ℝ) * TGS.mob c else 0) * w f
  trans ∑ j ∈ range (n+1+1), ∑ c ∈ TGS.good j h, ∑ f ∈ units (n+1) h, e c f
  · refine sum_congr rfl fun j hj => ?_
    rw [ap_term hh (Nat.lt_succ_iff.mp (mem_range.mp hj)),unit_eq,mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [ap_eq hh,mul_sum,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    unfold e w
    rw [(TGS.in_good.mp hc).1.2]
    by_cases hf : c ∣ f
    · rw [ite_eq_left hf,ite_eq_left hf,mul_assoc]
      rfl
    · simp [hf]
  rw [TGS.sum_deg (n+1) h (fun c => ∑ f ∈ units (n+1) h, e c f),sum_comm,
    corr,← sum_neg_distrib]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨⟨mf,df⟩,cp⟩ := mem_units.mp hf
  trans ∑ c ∈ TGS.low K (n+1), e c f
  · apply sum_subset (filter_subset _ _)
    intro c hc hn
    have nd : ¬ c ∣ f := by
      rintro ⟨b,rfl⟩
      exact hn (mem_filter.mpr ⟨hc,cp.of_mul_left_left⟩)
    simp [e,nd]
  · unfold e
    rw [← sum_mul,TGS.divisors mf df,neg_mul]
    have hw : TGS.wt f = mang f := by
      unfold TGS.wt mang
      refine finsum_congr fun p => ?_
      split_ifs <;> rfl
    rw [hw]

lemma row_bound (hh : h ∈ mon (n+1)) (hj : j ≤ n+1) {q E : ℝ}
    (hq : q = Fintype.card K) (he : 0 ≤ E)
    (hs : ∀ c ∈ units j h, Squarefree c →
      |ap n c h - q^n / TgfqtM.phi c| ≤ E) :
    |addTerm n h j - q^n * ((j:ℝ)*TgfqtM.slice h j)| ≤ j*(q^j*E) := by
  have hc (c) (hc : c ∈ units j h) :
      |mob c * ap n c h - q^n * (TgfqtM.mu c / TgfqtM.phi c)| ≤ E := by
    change |mob c * ap n c h - q^n * (mob c / TgfqtM.phi c)| ≤ E
    rw [show mob c * ap n c h - q^n * (mob c / TgfqtM.phi c) =
      mob c * (ap n c h - q^n / TgfqtM.phi c) by ring,abs_mul]
    by_cases hsq : Squarefree c
    · have ha : |mob c| = 1 := by simp [mob,hsq,abs_pow]
      rw [ha,one_mul]
      exact hs c hc hsq
    · simpa only [mob,ite_eq_right hsq,abs_zero,zero_mul] using he
  rw [ap_term hh hj,← TgfqtM.slice_eq,TGS.sum_good j h (fun c => TgfqtM.mu c / TgfqtM.phi c),
    ← unit_eq,mul_left_comm (q^n),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),
    mul_sum,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hc).trans ?_)
  have hb : units j h ⊆ mon j := fun f hf => (mem_sel.mp hf).1
  rw [sum_const,nsmul_eq_mul,hq]
  apply mul_le_mul_of_nonneg_right _ he
  exact_mod_cast (card_le_card hb).trans_eq (card_mon _)
end
end PolyGold
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {n j : ℕ} {h : K[X]}

lemma exp_absorb {q d : ℝ} (hq : 1 < q) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (n:ℝ)^4 * q^((1-d)*n) ≤ A * q^((1-d/2)*n) := by
  have hp := zero_lt_one.trans hq
  let x := q ^ (d/2)
  have hx : 1 < x := Real.one_lt_rpow hq (by positivity)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 4 hx).eventually (gt_mem_nhds zero_lt_one))
  let A := max 1 ((N:ℝ)^4)
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨A,zero_lt_one.trans_le ha,fun n => ?_⟩
  have h : (n:ℝ)^4 ≤ A*x^n := by
    have hx1 := one_le_pow₀ hx.le (n := n)
    by_cases hn : N ≤ n
    · exact ((div_lt_iff₀ (zero_lt_one.trans_le hx1)).mp (hN n hn)).le.trans
        (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hx1))
    · have hnn : (n:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hn)
      exact ((pow_le_pow_left₀ (by positivity) hnn 4).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_right (zero_le_one.trans ha) hx1)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q^((1-d)*(n:ℝ)))).trans_eq ?_
  unfold x
  rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  ring_nf

lemma row_control {n j : ℕ} {q B δ d : ℝ} (hq : 1 < q) (hb : 0 < B)
    (hd : 0 < d) (hdδ : d ≤ δ/3) (hd1 : d ≤ 1/3) (hn : 0 < n)
    (hj : j ≤ 51*n/100) :
    (j:ℝ) * (q^j * (B * q^((1-δ) * ((n-j : ℕ):ℝ)) + n)) ≤
      (n:ℝ)^2 * (B+1) * q^((1-d)*n) := by
  have hp := zero_lt_one.trans hq
  have hjn : j ≤ n := by omega
  have hc : 3*(j:ℝ) ≤ 2*n := by exact_mod_cast (show 3*j ≤ 2*n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := by positivity
  have he : q^j * q^((1-δ)*((n-j:ℕ):ℝ)) ≤ q^((1-d)*n) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hp, Nat.cast_sub hjn]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have ht : 0 ≤ δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc ht, mul_le_mul_of_nonneg_right hdδ hn0]
  have he' : q^j ≤ q^((1-d)*n) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_le_mul_of_nonneg_right hd1 hn0]
  rw [mul_add (q^j),mul_left_comm (q^j) B]
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have hB : B ≤ n*B := le_mul_of_one_le_left hb.le hn1
  refine (mul_le_mul hj' (add_le_add (mul_le_mul hB he (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right he' hn0)) (by positivity) hn0).trans_eq ?_
  ring
lemma combine {n : ℕ} (hn : 0 < n) {q a b d B C D u v t s : ℝ}
    (hq : 1 < q) (ha : d ≤ a) (hb : d ≤ b) (hc : 0 < C) (hd : 0 < D)
    (h₁ : |u - q^n*t| ≤ B*(n:ℝ)^4*q^((1-d)*n))
    (h₂ : |v| ≤ C*(n:ℝ)^4*q^((1-a)*n))
    (h₃ : |t+s| ≤ D*q^(-b*n)) :
    |-(u+v) - s*q^n| ≤ (B+C+D)*((n:ℝ)^4*q^((1-d)*n)) := by
  have hp := zero_lt_one.trans hq
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv : |v| ≤ C*(n:ℝ)^4*q^((1-d)*n) := h₂.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (by positivity))) (by positivity))
  have ht : |q^n*(t+s)| ≤ D*(n:ℝ)^4*q^((1-d)*n) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ q^n)]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ q^n)).trans ?_
    rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hp]
    refine mul_le_mul (le_mul_of_one_le_right hd.le (one_le_pow₀ hn1))
      (Real.rpow_le_rpow_of_exponent_le hq.le ?_) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]
  rw [show -(u+v) - s*q^n = -((u-q^n*t)+v+q^n*(t+s)) by ring,abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ hv)) ht).trans_eq ?_)
  ring


def cut (n : ℕ) := 101*(n+6)/200

def Wide (K : Type) [Field K] [Fintype K] [DecidableEq K] (B δ : ℝ) : Prop :=
  let q : ℝ := Fintype.card K
  ∀ (n j : ℕ) (c h : K[X]), 1 ≤ j → j ≤ 51*n/100 →
    (c.Monic ∧ c.natDegree = j) → Squarefree c → IsCoprime h c →
    |(∑ᶠ f : K[X], if (f.Monic ∧ f.natDegree = n) ∧ c ∣ f-h then mang f else 0)
      - q^n / TgfqtM.phi c| ≤ B*q^((1-δ)*((n-j:ℕ):ℝ))

set_option maxHeartbeats 700000 in
lemma first (hh : h ∈ mon (n+1)) (hn : 700 ≤ n) {q B δ d : ℝ}
    (heq : q = Fintype.card K)
    (hq : 1 < q) (hb : 0 < B) (hd0 : 0 < d) (hdδ : d ≤ δ/3) (hd1 : d ≤ 1/3)
    (hd2 : δ < 1/4) (hs : Wide K B δ) :
    |(∑ j ∈ range (cut n + 1), addTerm n h j) -
        q^n * (∑ j ∈ range (cut n + 1), (j:ℝ)*TgfqtM.slice h j)| ≤
          2*(B+2+1)*(n:ℝ)^4*q^((1-d)*n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := zero_lt_one.trans hq
  let R := q^((1-d)*n)
  have hl (j : ℕ) (hj : j ∈ range (cut n + 1)) :
      |addTerm n h j - q^n * ((j:ℝ)*TgfqtM.slice h j)| ≤ (n:ℝ)^2 * (B+2+1) * R := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases hz : j = 0
    · rw [hz,addTerm]
      simp only [Nat.cast_zero,zero_mul,mul_zero,sub_zero,abs_zero]
      unfold R
      positivity
    unfold cut at hj'
    have hjn : j ≤ 51*n/100 := by omega
    refine le_trans ?_ (row_control hq (show 0 < B+2 by positivity) hd0 hdδ hd1 (by omega) hjn)
    apply row_bound hh (by omega) heq (by positivity)
    intro c hc hsq
    have he := hs n j c h (by omega) hjn (mem_units.mp hc).1 hsq (mem_units.mp hc).2.symm
    rw [← heq] at he
    refine (abs_sub_le _ _ _).trans ((add_le_add
      ((abs_sub_comm _ _).trans_le (ap_error (c:=c) hh)) he).trans ?_)
    have h1 : 1 ≤ q^((1-δ)*((n-j:ℕ):ℝ)) :=
      Real.one_le_rpow hq.le (mul_nonneg (by linarith) (by positivity))
    linarith
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hl).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  have hlen : ((cut n+1:ℕ):ℝ) ≤ 2*n := by
    exact_mod_cast (show cut n+1 ≤ 2*n by unfold cut; omega)
  unfold R
  refine (mul_le_mul_of_nonneg_right hlen (by positivity :
    0 ≤ (n:ℝ)^2 * (B+2+1) * q^((1-d)*n))).trans ?_
  have hpow := pow_le_pow_right₀ hn1 (by decide : 3 ≤ 4)
  calc
    _ = 2*(B+2+1)*(n:ℝ)^3*q^((1-d)*n) := by ring
    _ ≤ _ := by gcongr

lemma split_point (hh : h ∈ mon (n+1)) (hn : 700 ≤ n) :
    corr n h = -((∑ j ∈ range (cut n+1), addTerm n h j) +
      ∑ j ∈ Icc (cut n) n, addTerm n h (j+1)) := by
  have he : (∑ j ∈ Icc (cut n) n, addTerm n h (j+1)) =
      ∑ j ∈ Ico (cut n+1) (n+1+1), addTerm n h j := by
    apply sum_bij (fun j _ => j+1)
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_Ico.mpr (by omega)
    · intro i _ j _ he
      omega
    · intro i hi
      have := mem_Ico.mp hi
      exact ⟨i-1,mem_Icc.mpr (by omega),by omega⟩
    · intros; rfl
  rw [he,sum_range_add_sum_Ico _ (show cut n+1 ≤ n+1+1 by unfold cut;omega),total hh,neg_neg]

end
end PolyGold
/- The exceptional sets use TgfqtPowersError (goldbach-proofs, Apache-2.0).
   Here the two degrees differ and the second summand is reflected in h. -/
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof Conjectures.Goldbach.TgfqtPowersError_aux
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Pair (n : ℕ) (h : K[X]) : Prop :=
  ∃ a b, a ∈ mon n ∧ b ∈ mon (n+1) ∧ Irreducible a ∧ Irreducible b ∧ a+b=h

set_option maxHeartbeats 600000 in
lemma few {n : ℕ} (hn : 1 ≤ n) {h : K[X]} (hno : ¬ Pair n h)
    {q : ℝ} (hq : q = Fintype.card K) :
    corr n h ≤ 8*q*((n:ℝ)^3 * q^(n/2 : ℕ)) := by
  have hq1 : 1 < q := by rw [hq];exact_mod_cast Fintype.one_lt_card
  have hp := zero_lt_one.trans hq1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw (p : K[X]) : mang p = Conjectures.Goldbach.TgfqtPowersError_aux.weight p := by
    unfold mang Conjectures.Goldbach.TgfqtPowersError_aux.weight
    refine finsum_congr fun _ => ?_
    split_ifs <;> rfl
  obtain ⟨B,hB,hb⟩ := bad_set K (n+1) (by omega)
  obtain ⟨A,hA,ha⟩ := bad_set K n hn
  let W (f : K[X]) := mang f * (if h-f ∈ mon n then mang (h-f) else 0)
  let T := (units (n+1) h).filter (fun f => W f ≠ 0)
  have he (f : K[X]) (hf : f ∈ T) :
      h-f ∈ mon n ∧ mang f ≠ 0 ∧ mang (h-f) ≠ 0 := by
    have hx := (mem_filter.mp hf).2
    unfold W at hx
    split at hx
    · exact ⟨by assumption,mul_ne_zero_iff.mp hx⟩
    · simp at hx
  have hsub : T ⊆ B ∪ A.image (fun a => h-a) := by
    intro f hf
    have hm := (mem_sel.mp (mem_filter.mp hf).1).1
    obtain ⟨h₁,h₂,h₃⟩ := he f hf
    rw [hw] at h₂ h₃
    apply mem_union.mpr
    by_cases hi : Irreducible f
    · right
      have hi' : ¬ Irreducible (h-f) := fun hx => hno ⟨h-f,f,h₁,hm,hx,hi,sub_add_cancel _ _⟩
      exact mem_image.mpr ⟨h-f,(ha _ (mem_mon_iff.mp h₁).2).2.2 h₃ hi',sub_sub_cancel _ _⟩
    · exact Or.inl ((hb _ (mem_mon_iff.mp hm).2).2.2 h₂ hi)
  have hc : T.card ≤ (n+1)*Fintype.card K^((n+1)/2) + n*Fintype.card K^(n/2) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add hB (card_image_le.trans hA)))
  have ht : (T.card:ℝ) ≤ 4*n*(q^(n/2:ℕ)*q) := by
    have hc' : (T.card:ℝ) ≤ (n+1:ℝ)*q^((n+1)/2:ℕ) + (n:ℝ)*q^(n/2:ℕ) := by
      rw [hq]; exact_mod_cast hc
    have h1 : (n:ℝ)+1 ≤ 2*n := by linarith
    rw [← pow_succ]
    refine hc'.trans ?_
    rw [show (4:ℝ)*n = 2*n + 2*n by ring,add_mul (2*(n:ℝ))]
    apply add_le_add
    · exact mul_le_mul h1 (pow_le_pow_right₀ hq1.le (by omega)) (by positivity) (by positivity)
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ hq1.le (by omega)) (by positivity) (by positivity)
  change (∑ f ∈ units (n+1) h, W f) ≤ _
  rw [← sum_filter_of_ne (p := fun f => W f ≠ 0) (fun f _ hx => hx)]
  have hu (f) (hf : f ∈ T) : W f ≤ (2:ℝ)*n*n := by
    have hm := (mem_units.mp (mem_filter.mp hf).1).1
    have hh := (he _ hf).1
    obtain ⟨ha₁,ha₂,_⟩ := ha _ (mem_mon_iff.mp hh).2
    have hb₂ := (hb _ hm.2).2.1
    unfold W
    rw [ite_eq_left hh,hw,hw]
    exact mul_le_mul (hb₂.trans (by push_cast; linarith)) ha₂ ha₁ (by positivity)
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)*n*n)).trans_eq (by ring)

end
end PolyGold
end

section

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux Filter
open scoped Classical
namespace PolyGold
noncomputable section
open TgfqtLongProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma negligible {q a A c : ℝ} (hq : 1 < q) (ha : 0 < a) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A*((n:ℝ)^4*q^((1-a)*n)) < c*q^n := by
  have hp := zero_lt_one.trans hq
  have hx := Real.one_lt_rpow hq ha
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 4 hx).const_mul A
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  rw [← mul_assoc]
  refine (mul_lt_mul_of_pos_right h (by positivity : 0 < q^((1-a)*(n:ℝ)))).trans_eq ?_
  rw [mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  rw [show a*(n:ℝ)+(1-a)*n = n by ring,Real.rpow_natCast]

set_option maxHeartbeats 800000 in
lemma large (q : ℝ) (hq : q = Fintype.card K)
    (hq0 : 128 ≤ q) {B δ ε E : ℝ} (hb : 0 < B) (hδ : 0 < δ) (hδ2 : δ < 1/4)
    (hw : Wide K B δ) (ho : Odd (Fintype.card K)) (hp : 3 ≤ ringChar K)
    (he : 0 < ε) (hE : 0 < E) (hs : ShortBound K ε E) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ h ∈ mon (F:=K) (n+1), Pair n h := by
  have hq1 : 1 < q := by linarith
  have hq2 : 128 ≤ TgfqtM.q K := by rw [hq] at hq0; exact hq0
  have hpos := zero_lt_one.trans hq1
  obtain ⟨a,C,ha,hC,hl⟩ := long_add ho hp he hE hs
  obtain ⟨L,hL,hprod⟩ := lower_product hq2
  let b := -Real.log (3/4) / Real.log q
  have hb' : 0 < b := div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) (Real.log_pos hq1)
  let D := 24 * Real.exp 8
  have hD : 0 < D := by unfold D; positivity
  let d := min (min a b) (δ/3)
  have hd : 0 < d := lt_min (lt_min ha hb') (by positivity)
  have da : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have db : d ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have de : d ≤ δ/3 := min_le_right _ _
  have df : d ≤ 1/3 := by linarith
  let R := 2*(B+2+1)+C+D
  obtain ⟨N,hN⟩ := negligible (A := R+8*q) hq1 hd hL
  refine ⟨max 700 N,fun n hn h hh => ?_⟩
  have hn0 : 700 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hm,hdeg⟩ := mem_mon_iff.mp hh
  let S := ∏' p, TgfqtM.localF h p
  have h₁ := first hh hn0 hq hq1 hb hd de df hδ2 hw
  have h₂ : |∑ j ∈ Icc (cut n) n, addTerm n h (j+1)| ≤ C*(n:ℝ)^4*q^((1-a)*n) := by
    rw [hq]
    exact hl n h hn1 hh
  have h₃ : |(∑ j ∈ range (cut n+1), (j:ℝ)*TgfqtM.slice h j) + S| ≤ D*q^(-b*n) := by
    have hh' := TgfqtM.finish hq2 (n+6) h hm.ne_zero (by omega)
    refine hh'.trans ?_
    have hbase : TgfqtM.q K = q := hq.symm
    rw [hbase]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le
      (mul_le_mul_of_nonpos_left (by exact_mod_cast (show n ≤ n+6 by omega)) (neg_nonpos.mpr hb'.le))) hD.le
  have hc : |corr n h - S*q^n| ≤ R*((n:ℝ)^4*q^((1-d)*n)) := by
    rw [split_point hh hn0]
    exact combine hn1 hq1 da db hC hD h₁ h₂ h₃
  by_contra hnop
  have hu := few hn1 hnop hq
  have hpow : q^(n/2:ℕ) ≤ q^((1-d)*n) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1.le
    have hn2 : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    nlinarith [mul_le_mul_of_nonneg_right df (Nat.cast_nonneg (α := ℝ) n)]
  have hf : corr n h ≤ 8*q*((n:ℝ)^4*q^((1-d)*n)) :=
    hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_right₀ (by exact_mod_cast hn1 : (1:ℝ) ≤ n) (by decide : 3 ≤ 4))
      hpow (by positivity) (by positivity)) (by positivity))
  have hl' : L*q^n ≤ S*q^n := mul_le_mul_of_nonneg_right (hprod _ hm.ne_zero) (by positivity)
  have ht := hN n ((le_max_right _ _).trans hn)
  rw [add_mul] at ht
  linarith only [hl',ht,hf,(abs_le.mp hc).1]

end
end PolyGold
end

section
/- Adapted for unequal degrees from TgfqtShort.Progressions, TgfqtShort.TraceMass and TgfqtShort.FinalEstimate in goldbach-proofs, revision 34188a4f7 (Apache-2.0). -/

open Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtShortProof
noncomputable section
variable {n : ℕ} {K : Type} [Field K] [Fintype K]
theorem wide_absorb_loss {q : ℝ} {p n m : ℕ} (hp : p.Prime) (ho : Odd p)
    (h : (600 * Real.exp 1 * p : ℝ)^2 < q) (hmn : m ≤ 51*n/100) :
    (m : ℝ) ≤ 24 * q ^ ((1 - saving q p) * ((n-m : ℕ) : ℝ)) := by
  have hq := (saving_bounds hp ho h).1
  have hq0 := zero_lt_one.trans hq
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.one_le_rpow hq.le (by norm_num)
  have ht : (9/8:ℝ) ≤ q ^ (1 - saving q p) :=
    le_trans (by linarith only [hs]) (target_base hp ho h)
  rw [Real.rpow_mul_natCast hq0.le]
  exact le_trans (linear_budget (n := m) (d := n-m) (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht _) (by norm_num))

theorem wide_pair_of_growth [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p] (ho : Odd p)
    (h : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K) {g a b : K[X]}
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 51*n/100) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g)
    (hw : weakInput p n g a b) :
    |ap n g a - ap n g b| ≤ 75000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  have hp := Fact.out (p:=p.Prime)
  obtain ⟨C,hC,hR⟩ := hw
  have hn2 : 2 ≤ n := by omega
  have hglt : g.natDegree < n := by omega
  have hD : 49*n ≤ 100*(n-g.natDegree) := by omega
  have ht := pair_mass p hg hs ha hb hm hglt.le hn2 (q_large hp ho h)
  have hr : 0 < radius (Fintype.card K) (n-g.natDegree) := Real.rpow_pos_of_pos (by positivity) _
  have hy := ht.apply_poles hC hr hR
  rw [liftedAP_one _ _ hg,liftedAP_one _ _ hg] at hy
  exact hy.trans (total_absorb hp ho h hD)

namespace ProductFiber
variable {g a b : K[X]}
theorem wide_uniform_pair (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K)
    (hm : 1 ≤ g.natDegree) (hn : g.natDegree ≤ 51*n/100) (hg : g.Monic)
    (hs : Squarefree g) (ha : IsCoprime a g) (hb : IsCoprime b g) :
    |ap n g a - ap n g b| ≤ 75000000 * Real.sqrt (Fintype.card K) *
      (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-g.natDegree:ℕ):ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hlt : g.natDegree < n := by omega
  exact wide_pair_of_growth p ho hq hm hn hg hs ha hb
    (weak_unconditional p ho hn2 hg hs hm hlt.le ha hb)

theorem wide_uniform_ap (p : ℕ) [Fact p.Prime] [CharP K p] [DecidableEq K]
    (ho : Odd p) (hq : (600*Real.exp 1*p : ℝ)^2 < Fintype.card K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n m : ℕ) (g a : K[X]), 1 ≤ m → m ≤ 51*n/100 →
      (g.Monic ∧ g.natDegree = m) → Squarefree g → IsCoprime a g →
      |original n g a - (Fintype.card K:ℝ)^n / phi g| ≤ B *
        (Fintype.card K:ℝ)^((1-saving (Fintype.card K) p)*((n-m:ℕ):ℝ)) := by
  refine ⟨75000000 * Real.sqrt (Fintype.card K) + 24,by positivity,?_⟩
  rintro n m g a hm hn ⟨hg,rfl⟩ hs ha
  have he (b) (hb : b ∈ reps g) := wide_uniform_pair p ho hq hm hn hg hs
    ((rep_coprime g a).mpr ha) ((mem_reps hg).mp hb).2
  rw [add_mul]
  exact (error_le_of_pair (by omega) hg ha he).trans
    (add_le_add le_rfl (wide_absorb_loss Fact.out ho hq hn))


end ProductFiber
end
end TgfqtShortProof
end

open FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

def PolyGold.WideInput : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p.Prime → Odd p →
  (600 * Real.exp 1 * p : ℝ)^2 < Fintype.card K →
  ∃ δ B, 0 < δ ∧ δ < 1/4 ∧ 0 < B ∧ PolyGold.Wide K B δ

set_option maxHeartbeats 600000 in
theorem PolyGold.of_estimates (getLong : TgfqtLongProof.ShortInput)
    (getWide : PolyGold.WideInput) : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f, M n f → ∃ a b, M (n-1) a ∧ M n b ∧ Irreducible a ∧ Irreducible b ∧ a+b=f) := by
  classical
  intro K k fin q M p cp hp ho hq
  let _ : Fact p.Prime := ⟨hp⟩
  have hq0 : 128 ≤ q := by
    have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
    have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 : (600:ℝ) ≤ 600 * Real.exp 1 * p := by nlinarith
    nlinarith
  have hcard : Odd (Fintype.card K) := by
    obtain ⟨e,_,he⟩ := FiniteField.card K p
    rw [he]
    exact ho.pow
  have hp3 : 3 ≤ ringChar K := by
    rw [ringChar.eq K p]
    have h2 := hp.two_le
    obtain ⟨i,hi⟩ := ho
    omega
  obtain ⟨ε,E,he,hE,hs⟩ := getLong K p hp ho hq
  obtain ⟨δ,B,hδ,hd,hB,hw⟩ := getWide K p hp ho hq
  obtain ⟨N,hN⟩ := PolyGold.large q rfl hq0 hB hδ hd hw hcard hp3 he hE hs
  refine ⟨N+1,?_⟩
  rintro (_|n) hn h hh
  · omega
  obtain ⟨a,b,ha,hb,hi,hj,hadd⟩ := hN n (by omega) h (mem_mon_iff.mpr hh)
  exact ⟨a,b,mem_mon_iff.mp ha,mem_mon_iff.mp hb,hi,hj,hadd⟩

theorem Conjectures.Goldbach.TgfqtGoldbach : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ f, M n f → ∃ a b, M (n-1) a ∧ M n b ∧ Irreducible a ∧ Irreducible b ∧ a+b=f) := by
  refine PolyGold.of_estimates TgfqtLongProof.Polar.Forms.Glass.comparison ?_
  intro K inst fin p ch hp ho hq
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hδ,hδ2⟩ := TgfqtShortProof.saving_bounds hp ho hq
  obtain ⟨B,hB,hs⟩ := TgfqtShortProof.ProductFiber.wide_uniform_ap (K:=K) p ho hq
  refine ⟨_,B,hδ,hδ2,hB,?_⟩
  intro n j c h h1 h2 hm hc ha
  have hest := hs n j c h h1 h2 hm hc ha
  exact hest
