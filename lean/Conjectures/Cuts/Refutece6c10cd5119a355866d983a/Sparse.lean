import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.CyclicPart02
import Conjectures.Erdos.Oai14Beal.NumericsPart01

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

/- Helpers copied from openai/math OAI/NumberTheory/Beal/Cyclic/FiberLocal.lean and FiberGlobal.lean
(Apache-2.0, d8a83e95f2784780115951f4e26343f0de305676). They are module-local upstream, so the
platform modules do not export them. Only the structure-iff step is rewritten. -/
noncomputable section
namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape

/-- The valuation of k. -/
def u (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

/-- Total wild depth loss in the worst branch. -/
def offset (F : Fiber) (p : ℕ) : ℝ :=
  F.u p + F.s.wild p + F.s.vd p

/-- Small table of wild inequalities.
Cost bounds for inactive primes; depth loss bounds and estimate compensating
for the cost of using a smaller test scale at active primes. -/
structure Safe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.u p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.u p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.offset p
  off1 : F.offset p ≤ F.minM - 1
  compensate : F.cap * F.offset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert p <;> cases F <;> intro p <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]

lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type} {X Y : ι → Qbar}

def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

lemma Family.avoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

end OAI.NumberTheory.Beal.Cyclic.Fiber
end

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Real Shape
variable {F : Fiber} {M j : ℝ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem valid_six_672 : six.Valid 6 0.45 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.sci 45 true 2) (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 6) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true))) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sci 45 true 2)) (OAI.NumberTheory.Beal.Numerics.P.add (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.neg (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (OAI.NumberTheory.Beal.Numerics.P.natCast 3) (Eq.refl true)) 72 95780971304118053647396689196894323976171195136475135 { l := { n := Int.ofNat 339635044167191787579, d := 1180591620717411303424 }, u := { n := Int.ofNat 339635044167191787580, d := 1180591620717411303424 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true)) 72 5986310706507378352962293074805895248510699696029695 (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 31) { l := { n := Int.ofNat 7057979836470822515791270037655, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 7057979836470822515791270037656, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 6) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 6) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)))) { l := { n := Int.ofNat 1249920348007386914038945055574, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1249920348007386914038945055575, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 31) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.neg (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 { l := { n := Int.ofNat 2933659969004688061325, d := 1180591620717411303424 }, u := { n := Int.ofNat 2933659969004688061327, d := 1180591620717411303424 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true)) 72 5986310706507378352962293074805895248510699696029695 (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 31) { l := { n := Int.ofNat 7057979836470822515791270037655, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 7057979836470822515791270037656, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 6) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 6) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)))) { l := { n := Int.ofNat 1249920348007386914038945055574, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1249920348007386914038945055575, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 31) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))) (Eq.refl true)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem valid_four_672 : four.Valid 5 0.5675 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.natCast 4) (OAI.NumberTheory.Beal.Numerics.P.natCast 5) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.sci 5675 true 4) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 5) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 6) (Eq.refl true)) (Eq.refl true)
  · exact OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sci 5675 true 4)) (OAI.NumberTheory.Beal.Numerics.P.add (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 21) { l := { n := Int.ofNat 5809104830302066066028452100675, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 5809104830302066066028452100676, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 5) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 5) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 5) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 5) (Eq.refl true)))) { l := { n := Int.ofNat 1242038857076794785621745717070, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1242038857076794785621745717071, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 21) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.exp (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.neg (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 { l := { n := Int.ofNat 818323753292969962226, d := 1180591620717411303424 }, u := { n := Int.ofNat 818323753292969962227, d := 1180591620717411303424 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (Eq.refl true)) 72 5986310706507378352962293074805895248510699696029695 (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 21) { l := { n := Int.ofNat 5809104830302066066028452100675, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 5809104830302066066028452100676, d := 1267650600228229401496703205376 } } (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.natCast 8) { l := { n := Int.ofNat 3585457342386312954798844046557, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 3585457342386312954798844046558, d := 1267650600228229401496703205376 } } (Eq.refl true)) (Eq.refl true))) (OAI.NumberTheory.Beal.Numerics.P.sqrt (OAI.NumberTheory.Beal.Numerics.P.mul (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 5) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 5) (Eq.refl true)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 2) (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.natCast 5) OAI.NumberTheory.Beal.Numerics.P.one) (OAI.NumberTheory.Beal.Numerics.P.natCast 5) (Eq.refl true)))) { l := { n := Int.ofNat 1242038857076794785621745717070, d := 1267650600228229401496703205376 }, u := { n := Int.ofNat 1242038857076794785621745717071, d := 1267650600228229401496703205376 } } (Eq.refl true))) OAI.NumberTheory.Beal.Numerics.P.one)) (OAI.NumberTheory.Beal.Numerics.P.sub (OAI.NumberTheory.Beal.Numerics.P.div (OAI.NumberTheory.Beal.Numerics.P.natCast 21) (OAI.NumberTheory.Beal.Numerics.P.natCast 8) (Eq.refl true)) OAI.NumberTheory.Beal.Numerics.P.one) (Eq.refl true))) (Eq.refl true)

section
variable {p : Nat.Primes} {X Y r : PadicAlgCl p.val} {g : ℝ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
inductive SparseInput (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p.val) (g : ℝ) : Prop where
  | active (inp : F.Input M j X Y g)
  | idle {x y tax : ℝ} (hx : F.Pays X x tax) (hy : F.Pays Y y tax)
      (cop : min x y = 0) (nn : 0 ≤ tax) (le : g ≤ -tax)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma SparseInput.padMin (inp : F.SparseInput M j X Y g)
    {a b : PadicAlgCl p.val} (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  cases inp with
  | active i => exact i.padMin ha hb
  | idle hx hy cop _ _ =>
    subst X Y
    have vx := hx.one.val.of_pow F.k_pos.ne'
    have vy := hy.one.val.of_pow F.k_pos.ne'
    rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
    rw [cop, zero_div, mul_zero]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
lemma SparseInput.gain (h : F.Valid M j) (inp : F.SparseInput M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  cases inp with
  | active i => exact i.gain h hr
  | idle hx hy cop nn le =>
    refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    linarith only [le]
end

variable {ι : Type} {X Y : ι → Qbar}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
private lemma localPair672 (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.SparseInput M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem sparse_bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.SparseInput M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair672 h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber
end
end

end
