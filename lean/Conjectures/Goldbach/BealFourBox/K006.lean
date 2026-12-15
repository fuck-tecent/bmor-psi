import Mathlib
import Conjectures.Goldbach.BealFourBox.K002
import Conjectures.Goldbach.BealFourBox.K003
import Conjectures.Goldbach.BealFourBox.K004
import Conjectures.Goldbach.BealFourBox.K005
import Conjectures.Goldbach.BealFourBox.K011

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Klein.Pack
private def ak006x1 : E := .mul (.var 0) (.var 0)
private def ak006x3 : E := .mul (.var 1) (.var 1)
private def ak006x6 : E := .mul (.var 2) (.var 2)
private def ak006x7 : E := .add (.add ak006x1 ak006x3) ak006x6
private def ak006x9 : E := .add (.add ak006x3 ak006x6) ak006x1
private def ak006x11 : E := .mul (.pow (.var 0) 3) (.var 1)
private def ak006x13 : E := .mul (.pow (.var 1) 3) (.var 2)
private def ak006x16 : E := .mul (.pow (.var 2) 3) (.var 0)
private def ak006x17 : E := .add (.add ak006x11 ak006x13) ak006x16
private def ak006x19 : E := .add (.add ak006x13 ak006x16) ak006x11
private def ak006x28 : E := .mul (.pow (.var 0) 5) (.var 2)
private def ak006x30 : E := .mul (.pow (.var 1) 5) (.var 0)
private def ak006x33 : E := .mul (.pow (.var 2) 5) (.var 1)
private def ak006x35 : E := .sub (.mul (.mul (.mul (.num 5) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.add ak006x28 ak006x30) ak006x33)
private def ak006x41 : E := .sub (.mul (.mul (.mul (.num 5) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.pow (.var 0) 2)) (.add (.add ak006x30 ak006x33) ak006x28)
private def ak006x50 : E := .sub (.mul (.mul (.mul (.num 10) (.var 0)) (.pow (.var 1) 2)) (.pow (.var 2) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 0) 4)) (.var 2)) (.pow (.var 1) 5))
private def ak006x53 : E := .mul (.mul (.num 2) (.var 1)) (.var 2)
private def ak006x55 : E := .mul (.mul (.num 2) (.var 2)) (.var 0)
private def ak006x59 : E := .mul ak006x50 (.sub (.mul ak006x53 ak006x55) (.mul (.pow (.var 1) 2) (.pow (.var 1) 2)))
private def ak006x67 : E := .sub (.mul (.mul (.mul (.num 10) (.var 1)) (.pow (.var 2) 2)) (.pow (.var 0) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 1) 4)) (.var 0)) (.pow (.var 2) 5))
private def ak006x68 : E := .mul (.pow (.var 1) 2) (.pow (.var 2) 2)
private def ak006x71 : E := .mul ak006x67 (.sub ak006x68 (.mul (.pow (.var 0) 2) ak006x55))
private def ak006x80 : E := .sub (.mul (.mul (.mul (.num 10) (.var 2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.add (.mul (.mul (.num 5) (.pow (.var 2) 4)) (.var 1)) (.pow (.var 0) 5))
private def ak006x81 : E := .mul (.pow (.var 0) 2) (.pow (.var 1) 2)
private def ak006x84 : E := .mul ak006x80 (.sub ak006x81 (.mul ak006x53 (.pow (.var 2) 2)))
private def ak006x89 : E := .mul ak006x50 (.sub ak006x68 (.mul ak006x55 (.pow (.var 0) 2)))
private def ak006x91 : E := .mul (.mul (.num 2) (.var 0)) (.var 1)
private def ak006x95 : E := .mul ak006x67 (.sub (.mul ak006x55 ak006x91) (.mul (.pow (.var 2) 2) (.pow (.var 2) 2)))
private def ak006x97 : E := .mul (.pow (.var 2) 2) (.pow (.var 0) 2)
private def ak006x100 : E := .mul ak006x80 (.sub ak006x97 (.mul (.pow (.var 1) 2) ak006x91))
private def ak006x106 : E := .mul ak006x50 (.sub ak006x81 (.mul (.pow (.var 2) 2) ak006x53))
private def ak006x109 : E := .mul ak006x67 (.sub ak006x97 (.mul ak006x91 (.pow (.var 1) 2)))
private def ak006x114 : E := .mul ak006x80 (.sub (.mul ak006x91 ak006x53) (.mul (.pow (.var 0) 2) (.pow (.var 0) 2)))
private def ak006x117 : E := .add (.add (.mul ak006x50 (.add (.add ak006x59 ak006x71) ak006x84)) (.mul ak006x67 (.add (.add ak006x89 ak006x95) ak006x100))) (.mul ak006x80 (.add (.add ak006x106 ak006x109) ak006x114))
private def ak006x128 : E := .add (.add (.mul ak006x67 (.add (.add ak006x95 ak006x100) ak006x89)) (.mul ak006x80 (.add (.add ak006x109 ak006x114) ak006x106))) (.mul ak006x50 (.add (.add ak006x71 ak006x84) ak006x59))
private def ak006x136 : E := .add (.add (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.neg (.var 1)) (.neg (.var 1)))) (.mul (.neg (.var 2)) (.neg (.var 2)))
private def ak006x144 : E := .add (.add (.mul (.pow (.neg (.var 0)) 3) (.neg (.var 1))) (.mul (.pow (.neg (.var 1)) 3) (.neg (.var 2)))) (.mul (.pow (.neg (.var 2)) 3) (.neg (.var 0)))
private def ak006x145 : E := .pow (.neg (.var 0)) 2
private def ak006x147 : E := .pow (.neg (.var 1)) 2
private def ak006x149 : E := .pow (.neg (.var 2)) 2
private def ak006x151 : E := .pow (.neg (.var 0)) 5
private def ak006x153 : E := .pow (.neg (.var 1)) 5
private def ak006x156 : E := .pow (.neg (.var 2)) 5
private def ak006x159 : E := .sub (.mul (.mul (.mul (.num 5) ak006x145) ak006x147) ak006x149) (.add (.add (.mul ak006x151 (.neg (.var 2))) (.mul ak006x153 (.neg (.var 0)))) (.mul ak006x156 (.neg (.var 1))))
private def ak006x167 : E := .sub (.mul (.mul (.mul (.num 10) (.neg (.var 0))) ak006x147) ak006x149) (.add (.mul (.mul (.num 5) (.pow (.neg (.var 0)) 4)) (.neg (.var 2))) ak006x153)
private def ak006x169 : E := .mul (.mul (.num 2) (.neg (.var 1))) (.neg (.var 2))
private def ak006x171 : E := .mul (.mul (.num 2) (.neg (.var 2))) (.neg (.var 0))
private def ak006x183 : E := .sub (.mul (.mul (.mul (.num 10) (.neg (.var 1))) ak006x149) ak006x145) (.add (.mul (.mul (.num 5) (.pow (.neg (.var 1)) 4)) (.neg (.var 0))) ak006x156)
private def ak006x184 : E := .mul ak006x147 ak006x149
private def ak006x196 : E := .sub (.mul (.mul (.mul (.num 10) (.neg (.var 2))) ak006x145) ak006x147) (.add (.mul (.mul (.num 5) (.pow (.neg (.var 2)) 4)) (.neg (.var 1))) ak006x151)
private def ak006x197 : E := .mul ak006x145 ak006x147
private def ak006x201 : E := .add (.add (.mul ak006x167 (.sub (.mul ak006x169 ak006x171) (.mul ak006x147 ak006x147))) (.mul ak006x183 (.sub ak006x184 (.mul ak006x145 ak006x171)))) (.mul ak006x196 (.sub ak006x197 (.mul ak006x169 ak006x149)))
private def ak006x207 : E := .mul (.mul (.num 2) (.neg (.var 0))) (.neg (.var 1))
private def ak006x213 : E := .mul ak006x149 ak006x145
private def ak006x217 : E := .add (.add (.mul ak006x167 (.sub ak006x184 (.mul ak006x171 ak006x145))) (.mul ak006x183 (.sub (.mul ak006x171 ak006x207) (.mul ak006x149 ak006x149)))) (.mul ak006x196 (.sub ak006x213 (.mul ak006x147 ak006x207)))
private def ak006x231 : E := .add (.add (.mul ak006x167 (.sub ak006x197 (.mul ak006x149 ak006x169))) (.mul ak006x183 (.sub ak006x213 (.mul ak006x207 ak006x147)))) (.mul ak006x196 (.sub (.mul ak006x207 ak006x169) (.mul ak006x145 ak006x145)))
private def ak006x233 : E := .add (.add (.mul ak006x167 ak006x201) (.mul ak006x183 ak006x217)) (.mul ak006x196 ak006x231)
end OAI.NumberTheory.Beal.Klein.Pack

-- OAI.NumberTheory.Beal.Klein.PhysicalBounds
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Phys
open Pack
private inductive Dir
| kp | kn | hp | hn | tp | tn
private abbrev Task := Option Dir
section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [NatCast R]
private def high (v : Vec R) : Dir → R
  | .kp => 171 * v.sq^2 - 500 * K v
  | .kn => 171 * v.sq^2 + 500 * K v
  | .hp => 27 * v.sq^3 - 100 * h v
  | .hn => 27 * v.sq^3 + 100 * h v
  | .tp => 18 * v.sq^7 - 25 * T v
  | .tn => 6 * v.sq^7 + 5 * T v
private def low (v : Vec R) : Dir → R
  | .kp => 6 * K v - v.sq^2
  | .kn => -(6 * K v) - v.sq^2
  | .hp => 10 * h v - v.sq^3
  | .hn => -(10 * h v) - v.sq^3
  | .tp => 25 * T v - 3 * v.sq^7
  | .tn => -(25 * T v) - 3 * v.sq^7
private def poly (t : Task) (v : Vec R) (d : Dir) : R := t.elim (low v d) (high v)
end
private def Target (t : Task) (v : Vec ℝ) : Prop := ∃ d : Dir, 0 ≤ poly t v d
private def rot {R} (v : Vec R) : Vec R := ⟨v.y,v.z,v.x⟩
private def left {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.y,v.y,v.z⟩
private def right {R} [Add R] (v : Vec R) : Vec R := ⟨v.x,v.x+v.y,v.z⟩
private inductive Cert
| leaf (d : Dir)
| cycle (c : Cert)
| fork (a b : Cert)
local instance : Add E := ⟨.add⟩
local instance : Sub E := ⟨.sub⟩
local instance : Neg E := ⟨.neg⟩
local instance : Mul E := ⟨.mul⟩
local instance : Pow E ℕ := ⟨.pow⟩
local instance : NatCast E := ⟨.num⟩
private def xyz : Vec E := ⟨.var 0,.var 1,.var 2⟩
private def verify (t : Task) : Cert → (Vec E → Vec E) → Bool
  | .leaf d, f =>
    E.check (ternary 14 128) (some 8) (.num 0) (poly t (f xyz) d)
  | .cycle c, f => verify t c (f ∘ rot)
  | .fork a b, f => verify t a (f ∘ left) && verify t b (f ∘ right)
private theorem eval_poly (t : Task) (v : Vec E) (d : Dir) (env : ℕ → ℝ) :
    (poly t v d).eval env = poly t (v.map (E.eval env)) d := by
  cases t with
  | none => cases d <;> rfl
  | some dir => cases dir <;> rfl
private theorem verify_ok {t : Task} {c : Cert} {f : Vec E → Vec E} (g : Vec ℝ → Vec ℝ)
    (hc : verify t c f = true)
    (hg : ∀ env v, (f v).map (E.eval env) = g (v.map (E.eval env)))
    (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Target t (g ⟨x,y,z⟩) := by
  induction c generalizing x y z g f with
  | leaf d =>
    let env : ℕ → ℝ
      | 0 => x
      | 1 => y
      | _ => z
    have henv (i) : 0 ≤ env i := by unfold env; split <;> assumption
    rw [verify] at hc
    have h := E.le _ _ env henv _ _ hc
    rw [eval_poly, hg] at h
    exact ⟨d,h⟩
  | cycle _ ih =>
    rw [verify] at hc
    exact ih (g ∘ rot) hc (fun env v => hg env (rot v)) z x y hz hx hy
  | fork _ _ ih₁ ih₂ =>
    simp only [verify, Bool.and_eq_true] at hc
    rcases le_total y x with h|h
    · have := ih₁ (g ∘ left) hc.1 (fun env v => hg env (left v))
        (x-y) y z (sub_nonneg.mpr h) hy hz
      simpa [left] using this
    · have := ih₂ (g ∘ right) hc.2 (fun env v => hg env (right v))
        x (y-x) z hx (sub_nonneg.mpr h) hz
      simpa [right] using this
private lemma transfer {v w : Vec ℝ} {t : Task}
    (hs : v.sq = w.sq) (hk : K v = K w) (hh : h v = h w) (ht : T v = T w) :
    Target t w → Target t v := by
  have hi : high v = high w := by
    funext d; cases d <;> simp only [high, hs, hk, hh, ht]
  have lo : low v = low w := by
    funext d; cases d <;> simp only [low, hs, hk, hh, ht]
  simp [Target, poly, hi, lo]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma of_rot {v : Vec ℝ} {t : Task} : Target t (rot v) → Target t v := by
  apply transfer
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x7 ak006x9 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x17 ak006x19 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x35 ak006x41 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x117 ak006x128 (by decide +kernel))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
private lemma of_neg {v : Vec ℝ} {t : Task} : Target t (-v) → Target t v := by
  apply transfer
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x7 ak006x136 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x17 ak006x144 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x35 ak006x159 (by decide +kernel))
  · exact (E.equal (ternary 14 32) (env (vec v)) ak006x117 ak006x233 (by decide +kernel))
private def coneP {R} [Add R] (v : Vec R) : Vec R := ⟨v.x+v.z,v.y+v.z,v.z⟩
private def coneN {R} [Neg R] (v : Vec R) : Vec R := ⟨v.x,v.y,-v.z⟩
private def check (t : Task) (c : Cert × Cert) :=
  verify t c.1 coneP && verify t c.2 coneN
private def Sector (v : Vec ℝ) : Prop :=
  0 ≤ v.x ∧ 0 ≤ v.y ∧ v.z ≤ v.x ∧ v.z ≤ v.y
private lemma cover (v : Vec ℝ) :
    Sector v ∨ Sector (rot v) ∨ Sector (rot (rot v)) ∨
    Sector (-v) ∨ Sector (rot (-v)) ∨ Sector (rot (rot (-v))) := by
  simp [Sector, rot, show -v = Vec.mk (-v.x) (-v.y) (-v.z) from rfl]
  grind
private lemma check_ok (t : Task) (c : Cert × Cert) (hc : check t c = true)
    (v : Vec ℝ) : Target t v := by
  simp only [check, Bool.and_eq_true] at hc
  have fundamental (u : Vec ℝ) (hu : Sector u) : Target t u := by
    obtain ⟨hx,hy,hzx,hzy⟩ := hu
    rcases le_total 0 u.z with hz|hz
    · simpa [coneP] using verify_ok coneP hc.1 (fun _ _ => rfl)
        _ _ _ (sub_nonneg.mpr hzx) (sub_nonneg.mpr hzy) hz
    · simpa [coneN] using verify_ok coneN hc.2 (fun _ _ => rfl)
        _ _ _ hx hy (neg_nonneg.mpr hz)
  rcases cover v with h|h|h|h|h|h
  · exact fundamental _ h
  · exact of_rot (fundamental _ h)
  · exact of_rot (of_rot (fundamental _ h))
  · exact of_neg (fundamental _ h)
  · exact of_neg (of_rot (fundamental _ h))
  · exact of_neg (of_rot (of_rot (fundamental _ h)))
private def trees (t : Task) : Cert × Cert :=
  let A := Cert.fork
  let B := fun x y => Cert.cycle (A x y)
  let C := fun x y => Cert.cycle (B x y)
  let Kp := Cert.leaf .kp
  let Kn := Cert.leaf .kn
  let Hp := Cert.leaf .hp
  let Hn := Cert.leaf .hn
  let Tn := Cert.leaf .tn
  let U := Kp
  match t with
  | some .kp =>
    ((A (B (B (B U U) U) (C U (C U U))) U),
     (A (B U (B (B U U) U)) U))
  | some .kn =>
    (U,
     (A (B (B U (A U (C U U))) U) (B (B (B (B (B U U) U) (C U (C U U))) U) U)))
  | some .hp =>
    (U,
     (A (B (B (B (B U (C U U)) U) (A (B U U) U)) (B U (C (B U U) U))) (B (B U (C (B U U) U)) U)))
  | some .hn =>
    ((A U (C (B U U) U)),
     (A U (B U (B (B U U) U))))
  | some .tp =>
    ((A U (C (B U U) U)),
     (A (B (B (B U U) U) (B U U)) (B (B U U) U)))
  | some .tn =>
    ((A U U),
     (A (B (B U (A U U)) U) (B (B U (C U U)) U)))
  | none =>
    ((A (B Kp (C (B Kp (C (B Kp Tn) Kp)) Kp))
        (C (B (B (B Hn Kp) Hn) (C (B Hn (C Tn Hn)) (C Kp Hn))) Kp)),
     (A (B (B (B Hp Tn) (A Hp (C Tn Kn))) (B Tn (C Hp (C (B Hp Tn) Hp))))
        (B (B (B (B Kn Tn) (C (B Kn (C Tn Kn)) Kn)) (C (B Hp Tn) Hp)) (B Tn Tn))))
private theorem checked (t : Task) : check t (trees t) = true := by
  cases t with
  | none => decide +kernel
  | some d => cases d <;> decide +kernel
theorem upper (v : Vec ℝ) :
    |q v| ≤ 0.114 * v.sq^2 ∧ |h v| ≤ 0.27 * v.sq^3 ∧
      -(0.10 * v.sq^7) ≤ t v ∧ t v ≤ 0.06 * v.sq^7 := by
  have b (d : Dir) : 0 ≤ high v d := by
    obtain ⟨_,h⟩ := check_ok _ _ (checked (some d)) v
    exact h
  simp only [high] at b
  rw [abs_le, abs_le]
  unfold q t
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linarith only [b .kp]
  · linarith only [b .kn]
  · linarith only [b .hn]
  · linarith only [b .hp]
  · linarith only [b .tn]
  · linarith only [b .tp]
theorem lower (v : Vec ℝ) :
    v.sq^2 ≤ 18 * |q v| ∨ v.sq^3 ≤ 10 * |h v| ∨ v.sq^7 ≤ 100 * |t v| := by
  obtain ⟨d,hd⟩ := check_ok _ _ (checked none) v
  unfold q t
  change 0 ≤ low v d at hd
  cases d <;> rw [low] at hd
  · left
    linarith only [hd, neg_le_abs (-(K v)/3)]
  · left
    linarith only [hd, le_abs_self (-(K v)/3)]
  · right; left
    linarith only [hd, le_abs_self (h v)]
  · right; left
    linarith only [hd, neg_le_abs (h v)]
  · right; right
    linarith only [hd, le_abs_self (T v / 12)]
  · right; right
    linarith only [hd, neg_le_abs (T v / 12)]
end OAI.NumberTheory.Beal.Klein.Phys
end
end

-- OAI.NumberTheory.Beal.Klein.Physical
section
noncomputable section
namespace OAI.NumberTheory.Beal.Klein
open Phys
private lemma integral_j {L : Mat ℝ} {A : Form ℤ} {v}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    (hq : IsZ (q v)) (hh : IsZ (h v)) (ht : IsZ (t v)) : IsZ (j v) := by
  obtain ⟨q',hq⟩ := hq
  obtain ⟨h',hh⟩ := hh
  obtain ⟨t',ht⟩ := ht
  obtain ⟨hk,_,hl⟩ := frameQ vol m hv
  obtain ⟨n,d,hd,hn⟩ := InQ.vol (X := ⟨v,k v,l v⟩) ⟨hv.inQ,hk,hl⟩ vol
  change j v * (d : ℝ) = n at hn
  have dvd : d ∣ n := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    use InvData.rhs q' h' t'
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow, ← hn, mul_pow, syzygy, Int.cast_mul, Int.cast_pow,
      (IsMap.intCast ℝ).rhs, hq, hh, ht, mul_comm]
  obtain ⟨z,rfl⟩ := dvd
  refine ⟨z,mul_right_cancel₀ (Int.cast_ne_zero.mpr hd) ?_⟩
  rw [hn, Int.cast_mul, mul_comm]
theorem physicalTheory : PhysicalTheory where
  syzygy := syzygy
  hom := hom
  upper := upper
  lower := lower
  mainVol := mainVol
  sideVol := sideVol
  mainModel := mainModel
  sideModel := sideModel
  eval _ := eval_model
  changeModel := changeModel
  frameQ := frameQ
  integral_j := integral_j
end OAI.NumberTheory.Beal.Klein
end
end
