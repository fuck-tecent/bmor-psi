import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fin.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq

/- C5Finite -/
section Bundled_C5Finite

namespace FctCube8.C5

abbrev F := ZMod 13

set_option maxHeartbeats 5000000 in
private theorem m_zero : ∀ n v : F, 0 = n^8 + 2*v^2 → n = 0 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem n_zero : ∀ m v : F, 243*m^8 = 2*v^2 → m = 0 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem units13 {m n v : ℕ} (hc : m.Coprime n) (he : 243*m^8=n^8+2*v^2) :
    ¬ 13 ∣ m ∧ ¬ 13 ∣ n := by
  have e : 243*(m : F)^8=(n : F)^8+2*(v : F)^2 := by
    exact_mod_cast congrArg (fun x : ℕ => (x : F)) he
  have no (hm : 13 ∣ m) (hn : 13 ∣ n) : False :=
    (by decide : (13 : ℕ) ≠ 1) (Nat.eq_one_of_dvd_coprimes hc hm hn)
  have hm : ¬13 ∣ m := by
    intro hm
    apply no hm
    rw [← ZMod.natCast_eq_zero_iff]
    apply m_zero _ v
    simpa [(ZMod.natCast_eq_zero_iff m 13).mpr hm] using e
  refine ⟨hm, ?_⟩
  intro hn
  apply hm
  rw [← ZMod.natCast_eq_zero_iff]
  apply n_zero _ v
  simpa [(ZMod.natCast_eq_zero_iff n 13).mpr hn] using e

set_option maxHeartbeats 5000000 in
theorem two_places : ∀ z : F,
    (∃ x : F, z=x^2) → (∃ w : F, 243=z^4+2*w^2) →
    (∃ y : F, 6+z=7*y^2) → (∃ y : F, 9+z=10*y^2) → z=1 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem finite_disk {m n v : ℕ} (hc : m.Coprime n) (he : 243*m^8=n^8+2*v^2)
    (hb : ∃ y : F, 6*(m:F)^2+(n:F)^2=7*y^2)
    (hc' : ∃ y : F, 9*(m:F)^2+(n:F)^2=10*y^2) :
    ¬13 ∣ m ∧ (n:F)^2=(m:F)^2 := by
  obtain ⟨hm, _⟩ := units13 hc he
  refine ⟨hm, ?_⟩
  have hu : IsUnit (m:F) := (ZMod.isUnit_iff_coprime _ _).mpr
    (((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr hm).symm)
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  have e : 243*(m:F)^8=(n:F)^8+2*(v:F)^2 := by
    exact_mod_cast congrArg (fun x : ℕ => (x : F)) he
  have h : ((n:F)*u)^2=1 := by
    apply two_places
    · exact ⟨_,rfl⟩
    · refine ⟨v*u^4, ?_⟩
      calc
        (243:F) = 243*((m:F)*u)^8 := by rw [hu,one_pow,mul_one]
        _ = (243*(m:F)^8)*u^8 := by ring
        _ = _ := by rw [e]; ring
    · obtain ⟨y,hy⟩ := hb
      refine ⟨y*u, ?_⟩
      calc
        _ = 6*((m:F)*u)^2+((n:F)*u)^2 := by rw [hu,one_pow,mul_one]
        _ = (6*(m:F)^2+(n:F)^2)*u^2 := by ring
        _ = _ := by rw [hy]; ring
    · obtain ⟨y,hy⟩ := hc'
      refine ⟨y*u, ?_⟩
      calc
        _ = 9*((m:F)*u)^2+((n:F)*u)^2 := by rw [hu,one_pow,mul_one]
        _ = (9*(m:F)^2+(n:F)^2)*u^2 := by ring
        _ = _ := by rw [hy]; ring
  calc
    _ = ((n:F)*((m:F)*u))^2 := by rw [hu,mul_one]
    _ = ((n:F)*u)^2*(m:F)^2 := by ring
    _ = _ := by rw [h,one_mul]

set_option maxHeartbeats 5000000 in
theorem affine_coordinate : ∀ r : F, 3*r = -1 → r=4 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem tangent_independent : ∀ a b h : F,
    12*a+7*b=7*h → 12*a+11*b=7*h → 10*a+7*b=9*h →
    a=0 ∧ b=0 ∧ h=0 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem tangent_signs : ∀ a b h : F,
    (12*a+7*b)^2=(6+7*h)^2 →
    (12*a+11*b)^2=(10+7*h)^2 →
    (10*a+7*b)^2=(4+9*h)^2 →
    (4*a+7*b)^2=(11+12*h)^2 →
    h=0 ∧ ((a=1 ∧ b=1) ∨ (a= -1 ∧ b= -1)) := by
  decide +kernel

end FctCube8.C5

end Bundled_C5Finite

/- C5Rank -/
section Bundled_C5Rank

namespace FctCube8.C5

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev V := Fin 4 → F
def A : V := ![12,12,10,4]
def B : V := ![7,11,7,7]
def C : V := ![6,10,4,11]
def M : V := ![7,7,9,12]

structure DigitTower (G : Type*) [AddCommGroup G] where
  S : ℕ → AddSubgroup (G × V)
  zero : ∀ {k : ℕ} {v : V}, ((0 : G),v) ∈ S k → v=0
  step : ∀ {k : ℕ} {g : G} {v : V}, (g,v) ∈ S k → ((13 : ℤ) • g,v) ∈ S (k+1)

namespace DigitTower

variable {G : Type*} [AddCommGroup G] (T : DigitTower G)

theorem raise_digit {x : G} {u : V} (hx : (x,u) ∈ T.S 0) (k : ℕ) :
    ∃ y : G, (y,u) ∈ T.S k := by
  induction k with
  | zero => exact ⟨x,hx⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨_, T.step hy⟩

private theorem zsmul_vec (a : ℤ) (u : V) : a • u = (a : F) • u := by
  ext i
  exact zsmul_eq_mul (u i) a

private theorem cast_rel {k : ℕ} {x y z : G} {u v w : V} {a b c : ℤ}
    (hx : (x,u) ∈ T.S k) (hy : (y,v) ∈ T.S k) (hz : (z,w) ∈ T.S k)
    (he : a • x+b • y+c • z=0) : (a:F) • u+(b:F) • v+(c:F) • w=0 := by
  have h := (T.S k).add_mem ((T.S k).add_mem
    ((T.S k).zsmul_mem hx a) ((T.S k).zsmul_mem hy b)) ((T.S k).zsmul_mem hz c)
  change (a • x+b • y+c • z,a • u+b • v+c • w) ∈ T.S k at h
  rw [he] at h
  rw [← zsmul_vec, ← zsmul_vec, ← zsmul_vec]
  exact T.zero h

private theorem descend {u v w : V}
    (hind : ∀ a b c : F, a • u+b • v+c • w=0 → a=0 ∧ b=0 ∧ c=0)
    (N : ℕ) :
    ∀ {k : ℕ} {x y z : G} {a b c : ℤ}, (x,u) ∈ T.S k → (y,v) ∈ T.S k →
      (z,w) ∈ T.S k → a • x+b • y+c • z=0 →
      a.natAbs+b.natAbs+c.natAbs ≤ N → a=0 ∧ b=0 ∧ c=0 := by
  induction N with
  | zero =>
    intro k x y z a b c _ _ _ _ hn
    omega
  | succ N ih =>
    intro k x y z a b c hx hy hz he hn
    obtain ⟨ha,hb,hc⟩ := hind _ _ _ (T.cast_rel hx hy hz he)
    obtain ⟨a',ea⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp ha
    obtain ⟨b',eb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hb
    obtain ⟨c',ec⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp hc
    have he' : a' • (13:ℤ) • x+b' • (13:ℤ) • y+c' • (13:ℤ) • z=0 := by
      rw [smul_smul,smul_smul,smul_smul,mul_comm a',mul_comm b',mul_comm c']
      simpa only [ea,eb,ec, Nat.cast_ofNat] using he
    have hn' : a'.natAbs+b'.natAbs+c'.natAbs ≤ N := by
      rw [ea,eb,ec,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at hn
      norm_num at hn
      omega
    obtain ⟨ha',hb',hc'⟩ := ih (T.step hx) (T.step hy) (T.step hz) he' hn'
    simp [ea,eb,ec,ha',hb',hc']

theorem independent {k : ℕ} {x y z : G} {u v w : V}
    (hx : (x,u) ∈ T.S k) (hy : (y,v) ∈ T.S k) (hz : (z,w) ∈ T.S k)
    (hind : ∀ a b c : F, a • u+b • v+c • w=0 → a=0 ∧ b=0 ∧ c=0) :
    LinearIndependent ℤ ![x,y,z] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  rw [Fin.sum_univ_three] at hg
  change g 0 • x+g 1 • y+g 2 • z=0 at hg
  obtain ⟨ha,hb,hc⟩ := T.descend hind _ hx hy hz hg le_rfl
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem AB {a b : F} (he : a • A + b • B = 0) : a=0 ∧ b=0 := by
  have eq (i : Fin 4) : A i*a + B i*b = 0 := by
    rw [mul_comm (A i),mul_comm (B i)]
    exact congrFun he i
  obtain ⟨ha,hb,_⟩ := tangent_independent a b 0
    (by rw [mul_zero]; exact eq 0)
    (by rw [mul_zero]; exact eq 1)
    (by rw [mul_zero]; exact eq 2)
  exact ⟨ha,hb⟩

variable [Module.Finite ℤ G]

theorem rank_span (hr : Module.finrank ℤ G ≤ 2)
    {x y z : G} {k : ℕ} {w : V}
    (hx : (x,A) ∈ T.S 0) (hy : (y,B) ∈ T.S 0) (hz : (z,w) ∈ T.S k) :
    ∃ a b : F, w=a • A+b • B := by
  obtain ⟨x',hx'⟩ := T.raise_digit hx k
  obtain ⟨y',hy'⟩ := T.raise_digit hy k
  by_contra h
  have hi : LinearIndependent ℤ ![x',y',z] := by
    apply T.independent hx' hy' hz
    intro a b c he
    by_cases hc : c=0
    · rw [hc,zero_smul,add_zero] at he
      exact ⟨(AB he).1,(AB he).2,hc⟩
    exfalso
    apply h
    refine ⟨c⁻¹ * (-a), c⁻¹ * (-b), ?_⟩
    have hh : c • w= -(a • A+b • B) := eq_neg_of_add_eq_zero_right he
    rw [mul_smul,mul_smul,← smul_add,neg_smul,neg_smul,← neg_add,← hh,inv_smul_smul₀ hc]
  have hge := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hge
  omega

end DigitTower
end FctCube8.C5

end Bundled_C5Rank

/- C5Chabauty -/
section Bundled_C5Chabauty

namespace FctCube8.C5

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

structure Places (G : Type*) [AddCommGroup G] where
  D : Fin 4 → ℕ → AddSubgroup (G × F)
  zero : ∀ {i k} {v : F}, ((0 : G),v) ∈ D i k → v=0
  step : ∀ {i k} {g : G} {v : F}, (g,v) ∈ D i k → ((13 : ℤ) • g,v) ∈ D i (k+1)

namespace Places
variable {G : Type*} [AddCommGroup G] (L : Places G)

def tower : DigitTower G where
  S k :=
    { carrier := {p | ∀ i, (p.1,p.2 i) ∈ L.D i k}
      zero_mem' := fun i => (L.D i k).zero_mem, add_mem' := fun h h' i => (L.D i k).add_mem (h i) (h' i)
      neg_mem' := fun h i => (L.D i k).neg_mem (h i) }
  zero h := funext fun i => L.zero (h i)
  step h i := L.step (h i)

private theorem combine {R R₀ : G} {s : Fin 4 → ℤ} {h : F}
    (hR₀ : (R₀,C) ∈ L.tower.S 0)
    (hd : ∀ i, (R-s i • R₀, (s i:F)*h*M i) ∈ L.D i 0) :
    (R,fun i => (s i:F)*(C i+h*M i)) ∈ L.tower.S 0 := by
  intro i
  have h' := (L.D i 0).add_mem (hd i) ((L.D i 0).zsmul_mem (hR₀ i) (s i))
  change (R-s i • R₀+s i • R₀,(s i:F)*h*M i + s i • C i) ∈ L.D i 0 at h'
  rw [sub_add_cancel,zsmul_eq_mul,add_comm,mul_assoc,← mul_add] at h'
  exact h'

private theorem signs {s : Fin 4 → ℤ} {h a b : F}
    (hs : ∀ i, s i=1 ∨ s i= -1)
    (he : (fun i => (s i:F)*(C i+h*M i)) = a • A+b • B) :
    h=0 ∧ ((∀ i, s i=1) ∨ (∀ i, s i= -1)) := by
  have e (i : Fin 4) : (s i:F)*(C i+h*M i) = A i*a+B i*b := by
    rw [mul_comm (A i),mul_comm (B i)]
    exact congrFun he i
  have e2 (i : Fin 4) : (A i*a+B i*b)^2=(C i+h*M i)^2 := by
    rw [← e]
    rcases hs i with ht|ht <;> simp [ht]; ring
  obtain ⟨h0,hval⟩ := tangent_signs a b h
    (by rw [mul_comm 7 h]; exact e2 0)
    (by rw [mul_comm 7 h]; exact e2 1)
    (by rw [mul_comm 9 h]; exact e2 2)
    (by rw [mul_comm 12 h]; exact e2 3)
  subst h
  refine ⟨rfl, ?_⟩
  have hC : ∀ i : Fin 4, C i=A i+B i ∧ C i ≠ -C i := by decide +kernel
  rcases hval with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; intro i
    rcases hs i with ht|ht
    · exact ht
    · have he' := e i
      simp only [ht,Int.cast_neg,Int.cast_one,zero_mul,add_zero,neg_mul,
        mul_one,one_mul,← (hC i).1] at he'
      exact False.elim ((hC i).2 he'.symm)
  · right; intro i
    rcases hs i with ht|ht
    · have he' := e i
      simp only [ht,Int.cast_one,zero_mul,add_zero,one_mul,mul_neg,mul_one,
        ← neg_add,← (hC i).1] at he'
      exact False.elim ((hC i).2 he')
    · exact ht

private theorem transverse {a b h : F} (he : h • M=a • A+b • B) : h=0 := by
  have e (i : Fin 4) : A i*a+B i*b=M i*h := by
    rw [mul_comm (A i),mul_comm (B i),mul_comm (M i)]
    exact (congrFun he i).symm
  exact (tangent_independent a b h (e 0) (e 1) (e 2)).2.2

private theorem all_powers {z : ℤ} (h0 : (13:ℤ) ∣ z)
    (h : ∀ (k : ℕ) (d : ℤ), z=13^(k+1)*d → (d:F)=0) : z=0 := by
  have hp : ∀ k : ℕ, (13:ℤ)^(k+1) ∣ z := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      obtain ⟨d,hd⟩ := ih
      obtain ⟨d',hd'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mp (h k d hd)
      refine ⟨d',?_⟩
      rw [hd,hd',pow_succ (13:ℤ) (k+1),mul_assoc]; rfl
  by_contra hz
  have hh := Int.natAbs_dvd_natAbs.mpr (hp z.natAbs)
  rw [Int.natAbs_pow] at hh
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hh
  have hlt : z.natAbs+1 < (13:ℕ)^(z.natAbs+1) := Nat.lt_pow_self (by decide)
  change (13:ℕ)^(z.natAbs+1) ≤ z.natAbs at hle
  omega

variable [Module.Finite ℤ G]

theorem diagonal {m n : ℕ} (hm : ¬13 ∣ m) (he : (n:F)^2=(m:F)^2)
    (hr : Module.finrank ℤ G ≤ 2)
    {P Q R₀ R : G} (hP : (P,A) ∈ L.tower.S 0) (hQ : (Q,B) ∈ L.tower.S 0)
    (hR₀ : (R₀,C) ∈ L.tower.S 0)
    {s : Fin 4 → ℤ} (hs : ∀ i, s i=1 ∨ s i= -1)
    (hd : ∀ (k : ℕ) (d : ℤ), (m:ℤ)^2-(n:ℤ)^2=13^(k+1)*d →
      ∀ i, (R-s i • R₀,(s i:F)*((d:F)/(-3*(m:F)^2))*M i) ∈ L.D i k) :
    m=n := by
  let z := (m:ℤ)^2-(n:ℤ)^2
  have h0 : (13:ℤ) ∣ z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 13).mp
    simp [z,he]
  obtain ⟨d,hd'⟩ := h0
  have hfirst := L.combine hR₀ (hd 0 d (by simpa using hd'))
  obtain ⟨a,b,hab⟩ := L.tower.rank_span hr hP hQ hfirst
  have ss : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ ∀ i, s i=e := by
    rcases (signs hs hab).2 with h|h
    · exact ⟨1,Or.inl rfl,h⟩
    · exact ⟨-1,Or.inr rfl,h⟩
  obtain ⟨e,he',heq⟩ := ss
  have hz : z=0 := by
    apply all_powers ⟨d,hd'⟩
    intro k w hw
    have ht : (R-e • R₀,((e:F)*((w:F)/(-3*(m:F)^2))) • M) ∈ L.tower.S k := by
      intro i
      have hl := hd k w hw i
      rw [heq i] at hl
      exact hl
    obtain ⟨a',b',hab'⟩ := L.tower.rank_span hr hP hQ ht
    have hp := transverse hab'
    have hn : (m:F) ≠ 0 := mt (ZMod.natCast_eq_zero_iff m 13).mp hm
    have h3 : (-3:F) ≠ 0 := by decide
    have hne : (e:F) ≠ 0 := by rcases he' with h|h <;> simp [h]
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left hne)).resolve_right
      (mul_ne_zero h3 (pow_ne_zero 2 hn))
  have hs' : (m:ℤ)^2=(n:ℤ)^2 := sub_eq_zero.mp hz
  have hnat : m^2=n^2 := by exact_mod_cast hs'
  exact (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp hnat

end Places
end FctCube8.C5

end Bundled_C5Chabauty

/- C5Chart -/
section Bundled_C5Chart

namespace FctCube8.C5
variable {O : Type*} [CommRing O]

def num (x u y : O) := x^2+x*y+y^2+2*(x+y)*u+2*u^2
def den (D y u v : O) := D-2*y^2-2*y*(u+v)
def lead (a : O) := 1+2*a+2*a^2

structure Chart (G O : Type*) [AddCommGroup G] [CommRing O] where
  ρ : O →+* F
  local_unit : ∀ {x}, ρ x ≠ 0 → IsUnit x
  D : O
  Dunit : ρ D≠0
  represents : G → O → O → Prop
  origin : represents 0 0 0
  trivial : ∀ {x u}, represents 0 x u → x=0
  neg : ∀ {g x u}, represents g x u → represents (-g) (-x) (-u)
  equation : ∀ {g x u}, represents g x u → D*u=x^3+2*x^2*u+2*x*u^2
  chord : ∀ {g h x u y v a b c}, represents g x u → represents h y v →
    IsUnit (den D y u v) → a*den D y u v=num x u y →
    b=u-a*x → IsUnit (lead a) → c*lead a=2*b*(1+2*a) →
    represents (g+h) (x+y+c) (a*(x+y+c)-b)

namespace Chart
variable {G : Type*} [AddCommGroup G] (L : Chart G O)

theorem cubic {g : G} {t u : O} (h : L.represents g t u) (ht : L.ρ t=0) :
    t^3 ∣ u := by
  have hu : IsUnit (L.D-2*t^2-2*t*u) := by
    apply L.local_unit
    simpa [ht] using L.Dunit
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  refine ⟨a, ?_⟩
  calc
    u = u*((L.D-2*t^2-2*t*u)*a) := by rw [ha,mul_one]
    _ = t^3*a := by linear_combination a * L.equation h

theorem add_cubic {g h : G} {p x y u v : O}
    (hp : L.ρ p=0) (hg : L.represents g (p*x) u) (hh : L.represents h (p*y) v) :
    ∃ c w : O, L.represents (g+h) (p*(x+y+p^2*c)) w := by
  have hu : p^3 ∣ u := dvd_trans (by rw [mul_pow]; exact dvd_mul_right _ _ : p^3 ∣ (p*x)^3)
    (L.cubic hg (by rw [map_mul,hp,zero_mul]))
  obtain ⟨U,rfl⟩ := hu
  let E := den L.D (p*y) (p^3*U) v
  have hE : IsUnit E := by
    apply L.local_unit
    simpa [E,den,hp] using L.Dunit
  obtain ⟨i,hi⟩ := hE.exists_right_inv
  let A₀ := (x^2+x*y+y^2+2*p^2*(x+y)*U+2*p^4*U^2)*i
  let a := p^2*A₀
  have ha : a*E=num (p*x) (p^3*U) (p*y) := by
    unfold a A₀ num
    rw [mul_assoc (p^2) _ E,mul_assoc _ i E,mul_comm i E,hi]
    ring
  let B₀ := U-A₀*x
  have hb : p^3*B₀=p^3*U-a*(p*x) := by unfold B₀ a; ring
  have hq : IsUnit (lead a) := by
    apply L.local_unit
    simp [lead,a,hp]; decide
  obtain ⟨j,hj⟩ := hq.exists_right_inv
  let C₀ := 2*B₀*(1+2*a)*j
  have hc : (p^3*C₀)*lead a=2*(p^3*B₀)*(1+2*a) := by
    unfold C₀
    rw [mul_assoc (p^3) _ (lead a),mul_assoc _ j (lead a),mul_comm j (lead a),hj]
    ring
  have hadd := L.chord hg hh hE ha hb hq hc
  refine ⟨C₀,a*(p*x+p*y+p^3*C₀)-p^3*B₀,?_⟩
  rw [show p*(x+y+p^2*C₀)=p*x+p*y+p^3*C₀ by ring]
  exact hadd

theorem mul_cubic {g : G} {p x u : O} (hp : L.ρ p=0)
    (hg : L.represents g (p*x) u) (n : ℕ) :
    ∃ c w : O, L.represents (n • g) (p*((n:O)*x+p^2*c)) w := by
  induction n with
  | zero => exact ⟨0,0,by simpa using L.origin⟩
  | succ n ih =>
    obtain ⟨c,w,hw⟩ := ih
    obtain ⟨c',w',hw'⟩ := L.add_cubic hp hw hg
    exact ⟨c+c',w',by
      rw [succ_nsmul,Nat.cast_succ,show ((n:O)+1)*x+p^2*(c+c')=
        ((n:O)*x+p^2*c)+x+p^2*c' by ring]
      exact hw'⟩

variable [IsDomain O] [CharZero O]

def p (k : ℕ) : O := 13^(k+1)

omit [IsDomain O] [CharZero O] in
theorem red_p (k : ℕ) : L.ρ (p k) = 0 := by
  unfold p
  rw [map_pow,map_ofNat,show (13:F)=0 by decide,zero_pow (Nat.succ_ne_zero _)]

def digits (k : ℕ) : AddSubgroup (G × F) :=
  { carrier := {z | ∃ x u : O, L.represents z.1 (p k*x) u ∧ L.ρ x=z.2}
    zero_mem' := ⟨0,0,by simpa using L.origin,map_zero _⟩, add_mem' := by
      rintro ⟨g,r⟩ ⟨h,s⟩ ⟨x,u,hx,hr⟩ ⟨y,v,hy,hs⟩
      obtain ⟨c,w,hw⟩ := L.add_cubic (L.red_p k) hx hy
      refine ⟨_,_,hw,?_⟩
      simp only [map_add,map_mul,map_pow,hr,hs,L.red_p,zero_pow (by decide : 2≠0),
        zero_mul,add_zero]
      rfl
    neg_mem' := by
      rintro ⟨g,r⟩ ⟨x,u,hx,hr⟩
      exact ⟨-x,-u,by rw [mul_neg]; exact L.neg hx,by rw [map_neg,hr]; rfl⟩ }

theorem zero_digit {k : ℕ} {v : F} (h : ((0:G),v) ∈ L.digits k) : v=0 := by
  obtain ⟨x,u,hx,hr⟩ := h
  have hx0 := (mul_eq_zero.mp (L.trivial hx)).resolve_left
    (pow_ne_zero (k+1) (show (13:O)≠0 by norm_num))
  change L.ρ x=v at hr
  rw [← hr,hx0,map_zero]

theorem raise {k : ℕ} {g : G} {v : F} (h : (g,v) ∈ L.digits k) :
    ((13:ℤ) • g,v) ∈ L.digits (k+1) := by
  obtain ⟨x,u,hx,hr⟩ := h
  obtain ⟨c,w,hw⟩ := L.mul_cubic (L.red_p k) hx 13
  refine ⟨x+p k*13^k*c,w,?_,?_⟩
  · change L.represents ((13:ℤ) • g) _ _
    rw [show (13:ℤ)=(↑(13:ℕ):ℤ) by rfl,natCast_zsmul]
    change L.represents ((13:ℕ) • g) (p k*((↑(13:ℕ):O)*x+p k^2*c)) w at hw
    rw [show p (k+1)*(x+p k*13^k*c)=p k*((↑(13:ℕ):O)*x+p k^2*c) by
      unfold p; norm_num; ring]
    exact hw
  · rw [map_add,map_mul,map_mul,L.red_p,zero_mul,zero_mul,add_zero]
    exact hr

end Chart

def Chart.places {G : Type*} [AddCommGroup G] [IsDomain O] [CharZero O]
    (L : Fin 4 → Chart G O) : Places G where
  D i := (L i).digits
  zero {i} := (L i).zero_digit
  step {i} := (L i).raise

end FctCube8.C5

end Bundled_C5Chart

/- C5Vieta -/
section Bundled_C5Vieta

namespace FctCube8.C5
namespace Vieta
variable {K : Type*} [Field K] {D x u y v a b c z w : K}

theorem intercept (hx : D*u=x^3+2*x^2*u+2*x*u^2)
    (hy : D*v=y^3+2*y^2*v+2*y*v^2)
    (hd : den D y u v≠0) (ha : a*den D y u v=num x u y) (hb : b=u-a*x) :
    v=a*y+b := by
  apply mul_right_cancel₀ hd
  unfold den num at *
  linear_combination hy-hx-(y-x)*ha-(D-2*y^2-2*y*(u+v))*hb

theorem tangent (hx : D*u=x^3+2*x^2*u+2*x*u^2)
    (ha : a*den D x u u=num x u x) (hb : b=u-a*x) :
    b*(3*x^2+4*x*u+2*u^2)+2*a*D*u=0 := by
  unfold den num at *
  linear_combination (3*x^2+4*x*u+2*u^2)*hb - u*ha + 3*a*hx

theorem relations (hx : D*u=x^3+2*x^2*u+2*x*u^2)
    (ha : a*den D y u v=num x u y) (hu : u=a*x+b) (hv : v=a*y+b)
    (hc : c*lead a=2*b*(1+2*a)) (hz : z= -(x+y+c)) (hw : w=a*z+b) :
    lead a*(u*v*w)=b^3 ∧ lead a*(x*v*w+y*u*w+z*u*v)=b*(D*a^2-2*b^2) ∧
      lead a*(x*y*z)=D*b := by
  subst u v w
  have s1 : lead a*(x+y+z)= -2*b*(1+2*a) := by
    rw [hz]
    linear_combination -hc
  have s2 : lead a*(x*y+x*z+y*z)=2*b^2-D*a := by
    rw [hz]
    unfold den num lead at *
    linear_combination ha-(x+y)*hc
  have s3 : lead a*(x*y*z)=D*b := by
    unfold lead at *
    linear_combination -hx-x^2*s1+x*s2
  refine ⟨?_,?_,s3⟩
  · unfold lead at *
    linear_combination a^3*s3+a^2*b*s2+a*b^2*s1
  · linear_combination 3*a^2*s3+2*a*b*s2+b^2*s1

theorem opposite (hu : u=a*x+b) (hv : v=a*y+b)
    (hc : c*lead a=2*b*(1+2*a)) (hb : b=0) (hl : lead a≠0)
    (hn : u≠0) (hm : v≠0)
    (hs : lead a*(x*y*(-(x+y+c)))=D*b) : y= -x ∧ v= -u ∧ c=0 := by
  subst b
  simp only [add_zero] at hu hv
  have hx : x ≠ 0 := fun he => hn (by rw [hu,he,mul_zero])
  have hy : y ≠ 0 := fun he => hm (by rw [hv,he,mul_zero])
  have hz : c=0 := (mul_eq_zero.mp (by simpa using hc : c*lead a=0)).resolve_right hl
  have hxy : -(x+y+c)=0 := (mul_eq_zero.mp ((mul_eq_zero.mp
    (by simpa using hs : lead a*(x*y*(-(x+y+c)))=0)).resolve_left hl)).resolve_left
      (mul_ne_zero hx hy)
  have h : y= -x := by linear_combination -hxy - hz
  exact ⟨h,by rw [hu,hv,h,mul_neg], hz⟩

theorem affine_sum (hprod : lead a*(u*v*w)=b^3)
    (hsum : lead a*(x*v*w+y*u*w+z*u*v)=b*(D*a^2-2*b^2))
    (hb : b≠0) (hu : u≠0) (hv : v≠0) (hw : w≠0) :
    x/u+y/v+z/w=D*(a/b)^2-2 := by
  apply mul_right_cancel₀ (pow_ne_zero 3 hb)
  calc
    (x/u+y/v+z/w)*b^3 = (x/u+y/v+z/w)*(lead a*(u*v*w)) := by rw [hprod]
    _ = lead a*(x*v*w+y*u*w+z*u*v) := by field_simp
    _ = _ := by rw [hsum]; field_simp

end Vieta
end FctCube8.C5

end Bundled_C5Vieta

/- C5Affine -/
section Bundled_C5Affine

namespace FctCube8.C5.E7

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {D : K}

def curve (D : K) : Affine K := ⟨0,2*D,0,2*D^2,0⟩

theorem discr (D : K) : (curve D).Δ= -256*D^6 := by
  simp only [curve,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
  ring

theorem elliptic [CharZero K] (hD : D≠0) : (curve D).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr <| by rw [discr]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hD)⟩

theorem negY (X Y : K) : (curve D).negY X Y= -Y := by
  simp [curve,WeierstrassCurve.Affine.negY]

theorem eqn {X Y : K} : (curve D).Equation X Y ↔ Y^2=X^3+2*D*X^2+2*D^2*X := by
  simp [curve,equation_iff]

theorem monic {X Y : K} (h : D*Y^2=X^3+2*X^2+2*X) :
    (curve D).Equation (D*X) (D^2*Y) := by
  rw [eqn]
  linear_combination D^3*h

def Rep (g : (curve D).Point) (x u : K) : Prop :=
  match g with
  | .zero => x=0 ∧ u=0
  | .some X Y _ => X*u=D*x ∧ Y*u=D^2

private theorem both_ne {Y u : K} (hD : D≠0) (hu : Y*u=D^2) : Y≠0 ∧ u≠0 :=
  mul_ne_zero_iff.mp (show Y*u≠0 by rw [hu]; exact pow_ne_zero 2 hD)

theorem rep_eqn (hD : D≠0) {g : (curve D).Point} {x u : K}
    (hg : Rep g x u) : D*u=x^3+2*x^2*u+2*x*u^2 := by
  cases g with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hg
    ring
  | some X Y h =>
    obtain ⟨hX,hY⟩ := hg
    have he := eqn.mp h.1
    have e : (Y*u)^2*u=(X*u)^3+2*D*(X*u)^2*u+2*D^2*(X*u)*u^2 := by
      linear_combination u^3*he
    rw [hX,hY] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 hD)
    linear_combination e

theorem rep_neg {g : (curve D).Point} {x u : K} (hg : Rep g x u) :
    Rep (-g) (-x) (-u) := by
  cases g with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hg
    exact ⟨neg_zero,neg_zero⟩
  | some X Y h =>
    obtain ⟨hX,hY⟩ := hg
    rw [Point.neg_some]
    change X*(-u)=D*(-x) ∧ (curve D).negY X Y*(-u)=D^2
    simp only [negY,mul_neg,neg_mul,neg_neg,hX,hY,and_self]

variable {x u y v a b c X Y X' Y' : K}

private theorem line (hD : D≠0) (hX : X*u=D*x) (hY : Y*u=D^2)
    (hu : u=a*x+b) : a*D*X+b*Y=D^2 := by
  apply mul_right_cancel₀ (both_ne hD hY).2
  linear_combination a*D*hX+b*hY-D^2*hu

section Addition
variable [CharZero K] [DecidableEq K]

theorem secant (hD : D≠0) (hx : D*u=x^3+2*x^2*u+2*x*u^2)
    (hX : X*u=D*x) (hY : Y*u=D^2) (hX' : X'*v=D*y) (hY' : Y'*v=D^2)
    (hu : u=a*x+b) (hv : v=a*y+b)
    (ha : a*den D y u v=num x u y) (hb : b≠0) :
    ¬(X=X' ∧ Y=(curve D).negY X' Y') ∧ (curve D).slope X X' Y Y'= -(D*a)/b := by
  have hl := line hD hX hY hu
  have hl' := line hD hX' hY' hv
  by_cases he : X=X'
  · subst X'
    have hyy : Y=Y' := by apply mul_left_cancel₀ hb; linear_combination hl-hl'
    subst Y'
    obtain ⟨hYn,hun⟩ := both_ne hD hY
    have hvu : v=u := mul_left_cancel₀ hYn (hY'.trans hY.symm)
    clear hv
    subst v
    have hyx : y=x := mul_left_cancel₀ hD (hX'.symm.trans hX)
    subst y
    have hneg : Y ≠ (curve D).negY X Y := by
      rw [negY]
      intro h
      apply hYn
      linear_combination h/2
    refine ⟨fun h => hneg h.2, ?_⟩
    rw [slope_of_Y_ne rfl hneg,negY]
    have ht := Vieta.tangent hx ha (show b=u-a*x by linear_combination -hu)
    have hh : b*(3*X^2+4*D*X+2*D^2)+2*a*D*Y=0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hun)
      calc
        _ = b*(3*(X*u)^2+4*D*(X*u)*u+2*D^2*u^2)+2*a*D*(Y*u)*u := by ring
        _ = _ := by rw [hX,hY]; linear_combination D^2*ht
    have hn : Y- -Y ≠ 0 := by rw [sub_neg_eq_add,← two_mul]; exact mul_ne_zero (by norm_num) hYn
    rw [div_eq_div_iff hn hb]
    simp only [curve]
    linear_combination hh
  · refine ⟨fun h => he h.1,?_⟩
    rw [slope_of_X_ne he,div_eq_div_iff (sub_ne_zero.mpr he) hb]
    linear_combination hl-hl'

theorem rep_add (hD : D≠0) {g h : (curve D).Point}
    (hg : Rep g x u) (hh : Rep h y v)
    (hd : den D y u v ≠ 0) (ha : a*den D y u v=num x u y)
    (hb : b=u-a*x) (hl : lead a≠0) (hc : c*lead a=2*b*(1+2*a)) :
    Rep (g+h) (x+y+c) (a*(x+y+c)-b) := by
  have hx := rep_eqn hD hg
  have hy := rep_eqn hD hh
  have hu : u=a*x+b := by rw [hb]; ring
  have hv := Vieta.intercept hx hy hd ha hb
  have hzero (h0 : b=0) : c=0 := (mul_eq_zero.mp
    (show c*lead a=0 by rw [hc,h0]; ring)).resolve_right hl
  cases g with
  | zero =>
    obtain ⟨rfl,rfl⟩ := hg
    have h0 : b=0 := by rw [hb]; ring
    rw [hzero h0,h0,zero_add,add_zero,sub_zero]
    rw [h0, add_zero] at hv
    rw [← hv]
    exact hh
  | some X Y hg' =>
    obtain ⟨hX,hY⟩ := hg
    cases h with
    | zero =>
      obtain ⟨rfl,rfl⟩ := hh
      have h0 : b=0 := by simpa using hv.symm
      rw [hzero h0,h0,add_zero,add_zero,sub_zero]
      rw [h0,add_zero] at hu
      rw [← hu]
      exact ⟨hX,hY⟩
    | some X' Y' hh' =>
      let z := -(x+y+c)
      let w := a*z+b
      obtain ⟨hX',hY'⟩ := hh
      have hun := (both_ne hD hY).2
      have hvn := (both_ne hD hY').2
      obtain ⟨hprod,hsum,h3⟩ := Vieta.relations hx ha hu hv hc
        (show z= -(x+y+c) by rfl) (show w=a*z+b by rfl)
      by_cases hb0 : b=0
      · obtain ⟨hyx,hvu,hc0⟩ := Vieta.opposite hu hv hc hb0 hl hun hvn h3
        have hxx : X=X' := by
          apply mul_right_cancel₀ hun
          rw [hvu,hyx] at hX'
          linear_combination hX+hX'
        have hyy : Y=(curve D).negY X' Y' := by
          rw [negY]
          apply mul_right_cancel₀ hun
          rw [hvu] at hY'
          linear_combination hY-hY'
        rw [Point.add_of_Y_eq hxx hyy,hyx,hc0,hb0,add_neg_cancel,add_zero,mul_zero,sub_zero]
        exact ⟨rfl,rfl⟩
      obtain ⟨hne,hsl⟩ := secant hD hx hX hY hX' hY' hu hv ha hb0
      have hwn : w≠0 := by
        intro hw
        apply pow_ne_zero 3 hb0
        rw [← hprod,hw,mul_zero,mul_zero]
      have hs := Vieta.affine_sum hprod hsum hb0 hun hvn hwn
      let l := (curve D).slope X X' Y Y'
      let X₃ := (curve D).addX X X' l
      let Y₃ := (curve D).addY X X' Y l
      have hX3 : X₃*w=D*z := by
        have et : X=D*(x/u) := by rw [← mul_div_assoc]; exact (eq_div_iff hun).mpr hX
        have et' : X'=D*(y/v) := by rw [← mul_div_assoc]; exact (eq_div_iff hvn).mpr hX'
        have hX3' : X₃=D*(z/w) := by
          unfold X₃ l
          rw [hsl]
          change (-(D*a)/b)^2 + 0*(-(D*a)/b) - 2*D-X-X'=D*(z/w)
          rw [et,et']
          linear_combination (norm := (field_simp; ring)) -D*hs
        rw [hX3',← mul_div_assoc,div_mul_cancel₀ _ hwn]
      have hY3 : Y₃*w= -(D^2) := by
        have hlin : a*D*X₃-b*Y₃=D^2 := by
          have he : Y₃= -(l*(X₃-X)+Y) := by
            unfold Y₃
            rw [addY,negY]
            rfl
          rw [he]
          have hl' : b*l= -(D*a) := by unfold l; rw [hsl,mul_div_cancel₀ _ hb0]
          linear_combination line hD hX hY hu+(X₃-X)*hl'
        apply mul_left_cancel₀ hb0
        have hw : w=a*z+b := rfl
        linear_combination a*D*hX3-w*hlin-D^2*hw
      rw [Point.add_some hne]
      change X₃*(a*(x+y+c)-b)=D*(x+y+c) ∧ Y₃*(a*(x+y+c)-b)=D^2
      rw [show a*(x+y+c)-b= -w by unfold w z; ring,
        show x+y+c= -z by unfold z; ring]
      simp only [mul_neg,hX3,hY3,neg_neg,and_self]

end Addition
end FctCube8.C5.E7

end Bundled_C5Affine

/- C5Calibration -/
section Bundled_C5Calibration

namespace FctCube8.C5.Calibration

abbrev Z := ZMod 169
abbrev Pt := Z × Z

def D (b : Z) := -(b^2+b)
def f (x : Z) := x^3+2*x^2+2*x
def df (x : Z) := 3*x^2+4*x+2
def good (b : Z) (R : Pt) : Bool := decide (D b * R.2^2 = f R.1)
def unit (x : Z) : Bool := decide (x.val % 13 ≠ 0)

def chain (b : Z) (H S : Pt) : List Z → Option Pt
  | [] => some S
  | l :: ls =>
    let (n,d) := if H = S then (df H.1, 2*D b*H.2) else (S.2-H.2, S.1-H.1)
    let x := D b*l^2-2-H.1-S.1
    let T := (x,l*(H.1-x)-H.2)
    if unit d && decide (d*l=n) && good b T then chain b H T ls else none

def calibrate (b : Z) (H : Pt) (ls : List Z) (c : ℕ) : Bool :=
  good b H && decide ((ls.length+2) ∣ 24) &&
    match chain b H H ls with
    | none => false
    | some S =>
      let (n,d) := if ls.isEmpty then (2*D b*H.2, df H.1) else (S.1-H.1,S.2-H.2)
      unit d && decide (n.val % 13 = 0) &&
        decide (((24/(ls.length+2) : ℕ) : Z)*n=13*c*d)

def row (b : Z) (P Q R : Pt) (p q r : List Z) (A B C M : ℕ) : Bool :=
  decide (b^4=3) &&
  decide (3*P.1= -9-6*b-6*b^2-b^3) &&
  decide (3*P.2=6+15*b+5*b^2+6*b^3) &&
  decide (12*Q.1= -9-9*b-3*b^2-b^3) &&
  decide (12*Q.2=3+6*b+4*b^2) &&
  decide (9*R.1= -9-b^3) &&
  decide (9*R.2=4+b+3*b^2-2*b^3) &&
  decide (3*b*(R.1+1)= -1) &&
  calibrate b P p A && calibrate b Q q B && calibrate b R r C &&
  decide ((A+B) % 13=C) && unit (2*b*R.2) &&
  decide ((2*b*R.2*M+24).val % 13=0)

set_option maxHeartbeats 3000000 in
theorem at_three :
    row 68 (159,8) (38,125) (139,83) [96,122]
      [9,91,40,1,104,74] [32,39,40,1,104,45] 12 7 6 7 = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem at_minus_two :
    row 141 (0,78) (34,149) (166,142) []
      [87,45,19,152] [66,80,132,27] 12 11 10 7 = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem at_minus_three :
    row 101 (98,143) (99,57) (28,90) []
      [157,70,44,53] [43] 10 7 4 9 = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem at_two :
    row 28 (69,117) (164,8) (1,6) []
      [51,8,151,116] [73,162,19,60] 4 7 11 12 = true := by
  decide +kernel

end FctCube8.C5.Calibration

end Bundled_C5Calibration

/- C5Local -/
section Bundled_C5Local

namespace FctCube8.C5.E7

open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Local {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K L O : Type*} [Field K] [Field L] [CommRing O]

structure Residue (O L : Type*) [CommRing O] [Field L] where
  ι : O →+* L
  inj : Function.Injective ι
  ρ : O →+* F
  τ : O →+* ZMod 169
  unit : ∀ {x}, ρ x≠0 → IsUnit x
  ker : ∀ x, ρ x=0 ↔ (13:O) ∣ x
  compat : ∀ x, ρ x=((τ x).val:F)
  lift : ∀ {Y : L} {x : O}, Y^2=ι x → ∃ y, ι y=Y

section Transfer
variable [CharZero L] {D : K} {d : L} (f : K →+* L)
    (hfd : f D=d) (hd : d≠0)

include hfd hd in
theorem transfer_ns {x y : K} (h : (curve D).Nonsingular x y) :
    (curve d).Nonsingular (f x) (f y) := by
  let _ := elliptic hd
  apply equation_iff_nonsingular.mp
  rw [eqn]
  simpa [hfd] using congrArg f (eqn.mp h.1)

variable [DecidableEq K] [DecidableEq L]

include hfd in
theorem transfer_slope (x y X Y : K) :
    f ((curve D).slope x X y Y) = (curve d).slope (f x) (f X) (f y) (f Y) := by
  have hm : (curve D).map f = curve d := by
    ext <;> simp [curve,hfd]
  rw [← hm,map_slope]

noncomputable def embed : (curve D).Point →+ (curve d).Point where
  toFun
    | .zero => 0
    | .some _ _ h => .some _ _ (transfer_ns f hfd hd h)
  map_zero' := rfl
  map_add' := by
    rintro (_| ⟨x,y,h⟩) (_| ⟨X,Y,H⟩)
    any_goals rfl
    by_cases he : x=X ∧ y=(curve D).negY X Y
    · have hf : f y=(curve d).negY (f X) (f Y) := by rw [he.2,negY,negY,map_neg]
      rw [Point.add_of_Y_eq he.1 he.2]
      exact (Point.add_of_Y_eq (congrArg f he.1) hf).symm
    have hn : ¬(f x=f X ∧ f y=(curve d).negY (f X) (f Y)) := by
      rintro ⟨hx,hy⟩
      apply he
      exact ⟨f.injective hx,f.injective (by rw [hy,negY,negY,map_neg])⟩
    rw [Point.add_some he]
    change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
    rw [Point.add_some hn,Point.some.injEq]
    simp only [addY,negY,negAddY,addX,map_sub,map_add,map_neg,map_mul,map_pow,
      transfer_slope f hfd]
    simp [curve,hfd]

theorem embed_some {x y : K} (h : (curve D).Nonsingular x y) :
    embed f hfd hd (Point.some _ _ h)=Point.some _ _ (transfer_ns f hfd hd h) := rfl

end Transfer

section LocalChart

variable [CharZero L] [DecidableEq L] [DecidableEq K] {D : K}
    (R : Residue O L) (f : K →+* L) (d : O)
    (hfd : f D=R.ι d) (hd : R.ρ d≠0)

omit [CharZero L] [DecidableEq L] in
include hd in
theorem image_ne : R.ι d ≠ 0 := by
  intro hz
  apply hd
  rw [R.inj (hz.trans (map_zero _).symm),map_zero]

noncomputable def localChart : Chart (curve D).Point O where
  ρ := R.ρ
  local_unit := R.unit
  D := d
  Dunit := hd
  represents g x u := Rep (embed f hfd (image_ne R d hd) g) (R.ι x) (R.ι u)
  origin := by rw [map_zero,map_zero]; exact ⟨rfl,rfl⟩
  trivial := by
    intro x u hg
    rw [map_zero] at hg
    exact R.inj ((show R.ι x=0 ∧ R.ι u=0 from hg).1.trans (map_zero _).symm)
  neg := by
    intro g x u hg
    rw [map_neg,map_neg,map_neg]
    exact rep_neg hg
  equation := by
    intro g x u hg
    apply R.inj
    simpa using rep_eqn (image_ne R d hd) hg
  chord := by
    intro g h x u y v a b c hg hh he ha hb hl hc
    rw [map_add,map_add,map_add,map_sub,map_mul,map_add,map_add]
    apply rep_add (image_ne R d hd) hg hh
    · simpa [den] using (he.map R.ι).ne_zero
    · simpa [den,num] using congrArg R.ι ha
    · simpa using congrArg R.ι hb
    · simpa [lead] using (hl.map R.ι).ne_zero
    · simpa [lead] using congrArg R.ι hc

end LocalChart
end FctCube8.C5.E7

end Bundled_C5Local

/- C5Chord -/
section Bundled_C5Chord

namespace FctCube8.C5.E7

open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Chord {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n

variable {K : Type*} [Field K] {D : K} {g h : (curve D).Point} {x y X Y n d : K}

def At (g : (curve D).Point) (x y : K) : Prop :=
  ∃ h : (curve D).Nonsingular (D*x) (D^2*y), g=Point.some _ _ h

theorem At.eq (hg : At g x y) (hD : D≠0) : D*y^2=x^3+2*x^2+2*x := by
  obtain ⟨hh,_⟩ := hg
  apply mul_left_cancel₀ (pow_ne_zero 3 hD)
  linear_combination eqn.mp hh.1

theorem At.neg (hg : At g x y) : At (-g) x (-y) := by
  obtain ⟨hh,rfl⟩ := hg
  unfold At
  rw [Point.neg_some,mul_neg,← negY (D:=D) (D*x) (D^2*y)]
  exact ⟨_,rfl⟩

variable [DecidableEq K]

def Chord (g : (curve D).Point) (x y X n d : K) : Prop :=
  if d=0 then g=0 else
    let z := D*(n/d)^2-2-x-X
    At g z ((n/d)*(x-z)-y)

theorem At.add_slope (hg : At g x y) (hh : At h X Y)
    (hn : ¬(D*x=D*X ∧ D^2*y=(curve D).negY (D*X) (D^2*Y)))
    (hs : (curve D).slope (D*x) (D*X) (D^2*y) (D^2*Y)=D*(n/d))
    (hd : d≠0) : Chord (g+h) x y X n d := by
  obtain ⟨hx,rfl⟩ := hg
  obtain ⟨hX,rfl⟩ := hh
  rw [Chord,ite_eq_right hd,Point.add_some hn]
  let z := D*(n/d)^2-2-x-X
  have he : (curve D).addX (D*x) (D*X) ((curve D).slope (D*x) (D*X) (D^2*y) (D^2*Y)) = D*z := by
    rw [hs]; simp only [addX,curve,z]; ring
  have hy : (curve D).addY (D*x) (D*X) (D^2*y) ((curve D).slope (D*x) (D*X) (D^2*y) (D^2*Y))
      = D^2*((n/d)*(x-z)-y) := by
    rw [addY,negY,negAddY,he,hs]; ring
  change At _ z ((n/d)*(x-z)-y)
  unfold At
  rw [← hy,← he]
  exact ⟨_,rfl⟩

theorem At.vertical (hg : At g x y) (hh : At h X Y)
    (hx : x=X) (hy : y= -Y) : g+h=0 := by
  obtain ⟨hh₁,rfl⟩ := hg
  obtain ⟨hh₂,rfl⟩ := hh
  exact Point.add_of_Y_eq (by rw [hx]) (by rw [negY,hy,mul_neg])

theorem At.ordinary (hg : At g x y) (hh : At h X Y) (hD : D≠0)
    (hd : x≠X ∨ y≠Y) : Chord (g+h) x y X (y-Y) (x-X) := by
  by_cases hx : x=X
  · have ey := hd.resolve_left (not_not.mpr hx)
    rw [Chord,ite_eq_left (sub_eq_zero.mpr hx)]
    have hs : y^2=Y^2 := by
      apply mul_left_cancel₀ hD
      rw [hg.eq hD,hh.eq hD,hx]
    exact hg.vertical hh hx ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left ey)
  · have hn : D*x≠D*X := fun he => hx (mul_left_cancel₀ hD he)
    apply hg.add_slope hh (fun h => hn h.1) _ (sub_ne_zero.mpr hx)
    rw [slope_of_X_ne hn,← mul_sub,← mul_sub]
    have hxx := sub_ne_zero.mpr hx
    field_simp

def diff (x X : K) := x^2+x*X+X^2+2*(x+X)+2

theorem At.symmetric (hg : At g x y) (hh : At h X Y) (hD : D≠0)
    (hc : y+Y≠0 ∨ x=X) :
    Chord (g+h) x y X (diff x X) (D*(y+Y)) := by
  by_cases hn : y+Y=0
  · rw [Chord,ite_eq_left (by rw [hn,mul_zero])]
    exact hg.vertical hh (hc.resolve_left (not_not.mpr hn)) (eq_neg_of_add_eq_zero_left hn)
  have hn' : D^2*y ≠ (curve D).negY (D*X) (D^2*Y) := by
    rw [negY,← mul_neg]
    intro h
    exact hn (eq_neg_iff_add_eq_zero.mp (mul_left_cancel₀ (pow_ne_zero 2 hD) h))
  apply hg.add_slope hh (fun h => hn' h.2) _ (mul_ne_zero hD hn)
  by_cases hx : x=X
  · subst X
    have hy : y=Y := by
      have h2 : y^2=Y^2 := by
        apply mul_left_cancel₀ hD
        rw [hg.eq hD,hh.eq hD]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_right
        (mt eq_neg_iff_add_eq_zero.mp hn)
    subst Y
    rw [slope_of_Y_ne rfl hn',negY,sub_neg_eq_add,← mul_add]
    simp only [curve,diff,zero_mul,sub_zero]
    field_simp
    ring
  · have hxx : D*x≠D*X := fun he => hx (mul_left_cancel₀ hD he)
    rw [slope_of_X_ne hxx,← mul_sub,← mul_sub]
    have hn'' := sub_ne_zero.mpr hx
    unfold diff
    field_simp
    linear_combination hg.eq hD-hh.eq hD

end FctCube8.C5.E7

end Bundled_C5Chord

/- C5Vertical -/
section Bundled_C5Vertical

namespace FctCube8.C5.E7

open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Vertical {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O] {D : K}

structure Branch (O L : Type*) [CommRing O] [Field L] (D : K) where
  R : Residue O L
  f : K →+* L
  d : O
  hfd : f D=R.ι d
  hd : R.ρ d ≠ 0

namespace Branch

variable [DecidableEq K] [DecidableEq L] [CharZero L] (B : Branch O L D)

noncomputable def loc : (curve D).Point →+ (curve (B.R.ι B.d)).Point :=
  embed B.f B.hfd (image_ne B.R B.d B.hd)

noncomputable def chart := localChart B.R B.f B.d B.hfd B.hd

def Marks (g : (curve D).Point) (x y : O) : Prop :=
  At (B.loc g) (B.R.ι x) (B.R.ι y)

def Sums (g : (curve D).Point) (x y X n d : O) : Prop :=
  Chord (B.loc g) (B.R.ι x) (B.R.ι y) (B.R.ι X) (B.R.ι n) (B.R.ι d)

variable {B} {g h : (curve D).Point} {x y X Y n d : O}

theorem Marks.neg (hg : B.Marks g x y) : B.Marks (-g) x (-y) := by
  rw [Marks,map_neg,map_neg]
  exact At.neg hg

theorem Marks.ordinary (hg : B.Marks g x y) (hh : B.Marks h X Y) (hd : x≠X ∨ y≠Y) :
    B.Sums (g+h) x y X (y-Y) (x-X) := by
  rw [Sums,map_add,map_sub,map_sub]
  apply At.ordinary hg hh (image_ne B.R B.d B.hd)
  exact hd.imp (fun hn he => hn (B.R.inj he)) (fun hn he => hn (B.R.inj he))

def divided (x X : O) := x^2+x*X+X^2+2*(x+X)+2

theorem Marks.symmetric (hg : B.Marks g x y) (hh : B.Marks h X Y)
    (hc : y+Y≠0 ∨ x=X) :
    B.Sums (g+h) x y X (divided x X) (B.d*(y+Y)) := by
  rw [Sums,map_add]
  have he : B.R.ι (divided x X)=diff (B.R.ι x) (B.R.ι X) := by simp [divided,diff]
  rw [he,map_mul,map_add]
  apply At.symmetric hg hh (image_ne B.R B.d B.hd)
  exact hc.imp (fun h e => h (B.R.inj (by rw [map_add,e,map_zero]))) (congrArg _)

theorem Sums.integral {r : O} (hc : B.Sums g x y X n d) (hd : d≠0)
    (hr : d*r=n) :
    let z := B.d*r^2-2-x-X
    B.Marks g z (r*(x-z)-y) := by
  have hd' : B.R.ι d ≠ 0 := fun h => hd (B.R.inj (h.trans (map_zero _).symm))
  have he : B.R.ι n / B.R.ι d = B.R.ι r :=
    (div_eq_iff hd').mpr (by rw [← map_mul,mul_comm r,hr])
  rw [Sums,Chord,ite_eq_right hd',he] at hc
  simpa [Marks] using hc

private theorem near_infinity {d D n x y X r t j : L} {g : (curve D).Point}
    (hc : Chord g x y X n d) (hd : d=t*r)
    (hj : (n*((D*n^2-d^2*(2+x+X))-d^2*x)+d^3*y)*j=1) :
    Rep (-g) (t*(r*(D*n^2-d^2*(2+x+X))*j)) (d^3*j) := by
  by_cases hd0 : d=0
  · rw [Chord,ite_eq_left hd0] at hc
    rw [hc, show -(0 : (curve D).Point) = 0 from neg_eq_zero.mpr rfl]
    change t*(r*(D*n^2-d^2*(2+x+X))*j)=0 ∧ d^3*j=0
    rw [← mul_assoc,← mul_assoc,← hd,hd0]
    constructor <;> ring
  rw [Chord,ite_eq_right hd0] at hc
  obtain ⟨hh,rfl⟩ := hc
  rw [Point.neg_some]
  let z := D*(n/d)^2-2-x-X
  change (D*z)*(d^3*j)=D*(t*(r*(D*n^2-d^2*(2+x+X))*j)) ∧
    (curve D).negY (D*z) (D^2*((n/d)*(x-z)-y))*(d^3*j)=D^2
  have hz : z*d^2=D*n^2-d^2*(2+x+X) := by unfold z; field_simp; ring
  refine ⟨?_,?_⟩
  · rw [← mul_assoc t,← mul_assoc t,← hd]
    linear_combination D*d*j*hz
  · rw [negY]
    calc
      _ = D^2*((n*(z*d^2-d^2*x)+d^3*y)*j) := by field_simp; ring
      _ = _ := by rw [hz,hj,mul_one]

theorem Sums.reversed (hc : B.Sums g x y X n d)
    (hn : B.R.ρ n≠0) {k : ℕ} {r : O} (hd : d=Chart.p k*r) :
    (-g,B.R.ρ r / B.R.ρ n) ∈ B.chart.digits k := by
  let z := B.d*n^2-d^2*(2+x+X)
  let w := n*(z-d^2*x)+d^3*y
  have hd0 : B.R.ρ d=0 := by
    rw [hd,map_mul]
    change B.chart.ρ (Chart.p k)*_=0
    rw [B.chart.red_p,zero_mul]
  have hw : B.R.ρ w=B.R.ρ n*B.R.ρ z := by simp [w,hd0]
  have hz : B.R.ρ z ≠ 0 := by
    simpa [z,hd0] using mul_ne_zero B.hd (pow_ne_zero 2 hn)
  have hu : IsUnit w := B.R.unit (hw ▸ mul_ne_zero hn hz)
  obtain ⟨j,hj⟩ := hu.exists_right_inv
  refine ⟨r*z*j,d^3*j,?_,?_⟩
  · change Rep (B.loc (-g)) (B.R.ι (Chart.p k*(r*z*j))) (B.R.ι (d^3*j))
    rw [map_neg]
    have hd' := congrArg B.R.ι hd
    rw [map_mul] at hd'
    have hj' := congrArg B.R.ι hj
    simp only [w,z,map_mul,map_pow,map_sub,map_add,map_ofNat,map_one] at hj'
    simpa only [z,map_mul,map_pow,map_sub,map_add,map_ofNat] using near_infinity hc hd' hj'
  · change B.R.ρ (r*z*j)=B.R.ρ r / B.R.ρ n
    rw [map_mul,map_mul,eq_div_iff hn]
    have hh := congrArg B.R.ρ hj
    rw [map_mul,hw,map_one] at hh
    linear_combination B.R.ρ r * hh

end Branch
end FctCube8.C5.E7

end Bundled_C5Vertical

/- C5Chain -/
section Bundled_C5Chain

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine Calibration
@[local simp] private theorem local_map_ofNat_C5Chain {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O]

namespace Residue

theorem unit_iff (R : Residue O L) (x : O) :
    Calibration.unit (R.τ x)=true ↔ R.ρ x≠0 := by
  rw [Calibration.unit,decide_eq_true_eq,ne_eq,ne_eq,R.compat,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

theorem zero_iff (R : Residue O L) (x : O) :
    (R.τ x).val % 13=0 ↔ R.ρ x=0 := by
  rw [R.compat,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

theorem solve {R : Residue O L} {n d : O} {l : Z}
    (hd : Calibration.unit (R.τ d)=true) (hl : R.τ d*l=R.τ n) :
    ∃ r : O, d*r=n ∧ R.τ r=l := by
  have hu := R.unit ((R.unit_iff d).mp hd)
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  have hr : d*(u*n)=n := by rw [← mul_assoc,hu',one_mul]
  exact ⟨u*n,hr,(hu.map R.τ).mul_left_cancel (by rw [← map_mul,hr,hl])⟩

end Residue

namespace Branch

variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L D₀} {g h : (curve D₀).Point}
    {x y X Y n d : O} {l b : Z} {H S T : Pt}

def Track (B : Branch O L D₀) (g : (curve D₀).Point) (H : Pt) : Prop :=
    ∃ x y, B.Marks g x y ∧ B.R.τ x=H.1 ∧ B.R.τ y=H.2

theorem Sums.track (hc : B.Sums g x y X n d) (hd : unit (B.R.τ d)=true)
    (hl : B.R.τ d*l=B.R.τ n) :
    let z := B.R.τ B.d*l^2-2-B.R.τ x-B.R.τ X
    B.Track g (z,l*(B.R.τ x-z)-B.R.τ y) := by
  obtain ⟨r,hr,hr'⟩ := Residue.solve hd hl
  have hd' : d ≠ 0 := fun h => (B.R.unit_iff d).mp hd (by rw [h,map_zero])
  refine ⟨_,_, hc.integral hd' hr, ?_, ?_⟩ <;> simp [hr']

theorem Track.same (hg : B.Track g H) (hh : B.Track h H)
    (hb : B.R.τ B.d=D b)
    (hd : unit (2*D b*H.2)=true) (hl : 2*D b*H.2*l=df H.1) :
    let z := D b*l^2-2-H.1-H.1
    B.Track (g+h) (z,l*(H.1-z)-H.2) := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  obtain ⟨X,Y,hX,h3,h4⟩ := hh
  have he : B.R.τ (B.d*(y+Y))=2*D b*H.2 := by
    rw [map_mul,map_add,hb,h2,h4]; ring
  have hn : B.R.τ (divided x X)=df H.1 := by
    simp [divided,df,h1,h3]
    ring
  have hu : unit (B.R.τ (B.d*(y+Y)))=true := by rw [he]; exact hd
  have hy : y+Y≠0 := by
    intro hy
    apply (B.R.unit_iff _).mp hu
    rw [hy,mul_zero,map_zero]
  have ha := (hx.symmetric hX (Or.inl hy)).track (l:=l) hu (by rw [he,hn,hl])
  simpa only [hb,h1,h3,h2] using ha

theorem Track.diff (hg : B.Track g H) (hh : B.Track h S)
    (hb : B.R.τ B.d=D b)
    (hd : unit (S.1-H.1)=true) (hl : (S.1-H.1)*l=S.2-H.2) :
    let z := D b*l^2-2-H.1-S.1
    B.Track (g+h) (z,l*(H.1-z)-H.2) := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  obtain ⟨X,Y,hX,h3,h4⟩ := hh
  have hρ : B.R.ρ (X-x)≠0 := (B.R.unit_iff _).mp (by rw [map_sub,h3,h1]; exact hd)
  have hne : x≠X := fun h => hρ (by rw [h,sub_self,map_zero])
  have hu : unit (B.R.τ (x-X))=true := by
    rw [B.R.unit_iff,← neg_sub X x,map_neg]
    exact neg_ne_zero.mpr hρ
  have ha := (hx.ordinary hX (Or.inl hne)).track (l:=l) hu (by
    rw [map_sub,map_sub,h1,h2,h3,h4]
    linear_combination -hl)
  simpa only [hb,h1,h3,h2] using ha

theorem Track.chain_sound (hg : B.Track g H) (hh : B.Track h S)
    (hb : B.R.τ B.d=D b) {ls : List Z} (hc : chain b H S ls=some T) :
    B.Track (ls.length • g+h) T := by
  induction ls generalizing h S with
  | nil =>
    simp only [chain,Option.some.injEq] at hc
    rw [← hc,List.length_nil,zero_smul,zero_add]; exact hh
  | cons l ls ih =>
    rw [List.length_cons,succ_nsmul,add_assoc]
    by_cases he : H=S
    · subst S
      simp only [chain,ite_true] at hc
      split at hc
      next htest =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at htest
        exact ih (hg.same hh hb htest.1.1 htest.1.2) hc
      next => contradiction
    · simp only [chain,ite_eq_right he] at hc
      split at hc
      next htest =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at htest
        exact ih (hg.diff hh hb htest.1.1 htest.1.2) hc
      next => contradiction

end Branch
end FctCube8.C5.E7

end Bundled_C5Chain

/- C5Bases -/
section Bundled_C5Bases

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine Calibration
@[local simp] private theorem local_map_ofNat_C5Bases {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

section Numerators
variable {R : Type*} [CommRing R]
def twist (b : R) := -(b^2+b)
def px (b : R) := -9-6*b-6*b^2-b^3
def py (b : R) := 6+15*b+5*b^2+6*b^3
def qx (b : R) := -9-9*b-3*b^2-b^3
def qy (b : R) := 3+6*b+4*b^2
def rx (b : R) := -9-b^3
def ry (b : R) := 4+b+3*b^2-2*b^3

end Numerators

variable {K L O : Type*} [Field K] [Field L] [CommRing O]

section Global
variable [CharZero K] {b : K}

theorem b_ne (h : b^4=3) : b≠0 := by
  intro he; rw [he] at h; norm_num at h

theorem twist_ne (h : b^4=3) : twist b≠0 := by
  intro he
  have ht : b*(b+1)=0 := by unfold twist at he; linear_combination -he
  have hb : b= -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ht).resolve_left (b_ne h))
  rw [hb] at h; norm_num at h

theorem make {k X Y : K} (hb : b^4=3) (hk : k≠0)
    (he : k*twist b*Y^2=X^3+2*k*X^2+2*k^2*X) :
    ∃ g : (curve (twist b)).Point, At g (X/k) (Y/k) := by
  have h : twist b*(Y/k)^2=(X/k)^3+2*(X/k)^2+2*(X/k) := by
    field_simp
    linear_combination he
  let _ := elliptic (twist_ne hb)
  exact ⟨_, (equation_iff_nonsingular.mp (monic h)), rfl⟩

theorem first (hb : b^4=3) :
    ∃ g : (curve (twist b)).Point, At g (px b/3) (py b/3) := by
  apply make hb (by norm_num)
  unfold px py twist
  linear_combination (b^5-90*b^4-162*b^3-342*b^2-270*b-135)*hb

theorem second (hb : b^4=3) :
    ∃ g : (curve (twist b)).Point, At g (qx b/12) (qy b/12) := by
  apply make hb (by norm_num)
  unfold qx qy twist
  linear_combination (b^5+9*b^4+54*b^3-261*b-459)*hb

theorem base (hb : b^4=3) :
    ∃ g : (curve (twist b)).Point, At g (rx b/9) (ry b/9) := by
  apply make hb (by norm_num)
  unfold rx ry twist
  linear_combination (b^5-36*b^4+72*b^3+72*b^2+48*b-243)*hb

theorem base_phi (hb : b^4=3) : 3*b*(rx b/9+1)= -1 := by
  unfold rx
  linear_combination -hb/3

end Global

namespace Branch
variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L D₀} {g : (curve D₀).Point}

theorem marks_of_global {x y : K} {u v : O} (hg : At g x y)
    (hx : B.R.ι u=B.f x) (hy : B.R.ι v=B.f y) : B.Marks g u v := by
  obtain ⟨h,rfl⟩ := hg
  rw [Marks,loc,embed_some,hx,hy]
  have h' : (curve (B.R.ι B.d)).Nonsingular
      (B.R.ι B.d * B.f x) ((B.R.ι B.d)^2 * B.f y) := by
    simpa only [map_mul,map_pow,B.hfd] using
      transfer_ns B.f B.hfd (image_ne B.R B.d B.hd) h
  exact ⟨h',by rw [Point.some.injEq]; simp [B.hfd]⟩

theorem fraction_lift {k : ℕ} {x : K} {u : O} {r : Z}
    (hk : (k:F)≠0) (hu : B.f x=B.R.ι u) (hr : (k:Z)*r=B.R.τ u) :
    ∃ x' : O, B.R.ι x'=B.f (x/(k:K)) ∧ B.R.τ x'=r := by
  have hunit : IsUnit (k:O) := B.R.unit (by rw [map_natCast]; exact hk)
  obtain ⟨t,ht⟩ := hunit.exists_right_inv
  have he : (k:O)*(t*u)=u := by rw [← mul_assoc,ht,one_mul]
  refine ⟨t*u,?_,?_⟩
  · have hn : (k:L)≠0 := (show IsUnit (k:L) by simpa using hunit.map B.R.ι).ne_zero
    rw [map_div₀,map_natCast,hu,eq_div_iff hn,mul_comm]
    simpa only [map_mul,map_natCast] using congrArg B.R.ι he
  · apply (hunit.map B.R.τ).mul_left_cancel
    rw [← map_mul,he,map_natCast,hr]

theorem track_fraction {k : ℕ} {x y : K} {u v : O} {H : Pt}
    (hg : At g (x/(k:K)) (y/(k:K))) (hk : (k:F)≠0)
    (hu : B.f x=B.R.ι u) (hv : B.f y=B.R.ι v)
    (hX : (k:Z)*H.1=B.R.τ u) (hY : (k:Z)*H.2=B.R.τ v) :
    B.Track g H := by
  obtain ⟨x',hx',ht⟩ := fraction_lift hk hu hX
  obtain ⟨y',hy',ht'⟩ := fraction_lift hk hv hY
  exact ⟨x',y',marks_of_global hg hx' hy',ht,ht'⟩

end Branch
end FctCube8.C5.E7

end Bundled_C5Bases

/- C5Last -/
section Bundled_C5Last

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine Calibration
@[local simp] private theorem local_map_ofNat_C5Last {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O]

namespace Residue

private theorem cancel13 : ∀ a : Z, 13*a=0 → a.val % 13=0 := by decide +kernel

theorem leading_ratio {R : Residue O L} {n d : O} {m c : ℕ}
    (hn : R.ρ n ≠ 0) (hd : (R.τ d).val % 13=0)
    (h : (m:Z)*R.τ d=13*(c:Z)*R.τ n) :
    ∃ r : O, d=13*r ∧ (m:F)*(R.ρ r / R.ρ n)=(c:F) := by
  obtain ⟨r,hr⟩ := (R.ker d).mp ((R.zero_iff d).mp hd)
  have he : 13*R.τ ((m:O)*r-c*n)=0 := by
    rw [hr,map_mul,map_ofNat] at h
    rw [map_sub,map_mul,map_mul,map_natCast,map_natCast]
    linear_combination h
  have hh := (R.zero_iff _).mp (cancel13 _ he)
  rw [map_sub,map_mul,map_mul,map_natCast,map_natCast] at hh
  exact ⟨r,hr,by rw [← mul_div_assoc,div_eq_iff hn]; exact sub_eq_zero.mp hh⟩

end Residue
namespace Branch
variable [DecidableEq K] [DecidableEq L] [CharZero L]
    {D₀ : K} {B : Branch O L D₀} {g h : (curve D₀).Point}
    {x y X Y n d : O} {b : Z} {H S : Pt} {m c : ℕ}

theorem Sums.last (hc : B.Sums g x y X n d)
    (hn : unit (B.R.τ n)=true) (hd : (B.R.τ d).val % 13=0)
    (he : (m:Z)*B.R.τ d=13*(c:Z)*B.R.τ n) :
    (-(m • g),(c:F)) ∈ B.chart.digits 0 := by
  have hn' := (B.R.unit_iff _).mp hn
  obtain ⟨r,hr,hv⟩ := Residue.leading_ratio hn' hd he
  have hz := hc.reversed (k:=0) (r:=r) hn' (by simpa [Chart.p] using hr)
  have ha := (B.chart.digits 0).nsmul_mem hz m
  change (m • (-g),m • (B.R.ρ r / B.R.ρ n)) ∈ B.chart.digits 0 at ha
  rw [smul_neg,nsmul_eq_mul,hv] at ha
  exact ha

theorem Track.double (hg : B.Track g H) (hb : B.R.τ B.d=D b)
    (hn : unit (df H.1)=true) (hd : (2*D b*H.2).val % 13=0)
    (he : (m:Z)*(2*D b*H.2)=13*(c:Z)*df H.1) :
    (-(m • (g+g)),(c:F)) ∈ B.chart.digits 0 := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  have hf : B.R.τ (divided x x)=df H.1 := by
    simp [divided,df,h1]
    ring
  have ht : B.R.τ (B.d*(y+y))=2*D b*H.2 := by
    rw [map_mul,map_add,hb,h2]; ring
  exact (hx.symmetric hx (Or.inr rfl)).last (by rw [hf]; exact hn)
    (by rw [ht]; exact hd) (by rw [hf,ht]; exact he)

theorem Track.vertical (hg : B.Track g H) (hh : B.Track h S)
    (hn : unit (S.2-H.2)=true) (hd : (S.1-H.1).val % 13=0)
    (he : (m:Z)*(S.1-H.1)=13*(c:Z)*(S.2-H.2)) :
    (-(m • (h+g)),(c:F)) ∈ B.chart.digits 0 := by
  obtain ⟨x,y,hx,h1,h2⟩ := hg
  obtain ⟨X,Y,hX,h3,h4⟩ := hh
  have hu : unit (B.R.τ (Y-y))=true := by rw [map_sub,h2,h4]; exact hn
  have hy : Y≠y := fun h => (B.R.unit_iff _).mp hu (by rw [h,sub_self,map_zero])
  exact (hX.ordinary hx (Or.inr hy)).last hu (by rw [map_sub,h1,h3]; exact hd)
    (by rw [map_sub,map_sub,h1,h2,h3,h4]; exact he)

theorem Track.calibrated (hg : B.Track g H) (hb : B.R.τ B.d=D b)
    {ls : List Z} (hc : calibrate b H ls c=true) :
    (-((24:ℕ) • g),(c:F)) ∈ B.chart.digits 0 := by
  rw [calibrate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨_,hd⟩,ht⟩ := hc
  cases hs : chain b H H ls with
  | none => rw [hs] at ht; contradiction
  | some S =>
    rw [hs] at ht
    have hm : (24 / (ls.length+2)) • ((ls.length • g+g)+g)=(24:ℕ) • g := by
      rw [← succ_nsmul,← succ_nsmul,smul_smul, Nat.div_mul_cancel hd]
    rw [← hm]
    cases ls with
    | nil =>
      simp only [chain,Option.some.injEq] at hs
      subst S
      simp only [List.isEmpty,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ht
      rw [List.length_nil,zero_smul,zero_add]
      exact hg.double hb ht.1.1 ht.1.2 ht.2
    | cons a ls =>
      have hS := hg.chain_sound hg hb hs
      simp only [List.isEmpty,Bool.and_eq_true,decide_eq_true_eq] at ht
      exact hg.vertical hS ht.1.1 ht.1.2 ht.2

end Branch
end FctCube8.C5.E7

end Bundled_C5Last

/- C5Rows -/
section Bundled_C5Rows

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine Calibration
@[local simp] private theorem local_map_ofNat_C5Rows {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

structure Row where
  r : ℕ
  hp : Pt
  hq : Pt
  hr : Pt
  lp : List Z
  lq : List Z
  lr : List Z
  a : ℕ
  b : ℕ
  c : ℕ
  m : ℕ

def Row.Valid (R : Row) (i : Fin 4) : Prop :=
  row R.r R.hp R.hq R.hr R.lp R.lq R.lr R.a R.b R.c R.m=true ∧
  (R.a:F)=A i ∧ (R.b:F)=B i ∧ (R.c:F)=C i ∧ (R.m:F)=M i ∧
  (R.r=68 ∨ R.r=141 ∨ R.r=101 ∨ R.r=28)

def rows : Fin 4 → Row := ![
  ⟨68,(159,8),(38,125),(139,83),[96,122],[9,91,40,1,104,74],[32,39,40,1,104,45],12,7,6,7⟩,
  ⟨141,(0,78),(34,149),(166,142),[],[87,45,19,152],[66,80,132,27],12,11,10,7⟩,
  ⟨101,(98,143),(99,57),(28,90),[],[157,70,44,53],[43],10,7,4,9⟩,
  ⟨28,(69,117),(164,8),(1,6),[],[51,8,151,116],[73,162,19,60],4,7,11,12⟩]

theorem rows_valid (i : Fin 4) : (rows i).Valid i := by
  fin_cases i
  · exact ⟨at_three, by decide⟩
  · exact ⟨at_minus_two, by decide⟩
  · exact ⟨at_minus_three, by decide⟩
  · exact ⟨at_two, by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    [DecidableEq K] [DecidableEq L] [CharZero L] [CharZero K]

namespace Branch

theorem Marks.values {D₀ : K} {J : Branch O L D₀} {g : (curve D₀).Point}
    {x y : O} {X Y : K} (h : J.Marks g x y) (hg : At g X Y) :
    J.R.ι x=J.f X ∧ J.R.ι y=J.f Y := by
  obtain ⟨hG,rfl⟩ := hg
  rw [Marks,loc,embed_some] at h
  obtain ⟨h',he⟩ := h
  rw [Point.some.injEq] at he
  simp only [map_mul,map_pow,J.hfd] at he
  have hd := image_ne J.R J.d J.hd
  exact ⟨mul_left_cancel₀ hd he.1.symm,mul_left_cancel₀ (pow_ne_zero 2 hd) he.2.symm⟩

variable {β : K} {J : Branch O L (twist β)} {b : O} {P Q H : (curve (twist β)).Point}

def Reference (J : Branch O L (twist β)) (b : O) (H : (curve (twist β)).Point)
    (i : Fin 4) : Prop :=
  ∃ x y, J.Marks H x y ∧ 3*b*(x+1)= -1 ∧
    J.R.ρ (2*b*y)≠0 ∧ J.R.ρ (2*b*y)*M i+24=0

theorem calibrated_row (hβ : β^4=3) (hb : J.R.ι b=J.f β) (hd : J.d=twist b)
    (hP : At P (px β/3) (py β/3)) (hQ : At Q (qx β/12) (qy β/12))
    (hH : At H (rx β/9) (ry β/9)) {i : Fin 4} {R : Row}
    (hr : J.R.τ b=(R.r:Z)) (hv : R.Valid i) :
    (-((24:ℕ) • P),A i) ∈ J.chart.digits 0 ∧
    (-((24:ℕ) • Q),B i) ∈ J.chart.digits 0 ∧
    (-((24:ℕ) • H),C i) ∈ J.chart.digits 0 ∧ J.Reference b H i := by
  obtain ⟨hcheck,hra,hrb,hrc,hrm,_⟩ := hv
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hp₁⟩,hp₂⟩,hq₁⟩,hq₂⟩,hr₁⟩,hr₂⟩,_⟩,hp⟩,hq⟩,hh⟩,_⟩,hu⟩,hm⟩ := hcheck
  have hD : J.R.τ J.d=D (R.r:Z) := by simp [hd,twist,hr,D]
  have tp : J.Track P R.hp := by
    apply track_fraction (x:=px β) (y:=py β) (u:=px b) (v:=py b) (k:=3)
    · simpa using hP
    · decide
    · simp [px,hb]
    · simp [py,hb]
    · simpa [px,hr] using hp₁
    · simpa [py,hr] using hp₂
  have tq : J.Track Q R.hq := by
    apply track_fraction (x:=qx β) (y:=qy β) (u:=qx b) (v:=qy b) (k:=12)
    · simpa using hQ
    · decide
    · simp [qx,hb]
    · simp [qy,hb]
    · simpa [qx,hr] using hq₁
    · simpa [qy,hr] using hq₂
  have th : J.Track H R.hr := by
    apply track_fraction (x:=rx β) (y:=ry β) (u:=rx b) (v:=ry b) (k:=9)
    · simpa using hH
    · decide
    · simp [rx,hb]
    · simp [ry,hb]
    · simpa [rx,hr] using hr₁
    · simpa [ry,hr] using hr₂
  rw [← hra,← hrb,← hrc]
  refine ⟨tp.calibrated hD hp,tq.calibrated hD hq,th.calibrated hD hh,?_⟩
  obtain ⟨x,y,hxy,_,hy⟩ := th
  refine ⟨x,y,hxy,?_,?_,?_⟩
  · apply J.R.inj
    simpa [hb,(hxy.values hH).1] using congrArg J.f (base_phi hβ)
  · rw [← J.R.unit_iff]
    simpa [hr,hy] using hu
  · rw [← hrm,← map_natCast J.R.ρ,← map_mul,← map_ofNat J.R.ρ 24,← map_add,
      ← J.R.zero_iff]
    simpa [hr,hy] using hm

end Branch
end FctCube8.C5.E7

end Bundled_C5Rows

/- C5Derivative -/
section Bundled_C5Derivative

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Derivative {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    [DecidableEq K] [DecidableEq L] [CharZero L]

namespace Branch
variable {β : K} {J : Branch O L (twist β)} {b : O}
    {g H : (curve (twist β)).Point} {x y x₀ y₀ : O} {X Y : K} {m n : ℕ}

theorem Marks.equation (h : J.Marks g x y) : J.d*y^2=x^3+2*x^2+2*x := by
  apply J.R.inj
  simpa using At.eq h (image_ne J.R J.d J.hd)

theorem Marks.sign (hg : J.Marks g x y) (hH : J.Marks H x₀ y₀)
    (hx : J.R.ρ x=J.R.ρ x₀) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ J.R.ρ y=(s:F)*J.R.ρ y₀ := by
  have e : J.R.ρ y^2=J.R.ρ y₀^2 := by
    apply mul_left_cancel₀ J.hd
    rw [← map_pow,← map_pow,← map_mul,← map_mul,hg.equation,hH.equation]
    simp only [map_add,map_mul,map_pow,hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨-1, Or.inr rfl, by simpa using h⟩

variable [CharZero K]

theorem integral_of_phi (hβ : β^4=3) (hb : J.R.ι b=J.f β)
    (hg : At g X Y) (hphi : β*(X+1)= -(n:K)^2/(3*(m:K)^2))
    (hu : IsUnit (3*b*(m:O)^2)) :
    ∃ x y : O, J.Marks g x y ∧ 3*b*(m:O)^2*(x+1)= -(n:O)^2 := by
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  let x : O := -(n:O)^2*u-1
  have hΦ : 3*b*(m:O)^2*(x+1)= -(n:O)^2 := by
    unfold x
    linear_combination -(n:O)^2 * hu'
  have hX : J.R.ι x=J.f X := by
    have hden : (3:K)*(m:K)^2≠0 := by
      have huL := (hu.map J.R.ι).ne_zero
      intro h0
      apply huL
      rw [show J.R.ι (3*b*(m:O)^2)=J.f (3*(m:K)^2)*J.R.ι b by simp; ring]
      rw [h0,map_zero,zero_mul]
    have he : 3*β*(m:K)^2*(X+1)= -(n:K)^2 := by
      rw [eq_div_iff hden] at hphi
      linear_combination hphi
    have hz := congrArg J.f he
    have hx := congrArg J.R.ι hΦ
    simp only [map_add,map_mul,map_pow,map_ofNat,map_natCast,map_neg,map_one,hb] at hx hz
    apply add_right_cancel (b:=1)
    apply (hu.map J.R.ι).mul_left_cancel
    simpa only [map_mul,map_pow,map_ofNat,map_natCast,hb] using hx.trans hz.symm
  obtain ⟨j,hj⟩ := (J.R.unit J.hd).exists_right_inv
  have hY : J.f Y ^2=J.R.ι ((x^3+2*x^2+2*x)*j) := by
    have he := congrArg J.f (hg.eq (twist_ne hβ))
    simp only [map_add,map_mul,map_pow,map_ofNat,J.hfd,← hX] at he
    rw [map_mul,show J.R.ι (x^3+2*x^2+2*x)=J.R.ι J.d*J.f Y^2 by simpa using he.symm]
    rw [mul_right_comm,← map_mul,hj,map_one,one_mul]
  obtain ⟨y,hy⟩ := J.R.lift hY
  exact ⟨x,y,marks_of_global hg hX hy,hΦ⟩

end Branch
end FctCube8.C5.E7

end Bundled_C5Derivative

/- C5Variation -/
section Bundled_C5Variation

namespace FctCube8.C5.E7.Branch
open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Variation {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem scalar {s b y m u M d : F} (hs : s=1 ∨ s= -1)
    (hy : 2*b*y≠0) (hm : 3*b*m^2≠0) (hu : 3*b*m^2*u=1)
    (hM : 2*b*y*M+24=0) :
    24*(d*u/(s*y- -s*y))=s*(d/(-3*m^2))*M := by
  have h₂ : (2:F)≠0 := by decide
  have h₃ : (3:F)≠0 := by decide
  obtain ⟨⟨_,hb⟩,hy'⟩ := by simpa only [ne_eq,mul_eq_zero,not_or] using hy
  have hm' : m≠0 := by intro he; simp [he] at hm
  have hu' : u=1/(3*b*m^2) := (eq_div_iff hm).mpr (by rw [mul_comm,hu])
  have hM' : M= -24/(2*b*y) :=
    (eq_div_iff hy).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hM)
  have e : s*y- -s*y=2*s*y := by ring
  rw [e,hu',hM']
  rcases hs with rfl|rfl <;> field_simp <;> ring

variable {K L O : Type*} [Field K] [Field L] [CommRing O]
    [DecidableEq K] [DecidableEq L] [CharZero L] [CharZero K]
    {β : K} {J : Branch O L (twist β)} {b : O}
    {g H : (curve (twist β)).Point} {X Y : K} {m n : ℕ} {i : Fin 4}

theorem variation (hβ : β^4=3) (hb : J.R.ι b=J.f β) (hH : J.Reference b H i)
    (hg : At g X Y) (hphi : β*(X+1)= -(n:K)^2/(3*(m:K)^2))
    (hm : ¬13 ∣ m) (he : (n:F)^2=(m:F)^2) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      ∀ (k : ℕ) (d : ℤ), (m:ℤ)^2-(n:ℤ)^2=13^(k+1)*d →
      (-((24:ℕ) • g)-s • (-((24:ℕ) • H)),(s:F)*((d:F)/(-3*(m:F)^2))*M i)
        ∈ J.chart.digits k := by
  obtain ⟨x₀,y₀,hH,hΦ₀,hy,hM⟩ := hH
  simp only [map_mul,map_ofNat] at hy hM
  have hb' : J.R.ρ b≠0 := by intro e; simp [e] at hy
  have hy' : J.R.ρ y₀≠0 := by intro e; simp [e] at hy
  have hm' : (m:F)≠0 := mt (ZMod.natCast_eq_zero_iff m 13).mp hm
  have ht : 3*J.R.ρ b*(m:F)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hb') (pow_ne_zero 2 hm')
  have hunit : IsUnit (3*b*(m:O)^2) := J.R.unit (by simpa using ht)
  obtain ⟨u,hu⟩ := hunit.exists_right_inv
  obtain ⟨x,y,hg,hΦ⟩ := integral_of_phi hβ hb hg hphi hunit
  have hdif : 3*b*(m:O)^2*(x-x₀)=(m:O)^2-(n:O)^2 := by
    linear_combination hΦ-(m:O)^2*hΦ₀
  have hx : J.R.ρ x=J.R.ρ x₀ := by
    have hz := congrArg J.R.ρ hdif
    simp only [map_mul,map_pow,map_ofNat,map_natCast,map_sub,he,sub_self] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht)
  obtain ⟨s,hs,hsy⟩ := hg.sign hH hx
  have hs' : (s:F)=1 ∨ (s:F)= -1 := by rcases hs with h|h <;> simp [h]
  have hneg : J.Marks (-(s • H)) x₀ (-(s:O)*y₀) := by
    rcases hs with h|h
    · simpa [h] using hH.neg
    · simpa [h] using hH
  have hn : J.R.ρ (y- -(s:O)*y₀)≠0 := by
    rw [map_sub,map_mul,map_neg,map_intCast,hsy,
      show (s:F)*J.R.ρ y₀- -(s:F)*J.R.ρ y₀=2*(s:F)*J.R.ρ y₀ by ring]
    have hs0 : (s:F)≠0 := by rcases hs' with h|h <;> simp [h]
    exact mul_ne_zero (mul_ne_zero (by decide) hs0) hy'
  have hc := hg.ordinary hneg (Or.inr (fun he => hn (by rw [he,sub_self,map_zero])))
  refine ⟨s,hs,?_⟩
  intro k d hd
  have hdx : x-x₀=Chart.p k*((d:O)*u) := by
    have hd' : (m:O)^2-(n:O)^2=Chart.p k*(d:O) := by
      simpa only [Chart.p,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat]
        using congrArg (fun a : ℤ => (a:O)) hd
    apply hunit.mul_left_cancel
    rw [hdif,hd']
    linear_combination -Chart.p k*(d:O)*hu
  have hdigit := (J.chart.digits k).nsmul_mem (hc.reversed hn hdx) 24
  change ((24:ℕ) • (-(g+ -(s • H))),
    (24:ℕ) • (J.R.ρ ((d:O)*u) / J.R.ρ (y- -(s:O)*y₀))) ∈ J.chart.digits k at hdigit
  have hscl : (24:ℕ) • (J.R.ρ ((d:O)*u) / J.R.ρ (y- -(s:O)*y₀)) =
      (s:F)*((d:F)/(-3*(m:F)^2))*M i := by
    simp only [nsmul_eq_mul,Nat.cast_ofNat,map_mul,map_sub,map_neg,map_intCast,hsy]
    exact scalar hs' hy ht (by simpa using congrArg J.R.ρ hu) hM
  have hgrp : (24:ℕ) • (-(g+ -(s • H)))= -((24:ℕ) • g)-s • (-((24:ℕ) • H)) := by
    rw [smul_neg,smul_add,smul_neg,smul_comm (24:ℕ) s H,smul_neg s]
    abel
  rwa [hscl,hgrp] at hdigit

end FctCube8.C5.E7.Branch

end Bundled_C5Variation

/- C5Diagonal -/
section Bundled_C5Diagonal

namespace FctCube8.C5.E7
open WeierstrassCurve WeierstrassCurve.Affine
@[local simp] private theorem local_map_ofNat_C5Diagonal {R S F : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (n : ℕ) [Nat.AtLeastTwo n] : (f ofNat(n) : S) = OfNat.ofNat n :=
  map_ofNat f n
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {K L O : Type*} [Field K] [Field L] [CommRing O] [IsDomain O] [CharZero O]
    [DecidableEq K] [DecidableEq L] [CharZero L] [CharZero K]
    {β : K} [Module.Finite ℤ (curve (twist β)).Point]

theorem diagonal (hβ : β^4=3)
    (hl : ∀ i : Fin 4, ∃ (J : Branch O L (twist β)) (b : O),
      J.R.ι b=J.f β ∧ J.d=twist b ∧ J.R.τ b=((rows i).r:ZMod 169))
    (hr : Module.finrank ℤ (curve (twist β)).Point ≤ 2)
    {m n : ℕ} (hm : ¬13 ∣ m) (he : (n:F)^2=(m:F)^2)
    {X Y : K} (hxy : twist β*Y^2=X^3+2*X^2+2*X)
    (hphi : β*(X+1)= -(n:K)^2/(3*(m:K)^2)) : m=n := by
  obtain ⟨P,hP⟩ := first hβ
  obtain ⟨Q,hQ⟩ := second hβ
  obtain ⟨H,hH⟩ := base hβ
  have hp : ∃ g : (curve (twist β)).Point, At g X Y := by
    let _ := elliptic (twist_ne hβ)
    exact ⟨_, equation_iff_nonsingular.mp (monic hxy), rfl⟩
  obtain ⟨g,hg⟩ := hp
  choose J b hb hd ht using hl
  have hcal (i : Fin 4) :=
    Branch.calibrated_row hβ (hb i) (hd i) hP hQ hH (ht i) (rows_valid i)
  have hv (i : Fin 4) :=
    Branch.variation hβ (hb i) (hcal i).2.2.2 hg hphi hm he
  choose s hs hv' using hv
  let T := Chart.places (fun i => (J i).chart)
  exact T.diagonal hm he hr (P:= -((24:ℕ) • P)) (Q:= -((24:ℕ) • Q))
    (R₀:= -((24:ℕ) • H)) (R:= -((24:ℕ) • g))
    (fun i => (hcal i).1) (fun i => (hcal i).2.1) (fun i => (hcal i).2.2.1)
    hs (fun k d h i => hv' i k d h)

end FctCube8.C5.E7

end Bundled_C5Diagonal

/- FctQuarticUnit -/
section Bundled_FctQuarticUnit

namespace FctCube8.QuarticUnit

inductive Coeff where
  | mk : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Coeff
  deriving DecidableEq

def mul : Coeff → Coeff → Coeff
  | .mk a b c d, .mk e f g h =>
    .mk (a*e+3*(b*h+c*g+d*f))
      (a*f+b*e+3*(c*h+d*g))
      (a*g+b*f+c*e+3*d*h)
      (a*h+b*g+c*f+d*e)

def one : Coeff := .mk 1 0 0 0
def epsilon : Coeff := .mk 2 0 1 0
def eta : Coeff := .mk 2 1 1 1

theorem epsilon_not_square_inverse (a b c d : Fin 4) :
    let S := Coeff.mk a b c d
    mul epsilon (mul S S) ≠ one := by
  revert a b c d
  decide

theorem eta_not_square_inverse (a b c d : Fin 4) :
    let S := Coeff.mk a b c d
    mul eta (mul S S) ≠ one := by
  revert a b c d
  decide

theorem epsilon_eta_not_square_inverse (a b c d : Fin 4) :
    let S := Coeff.mk a b c d
    mul (mul epsilon eta) (mul S S) ≠ one := by
  revert a b c d
  decide

theorem units_not_squares (a b c d : Fin 4) :
    let S := Coeff.mk a b c d
    let T := mul S S
    T ≠ epsilon ∧ T ≠ eta ∧ T ≠ mul epsilon eta := by
  revert a b c d
  decide

end FctCube8.QuarticUnit

end Bundled_FctQuarticUnit

/- FctQuarticSplit -/
section Bundled_FctQuarticSplit

namespace FctCube8.QuarticSplit

theorem odd_sq {m : ℕ} (hm : Odd m) : ∃ t : ℕ, m^2=8*t+1 := by
  obtain ⟨u,hu⟩ := hm
  by_cases hp : 2 ∣ u
  · obtain ⟨r,hr⟩ := hp
    exact ⟨2*r^2+r, by rw [hu,hr]; ring⟩
  · obtain ⟨r,hr⟩ : ∃ r : ℕ, u = 2*r+1 := ⟨u/2,by omega⟩
    exact ⟨2*r^2+3*r+1, by rw [hu,hr]; ring⟩

theorem coprime_right {m n v : ℕ} (hm : Odd m) (hn : Odd n)
    (hcop : Nat.Coprime m n) (h3 : Nat.Coprime 3 n)
    (he : 243*m^8=n^8+2*v^2) : Nat.Coprime v (2*n) := by
  have hv : Odd v := by
    obtain ⟨a,ha⟩ := odd_sq (show Odd (m^4) from hm.pow)
    obtain ⟨b,hb⟩ := odd_sq (show Odd (n^4) from hn.pow)
    rw [← pow_mul, show 4*2=8 by decide] at ha hb
    have h2 : Odd (v^2) := by rw [Nat.odd_iff]; omega
    have h2' := Nat.odd_iff.mp h2
    rw [Nat.pow_mod] at h2'
    rw [Nat.odd_iff]
    by_contra h
    rw [show v % 2=0 by omega] at h2'
    contradiction
  have hf : Nat.Coprime n (243*m^8) := by
    simpa using (h3.symm.pow_right 5).mul_right (hcop.symm.pow_right 8)
  rw [he, Nat.coprime_add_iff_right (dvd_pow_self _ (by decide : 8 ≠ 0))] at hf
  have hvn := Nat.Coprime.of_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self v (by decide : 2 ≠ 0)) (2:ℕ)) hf
  exact (Nat.coprime_two_left.mpr hv).symm.mul_right hvn.symm

variable {O : Type*} [CommRing O]

def q (b : O) : O := 1+b+b^2+b^3

def cubic (a c : O) : O := c^3+a*c^2+a^2*c+a^3

theorem half_factors (b a c : O) (hb : b^4=3) (ha : 2 ∣ a-b)
    (hc : 2 ∣ c-1) :
    ∃ U V : O, (b-1)*U = a-c ∧ q b*V = cubic a c := by
  have ht : (b-1)*q b=2 := by
    unfold q
    linear_combination hb
  have h1 : 2 ∣ a-c-(b-1) := by
    rw [show a-c-(b-1)=a-b-(c-1) by ring]
    exact dvd_sub ha hc
  have h2 : 2 ∣ cubic a c-q b := by
    rw [show cubic a c-q b =
         (c-1)*(c^2+c+1+a*(c+1)+a^2)+(a-b)*(1+a+b+a^2+a*b+b^2) by
      unfold cubic q; ring]
    exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left ha _)
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  exact ⟨1+q b*r,1+(b-1)*s,by linear_combination r*ht-hr, by linear_combination s*ht-hs⟩

theorem normalized_coprime {b a c U V t : O} (hu : (b-1)*U=a-c)
    (hv : q b*V=cubic a c) (hm : U*V=t^2) (hc : IsCoprime (t^2) (4*c^3)) :
    IsCoprime U V := by
  let G := 3*c^2+2*a*c+a^2
  have hG : q b*V-(b-1)*U*G=4*c^3 := by
    rw [hv,hu]; unfold cubic G; ring
  obtain ⟨x,y,hxy⟩ := hc
  rw [← hm,← hG] at hxy
  exact ⟨x*V-y*(b-1)*G,y*q b,by linear_combination hxy⟩

variable [IsDomain O] [CharZero O]

theorem normalized_split {m n v : ℕ} (b : O) (hb : b^4=3) (hm : Odd m) (hn : Odd n)
    (hcop : Nat.Coprime m n) (h3 : Nat.Coprime 3 n)
    (he : 243*m^8=n^8+2*v^2) :
    ∃ U V : O, (b-1)*U=3*b*(m:O)^2-(n:O)^2 ∧ q b*V=cubic (3*b*(m:O)^2) ((n:O)^2) ∧
      U*V=(v:O)^2 ∧ IsCoprime U V := by
  have hvn : IsCoprime (v:O) (2*(n:O)) := by
    simpa using (coprime_right hm hn hcop h3 he).cast (R:=O)
  have hcp : IsCoprime ((v:O)^2) (4*((n:O)^2)^3) := by
    have h1 : IsCoprime ((v:O)^2) (2^2) := hvn.of_mul_right_left.pow_right.pow_left
    have h2 : IsCoprime ((v:O)^2) (((n:O)^2)^3) :=
      hvn.of_mul_right_right.pow_right.pow_right.pow_left
    rw [show (4:O) = 2^2 by ring]
    exact h1.mul_right h2
  obtain ⟨r,hr⟩ := odd_sq hm
  obtain ⟨s,hs⟩ := odd_sq hn
  have hmr : (m:O)^2=8*(r:O)+1 := by exact_mod_cast hr
  have hns : (n:O)^2=8*(s:O)+1 := by exact_mod_cast hs
  obtain ⟨U,V,hu,hv⟩ := half_factors b (3*b*(m:O)^2) ((n:O)^2) hb
    ⟨b*(12*(r:O)+1), by rw [hmr]; ring⟩ ⟨4*(s:O), by rw [hns]; ring⟩
  have ht : (b-1)*q b=2 := by unfold q; linear_combination hb
  have hc : 243*(m:O)^8=(n:O)^8+2*(v:O)^2 := by exact_mod_cast he
  have huv : U*V=(v:O)^2 := by
    apply mul_left_cancel₀ (show (2:O) ≠ 0 by norm_num)
    calc
      2*(U*V) = ((b-1)*U)*(q b*V) := by rw [← ht]; ring
      _ = 2*(v:O)^2 := by
        rw [hu,hv]; unfold cubic
        linear_combination (81*(m:O)^8)*hb+hc
  exact ⟨U,V,hu,hv,huv,normalized_coprime hu hv huv hcp⟩

theorem base_nonzero {b : O} (hb : b^4=3) : 3*b-1≠0 := by
  intro h
  have hz : (3*b)^4=1 := by rw [sub_eq_zero.mp h,one_pow]
  rw [mul_pow,hb] at hz
  norm_num at hz

def betaH (b M t : O) : O := 121*M^2 + 4*t*q (3*b)

theorem betaH_relation {m n r s : ℕ} (b : O) (hb : b^4=3)
    (hr : m^2=8*r+1) (hs : n^2=8*s+1) :
    (3*b-1)*betaH b (m:O) ((r:O)-(s:O)) = 121*(3*b*(m:O)^2-(n:O)^2) := by
  have hmr : (m:O)^2=8*(r:O)+1 := by exact_mod_cast hr
  have hns : (n:O)^2=8*(s:O)+1 := by exact_mod_cast hs
  unfold betaH q
  rw [hmr,hns]
  linear_combination (324*((r:O)-(s:O)))*hb

theorem betaH_eq {m n r s : ℕ} {b U V₀ : O} (hb : b^4=3)
    (hr : m^2=8*r+1) (hs : n^2=8*s+1)
    (hu : (b-1)*U=3*b*(m:O)^2-(n:O)^2)
    (hv : (3*b-1)*V₀=(b-1)*121) :
    betaH b (m:O) ((r:O)-(s:O))=U*V₀ := by
  apply mul_left_cancel₀ (base_nonzero hb)
  rw [betaH_relation b hb hr hs,← hu,mul_left_comm (3*b-1) U V₀,hv]
  ring

variable [GCDMonoid O]

theorem split_associated {U V t : O} (h : IsCoprime U V) (he : U*V=t^2) :
    ∃ d : O, Associated (d^2) U := by
  exact exists_associated_pow_of_mul_eq_pow
    (h.isUnit_of_dvd' (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _)) he

theorem betaH_unit_square {m n v r s : ℕ} (b : O) (hb : b^4=3)
    (hm : Odd m) (hn : Odd n) (hcop : Nat.Coprime m n) (h3 : Nat.Coprime 3 n)
    (he : 243*m^8=n^8+2*v^2) (hr : m^2=8*r+1) (hs : n^2=8*s+1) :
    ∃ d : O, ∃ e : Oˣ, betaH b (m:O) ((r:O)-(s:O)) = (e:O)*d^2 := by
  obtain ⟨U,V,hu,_,he',hcp⟩ := normalized_split b hb hm hn hcop h3 he
  obtain ⟨U₀,V₀,hu₀,_,he₀,hcp₀⟩ := normalized_split (m:=1) (n:=1) (v:=11)
    b hb odd_one odd_one (by decide) (by decide) (by decide)
  norm_num at hu₀ he₀
  have hv₀ : (3*b-1)*V₀=(b-1)*121 := by rw [← hu₀,mul_assoc,he₀]
  obtain ⟨x,e,hx⟩ := split_associated hcp he'
  obtain ⟨y,f,hy⟩ := split_associated hcp₀.symm
    (t:=(11:O)) (by rw [mul_comm,he₀]; ring)
  refine ⟨x*y,e*f,?_⟩
  rw [betaH_eq hb hr hs hu hv₀,← hx,← hy, Units.val_mul]
  ring

end FctCube8.QuarticSplit

end Bundled_FctQuarticSplit

/- FctQuarticReduce -/
section Bundled_FctQuarticReduce

namespace FctCube8.QuarticReduce
open FctCube8.QuarticUnit

inductive Raw where
  | mk : ℤ → ℤ → ℤ → ℤ → Raw

def Raw.mul : Raw → Raw → Raw
  | .mk a b c d, .mk e f g h =>
    .mk (a*e+3*(b*h+c*g+d*f))
      (a*f+b*e+3*(c*h+d*g))
      (a*g+b*f+c*e+3*d*h)
      (a*h+b*g+c*f+d*e)

def Raw.reduce : Raw → Coeff
  | .mk a b c d => .mk (a : ZMod 4) (b : ZMod 4) (c : ZMod 4) (d : ZMod 4)

@[simp] theorem Raw.reduce_mul (x y : Raw) :
    (x.mul y).reduce = QuarticUnit.mul x.reduce y.reduce := by
  cases x; cases y
  simp only [Raw.mul,Raw.reduce,QuarticUnit.mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  rfl

def Raw.epsilon : Raw := .mk 2 0 1 0
def Raw.eta : Raw := .mk 2 1 1 1
def Raw.H (m t : ℤ) : Raw := .mk (121*m^2+4*t) (12*t) (36*t) (108*t)

@[simp] theorem Raw.reduce_epsilon : Raw.epsilon.reduce = QuarticUnit.epsilon := rfl
@[simp] theorem Raw.reduce_eta : Raw.eta.reduce = QuarticUnit.eta := rfl
private theorem Raw.reduce_H {m t r : ℤ} (h : m^2=8*r+1) :
    (Raw.H m t).reduce = QuarticUnit.one := by
  unfold Raw.H Raw.reduce QuarticUnit.one
  rw [h]
  push_cast
  change Coeff.mk ((121:ZMod 4)*((8:ZMod 4)*(r:ZMod 4)+(1:ZMod 4))+(4:ZMod 4)*(t:ZMod 4))
    ((12:ZMod 4)*(t:ZMod 4)) ((36:ZMod 4)*(t:ZMod 4)) ((108:ZMod 4)*(t:ZMod 4)) = _
  rw [show (121:ZMod 4)=1 by decide, show (8:ZMod 4)=0 by decide,
    show (4:ZMod 4)=0 by decide, show (12:ZMod 4)=0 by decide,
    show (36:ZMod 4)=0 by decide, show (108:ZMod 4)=0 by decide]
  simp
  rfl

section
variable {O : Type*} [CommRing O]

def Raw.eval (b : O) : Raw → O
  | .mk u v w x => (u:O)+(v:O)*b+(w:O)*b^2+(x:O)*b^3

theorem Raw.eval_mul (b : O) (hb : b^4=3) (x y : Raw) :
    Raw.eval b (x.mul y) = Raw.eval b x * Raw.eval b y := by
  obtain ⟨a,c,d,e⟩ := x
  obtain ⟨f,g,h,i⟩ := y
  simp only [Raw.eval, Raw.mul, Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have h5 : b^5=3*b := by rw [show 5=4+1 by decide,pow_add,hb,pow_one]
  have h6 : b^6=3*b^2 := by rw [show 6=4+2 by decide,pow_add,hb]
  linear_combination -((c:O)*i+(d:O)*h+(e:O)*g)*hb -
    ((d:O)*i+(e:O)*h)*h5 - (e:O)*i*h6

@[simp] theorem Raw.eval_epsilon (b : O) : Raw.eval b Raw.epsilon = 2+b^2 := by
  simp [Raw.eval,Raw.epsilon]
@[simp] theorem Raw.eval_eta (b : O) : Raw.eval b Raw.eta = 2+b+b^2+b^3 := by
  simp [Raw.eval,Raw.eta]
@[simp] theorem Raw.eval_H (b : O) (m t : ℤ) :
    Raw.eval b (Raw.H m t) = QuarticSplit.betaH b (m:O) (t:O) := by
  simp [Raw.eval,Raw.H,QuarticSplit.betaH,QuarticSplit.q]
  ring

theorem betaH_not_nontrivial_unit_square (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (x : Raw) {m t r : ℤ} (hr : m^2=8*r+1) :
    let E := 2+b^2
    let N := 2+b+b^2+b^3
    let H := QuarticSplit.betaH b (m:O) (t:O)
    let X := Raw.eval b x
    H ≠ E*X^2 ∧ H ≠ N*X^2 ∧ H ≠ (E*N)*X^2 := by
  dsimp only
  simp only [← Raw.eval_epsilon b, ← Raw.eval_eta b, ← Raw.eval_H b m t]

  simp only [sq, ← Raw.eval_mul b hb]
  have normH := Raw.reduce_H (t:=t) hr
  obtain ⟨a,c,d,e⟩ := x
  refine ⟨?_,?_,?_⟩ <;> intro hs
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH, Raw.reduce_mul, Raw.reduce_mul, Raw.reduce_epsilon] at h
    exact epsilon_not_square_inverse (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH, Raw.reduce_mul, Raw.reduce_mul, Raw.reduce_eta] at h
    exact eta_not_square_inverse (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH, Raw.reduce_mul, Raw.reduce_mul, Raw.reduce_mul, Raw.reduce_epsilon, Raw.reduce_eta] at h
    exact epsilon_eta_not_square_inverse (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm

end
end FctCube8.QuarticReduce

end Bundled_FctQuarticReduce

/- FctQuarticSigns -/
section Bundled_FctQuarticSigns

namespace FctCube8.QuarticReduce
open FctCube8.QuarticUnit

def Coeff.neg : Coeff → Coeff
  | .mk a b c d => .mk (-a : ZMod 4) (-b : ZMod 4) (-c : ZMod 4) (-d : ZMod 4)
def Raw.neg : Raw → Raw
  | .mk a b c d => .mk (-a) (-b) (-c) (-d)
@[simp] theorem Raw.reduce_neg (x : Raw) :
    x.neg.reduce = Coeff.neg x.reduce := by cases x; simp only [Raw.neg,Raw.reduce,Coeff.neg,Int.cast_neg]; rfl
@[simp] theorem Raw.eval_neg {O : Type*} [CommRing O] (b : O) (x : Raw) :
    Raw.eval b x.neg = -Raw.eval b x := by cases x; simp [Raw.neg,Raw.eval]; ring

private theorem neg_epsilon_test (a b c d : Fin 4) :
    let X := Coeff.mk a b c d
    QuarticUnit.mul (Coeff.neg QuarticUnit.epsilon) (QuarticUnit.mul X X) ≠ QuarticUnit.one := by
  revert a b c d
  decide
private theorem neg_eta_test (a b c d : Fin 4) :
    let X := Coeff.mk a b c d
    QuarticUnit.mul (Coeff.neg QuarticUnit.eta) (QuarticUnit.mul X X) ≠ QuarticUnit.one := by
  revert a b c d
  decide
private theorem neg_epsilon_eta_test (a b c d : Fin 4) :
    let X := Coeff.mk a b c d
    QuarticUnit.mul (Coeff.neg (QuarticUnit.mul QuarticUnit.epsilon QuarticUnit.eta))
      (QuarticUnit.mul X X) ≠ QuarticUnit.one := by
  revert a b c d
  decide

private theorem Raw.reduce_H' {m t r : ℤ} (h : m^2=8*r+1) :
    (Raw.H m t).reduce = QuarticUnit.one := by
  unfold Raw.H Raw.reduce QuarticUnit.one
  rw [h]
  push_cast
  change Coeff.mk ((121:ZMod 4)*((8:ZMod 4)*(r:ZMod 4)+(1:ZMod 4))+(4:ZMod 4)*(t:ZMod 4))
    ((12:ZMod 4)*(t:ZMod 4)) ((36:ZMod 4)*(t:ZMod 4)) ((108:ZMod 4)*(t:ZMod 4)) = _
  rw [show (121:ZMod 4)=1 by decide, show (8:ZMod 4)=0 by decide,
    show (4:ZMod 4)=0 by decide, show (12:ZMod 4)=0 by decide,
    show (36:ZMod 4)=0 by decide, show (108:ZMod 4)=0 by decide]
  simp
  rfl

variable {O : Type*} [CommRing O]
theorem betaH_not_negative_nontrivial_unit_square (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (x : Raw) {m t r : ℤ} (hr : m^2=8*r+1) :
    let E := 2+b^2
    let N := 2+b+b^2+b^3
    let H := QuarticSplit.betaH b (m:O) (t:O)
    let X := Raw.eval b x
    H ≠ (-E)*X^2 ∧ H ≠ (-N)*X^2 ∧ H ≠ (-(E*N))*X^2 := by
  dsimp only
  rw [← Raw.eval_epsilon b, ← Raw.eval_eta b, ← Raw.eval_H b m t]
  simp only [sq, ← Raw.eval_mul b hb, ← Raw.eval_neg b]
  have normH := Raw.reduce_H' (t:=t) hr
  obtain ⟨a,c,d,e⟩ := x
  refine ⟨?_,?_,?_⟩ <;> intro hs
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH,Raw.reduce_mul,Raw.reduce_neg,Raw.reduce_epsilon,Raw.reduce_mul] at h
    exact neg_epsilon_test (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH,Raw.reduce_mul,Raw.reduce_neg,Raw.reduce_eta,Raw.reduce_mul] at h
    exact neg_eta_test (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm
  · have h := congrArg Raw.reduce (inj hs)
    rw [normH,Raw.reduce_mul,Raw.reduce_neg,Raw.reduce_mul,Raw.reduce_mul,
      Raw.reduce_epsilon,Raw.reduce_eta] at h
    exact neg_epsilon_eta_test (a:ZMod 4) (c:ZMod 4) (d:ZMod 4) (e:ZMod 4) h.symm

end FctCube8.QuarticReduce

end Bundled_FctQuarticSigns

/- FctQuarticSynthesis -/
section Bundled_FctQuarticSynthesis

namespace FctCube8.QuarticReduce

variable {O : Type*} [CommRing O]

theorem betaH_square_of_classes (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (sur : Function.Surjective (Raw.eval b))
    (σ : O →+* ℝ) {m t r : ℤ} (hr : m^2=8*r+1)
    (hpos : 0 < σ (QuarticSplit.betaH b (m:O) (t:O)))
    {u D : O} (hD : QuarticSplit.betaH b (m:O) (t:O) = u*D^2)
    (hc : ∃ d e f : O, (e=1 ∨ e=2+b^2) ∧ (f=1 ∨ f=2+b+b^2+b^3) ∧
      (u=e*f*d^2 ∨ u=-(e*f*d^2))) :
    ∃ y : O, QuarticSplit.betaH b (m:O) (t:O) = y^2 := by
  obtain ⟨d,e,f,he,hf,hu⟩ := hc
  obtain ⟨raw,hraw⟩ := sur (d*D)
  obtain ⟨pE,pN,pEN⟩ := betaH_not_nontrivial_unit_square b hb inj raw (t:=t) hr
  obtain ⟨nE,nN,nEN⟩ := betaH_not_negative_nontrivial_unit_square b hb inj raw (t:=t) hr
  rw [hraw] at pE pN pEN nE nN nEN
  have hp (h : u=e*f*d^2) : QuarticSplit.betaH b (m:O) (t:O)=e*f*(d*D)^2 := by
    rw [hD,h]
    ring
  have hn (h : u=-(e*f*d^2)) : QuarticSplit.betaH b (m:O) (t:O)=(-(e*f))*(d*D)^2 := by
    rw [hD,h]
    ring
  rcases hu with hu|hu
  · have h := hp hu
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl
    · exact ⟨d*D,by simpa using h⟩
    · exact (pN (by simpa using h)).elim
    · exact (pE (by simpa using h)).elim
    · exact (pEN h).elim
  · have h := hn hu
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl
    · rw [h] at hpos
      simp only [one_mul,neg_mul,one_mul,map_neg,map_pow] at hpos
      linarith only [hpos, sq_nonneg (σ (d*D))]
    · exact (nN (by simpa using h)).elim
    · exact (nE (by simpa using h)).elim
    · exact (nEN h).elim

end FctCube8.QuarticReduce

end Bundled_FctQuarticSynthesis

/- FctQuarticPositive -/
section Bundled_FctQuarticPositive

namespace FctCube8.QuarticReduce
open FctCube8.QuarticSplit

theorem betaH_pos {m n v r s : ℕ} (b : ℝ) (hb : b^4=3)
    (hm : 0 < m) (hn : 0 < n) (hv : 0 < v)
    (he : 243*m^8=n^8+2*v^2)
    (hr : m^2=8*r+1) (hs : n^2=8*s+1) :
    0 < betaH b (m:ℝ) ((r:ℝ)-(s:ℝ)) := by
  have H := betaH_relation b hb hr hs
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have he' : 243*(m:ℝ)^8=(n:ℝ)^8+2*(v:ℝ)^2 := by exact_mod_cast he
  rcases le_or_gt b 0 with hb0|hb0
  · have hb1 : 3*b-1 < 0 := by linarith
    have hn2 := pow_pos hn' 2
    have hm2 := pow_pos hm' 2
    have hf : 3*b*(m:ℝ)^2-(n:ℝ)^2 < 0 := by
      have h := mul_nonpos_of_nonpos_of_nonneg (show 3*b≤0 by linarith) hm2.le
      linarith
    by_contra! h
    linarith only [H, mul_nonneg_of_nonpos_of_nonpos hb1.le h, hf]
  · have hb1 : 1 < b := by
      by_contra! h
      have hh := pow_le_pow_left₀ hb0.le h 4
      rw [hb] at hh
      norm_num at hh
    have hk : ((n:ℝ)^2)^4 < (3*b*(m:ℝ)^2)^4 := by
      rw [← pow_mul, mul_pow, mul_pow, hb, ← pow_mul]
      norm_num
      linarith only [he',pow_pos hv' 2]
    have hf : 0 < 3*b*(m:ℝ)^2-(n:ℝ)^2 := by
      by_contra! h
      have h' : 3*b*(m:ℝ)^2 ≤ (n:ℝ)^2 := by linarith
      have h0 : 0 ≤ 3*b*(m:ℝ)^2 :=
        mul_nonneg (mul_nonneg (by norm_num) hb0.le) (pow_nonneg hm'.le _)
      exact (not_lt_of_ge (pow_le_pow_left₀ h0 h' 4)) hk
    by_contra! h
    linarith only [H, mul_nonpos_of_nonneg_of_nonpos (show 0≤3*b-1 by linarith) h, hf]

theorem image_betaH_pos {O : Type*} [CommRing O] (b : O) (hb : b^4=3)
    (σ : O →+* ℝ) {m n v r s : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hv : 0 < v) (he : 243*m^8=n^8+2*v^2)
    (hr : m^2=8*r+1) (hs : n^2=8*s+1) :
    0 < σ (betaH b (m:O) ((r:O)-(s:O))) := by
  have hb' : (σ b)^4=3 := by
    simpa only [map_pow,map_ofNat] using congrArg σ hb
  simpa [betaH,q,map_ofNat] using betaH_pos (σ b) hb' hm hn hv he hr hs

end FctCube8.QuarticReduce

end Bundled_FctQuarticPositive

/- FctQuarticE7 -/
section Bundled_FctQuarticE7

namespace FctCube8.QuarticReduce
variable {K : Type*} [Field K] [CharZero K]

def F (b X : K) : K := (X-b)*(X^2+b^2)
def D (b : K) : K := -(b^2+b)
def V (X : K) : K := X^3+2*X^2+2*X
def Y0 (b : K) : K := (4+b+3*b^2-2*b^3)/9

theorem base_point (b : K) (hb : b^4=3) (hb0 : b≠0) :
    D b * (Y0 b)^2 = V ((-1/3)/b-1) := by
  unfold D Y0 V
  have hi : (-1/3:K)/b = -b^3/9 := by
    field_simp
    linear_combination 3*hb
  rw [hi]
  linear_combination
    ((b^5 - 36*b^4 + 72*b^3 + 72*b^2 + 48*b - 243)/729) * hb

omit [CharZero K] in
theorem quartic_identity (b X : K) (hb : b^4=3) :
    (X+b)*F b X = X^4-3 := by
  unfold F
  linear_combination -hb

omit [CharZero K] in
theorem E7_factor (b X : K) (hb0 : b≠0) :
    b^3*V (X/b-1) = F b X := by
  unfold V F
  field_simp
  ring

theorem E7_lift (b m n v s : K) (hb : b^4=3) (hm : m≠0) (hv : v≠0)
    (he : 243*m^8=n^8+2*v^2)
    (hH : (3*b-1)*s^2=121*(3*b*m^2-n^2)) :
    ∃ X Y : K, D b * Y^2 = V X ∧ b*(X+1)= -n^2/(3*m^2) := by
  have hb0 : b≠0 := by
    intro h; rw [h] at hb; norm_num at hb
  have hb1 : 3*b-1≠0 := by
    intro h
    have q : b=(1:K)/3 := by
      field_simp
      linear_combination h
    rw [q] at hb; norm_num at hb
  let T : K := -n^2/(3*m^2)
  let T0 : K := -1/3
  have heT : T^4-3=-2*v^2/(81*m^8) := by
    dsimp [T]
    field_simp
    linear_combination -81*he
  have ht : (T+b)*(121*m^2)=(T0+b)*s^2 := by
    dsimp [T,T0]
    field_simp
    linear_combination -hH
  have ht0 : T0+b≠0 := by
    dsimp [T0]
    intro h
    apply hb1
    linear_combination 3*h
  have hs0 : s≠0 := by
    intro h
    rw [h, zero_pow (by decide : 2≠0), mul_zero] at ht
    have hd : 121*m^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm)
    have hT : T = -b := by
      have hf := (mul_eq_zero.mp ht).resolve_right hd
      linear_combination hf
    rw [hT] at heT
    have he0 : -(2:K)*v^2/(81*m^8) = 0 := by
      rw [← heT, neg_pow, hb]; norm_num
    apply hv
    have hd' : (81:K)*m^8≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hm)
    have hp := (mul_eq_zero.mp ((div_eq_zero_iff).mp he0 |>.resolve_right hd')).resolve_left (by norm_num : -(2:K)≠0)
    exact (pow_ne_zero 2 hv hp).elim
  have he0 : T0^4-3= -242/81 := by norm_num [T0]
  have hF : F b T * (s^2*m^6) = F b T0 * v^2 := by
    have h₁ := quartic_identity b T hb
    have h₂ := quartic_identity b T0 hb
    rw [heT] at h₁
    rw [he0] at h₂
    apply mul_left_cancel₀ ht0
    calc
      (T0+b)*(F b T*(s^2*m^6)) = ((T0+b)*s^2)*(F b T*m^6) := by ring
      _ = ((T+b)*(121*m^2))*(F b T*m^6) := by rw [ht]
      _ = ((T+b)*F b T)*(121*m^8) := by ring
      _ = ((T0+b)*F b T0)*v^2 := by rw [h₁,h₂]; field_simp; ring
      _ = (T0+b)*(F b T0*v^2) := by ring
  refine ⟨T/b-1,Y0 b*v/(s*m^3),?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 3 hb0)
    rw [E7_factor b T hb0]
    have hbase : b^3*(D b*(Y0 b)^2)=F b T0 := by
      rw [base_point b hb hb0, E7_factor b T0 hb0]
    field_simp
    linear_combination hbase*v^2-hF
  · change b*(T/b-1+1)=T
    field_simp
    ring

end FctCube8.QuarticReduce

end Bundled_FctQuarticE7

/- FctQuarticLiftReduction -/
section Bundled_FctQuarticLiftReduction

namespace FctCube8.QuarticReduce
open FctCube8.QuarticSplit

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O]
  [NormalizedGCDMonoid O] [Field K] [CharZero K]

theorem lift_octic (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (sur : Function.Surjective (Raw.eval b))
    (ι : O →+* K) (σ : O →+* ℝ)
    (unitClass : ∀ u : Oˣ, ∃ d e f : O,
      (e=1 ∨ e=2+b^2) ∧ (f=1 ∨ f=2+b+b^2+b^3) ∧
      ((u:O)=e*f*d^2 ∨ (u:O)=-(e*f*d^2)))
    {m n v : ℕ} (hm : 0 < m) (hn : 0 < n) (hv : 0 < v)
    (hmo : Odd m) (hno : Odd n) (hcop : Nat.Coprime m n) (h3 : Nat.Coprime 3 n)
    (he : 243*m^8=n^8+2*v^2) :
    ∃ X Y : K, D (ι b)*Y^2=V X ∧ (ι b)*(X+1)= -(n:K)^2/(3*(m:K)^2) := by
  obtain ⟨r,hr⟩ := odd_sq hmo
  obtain ⟨s,hs⟩ := odd_sq hno
  obtain ⟨d,u,hdu⟩ := betaH_unit_square b hb hmo hno hcop h3 he hr hs
  have hrZ : (m:ℤ)^2=8*(r:ℤ)+1 := by exact_mod_cast hr
  let t : ℤ := (r:ℤ)-(s:ℤ)
  have hdu' : betaH b ((m:ℤ):O) (Int.cast t) = (u:O)*d^2 := by simpa [t] using hdu
  have hpos := image_betaH_pos b hb σ hm hn hv he hr hs
  have hpos' : 0 < σ (betaH b ((m:ℤ):O) (Int.cast t)) := by simpa [t] using hpos
  obtain ⟨y,hy⟩ := betaH_square_of_classes b hb inj sur σ (t:=t) hrZ hpos' hdu' (unitClass u)
  have hy' : betaH b (m:O) ((r:O)-(s:O)) = y^2 := by simpa [t] using hy
  have H := betaH_relation b hb hr hs
  rw [hy'] at H
  have HK :
      (3*(ι b)-1)*(ι y)^2=121*(3*(ι b)*(m:K)^2-(n:K)^2) := by
    simpa only [map_mul,map_sub,map_ofNat,map_one,map_pow,map_natCast] using congrArg ι H
  have hbK : (ι b)^4=3 := by
    simpa only [map_ofNat,map_pow] using congrArg ι hb
  have heK : 243*(m:K)^8=(n:K)^8+2*(v:K)^2 := by exact_mod_cast he
  exact E7_lift (ι b) (m:K) (n:K) (v:K) (ι y) hbK (by exact_mod_cast hm.ne')
    (by exact_mod_cast hv.ne') heK HK

end FctCube8.QuarticReduce

end Bundled_FctQuarticLiftReduction

/- FctQuarticDescent -/
section Bundled_FctQuarticDescent

namespace FctCube8.QuarticDescent

def n0 (A B C D : ℤ) : ℤ := A^2+3*B^2-6*C*D
def n1 (A B C D : ℤ) : ℤ := 2*A*B-C^2-3*D^2

private theorem sq4 (a : ℤ) : (a^2 % 4 = 0 ∧ 2 ∣ a) ∨ (a^2 % 4=1 ∧ ¬2 ∣ a) := by
  have h := ((Int.mod_modEq a 4).pow 2).symm.eq
  have t : a % 4=0 ∨ a % 4=1 ∨ a % 4=2 ∨ a % 4=3 := by omega
  rcases t with t|t|t|t <;> rw [t] at h <;> norm_num at h <;> omega

theorem no_abs_one {A B C D : ℤ}
    (h : (n0 A B C D)^2-3*(n1 A B C D)^2=1) :
    |n1 A B C D| ≠ 1 := by
  intro h1
  have h2 : n0 A B C D=2 ∨ n0 A B C D= -2 := by
    have hp : (n0 A B C D)^2=2^2 := by
      have hs := congrArg (fun w : ℤ => w^2) h1
      rw [sq_abs] at hs
      linarith only [h,hs]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hp
  unfold n0 at h2
  unfold n1 at h1
  rw [mul_assoc 2 A B] at h1
  rw [mul_assoc (6:ℤ) C D] at h2
  have hcd : 2 ∣ C*D := by
    by_cases hc : 2 ∣ C
    · exact dvd_mul_of_dvd_left hc _
    by_cases hd : 2 ∣ D
    · exact dvd_mul_of_dvd_right hd _
    have h3 := sq4 C
    have h4 := sq4 D
    rw [abs_eq_max_neg] at h1
    omega
  have hA := sq4 A
  have hB := sq4 B
  omega

theorem pell_decrease {a b : ℤ} (h : a^2-3*b^2=1) (hb : 1 < |b|) :
    |7*b-4*a| < |b| ∨ |7*b+4*a| < |b| := by
  have hp : 3*|b| < 2*|a| := by
    apply (sq_lt_sq₀ (by have := abs_nonneg b; omega) (by have := abs_nonneg a; omega)).mp
    rw [mul_pow,mul_pow,sq_abs,sq_abs]
    nlinarith only [h,sq_nonneg b]
  have hq : |a| < 2*|b| := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by omega)).mp
    rw [mul_pow,sq_abs,sq_abs]
    have hc : 1 < b^2 := by
      rw [← sq_abs]; nlinarith
    nlinarith only [h,hc]
  simp only [abs_eq_max_neg] at *
  omega

theorem norm_one_nonneg {A B C D : ℤ} (ha : (n0 A B C D)^2=1)
    (hb : n1 A B C D=0) : n0 A B C D=1 := by
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show (n0 A B C D)^2=(1:ℤ)^2 by simpa using ha)
  rcases h with h|h
  · exact h
  unfold n0 at h
  unfold n1 at hb
  have h1 : (A^2+3*B^2+1)^2=36*C^2*D^2 := by
    rw [show A^2+3*B^2+1=6*C*D by linarith only [h]]; ring
  have h2 : (C^2+3*D^2)^2=4*A^2*B^2 := by
    rw [show C^2+3*D^2=2*A*B by linarith only [hb]]; ring
  exfalso
  linarith only [h1,h2,sq_nonneg (A^2-3*B^2),sq_nonneg (C^2-3*D^2),sq_nonneg A,sq_nonneg B]

theorem relative_decrease {A B C D : ℤ} (ha : n0 A B C D=1)
    (hb : n1 A B C D=0) (hn : B ≠ 0) :
    |A+2*B-(C+3*D)| < |B| ∨ |A+2*B+(C+3*D)| < |B| := by
  unfold n0 at ha
  unfold n1 at hb
  have hab : 0 ≤ A*B := by linarith only [hb,sq_nonneg C,sq_nonneg D]
  have hb2 : 1 ≤ B^2 := by
    have := sq_pos_of_ne_zero hn
    omega
  have hp : |A+B| < |C+3*D| := by
    rw [← sq_lt_sq]
    linarith only [ha,hb,hb2,sq_nonneg D]
  have hq : |C+3*D| < |A+3*B| := by
    rw [← sq_lt_sq]
    linarith only [ha,hb,hb2,sq_nonneg C]
  have hsign : (0 ≤ A ∧ 0 ≤ B) ∨ (A ≤ 0 ∧ B ≤ 0) := by
    rcases le_total 0 B with h|h
    · exact Or.inl ⟨nonneg_of_mul_nonneg_left hab (lt_of_le_of_ne h (Ne.symm hn)),h⟩
    · exact Or.inr ⟨by by_contra hf; exact (not_lt.mpr hab) (mul_neg_of_pos_of_neg
                        (lt_of_not_ge hf) (lt_of_le_of_ne h hn)),h⟩
  simp only [abs_eq_max_neg] at *
  omega

end FctCube8.QuarticDescent

end Bundled_FctQuarticDescent
