import Conjectures.Goldbach.Anon16Fermat7p11.Part9EPoint
import Conjectures.Goldbach.Anon16Fermat7p11.Part9GKernel
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QSize

noncomputable section
namespace F711.D4
open D0 (bounded)

/-- A nonzero relation can be divided by seven repeatedly as long as
multiplication by seven is injective at zero. -/
theorem primitive {G : Type*} [AddCommGroup G] (P Q : G)
    (h7 : ∀ x : G, (7:ℤ) • x = 0 → x = 0)
    (h : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • P + b • Q = 0) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 := by
  classical
  let R (n : ℕ) := ∃ a b : ℤ, a.natAbs + b.natAbs = n ∧
    (a ≠ 0 ∨ b ≠ 0) ∧ a • P + b • Q = 0
  obtain ⟨c,d,hcd,he⟩ := h
  have hr : ∃ n, R n := ⟨_,c,d,rfl,hcd,he⟩
  obtain ⟨a,b,hmin,hn,hab⟩ := Nat.find_spec hr
  refine ⟨a,b,?_,hab⟩
  by_contra! bad
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := bad
  have huv : u ≠ 0 ∨ v ≠ 0 := by omega
  rw [mul_smul,mul_smul,← smul_add] at hab
  have hsmall : Nat.find hr ≤ u.natAbs + v.natAbs :=
    Nat.find_min' hr ⟨u,v,rfl,huv,h7 _ hab⟩
  rw [Int.natAbs_mul,Int.natAbs_mul,show (7:ℤ).natAbs = 7 by rfl] at hmin
  omega

theorem point_class : (QuotientAddGroup.mk point : M) ≠ 0 := by
  intro hz
  apply point_nonzero
  change descent (QuotientAddGroup.mk point) = 0
  rw [hz,map_zero]

theorem lower_bound : 2 ≤ Nat.card M := by
  let : Finite M := weak_mordell_weil.1
  let : Nontrivial M := ⟨_,_,point_class⟩
  exact Nat.succ_le_of_lt Finite.one_lt_card

theorem two_classes (h : Nat.card M ≤ 2) (X : Jac d4) :
    δ X = 0 ∨ δ X = δ point := by
  let : Finite M := weak_mordell_weil.1
  let := Fintype.ofFinite M
  by_contra! bad
  have hx : (QuotientAddGroup.mk X : M) ≠ 0 := by
    intro e
    apply bad.1
    change descent (QuotientAddGroup.mk X) = 0
    rw [e,map_zero]
  have hxp : (QuotientAddGroup.mk X : M) ≠ QuotientAddGroup.mk point :=
    fun e => bad.2 (congrArg descent e)
  rw [Nat.card_eq_fintype_card] at h
  exact h.not_gt (Fintype.two_lt_card_iff.mpr ⟨_,_,_,hxp,hx,point_class⟩)

theorem cover (h : Nat.card M ≤ 2) (x : Jac d4) :
    ∃ y, x = 2 • y ∨ x = point + 2 • y :=
  Descent.double_cover_of_map (A := Descent.SC L) δ (fun P => (kernel P).mp) point (two_classes h) x

/-- The backwards orbit only needs to stay bounded when halving after
possibly subtracting the distinguished point. -/
def Growth : Prop :=
  ∃ a : ℝ, ∀ b ≥ a, ∀ x : Jac d4,
    (2 • x ∈ bounded d4 b ∨ point + 2 • x ∈ bounded d4 b) → x ∈ bounded d4 b

theorem multiple (h : Nat.card M ≤ 2) (hg : Growth) (X : Jac d4) :
    ∃ r a : ℤ, r ≠ 0 ∧ r • X = a • point := by
  obtain ⟨a,H⟩ := hg
  obtain ⟨b,hb,hx⟩ := D0.mem_bounded Descent.d4_irreducible degree X a
  have chain (n : ℕ) : ∃ y : bounded d4 b, ∃ k : ℤ,
      X = k • point + (2^n:ℤ) • y.val := by
    induction n with
    | zero => exact ⟨⟨X,hx⟩,0,by simp⟩
    | succ n ih =>
      obtain ⟨y,k,hk⟩ := ih
      obtain ⟨z,hz⟩ := cover h y
      have hz' : z ∈ bounded d4 b := by
        apply H b hb
        rcases hz with e|e
        · exact Or.inl (e ▸ y.prop)
        · exact Or.inr (e ▸ y.prop)
      rcases hz with he|he
      · exact ⟨⟨z,hz'⟩,k,by rw [hk,he,pow_succ,mul_smul]; simp only [two_smul]⟩
      · refine ⟨⟨z,hz'⟩,k+2^n,?_⟩
        rw [hk,he,pow_succ,mul_smul,smul_add,add_smul,add_assoc]
        simp only [two_smul]
  choose y k hy using chain
  let : Finite (bounded d4 b) := D0.finite_bounded d4 b
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite y
  have hn : (2:ℤ)^j ≠ 2^i := (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective.ne hij.symm
  refine ⟨2^j-2^i,2^j*k i-2^i*k j,sub_ne_zero.mpr hn,?_⟩
  rw [sub_smul,sub_smul]
  conv_lhs => lhs; rw [hy i]
  conv_lhs => rhs; rw [hy j]
  rw [he,smul_add,smul_add,mul_smul,mul_smul,smul_comm ((2:ℤ)^j) ((2:ℤ)^i)]
  abel

theorem dependent (h : Nat.card M ≤ 2) (hg : Growth) (P Q : Jac d4) : Dependent P Q := by
  obtain ⟨r,a,hr,hp⟩ := multiple h hg P
  obtain ⟨s,b,hs,hq⟩ := multiple h hg Q
  by_cases ha : a = 0
  · exact ⟨r,0,Or.inl hr,by rw [hp,ha,zero_smul,zero_smul,zero_add]⟩
  refine ⟨b*r,-(a*s),Or.inr (neg_ne_zero.mpr (mul_ne_zero ha hs)),?_⟩
  rw [neg_smul,mul_smul,mul_smul,hp,hq,smul_comm b a,add_neg_cancel]

theorem from_reduction {A : Type} [AddCommGroup A] (red : Jac d4 →+ A)
    (order : Nat.card A = 7^5+1) (C : KernelCharts red)
    (h : Nat.card M ≤ 2) (hg : Growth) (P Q : Jac d4) :
    ∃ a b : ℤ, (¬ (7 : ℤ) ∣ a ∨ ¬ (7 : ℤ) ∣ b) ∧ a • P + b • Q = 0 :=
  primitive P Q (no_seven_of_reduction red order C) (dependent h hg P Q)

end F711.D4
end
