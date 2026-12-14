import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SRay
open Finset GaussianChen
open scoped Classical
noncomputable section

abbrev Pair (p : ℕ) := ZMod p × ZMod p

def pt (p : ℕ) (z : GaussianInt) : Pair p := (z.re,z.im)
def nrm {p : ℕ} (x : Pair p) : ZMod p := x.1^2+x.2^2
def times {p : ℕ} (x y : Pair p) : Pair p :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

lemma pt_mul (p : ℕ) (x y : GaussianInt) :
    pt p (x*y) = times (pt p x) (pt p y) := by
  ext <;> simp [pt,times,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

lemma pt_one (p : ℕ) : pt p 1 = (1,0) := by simp [pt]

lemma pt_norm (p : ℕ) (x : GaussianInt) : nrm (pt p x) = (gnorm x : ZMod p) := by
  rw [← Int.cast_natCast (R := ZMod p),gnorm_eq_int]
  simp [nrm,pt]

lemma nrm_times {p : ℕ} (x y : Pair p) : nrm (times x y) = nrm x * nrm y := by
  simp only [nrm,times]
  ring

def modG (S : Finset ℕ) : GaussianInt := ((∏ p ∈ S,p : ℕ) : GaussianInt)

variable {S : Finset ℕ} {p : ℕ}

lemma modG_ne (hs : ∀ p ∈ S, Nat.Prime p) : modG S ≠ 0 := by
  have hn := prod_pos (s := S) (f := id) (fun p hp => (hs p hp).pos)
  exact Nat.cast_ne_zero.mpr hn.ne'

lemma div_coord (m : ℕ) (z : GaussianInt) :
    (m:GaussianInt) ∣ z ↔ (m:ℤ) ∣ z.re ∧ (m:ℤ) ∣ z.im := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.re,by simp [Zsqrtd.re_mul]⟩,⟨a.im,by simp [Zsqrtd.im_mul]⟩⟩
  · rintro ⟨⟨r,hr⟩,⟨i,hi⟩⟩
    exact ⟨⟨r,i⟩,Zsqrtd.ext (by simpa [Zsqrtd.re_mul] using hr)
      (by simpa [Zsqrtd.im_mul] using hi)⟩

lemma pt_eq (p : ℕ) (z w : GaussianInt) :
    pt p z = pt p w ↔ (p:ℤ) ∣ (z-w).re ∧ (p:ℤ) ∣ (z-w).im := by
  simp only [pt,Prod.mk.injEq,Zsqrtd.re_sub,Zsqrtd.im_sub,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub,sub_eq_zero]

lemma div_prod (hs : ∀ p ∈ S, Nat.Prime p) (n : ℤ) :
    ((∏ p ∈ S,p:ℕ):ℤ) ∣ n ↔ ∀ p ∈ S, (p:ℤ) ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (by exact_mod_cast (dvd_prod_of_mem (fun l : ℕ => l) hp : p ∣ ∏ p ∈ S,p)) h
  · intro h
    rw [Int.natCast_dvd]
    exact prod_primes_dvd _ (fun p hp => (hs p hp).prime)
      (fun p hp => Int.natCast_dvd.mp (h p hp))

lemma mk_eq (hs : ∀ p ∈ S, Nat.Prime p) (z w : GaussianInt) :
    gModMk (modG S) z = gModMk (modG S) w ↔ ∀ p ∈ S, pt p z = pt p w := by
  rw [gModMk_eq_iff,modG,div_coord,div_prod hs,div_prod hs]
  simp only [pt_eq]
  exact ⟨fun h p hp => ⟨h.1 p hp,h.2 p hp⟩,fun h =>
    ⟨fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩⟩

def liftPt (S : Finset ℕ) (x : GMod (modG S)) (i : ↥S) : Pair i.val :=
  pt i.val ((gModMk_surjective (modG S) x).choose)

lemma lift_mk (hs : ∀ p ∈ S, Nat.Prime p) (x : GaussianInt) (i : ↥S) :
    liftPt S (gModMk (modG S) x) i = pt i.val x :=
  (mk_eq hs _ _).mp ((gModMk_surjective (modG S) _).choose_spec) i.val i.property

lemma lift_mul (hs : ∀ p ∈ S, Nat.Prime p) (x y : GMod (modG S)) (i : ↥S) :
    liftPt S (x*y) i = times (liftPt S x i) (liftPt S y i) := by
  obtain ⟨x,rfl⟩ := gModMk_surjective _ x
  obtain ⟨y,rfl⟩ := gModMk_surjective _ y
  rw [← map_mul,lift_mk hs,lift_mk hs,lift_mk hs,pt_mul]

lemma lift_one (hs : ∀ p ∈ S, Nat.Prime p) (i : ↥S) :
    liftPt S 1 i = (1,0) := by
  rw [← map_one (gModMk (modG S)),lift_mk hs,pt_one]

lemma lift_inj (hs : ∀ p ∈ S, Nat.Prime p) : Function.Injective (liftPt S) := by
  intro x y h
  obtain ⟨x,rfl⟩ := gModMk_surjective _ x
  obtain ⟨y,rfl⟩ := gModMk_surjective _ y
  apply (mk_eq hs x y).mpr
  intro p hp
  simpa only [lift_mk hs] using congrFun h (⟨p,hp⟩ : ↥S)

lemma lift_bij (hs : ∀ p ∈ S, Nat.Prime p) : Function.Bijective (liftPt S) := by
  let : Fintype (GMod (modG S)) := fintypeGMod (modG_ne hs)
  let : ∀ i : ↥S, NeZero i.val := fun i => ⟨(hs _ i.property).ne_zero⟩
  apply (Fintype.bijective_iff_injective_and_card (liftPt S)).mpr
  refine ⟨lift_inj hs,?_⟩
  rw [card_gMod (modG_ne hs),modG,gnorm_natCast,Fintype.card_pi]
  simp only [Pair,Fintype.card_prod,ZMod.card,← sq]
  rw [Finset.prod_coe_sort S (fun p => p ^ 2),prod_pow]

lemma one_times {p : ℕ} (hp : p.Prime) (x : Pair p) (hx : nrm x ≠ 0) :
    ∃ y : Pair p, times x y = (1,0) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨(x.1/nrm x, -x.2/nrm x),?_⟩
  apply Prod.ext
  · simp only [times]
    field_simp
    unfold nrm
    ring
  · simp only [times]
    ring

lemma lift_unit (hs : ∀ p ∈ S, Nat.Prime p) (x : GMod (modG S)) :
    IsUnit x ↔ ∀ i : ↥S, nrm (liftPt S x i) ≠ 0 := by
  constructor
  · rintro ⟨u,rfl⟩ i
    let : Fact i.val.Prime := ⟨hs _ i.property⟩
    have he := congrArg (fun z => nrm (liftPt S z i)) u.val_inv
    rw [lift_mul hs,nrm_times,lift_one hs] at he
    intro h
    rw [h,zero_mul] at he
    simp [nrm] at he
  · intro h
    choose y hy using fun i : ↥S => one_times (hs _ i.property) _ (h i)
    obtain ⟨z,rfl⟩ := (lift_bij hs).2 y
    have he : x*z = 1 := by
      apply lift_inj hs
      funext i
      rw [lift_mul hs,lift_one hs]
      exact hy i
    exact ⟨⟨x,z,he,(mul_comm _ _).trans he⟩,rfl⟩

end
end SRay
end Conjectures.Goldbach.Ogp12SieveShift_aux
