import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

namespace F57Lattice

variable {R : Type*} [CommRing R]

def Close (k : ℕ) (x y : R) : Prop := ∃ e, x=y+(2:R)^k*e

theorem Close.refl (k : ℕ) (x : R) : Close k x x := ⟨0,by ring⟩

theorem Close.weaken {k l : ℕ} {x y : R} (h : Close k x y) (hl : l ≤ k) :
    Close l x y := by
  obtain ⟨e,he⟩ := h
  refine ⟨(2:R)^(k-l)*e,?_⟩
  rw [he,← mul_assoc,←pow_add,Nat.add_sub_of_le hl]

theorem Close.mul {k : ℕ} {x y u v : R} (h : Close k x y) (h' : Close k u v) :
    Close k (x*u) (y*v) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  refine ⟨e*u+y*f,?_⟩
  calc
    x*u=(y+(2:R)^k*e)*u := by rw [he]
    _=y*u+(2:R)^k*e*u := by ring
    _=y*v+(2:R)^k*(e*u+y*f) := by rw [hf]; ring

theorem Close.pow {k : ℕ} {x y : R} (h : Close k x y) (m : ℕ) :
    Close k (x^m) (y^m) := by
  induction m with
  | zero => simpa using Close.refl k (1:R)
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem Close.sq {k : ℕ} {x y : R} (hk : 0 < k) (h : Close k x y) :
    Close (k+1) (x^2) (y^2) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  refine ⟨y*e+(2:R)^r*e^2,?_⟩
  rw [he,pow_succ (2:R) (r+1),pow_succ (2:R) r]
  ring

theorem Close.twoPow {k : ℕ} {x y : R} (hk : 0 < k) (h : Close k x y) (r : ℕ) :
    Close (k+r) (x^((2:ℕ)^r)) (y^((2:ℕ)^r)) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    simpa only [pow_succ (2:ℕ) r,pow_mul,Nat.add_succ] using
      ih.sq (by omega : 0 < k+r)

theorem Close.power_of_dvd {k r m : ℕ} {x y : R} (hk : 0 < k) (h : Close k x y)
    (hd : 2^r ∣ m) : Close (k+r) (x^m) (y^m) := by
  obtain ⟨a,rfl⟩ := hd
  simpa only [pow_mul] using (h.twoPow hk r).pow a

def Approx (I : Ideal R) (k : ℕ) (x : R) : Prop := ∃ t ∈ I, Close k x t

theorem Approx.mul {I J : Ideal R} {k : ℕ} {x y : R}
    (h : Approx I k x) (h' : Approx J k y) : Approx (I*J) k (x*y) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,f⟩ := h'
  exact ⟨u*v,Ideal.mul_mem_mul hu hv,e.mul f⟩

theorem Approx.power_of_dvd {I : Ideal R} {k r m : ℕ} {x : R}
    (hk : 0 < k) (h : Approx I k x) (hd : 2^r ∣ m) : Approx (I^m) (k+r) (x^m) := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t^m,Ideal.pow_mem_pow ht m,he.power_of_dvd hk hd⟩

theorem Approx.weaken {I : Ideal R} {k l : ℕ} {x : R}
    (h : Approx I k x) (hl : l ≤ k) : Approx I l x := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,he.weaken hl⟩


end F57Lattice
