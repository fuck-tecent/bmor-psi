import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsCalc

namespace F711.UnitCert
open Polynomial F711.Dyadic

def dot : Vec → Vec → Z3
  | [],_ => z
  | _,[] => z
  | a::w,b::v => plus (times a b) (dot w v)

def test (w v : Vec) : Z3 :=
  let r := dot w v
  let s := times r r
  parity (plus r (plus s (times s s)))

noncomputable section
/-- Each row of the left inverse is a trace pairing with eleven weights. -/
def weigh : Vec → F8[X] → F8
  | [],_ => 0
  | a::w,p => val theta a * p.coeff 0 + weigh w p.divX

theorem weigh_zero (w : Vec) : weigh w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [weigh,ih]

theorem weigh_add (w : Vec) (p q : F8[X]) :
    weigh w (p+q) = weigh w p + weigh w q := by
  induction w generalizing p q with
  | nil => simp [weigh]
  | cons a w ih =>
    rw [weigh,weigh,weigh,coeff_add,divX_add,ih]; ring

theorem weigh_eq (w v : Vec) : weigh w (poly v) = val theta (dot w v) := by
  induction w generalizing v with
  | nil => simp [weigh,dot,val_zero]
  | cons a w ih =>
    cases v with
    | nil => exact (weigh_zero (a::w)).trans (val_zero theta).symm
    | cons b v =>
      have hd : (X * poly v).divX = poly v := by ext i; rw [coeff_divX,coeff_X_mul]
      rw [weigh,poly_cons,divX_add,divX_C,hd,zero_add,ih,dot,val_add,val_mul _ theta_cubic]
      simp

theorem weigh_low (w : Vec) (p q : F8[X])
    (h : ∀ k < w.length, p.coeff k = q.coeff k) : weigh w p = weigh w q := by
  induction w generalizing p q with
  | nil => rfl
  | cons a w ih =>
    rw [weigh,weigh,h 0 (by simp),ih p.divX q.divX]
    intro k hk
    rw [coeff_divX,coeff_divX,h _ (by simpa using hk)]

def tr (x : F8) := x + (x*x + x*x*(x*x))

theorem tr_add (x y : F8) : tr (x+y) = tr x + tr y := by
  have h (a b : F8) : (a+b)*(a+b) = a*a+b*b := by
    linear_combination a*b*(two_zero K)
  unfold tr
  rw [h,h]; ring

def probe (w : Vec) : F8[X] →+ F8 where
  toFun p := tr (weigh w p)
  map_zero' := by simp [weigh_zero,tr]
  map_add' p q := by rw [weigh_add,tr_add]

theorem probe_eq (w v : Vec) : probe w (poly v) = val theta (test w v) := by
  change tr (weigh w (poly v)) = _
  rw [weigh_eq,test,val_par _ (two_zero K)]
  simp only [val_add,val_mul _ theta_cubic,tr]

local instance : basePrime.IsMaximal := base_maximal
local instance : Field F8 := Ideal.Quotient.field basePrime

theorem independent {R : Type} [CommRing R] (f : F8 →+* R) (x : R)
    (hx : x^11 = 0) (hn : x^10 ≠ 0) {n : ℕ} (w v : Fin n → Vec)
    (hw : ∀ i, (w i).length ≤ 11)
    (ht : ∀ i j, test (w i) (v j) = if i = j then o else z) :
    Function.Injective (fun b : Fin n → Bool => ∑ j, if b j then
      eval₂RingHom f x (poly (v j)) else 0) := by
  let P (b : Fin n → Bool) := ∑ j, if b j then poly (v j) else 0
  have mapP (b : Fin n → Bool) : eval₂RingHom f x (P b) =
      ∑ j, if b j then eval₂RingHom f x (poly (v j)) else 0 := by
    unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> rfl
  have readP (b : Fin n → Bool) (i : Fin n) :
      probe (w i) (P b) = if b i then 1 else 0 := by
    unfold P
    rw [map_sum,Finset.sum_eq_single i]
    · split
      · rw [probe_eq,ht,ite_eq_left rfl,val_one]
      · rw [map_zero]
    · intro j _ hji
      split
      · rw [probe_eq,ht,ite_eq_right (Ne.symm hji),val_zero]
      · rw [map_zero]
    · simp
  intro a b h
  have he := ker_low f x hx hn (P a) (P b) (by rw [mapP,mapP]; exact h)
  funext i
  have e : probe (w i) (P a) = probe (w i) (P b) := by
    apply congrArg tr
    apply weigh_low
    intro k hk
    have h0 := X_pow_dvd_iff.mp he k (lt_of_lt_of_le hk (hw i))
    rwa [coeff_sub,sub_eq_zero] at h0
  rw [readP,readP] at e
  cases ha : a i <;> cases hb : b i <;> simp_all only [Bool.false_eq_true,↓reduceIte,
    zero_ne_one,one_ne_zero]
end
end F711.UnitCert
