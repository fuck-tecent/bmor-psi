import Conjectures.Goldbach.Anon16Fermat5p37.Part5Digits

noncomputable section
namespace F537Real.Digits
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

def valAt {B : Type*} [CommRing B] (t : B) : List ℤ → B
  | [] => 0
  | a::s => a+t*valAt t s

def ad : List ℤ → List ℤ → List ℤ
  | [],t => t
  | a::s,[] => a::s
  | a::s,b::t => (a+b)::ad s t

def sc (a : ℤ) (s : List ℤ) := s.map (a*·)

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::s,t => ad (sc a t) (0::times s t)

theorem ad_val (s t : List ℤ) :
    valAt lam (ad s t) = valAt lam s + valAt lam t := by
  induction s generalizing t with
  | nil => simp [ad,valAt]
  | cons a s ih =>
    cases t with
    | nil => simp [ad,valAt]
    | cons b t => rw [ad,valAt,ih,valAt,valAt,Int.cast_add];ring

theorem sc_val (a : ℤ) (s : List ℤ) : valAt lam (sc a s) = a * valAt lam s := by
  induction s with
  | nil => simp [sc,valAt]
  | cons b t ih =>
    rw [show sc a (b::t)=(a*b)::sc a t from rfl,valAt,ih,valAt,Int.cast_mul]
    ring

theorem times_val (s t : List ℤ) :
    valAt lam (times s t) = valAt lam s * valAt lam t := by
  induction s with
  | nil => simp [times,valAt]
  | cons a s ih => rw [times,ad_val,sc_val,valAt,ih,valAt,Int.cast_zero];ring

def shift (n : ℕ) (s : List ℤ) := List.replicate n (0:ℤ) ++ s
theorem shift_val (n : ℕ) (s : List ℤ) :
    valAt lam (shift n s) = lam^n * valAt lam s := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift (n+1) s=0::shift n s by simp [shift,List.replicate_succ],
      valAt,ih,Int.cast_zero,pow_succ];ring

def coeffs : List ℤ := [37,-2109,35853,-286824,1314610,-3848222,7696444,-10994920,
  11560835,-9126975,5476185,-2510820,878787,-232841,45880,-6512,629,-37,1]

set_option maxHeartbeats 1200000 in
theorem coeffs_val : valAt lam coeffs = 0 := by
  norm_num [coeffs,valAt]
  linear_combination lam_eq

theorem certified (s t q : List ℤ) (he : times s t = ad [1] (times coeffs q)) :
    IsUnit (valAt lam s) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨valAt lam t,?_⟩
  rw [←times_val,he,ad_val,times_val,coeffs_val]
  simp [valAt]

theorem digit_cert (i : ℕ) (hi : i+1 ≤ 18) (s t q d : List ℤ) (a : ℤ) (r : List ℤ)
    (he : times s t = ad [1] (times coeffs q)) (ha : ¬ (37:ℤ) ∣ a)
    (hs : s = ad [1] (ad (sc 37 d) (shift i (a::r)))) :
    ∃ u : Rˣ, Digit i (u:R) := by
  refine ⟨(certified s t q he).unit, mk_digit hi _ a ha (valAt lam d) (valAt lam r) ?_⟩
  rw [IsUnit.unit_spec,hs,ad_val,ad_val,sc_val,shift_val,valAt,valAt,valAt]
  norm_num
  ring

theorem val_map (ρ : R →+* ZMod 149) (s : List ℤ) :
    ρ (valAt lam s) = valAt (ρ lam) s := by
  induction s with
  | nil => simp [valAt]
  | cons a s ih => rw [valAt,map_add,map_intCast,map_mul,ih,valAt]

def FinalUnit (P : Places) (x : R) : Prop :=
  lam^18 ∣ x-1 ∧ P.r x = 120 ∧ P.s x = 140

theorem last_cert (P : Places) (s t q d : List ℤ)
    (he : times s t = ad [1] (times coeffs q))
    (hs : s = ad [1] (sc 37 d))
    (hr : valAt (2-16-(16:ZMod 149)⁻¹) s = 120)
    (ht : valAt (2-16^2-((16:ZMod 149)^2)⁻¹) s = 140) :
    ∃ u : Rˣ, FinalUnit P (u:R) := by
  refine ⟨(certified s t q he).unit,?_⟩
  rw [IsUnit.unit_spec]
  refine ⟨?_,by rw [val_map,P.rL,hr],by rw [val_map,P.sL,ht]⟩
  apply lam_ramified.dvd.trans
  refine ⟨valAt lam d,?_⟩
  rw [hs,ad_val,sc_val]
  norm_num [valAt]

end F537Real.Digits
