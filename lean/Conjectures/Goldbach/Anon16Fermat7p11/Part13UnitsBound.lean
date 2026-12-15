import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsIntegral
import Conjectures.Goldbach.Anon16Fermat7p11.Part13UnitsDual

noncomputable section
namespace F711.UnitCert
open NumberField F711.Dyadic Polynomial

local instance : basePrime.IsMaximal := base_maximal
local instance : Field F8 := Ideal.Quotient.field basePrime

set_option maxHeartbeats 1200000 in
theorem bound (E : Type) [Field E] [Algebra K E] [NumberField E]
    (hd : Module.finrank K E = 11) (hc : Nat.card (D0.unitNorm K E).ker = 32768)
    (l u v r : Z3) (hdv : u = times (power l 7) v)
    (hr : parity (times u r) = o) (hl : parity l = o)
    (s : E) (hs : s^11 = 4*val (algebraMap K E t) u)
    {n : ℕ} (p q g w : Fin n → Vec)
    (hp : ∀ i, folded (rhs u) (prep l 0 (p i)) (prep l 0 (q i)) = target l)
    (hg : ∀ i, logs (prep l 0 (p i)) (prep l 0 (q i)) = g i)
    (hw : ∀ i, (w i).length ≤ 11)
    (ht : ∀ i j, test (w i) (g j) = if i = j then o else z) :
    2^n ≤ Nat.card (unitRed E).range := by
  have he : Module.finrank ℚ E = 33 := by
    rw [← Module.finrank_mul_finrank ℚ K E, F711.degree, hd]
  have cr := card_r E he
  let : Finite F8 := Nat.finite_of_card_ne_zero (by rw [card_f]; decide)
  let : Finite (Residue E) := Nat.finite_of_card_ne_zero (by rw [cr]; decide)
  let : Nontrivial (Residue E) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro h
    exact (by decide : (8:ℕ)^11 ≠ 1) (cr.symm.trans Nat.card_unique)
  let : CharP (Residue E) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by simpa using two_zero E)
  obtain ⟨a,ha⟩ := alpha E u s hs
  obtain ⟨hx,hn⟩ := nil_index a _ ha (by rw [map_pow]; exact (red_u E u r hr).pow _)
  have honto := onto (embed E) _ hx hn (by rw [cr,card_f])
  obtain ⟨D,hD,hval⟩ := diff_exists _ _ hx hn honto
  have hu : val (T E) l ^ 7 ∣ val (T E) u := by
    rw [hdv,val_mul _ (cubicT E),val_pow _ (cubicT E)]
    exact dvd_mul_right _ _
  have hl' : val (T E) l ≠ 0 := by
    intro h
    have h1 := red_l E l hl
    rw [h,map_zero] at h1
    exact zero_ne_one h1
  choose e he1 he2 using fun i => mk_pair _ _ (cubicT E) l u ha hu hl' _ _ (hp i)
  have rd (y : 𝓞 E) (m : Vec) (h : ev (T E) a m = val (T E) l ^ 38 * y) :
      red E y = eval₂RingHom (embed E) (red E a) (poly m) := by
    have hm := congrArg (red E) h
    rw [map_mul,map_pow,red_l E l hl,one_pow,one_mul,ev_map] at hm
    rw [eval_poly]
    exact hm.symm
  have ans (i : Fin n) : D (red E (e i).val) * red E ((e i)⁻¹).val =
      eval₂RingHom (embed E) (red E a) (poly (g i)) := by
    rw [rd _ _ (he1 i),rd _ _ (he2 i),hval,← hg,log_eq _ _ hx (two_zero E),eval_poly]
  rw [← range_eq E hd]
  apply card_of_differentials E hd hc (RingHom.id _) D hD e
  simp only [RingHom.id_apply,ans]
  exact independent _ _ hx hn w g hw ht

end F711.UnitCert
