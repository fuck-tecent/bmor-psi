import Conjectures.Erdos.Oai14Catalan.CtPoly

namespace CatalanFour

def review (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => review f n && f n

lemma review_at {f : ℕ → Bool} {d n : ℕ} (h : review f d) (le : n < d) : f n := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [review, Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with a|a
    · exact ih h.1 a
    · exact a.symm ▸ h.2

def mask (g : Bool) (p S k M d a b : ℕ) : Bool :=
  review (fun z => a.testBit (((2:ℤ)^k * (z:ℤ)^p % (d:ℤ)).toNat)) d &&
  review (fun z => !a.testBit ((poly g p (z:ℤ) S % (d:ℤ)).toNat) || b.testBit z) (min d M)

def tile (d b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 =>
    let v := tile d b k
    v ||| (v <<< (d*2^k))

lemma shift (a n i : ℕ) : (a*2^n).testBit (i+n) = a.testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_add]
  rw [Nat.mul_div_mul_right _ _ (by positivity)]

lemma tile_at {x d b k : ℕ} (lt : x < d * 2^k) (hit : b.testBit (x % d)) :
    (tile d b k).testBit x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, mul_one] at lt
    rw [Nat.mod_eq_of_lt lt] at hit
    exact hit
  | succ k ih =>
    rw [tile, Nat.testBit_lor, Bool.or_eq_true]
    by_cases h : x < d * 2^k
    · exact .inl (ih h hit)
    right
    let v := d * 2^k
    obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (show v ≤ x from by omega)
    have hi : i < v := by
      rw [pow_succ, ← mul_assoc] at lt
      change x < v * 2 at lt
      omega
    have m : x % d = i % d := by
      rw [e, add_comm]
      exact Nat.add_mul_mod_self_left i d (2^k)
    rw [m] at hit
    rw [e, add_comm,Nat.shiftLeft_eq,shift]
    exact ih hi hit

lemma mask_at {g : Bool} {p S k M x : ℕ} {z : ℤ} (d a b h : ℕ)
    (pos : 0 < d) (size : M ≤ d*2^h)
    (eqn : poly g p (x:ℤ) S = (2:ℤ)^k * z^p) (lt : x < M)
    (cert : mask g p S k M d a b) : (tile d b h).testBit x := by
  rw [mask, Bool.and_eq_true] at cert
  obtain ⟨y,yl,hy⟩ := rhs_mod pos z p k
  have h1 := review_at cert.1 yl
  have h2 := review_at cert.2 (lt_min (Nat.mod_lt x pos) ((Nat.mod_le x d).trans_lt lt))
  have he := (poly_mod (A:=x) (d:=d) g p (S:ℤ)).trans ((congrArg
    (fun t : ℤ => t % d) eqn).trans hy)
  change a.testBit (((2:ℤ)^k * (y:ℤ)^p % (d:ℤ)).toNat) at h1
  change (!a.testBit ((poly g p ((x % d:ℕ):ℤ) S % (d:ℤ)).toNat) || b.testBit (x % d)) = true at h2
  change poly g p ((x % d:ℕ):ℤ) S % (d:ℤ) = _ at he
  rw [he,h1] at h2
  exact tile_at (lt.trans_le size) h2

lemma both {i x y : ℕ} (a : x.testBit i) (b : y.testBit i) : (x &&& y).testBit i := by
  rw [Nat.testBit_land, a, b]; rfl

lemma impossible {x m M low : ℕ} (lx : low ≤ x) (hx : x < M)
    (h : m.testBit x) (sm : m % (1 <<< M) < (1 <<< low)) : False := by
  simp only [Nat.shiftLeft_eq,one_mul] at sm
  have e := Nat.testBit_eq_false_of_lt
    (sm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) lx))
  simpa [Nat.testBit_mod_two_pow, hx,h] using e

def Screen (g : Bool) (p S k M low : ℕ) : Prop :=
  ∀ x : ℕ, low ≤ x → x < M → ∀ z : ℤ, poly g p (x:ℤ) S = (2:ℤ)^k * z^p → False

end CatalanFour

namespace CatalanFour.Sieve

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row0 : Screen true 5 1 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 411042073 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 696983980309 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 346779031621862089 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 895534030657801957645 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 793693735548666814993283565589 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 15963880218497602728717518000293675777 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1611239863383197487018902567872263134688576019 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 11874701560144105579012231604483230226748444770305 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 241 2886824755836974112698920959002055420074494729043785157169289940177619223 1879004683433033755335245056440847748023947771040917802508178018140162083 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row1 : Screen true 5 32 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 411042073 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 89719774369 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 1175740880969147011 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1201344572839042221187 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 168669349266459547746525258001 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 212775822567825867788263854747140522065 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 357030780410308814370885001333252988975792137 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 11875057789462663819790010221284778675191956111361 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 147647499953341381701922282762945904574970513337450864737 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row2 : Screen true 5 243 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 200308102609 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 346779031621862089 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 74944454832962406433 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 2558087657188563095986406401 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 1361629226258865071547934325962681901059 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 267609112627774642684145871525976619662442545 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 47890534543829506026735458747788734468865058907619393 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row3 : Screen true 5 1024 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 411042073 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 696983980309 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 91222639524841633 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 74944454832962406433 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 1307883679876196182453976567875 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 340282366926727405933502023157275426825 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1887206008605071206214305466804898021994136875 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 47890534543829506026735458747788734468865058907619393 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row4 : Screen true 5 3125 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 89719774369 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 433512561630578713 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 895534030657801957645 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 1268443844681921908506838061059 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 1361629226258865071547934325962681901059 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 714321343161725955656836495616560574047981573 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 1532495666509686549343423076177501898130802830861139971 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row5 : Screen true 5 7776 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 98053959073 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 1175740880969147011 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 295771657029501128713 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 793693735548666814993283565589 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 62716379622278381582132727905452033 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 719613368980353959035381098053015758855938565 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 1876616631542109580726657704976321208550722523113473 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 895603113678533744671865297701844097939118758650274996517 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row6 : Screen true 5 16807 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 200308102609 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 1175740880969147011 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1162125519882553345 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 2558087657188563095986406401 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 42540490777146089893752150712306368577 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 714321343161725955656836495616560574047981573 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 83907732002441798424367174858571053247026047968903617 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row7 : Screen true 5 32768 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 411042073 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 89719774369 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 648978229168791589 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 295771657029501128713 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 4026970275589019583218985985 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 170473492286614959584413315437435035665 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1611239863383197487018902567872263134688576019 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 1876616631542109580726657704976321208550722523113473 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row8 : Screen true 5 59049 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 89719774369 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 346779031621862089 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1780182935628989628679 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 1955964609606705489615601664839 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 212775822567825867788263854747140522065 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 212205531873652793022146828714936250553868689 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 194952626406846779619137753707470879550653261177562129 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 104688931205550207625319615945894058105359881198278582817 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row9 : Screen true 5 100000 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 696983980309 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 1909702404501225559 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1201344572839042221187 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 4954631953329868338315133441 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 62716379622278381582132727905452033 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1439449027408684800771499443346357881603109123 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 5986311427187323895677740624634594022981119925813761 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 3640152711878046586157069265084019578199546207542469633 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row10 : Screen true 5 161051 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 41 1378818736651 200308102609 14 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 61 1154470721324345347 648978229168791589 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 71 1180594192085416935427 1780182935628989628679 13 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 101 1309914647515054879075645670467 4026970275589019583218985985 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 131 1361145207472481878536924095327897387011 350921707705107115802207366194949259529 12 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 151 2330477215196999814887950329971297982538645783 1119266289526619397666860215131283866571050061 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 181 1556470060116154973847123159519763190199979604389265539 30727342601311261784734379735666735543224635444236929 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 1638255694361436192544465585592253123279209054050957658947 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row11 : Screen true 5 248832 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 200308102609 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 91222639524841633 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1780182935628989628679 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 168669349266459547746525258001 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 833525905460964413605826319581466625 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 35438409376679592385579751611143515443784065 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 194952626406846779619137753707470879550653261177562129 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row12 : Screen true 5 371293 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 145 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 200308102609 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 433512561630578713 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 295771657029501128713 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 39847409144605465217337442369 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 42540490777146089893752150712306368577 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 35438409376679592385579751611143515443784065 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 47890534543829506026735458747788734468865058907619393 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row13 : Screen true 5 625 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 265 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 1890258575479 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 52125720834680641 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 147575130170725498897 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 19887228800298568933069324417 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 11008364032429875939342976101336031489 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 133805832415416240272888605447797441866760289 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 95781536538849411768316043323776489849553836253904929 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row14 : Screen true 5 20000 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 265 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 5343745 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 520538632825 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 96634015397886625 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 664229171671841390629 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 168360539678334122309957189905 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 129641592482494774874993022139640125537 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 16769117956547530413885458502935260229075713 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 6736620538878269498941365174429174390255034036130305 12 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 1718119161985984068708272714724281688748916307091982927971 895603113678533744671865297701844097939118758650274996517 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row15 : Screen true 5 151875 0 524288 1 := by
  intro x lx hx z e
  have m0 := mask_at 11 1027 265 16 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 1174405219 17195137 15 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 1378818736651 2096561426527 14 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 1154470721324345347 52125720834680641 14 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 1180594192085416935427 1204236363186049389187 13 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 1309914647515054879075645670467 797978083752529700385756385813 13 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 1361145207472481878536924095327897387011 340366845692867552332352964323094593545 12 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 379116434078142450819707248854071062295478409 12 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1556470060116154973847123159519763190199979604389265539 6735330298603328173041306415018832923447839147692545 12 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

end CatalanFour.Sieve

namespace CatalanFour.Sieve

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row16 : Screen false 5 2 1 32768 2 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 2042 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 542664722 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 179439548738 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 1297956458337583178 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 799101346113523690322 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 9909263906659736676630266882 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 393475846570220346814914927018331604258 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 111591008443787862242946413060290973496640135 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 431021772575762512809006910107497486782745495639949602 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row17 : Screen false 5 64 1 32768 33 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 1534 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 542664722 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 1191067237828 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 119635769376713478 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 446727115987625399256 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 2069835750815665733716532398088 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 212689463930129979296497659694916094016 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 719808845410051100568939674217365444585623553 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 1498039204747076797493594243400643279425720354476032 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row18 : Screen false 5 486 1 32768 244 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 2042 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 897600640 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 287134651828 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 1477410619191242770 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 506628891557952540 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 11141573875164726152367603904 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 86925803771512513555384226642739069472 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 22302303265327837612473892162721906569521155 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 1655215641189336984272700110117485448123921931364737024 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row19 : Screen false 5 2048 1 32768 1025 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 2042 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 542664722 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 1144371514960 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 24721440943126538 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 506628891557952540 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 85423929182212180447043010576 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 276491290869885863169847301619717286168 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 713624592473220029313845488089718295451820073 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 374190180372971482449663451407481564368494447821986 8 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 788470089900774925263259519732086669537614704094352512005 18402366422916166998675626811346597879475311211289583872 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row20 : Screen false 5 6250 1 32768 3126 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 2042 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 176199312 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 614030518946 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 326094827305361570 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 799101346113523690322 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 39654051376775740095146762768 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 86925803771512513555384226642739069472 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 4227693402767492799905004103490574990315521 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 23948257173156511140660850220188153225803077708415232 8 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 788470089900774925263259519732086669537614704094352512005 18402366422916166998675626811346597879475311211289583872 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row21 : Screen false 5 15552 1 32768 7777 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 1534 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 897600640 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 749618236716 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 1744336728082359648 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 947904878123620644448 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 1270127916204894335665860772096 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 183955801700357718904376908216160108544 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1427598185226690836344490830710408627302174721 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 83808350872695466402293009680307476561275293468459008 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row22 : Screen false 5 33614 1 32768 16808 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 1534 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 20054444 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 287134651828 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 119635769376713478 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 698754385904322987656 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 11141573875164726152367603904 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 437066780377734607263991908334455832642 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 732307599193491896294351508486589332392961 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 383124045068219337879542126431590092103117161216606280 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row23 : Screen false 5 1250 1 32768 626 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 1918 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 20054444 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 867932169458 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 45709241664179466 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 388499996213244704960 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 85031013974700925938007998464 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 1446373361211328258862903070476539528226 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 938374394762840610410052681350159801342279761 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 288465529857528966156608611051981430935426533720850560 8 (by decide) (by decide) e hx (by decide +kernel)
  have m9 := mask_at 191 788470089900774925263259519732086669537614704094352512005 79689771324938915552111572566406587886791392477629653056 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) m9) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row24 : Screen false 5 40000 1 32768 20001 := by
  intro x lx hx z e
  have m0 := mask_at 11 517 2030 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 539497477 20054444 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 584392646725 1029586039008 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 864696119547396109 752813807063053572 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 905047956186439616653 889296392601085910272 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 634761325263071472814623567877 318195320434860376568055758980 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 788232226924039673239854101058597947557 852399931427052662794249231273537118208 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 1163559154119209674926605555236279696081559809 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 1245341160965812512517694165201717721475245418123116589 191609441411623756352695929771129127874342664003420168 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row25 : Screen false 5 8 3 32768 5 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1666 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 10813440 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 1712619111936 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 1460044931835923012 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 738878711655971165184 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 45545680697905292578309423144 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 2220994921179427535146378336182038042112 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 50201187838224879199863189402547318438379833 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row26 : Screen false 5 256 3 32768 129 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1046 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 10813440 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 303337710342 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 1162382273447734958 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 36894057773362340998 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 139582584802836474363686978568 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 856441186334040369164374005756659384968 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 103228400493993173019525946704052127038228033 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row27 : Screen false 5 1944 3 32768 973 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1666 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 533000 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 1264115271752 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 618192849837371530 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 99151249623828465760 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 3249641597903815496929915052 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 149164547728219816373520658554054058008 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 53318557125748417157805878640112116978188945 8 (by decide) (by decide) e hx (by decide +kernel)
  have m8 := mask_at 181 12736653151696185711250031171183043091027674371723521 1736312084435706104008539393307611319382557681795792898 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) m8) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row28 : Screen false 5 8192 3 32768 4097 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1666 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 10813440 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 6689918406 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 4138344602773676 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 99151249623828465760 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 758248928903980492314836673538 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 1619083891440486094286042907540119404808 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 462925685474135593630168427763636674238486529 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row29 : Screen false 5 25000 3 32768 12501 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1666 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 805502976 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 1662448571784 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 586771497212221522 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 738878711655971165184 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 1346896082021878231095094952068 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 149164547728219816373520658554054058008 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 151 2330477215196999814887950329971297982538645783 713624592473220029313845488089718295451820073 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row30 : Screen false 5 62208 3 32768 31105 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 1046 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 533000 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 381470065156 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 2115849709692018946 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 480778682039225647104 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 396318725386547880516853772864 9 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both m0 m1) m2) m3) m4) m5) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row31 : Screen false 5 5000 3 32768 2501 := by
  intro x lx hx z e
  have m0 := mask_at 11 265 788 12 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 31 12731137 272896000 11 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 41 11828071681 139802915076 10 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 61 11901131173434625 103103990104008552 10 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 71 83595847070516515105 2401158573053706516 9 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 101 16171876320668107073411648257 1549127405617916522717806329856 9 (by decide) (by decide) e hx (by decide +kernel)
  have m6 := mask_at 131 53609501966985733406738096499236970817 1804302720520343461348616249154874922256 8 (by decide) (by decide) e hx (by decide +kernel)
  have m7 := mask_at 181 12736653151696185711250031171183043091027674371723521 1533110469887706659162357336161435685164721895006969860 8 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both (both (both m0 m1) m2) m3) m4) m5) m6) m7) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row32 : Screen true 7 1 0 2048 1 := by
  intro x lx hx z e
  have m0 := mask_at 29 268570627 137751301 7 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 43 4604204941507 163226060353 6 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 71 1254540796967612727331 189079127038990746193 5 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 113 5192653385580806378763603889389571 35746471383103392615098947407361 5 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 127 85071129849152390863170700109527121923 12051321172067424861562106079466260625 5 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 211 1649027972989050371173909924498758530242420965134608951272850435 25836575286820700765165554938350991928094869678691607663247489 4 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both m0 m1) m2) m3) m4) m5) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row33 : Screen true 7 128 0 2048 1 := by
  intro x lx hx z e
  have m0 := mask_at 29 268570627 28650337 7 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 43 4604204941507 163226060353 6 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 71 1254540796967612727331 396316870287925249 5 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 113 5192653385580806378763603889389571 1168266396772062534801210875471473 5 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 127 85071129849152390863170700109527121923 12051321172067424861562106079466260625 5 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 197 103585013310342013895457737967851669875622178129794301444163 50216813883161954002658501934645247827628681924811631362053 4 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both m0 m1) m2) m3) m4) m5) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row34 : Screen false 7 2 1 512 2 := by
  intro x lx hx z e
  have m0 := mask_at 29 150994981 57300674 5 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 43 2201707630597 3377186640434 4 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 71 592602788218808566789 147934260922843037762 3 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 113 2596227997290379709395060905869317 2336532793544125069602421750942946 3 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 127 42867623147257150197568826809346163205 43875685316720506622790984617490973202 3 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 197 50363958617165034654654690066913934903492029688589515233285 48079019366410755594339027166402918212732915076300802 2 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both m0 m1) m2) m3) m4) m5) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row35 : Screen false 7 256 1 512 129 := by
  intro x lx hx z e
  have m0 := mask_at 29 150994981 514872346 5 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 43 2201707630597 5242343171212 4 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 71 592602788218808566789 332546430903262380040 3 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 113 2596227997290379709395060905869317 8265877969730580420731130899103856 3 (by decide) (by decide) e hx (by decide +kernel)
  have m4 := mask_at 127 42867623147257150197568826809346163205 43875685316720506622790984617490973202 3 (by decide) (by decide) e hx (by decide +kernel)
  have m5 := mask_at 197 50363958617165034654654690066913934903492029688589515233285 784637722860686240698598411997588497563423290740604665856 2 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both (both (both m0 m1) m2) m3) m4) m5) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row36 : Screen false 7 32 5 512 17 := by
  intro x lx hx z e
  have m0 := mask_at 29 71303305 8831488 5 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 43 21484276225 412350693504 4 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 71 14215040396427265 267477790649450407616 3 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 113 17747149582380826613969372322817 324518553658426726783294264836120 3 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

end CatalanFour.Sieve

namespace CatalanFour.Sieve

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row37 : Screen true 11 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 23 4194307 1 2 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 67 73786976708765679619 13510824651964421 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row38 : Screen false 11 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 23 2097157 8388602 1 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 67 38334640028177662597 3373006890 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 89 154761726417997339734081541 2685452306 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 199 200989855178751601026170138682970954887804587605455372591109 1310722 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row39 : Screen true 13 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 53 4503600709500931 1853347964283481 1 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 79 302231562990048375734275 289356276597555201 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 131 1361129467684373136732523694961184473091 144115326051745793 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 157 91410798805484886238431988651649117421070987267 295620202459627593 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row40 : Screen false 13 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 53 2322168557863045 15919714 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 79 151115727803683105144837 3221380802 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 131 685964803704410905080216601639247708677 545423746 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 157 45671939777895781428072559897529597492128120837 21565442 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row41 : Screen true 17 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 103 5070602400913133989875159138307 37765121 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 137 87282427116567594641098080547675255604227 1227242529243071697 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 239 442574537147354830050248142628207200910983503253462204222344835398370307 17626545782785 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row42 : Screen false 17 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 103 2560060001242166408491388897797 286655626 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 137 43556309119379601292398066517978020577285 1678580226 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 409 330608719105971018775865964104885064147701074447751011102612987356353017363051479693572776575340448527156909625682260148229 268447746 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row43 : Screen true 19 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 191 1593795362506238978649805029453452231327587418035302957187 2251799813701633 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 229 431362437683524879126756552789815311910490864147941063087958291382275 20266243422421505 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 419 677086576033412129827908745292665151769943792672233927345677942064618901149500526799953462054780496961214327568042733248454659 1152925937080205313 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row44 : Screen false 19 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 191 784829302249969528881225547458842956379327444666653097989 537137154 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 229 215705901424638438540977515941662815625101395318707321031363397713925 131074 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row45 : Screen true 23 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 47 70368744177667 1 1 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 139 348449143727278671074038391036105419915267 562984313290753 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row46 : Screen false 23 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 47 35184372088837 4294967290 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 139 174224571863520590007313413211395574464517 86027682 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 277 60708402882088542198172827046112724396513865622100732970419699393851151882219683845 3146242 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 461 1488565707358079833157056373195113414759935216052341172994913713276390629764741885733955901713892721446610333028847029352001935987905134597 12582978 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row47 : Screen true 29 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 59 288230376151711747 2199023517697 1 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 233 6905116340123957617409089261550760390747856078700594470238880880660483 24629147444470945 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 349 573374722349103027371827860466216332948341438621665881250012105769696809484652330727242000061938295373827 1157567096658333701 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row48 : Screen false 29 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 59 144115188075855877 4294967290 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 233 3450873996172669344385830948150661752180394430694831456863177261711365 1363186226 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 349 286687329134750048944222951830456715179865106899501958931427212125889485796639999121112570719279945613317 37750050 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 523 6864797660230505668592012594848340614169354444006139854168156758685308410003926138159563927483261331352105909823681890758554164361401894510261018733517471749 67110922 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row49 : Screen true 31 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 311 2151109991069926636318246579061412202895022845744984748235691432040367282672782167666797314115 1048577 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 373 9619630419041620901467905193319531637141118349750111268970042235482933965815490665236678295440745582830116929539 4614079672823647305 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row50 : Screen false 31 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 311 1043980937871424119213461838842401189342609785106103349818361223131577111736408444556021862405 135311618 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 373 4809815352864473950097125737900868188445886873920736869960280289946507390354507815553521449257768842009572802565 68157442 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 683 32764343951434016773177638992228938364819937694343797337426780050754869660920014921658018592154089893541243857732577782483670641836823479350917286599234969922404346386581848178110070573444980086047061901591 335545487 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row51 : Screen true 37 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 149 356811923176530535083778795703239270784303107 15188601290968535669 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 223 6739986666824439841647535104355507997060893526041992860857576456195 8388737 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row52 : Screen false 37 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 149 178405961588244985441770758308374969986318341 3586717378 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 223 3369993333393829974333432637740450160762498403270527699328184614917 1391691794 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 593 8104522595470689372094546608771799220625826246144260696230122305448134633443496403473139263021248292903766454363954949445752734630552842060375614107631603164352300530648785879045 2166358018 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row53 : Screen true 41 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 83 4835703278458516698824707 70506183131137 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 739 1445983397294816990234723386860088360656622932677753054435562541436234869787277183516552397351542927306722319311308657326804900865342756071756673636275193384830200855600004657129213509844997023538756424507110062754617131011 18018796555993093 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row54 : Screen false 41 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 83 2417851639229258349412357 4294967290 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 739 745540032520425444661538140617805031614256857891156889716245705566625856330646289390559023933673841700612630597588481090269784861309141369530500427967317163928890076493753791963236442504139081633039066408026581589720825989 1073741826 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 821 3495959950985713037648777335656424655121530667589731363784198447290774601409330138797489489662777043395181148148403017901564411459523394302824838131787580878590948565812607970800453467721647047987083745035261849074664534495048641836063693448675333 33559618 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row55 : Screen true 43 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 173 5986310706507378352962302979535135351167528063729667 12664496739558836297 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 431 2772669776752810958359489053272481320668524689614682163142127182449735440662776681794731293349574890681918539552306465503155585027 129 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row56 : Screen false 43 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 173 2994616854891020079399350222235663907275005780566021 3550052578 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 431 1386334847060408670721531148440638136873534191624964160461428308556901581965297106693876805206438525457768441448793260531583549445 8683866 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 947 297403381764801233344626906812496884859663976371314340538124618733187737244536568533514012081995688982458416629840388704253422419501362951624817674936826055043687747476660704894432553183444624158509163084094227415781557984762825438861840154301020741540495532445780357398419705687965701 4194370 0 (by decide) (by decide) e hx (by decide +kernel)
  have m3 := mask_at 1033 23010472479835483990403322355079782780110702815725111993825140844736659830539175788149213772045850096102180471474423143799567040935358239942661663696706937745327326317718036299419267640221968816529353177322874578011111950967413021081574929988648328918875696170243760521554694206208551789076095050953981469655045 2121730 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both (both m0 m1) m2) m3) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row57 : Screen true 47 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 283 7770675568904241418976431415541263099695184545095428697929906353174208398248361590787 70368744194065 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 659 1196600425665008450775706461466114142560922753374136165852782492525669082234084755535075504885111986435569322895216218380705614506644568393312076930865604310815178292575959467249046236194265404280835 2251808437239937 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row58 : Screen false 47 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 283 3885337784451458141838923876418055167151621316462173274581836405550469740394386030597 846211730 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 659 598008359209313658054416773427595376315169146328386139754420402186487685466318640225578716278643757485897045308973518346066655631936246652309859224697098071818765051907684824128238110301572953014277 1109393410 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 941 4646927839001789059985840798826526003974648411009557493969287448276292619607455972538761060357679188804462218877448700520728940337270448506340326151411841959015264169199395604737859502600155546516039488980047711040751871471218745840152583451574870256167164786710149698852732132130821 4203522 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row59 : Screen true 53 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 107 81129638414606681695789005144067 274877906945 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 743 23134322349737717735007099635340329278607953848797241090224392128579275643943554438872589443540331620491756133170540923284660140157315176754327667548081046315826062433383881548153076710110930504960097350575176436580710612995 9 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row60 : Screen false 53 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 107 40564819207303340847894502572037 4294967290 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 743 11567161174868858867503550116674264049126413908966839964742613165100905382442249001587961638250292222840469316168149591452440953654167053985220212099465609025048323911005305025757589233127009603190448907786013688643245309957 2361346 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 1061 6176826670023780019885598582835332777571528591831036089333499230567993591974069959492512840919642031364676670431105957198678686333986451225987520734158880722914172586244230421846074828528687942961062924009536800402920760388536757945728798402592571309310187884578300215293404224196566847015517651719902499911426962882565 185139210 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row61 : Screen true 59 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 709 1346594790796383617853693411139076379209899101955142800284103247425976046060809809809875729184232591538348679099937745263973467297294381998591369247781208017095543025290904552294075411908973994174798589602926952451 2380715714081268225 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 827 447483727232018677440390581184698563780606296306618690266695101382651310204808287041005915375510446182973807800009261282226493837957063343957925724968391490835186183590103188241671424191526653091321816515896979742212776360632915225180649045118418947 9 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row62 : Screen false 59 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 709 673297395398191808926846705008656469190443494761366254455556055694914900616286953563475663829830304329487005930153268085694595773102362597480644381041996841963630138179011771996930785180290575569503554181330370565 162 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 827 223741443531915623673478693573827447143064598648030783480110571316919283434461219324718834788568866558292830608276797956664031645719252737639499647941063555082164695292305934586269011752890283838700492428754689130925831308559462784118008822911467525 1049090 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both m0 m1) (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row63 : Screen true 61 1 0 64 1 := by
  intro x lx hx z e
  have m0 := mask_at 367 150306725297525326584926804818570983169541385197218235489720381595825514858683450425203583849998793019240742915 1 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx m0 (by decide +kernel)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
theorem row64 : Screen false 61 2 1 32 2 := by
  intro x lx hx z e
  have m0 := mask_at 367 75153362648762663292463379097258784876021841565070253207744426245243489597832148276491142666363345377523924997 944054954 0 (by decide) (by decide) e hx (by decide +kernel)
  have m1 := mask_at 733 11296056171481567686892339832241864297661965645359000640753186924921093602784179674646776827412402287828807547953123456607619403289475517977005715347744666265503453244908922877380753343165331542290785498972685566088314885 134234114 0 (by decide) (by decide) e hx (by decide +kernel)
  have m2 := mask_at 977 319334449525555169865019634087972431889890311050509973857133438394007843805139721324351809643062509471693682473454007592467426895667752058219562656881485711072261963640802197940149868172769391976692016554482863943740450789410043622966513222701664004281416247594749050116381640587605186036367365 2164770 0 (by decide) (by decide) e hx (by decide +kernel)
  exact impossible lx hx (both (both m0 m1) m2) (by decide +kernel)

end CatalanFour.Sieve
