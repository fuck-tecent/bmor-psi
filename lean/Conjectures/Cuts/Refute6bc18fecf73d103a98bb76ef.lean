import Mathlib

namespace GNine

def testP (x : ℕ) : Bool :=
  if x ≤ 288 then decide (Nat.Prime x) else Nat.gcd x (Nat.factorial 288) == 1

def ps (s l : ℕ) := (List.range' s l).filter testP

def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | l+1, x => (Nat.mod x 2 == 1) :: bits l (x / 2)

def flag (p : ℕ) := testP (82854 - p)

def walk (bs : List Bool) (x y : ℤ) :=
  bs.foldl (fun (u : ℤ × ℤ) b => (if b then u.1 - u.2 else -u.2, u.1)) (x,y)

def energy (bs : List Bool) : ℤ :=
  let u := walk bs 1 0
  let v := walk bs 0 1
  u.1^2 + u.2^2 + v.1^2 + v.2^2


theorem ps_append (s k l : ℕ) : ps s (k+l) = ps s k ++ ps (s+k) l := by
  unfold ps
  rw [← List.range'_append_1, List.filter_append]

set_option maxHeartbeats 2000000 in
theorem block3 : (ps 3 2048).map flag = bits 308 8955267503999661260510557502320323183152767160141079855801537693922739660044460727408676 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block2051 : (ps 2051 2048).map flag = bits 255 6336797216903788940935600080675449746549286274231076111192446664377666674688 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block4099 : (ps 4099 2048).map flag = bits 237 17525018482878715446633730819314776505075689404878079057314400932236432 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block6147 : (ps 6147 2048).map flag = bits 227 18640571302817498472711557509571179464428773100490441972655444200480 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block8195 : (ps 8195 2048).map flag = bits 226 47180742407321895898733385133993366894969723372645349627573288571976 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block10243 : (ps 10243 2048).map flag = bits 216 26443786641731946733176425827402470409622835446679495182544603648 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block12291 : (ps 12291 2048).map flag = bits 211 832411218390883824227543110006205069622861123049628969457549360 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block14339 : (ps 14339 2048).map flag = bits 219 107575077134778374892177433439581446488544626642439862299304001730 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block16387 : (ps 16387 2048).map flag = bits 211 234742431946660834261150758590616789177449118092460493801360192 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block18435 : (ps 18435 645).map flag = bits 56 24356384875635236 := by decide +kernel

def first := bits 2166 3629975376716998909808432212085934630041026868276201523605832762798293771149346258153488413591841480041338039016967192974483858101743260750430551095095845666702643289607867085466590405923226757724400435610178660166663215407887134152781904552005230010492512525065958744084309146805918821634397335060392933500051893295685037793895978422823077847689550853017049556889211582665751766318093081145364260338959931200832577001918639181034700183127899938007469535504107647923700847485253963381143515191827718901559994143384836423883599604561698795936196190983487636584998989877968972396273307977907523649498379588935912184449991881463534506869364232251054430244

theorem first_map : (ps 3 19077).map flag = first := by
  rw [ps_append 3 2048 17029, List.map_append, block3]
  rw [ps_append 2051 2048 14981, List.map_append, block2051]
  rw [ps_append 4099 2048 12933, List.map_append, block4099]
  rw [ps_append 6147 2048 10885, List.map_append, block6147]
  rw [ps_append 8195 2048 8837, List.map_append, block8195]
  rw [ps_append 10243 2048 6789, List.map_append, block10243]
  rw [ps_append 12291 2048 4741, List.map_append, block12291]
  rw [ps_append 14339 2048 2693, List.map_append, block14339]
  rw [ps_append 16387 2048 645, List.map_append, block16387]
  rw [block18435]
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem block19080 : (ps 19080 2048).map flag = bits 207 131872067427970739778008243155986674924218744616288967082849 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block21128 : (ps 21128 2048).map flag = bits 212 209717969029100375573278410677713245375446102948272542175990912 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block23176 : (ps 23176 2048).map flag = bits 196 248265833457368262047268648982493575193950349220890414120 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block25224 : (ps 25224 2048).map flag = bits 203 63242300140835554183812198277876423184993686942488029331504 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block27272 : (ps 27272 2048).map flag = bits 200 424149320645881825528523619456306431021939228176232873066880 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block29320 : (ps 29320 2048).map flag = bits 195 19030924723734295989086516217383844202785051423729019372041 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block31368 : (ps 31368 2048).map flag = bits 199 176249344103138960522374520798136314500709942553477069768200 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block33416 : (ps 33416 2048).map flag = bits 198 88202787846360077449566534016598751867331460613013403879716 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block35464 : (ps 35464 2048).map flag = bits 194 14173512586124872266080256398296950814040977754308146151553 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block37512 : (ps 37512 2048).map flag = bits 190 397042157362654420267598236065074614389888771852583967021 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem block39560 : (ps 39560 1868).map flag = bits 173 3403046619691479525357875903128934801576708027844673 := by decide +kernel

def second := bits 2167 6104909814870437507270384635446255717546730712741087099858008019960180157122680722023579026041253055381793976470520408962475114010523818519176089939122577914339853386601256618879037534470202657243801989854177450911095429205919352688111797048171074613324460732903991052527164585089082588753990140792962610379202466572631016581141754955712365585899817783484918178086670247594358259455781292323702175492081289266060866239552171913754650415777069563880348546051408920965312135169743383936499433763468054456765865540614636423504535274874037417652191070332479330604378792804037627596774232693745256377879042704758261270225681328909065826318625194166553035617

theorem second_map : (ps 19080 22348).map flag = second := by
  rw [ps_append 19080 2048 20300, List.map_append, block19080]
  rw [ps_append 21128 2048 18252, List.map_append, block21128]
  rw [ps_append 23176 2048 16204, List.map_append, block23176]
  rw [ps_append 25224 2048 14156, List.map_append, block25224]
  rw [ps_append 27272 2048 12108, List.map_append, block27272]
  rw [ps_append 29320 2048 10060, List.map_append, block29320]
  rw [ps_append 31368 2048 8012, List.map_append, block31368]
  rw [ps_append 33416 2048 5964, List.map_append, block33416]
  rw [ps_append 35464 2048 3916, List.map_append, block35464]
  rw [ps_append 37512 2048 1868, List.map_append, block37512]
  rw [block39560]
  decide +kernel


theorem first_len : first.length = 2166 := by decide +kernel
theorem second_len : second.length = 2167 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem computed :
    ¬ (energy first * energy second <
      (82854 : ℤ) * |2 * energy (first ++ second) - energy first * energy second|) := by
  decide +kernel
end GNine
namespace GNine

theorem testP_spec {x : ℕ} (hx : x ≤ 82854) : testP x = true ↔ Nat.Prime x := by
  unfold testP
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [beq_iff_eq]
    change x.Coprime (Nat.factorial 288) ↔ _
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    by_contra hn
    have hmin := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp hc
    have hb := Nat.pow_le_pow_left hmin 2
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    exact (by decide : ¬ 289^2 ≤ 82854) (hb.trans (hs.trans hx))

theorem sorted_ps :
    ((Finset.Icc 3 (82854/2 : ℕ)).filter Nat.Prime).sort (· ≤ ·) = ps 3 41425 := by
  have h : (ps 3 41425).SortedLT :=
    ((List.sortedLT_range' 3 41425 (by decide : (1:ℕ) ≠ 0)).pairwise.filter testP).sortedLT
  have he : (Finset.Icc 3 (82854/2 : ℕ)).filter Nat.Prime = (ps 3 41425).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, ps, List.mem_filter,
      List.mem_range'_1]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨a,by omega⟩, (testP_spec (by omega)).mpr c⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨⟨a,by omega⟩, (testP_spec (by omega)).mp c⟩
  rw [he]
  exact (List.toFinset_sort _ h.nodup).mpr h.sortedLE.pairwise

def upper : ℕ := ∏ q ∈ (Finset.Ioo (82854/2) 82854).filter Nat.Prime, q

theorem upper_spec {x : ℕ} (h : 41427 ≤ x) (hh : x < 82854) :
    Nat.gcd upper x = 1 ↔ ¬ Nat.Prime x := by
  change Nat.Coprime upper x ↔ _
  unfold upper
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro hc hx
    have hx' : 41427 < x := by
      rcases h.eq_or_lt with rfl | ht
      · exact False.elim ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 41427) (by decide) (by decide)) hx)
      · exact ht
    have hz := hc x (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hx',hh⟩,hx⟩)
    exact hx.coprime_iff_not_dvd.mp hz (dvd_refl x)
  · intro hn q hq
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,_⟩ := Finset.mem_Ioo.mp hm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : x ≠ 0) hd (by omega)
    exact hn (he.symm ▸ hp)

def potential (p : ℕ) : ℤ := if Nat.gcd upper (82854-p) = 1 then 0 else 1

theorem potential_spec {p : ℕ} (hp : p ∈ ps 3 41425) :
    potential p = if flag p then 1 else 0 := by
  obtain ⟨h1,h2⟩ := List.mem_range'_1.mp (List.mem_filter.mp hp).1
  unfold potential flag
  simp only [upper_spec (x := 82854-p) (by omega) (by omega),
    testP_spec (x := 82854-p) (by omega)]
  by_cases h : Nat.Prime (82854-p) <;> simp [h]

def orig (l : List ℕ) (x y : ℤ) :=
  l.foldl (fun (u : ℤ × ℤ) p => ((0 + potential p)*u.1 - u.2, u.1)) (x,y)

def evalE (l : List ℕ) : ℤ :=
  let u := orig l 1 0
  let v := orig l 0 1
  u.1^2 + u.2^2 + v.1^2 + v.2^2

theorem orig_walk (l : List ℕ) (hl : l ⊆ ps 3 41425) (x y : ℤ) :
    orig l x y = walk (l.map flag) x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons p l ih =>
    have hp := potential_spec (hl (List.mem_cons_self ..))
    have hs : l ⊆ ps 3 41425 := fun _ hm => hl (List.mem_cons_of_mem _ hm)
    have he : (0 + potential p) * x - y = (if flag p then x - y else -y) := by
      rw [hp]
      cases flag p <;> simp
    simp only [orig, walk, List.map_cons, List.foldl_cons, he]
    exact ih hs _ _

theorem energy_map (l : List ℕ) (hl : l ⊆ ps 3 41425) :
    evalE l = energy (l.map flag) := by
  unfold evalE energy
  rw [orig_walk l hl, orig_walk l hl]

end GNine
namespace GNine

theorem denial (l : List ℕ) (heq : l = ps 3 41425) :
    ¬ (evalE (l.take (l.length/2)) * evalE (l.drop (l.length/2)) <
    (82854 : ℤ) * |2 * evalE l -
      evalE (l.take (l.length/2)) * evalE (l.drop (l.length/2))|) := by
  intro hx
  have hs : l ⊆ ps 3 41425 := by
    rw [heq]
  have hm : l.map flag = first ++ second := by
    rw [heq, ps_append 3 19077 22348, List.map_append, first_map, second_map]
  have hl : l.length / 2 = first.length := by
    have hh := congrArg List.length hm
    rw [List.length_map, List.length_append, first_len, second_len] at hh
    rw [hh, first_len]
  rw [energy_map _ (fun _ ha => hs (List.take_subset (l.length/2) l ha)),
      energy_map _ (fun _ ha => hs (List.drop_subset (l.length/2) l ha)), energy_map _ hs,
      List.map_take, List.map_drop, hm, hl, List.take_left, List.drop_left] at hx
  exact computed hx

end GNine
theorem bridgeGNine (L : List ℕ) (he : L = GNine.ps 3 41425) :
    ¬ (
      let Q := ∏ q ∈ (Finset.Ioo (82854/2) 82854).filter Nat.Prime, q
      let V := fun p : ℕ => if Nat.gcd Q (82854-p) = 1 then (0:ℤ) else 1
      let T := fun (a : ℤ) (R : List ℕ) (x y : ℤ) =>
        R.foldl (fun (u : ℤ × ℤ) p => ((a + V p)*u.1 - u.2, u.1)) (x,y)
      let E := fun R : List ℕ =>
        let u := T 0 R 1 0
        let v := T 0 R 0 1
        u.1^2 + u.2^2 + v.1^2 + v.2^2
      let a := E (L.take (L.length/2))
      let b := E (L.drop (L.length/2))
      a*b < ((82854:ℕ):ℤ) * |2 * E L - a*b|) := by
  exact GNine.denial L he


open GNine

theorem Conjectures.Cuts.Refute6bc18fecf73d103a98bb76ef : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let L := ((Finset.Icc 3 (n/2)).filter Nat.Prime).sort (· ≤ ·)
      let Q := ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q
      let V := fun p : ℕ => if Nat.gcd Q (n-p) = 1 then (0:ℤ) else 1
      let T := fun (a : ℤ) (R : List ℕ) (x y : ℤ) =>
        R.foldl (fun (u : ℤ × ℤ) p => ((a + V p)*u.1 - u.2, u.1)) (x,y)
      let E := fun R : List ℕ =>
        let u := T 0 R 1 0
        let v := T 0 R 0 1
        u.1^2 + u.2^2 + v.1^2 + v.2^2
      let a := E (L.take (L.length/2))
      let b := E (L.drop (L.length/2))
      a*b < (n:ℤ) * |2 * E L - a*b|) := by
  intro h
  exact bridgeGNine _ sorted_ps (h 82854 (by decide) ⟨41427, by decide⟩)
