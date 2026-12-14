import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeMicroLow
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeMicroHigh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools

section
namespace AP3361.PrimeMixer

open Finset PrimePowerAP.ClassProduct PrimePowerAP.Packing

private def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumNat f n) (f n)

private theorem sumNat_eq (f : ℕ → ℕ) (n : ℕ) :
    sumNat f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, sum_range_succ]; rfl

private def encode (w m : ℕ) (f : ℕ → ℕ) : ℕ :=
  sumNat (fun c => f c <<< (w*c)) m

private theorem encode_eq (w m : ℕ) (f : ℕ → ℕ) :
    encode w m f = word (2^w) m f := by
  simp only [encode, sumNat_eq, Nat.shiftLeft_eq, pow_mul, word]

private def digit (k w x c : ℕ) : ℕ := Nat.mod (x >>> (w*c)) (1 <<< k)

private def moment (n : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  sumNat (fun t => Nat.mul (f t) (Nat.pow t u)) n

private theorem moment_eq (n : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    moment n f u = weighted n f (fun t => t^u) := by
  rw [moment, sumNat_eq]; rfl

private theorem moment_le {u n k : ℕ} (hu : u < n) (f : ℕ → ℕ)
    (hf : ∀ t < n, f t ≤ 2^k) :
    moment n f u ≤ n * (2^k * n^n) := by
  rw [moment_eq, weighted]
  calc
    _ ≤ ∑ _t ∈ range n, 2^k * n^n := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      exact Nat.mul_le_mul (hf t ht')
        ((Nat.pow_le_pow_left ht'.le u).trans (Nat.pow_le_pow_right (by omega) hu.le))
    _ = _ := by simp

def check (m k w D : ℕ) (column bias : ℕ → ℕ) : Bool :=
  let n := 2*m-1
  decide (0 < D) &&
  decide (n * (2^k * n^n) + D < 2^w) &&
  (List.range n).all (fun t =>
    decide (bias t ≤ 2^k) && Nat.beq (encode w m (digit k w (column t))) (column t)) &&
  (List.range n).all (fun u =>
    Nat.beq (moment n column u)
      (encode w m (fun c => moment n bias u + if Nat.mod u m = c then D else 0)))

private theorem unpack {m k w D : ℕ} {column bias : ℕ → ℕ}
    (ok : check m k w D column bias = true) :
    0 < D ∧ ∀ c < m, ∀ u < 2*m-1,
      weighted (2*m-1) (fun t => digit k w (column t) c) (fun t => t^u) =
      weighted (2*m-1) bias (fun t => t^u) + if Nat.mod u m = c then D else 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.beq_eq] at ok
  obtain ⟨⟨⟨hD, hsize⟩, hcols⟩, hrows⟩ := ok
  refine ⟨hD, ?_⟩
  intro c hc u hu
  let n := 2*m-1
  let f := fun i => moment n (fun t => digit k w (column t) i) u
  let g := fun i => moment n bias u + if Nat.mod u m = i then D else 0
  have hf (i : ℕ) (_ : i < m) : f i < 2^w := by
    have h := moment_le (k := k) hu (fun t => digit k w (column t) i)
      (fun _ _ => by rw [digit, Nat.one_shiftLeft]; exact (Nat.mod_lt _ (Nat.two_pow_pos _)).le)
    exact h.trans_lt ((Nat.le_add_right _ D).trans_lt hsize)
  have hg (i : ℕ) (_ : i < m) : g i < 2^w := by
    have h := moment_le (k := k) hu bias (fun t ht => (hcols t ht).1)
    exact (Nat.add_le_add h (show (if Nat.mod u m = i then D else 0) ≤ D by
      split <;> omega)).trans_lt hsize
  have hp : word (2^w) m f = moment n column u := by
    unfold f
    simp only [word, moment_eq, weighted, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have h := (hcols t (mem_range.mp ht)).2
    rw [encode_eq, word] at h
    conv_rhs => rw [← h, sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  have hp' : word (2^w) m f = word (2^w) m g :=
    hp.trans ((hrows u hu).trans (encode_eq _ _ _))
  have he := congrArg (lane w c) hp'
  rw [lane_word w m f hf hc, lane_word w m g hg hc] at he
  simpa only [f, g, n, moment_eq] using he

def ofCheck (m k w D : ℕ) (column bias : ℕ → ℕ)
    (ok : check m k w D column bias = true) : Mixer m where
  n := 2*m-1
  denominator := D
  pos := (unpack ok).1
  bias := bias
  weight c t := digit k w (column t) c
  basis := (unpack ok).2

private def factorial : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.mul (n+1) (factorial n)

private def falling (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.mul (b-n) (falling b n)

def kBits (m : ℕ) := 7*(2*m-1)+4
def width (m : ℕ) := 2*kBits m+8
def den (m : ℕ) := factorial (2*m-2)
def bias (m _ : ℕ) := 1 <<< (kBits m-1)

/-- Evaluate the integer Lagrange basis at a power of two and fold exponents
    modulo m. The checker independently verifies every resulting coefficient. -/
def column (m t : ℕ) : ℕ :=
  let d := 2*m-2
  let b := 1 <<< width m
  let wrap := (1 <<< (width m*m))-1
  let coeff := den m / (factorial t * factorial (d-t))
  let unsigned := coeff * (falling b (d+1) / (b-t)) % wrap
  let common := bias m t * (wrap / (b-1))
  if (d-t) % 2 = 0 then (common + unsigned) % wrap
  else (common + wrap - unsigned) % wrap

def valid (m : ℕ) : Bool := check m (kBits m) (width m) (den m) (column m) (bias m)

def build (m : ℕ) (ok : valid m = true) : Mixer m :=
  ofCheck m (kBits m) (width m) (den m) (column m) (bias m) ok

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem primeChecks :
    ∀ p : Fin 48, 3 ≤ p.val → p.val.Prime → valid (p.val-1) = true := by decide +kernel

theorem validPrime (p : ℕ) (h3 : 3 ≤ p) (h47 : p ≤ 47) (hp : p.Prime) :
    valid (p-1) = true :=
  primeChecks ⟨p, by omega⟩ h3 hp

def forPrime (p : ℕ) (h3 : 3 ≤ p) (h47 : p ≤ 47) (hp : p.Prime) : Mixer (p-1) :=
  build (p-1) (validPrime p h3 h47 hp)

end AP3361.PrimeMixer
end

section
namespace AP3361.PrimeCyclic

open Finset Polynomial PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.ClassProduct PrimePowerAP.Packing PrimePowerAP.PackedPower

abbrev Allowed (q : ℕ) : Prop := 3 ≤ q ∧ q ≤ 51 ∧ q.Prime
abbrev size (q : ℕ) := q-1

def generator : ℕ → ℕ
  | 7 | 17 | 31 | 43 => 3
  | 23 | 47 => 5
  | 41 => 6
  | _ => 2

def res (q i : ℕ) := Nat.mod (generator q ^ i) q
def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)
def op (q i j : ℕ) := Nat.mod (i+j) (size q)
def subClass (q c i : ℕ) := Nat.mod (c+size q-i) (size q)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem tables : ∀ q : Fin 52, Allowed q.val →
    q.val ≤ 47 ∧
    (∀ a : Fin q.val, a.val.Coprime q.val →
      locate q.val a.val < size q.val ∧ res q.val (locate q.val a.val) = a.val) ∧
    (∀ i : Fin (size q.val), (res q.val i).Coprime q.val ∧ locate q.val (res q.val i) = i.val) ∧
    (∀ i j : Fin (size q.val),
       res q.val (op q.val i j) = Nat.mod (res q.val i * res q.val j) q.val) := by
  decide +kernel

theorem size_pos {q : ℕ} (hq : Allowed q) : 0 < size q := by
  have := hq.1
  unfold size
  omega

def mixer {q : ℕ} (hq : Allowed q) : Mixer (size q) :=
  PrimeMixer.forPrime q hq.1 (tables ⟨q, Nat.lt_succ_of_le hq.2.1⟩ hq).1 hq.2.2

theorem locate_spec {q a : ℕ} (hq : Allowed q) (ha : a < q) (hc : a.Coprime q) :
    locate q a < size q ∧ res q (locate q a) = a :=
  (tables ⟨q, Nat.lt_succ_of_le hq.2.1⟩ hq).2.1 ⟨a, ha⟩ hc

theorem res_spec {q i : ℕ} (hq : Allowed q) (hi : i < size q) :
    (res q i).Coprime q ∧ locate q (res q i) = i :=
  (tables ⟨q, Nat.lt_succ_of_le hq.2.1⟩ hq).2.2.1 ⟨i, hi⟩

theorem res_mul {q i j : ℕ} (hq : Allowed q) (hi : i < size q) (hj : j < size q) :
    res q (op q i j) = Nat.mod (res q i * res q j) q :=
  (tables ⟨q, Nat.lt_succ_of_le hq.2.1⟩ hq).2.2.2 ⟨i, hi⟩ ⟨j, hj⟩

private theorem unit_mod (n q : ℕ) : (Nat.mod n q).Coprime q ↔ n.Coprime q := by
  change Nat.gcd (n % q) q = 1 ↔ Nat.gcd n q = 1
  rw [← Nat.gcd_rec q n, Nat.gcd_comm q n]

theorem cls_spec {q n : ℕ} (hq : Allowed q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q :=
  locate_spec hq (Nat.mod_lt _ hq.2.2.pos) ((unit_mod n q).mpr hn)

theorem cls_mul {q a b : ℕ} (hq : Allowed q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a*b) = op q (cls q a) (cls q b) := by
  obtain ⟨la, ea⟩ := cls_spec hq ha
  obtain ⟨lb, eb⟩ := cls_spec hq hb
  have eqn : Nat.mod (a*b) q = res q (op q (cls q a) (cls q b)) := by
    rw [res_mul hq la lb, ea, eb]
    exact Nat.mul_mod a b q
  exact (congrArg (locate q) eqn).trans (res_spec hq (Nat.mod_lt _ (size_pos hq))).2

theorem cls_eq_iff {q n c : ℕ} (hq : Allowed q) (hc : c < size q) :
    n.Coprime q ∧ cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  rw [show Nat.mod (res q c) q = res q c from Nat.mod_eq_of_lt (Nat.mod_lt _ hq.2.2.pos)]
  constructor
  · rintro ⟨hu, rfl⟩
    exact (cls_spec hq hu).2.symm
  · intro h
    have tab := res_spec hq hc
    exact ⟨(unit_mod n q).mp (h.symm ▸ tab.1), (congrArg (locate q) h).trans tab.2⟩

private theorem op_iff {q i j c : ℕ} (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  let m := size q
  change i < m at hi
  change j < m at hj
  change c < m at hc
  change Nat.mod (i+j) m = c ↔ j = Nat.mod (c+m-i) m
  have fold (x : ℕ) (hx : x < m+m) :
      Nat.mod x m = if x < m then x else x-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have eqn : x = (x-m)+m := by omega
      exact (congrArg (fun a => Nat.mod a m) eqn).trans
        ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega)))
  rw [fold (i+j) (by omega), fold (c+m-i) (by omega)]
  split_ifs <;> omega

/-- Every factor of a product in a unit class must be a unit.  This filter
    also handles 43 and 47, which do not divide the wheel. -/
noncomputable def tuplePoly (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if (product t).Coprime q ∧ cls q (product t) = c
    then X ^ index bin t else 0

theorem poly_add {q : ℕ} (hq : Allowed q) (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ)
    (hc : c < size q) :
    tuplePoly q B bin (a+b) c =
      ∑ d ∈ range (size q), tuplePoly q B bin a d * tuplePoly q B bin b (subClass q c d) := by
  unfold tuplePoly
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a+b) => (if (product t).Coprime q ∧ cls q (product t) = c
       then X ^ index bin t else 0 : ℕ[X])), Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if (product (Fin.append u v)).Coprime q ∧ cls q (product (Fin.append u v)) = c
    then X ^ index bin (Fin.append u v) else 0) = _
  have prod_append : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have idx_append : index bin (Fin.append u v) = index bin u + index bin v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [prod_append, idx_append, pow_add]
  simp only [Nat.coprime_mul_iff_left]
  by_cases hu : (product u).Coprime q
  · by_cases hv : (product v).Coprime q
    · rw [cls_mul hq hu hv]
      have lu := (cls_spec hq hu).1
      have lv := (cls_spec hq hv).1
      rw [Finset.sum_eq_single_of_mem (cls q (product u)) (mem_range.mpr lu)]
      · rw [ite_eq_left (And.intro hu rfl)]
        by_cases e : op q (cls q (product u)) (cls q (product v)) = c
        · rw [ite_eq_left (And.intro (And.intro hu hv) e),
              ite_eq_left (And.intro hv ((op_iff lu lv hc).mp e))]
        · have no (P : Prop) {Q : Prop} (h : ¬Q) : ¬(P ∧ Q) := fun z => h z.2
          rw [ite_eq_right (no _ e), ite_eq_right (no _ (mt (op_iff lu lv hc).mpr e)), mul_zero]
      · intro d _ hd
        have no : ¬ ((product u).Coprime q ∧ cls q (product u) = d) := fun z => hd z.2.symm
        rw [ite_eq_right no, zero_mul]
    · simp [hv]
  · simp [hu]

theorem poly_coeff {q : ℕ} (hq : Allowed q) (B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ)
    (hc : c < size q) :
    (tuplePoly q B bin k c).coeff i = count q B bin k (res q c) i := by
  rw [count_tuples, tuplePoly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hiff := cls_eq_iff (n := product t) hq hc
  by_cases h : (product t).Coprime q ∧ cls q (product t) = c
  · rw [ite_eq_left h, coeff_X_pow]
    by_cases h2 : index bin t = i
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, hiff.mp h⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
  · rw [ite_eq_right h, coeff_zero, ite_eq_right (fun e => h (hiff.mpr e.2))]

theorem count_le_all (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i ≤ count 1 B bin k 0 i := by
  rw [count_tuples, count_tuples]
  apply sum_le_sum
  intro t _
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1, show Nat.mod (product t) 1 = Nat.mod 0 1 from Nat.mod_one _⟩]
  · exact Nat.zero_le _

def shift (bin : ℕ → ℕ) (base x : ℕ) := bin x - base

theorem index_shift {B k base : ℕ} {bin : ℕ → ℕ}
    (low : ∀ a : Atom B, base ≤ bin (value a)) (t : Tuple B k) :
    index bin t = k*base + index (shift bin base) t := by
  unfold index shift
  have eqn : ∑ i : Fin k, bin (value (t i)) =
      ∑ i : Fin k, (base + (bin (value (t i))-base)) :=
    sum_congr rfl fun i _ => (Nat.add_sub_cancel' (low (t i))).symm
  rw [eqn, sum_add_distrib]
  simp

theorem fine_coeff {q B k base c : ℕ} {bin : ℕ → ℕ} (hq : Allowed q)
    (low : ∀ a : Atom B, base ≤ bin (value a)) (hc : c < size q) (i : ℕ) :
    count q B bin k (res q c) (k*base+i) =
      (tuplePoly q B (shift bin base) k c).coeff i := by
  rw [poly_coeff hq _ _ _ _ _ hc, count_tuples, count_tuples]
  apply sum_congr rfl
  intro t _
  rw [index_shift low t]
  simp only [Nat.add_left_cancel_iff]

theorem fine_zero {q B k a i base : ℕ} {bin : ℕ → ℕ}
    (low : ∀ v : Atom B, base ≤ bin (value v)) (hi : i < k*base) :
    count q B bin k a i = 0 := by
  rw [count_tuples]
  apply sum_eq_zero
  intro t _
  rw [index_shift low t]
  exact ite_eq_right (by intro h; omega)

/-- Congruent evaluations suffice at each stage. Coefficient bounds are only
    needed when an individual packed lane is read. -/
def Represents (q B : ℕ) (bin : ℕ → ℕ) (k w n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ c < size q, f c ≡ (tuplePoly q B bin k c).eval (2^w) [MOD (2^w)^n]

theorem of_word {q B k w n : ℕ} {bin : ℕ → ℕ} {f : ℕ → ℕ}
    (hq : Allowed q) (h : ∀ c < size q, f c = word (2^w) n (count q B bin k (res q c))) :
    Represents q B bin k w n f := by
  intro c hc
  have eqn : (tuplePoly q B bin k c).coeff = count q B bin k (res q c) :=
    funext fun i => poly_coeff hq B bin k c i hc
  rw [h c hc, ← eqn]
  exact (eval_mod _ _ _).symm

theorem of_histogram {q B base len w n : ℕ} {bin : ℕ → ℕ} {f : ℕ → ℕ}
    (hq : Allowed q) (low : ∀ v : Atom B, base ≤ bin (value v))
    (high : ∀ v : Atom B, bin (value v) < base + len)
    (h : ∀ c < size q, f c =
      word (2^w) len (fun i => count q B bin 1 (res q c) (base+i))) :
    Represents q B (shift bin base) 1 w n f := by
  intro c hc
  let p := tuplePoly q B (shift bin base) 1 c
  have eqn : (fun i => count q B bin 1 (res q c) (base+i)) = p.coeff := by
    funext i
    simpa only [one_mul] using fine_coeff (k := 1) hq low hc i
  have vanish (j : ℕ) (hj : len ≤ j) : p.coeff j = 0 := by
    rw [← eqn]
    simp only [count_tuples]
    apply sum_eq_zero
    intro t _
    have hi : index bin t < base + len := by
      simpa only [index, Fin.sum_univ_one] using high (t 0)
    exact ite_eq_right (fun h => (by omega : index bin t ≠ base+j) h.1)
  have value_eq : p.eval (2^w) = word (2^w) len p.coeff := by
    by_cases hd : p.natDegree < len
    · exact eval_eq_sum_range' hd _
    · have hz : p.leadingCoeff = 0 := vanish _ (by omega)
      have hzero := leadingCoeff_eq_zero.mp hz
      rw [hzero]
      simp [word]
  rw [h c hc, eqn, ← value_eq]

def trimWord (w n x : ℕ) := x &&& ((1 <<< (w*n))-1)

private theorem trimWord_eq (w n x : ℕ) : trimWord w n x = Nat.mod x ((2^w)^n) := by
  rw [trimWord, PrimePowerAP.LaneTools.mask_mod, Nat.one_shiftLeft, pow_mul]

def mulRows {q : ℕ} (hq : Allowed q) (w n : ℕ) (f g : ℕ → ℕ) : List ℕ :=
  evaluated (mixer hq) (w*n) (fun c => trimWord w n (f c)) (fun c => trimWord w n (g c))

theorem mulRows_exact {q B a b w na nb n : ℕ} {bin : ℕ → ℕ} {f g : ℕ → ℕ}
    (hq : Allowed q) (hf : Represents q B bin a w na f) (hg : Represents q B bin b w nb g)
    (ha : n ≤ na) (hb : n ≤ nb) {c : ℕ} (hc : c < size q) :
    read (mulRows hq w n f g) c =
      Nat.mod ((tuplePoly q B bin (a+b) c).eval (2^w)) ((2^w)^n) := by
  rw [mulRows, evaluated_eq]
  have read_map {m : ℕ} (F : ℕ → ℕ) (h : c < m) :
      read ((List.range m).map F) c = F c := by
    simp [PrimePowerAP.ClassProduct.read, List.getElem?_eq_getElem, h]
  rw [read_map _ hc, pow_mul]
  have terms (i : ℕ) (hi : i ∈ range (size q)) :
      trimWord w n (f i) * trimWord w n (g (subClass q c i)) ≡
      (tuplePoly q B bin a i).eval (2^w) *
        (tuplePoly q B bin b (subClass q c i)).eval (2^w) [MOD (2^w)^n] := by
    rw [trimWord_eq, trimWord_eq]
    exact ((Nat.mod_modEq _ _).trans ((hf i (mem_range.mp hi)).of_dvd (pow_dvd_pow _ ha))).mul
      ((Nat.mod_modEq _ _).trans ((hg _ (Nat.mod_lt _ (size_pos hq))).of_dvd (pow_dvd_pow _ hb)))
  have eval := congrArg (fun p : ℕ[X] => p.eval (2^w)) (poly_add hq B bin a b c hc)
  simp only [eval_finsetSum, eval_mul] at eval
  rw [eval]
  exact Nat.ModEq.sum terms

theorem mulRows_represents {q B a b w na nb n : ℕ} {bin : ℕ → ℕ} {f g : ℕ → ℕ}
    (hq : Allowed q) (hf : Represents q B bin a w na f) (hg : Represents q B bin b w nb g)
    (ha : n ≤ na) (hb : n ≤ nb) :
    Represents q B bin (a+b) w n (read (mulRows hq w n f g)) := by
  intro c hc
  rw [mulRows_exact hq hf hg ha hb hc]
  exact Nat.mod_modEq _ _

theorem counts_word {q B a b w na nb n : ℕ} {bin : ℕ → ℕ} {f g : ℕ → ℕ}
    (hq : Allowed q) (hf : Represents q B bin a w na f) (hg : Represents q B bin b w nb g)
    (ha : n ≤ na) (hb : n ≤ nb) {c : ℕ} (hc : c < size q)
    (fit : ∀ i < n, count q B bin (a+b) (res q c) i < 2^w) :
    read (mulRows hq w n f g) c = word (2^w) n (count q B bin (a+b) (res q c)) := by
  have eqn : (tuplePoly q B bin (a+b) c).coeff = count q B bin (a+b) (res q c) :=
    funext fun i => poly_coeff hq B bin (a+b) c i hc
  rw [mulRows_exact hq hf hg ha hb hc, prefix_eq _ (Nat.two_pow_pos _) (by rw [eqn]; exact fit), eqn]

end AP3361.PrimeCyclic
end

section
/- The packed directed products give 256 exact bucket boundaries at once.
   This generalizes the prime-power mesh certificate to all five rates. -/
namespace AP3361.PrimeTiles

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.Edges AP3361.PrimeGeometry
open PrimePowerAP.TileEdges (rounded ceilProd ideal ideal_mono tight_product terminalAt
  roundOnes round_ones)
open PrimePowerAP.HistBank (capAt)
open private PrimePowerAP.TileEdges.rounded_eq PrimePowerAP.HistBank.capAt_eq
  PrimePowerAP.HistBank.by_le from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

set_option maxHeartbeats 0 in
private theorem micro_cap (q : ℕ) {i : ℕ} (hi : i < 256) :
    (atIndex (seed q) i).2 ≤ 2^161 := by
  have t : ∀ k : Fin 256, (atIndex (seed q) k).2 ≤ 2^161 := by
    unfold seed
    cases level q <;> decide +kernel
  exact t ⟨i,hi⟩

def passesPair (q : ℕ) (p : ℕ × ℕ) :=
  Nat.ble p.2 (2^205) && (rounded (lowMicro q) p.1 == rounded (highMicro q) p.2)

theorem tileAt {q j : ℕ}
    {p : ℕ × ℕ} (cp : Covers (rate q) j p) (ok : passesPair q p=true) :
    rounded (lowMicro q) p.1 = packed 384 256 (fun i => ideal (rate q) (j+i)) := by
  have ordp : p.1 ≤ p.2 := by exact_mod_cast cp.1.trans cp.2
  have ord {i : ℕ} : (atIndex (seed q) i).1 ≤ (atIndex (seed q) i).2 := by
    have c := atIndex_covers (seed_ok q) i
    exact_mod_cast c.1.trans c.2
  unfold passesPair at ok
  obtain ⟨cap,eqn⟩ := Bool.and_eq_true_iff.mp ok
  have up := Nat.ble_eq.mp cap
  have a := PrimePowerAP.TileEdges.rounded_eq (low_spec q) (ordp.trans up) (fun i hi => ord.trans (micro_cap q hi))
  have b := PrimePowerAP.TileEdges.rounded_eq (high_spec q) up (fun i hi => micro_cap q hi)
  have same := (a.symm.trans (beq_iff_eq.mp eqn)).trans b
  change rounded (lowMicro q) p.1 = _
  rw [a]
  apply pack_congr
  intro i hi
  have eqi := congrArg (lane 384 i) same
  have size {v z : ℕ} (hv : v≤2^205) (hz : z≤2^161) : ceilProd v z < 2^384 := by
    unfold ceilProd
    exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hv hz) _)).trans_lt (by decide)
  rw [lane_word _ _ _ (fun t ht => size (ordp.trans up) (ord.trans (micro_cap q ht))) hi,
    lane_word _ _ _ (fun t ht => size up (micro_cap q ht)) hi] at eqi
  exact tight_product cp (atIndex_covers (seed_ok q) i) eqi


def lastEdge (q j : ℕ) := up (quick q (j+256)).1
def boundaryWord (q j : ℕ) := rounded (lowMicro q) (quick q j).1 - roundOnes
def cuts (q j : ℕ) :=
  let w := boundaryWord q j
  bif Nat.ble (lastEdge q j) (bound+1) then w else packed 384 256 (fun i => capAt (lane 384 i w))

def passes (q j : ℕ) := passesPair q (quick q j) && exactEdge (quick q (j+256))

private theorem ideal_cap {q j : ℕ} (h : j ≤ capBin q+256) :
    ideal (rate q) j ≤ 2000000000 := by
  have cut : exactEdge (atIndex (seed q) (capBin q+256)) = true ∧
      up (atIndex (seed q) (capBin q+256)).1 ≤ 2000000000 := by
    unfold seed capBin
    cases level q <;> decide +kernel
  have hi := cut.2
  rw [terminalAt (atIndex_covers (seed_ok q) _) cut.1] at hi
  exact (ideal_mono _ h).trans hi

theorem terminal {q j : ℕ} (h : j ≤ capBin q) (ok : passes q j = true) :
    lastEdge q j = ideal (rate q) (j+256) := by
  have hc := (layout q).2.2.2.1
  have hp : Covers (rate q) (j+256) (quick q (j+256)) := by
    rw [quick_eq (by omega : j+256 < 2 ^ depth q)]
    exact atIndex_covers (seed_ok q) _
  exact terminalAt hp (Bool.and_eq_true_iff.mp ok).2

theorem cuts_eq {q j : ℕ} (h : j ≤ capBin q) (ok : passes q j = true) :
    cuts q j = packed 384 256 (fun i => e q (j+i)) := by
  have hc := (layout q).2.2.2.1
  have hp : Covers (rate q) j (quick q j) := by
    rw [quick_eq (by omega : j < 2 ^ depth q)]
    exact atIndex_covers (seed_ok q) _
  have tile := tileAt hp (Bool.and_eq_true_iff.mp ok).1
  have next := terminal h ok
  have rawcuts : boundaryWord q j = packed 384 256 (fun i => ideal (rate q) (j+i)-1) := by
    rw [boundaryWord,tile,round_ones,ones_eq _ _ (by decide : 0<384),pack_sub]
    exact fun i _ => Nat.ceil_pos.mpr (Real.exp_pos _)
  have fit : Fits 384 256 (fun i => ideal (rate q) (j+i)-1) := by
    intro i hi
    have cap := ideal_cap (q := q) (show j+i ≤ capBin q+256 by omega)
    change ideal (rate q) (j+i)-1 < 2^384
    exact (Nat.sub_le _ _).trans_lt (cap.trans_lt (by decide))
  rw [cuts,rawcuts,next,PrimePowerAP.HistBank.by_le]
  split_ifs with hc
  · apply pack_congr
    intro i hi
    have mon := ideal_mono (rate q) (show j+i ≤ j+256 by omega)
    unfold e; omega
  · apply pack_congr
    intro i hi
    rw [lane_word _ _ _ fit hi,PrimePowerAP.HistBank.capAt_eq]
    rfl

end AP3361.PrimeTiles
end

section
/- A tile crossing the cap has zero counts after the last live bin.
   Consequently a power-of-two block can extend beyond the mesh. -/
namespace AP3361.PrimeHist

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve
open PrimePowerAP.HistTile (fast fast_eq foldTree row)
open PrimePowerAP.HistBank (capAt column)
open AP3361.PrimeGeometry AP3361.PrimeTiles
open private PrimePowerAP.HistSieve.pow_wrap
  PrimePowerAP.HistBank.capAt_eq PrimePowerAP.HistBank.by_lt
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

/- Adapted from PrimePowerAP.HistSieve.fold_eq and PrimePowerAP.HistTile.folded.
   The odd survivors in a fixed residue class modulo 7 or 29 are spaced
   by at least twice the modulus, so the row still fits in byte lanes. -/
theorem foldWide {q n : ℕ} (hq : 0<q) (hn : n≤ 250 * PrimeGeometry.period q) (s : ℕ) :
    HistSieve.fold q s (bytes s n) = packed 8 q (countCell q s n) := by
  let r := fun i => Nat.mod (s+i+1) q
  let T := active s n
  have lift : bytes s n <<< (8*Nat.mod (s+1) q) = ∑ i ∈ T, 256^(i+Nat.mod (s+1) q) := by
    rw [bytes_eq,Nat.shiftLeft_eq,pow_mul]
    change (∑ i ∈ range n,live s i*256^i)*256^(Nat.mod (s+1) q) = _
    rw [sum_mul]
    unfold T active
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (s+i+1).Coprime LogShort.wheel <;> simp [live,h,pow_add]
  have per (i : ℕ) : Nat.mod (i+Nat.mod (s+1) q) q = r i := by
    unfold r
    rw [show s+i+1=i+(s+1) by omega]
    exact Nat.add_mod_mod i (s+1) q
  have h : (∑ i ∈ T, 256^(i+Nat.mod (s+1) q)) ≡ ∑ i ∈ T, 256^(r i) [MOD 256^q-1] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using PrimePowerAP.HistSieve.pow_wrap q (i+Nat.mod (s+1) q)
  have org : (∑ i ∈ T, 256^(r i)) = packed 8 q (countCell q s n) := by
    rw [← sum_fiberwise_of_maps_to' (t:=range q) (fun i (_ : i∈T) => mem_range.mpr (show r i < q from Nat.mod_lt (s+i+1) hq))
      (fun a => (256:ℕ)^a)]
    simp only [sum_const,smul_eq_mul]
    rfl
  let f := countCell q s n
  have fit : Fits 8 q (fun i => f i + if i=0 then 1 else 0) := by
    intro i _
    have bound := count_cap_period hq hn s i
    change countCell q s n i + _ < 256
    split <;> omega
  have top := word_bound (2^8) q _ (by decide) fit
  change packed 8 q (fun i => f i + if i=0 then 1 else 0) < 256^q at top
  rw [← pack_add 8 q f (fun i => if i=0 then 1 else 0)] at top
  have one : packed 8 q (fun i => if i=0 then 1 else 0) = 1 := by simp [packed,word,ite_mul,mem_range.mpr hq]
  rw [one] at top
  rw [HistSieve.fold,lift,Nat.one_shiftLeft,pow_mul]
  change Nat.mod _ (256^q-1) = _
  rw [org] at h
  exact (show Nat.mod _ (256^q-1) = Nat.mod (packed 8 q f) (256^q-1) from h).trans
    (small_mod (by omega))

theorem foldedWide {q : ℕ} (hq : 0<q) (d : ℕ) (a : ℕ→ℕ) (fit : Fits 384 (2^d) a)
    (mon : ∀ i j, i≤j → j≤2^d → a i≤a j) (width : ∀ i<2^d, a (i+1)-a i ≤ 250 * PrimeGeometry.period q) :
    foldTree q d (a 0) (packed 384 (2^d) a) (bytes (a 0) (a (2^d)-a 0)) =
      packed (8*q) (2^d) (row q a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero,foldTree,packed,word,sum_range_one,pow_zero,mul_one]
    exact foldWide hq (width 0 (by decide)) _
  | succ d ih =>
    let n := 2^d
    have np : 0<n := Nat.two_pow_pos d
    have dim : 2^(d+1)=n+n := by rw [pow_succ]; change n*2=n+n; omega
    let b := fun i => a (n+i)
    have fl : Fits 384 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 384 n b := fun i hi => fit (n+i) (by rw [dim]; omega)
    have ml : ∀ i j, i≤j → j≤n → a i≤a j := fun i j hij hj => mon i j hij (by rw [dim]; omega)
    have mr : ∀ i j, i≤j → j≤n → b i≤b j := fun i j hij hj => mon (n+i) (n+j) (by omega) (by rw [dim]; omega)
    have gl : ∀ i<n, a (i+1)-a i≤ 250 * PrimeGeometry.period q := fun i hi => width i (by rw [dim]; omega)
    have gr : ∀ i<n, b (i+1)-b i≤ 250 * PrimeGeometry.period q := by
      intro i hi; dsimp only [b]; rw [← Nat.add_assoc]; exact width (n+i) (by rw [dim]; omega)
    have lres := ih a fl ml gl
    have ures := ih b fr mr gr
    let l := a n-a 0
    let h := a (n+n)-a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n+n) (by omega) (by rw [dim])
    have len : a (n+n)-a 0=l+h := by dsimp [l,h]; omega
    have st : a 0+l=a n := by dsimp [l]; omega
    have es := split_word 384 n n a fl
    have ss := bytes_split (a 0) l h
    have one := first b fr np
    have at0 : b 0=a n := by simp [b]
    have atN : b n=a (n+n) := rfl
    rw [at0,atN] at ures
    rw [st] at ss
    simp only [foldTree,Nat.one_shiftLeft (n:=d),dim]
    rw [es.1,es.2,one,at0,len,ss.1,ss.2,lres,ures]
    have shifted : row q b = fun i => row q a (n+i) := by funext i; simp only [row,b,Nat.add_assoc]
    rw [shifted,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^(8*q))^n)]
    exact (Packing.split (2^(8*q)) n n _).symm

def valid (q t : ℕ) :=
  let j := startBinAt q t
  bif Nat.blt (capBin q) j then true else passes q j

def raw (q t : ℕ) : ℕ :=
  let j := startBinAt q t
  bif Nat.blt (capBin q) j then 0 else
    let w := cuts q j
    let s := w &&& ((1 <<< 384)-1)
    let u := capAt (lastEdge q j-1)
    fast q 8 s w (bytes s (u-s))

noncomputable def rowSpec (q j : ℕ) := packed 8 q (fun a => hist q a j)

theorem raw_eq {q t : ℕ} (hm : 3 ≤ q) (ok : valid q t=true) :
    raw q t = packed (8*q) 256 (fun i => rowSpec q (startBinAt q t+i)) := by
  let j := startBinAt q t
  have qp : 0<q := by omega
  by_cases dead : capBin q<j
  · have z (i : ℕ) : rowSpec q (j+i)=0 := by
      unfold rowSpec packed word
      apply sum_eq_zero
      intro a ha
      change hist q a (j+i)*(2^8)^a = 0
      rw [past_cap (q := q) (j := j+i) (by omega),zero_mul]
    unfold raw
    rw [PrimePowerAP.HistBank.by_lt]
    change (if capBin q<j then 0 else _) = _
    rw [ite_eq_left dead]
    change 0 = packed (8*q) 256 (fun i => rowSpec q (j+i))
    simp only [z,packed,word,zero_mul,sum_const_zero]
  · unfold valid at ok
    rw [PrimePowerAP.HistBank.by_lt] at ok
    change (if capBin q<j then true else passes q j) = true at ok
    rw [ite_eq_right dead] at ok
    have data := cuts_eq (by omega : j≤capBin q) ok
    have last := terminal (by omega : j≤capBin q) ok
    let v := fun i => e q (j+i)
    have small : Fits 384 (2^8) v := fun i _ => (min_le_left _ _ : e q (j+i)≤bound).trans_lt (by decide)
    have f := foldedWide qp 8 v small (fun i k hk _ => e_mono q (Nat.add_le_add_left hk j))
      (fun i _ => by dsimp [v]; rw [← Nat.add_assoc]; exact gap hm (j+i))
    have fst : (cuts q j &&& ((1 <<< 384)-1)) = v 0 := by
      rw [mask_mod,data]
      exact first _ small (by decide : 0<2^8)
    have dv : cuts q j=packed 384 (2^8) v := data
    have ev : min bound (lastEdge q j-1)=v (2^8) := by rw [last]; rfl
    unfold raw
    rw [PrimePowerAP.HistBank.by_lt,PrimePowerAP.HistBank.capAt_eq]
    change (if capBin q<j then 0 else fast q 8 (cuts q j &&& ((1 <<< 384)-1)) (cuts q j)
      (bytes (cuts q j &&& ((1 <<< 384)-1)) (min bound (lastEdge q j-1)-(cuts q j &&& ((1 <<< 384)-1))))) = _
    rw [ite_eq_right dead,fast_eq,fst,dv,ev,f]
    apply pack_congr
    intro i _
    unfold HistTile.row rowSpec
    apply pack_congr
    intro a ha
    have left : baseBin q ≤ j+i := by dsimp [j,startBinAt]; omega
    rw [hist_eq ha left]
    dsimp [v,j]; rw [Nat.add_assoc]

def bank (q : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0,t => (valid q t,raw q t)
  | d+1,t =>
    let n := 1 <<< d
    let l := bank q d t
    let u := bank q d (t+n)
    (l.1 && u.1, l.2 + (u.2 <<< ((8*q)*(256*n))))

theorem bank_eq {q : ℕ} (hm : 3 ≤ q) (d t : ℕ) (ok : (bank q d t).1=true) :
    (bank q d t).2 = packed (8*q) (256*2^d) (fun i => rowSpec q (startBinAt q t+i)) := by
  induction d generalizing t with
  | zero => simpa only [bank,pow_zero,mul_one] using raw_eq hm ok
  | succ d ih =>
    let n := 2^d
    change ((bank q d t).1 && (bank q d (t+(1 <<< d))).1) = true at ok
    rw [Nat.one_shiftLeft,Bool.and_eq_true_iff] at ok
    have l := ih t ok.1
    have u := ih (t+n) ok.2
    have dim : 256*2^(d+1) = 256*n + 256*n := by dsimp [n]; ring
    have offset (i : ℕ) : startBinAt q (t+n)+i = startBinAt q t+(256*n+i) := by unfold startBinAt; ring
    rw [bank,Nat.one_shiftLeft,l,u,dim,Nat.shiftLeft_eq,pow_mul]
    simp only [offset]
    rw [Nat.mul_comm _ ((2^(8*q))^(256*n))]
    exact (Packing.split (2^(8*q)) (256*n) (256*n) _).symm

theorem column_eq {q d t w a : ℕ} (h3 : 3 ≤ q) (ha : a < q) (hw : 8 ≤ w)
    (cap : w ≤ 8*q) (ok : (bank q d t).1 = true) :
    column q (8+d) w a (bank q d t).2 =
      packed w (256*2^d) (fun i => hist q a (startBinAt q t+i)) := by
  have len : 256*2^d = 2^(8+d) := by rw [pow_add, show (2:ℕ)^8 = 256 by decide]
  rw [bank_eq h3 _ _ ok,len]
  apply HistBank.column_eq (fun i b => hist q b (startBinAt q t+i)) (by omega) ha hw cap
  intro i _ b hb
  exact (hist_le h3 hb _).trans_lt (by decide)

end AP3361.PrimeHist
end

section
namespace AP3361.PrimeHist

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing AP3361.PrimeGeometry
open PrimePowerAP.LaneTools

structure Block (q d t : ℕ) where
  data : ℕ → ℕ → ℕ
  correct : ∀ w, 8 ≤ w → w ≤ 8*q → ∀ a < q, data w a =
    packed w (256*2^d) (fun i => hist q a (startBinAt q t+i))

theorem uncompressed {q d t a : ℕ} (h3 : 3 ≤ q) (ha : a < q)
    (ok : (bank q d t).1 = true) :
    slice (8*q) (256*2^d) (8*a) 8 (bank q d t).2 =
      packed (8*q) (256*2^d) (fun i => hist q a (startBinAt q t+i)) := by
  let row := fun i b => hist q b (startBinAt q t+i)
  have fit (i : ℕ) : Fits 8 q (row i) :=
    fun b hb => (hist_le h3 hb _).trans_lt (by decide)
  have whole : Fits (8*q) (256*2^d) (fun i => packed 8 q (row i)) :=
    fun i _ => packed_lt 8 q _ (fit i)
  rw [bank_eq h3 _ _ ok]
  unfold rowSpec
  rw [slice_eq (by omega) _ _ _ whole (by omega)]
  apply pack_congr
  intro i _
  exact lane_word 8 q _ (fit i) ha

noncomputable def leaf {q d t : ℕ} (h3 : 3 ≤ q)
    (v : {x : ℕ // x = Nat.mul (bank q d t).2 1}) (ok : (bank q d t).1 = true) :
    Block q d t where
  data w a := if w = 8*q then slice (8*q) (256*2^d) (8*a) 8 v.val
    else HistBank.column q (8+d) w a v.val
  correct w hw hq a ha := by
    have value : v.val = (bank q d t).2 := v.property.trans (Nat.mul_one _)
    rw [value]
    split
    · subst w
      exact uncompressed h3 ha ok
    · exact column_eq h3 ha hw hq ok

def join {q d t : ℕ} (l : Block q d t) (r : Block q d (t+2^d)) : Block q (d+1) t where
  data w a := l.data w a + (r.data w a <<< (w*(256*2^d)))
  correct w hw hq a ha := by
    rw [l.correct w hw hq a ha, r.correct w hw hq a ha]
    have len : 256*2^(d+1) = 256*2^d + 256*2^d := by ring
    have idx (i : ℕ) : startBinAt q (t+2^d)+i = startBinAt q t+(256*2^d+i) := by
      unfold startBinAt
      ring
    simp only [idx, len, Nat.shiftLeft_eq]
    rw [pow_mul 2 w (256*2^d), Nat.mul_comm _ ((2^w)^(256*2^d))]
    exact (Packing.split (2^w) (256*2^d) (256*2^d) _).symm

noncomputable def empty {q d t : ℕ} (late : capBin q < startBinAt q t) : Block q d t where
  data _ _ := 0
  correct w _ _ a _ := by
    symm
    apply Finset.sum_eq_zero
    intro i _
    change hist q a (startBinAt q t+i)*(2^w)^i = 0
    rw [past_cap (q := q) (j := startBinAt q t+i) (by omega), zero_mul]

end AP3361.PrimeHist
end

section
namespace AP3361.PrimeLayers

open PrimePowerAP.BinTransfer PrimePowerAP.ClassProduct
open PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open AP3361.PrimeGeometry AP3361.PrimeCyclic

def width (q : ℕ) := if q < 17 then 24 else if q < 29 then 25 else 26

def span (q k : ℕ) := nodeBin q (cellCount q) + 1 - k * baseBin q

theorem width_bounds {q : ℕ} (h : 3 ≤ q) : 8 ≤ width q ∧ width q ≤ 8 * q := by
  unfold width
  split_ifs <;> omega

theorem span_mono {a b : ℕ} (q : ℕ) (h : a ≤ b) : span q b ≤ span q a :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_right (baseBin q) h) _

/-- A column may start or end at any tile boundary. The columns here include
    the zero residue, since the scalar estimate uses every atom. -/
structure Segment (q w t n : ℕ) where
  data : ℕ → ℕ
  correct : ∀ a < q, data a =
    packed w (256*n) (fun i => hist q a (startBinAt q t+i))

def Segment.ofBlock {q d t w : ℕ} (b : PrimeHist.Block q d t)
    (hw : 8 ≤ w) (cap : w ≤ 8*q) : Segment q w t (2^d) :=
  ⟨b.data w, b.correct w hw cap⟩

def Segment.join {q w t l r : ℕ} (lo : Segment q w t l) (hi : Segment q w (t+l) r) :
    Segment q w t (l+r) where
  data a := lo.data a + (hi.data a <<< (w*(256*l)))
  correct := by
    intro a ha
    have off (i : ℕ) : startBinAt q (t+l)+i = startBinAt q t+(256*l+i) := by
      unfold startBinAt
      ring
    rw [lo.correct a ha, hi.correct a ha, Nat.shiftLeft_eq, pow_mul,
      Nat.mul_comm _ ((2^w)^(256*l)), Nat.mul_add 256 l r]
    simp only [off]
    exact (PrimePowerAP.Packing.split (2^w) (256*l) (256*r) _).symm

def Segment.cache {q w t n : ℕ} (p : Segment q w t n) (f : ℕ → ℕ)
    (check : ∀ a < q, f a = p.data a) : Segment q w t n :=
  ⟨f, fun a ha => (check a ha).trans (p.correct a ha)⟩

def ScalarFit (q k : ℕ) : Prop :=
  ∀ i < span q k, count 1 bound (logBin (rate q)) k 0 (k*baseBin q+i) < 2^width q

noncomputable def lanes (q k c i : ℕ) : ℕ :=
  count q bound (logBin (rate q)) k (res q c) (k*baseBin q+i)

theorem lanes_fit {q k : ℕ} (h : ScalarFit q k) (c : ℕ) :
    Fits (width q) (span q k) (lanes q k c) :=
  fun i hi => lt_of_le_of_lt (count_le_all q _ _ _ _ _) (h i hi)

noncomputable def code (q k c : ℕ) : ℕ :=
  (tuplePoly q bound (shift (logBin (rate q)) (baseBin q)) k c).eval (2^width q)

/-- The canonical low part is stored; evaluating the polynomial modulo this
    power is valid even before its individual coefficients have been bounded. -/
structure Layer (q k : ℕ) where
  data : ℕ → ℕ
  correct : ∀ c < size q, data c = Nat.mod (code q k c) ((2^width q)^span q k)

theorem Layer.represents {q k : ℕ} (x : Layer q k) :
    Represents q bound (shift (logBin (rate q)) (baseBin q)) k (width q) (span q k) x.data := by
  intro c hc
  rw [x.correct c hc]
  exact Nat.mod_modEq _ _

theorem Layer.word_eq {q k c : ℕ} (x : Layer q k) (hq : Allowed q)
    (hc : c < size q) (fit : ScalarFit q k) :
    x.data c = packed (width q) (span q k) (lanes q k c) := by
  have coeff : (tuplePoly q bound (shift (logBin (rate q)) (baseBin q)) k c).coeff =
      lanes q k c := funext fun i =>
    (fine_coeff hq (fun v => (atom_bounds q v).1) hc i).symm
  rw [x.correct c hc, code, PrimePowerAP.PackedPower.prefix_eq _ (Nat.two_pow_pos _)
    (by rw [coeff]; exact lanes_fit fit c), coeff]

theorem Layer.word_residue {q k a : ℕ} (x : Layer q k) (hq : Allowed q)
    (ha : a < q) (hu : a.Coprime q) (fit : ScalarFit q k) :
    x.data (locate q a) = packed (width q) (span q k)
      (fun i => count q bound (logBin (rate q)) k a (k*baseBin q+i)) := by
  obtain ⟨hc, hr⟩ := locate_spec hq ha hu
  rw [x.word_eq hq hc fit]
  unfold lanes
  rw [hr]

theorem Layer.cut_eq {q k c s n : ℕ} (x : Layer q k) (hq : Allowed q)
    (hc : c < size q) (fit : ScalarFit q k) (hi : s+n ≤ span q k) :
    cut (width q) n s (x.data c) =
      packed (width q) n (fun i => lanes q k c (s+i)) := by
  rw [x.word_eq hq hc fit]
  exact PrimePowerAP.LaneTools.cut_eq _ (lanes_fit fit c) hi

def Layer.cache {q k : ℕ} (x : Layer q k) (f : ℕ → ℕ)
    (check : ∀ c < size q, f c = x.data c) : Layer q k :=
  ⟨f, fun c hc => (check c hc).trans (x.correct c hc)⟩

theorem tile_span (q : ℕ) : 256*tileCount q ≤ span q 1 := by
  unfold tileCount span nodeBin capBin baseBin startBin cellCount
  cases level q <;> decide

theorem Segment.trim_eq {q w n : ℕ} (p : Segment q w 0 n)
    (enough : tileCount q ≤ n) {a : ℕ} (ha : a < q) :
    p.data a = packed w (256*tileCount q) (fun i => hist q a (baseBin q+i)) := by
  rw [p.correct a ha]
  simp only [startBinAt, Nat.mul_zero, Nat.add_zero]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.mul_le_mul_left 256 enough))
  intro i _ hi
  have cap := (layout q).2.2.2.2.2.2.2.2
  unfold startBinAt at cap
  simp only [Finset.mem_range] at hi
  change hist q a (baseBin q+i) * (2^w)^i = 0
  rw [past_cap (q := q) (j := baseBin q+i) (by omega), zero_mul]

def Segment.toLayer {q n : ℕ} (p : Segment q (width q) 0 n) (hq : Allowed q)
    (enough : tileCount q ≤ n) : Layer q 1 where
  data c := p.data (res q c)
  correct := by
    intro c hc
    have high (v : PrimePowerAP.AtomTuples.Atom bound) :
        logBin (rate q) (PrimePowerAP.AtomTuples.value v) < baseBin q + 256*n := by
      have h := (layout q).2.2.2.2.2.2.2.2
      unfold startBinAt at h
      have := (atom_bounds q v).2
      omega
    have ca (j : ℕ) : res q j < q := Nat.mod_lt _ hq.2.2.pos
    have eqn (j : ℕ) (_ : j < size q) : p.data (res q j) =
        word (2^width q) (256*n) (fun i => count q bound (logBin (rate q)) 1
          (res q j) (baseBin q+i)) := by
      simpa only [startBinAt, Nat.mul_zero, Nat.add_zero, hist] using p.correct _ (ca j)
    have cong := of_histogram (n := span q 1) (f := fun j => p.data (res q j)) hq
      (fun v => (atom_bounds q v).1) high eqn c hc
    have small : p.data (res q c) < (2^width q)^(256*tileCount q) := by
      rw [p.trim_eq enough (ca c)]
      apply word_bound _ _ _ (Nat.two_pow_pos _)
      exact fun i _ => (hist_le hq.1 (ca c) _).trans_lt
        (lt_of_lt_of_le (by decide : 250 < 2^8)
          (Nat.pow_le_pow_right (by decide) (width_bounds hq.1).1))
    exact (Nat.mod_eq_of_lt (small.trans_le
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (tile_span q)))).symm.trans cong

def input {q d : ℕ} (hq : Allowed q) (b : PrimeHist.Block q d 0)
    (enough : tileCount q ≤ 2^d) : Layer q 1 :=
  (Segment.ofBlock b (width_bounds hq.1).1 (width_bounds hq.1).2).toLayer hq enough

def Layer.mul {q a b : ℕ} (x : Layer q a) (y : Layer q b) (hq : Allowed q) : Layer q (a+b) where
  data := read (mulRows hq (width q) (span q (a+b)) x.data y.data)
  correct := fun _ hc => mulRows_exact hq x.represents y.represents
    (span_mono q (Nat.le_add_right a b)) (span_mono q (Nat.le_add_left b a)) hc

end AP3361.PrimeLayers
end

section
/- The scalar product is stored in 56-bit slots. Each limb holds 2^23 slots.
   The product of two limbs and the carry from earlier columns remain small
   enough for kernel reduction. -/
namespace AP3361.ScalarChunks

open Finset PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

abbrev size : ℕ := 8388608
abbrev bits : ℕ := 56 * size
variable (w : ℕ)

def diagonal (f g : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range (k+1), f i * g (k-i)

def acc (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => r 0
  | k+1 => r (k+1) + (acc r k >>> w)

def carry (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => acc w r k >>> w

def digit (r : ℕ → ℕ) (i : ℕ) := acc w r i &&& ((1 <<< w)-1)
def product (f g : ℕ → ℕ) := digit w (diagonal f g)

theorem digit_lt (r : ℕ → ℕ) (i : ℕ) : digit w r i < (2^w) := by
  rw [digit,mask_mod,Nat.one_shiftLeft]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem balance (r : ℕ → ℕ) (n : ℕ) :
    word (2^w) n (digit w r) + (2^w)^n * carry w r n = word (2^w) n r := by
  induction n with
  | zero => simp [word,carry]
  | succ n ih =>
    have step : digit w r n + (2^w) * carry w r (n+1) = r n + carry w r n := by
      rw [digit,carry,mask_mod,Nat.one_shiftLeft,Nat.shiftRight_eq_div_pow]
      trans acc w r n
      · exact Nat.mod_add_div _ _
      cases n <;> simp only [acc,carry,Nat.add_zero]
    simp only [word,sum_range_succ,pow_succ] at ih ⊢
    rw [← ih]
    linear_combination (norm := ring) (2^w)^n * step

theorem diagonal_mod (f g : ℕ → ℕ) (n : ℕ) :
    word (2^w) n (diagonal f g) ≡ word (2^w) n f * word (2^w) n g [MOD (2^w)^n] := by
  rw [word_mul_eq_conv, PrimePowerAP.Packing.split]
  symm
  refine Nat.ModEq.trans (Nat.add_mul_mod_self_left _ _ _) ?_
  · apply congrArg (fun v => Nat.mod v ((2^w)^n))
    apply pack_congr
    intro k hk
    rw [diagonal, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i < n then f i else 0) * (if j < n then g j else 0)) k]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [ite_eq_left (show i < n by omega), ite_eq_left (show k-i < n by omega)]

theorem product_mod (f g : ℕ → ℕ) (n : ℕ) :
    word (2^w) n (product w f g) ≡ word (2^w) n f * word (2^w) n g [MOD (2^w)^n] := by
  refine Nat.ModEq.trans ?_ (diagonal_mod w f g n)
  rw [← balance w (diagonal f g) n]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

end AP3361.ScalarChunks
end

section
namespace AP3361.PrimePages

open Finset Polynomial PrimePowerAP.LaneTools PrimePowerAP.WordOps
open AP3361.PrimeGeometry AP3361.PrimeCyclic AP3361.PrimeLayers

/- On the finest mesh the second-order product spans three radix digits.
   The middle and high coefficients include all carries from lower ones. -/
structure Triple where
  lo : ℕ
  mid : ℕ
  hi : ℕ

def Triple.value (x : Triple) (b : ℕ) := x.lo + b*(x.mid + b*x.hi)

def Triple.plus (x y : Triple) : Triple :=
  ⟨x.lo + y.lo, x.mid + y.mid, x.hi + y.hi⟩

def Triple.times (x y : Triple) : Triple :=
  ⟨x.lo*y.lo, x.lo*y.mid + x.mid*y.lo, x.lo*y.hi + x.mid*y.mid + x.hi*y.lo⟩

theorem Triple.plus_value (x y : Triple) (b : ℕ) :
    (x.plus y).value b = x.value b + y.value b := by
  unfold plus value
  dsimp
  ring

theorem Triple.times_value (x y : Triple) (b : ℕ) :
    (x.times y).value b ≡ x.value b * y.value b [MOD b^3] := by
  have eqn : x.value b * y.value b =
      (x.times y).value b + b^3 * (x.mid*y.hi + x.hi*y.mid + b*x.hi*y.hi) := by
    unfold times value
    dsimp
    ring
  rw [eqn]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

def Triple.normal (x : Triple) (bits : ℕ) : Triple :=
  let mask := (1 <<< bits)-1
  let m := (x.lo >>> bits) + x.mid
  ⟨x.lo &&& mask, m &&& mask, ((m >>> bits) + x.hi) &&& mask⟩

def Triple.digit (x : Triple) (j : ℕ) :=
  if j = 0 then x.lo else if j = 1 then x.mid else x.hi

theorem Triple.normal_digit (x : Triple) {j : ℕ} (hj : j < 3) (bits : ℕ) :
    (x.normal bits).digit j = x.value (2^bits) / (2^bits)^j % (2^bits) := by
  interval_cases j <;>
    simp only [normal, digit, value, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft,
      pow_zero, pow_one, pow_two, Nat.div_one, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos bits), Nat.add_mul_mod_self_left, ← Nat.add_assoc]
  all_goals simp

theorem Triple.normal_value (x : Triple) (bits : ℕ) :
    (x.normal bits).value (2^bits) = x.value (2^bits) % ((2^bits)^3) := by
  rw [show (2^bits)^3 = 2^bits*(2^bits*2^bits) by ring, Nat.mod_mul,
    Nat.mod_mul (a := 2^bits) (b := 2^bits)]
  change (x.normal bits).digit 0 + 2^bits *
    ((x.normal bits).digit 1 + 2^bits * (x.normal bits).digit 2) = _
  rw [normal_digit x (by decide : 0 < 3), normal_digit x (by decide : 1 < 3),
    normal_digit x (by decide : 2 < 3), pow_zero, pow_one, pow_two, Nat.div_one,
    Nat.div_div_eq_div_mul]

def accumulate (f : ℕ → Triple) : ℕ → Triple
  | 0 => ⟨0,0,0⟩
  | k+1 => (accumulate f k).plus (f k)

theorem accumulate_value (f : ℕ → Triple) (k b : ℕ) :
    (accumulate f k).value b = ∑ i ∈ range k, (f i).value b := by
  induction k with
  | zero => simp [accumulate, Triple.value]
  | succ k ih => rw [accumulate, Triple.plus_value, ih, sum_range_succ]

def page : ℕ := 16777216
def bits (q : ℕ) := width q * page
def keep (q k : ℕ) := min (span q k) (page*3)

theorem keep_mono {a b : ℕ} (q : ℕ) (h : a ≤ b) : keep q b ≤ keep q a :=
  min_le_min_right _ (span_mono q h)

theorem keep_eq {k : ℕ} (q : ℕ) (hk : 2 ≤ k) : keep q k = span q k := by
  have h : span q 2 ≤ page*3 := by
    unfold page span nodeBin baseBin startBin cellCount
    cases level q <;> decide
  exact min_eq_left ((span_mono q hk).trans h)

theorem radix_cube (q : ℕ) : (2^bits q)^3 = (2^width q)^(page*3) := by
  rw [bits, pow_mul 2, pow_mul (2^width q)]

structure Paged (q k : ℕ) where
  data : ℕ → Triple
  correct : ∀ c < size q, (data c).value (2^bits q) ≡ code q k c [MOD (2^width q)^keep q k]

def Paged.ofLayer {q k : ℕ} (x : Layer q k) : Paged q k where
  data c := ⟨x.data c, 0, 0⟩
  correct := by
    intro c hc
    simp only [Triple.value, mul_zero, add_zero]
    exact (x.represents c hc).of_dvd (pow_dvd_pow _ (min_le_left _ _))

def Paged.parts {q k : ℕ} (x : Paged q k) (c : ℕ) := (x.data c).normal (bits q)

theorem Paged.parts_correct {q k : ℕ} (x : Paged q k) {c : ℕ} (hc : c < size q) :
    (x.parts c).value (2^bits q) ≡ code q k c [MOD (2^width q)^keep q k] := by
  rw [parts, Triple.normal_value, radix_cube]
  exact ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ (min_le_right _ _))).trans (x.correct c hc)

def Paged.cache {q k : ℕ} (x : Paged q k) (f : ℕ → Triple)
    (verified : ∀ c < size q, f c = x.parts c) : Paged q k :=
  ⟨f, fun c hc => by rw [verified c hc]; exact x.parts_correct hc⟩

def Paged.mul {q a b : ℕ} (x : Paged q a) (y : Paged q b) (hq : Allowed q) :
    Paged q (a+b) where
  data c := accumulate (fun i => (x.parts i).times (y.parts (subClass q c i))) (size q)
  correct := by
    intro c hc
    rw [accumulate_value]
    have eval := congrArg (fun p : ℕ[X] => p.eval (2^width q))
      (poly_add hq bound (shift (PrimePowerAP.BinTransfer.logBin (rate q)) (baseBin q)) a b c hc)
    simp only [eval_finsetSum, eval_mul] at eval
    rw [PrimeLayers.code, eval]
    apply Nat.ModEq.sum
    intro i hi
    have t := Triple.times_value (x.parts i) (y.parts (subClass q c i)) (2^bits q)
    rw [radix_cube] at t
    refine (t.of_dvd (pow_dvd_pow _ (min_le_right _ _))).trans ?_
    exact ((x.parts_correct (mem_range.mp hi)).of_dvd
      (pow_dvd_pow _ (keep_mono q (Nat.le_add_right a b)))).mul
      ((y.parts_correct (Nat.mod_lt _ (size_pos hq))).of_dvd
        (pow_dvd_pow _ (keep_mono q (Nat.le_add_left b a))))

def Paged.takePage {q k : ℕ} (x : Paged q k) (c j n : ℕ) :=
  if n = 0 then 0 else trimWord (width q) n ((x.parts c).digit j)

private theorem trim_mod (w n x : ℕ) :
    trimWord w n x = x % ((2^w)^n) := by
  rw [trimWord, mask_mod, Nat.one_shiftLeft, pow_mul]
  rfl

theorem Paged.page_value {q k c j n : ℕ} (x : Paged q k) (hj : j < 3) (hn : n ≤ page) :
    x.takePage c j n = (x.data c).value (2^bits q) / (2^width q)^(page*j) % ((2^width q)^n) := by
  by_cases zero : n = 0
  · rw [takePage, ite_eq_left zero, zero, pow_zero, Nat.mod_one]
  rw [takePage, ite_eq_right zero, parts, Triple.normal_digit _ hj, trim_mod,
    show 2^bits q = (2^width q)^page by rw [bits, pow_mul],
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hn), pow_mul (2^width q) page j]

theorem Paged.page_eq {q k c j n : ℕ} (x : Paged q k) (hq : Allowed q)
    (hc : c < size q) (fit : ScalarFit q k) (hj : j < 3) (hn : n ≤ page)
    (hs : page*j+n ≤ span q k) :
    x.takePage c j n = packed (width q) n (fun i => lanes q k c (page*j+i)) := by
  have enough : page*j+n ≤ keep q k := by
    apply le_min hs
    have h := Nat.mul_le_mul_left page (show j ≤ 2 by omega)
    omega
  have hcoeff : (tuplePoly q bound
      (shift (PrimePowerAP.BinTransfer.logBin (rate q)) (baseBin q)) k c).coeff = lanes q k c :=
    funext fun i => (fine_coeff hq (fun v => (atom_bounds q v).1) hc i).symm
  have hcode : PrimeLayers.code q k c % ((2^width q)^span q k) =
      packed (width q) (span q k) (lanes q k c) := by
    change Nat.mod (PrimeLayers.code q k c) ((2^width q)^span q k) = _
    rw [PrimeLayers.code, PrimePowerAP.PackedPower.prefix_eq _ (Nat.two_pow_pos _)
      (by rw [hcoeff]; exact lanes_fit fit c), hcoeff]
  have common := ((x.correct c hc).of_dvd (pow_dvd_pow _ enough)).trans
    (((Nat.mod_modEq _ _).symm).of_dvd (pow_dvd_pow _ hs))
  rw [x.page_value hj hn, ← Nat.mod_mul_right_div_self, ← pow_add]
  change _ % _ / _ = _
  rw [show (x.data c).value (2^bits q) % ((2^width q)^(page*j+n)) =
    PrimeLayers.code q k c % ((2^width q)^span q k) % ((2^width q)^(page*j+n)) from common, hcode,
    pow_add, Nat.mod_mul_right_div_self]
  have cut := PrimePowerAP.LaneTools.cut_eq _ (lanes_fit fit c) hs
  rw [PrimePowerAP.LaneTools.cut, mask_mod, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
      pow_mul 2 (width q) (page*j), pow_mul 2 (width q) n] at cut
  exact cut

end AP3361.PrimePages
end

section
namespace AP3361.PrimeSpectra

open PrimePowerAP.ClassProduct AP3361.PrimeCyclic AP3361.PrimeLayers

/-- One product at a single interpolation node. A generated certificate can
    close each of these equations independently and store its result once. -/
def point {q a b : ℕ} (x : Layer q a) (y : Layer q b) (t : ℕ) : ℕ :=
  let n := span q (a+b)
  Nat.mul (horner t (fun i => trimWord (width q) n (x.data i)) (size q) 0)
    (horner t (fun i => trimWord (width q) n (y.data i)) (size q) 0)

structure Samples {q a b : ℕ} (hq : Allowed q) (x : Layer q a) (y : Layer q b) where
  data : ℕ → ℕ
  correct : ∀ t < (mixer hq).n, data t = point x y t

def generate {q a b : ℕ} (hq : Allowed q) (x : Layer q a) (y : Layer q b) :
    Samples hq x y := ⟨point x y, fun _ _ => rfl⟩

variable {q a b : ℕ} {hq : Allowed q} {x : Layer q a} {y : Layer q b}

def Samples.values (s : Samples hq x y) := (List.range (mixer hq).n).map s.data

def Samples.bias (s : Samples hq x y) := dot (mixer hq).bias 0 s.values

def Samples.project (s : Samples hq x y) (u c : ℕ) :=
  Nat.land (Nat.div (Nat.sub (dot ((mixer hq).weight c) 0 s.values) u) (mixer hq).denominator)
    ((1 <<< (width q * span q (a+b)))-1)

theorem Samples.project_eq (s : Samples hq x y) {u c : ℕ} (hu : u = s.bias)
    (hc : c < size q) : s.project u c = (x.mul y hq).data c := by
  have vector : s.values = (List.range (mixer hq).n).map (point x y) :=
    List.map_congr_left fun t ht => s.correct t (List.mem_range.mp ht)
  change s.project u c = read (mulRows hq (width q) (span q (a+b)) x.data y.data) c
  rw [hu, project, bias, vector, mulRows, evaluated, collect_eq, List.append_nil, force_eq]
  have get {m : ℕ} (F : ℕ → ℕ) (h : c < m) :
      read ((List.range m).map F) c = F c := by
    simp [PrimePowerAP.ClassProduct.read, h]
  rw [get _ hc]
  rfl

def Samples.restore (s : Samples hq x y) (u : ℕ) (hu : u = s.bias) : Layer q (a+b) :=
  (x.mul y hq).cache (s.project u) (fun _ hc => s.project_eq hu hc)

def Samples.toLayer (s : Samples hq x y) : Layer q (a+b) := s.restore s.bias rfl

end AP3361.PrimeSpectra
end

section
namespace AP3361.ScalarChunks

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools

theorem cut_congr {w n s l x y : ℕ} (h : x ≡ y [MOD (2^w)^n]) (hi : s+l ≤ n) :
    cut w l s x = cut w l s y := by
  have z := h.of_dvd (pow_dvd_pow (2^w) hi)
  rw [pow_add, ← pow_mul, ← pow_mul] at z
  rw [cut,cut,mask_mod,mask_mod,Nat.one_shiftLeft,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_mul_right_div_self x (2^(w*s)) (2^(w*l))).symm.trans
    ((congrArg (fun v => v / 2^(w*s)) z).trans (Nat.mod_mul_right_div_self y _ _))

theorem cut_limb {w b m i l : ℕ} {f : ℕ → ℕ}
    (fit : Fits (w*b) m f) (hi : i < m) (hl : l ≤ b) :
    cut w l (b*i) (packed (w*b) m f) = cut w l 0 (f i) := by
  have d := lane_word (w*b) m f fit hi
  rw [← d]
  rw [cut,cut,mask_mod,mask_mod]
  simp only [Nat.mul_zero,Nat.shiftRight_zero,Nat.one_shiftLeft,lane,Nat.mul_assoc]
  symm
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.mul_le_mul_left w hl))

def fitsTest (w z l x : ℕ) : Bool := x &&& mask w l z == x

theorem fits_sound {w z l : ℕ} (hw : 0 < w) (hz : z ≤ w) (g : ℕ → ℕ)
    (wide : Fits w l g) (ok : fitsTest w z l (packed w l g) = true) : Fits z l g := by
  have one : Fits w l (fun _ => 2^z-1) := by
    intro i _
    change 2^z-1 < 2^w
    have := Nat.pow_le_pow_right (by decide : 0<2) hz
    have := Nat.two_pow_pos z
    omega
  have agree := beq_iff_eq.mp ok
  change (packed w l g &&& mask w l z) = packed w l g at agree
  rw [mask_eq _ _ _ hw,word_and hw g _ wide one] at agree
  intro i hi
  have e := congrArg (lane w i) agree
  rw [lane_word _ _ _ (fun j hj => Nat.and_le_left.trans_lt (wide j hj)) hi,
    lane_word _ _ g wide hi] at e
  have le : (g i &&& (2^z-1)) ≤ 2^z-1 := Nat.and_le_right
  rw [e] at le
  have := Nat.two_pow_pos z
  omega

def test (w b z n : ℕ) (f : ℕ → ℕ) (i : ℕ) : Bool :=
  let len := min b (n-b*i)
  if len = 0 then true else fitsTest w z len (cut w len 0 (f i))

theorem checked {w b z n m : ℕ} {f g : ℕ → ℕ} (hw : 0 < w) (hz : z ≤ w)
    (len : n ≤ b*m) (fit : Fits (w*b) m f) (wide : Fits w n g)
    (e : packed (w*b) m f ≡ packed w n g [MOD (2^w)^n])
    (ok : ∀ i : Fin m, test w b z n f i = true) : Fits z n g := by
  intro j hj
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at len; omega)
  let i := j/b
  have hi : i < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; omega)
  have split : b*i + Nat.mod j b = j := Nat.div_add_mod j b
  let l := min b (n-b*i)
  have hl : Nat.mod j b < l := lt_min (Nat.mod_lt _ hb) (by omega)
  have hn : b*i + l ≤ n := by dsimp [l]; omega
  have val := cut_congr e hn
  rw [cut_eq _ wide hn,cut_limb fit hi (min_le_left _ _)] at val
  have check := ok ⟨i,hi⟩
  change (if l = 0 then true else fitsTest w z l (cut w l 0 (f i))) = true at check
  rw [ite_eq_right (show l ≠ 0 by omega),val] at check
  have v := fits_sound hw hz _ (fun k hk => wide (b*i+k) (by omega)) check (Nat.mod j b) hl
  change g (b*i + Nat.mod j b) < 2^z at v
  rwa [split] at v

end AP3361.ScalarChunks
end

section
namespace AP3361.PrimeCache

open PrimePowerAP.ClassProduct PrimePowerAP.FastConvolution
open AP3361.PrimeCyclic AP3361.PrimeLayers AP3361.PrimePages AP3361.PrimeSpectra

variable {q k a b : ℕ}

def values (f : ℕ → ℕ) (start n : ℕ) :=
  (List.range n).map (fun i => Nat.mul (f (start+i)) 1)

abbrev Batch (f : ℕ → ℕ) (start n : ℕ) := {v : List ℕ // v = values f start n}

def append {f : ℕ → ℕ} {s l r : ℕ} (x : Batch f s l) (y : Batch f (s+l) r) :
    Batch f s (l+r) := by
  refine ⟨x.val ++ y.val, ?_⟩
  rw [x.property, y.property]
  simp only [values, List.range_add (n := l) (m := r), List.map_append, List.map_map,
    Function.comp_def, Nat.add_assoc]

def table {f : ℕ → ℕ} {s n : ℕ} (x : Batch f s n) : Table f s n where
  vals := x.val
  valid := by
    intro i hi
    rw [x.property]
    simp [PrimePowerAP.ClassProduct.read, values, hi]

theorem table_eq {f : ℕ → ℕ} {n : ℕ} (t : Table f 0 n) :
    ∀ i < n, read t.vals i = f i := by
  intro i hi
  simpa only [Nat.zero_add] using t.valid i hi

def cache (x : Layer q k) (t : Table x.data 0 (size q)) : Layer q k :=
  x.cache (read t.vals) (table_eq t)

def projected (hq : Allowed q) (x : Layer q a) (y : Layer q b) :=
  (mulRows hq (width q) (span q (a+b)) x.data y.data).map (fun z => Nat.mul z 1)

def fromProjected (hq : Allowed q) (x : Layer q a) (y : Layer q b)
    (t : {zs : List ℕ // zs = projected hq x y}) : Layer q (a+b) := by
  refine (x.mul y hq).cache (read t.val) ?_
  intro i _
  have h : (fun z : ℕ => Nat.mul z 1) = id := funext Nat.mul_one
  rw [t.property, projected, h, List.map_id]
  rfl

def samples (hq : Allowed q) (x : Layer q a) (y : Layer q b)
    (t : Table (point x y) 0 (mixer hq).n) : Samples hq x y :=
  ⟨read t.vals, table_eq t⟩

def restore {hq : Allowed q} {x : Layer q a} {y : Layer q b} (s : Samples hq x y)
    (u : {v : ℕ // v = Nat.mul s.bias 1}) : Layer q (a+b) :=
  s.restore u.val (u.property.trans (Nat.mul_one _))

def component (t : Paged q k) (j c : ℕ) := (t.parts c).digit j

private theorem digits (x : Triple) :
    Triple.mk (x.digit 0) (x.digit 1) (x.digit 2) = x := by
  cases x
  rfl

def cachePages (x : Paged q k) (a : Table (component x 0) 0 (size q))
    (b : Table (component x 1) 0 (size q)) (d : Table (component x 2) 0 (size q)) :
    Paged q k := by
  refine x.cache (fun i => ⟨read a.vals i, read b.vals i, read d.vals i⟩) ?_
  intro i hi
  rw [table_eq a i hi, table_eq b i hi, table_eq d i hi]
  exact digits (x.parts i)

end AP3361.PrimeCache
end

section
namespace AP3361.PrimeScalar

open Finset Polynomial PrimePowerAP PrimePowerAP.BinTransfer
open PrimePowerAP.PackedPower (scalar product_coeff_le eval_mod)
open PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.AtomTuples
open AP3361.PrimeGeometry AP3361.PrimeLayers
open private PrimePowerAP.PackedPower.split_scalar PrimePowerAP.PackedPower.atom_total
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

noncomputable def poly (q k : ℕ) :=
  scalar bound (PrimeCyclic.shift (logBin (rate q)) (baseBin q)) k

theorem coeff (q k i : ℕ) :
    (poly q k).coeff i = count 1 bound (logBin (rate q)) k 0 (k*baseBin q+i) := by
  rw [count_tuples,poly,scalar,finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have low := fun v : Atom bound => (atom_bounds q v).1
  rw [PrimeCyclic.index_shift low t,coeff_X_pow]
  have hmod : Nat.mod (product t) 1 = Nat.mod 0 1 := Nat.mod_one _
  simp only [Nat.add_left_cancel_iff,hmod,and_true,eq_comm]

theorem decompose (q k : ℕ) : poly q (k+1) = poly q k * poly q 1 :=
  PrimePowerAP.PackedPower.split_scalar _ _ _ _

theorem total (q : ℕ) : (poly q 1).eval 1 ≤ bound + 1 :=
  PrimePowerAP.PackedPower.atom_total _ _

theorem narrow (q : ℕ) : width q ≤ 26 := by
  unfold width
  split_ifs <;> decide

theorem next_wide {q k : ℕ} (h : ScalarFit q k) :
    Fits 56 (span q (k+1)) (poly q (k+1)).coeff := by
  intro i hi
  rw [decompose]
  have fit : ∀ j < span q k, (poly q k).coeff j ≤ 2^26 := by
    intro j hj
    rw [coeff]
    exact (h j hj).le.trans (Nat.pow_le_pow_right (by decide) (narrow q))
  have b := product_coeff_le (poly q k) (poly q 1) (hi.trans_le (span_mono q (Nat.le_succ k))) fit
  exact (b.trans (Nat.mul_le_mul_left _ (total q))).trans_lt (by decide)

def test (q k b : ℕ) (f : ℕ → ℕ) :=
  ScalarChunks.test 56 b (width q) (span q k) f

structure Row (q k b m : ℕ) where
  data : ℕ → ℕ
  exactValue : packed (56*b) m data ≡ (poly q k).eval (2^56) [MOD (2^56)^(span q k)]
  small : ScalarFit q k

def nextData {q k b m : ℕ} (x : Row q k b m) (y : Row q 1 b m) :=
  ScalarChunks.product (56*b) x.data y.data

theorem next_eq {q k b m : ℕ} (x : Row q k b m) (y : Row q 1 b m)
    (len : span q 1 ≤ b*m) :
    packed (56*b) m (nextData x y) ≡
      (poly q (k+1)).eval (2^56) [MOD (2^56)^(span q (k+1))] := by
  have h1 := span_mono q (Nat.succ_le_succ (Nat.zero_le k))
  have hn := span_mono q (Nat.le_succ k)
  have prod := ScalarChunks.product_mod (56*b) x.data y.data m
  have dim : (2^(56*b):ℕ)^m = (2^56)^(b*m) := by rw [pow_mul,pow_mul]
  rw [dim] at prod
  rw [decompose,eval_mul]
  exact (prod.of_dvd (pow_dvd_pow _ (h1.trans len))).trans
    ((x.exactValue.of_dvd (pow_dvd_pow _ hn)).mul (y.exactValue.of_dvd (pow_dvd_pow _ h1)))

def next {q k b m : ℕ} (x : Row q k b m) (y : Row q 1 b m) (len : span q 1 ≤ b*m)
    (f : ℕ → ℕ) (eqn : ∀ i < m, f i = nextData x y i)
    (ok : ∀ i : Fin m, test q (k+1) b f i = true) : Row q (k+1) b m where
  data := f
  exactValue := by rw [pack_congr _ _ eqn]; exact next_eq x y len
  small := by
    have fit : Fits (56*b) m f := by
      intro i hi
      rw [eqn i hi]
      exact ScalarChunks.digit_lt _ _ _
    have len' := (span_mono q (Nat.succ_le_succ (Nat.zero_le k))).trans len
    have e := (next_eq x y len).trans (eval_mod (poly q (k+1)) (2^56) (span q (k+1)))
    rw [← pack_congr _ _ eqn] at e
    have h := ScalarChunks.checked (by decide : 0 < 56) ((narrow q).trans (by decide))
      len' fit (next_wide x.small) e ok
    intro i hi
    rw [← coeff]
    exact h i hi

end AP3361.PrimeScalar
end

section
namespace AP3361.PrimeCompact

open PrimePowerAP.ClassProduct PrimePowerAP.FastConvolution PrimePowerAP.LaneTools
open AP3361.PrimeCyclic AP3361.PrimeLayers AP3361.PrimeSpectra
open private PrimePowerAP.ClassProduct.horner_spec PrimePowerAP.ClassProduct.dot_spec
  from Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

/- The denominator is kept until the final division. Reducing a sample
   modulo D * 2^bits preserves the low bits after interpolation over ℕ. -/
def compact (bits d x : ℕ) :=
  (x &&& ((1 <<< bits)-1)) + (((x >>> bits) % d) <<< bits)

theorem compact_eq (bits d x : ℕ) : compact bits d x = x % (d * 2^bits) := by
  rw [compact, mask_mod, Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mul_comm d, Nat.mod_mul, Nat.mul_comm _ (2^bits)]
  rfl

def difference (bits d u v : ℕ) :=
  compact bits d u + (d <<< bits) - compact bits d v

theorem divide {bits d u v a b : ℕ} (hd : 0 < d) (hl : b ≤ a)
    (hu : u ≡ a [MOD d * 2^bits]) (hv : v ≡ b [MOD d * 2^bits]) :
    difference bits d u v / d % (2^bits) = (a-b) / d % (2^bits) := by
  have h : difference bits d u v ≡ a-b [MOD d * 2^bits] := by
    have hp := Nat.mul_pos hd (Nat.two_pow_pos bits)
    have le : v % (d * 2^bits) ≤ u % (d * 2^bits) + d * 2^bits :=
      (Nat.mod_lt _ hp).le.trans (Nat.le_add_left _ _)
    rw [difference, compact_eq, compact_eq, Nat.shiftLeft_eq]
    apply Nat.ModEq.add_right_cancel ((Nat.mod_modEq v _).trans hv)
    rw [Nat.sub_add_cancel le, Nat.sub_add_cancel hl]
    exact (show u % (d * 2^bits) + d * 2^bits ≡ u [MOD d * 2^bits] by
      simp [Nat.ModEq]).trans hu
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (a-b)]
  exact congrArg (· / d) h

variable {q a b : ℕ} {hq : Allowed q} {x : Layer q a} {y : Layer q b}

def sizeBits (q a b : ℕ) := width q * span q (a+b)

def node (h : Allowed q) (l : Layer q a) (r : Layer q b) (t : ℕ) :=
  compact (sizeBits q a b) (mixer h).denominator (point l r t)

def inner (w : ℕ → ℕ) (t : Table (node hq x y) 0 (mixer hq).n) := dot w 0 t.vals

theorem inner_cong (w : ℕ → ℕ) (t : Table (node hq x y) 0 (mixer hq).n)
    (hsize : t.vals.length = (mixer hq).n) :
    inner w t ≡ dot w 0 (generate hq x y).values
      [MOD (mixer hq).denominator * 2^sizeBits q a b] := by
  have hvals : t.vals = (List.range (mixer hq).n).map (node hq x y) := by
    apply List.ext_getElem
    · simpa using hsize
    intro i hi hj
    have hv := PrimeCache.table_eq t i (by omega)
    simpa [PrimePowerAP.ClassProduct.read, List.getElem?_eq_getElem hi, hi] using hv
  rw [inner, hvals, Samples.values, PrimePowerAP.ClassProduct.dot_spec,
    PrimePowerAP.ClassProduct.dot_spec]
  apply Nat.ModEq.sum
  intro i _
  rw [node, compact_eq]
  exact (Nat.mod_modEq _ _).mul_left _

theorem positive (hq : Allowed q) (x : Layer q a) (y : Layer q b)
    {c : ℕ} (hc : c < size q) :
    (generate hq x y).bias ≤ dot ((mixer hq).weight c) 0 (generate hq x y).values := by
  have h := interpolate (mixer hq) hc
    (fun i => trimWord (width q) (span q (a+b)) (x.data i))
    (fun i => trimWord (width q) (span q (a+b)) (y.data i))
  rw [Samples.bias, Samples.values, PrimePowerAP.ClassProduct.dot_spec,
    PrimePowerAP.ClassProduct.dot_spec]
  simp only [generate, point, PrimePowerAP.ClassProduct.horner_spec, Nat.zero_add]
  exact (Nat.le_add_right _ _).trans_eq h.symm

def common (t : Table (node hq x y) 0 (mixer hq).n) := inner (mixer hq).bias t

def project (t : Table (node hq x y) 0 (mixer hq).n) (bias c : ℕ) :=
  let d := (mixer hq).denominator
  let bits := sizeBits q a b
  Nat.land (Nat.div (difference bits d (inner ((mixer hq).weight c) t) bias) d)
    ((1 <<< bits)-1)

def restore (v : PrimeCache.Batch (node hq x y) 0 (mixer hq).n)
    (u : {z : ℕ // z = Nat.mul (common (PrimeCache.table v)) 1}) : Layer q (a+b) := by
  let t := PrimeCache.table v
  have len : t.vals.length = (mixer hq).n := by
    change v.val.length = _
    rw [v.property]
    simp [PrimeCache.values]
  refine (x.mul y hq).cache (project t u.val) ?_
  intro c hc
  have eqn := (generate hq x y).project_eq rfl hc
  rw [← eqn, show u.val = common t from u.property.trans (Nat.mul_one _)]
  have key := divide (mixer hq).pos (positive hq x y hc)
    (inner_cong ((mixer hq).weight c) t len) (inner_cong (mixer hq).bias t len)
  unfold project Samples.project
  dsimp only
  simp only [show ∀ (x k : ℕ), Nat.land x ((1 <<< k)-1) = x % 2^k by
    intro x k
    rw [Nat.one_shiftLeft]
    exact Nat.and_two_pow_sub_one_eq_mod _ _]
  exact key

end AP3361.PrimeCompact
end

section
namespace AP3361.PrimeScalar

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer
open PrimePowerAP.PackedPower (eval_mod)
open AP3361.PrimeGeometry AP3361.PrimeLayers

theorem aggregate {q : ℕ} (h : 0 < q) (i : ℕ) :
    (poly q 1).coeff i = ∑ a ∈ range q, hist q a (baseBin q+i) := by
  rw [coeff,one_mul]
  simp only [hist,count_tuples]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have hmod : Nat.mod (AtomTuples.product t) 1 = Nat.mod 0 1 := Nat.mod_one _
  rw [if_congr (and_iff_left hmod) rfl rfl]
  by_cases eq : AtomTuples.index (logBin (rate q)) t = baseBin q + i
  · rw [ite_eq_left eq]
    symm
    rw [sum_eq_single_of_mem (Nat.mod (AtomTuples.product t) q) (mem_range.mpr (Nat.mod_lt _ h))]
    · rw [ite_eq_left ⟨eq,(Nat.mod_eq_of_lt (Nat.mod_lt _ h)).symm⟩]
    · intro a ha ne
      rw [ite_eq_right (fun he => ne ((Nat.mod_eq_of_lt (mem_range.mp ha)).symm.trans he.2.symm))]
  · rw [ite_eq_right eq]
    exact (sum_eq_zero (fun a _ => ite_eq_right (fun ha => eq ha.1))).symm

theorem base_fit {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (i : ℕ) :
    (poly q 1).coeff i < 2^16 := by
  rw [aggregate (by omega : 0 < q)]
  have le := sum_le_sum (s := range q)
    (fun a ha => hist_le h3 (mem_range.mp ha) (baseBin q+i))
  apply le.trans_lt
  rw [sum_const,card_range,smul_eq_mul]
  omega

def baseWord {q d t : ℕ} (p : PrimeHist.Block q d t) :=
  spread (8+d) 16 56 (∑ a ∈ range q, p.data 16 a) (8+d)

theorem baseWord_eq {q d i : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    (p : PrimeHist.Block q d (2^d*i)) :
    baseWord p = packed 56 (256*2^d) (fun j => (poly q 1).coeff (256*2^d*i+j)) := by
  let f := fun j => (poly q 1).coeff (256*2^d*i+j)
  have e : (∑ a ∈ range q, p.data 16 a) = packed 16 (256*2^d) f := by
    rw [sum_congr rfl (fun a ha => p.correct 16 (by decide) (by omega) a (mem_range.mp ha))]
    unfold packed word
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have off : startBinAt q (2^d*i) + j = baseBin q + (256*2^d*i+j) := by
      unfold startBinAt
      ring
    dsimp only
    rw [← sum_mul,off]
    exact congrArg (fun s => s * (2^16)^j) (aggregate (by omega : 0 < q) (256*2^d*i+j)).symm
  have dim : 256*2^d = 2^(8+d) := by rw [pow_add,show (2:ℕ)^8 = 256 by decide]
  change baseWord p = packed 56 (256*2^d) f
  unfold baseWord
  rw [e,dim]
  exact spread_eq (by decide) (by decide) (8+d) f (fun j _ => base_fit h3 h51 _)

theorem combine (w b m : ℕ) (g : ℕ → ℕ) :
    packed (w*b) m (fun i => packed w b (fun j => g (b*i+j))) =
      packed w (b*m) g := by
  induction m with
  | zero => simp [packed,word]
  | succ m ih =>
    unfold packed word at ih ⊢
    rw [sum_range_succ, ih, Nat.mul_succ b m, ← pow_mul, Nat.mul_assoc]
    exact (by simpa only [packed,word,pow_mul,Nat.mul_comm] using
      (Packing.split (2^w) (b*m) b g).symm)

def initial {q d m : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    (f : ℕ → ℕ) (eqn : ∀ i < m, ∃ p : PrimeHist.Block q d (2^d*i), f i = baseWord p)
    (len : span q 1 ≤ 256*2^d*m) : Row q 1 (256*2^d) m where
  data := f
  exactValue := by
    have vals : ∀ i < m, f i =
        packed 56 (256*2^d) (fun j => (poly q 1).coeff (256*2^d*i+j)) := by
      intro i hi
      obtain ⟨p,hp⟩ := eqn i hi
      exact hp.trans (baseWord_eq (d := d) (i := i) h3 h51 p)
    rw [pack_congr _ _ vals,combine]
    exact (eval_mod (poly q 1) (2^56) (256*2^d*m)).symm.of_dvd (pow_dvd_pow _ len)
  small := by
    intro i _
    rw [← coeff]
    exact (base_fit h3 h51 i).trans_le (Nat.pow_le_pow_right (by decide)
      (show 16 ≤ width q by unfold width; split_ifs <;> decide))

end AP3361.PrimeScalar
end

namespace AP3361.PrimeScalar

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.LaneTools
open AP3361.PrimeGeometry AP3361.PrimeLayers

def collect (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (collect f n) (f n)

theorem collect_eq (f : ℕ → ℕ) (n : ℕ) : collect f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => simp [collect]
  | succ n ih => rw [collect, ih, sum_range_succ]; rfl

private theorem block_sum {q d t : ℕ} (p : PrimeHist.Block q d t) {w : ℕ}
    (hw : 8 ≤ w) (hc : w ≤ 8*q) :
    (∑ a ∈ range q, p.data w a) =
      packed w (256*2^d) (fun j => ∑ a ∈ range q, hist q a (startBinAt q t+j)) := by
  rw [sum_congr rfl (fun a ha => p.correct w hw hc a (mem_range.mp ha))]
  unfold packed word
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]

theorem baseWord_data {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    (p : PrimeHist.Block q d t) :
    baseWord p = packed 56 (256*2^d) (fun j => ∑ a ∈ range q, hist q a (startBinAt q t+j)) := by
  have dim : 256*2^d = 2^(8+d) := by rw [pow_add,show (2:ℕ)^8 = 256 by decide]
  rw [baseWord, block_sum p (by decide) (by omega), dim]
  apply spread_eq (by decide) (by decide)
  intro j _
  have le := sum_le_sum (s := range q)
    (fun a ha => hist_le h3 (mem_range.mp ha) (startBinAt q t+j))
  apply le.trans_lt
  rw [sum_const, card_range, smul_eq_mul]
  omega

def smallWord {q d t : ℕ} (p : PrimeHist.Block q d t) :=
  if 7 ≤ q then compact (8+d) (8*q) 56 (collect (p.data (8*q)) q)
  else spread (8+d) 16 56 (collect (p.data 16) q) (8+d)

theorem smallWord_eq {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    (p : PrimeHist.Block q d t) : smallWord p = baseWord p := by
  unfold smallWord
  split
  · have dim : 256*2^d = 2^(8+d) := by rw [pow_add,show (2:ℕ)^8 = 256 by decide]
    rw [collect_eq, block_sum p (by omega) le_rfl, baseWord_data h3 h51, dim]
    apply compact_eq _ _ _ (by omega) (by omega)
    intro j _
    have le := sum_le_sum (s := range q)
      (fun a ha => hist_le h3 (mem_range.mp ha) (startBinAt q t+j))
    apply le.trans_lt
    rw [sum_const, card_range, smul_eq_mul]
    omega
  · rw [collect_eq, baseWord]

theorem baseWord_join {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    (l : PrimeHist.Block q d t) (r : PrimeHist.Block q d (t+2^d)) :
    baseWord (PrimeHist.join l r) = baseWord l + (baseWord r <<< (56*(256*2^d))) := by
  rw [baseWord_data h3 h51, baseWord_data h3 h51, baseWord_data h3 h51]
  have len : 256*2^(d+1) = 256*2^d + 256*2^d := by ring
  have idx (i : ℕ) : startBinAt q (t+2^d)+i = startBinAt q t+(256*2^d+i) := by
    unfold startBinAt
    ring
  simp only [idx, len, Nat.shiftLeft_eq]
  rw [pow_mul 2 56 (256*2^d), Nat.mul_comm _ ((2^56)^(256*2^d))]
  exact Packing.split (2^56) (256*2^d) (256*2^d) _

theorem baseWord_empty {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (late : capBin q < startBinAt q t) :
    baseWord (PrimeHist.empty (d:=d) late) = 0 := by
  rw [baseWord_data h3 h51]
  apply sum_eq_zero
  intro i _
  change (∑ a ∈ range q, hist q a (startBinAt q t+i)) * (2^56)^i = 0
  have e (a : ℕ) := past_cap (q := q) (a := a) (j := startBinAt q t+i) (by omega)
  simp only [e, sum_const_zero, zero_mul]

structure Piece {q d t : ℕ} (p : PrimeHist.Block q d t) where
  val : ℕ
  correct : val = baseWord p

theorem saved_eq {x : ℕ} (p : {v : ℕ // v = Nat.mul x 1}) : p.val = x :=
  p.property.trans (Nat.mul_one x)

def remember (x : ℕ) : {v : ℕ // v = Nat.mul x 1} := ⟨Nat.mul x 1, rfl⟩

def cachedNext {q k b m : ℕ} (x : Row q k b m) (y : Row q 1 b m)
    (len : span q 1 ≤ b*m)
    (v : (j : ℕ) → {z : ℕ // z = Nat.mul (nextData x y j) 1})
    (ok : ∀ i : Fin m, test q (k+1) b (fun j => (v j).val) i = true) :
    Row q (k+1) b m :=
  PrimeScalar.next x y len (fun j => (v j).val) (fun j _ => saved_eq (v j)) ok

def piece {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (p : PrimeHist.Block q d t)
    (v : {n : ℕ // n = Nat.mul (smallWord p) 1}) : Piece p :=
  ⟨v.val, (saved_eq v).trans (smallWord_eq h3 h51 p)⟩

def fuse {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51)
    {l : PrimeHist.Block q d t} {r : PrimeHist.Block q d (t+2^d)}
    (x : Piece l) (y : Piece r) : Piece (PrimeHist.join l r) :=
  ⟨x.val + (y.val <<< (56*(256*2^d))), by
    rw [x.correct, y.correct, baseWord_join h3 h51]⟩

def blank {q d t : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (late : capBin q < startBinAt q t) :
    Piece (PrimeHist.empty (d:=d) late) :=
  ⟨0, by rw [baseWord_empty h3 h51]⟩

end AP3361.PrimeScalar

section
namespace AP3361.PrimeHist

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.Edges PrimePowerAP.HistSieve AP3361.PrimeGeometry

/- In the sparse initial range, two certified endpoints often suffice to prove
   that an entire tile contains no survivor of the wheel. -/
private def noSurvivor (s u : ℕ) : Bool :=
  bif s == u then true else bytes s (u-s) == 0

private theorem noSurvivor_count {s u a b : ℕ} (h : noSurvivor s u = true)
    (lo : s ≤ a) (hi : b ≤ u) (q c : ℕ) : countCell q a (b-a) c = 0 := by
  have zero : bytes s (u-s) = 0 := by
    by_cases eq : s = u
    · subst u
      simp [bytes_eq, packed, word]
    · simpa [noSurvivor, eq] using h
  unfold countCell
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hi'
  have hact := (mem_filter.mp hi').1
  obtain ⟨hi'', good⟩ := mem_filter.mp hact
  have ilt := mem_range.mp hi''
  have idx : a+i-s < u-s := by omega
  have digit := lane_word 8 (u-s) (live s) (fun _ _ => by unfold live; split <;> decide) idx
  have one : live s (a+i-s) = 1 := by
    rw [live, show s + (a+i-s) + 1 = a+i+1 by omega, ite_eq_left good]
  change lane 8 (a+i-s) (packed 8 (u-s) (live s)) = _ at digit
  rw [← bytes_eq, zero, one] at digit
  simp [lane] at digit

private def sparseWindow (q d t : ℕ) : Bool :=
  let j := startBinAt q t
  let k := j + 256 * (1 <<< d)
  let l := quick q j
  let r := quick q k
  decide (k < 2^depth q) && exactEdge l && exactEdge r &&
    noSurvivor (min bound (up l.1 - 1)) (min bound (up r.1 - 1))

private theorem sparseEdge {q j : ℕ} (hj : j < 2^depth q) (ok : exactEdge (quick q j) = true) :
    min bound (up (quick q j).1 - 1) = e q j := by
  have c : Covers (rate q) j (quick q j) := by
    rw [quick_eq hj]
    exact atIndex_covers (seed_ok q) _
  rw [TileEdges.terminalAt c ok]
  rfl

private theorem sparseWindow_zero {q d t : ℕ} (ok : sparseWindow q d t = true) :
    0 = packed (8*q) (256*2^d) (fun i => rowSpec q (startBinAt q t+i)) := by
  simp only [sparseWindow, Nat.one_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hk, left⟩, right⟩, dry⟩ := ok
  rw [sparseEdge (by omega) left, sparseEdge hk right] at dry
  symm
  apply sum_eq_zero
  intro i hi
  have h := mem_range.mp hi
  apply mul_eq_zero_of_left
  unfold rowSpec
  apply sum_eq_zero
  intro c hc
  apply mul_eq_zero_of_left
  change hist q c (startBinAt q t + i) = 0
  rw [hist_eq (mem_range.mp hc) (by unfold startBinAt; omega)]
  exact noSurvivor_count dry (e_mono q (by omega)) (e_mono q (by omega)) q c

/- Check groups of eight only near the start. A failed test there falls
   through to the same per-tile check used over the remaining range. -/
private def skipGroup (q d t : ℕ) : Bool :=
  d == 3 && (q == 3 && Nat.blt t 32768 || q == 5 && Nat.blt t 16384) &&
    sparseWindow q d t

def sparseBank (q : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0,t => bif sparseWindow q 0 t then (true,0) else (valid q t, raw q t)
  | d+1,t =>
    bif skipGroup q (d+1) t then (true,0) else
    let n := 1 <<< d
    let l := sparseBank q d t
    let u := sparseBank q d (t+n)
    (l.1 && u.1, l.2 + (u.2 <<< ((8*q)*(256*n))))

theorem sparseBank_eq {q : ℕ} (hm : 3 ≤ q) (d t : ℕ) (ok : (sparseBank q d t).1 = true) :
    (sparseBank q d t).2 = packed (8*q) (256*2^d) (fun i => rowSpec q (startBinAt q t+i)) := by
  induction d generalizing t with
  | zero =>
    rw [sparseBank] at ok ⊢
    cases h : sparseWindow q 0 t with
    | true => exact sparseWindow_zero h
    | false =>
      rw [h] at ok
      change raw q t = _
      simpa only [pow_zero, mul_one] using raw_eq hm (t:=t) ok
  | succ d ih =>
    rw [sparseBank] at ok ⊢
    cases h : skipGroup q (d+1) t with
    | true => exact sparseWindow_zero (Bool.and_eq_true_iff.mp h).2
    | false =>
      rw [h] at ok
      let n := 2^d
      change ((sparseBank q d t).1 && (sparseBank q d (t+(1 <<< d))).1) = true at ok
      rw [Nat.one_shiftLeft, Bool.and_eq_true_iff] at ok
      have l := ih t ok.1
      have u := ih (t+n) ok.2
      have dim : 256*2^(d+1) = 256*n + 256*n := by dsimp [n]; ring
      have offset (i : ℕ) : startBinAt q (t+n)+i = startBinAt q t+(256*n+i) := by
        unfold startBinAt
        ring
      change (sparseBank q d t).2 + ((sparseBank q d (t+(1 <<< d))).2 <<<
        ((8*q)*(256*(1 <<< d)))) = _
      rw [Nat.one_shiftLeft, l, u, dim, Nat.shiftLeft_eq, pow_mul]
      simp only [offset]
      rw [Nat.mul_comm _ ((2^(8*q))^(256*n))]
      exact (Packing.split (2^(8*q)) (256*n) (256*n) _).symm

noncomputable def leafSparse {q d t : ℕ} (h3 : 3 ≤ q)
    (v : {x : ℕ // x = Nat.mul (sparseBank q d t).2 1}) (ok : (sparseBank q d t).1 = true) :
    Block q d t where
  data w a := if w = 8*q then slice (8*q) (256*2^d) (8*a) 8 v.val
    else HistBank.column q (8+d) w a v.val
  correct w hw hq a ha := by
    have value := (v.property.trans (Nat.mul_one _)).trans (sparseBank_eq h3 d t ok)
    let row := fun i b => hist q b (startBinAt q t+i)
    have fit (i : ℕ) : Fits 8 q (row i) :=
      fun b hb => (hist_le h3 hb _).trans_lt (by decide)
    rw [value]
    unfold rowSpec
    split
    · subst w
      have whole : Fits (8*q) (256*2^d) (fun i => packed 8 q (row i)) :=
        fun i _ => packed_lt 8 q _ (fit i)
      rw [slice_eq (by omega) _ _ _ whole (by omega)]
      apply pack_congr
      intro i _
      exact lane_word 8 q _ (fit i) ha
    · rw [show 256*2^d = 2^(8+d) by rw [pow_add]; rfl]
      exact HistBank.column_eq row (by omega) ha hw hq (fun i _ => fit i)

end AP3361.PrimeHist
end

section
namespace AP3361.PrimeHist

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.HistSieve
open PrimePowerAP.SharedBand (ncycles payload_move)
open AP3361.PrimeGeometry

/- The bands use the same wheel as the prime-power mesh. As in
   PrimePowerAP.SharedBand.projectedLegacy, move each mask to a multiple of
   the modulus, then collect its columns using BinWindows.assemble. -/
private theorem bandWidth {q : ℕ} (qp : 0 < q) (width : ℕ) :
    width + q ≤ q * ncycles q width ∧ 8*q ≤ q * ncycles q width := by
  let x := max (8*q) (width+q)
  have h : x < q*(x/q+1) := by
    rw [Nat.mul_comm q]
    exact (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
  exact ⟨(le_max_right ..).trans h.le, (le_max_left ..).trans h.le⟩

private theorem bandReciprocal : ∀ m : Fin 59, 9 ≤ m.val →
    2^40 ≤ m.val * SieveBank.mu m.val ∧ m.val * SieveBank.mu m.val ≤ 2^40+m.val ∧
    1000000000*m.val < 2^40 ∧ SieveBank.mu m.val ≤ 2^40 := by decide +kernel

def bandWord {g : ℕ} {f : ℕ→ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let n := 1 <<< g
  let b := ncycles q a.width
  let w := q*b
  let r := remainder q (SieveBank.mu q) (ones 96 n) a.edges
  let org := spread g 96 w r g
  let v := spread g a.width w a.data g
  let moved := reach w (ones w n) org (Nat.log2 q+1) v
  compact g w (8*q) (BinWindows.assemble q w b (ones w n) (ones q (n*b)) moved q)

theorem bandWord_eq {q g : ℕ} {f : ℕ→ℕ} (qpos : 9 ≤ q ∧ q ≤ 58) (a : SharedBand.Block g f)
    (fits : ncycles q a.width ≤ 256) (gap : ∀ i<2^g, f (i+1)-f i ≤ 250*q) :
    bandWord q a=packed (8*q) (2^g) (fun i => packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let n := 2^g
  let b := ncycles q a.width
  let w := q*b
  let rem := fun i => Nat.mod (f i) q
  let start := fun i => f i-rem i
  let len := fun i => f (i+1)-f i
  let pay := fun i => payload a.width (f i) 0 (len i)
  let moved := fun i => payload w (start i) (rem i) (rem i+len i)
  have qp : 0<q := by omega
  have bp : 0<b := Nat.succ_pos _
  have shape := bandWidth qp a.width
  change a.width+q ≤ w ∧ 8*q ≤ w at shape
  have bound := a.minWidth
  have wp : 0<w := by omega
  have old : a.width ≤ w := by omega
  have hi96 : 96 ≤ w := by omega
  have rl (i : ℕ) : rem i<q := Nat.mod_lt _ qp
  have md (i : ℕ) : Nat.mod (rem i) (2^(Nat.log2 q+1))=rem i := Nat.mod_eq_of_lt ((rl i).trans Nat.lt_log2_self)
  have rr (i : ℕ) : rem i ≤ f i := Nat.mod_le ..
  have st (i : ℕ) : start i+rem i=f i := Nat.sub_add_cancel (rr i)
  have cap (i : ℕ) (hi : i<n) : rem i+len i+49 ≤ w := by
    have l : len i+49 ≤ a.width := a.span i hi
    have r := rl i; omega
  have whole (i : ℕ) (hi : i<n) : pay i*2^(rem i)=moved i := by
    rw [← Nat.shiftLeft_eq]
    exact payload_move (rr i) (a.span i hi) (cap i hi)
  have fit0 : Fits a.width n pay := by
    intro i hi
    have v : len i+49 ≤ a.width := a.span i hi
    exact payload_fit (Nat.zero_le _) (show len i ≤ a.width by omega)
  have fit1 : Fits w n moved :=
    fun i hi => payload_fit (by have h:=cap i hi; omega) (by have h:=cap i hi; omega)
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (qpos.2.trans (by decide))
  have wf : Fits w n rem := fun i hi => (rf i hi).trans_le (Nat.pow_le_pow_right (by decide) hi96)
  have data0 : a.data=packed a.width n pay := a.data_eq
  have eqn : ∀ i<n, pay i*2^(Nat.mod (rem i) (2^(Nat.log2 q+1)))<2^w := by
    intro i hi; rw [md,whole i hi]; exact fit1 i hi
  have ksmall : Nat.log2 q+1 ≤ w := by have := Nat.log2_le_self q; omega
  have move := (reach_eq wp rem wf (Nat.log2 q+1) ksmall pay eqn).trans
    (pack_congr _ _ (fun i hi => by rw [md,whole i hi]))
  have params : 2^40 ≤ q*SieveBank.mu q ∧ q*SieveBank.mu q ≤ 2^40+q ∧
      1000000000*q<2^40 ∧ SieveBank.mu q ≤ 2^40 := by
    exact bandReciprocal ⟨q, by omega⟩ qpos.1
  have rword := remainder_eq qp params.1 params.2.1 params.2.2.1 params.2.2.2 f (n:=n) (fun i hi=>a.bound i hi.le)
  change remainder q (SieveBank.mu q) (ones 96 (2^g)) (packed 96 (2^g) f)=packed 96 (2^g) rem at rword
  have actual (i c : ℕ) (hi : i<n) (hc : c<q) :
      window q b (residue q c) (moved i)=countCell q (f i) (len i) c := by
    have origin : q ∣ start i := by
      refine ⟨f i/q,?_⟩
      have d : q*(f i/q)+rem i=f i := Nat.div_add_mod ..
      dsimp [start]; omega
    have v := window_eq qp bp (rfl : w=q*b) origin (Nat.le_add_right (rem i) (len i)) (cap i hi) hc
    simpa only [moved,st,Nat.add_sub_cancel_left] using v
  have sizes (i c : ℕ) (hi : i<n) : countCell q (f i) (len i) c<256 := (count_cap qp (gap i hi) _ _).trans_lt (by decide)
  have result := BinWindows.assemble_eq (n:=n) qpos.1 bp fits moved fit1 q le_rfl
    (fun c hc i hi => by rw [actual i c hi hc]; exact sizes i c hi)
  have roweq : packed w n (fun i => packed 8 q (fun c => window q b (residue q c) (moved i))) =
      packed w n (fun i => packed 8 q (countCell q (f i) (len i))) := by
    apply pack_congr
    intro i hi; exact pack_congr _ _ (fun c hc => actual i c hi hc)
  rw [bandWord,Nat.one_shiftLeft,a.edges_eq,rword,data0]
  change compact g w (8*q) (BinWindows.assemble q w b _ _
    (reach w _ (spread g 96 w (packed 96 n rem) g) _ (spread g a.width w (packed a.width n pay) g)) q)=_
  rw [spread_eq (by decide : 0<96) hi96 g rem rf,spread_eq (by omega) old g pay fit0,move,result,roweq]
  exact compact_eq g w (8*q) wp shape.2 _ (fun i hi => packed_lt _ _ _ (fun c _ => sizes i c hi))

private theorem bandCell_eq {q t : ℕ} {f : ℕ → ℕ}
    (h : ∀ i, f i = e q (startBinAt q t+i)) (i c : ℕ) (hc : c < q) :
    countCell q (f i) (f (i+1)-f i) c = hist q c (startBinAt q t+i) := by
  rw [h, h, hist_eq hc (by unfold startBinAt; omega)]
  simp only [Nat.add_assoc]

private noncomputable def packedBlock {q d t : ℕ} (hq : 3 ≤ q) (v : ℕ)
    (data : v = packed (8*q) (2^(8+d)) (fun i => rowSpec q (startBinAt q t+i))) :
    Block q d t where
  data w c := if w = 8*q then slice (8*q) (256*2^d) (8*c) 8 v
    else HistBank.column q (8+d) w c v
  correct w lo hi c hc := by
    let row := fun i b => hist q b (startBinAt q t+i)
    have fit (i : ℕ) : Fits 8 q (row i) :=
      fun b hb => (hist_le hq hb _).trans_lt (by decide)
    have dim : 2^(8+d) = 256*2^d := by rw [pow_add]; rfl
    rw [data, ← dim]
    unfold rowSpec
    split
    · subst w
      have whole : Fits (8*q) (2^(8+d)) (fun i => packed 8 q (row i)) :=
        fun i _ => packed_lt 8 q _ (fit i)
      rw [slice_eq (by omega) _ _ _ whole (by omega)]
      exact pack_congr _ _ (fun i _ => lane_word 8 q _ (fit i) hc)
    · exact HistBank.column_eq row (by omega) hc lo hi (fun i _ => fit i)

noncomputable def fromBand {q d t : ℕ} {f : ℕ → ℕ} (hq : 9 ≤ q ∧ q ≤ 58)
    (hg : ∀ j, e q (j+1) - e q j ≤ 250*q) (a : SharedBand.Block (8+d) f)
    (h : ∀ i, f i = e q (startBinAt q t+i)) (fits : ncycles q a.width ≤ 256)
    (num : {x : ℕ // x = Nat.mul (bandWord q a) 1}) : Block q d t := by
  have gap (i : ℕ) (_ : i < 2^(8+d)) : f (i+1)-f i ≤ 250*q := by
    rw [h, h]
    simpa only [Nat.add_assoc] using hg (startBinAt q t+i)
  refine packedBlock (by omega) num.val ?_
  rw [num.property.trans (Nat.mul_one _), bandWord_eq hq a fits gap]
  exact pack_congr _ _ (fun i _ => pack_congr 8 q (bandCell_eq h i))

/- For the two grids with period 2q, fold the high q residue columns
   into the low q before caching the matrix. -/
private theorem twoResidues {q c : ℕ} (hc : c < q) (x : ℕ) :
    Nat.mod x q = c ↔ Nat.mod x (2*q) = c ∨ Nat.mod x (2*q) = q+c := by
  change x % q = c ↔ x % (2*q) = c ∨ x % (2*q) = q+c
  have bound := Nat.mod_lt x (by omega : 0 < 2*q)
  rw [← Nat.mod_mod_of_dvd x (show q ∣ 2*q from dvd_mul_left _ _)]
  by_cases lo : x % (2*q) < q
  · rw [Nat.mod_eq_of_lt lo]
    omega
  · have rem : x % (2*q) - q < q := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt lo), Nat.mod_eq_of_lt rem]
    omega

private theorem sumTwoCells {q c : ℕ} (hc : c < q) (s n : ℕ) :
    countCell (2*q) s n c + countCell (2*q) s n (q+c) = countCell q s n c := by
  let set := active s n
  let byClass := fun b => set.filter (fun i => Nat.mod (s+i+1) (2*q) = b)
  have disj : Disjoint (byClass c) (byClass (q+c)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_filter.mp hi).2
    have k := (Finset.mem_filter.mp hj).2
    omega
  change (byClass c).card + (byClass (q+c)).card = _
  rw [← Finset.card_union_of_disjoint disj]
  unfold countCell
  apply congrArg Finset.card
  ext i
  simp only [byClass, set, Finset.mem_union, Finset.mem_filter, twoResidues hc, and_or_left]

private theorem foldHalves {q : ℕ} (r : ℕ → ℕ) (fit : Fits 8 (2*q) r) :
    let v := packed 8 (2*q) r
    Nat.mod (v >>> 0) (2^(8*q)) + Nat.mod (v >>> (8*q)) (2^(8*q)) =
      packed 8 q (fun c => r c + r (q+c)) := by
  have first := (split_word 8 q q r (fun i hi => fit i (by omega))).1
  have last := (split_word 8 q q r (fun i hi => fit i (by omega))).2
  have small := packed_lt 8 q (fun c => r (q+c)) (fun c hc => fit _ (by omega))
  rw [Nat.one_shiftLeft] at first
  dsimp only [Nat.shiftRight_zero]
  rw [show 2*q = q+q by omega, first, last, small_mod small, pack_add]

def doubleBandWord {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  let x := bandWord (2*q) a
  let n := 1 <<< g
  let w := 8*(2*q)
  compact g w (8*q) (slice w n 0 (8*q) x + slice w n (8*q) (8*q) x)

noncomputable def fromDoubleBand {q d t : ℕ} {f : ℕ → ℕ} (hq : 9 ≤ 2*q ∧ 2*q ≤ 58)
    (hg : ∀ j, e q (j+1) - e q j ≤ 250*(2*q)) (a : SharedBand.Block (8+d) f)
    (h : ∀ i, f i = e q (startBinAt q t+i)) (fits : ncycles (2*q) a.width ≤ 256)
    (num : {x : ℕ // x = Nat.mul (doubleBandWord q a) 1}) : Block q d t := by
  let g := 8+d
  let r := fun i => countCell (2*q) (f i) (f (i+1)-f i)
  let rows := fun i => packed 8 (2*q) (r i)
  have gap (i : ℕ) (_ : i < 2^g) : f (i+1)-f i ≤ 250*(2*q) := by
    rw [h, h]
    simpa only [Nat.add_assoc] using hg (startBinAt q t+i)
  have fit (i : ℕ) (hi : i < 2^g) : Fits 8 (2*q) (r i) :=
    fun c _ => (count_cap (by omega : 0 < 2*q) (gap i hi) _ c).trans_lt (by decide)
  have whole : Fits (8*(2*q)) (2^g) rows := fun i hi => packed_lt _ _ _ (fit i hi)
  have ok (i : ℕ) (hi : i < 2^g) :
      Nat.mod (rows i >>> 0) (2^(8*q)) + Nat.mod (rows i >>> (8*q)) (2^(8*q)) =
        rowSpec q (startBinAt q t+i) := by
    refine (foldHalves (r i) (fit i hi)).trans (pack_congr 8 q ?_)
    intro c hc
    exact (sumTwoCells hc _ _).trans (bandCell_eq h i c hc)
  refine packedBlock (by omega) num.val ?_
  rw [num.property.trans (Nat.mul_one _), doubleBandWord, Nat.one_shiftLeft, bandWord_eq hq a fits gap]
  rw [slice_eq (by omega) 0 (8*q) rows whole (by omega),
      slice_eq (by omega) (8*q) (8*q) rows whole (by omega), pack_add, pack_congr _ _ ok]
  apply compact_eq _ _ _ (by omega) (by omega)
  intro i _
  exact packed_lt 8 q _ (fun b hb => (hist_le (by omega : 3 ≤ q) hb _).trans_lt (by decide))

end AP3361.PrimeHist
end

section
namespace AP3361.PrimeHist

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.HistSieve
open PrimePowerAP.SharedBand (ncycles)
open AP3361.PrimeGeometry
/- Each finer residue class is a subset of its parent. The byte bound
   for the final histogram therefore applies at both intermediate widths. -/
private theorem twiceFits {q s n : ℕ} (fit : Fits 8 q (countCell q s n)) :
    Fits 8 (2*q) (countCell (2*q) s n) := by
  intro c hc
  by_cases low : c < q
  · have h := AP3361.PrimeHist.sumTwoCells low s n
    exact (Nat.le_add_right _ _).trans_lt (h.trans_lt (fit c low))
  · have small : c-q < q := by omega
    have h := AP3361.PrimeHist.sumTwoCells small s n
    rw [show q+(c-q)=c by omega] at h
    exact (Nat.le_add_left _ _).trans_lt (h.trans_lt (fit _ small))

private def halveRows (g q x : ℕ) :=
  let n := 1 <<< g
  let w := 8*(2*q)
  compact g w (8*q) (slice w n 0 (8*q) x + slice w n (8*q) (8*q) x)

private theorem halveRows_eq {g q : ℕ} (hq : 0 < q) (f : ℕ → ℕ)
    (fit : ∀ i < 2^g, Fits 8 q (countCell q (f i) (f (i+1)-f i))) :
    halveRows g q (packed (8*(2*q)) (2^g)
      (fun i => packed 8 (2*q) (countCell (2*q) (f i) (f (i+1)-f i)))) =
      packed (8*q) (2^g) (fun i => packed 8 q (countCell q (f i) (f (i+1)-f i))) := by
  let r := fun i => countCell (2*q) (f i) (f (i+1)-f i)
  let rows := fun i => packed 8 (2*q) (r i)
  have whole : Fits (8*(2*q)) (2^g) rows :=
    fun i hi => packed_lt _ _ _ (twiceFits (fit i hi))
  have ok (i : ℕ) (hi : i < 2^g) :
      Nat.mod (rows i >>> 0) (2^(8*q)) + Nat.mod (rows i >>> (8*q)) (2^(8*q)) =
        packed 8 q (countCell q (f i) (f (i+1)-f i)) :=
    (AP3361.PrimeHist.foldHalves (r i) (twiceFits (fit i hi))).trans
      (pack_congr 8 q (fun _ hc => AP3361.PrimeHist.sumTwoCells hc _ _))
  rw [halveRows, Nat.one_shiftLeft, slice_eq (by omega) 0 (8*q) rows whole (by omega),
      slice_eq (by omega) (8*q) (8*q) rows whole (by omega), pack_add, pack_congr _ _ ok]
  exact compact_eq _ _ _ (by omega) (by omega) _ (fun i hi => packed_lt _ _ _ (fit i hi))

def fourBandWord {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : SharedBand.Block g f) :=
  halveRows g q (halveRows g (2*q) (bandWord (4*q) a))

noncomputable def fromFourBand {q d t : ℕ} {f : ℕ → ℕ} (hq : 9 ≤ 4*q ∧ 4*q ≤ 58)
    (hg : ∀ j, e q (j+1) - e q j ≤ 250*(4*q)) (a : SharedBand.Block (8+d) f)
    (h : ∀ i, f i = e q (startBinAt q t+i)) (fits : ncycles (4*q) a.width ≤ 256)
    (num : {x : ℕ // x = Nat.mul (fourBandWord q a) 1}) : Block q d t := by
  have gap (i : ℕ) (_ : i < 2^(8+d)) : f (i+1)-f i ≤ 250*(4*q) := by
    rw [h, h]
    simpa only [Nat.add_assoc] using hg (startBinAt q t+i)
  have fit (i : ℕ) (_ : i < 2^(8+d)) : Fits 8 q (countCell q (f i) (f (i+1)-f i)) := by
    intro c hc
    rw [AP3361.PrimeHist.bandCell_eq h i c hc]
    exact (hist_le (by omega : 3 ≤ q) hc _).trans_lt (by decide)
  refine AP3361.PrimeHist.packedBlock (by omega) num.val ?_
  rw [num.property.trans (Nat.mul_one _), fourBandWord, bandWord_eq hq a fits gap,
      show 4*q = 2*(2*q) by omega,
      halveRows_eq (by omega : 0 < 2*q) f (fun i hi => twiceFits (fit i hi)),
      halveRows_eq (by omega : 0 < q) f fit]
  exact pack_congr _ _ (fun i _ => pack_congr 8 q (AP3361.PrimeHist.bandCell_eq h i))

end AP3361.PrimeHist
end

section
namespace AP3361.PrimeBands
open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SharedBand (Block Cache flagWord gaps value)
open AP3361.PrimeGeometry AP3361.PrimeTiles

def checked (q t : ℕ) :=
  let j := startBinAt q t
  if capBin q < j then true else passes q j

def tile (q t : ℕ) :=
  let j := startBinAt q t
  if capBin q < j then ones 96 256 * bound else compact 8 384 96 (cuts q j)

theorem tile_eq (q t : ℕ) (ok : checked q t=true) :
    tile q t=packed 96 256 (fun i => e q (startBinAt q t+i)) := by
  by_cases h : capBin q < startBinAt q t
  · simp only [tile,if_pos h,constant_eq 96 256 bound (by decide)]
    exact pack_congr _ _ fun i _ => (e_dead (q:=q) (j:=startBinAt q t+i) (by omega)).symm
  · simp only [checked,tile,if_neg h] at ok ⊢
    rw [cuts_eq (le_of_not_gt h) ok]
    exact compact_eq 8 384 96 (by decide) (by decide) _
      (fun i _ => (min_le_left _ _ : e q (startBinAt q t+i) ≤ bound).trans_lt (by decide))

def collect (q : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0,t => (checked q t,tile q t)
  | k+1,t =>
    let n := 1 <<< k
    let l := collect q k t
    let u := collect q k (t+n)
    (l.1 && u.1,l.2 + (u.2 <<< (96*(256*n))))

theorem collect_eq (q : ℕ) (k t : ℕ)
    (ok : (collect q k t).1=true) : (collect q k t).2 =
    packed 96 (256*2^k) (fun i => e q (startBinAt q t+i)) := by
  induction k generalizing t with
  | zero => simpa only [collect,pow_zero,Nat.mul_one] using tile_eq q t ok
  | succ k ih =>
    simp only [collect,Nat.one_shiftLeft,Bool.and_eq_true_iff] at ok ⊢
    rw [ih t ok.1,ih _ ok.2,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^96)^(256*2^k))]
    have dim : 256*2^(k+1)=256*2^k+256*2^k := by ring
    have ix (i : ℕ) : startBinAt q (t+2^k)+i=startBinAt q t+(256*2^k+i) := by unfold startBinAt; ring
    simp only [dim,ix]; exact (Packing.split _ _ _ _).symm

def wordWidth (q last : ℕ) :=
  let v := last/(rate q:ℕ)
  max 96 (v+v/256+54)
def endValue (q : ℕ) (k t : ℕ) :=
  tile q (t+(1 <<< k)) &&& ((1 <<< 96)-1)
def valid (q : ℕ) (k t edges : ℕ) :=
  let last := endValue q k t
  let w := wordWidth q last
  (collect q k t).1 && checked q (t+(1 <<< k)) && Nat.ble w (2^14) &&
    SieveBank.fitsBand (8+k) w (gaps (8+k) edges last)

private theorem shift_cuts (g : ℕ) (f : ℕ→ℕ) (fit : ∀ i<2^g, f i<2^96) :
    SieveBank.nextCuts g (packed 96 (2^g) f) (f (2^g))=packed 96 (2^g) (fun i => f (i+1)) := by
  let n := 2^g-1
  have dim : 2^g=n+1 := by dsimp [n]; have := Nat.two_pow_pos g; omega
  have split := (split_word 96 1 n f (fun i hi => fit i (by omega))).2
  have idx (i : ℕ) : 1+i=i+1 := by omega
  rw [Nat.add_comm 1 n,← dim] at split
  simp only [Nat.mul_one,idx] at split
  rw [SieveBank.nextCuts,Nat.one_shiftLeft,split,Nat.shiftLeft_eq,pow_mul]
  conv_rhs => rw [dim]
  change packed 96 n (fun i => f (i+1))+f (2^g)*(2^96)^n=_
  rw [show packed 96 (n+1) (fun i => f (i+1)) =
    packed 96 n (fun i => f (i+1))+f (n+1)*(2^96)^n from sum_range_succ ..,← dim]

noncomputable def input {q k t : ℕ}
    (ec : Cache (collect q k t).2)
    (bc : Cache (flagWord (8+k) (wordWidth q (endValue q k t)) ec.val (endValue q k t)))
    (ok : valid q k t ec.val=true) : Block (8+k) (fun i => e q (startBinAt q t+i)) := by
  let g := 8+k
  let j := startBinAt q t
  let n := 2^g
  let f := fun i => e q (j+i)
  let delta := fun i => f (i+1)-f i
  let w := wordWidth q (endValue q k t)
  have size : 2^(8+k)=256*2^k := by rw [pow_add]; rfl
  have wp : 96 ≤ w := le_max_left ..
  have fsm (i : ℕ) : f i ≤ bound := min_le_left _ _
  have fit (i : ℕ) : f i<2^96 := (fsm i).trans_lt (by decide)
  have mon (i : ℕ) : f i ≤ f (i+1) := e_mono q (by omega)
  simp only [valid,Bool.and_eq_true_iff,Nat.ble_eq] at ok
  obtain ⟨⟨⟨h0,h1⟩,ws⟩,sp⟩ := ok
  have ed : ec.val=packed 96 n f := by
    rw [value,collect_eq q k t h0]; dsimp [n,g,j]; rw [size]
  have tail : endValue q k t=f n := by
    let next := t+(1 <<< k)
    let F := fun i => e q (startBinAt q next+i)
    have clean : tile q next=packed 96 256 F := tile_eq q next h1
    have H : Nat.mod (packed 96 256 F) (1 <<< 96)=F 0 := LaneTools.first F
      (fun i (_:i<256) => (min_le_left _ _ : e q (startBinAt q next+i) ≤ bound).trans_lt
        (by decide : bound<2^96)) (by decide : 0<256)
    have ix : startBinAt q next=j+n := by
      dsimp [next,n,g,j,startBinAt]; rw [Nat.one_shiftLeft,size]; ring
    calc
      _ = Nat.mod (tile q next) (1 <<< 96) := mask_mod _ _
      _ = F 0 := (congrArg (fun x => Nat.mod x (1 <<< 96)) clean).trans H
      _ = _ := by dsimp only [F,f]; rw [Nat.add_zero,ix]
  have gw : gaps g ec.val (endValue q k t)=packed 96 n delta := by
    have next := (congrArg₂ (SieveBank.nextCuts g) ed tail).trans (shift_cuts g f (fun i _=>fit i))
    exact (congrArg₂ Nat.sub next ed).trans (pack_sub 96 n _ _ (fun i _=>mon i))
  have cap (i : ℕ) (hi : i<n) : delta i+49 ≤ w := by
    change SieveBank.fitsBand g w (gaps g ec.val (endValue q k t))=true at sp
    rw [gw] at sp
    simp only [SieveBank.fitsBand,Nat.one_shiftLeft,beq_iff_eq] at sp
    change ((ones 96 n*2^95+ones 96 n*(w-49)-packed 96 n delta) &&& _)=_ at sp
    rw [constant_eq 96 n (w-49) (by decide)] at sp
    change w ≤ 2^14 at ws
    have v := tagged_le (by decide : 0<96) delta (fun _ => w-49)
      (fun j _ => (Nat.sub_le _ _).trans_lt ((fsm (j+1)).trans_lt (by decide)))
      (fun _ _ => by omega) sp hi
    omega
  refine ⟨w,ec.val,endValue q k t,bc.val,wp,fun i _=>mon i,fun i _=>fsm i,cap,ed,tail,?_⟩
  rw [value,flagWord]
  change SieveBank.bits g w ec.val 0 (gaps g ec.val (endValue q k t))=_
  rw [gw,ed]
  have z : 0=packed 96 n (fun _ => 0) := by simp [packed,word]
  exact (congrArg (fun v => SieveBank.bits g w (packed 96 n f) v (packed 96 n delta)) z).trans
    (SieveBank.bits_eq wp g f (fun _=>0) delta (fun i _=>fsm i) (fun _ _=>by decide)
      cap ws (fun _ _=>Nat.zero_le _))

end AP3361.PrimeBands
end

section
namespace AP3361.PrimeBands

open PrimePowerAP.SharedBand (ncycles Cache)
open AP3361.PrimeHist (Block fromDoubleBand fromFourBand doubleBandWord fourBandWord)
open AP3361.PrimeGeometry (e gap)

private def exactValue (n : ℕ) : Cache n := ⟨n, (Nat.mul_one _).symm⟩

noncomputable def tiles (q d t : ℕ) (ok : valid q d t (collect q d t).2 = true) :=
  input (q := q) (k := d) (t := t) (exactValue _) (exactValue _) ok

private theorem gap3 (j : ℕ) : e 3 (j+1) - e 3 j ≤ 250 * (4*3) :=
  (gap (q := 3) (by decide) j).trans (by decide)

private theorem gap5 (j : ℕ) : e 5 (j+1) - e 5 j ≤ 250 * (2*5) :=
  (gap (q := 5) (by decide) j).trans (by decide)

noncomputable def dense3 {d t : ℕ}
    (ok : valid 3 d t (collect 3 d t).2 = true)
    (fit : ncycles 12 (tiles 3 d t ok).width ≤ 256)
    (v : Cache (fourBandWord 3 (tiles 3 d t ok))) : Block 3 d t :=
  fromFourBand (by decide) gap3 (tiles 3 d t ok) (fun _ => rfl) fit v

noncomputable def dense5 {d t : ℕ}
    (ok : valid 5 d t (collect 5 d t).2 = true)
    (fit : ncycles 10 (tiles 5 d t ok).width ≤ 256)
    (v : Cache (doubleBandWord 5 (tiles 5 d t ok))) : Block 5 d t :=
  fromDoubleBand (by decide) gap5 (tiles 5 d t ok) (fun _ => rfl) fit v

end AP3361.PrimeBands
end
