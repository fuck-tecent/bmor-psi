import Mathlib

/- The computation uses one byte per shift. All additions below are proved
   carry-free in the range used for the certificate. -/
namespace Orbit
open Finset
abbrev F := ZMod 401
instance : Fact (Nat.Prime 401) := ⟨by norm_num⟩

def byte (x i : ℕ) := (x >>> (8*i)) % 256

lemma byte_div (x i : ℕ) : byte x i = x / 256^i % 256 := by
  rw [byte,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

lemma byte_shift (x i j : ℕ) : byte (x >>> (8*j)) i = byte x (j+i) := by
  rw [byte,byte,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add, mul_add]

lemma byte_or (x y i : ℕ) : byte (x ||| y) i = byte x i ||| byte y i := by
  have h : (x ||| y) >>> (8*i) = (x >>> (8*i)) ||| (y >>> (8*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight,Nat.testBit_or]
  unfold byte
  rw [h]
  exact Nat.or_mod_two_pow (n:=8)

lemma byte_and (x y i : ℕ) : byte (x &&& y) i = byte x i &&& byte y i := by
  have h : (x &&& y) >>> (8*i) = (x >>> (8*i)) &&& (y >>> (8*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_shiftRight,Nat.testBit_and]
  unfold byte
  rw [h]
  exact Nat.and_mod_two_pow (n:=8)

lemma byte_add (x y i : ℕ) (h : ∀ j ≤ i, byte x j + byte y j < 256) :
    byte (x+y) i = byte x i + byte y i := by
  simp only [byte_div] at *
  have div (j : ℕ) (hj : j ≤ i) : (x+y) / 256^j = x / 256^j + y / 256^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega)]
      rw [Nat.add_div (by decide : 0 < 256), ite_eq_right (not_le.mpr (h j (by omega))),add_zero]
  rw [div i le_rfl, Nat.add_mod_of_add_mod_lt (h i le_rfl)]

def row (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => row f n + f n

lemma byte_row (f : ℕ → ℕ) (n i : ℕ) (h : ∀ j ≤ i, ∑ k ∈ range n, byte (f k) j < 256) :
    byte (row f n) i = ∑ k ∈ range n, byte (f k) i := by
  induction n generalizing i with
  | zero => simp [row, byte_div]
  | succ n ih =>
    simp only [sum_range_succ] at h
    have h' (j : ℕ) (hj : j ≤ i) : byte (row f n) j = ∑ k ∈ range n, byte (f k) j :=
      ih j fun l hl => lt_of_le_of_lt (Nat.le_add_right _ _) (h l (hl.trans hj))
    rw [row,sum_range_succ,byte_add _ _ _ (fun j hj => by rw [h' j hj]; exact h j hj),h' i le_rfl]

def pack (n : ℕ) (f : ℕ → ℕ) := row (fun k => 256^k * f k) n

lemma byte_pack (n : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < 256) (i : ℕ) (hi : i < n) :
    byte (pack n f) i = f i := by
  have single (j k : ℕ) : byte (256^k * f k) j = if j = k then f k else 0 := by
    rw [byte_div]
    rcases lt_trichotomy j k with h|h|h
    · rw [ite_eq_right h.ne]
      have e : 256^j * 256 ∣ 256^k * f k :=
        dvd_mul_of_dvd_left (by rw [← pow_succ];exact Nat.pow_dvd_pow _ h) _
      rw [← Nat.mod_mul_right_div_self,Nat.mod_eq_zero_of_dvd e,Nat.zero_div]
    · subst k
      rw [ite_eq_left rfl,Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt (hf j)]
    · rw [ite_eq_right h.ne']
      have e : 256^k * f k < 256^j :=
        (Nat.mul_lt_mul_of_pos_left (hf k) (by positivity)).trans_le
          (by rw [← pow_succ];exact Nat.pow_le_pow_right (by decide) h)
      rw [Nat.div_eq_of_lt e]
  unfold pack
  rw [byte_row]
  · simp only [single,sum_ite_eq_of_mem _ _ _ (mem_range.mpr hi)]
  · intro j hj
    simp only [single,sum_ite_eq_of_mem _ _ _ (mem_range.mpr (hj.trans_lt hi))]
    exact hf j

def base (a : ℕ) := pack 1203 fun i => if (a * i) % 401 < 41 then 1 else 0

def mask (a s : ℕ) := base a >>> (8*(401-s))

def arc (a s : F) := Finset.univ.filter fun x : F => (a*(x-s)).val < 41

def models (x : ℕ) (U : Finset F) :=
  ∀ i < 802, byte x i = if (i : F) ∈ U then 1 else 0

lemma mask_models (a s : ℕ) (hs : s < 401) : models (mask a s) (arc a s) := by
  intro i hi
  unfold mask base
  rw [byte_shift,byte_pack _ _ (by intro k;split <;> decide) _ (by omega)]
  have eq : ((401-s+i : ℕ) : F) = (i : F) - (s : F) := by
    rw [Nat.cast_add,Nat.cast_sub (by omega : s ≤ 401),show ((401 : ℕ) : F) = 0 by decide]
    abel
  have hh : (a * (401-s+i)) % 401 = ((a : F) * ((i : F) - (s : F))).val := by
    rw [← eq,← Nat.cast_mul,ZMod.val_natCast]
  simp only [hh,arc,mem_filter,mem_univ,true_and]

lemma union_models {x y : ℕ} {U V : Finset F} (a : models x U) (b : models y V) :
    models (x ||| y) (U ∪ V) := by
  intro i hi
  rw [byte_or,a i hi,b i hi]
  by_cases hu : (i : F) ∈ U <;> by_cases hv : (i : F) ∈ V <;> simp [hu,hv]

def hits (x b : ℕ) := row (fun k => x >>> (8*((b*k) % 401))) 41

lemma hits_ok {x : ℕ} {U : Finset F} (hx : models x U) (a : F) (ha : a ≠ 0) (s : F) :
    byte (hits x (a⁻¹).val) s.val = (U ∩ arc a s).card := by
  let z (k : ℕ) : F := a⁻¹ * (k : F) + s
  have term (j k : ℕ) (hj : j < 401) :
      byte (x >>> (8*(((a⁻¹).val*k) % 401))) j =
        if a⁻¹ * (k : F) + (j : F) ∈ U then 1 else 0 := by
    rw [byte_shift,hx _ (by have := Nat.mod_lt ((a⁻¹).val*k) (by decide : 0 < 401); omega)]
    have ee : ((((a⁻¹).val * k) % 401 : ℕ) : F) = a⁻¹ * (k : F) := by
      rw [ZMod.natCast_mod, Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [Nat.cast_add,ee]
  unfold hits
  rw [byte_row]
  · have eq : ∀ k, byte (x >>> (8*(((a⁻¹).val*k) % 401))) s.val =
        if z k ∈ U then 1 else 0 := fun k => by
          rw [term _ _ s.val_lt,ZMod.natCast_zmod_val]
    simp only [eq,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    refine Finset.card_bij (fun k _ => z k) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk,hz⟩ := mem_filter.mp hk
      have hk' := mem_range.mp hk
      refine mem_inter.mpr ⟨hz, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      unfold z
      rw [add_sub_cancel_right,mul_inv_cancel_left₀ ha,ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : k < 401)]
      exact hk'
    · intro k hk l hl e
      have h1 := mem_range.mp (mem_filter.mp hk).1
      have h2 := mem_range.mp (mem_filter.mp hl).1
      have h3 := congrArg ZMod.val (mul_left_cancel₀ (inv_ne_zero ha) (add_right_cancel e))
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : k < 401),
        Nat.mod_eq_of_lt (by omega : l < 401)] at h3
      exact h3
    · intro y hy
      obtain ⟨hu,hv⟩ := mem_inter.mp hy
      have eq : z (a * (y - s)).val = y := by
        unfold z
        rw [ZMod.natCast_zmod_val,inv_mul_cancel_left₀ ha,sub_add_cancel]
      exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hv).2,eq.symm ▸ hu⟩,eq⟩
  · intro j hj
    have h := hj.trans_lt s.val_lt
    calc
      _ ≤ ∑ _ ∈ range 41, (1 : ℕ) := sum_le_sum fun k _ => by rw [term _ _ h]; split <;> decide
      _ < 256 := by simp

def lo (f : F → ℕ) := (Finset.univ : Finset F).inf' ⟨0, mem_univ 0⟩ f

lemma lo_le (f : F → ℕ) (s : F) : lo f ≤ f s := Finset.inf'_le f (mem_univ _)
lemma le_lo {f : F → ℕ} {n : ℕ} (h : ∀ s, n ≤ f s) : n ≤ lo f :=
  Finset.le_inf' _ _ fun s _ => h s

def spread (c : ℕ) := ((256^401-1)/255)*c

lemma spread_pack (c : ℕ) : spread c = pack 401 (fun _ => c) := by
  have kk (n : ℕ) : 255 * pack n (fun _ => c) + c = 256^n * c := by
    unfold pack
    induction n with
    | zero => simp [row]
    | succ n ih => rw [row,pow_succ]; nlinarith
  unfold spread
  have e : 255 * ((256^401-1)/255) + 1 = 256^401 := by decide +kernel
  have h1 := congrArg (fun x => x*c) e
  nlinarith [kk 401]

def lower (x b m : ℕ) : Bool :=
  m ≤ 128 && ((hits x b + spread (128-m)) &&& spread 128) == spread 128

lemma lower_ok {x : ℕ} {U : Finset F} (hx : models x U) {a : F} (ha : a ≠ 0) {m : ℕ}
    (h : lower x (a⁻¹).val m = true) : m ≤ lo (fun s => (U ∩ arc a s).card) := by
  simp only [lower,spread_pack,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  apply le_lo
  intro s
  have h1 := h.1
  have h2 := congrArg (fun t => byte t s.val) h.2
  rw [byte_and,byte_pack _ _ (by intro;decide) _ s.val_lt] at h2
  have h3 : 128 ≤ byte (hits x (a⁻¹).val + pack 401 (fun _ => 128-m)) s.val :=
    h2.ge.trans Nat.and_le_left
  rw [byte_add,byte_pack _ _ (by intro;omega) _ s.val_lt,hits_ok hx a ha] at h3
  · omega
  · intro j hj
    have hlt : j < 401 := hj.trans_lt s.val_lt
    rw [byte_pack _ _ (by intro;omega) _ hlt]
    have q := hits_ok hx a ha (j : F)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hlt] at q
    rw [q]
    have card : (arc a (j : F)).card ≤ 41 := by
      have eq : arc a (j : F) ⊆ (range 41).image (fun k : ℕ => a⁻¹*(k : F)+(j : F)) := by
        intro y hy
        exact mem_image.mpr ⟨(a*(y-(j:F))).val,mem_range.mpr (mem_filter.mp hy).2,by
          rw [ZMod.natCast_zmod_val,inv_mul_cancel_left₀ ha,sub_add_cancel]⟩
      exact (card_le_card eq).trans (card_image_le.trans (by simp))
    have q' := (card_le_card (show U ∩ arc a (j : F) ⊆ arc a (j : F) from inter_subset_right)).trans card
    omega
def score : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
      ∑ r : Fin 11, if r = i ∨ r = j then 0 else
        if v i = v j ∨ v i = -v j then
          18 * lo (fun h => (arc (v i) 0 ∩ arc (v r) h).card)
        else lo (fun s =>
          let U := arc (v i) 0 ∪ arc (v j) s
          (arc (v i) 0 ∩ arc (v j) s).card +
            9 * lo (fun h => (U ∩ arc (v r) h).card))

def joint : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
      lo (fun s =>
        let U := arc (v i) 0 ∪ arc (v j) s
        (arc (v i) 0 ∩ arc (v j) s).card +
          ∑ r : Fin 11, if r = i ∨ r = j then 0 else
            lo (fun h => (U ∩ arc (v r) h).card))

def sample : Fin 11 → ZMod 401 := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]

abbrev Idx := Fin 11

def vel : Idx → ℕ := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]
def inv : Idx → ℕ := ![351, 361, 381, 43, 313, 6, 93, 330, 111, 263, 51]

theorem facts : (∀ i, (vel i : F) = sample i ∧ sample i ≠ 0 ∧ inv i = ((sample i)⁻¹).val) ∧
    (∀ i j, i ≠ j → sample i ≠ sample j ∧ sample i ≠ -sample j) := by decide +kernel

def digits : Idx → ℕ :=
  ![0x405050505040504050405040505050505040505050505040504050405040505050505040505050505040504040405040505040404040505050405040505050405040505040404040505050405040505050405040505050405040505050304030505050405040505050405040505050405040505050404040405050405040505050405040505050404040405050405040404050405050505050405050505050405040504050405050505050405050505050405040504050405050505040405050505040405040505050505040405040505040505050505040505050505040405050505040504050405040505050505040505050504040504050405050505050504050505050505050505050505050505040504050505050505050505050505050505040504050404050405040505050505050505050505050505050405040505050505050505050505050505050405050505050504050405040405050505040505050505040504050405040505050504040505050505040505050505040505040504040505050505040504040505050504,
    0x606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606060606,
    0x707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707,
    0x303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303,
    0x505060606050605050606050605050606050606050506050606060506050605060506050605050506050605050606050606050606050606060506060606060506060606060506060606060606050606060606050606060606050606060606060606060506060606060506060606060506060606060606050606060606050606060606050606060506060506060506060505060506050505060506050605060506050606060506050506060506060505060506060505060506060605050506060606050506060606050506060606060506060606060506060606060506060605060506060605060606050605060606050606060506050506060506060505060505060505060605060505050605060505050606060505050606060505060605060505060505060505060505060505060506060505060606050505060606050505060506050505060506060505060505060505060605060605050605060606050606060506050606060506060605060506060605060606060605060606060605060606060605050606060605050606060605,
    0x0,
    0x606060607070606060606070606060606070606060606070606060606070606060606060606060606060606060606060707060606060707060606060707060606060707060606060707060606060607060606060607060606060607060606060607060606060607060606060607060606060607070606060607070606060607070606060607070606060607070606060606060606060606060606060606060706060606060706060606060706060606060706060606060707060606060607060606060607060606060607060606060607060606060607060606060607060606060607070606060606070606060606070606060606070606060606070606060606060606060606060606060606060706060606060706060606060706060606060706060606060707060606060607060606060607060606060607060606060607060606060606060606060606060606060606070606060606070606060606070606060606070606060606070706060606060706060606060706060606060706060606060706060606060706060606060706,
    0x606050505050506050605050506050605050506050505050506050506050506050506050506050506050506050506050506050506050506050506050506060506050506060506050505050506060505050506060505050506050505050506050505050506050505050606050505050606050505050506050606050506050606050506050506050506050506050506050506050506050506050506050506050506050506050505050506050505060506050505060506050505050506060505050506060505050506050505050506050605050506050605050606050605050606050605050506050606050506050606050506050606050506050606050506050606050506050606050506050606050506050606050505050606050505060606050505060606050505050606060505050606060505050606050505050606050605050606050605050606050605050606050605050606050605050606050605050606050605050606050605050506050606050506050606050506050605050506050605050505050605050505060605050505,
    0x0,
    0x505050505050505050505050505050506050505050506050505050606050505050606050505050505050506050505050506050505050506050505060506050505050505050505050505050505050505050505050505060605050505050606060505050505060605050505050505050505050505050505050505050505050506050605050506050505050506050505050506050505050505050506060505050506060505050506050505050506050505050505050505050505050505050505050505050505060505050505050506060505050505060605050505050505050505050505050505050505060505050506060605050505060505050505050505050505050505050505050506060505050506060505050506050505050506050505050505050505050505050505050505050505050605050505050605050505060605050505060605050505050505050505050505050505050505060505050506060605050505060505050505050505050505050505050505050506060505050505060605050505050505060505050505050505,
    0x505050506050505050505050505050505050505050505050505050505050505050505050505050505050505050505050506050505050506050505050506050505050506050506050506050506050506050506050506050506050506050506050506050506050506050506050506050506050506050506050506050505050506050505050506050505050506050505050505050505050505050505050505050505050505050505050505050505050505050505050505050506050505050506050505050506050505050506050505050506050505050506050505050506050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050605050505050605050505050605050505050605050505050605050505050605]

def targets : Idx → ℕ := ![31,57,66,30,48,0,57,49,0,48,48]

def d (i j : Idx) (s : ℕ) := byte (hits (mask (vel i) 0) (inv j)) s

def u (i j : Idx) (s : ℕ) := mask (vel i) 0 ||| mask (vel j) s

def check (s : ℕ) : Bool :=
  let D := d 5 8 s
  let U := u 5 8 s
  let m := fun r => byte (digits r) s
  decide ((∀ r : Idx,
    if r = 5 ∨ r = 8 then m r = 0 ∧ targets r = 0 else
      lower U (inv r) (m r) = true ∧ targets r ≤ D + 9 * m r) ∧
    50 ≤ D + ∑ r, m r)

/-- For each unordered pair the first slot chooses the joint shift, then
    each runner has three slots for the joint witness and its two separate shifts. -/
def bank : Idx → Idx → ℕ :=
  ![![0, 0x20806689c00c635181a728506d31cc10619b0b06c6c96710141c1e04606c1000000000000009c, 0x13c06823e40cd59c91a7304234a8f65961820d06c6c9194f390418800000003c0c0f000000058, 0x26414991c028709c852725916464c80763a78565427824b4000000176145d9802860000000014, 0x1400152ce414fa6b0067537052d9bc019d8201e3a000000030008519c01c1b38036f000000006, 0x20e08849c4103f71822ba270146586d07a8000000c440ac2e30538f0408c103c116e00000000a, 0x26401995dc0e3f20056d9360498c0000000e81c6c5381db29506a554e012b5e01e4200000000d, 0xe0635b1c0ea38381a720000001866d530280c084b020dc30038523e06855bc0d5a00000000a, 0xd602b21c41a7d00000006b030e1ea0bc62782a08408252c302033a8c0dc10401a1a000000042, 0x740cb280000008380e106c0a46c9e117a9b0309e538b8c49506576de0c0e5b8189200000004a, 0x41c0d07be9d6faa20087c9e687a8e0483a4b0194e30030c01e07b71cc1073000000008],
    ![0, 0, 0x10a64072fc0f31b10f0ded202c0c4e056b57cf80662029894502d88000000000000039024e41d, 0x1ff454395e8a5d4bd14df72a2c8a4f4593d3c1b274003e2800000000b4571000000098d15c210, 0x2ca0c6b55c16e15b032754a063f64e147f4b8197400000016d02cde620cb68000000898329e17, 0x29e0593ae80eba5801600d302911ac06938000000402bae16d02ac30405c08000000b18300a0d, 0xba102e8184e42c589f1609080240000002704e45621418945285159a27ac80000000c09c8210, 0x15c093a2e883099c103100000001fe6a7f2bc14600a1b0cd6d04bd21209c08000000a804ac602, 0x1c25072e40c3500000012e0b39dfc057f0bc0d70768193b6d035170206a28000000250949425, 0x10a06428000000c401d352516ac1fc06c844011600f81e7b452bdb57207920000000c581a2752, 0x2dc1ab9268284b4a015edac357f1681a5c670f8196d06d14380dc10000000b1834e415],
    ![0, 0, 0, 0x920a2eb7c807d76828de31023e9240a10820149393088ec0000000000000158147c98828e430, 0x2c60ab1b3014cc5a029690e0363e7e0a9fb9014e4000000123018d400000046c151b8882a220a, 0x2100338b7d7cdf8a00d60d2023d41a03bb00000009300d7545041680000005b0076bb0829c0e8, 0x6a054cbcc1ab87a016b11502a2c0000000180a07894feae4c10a500000005b80b751b015340c, 0x3043b9cc1c01070b02ca40000000ba077e5340a5e49816384c210280000005c00e7ba281ec200, 0x29807a615804420000000d200af984010709c0830890fcff6b00cc40000000100370ab81ab007, 0x158124280000008a8b9dafb01bd6da0e75be85cd2311083d311fcc40000000185d6fba8b84006, 0x37c6adf9e80a7abe045281c2111334a67c891e225311acc40000002a40aa6c48171202],
    ![0, 0, 0, 0, 0x218465556808a3820096a58320b50e0260c5c675e000000000000026202bf13000c4b0808760b, 0x23415bfb382aeb8705484580a9d57415440000000428148c0000002e01530450644c7e024cc7a, 0xf80853a7c0d29a9019c6bc19af000000033c26c1a901c9400000028a16a28904691820dac033, 0x7a1208c201d7a36809c60000001bc0284854235e230408c00000025003539305a2f89009a210, 0x1c80c10de809080000001312ec50ba02205780e79c6a9a4e0000002500528930044cb08424e6b, 0xf8025380000003880a2467015a0ba0238974051728024da0000001b60213131464cb0809dca3, 0x1e00324bb004536a025e0ba016f174086b9daae760000001a4023e1304004a9005a212],
    ![0, 0, 0, 0, 0, 0x22a10a784c09548784042050e4b66a105b000000000000002b03480ea105330c20f46f9450e17, 0x1ee020b550037b8103c434a02d280000001c83c86000000120008fe4a123fa90243a30814c205, 0x18cb86848836ca500294000000010a055b54c0a1a00000005c05171ae05ab2700b413081e700a, 0x400480df4906700000004c06889ba046e890095d00000012002482ac0497a4809428386a0e9b, 0x2b2060b0000000c283e332d0c932e0116ec1426100000000ef00c819a1b7f3d0111104822be25, 0x29806135f014994a00930c616bd0580416000000120630ae5e0f0e98402440485b0802],
    ![0, 0, 0, 0, 0, 0, 0x1f2027fbe8097849809263d0110c0000000000000ab80aba2d0140f140dabaf404c379821e608, 0x29a02a3c4012154f80d6e0000001fa016f8000000598947d3d09c26c2015ad440369c487c3843, 0x222048ba0c092f0000000010110d4a04648000000ab88abb030240f0204bedb40969c4cc71228, 0x1c215738000000648259e3704926c0014c8000000c080d670904c0d760936b8c1259c48a7129b, 0x50dc38ac183afb5673da2c2e1898000000b1b4c65031993e82e1acda5c23fc4be712f9],
    ![0, 0, 0, 0, 0, 0, 0, 0x1ec079c8081f097381dbc00000000000001480e180b8e5b62b088ac2a075d8d42c36c5015d602, 0x1b402b68f0037000000018a00e3000000009002af3c806a04900a46d801b4aec0abb470111c05, 0x12602b9800000042055049f169ac00000024c2adfa8008562b0149a9e13a7834260da40099c13, 0x80299848047a7f038fc00000012404a0a5806962b008af06131ada41a35470069059],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0x900b544b0582500000000000002b0017e63c047c448d51c0a00d51a4128cdfc0922222108859, 0x2c856a58000000160631e0000000ac180763c32821b059e40a08029d6128cd402d41b502c0240, 0x41c0ca72f06db80000001c6015a914026a6c839669c00b8e5c058cdf80b69c28042823],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2440781800000000000013f28451b60676a6092800606dce9003da9c00778ad80e60a8925da18, 0x24406100000000fc1e8a9980a2ea4830775e0882048051219411212d81525a8802a230],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x94008de58070359002af93c0427678fc160c0144e78139e1540255a9001aa13],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def slot (i j : Idx) (k : ℕ) : ℕ := ((bank i j >>> (9*k)) % 512) % 401

def cnt (i j r : Idx) (s h : ℕ) := byte (hits (u i j s) (inv r)) h

def upper (i j : Idx) :=
  let sh := slot i j
  let x := sh 0
  let a := ∑ r : Idx, if r = i ∨ r = j then 0 else
    let s := sh (3*r.val+2)
    d i j s + 9 * cnt i j r s (sh (3*r.val+3))
  let b := d i j x + ∑ r : Idx, if r = i ∨ r = j then 0 else
    cnt i j r x (sh (3*r.val+1))
  decide (a ≤ 434 ∧ b ≤ 50)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
theorem all_upper : ∀ i j : Idx, i < j → upper i j = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 25000000 in
theorem all_lower : (List.range 401).all check = true := by decide +kernel

lemma maskV (i : Idx) (s : ℕ) (hs : s < 401) :
    models (mask (vel i) s) (arc (sample i) s) := by
  simpa only [(facts.1 i).1] using mask_models (vel i) s hs

lemma mask0 (i : Idx) : models (mask (vel i) 0) (arc (sample i) 0) := by
  simpa only [Nat.cast_zero] using maskV i 0 (by decide)

lemma modelsU (i j : Idx) (s : ℕ) (hs : s < 401) :
    models (u i j s) (arc (sample i) 0 ∪ arc (sample j) s) :=
  union_models (mask0 i) (maskV j s hs)

lemma d_ok (i j : Idx) (s : ℕ) (hs : s < 401) :
    d i j s = (arc (sample i) 0 ∩ arc (sample j) s).card := by
  have q := hits_ok (mask0 i) _ (facts.1 j).2.1 (s : F)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hs,← (facts.1 j).2.2] at q
  exact q

lemma cnt_ok (i j r : Idx) (s h : ℕ) (hs : s < 401) (hh : h < 401) :
    lo (fun a => ((arc (sample i) 0 ∪ arc (sample j) s) ∩ arc (sample r) a).card)
      ≤ cnt i j r s h := by
  have q := hits_ok (modelsU i j s hs) _ (facts.1 r).2.1 (h : F)
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hh,← (facts.1 r).2.2] at q
  exact (lo_le _ (h : F)).trans q.ge

lemma upper_ok (i j : Idx) (hij : i < j) (ok : upper i j = true) :
    score sample i j ≤ 434 ∧ joint sample i j ≤ 50 := by
  have hs (k : ℕ) : slot i j k < 401 := Nat.mod_lt _ (by decide)
  have hd := facts.2 i j hij.ne
  have hn : ¬ (sample i = sample j ∨ sample i = -sample j) := not_or.mpr hd
  simp only [upper,decide_eq_true_eq] at ok
  constructor
  · refine le_trans ?_ ok.1
    unfold score
    refine sum_le_sum ?_
    intro r _
    by_cases hr : r = i ∨ r = j
    · simp only [ite_eq_left hr,le_refl]
    simp only [ite_eq_right hr,ite_eq_right hn]
    refine (lo_le _ (slot i j (3*r.val+2) : F)).trans ?_
    rw [d_ok _ _ _ (hs _)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 (cnt_ok _ _ _ _ _ (hs _) (hs _))) _
  · refine le_trans ?_ ok.2
    unfold joint
    refine (lo_le _ (slot i j 0 : F)).trans ?_
    rw [d_ok _ _ _ (hs _)]
    refine Nat.add_le_add_left (sum_le_sum ?_) _
    intro r _
    by_cases hr : r = i ∨ r = j
    · simp only [ite_eq_left hr,le_refl]
    simp only [ite_eq_right hr]
    exact cnt_ok _ _ _ _ _ (hs _) (hs _)

def piece (r : Idx) (s : F) : ℕ :=
  if r = 5 ∨ r = 8 then 0 else
    lo (fun h => ((arc (sample 5) 0 ∪ arc (sample 8) s) ∩ arc (sample r) h).card)

def overlap (s : F) := (arc (sample 5) 0 ∩ arc (sample 8) s).card

lemma checked (ok : (List.range 401).all check = true) (s : F) :
    (∀ r, targets r ≤ overlap s + 9 * piece r s) ∧
    50 ≤ overlap s + ∑ r, piece r s := by
  have h := List.all_eq_true.mp ok s.val (List.mem_range.mpr s.val_lt)
  simp only [check,decide_eq_true_eq] at h
  have ht (r : Idx) : byte (digits r) s.val ≤ piece r s ∧
      targets r ≤ d 5 8 s.val + 9 * piece r s := by
    have hr := h.1 r
    unfold piece
    by_cases e : r = 5 ∨ r = 8
    · rw [ite_eq_left e] at hr ⊢
      simp only [hr.1,hr.2,Nat.zero_le, and_self]
    rw [ite_eq_right e] at hr ⊢
    have hu := modelsU 5 8 s.val s.val_lt
    rw [ZMod.natCast_zmod_val] at hu
    have b := hr.1
    rw [(facts.1 r).2.2] at b
    have hle := lower_ok hu (facts.1 r).2.1 b
    exact ⟨hle,hr.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)⟩
  have d' : d 5 8 s.val = overlap s := by
    rw [d_ok _ _ _ s.val_lt,ZMod.natCast_zmod_val];rfl
  rw [← d']
  exact ⟨fun r => (ht r).2,h.2.trans
    (Nat.add_le_add_left (sum_le_sum fun r _ => (ht r).1) _)⟩

lemma lower_pair (ok : (List.range 401).all check = true) :
    434 ≤ score sample 5 8 ∧ 50 ≤ joint sample 5 8 := by
  constructor
  · have eq : 434 = ∑ r, targets r := by decide +kernel
    rw [eq]
    unfold score
    refine sum_le_sum ?_
    intro r _
    by_cases e : r = 5 ∨ r = 8
    · have ez : targets r = 0 := by rcases e with rfl|rfl <;> decide
      rw [ez]
      exact Nat.zero_le _
    have hne := not_or.mpr (facts.2 5 8 (by decide))
    simp only [ite_eq_right e,ite_eq_right hne]
    apply le_lo
    intro s
    have t := (checked ok s).1 r
    simpa only [overlap,piece,ite_eq_right e] using t
  · exact le_lo fun s => (checked ok s).2

end Orbit

namespace OrbitCode
open scoped Classical
noncomputable section

def lo : (ZMod 401 → ℕ) → ℕ := fun f =>
  (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f

def dirs : ZMod 401 → ℕ := fun x => min x.val ((-x).val)

def normalize : (Fin 11 → ZMod 401) → ZMod 401 → List ℕ := fun v a =>
  (List.ofFn (fun i : Fin 11 => dirs (a * v i))).mergeSort (· ≤ ·)

def encode : List ℕ → ℕ := fun A => A.foldl (fun b d => 401 * b + d) 0

def code : (Fin 11 → ZMod 401) → ℕ := fun v =>
  lo (fun a => if a = 0 then 401 ^ 11 else encode (normalize v a))

def lift : ℕ → Fin 11 → ZMod 401 := fun n i => ((n / 401 ^ (10 - i.val)) % 401 : ℕ)

def equivalent : (Fin 11 → ZMod 401) → (Fin 11 → ZMod 401) → Prop := fun v w =>
  ∃ u : ZMod 401, u ≠ 0 ∧ ∃ π : Equiv.Perm (Fin 11),
    ∀ i, w i = u * v (π i) ∨ w i = -(u * v (π i))

private theorem prime401 : Fact (Nat.Prime 401) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 401) := prime401

theorem lo_le (f : ZMod 401 → ℕ) (a : ZMod 401) : lo f ≤ f a :=
  Finset.inf'_le f (Finset.mem_univ _)

theorem lo_exists (f : ZMod 401 → ℕ) : ∃ a : ZMod 401, lo f = f a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ 0⟩ f
  exact ⟨a, ha⟩

private theorem dirs_neg (x : ZMod 401) : dirs (-x) = dirs x := by
  simp [dirs, min_comm]

private theorem dirs_le_val (x : ZMod 401) : dirs x ≤ x.val := min_le_left _ _

private theorem dirs_bounds {x : ZMod 401} (hx : x ≠ 0) : 1 ≤ dirs x ∧ dirs x ≤ 200 := by
  have hxP := ZMod.val_pos.mpr hx
  have hnP := ZMod.val_pos.mpr (neg_ne_zero.mpr hx)
  have : NeZero x := ⟨hx⟩
  have hnVal := ZMod.val_neg_of_ne_zero x
  unfold dirs
  omega

private theorem dirs_compare {x y : ZMod 401} (h : dirs x = dirs y) :
    y = x ∨ y = -x := by
  unfold dirs at h
  simp only [min_def] at h
  split at h <;> split at h
  · exact Or.inl ((ZMod.val_injective 401 h).symm)
  · exact Or.inr (by simpa using congrArg Neg.neg (ZMod.val_injective 401 h).symm)
  · exact Or.inr (ZMod.val_injective 401 h.symm)
  · exact Or.inl (neg_injective ((ZMod.val_injective 401 h).symm))

private theorem dirs_val_cast (x : ZMod 401) : ((dirs x : ℕ) : ZMod 401) = x ∨
    ((dirs x : ℕ) : ZMod 401) = -x := by
  unfold dirs
  simp only [min_def]
  split
  · exact Or.inl (ZMod.natCast_zmod_val x)
  · exact Or.inr (ZMod.natCast_zmod_val (-x))

private theorem normalize_perm (v : Fin 11 → ZMod 401) (a : ZMod 401) :
    (normalize v a).Perm (List.ofFn (fun i => dirs (a * v i))) := List.mergeSort_perm _ _

private theorem normalize_length (v : Fin 11 → ZMod 401) (a : ZMod 401) :
    (normalize v a).length = 11 := by
  simpa using (normalize_perm v a).length_eq

private theorem normalize_digit (v : Fin 11 → ZMod 401) (a : ZMod 401)
    {b : ℕ} (hb : b ∈ normalize v a) : b < 401 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ((normalize_perm v a).mem_iff.mp hb)
  exact (dirs_le_val _).trans_lt (ZMod.val_lt _)

private theorem normalize_sorted (v : Fin 11 → ZMod 401) (a : ZMod 401) :
    (normalize v a).Pairwise (· ≤ ·) := by
  unfold normalize
  have h := List.pairwise_mergeSort
    (le := fun (x y : ℕ) => decide (x ≤ y))
    (fun x y z hxy hyz => decide_eq_true ((of_decide_eq_true hxy).trans (of_decide_eq_true hyz)))
    (fun x y => by simpa using le_total x y)
    (List.ofFn (fun i => dirs (a * v i)))
  simpa using h

private theorem encode_append (xs : List ℕ) (x : ℕ) :
    encode (xs ++ [x]) = 401 * encode xs + x := by
  simp [encode, List.foldl_append]

private theorem encode_lt (xs : List ℕ) (h : ∀ x ∈ xs, x < 401) : encode xs < 401 ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs x ih =>
    have hx : x < 401 := h x (by simp)
    have hxs := ih (fun d hd => h d (by simp [hd]))
    rw [encode_append, List.length_append, List.length_singleton, pow_succ]
    omega

private theorem encode_digit (xs : List ℕ) (h : ∀ x ∈ xs, x < 401)
    (i : ℕ) (hi : i < xs.length) :
    encode xs / 401 ^ (xs.length - 1 - i) % 401 = xs[i] := by
  induction xs using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton xs x ih =>
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have hx : x < 401 := h x (by simp)
    by_cases hin : i < xs.length
    · rw [List.getElem_append_left hin]
      have hpow : (xs ++ [x]).length - 1 - i = 1 + (xs.length - 1 - i) := by omega
      rw [hpow, pow_add, pow_one, ← Nat.div_div_eq_div_mul, encode_append,
        Nat.mul_add_div (by decide : 0 < 401), Nat.div_eq_of_lt hx, add_zero]
      exact ih (fun d hd => h d (by simp [hd])) i hin
    · have hie : i = xs.length := by omega
      subst i
      rw [List.getElem_append_right (le_refl _), hlen]
      simp [encode_append, Nat.mod_eq_of_lt hx]

private theorem decode_list (xs : List ℕ) (hlen : xs.length = 11)
    (h : ∀ x ∈ xs, x < 401) :
    List.ofFn (fun i : Fin 11 => (lift (encode xs) i).val) = xs := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  simp only [lift, ZMod.val_natCast, Nat.mod_mod]
  simpa [hlen] using encode_digit xs h i h₂

private theorem code_attained (v : Fin 11 → ZMod 401) :
    ∃ a : ZMod 401, a ≠ 0 ∧ code v = encode (normalize v a) := by
  obtain ⟨a, ha⟩ := lo_exists (fun a : ZMod 401 =>
    if a = 0 then 401 ^ 11 else encode (normalize v a))
  have hlt : code v < 401 ^ 11 := by
    have hle := lo_le (fun a : ZMod 401 =>
      if a = 0 then 401 ^ 11 else encode (normalize v a)) 1
    simp at hle
    have hb := encode_lt (normalize v 1) (fun _ => normalize_digit v 1)
    rw [normalize_length] at hb
    exact hle.trans_lt hb
  change code v = _ at ha
  have hne : a ≠ 0 := by
    intro h
    simp [h] at ha
    omega
  exact ⟨a, hne, by simpa [hne] using ha⟩

private theorem perm_reindex {f g : Fin 11 → ℕ}
    (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ π : Equiv.Perm (Fin 11), ∀ i, f (π i) = g i := by
  classical
  let e (z : ℕ) : {i // g i = z} ≃ {i // f i = z} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← List.count_ofFn, ← List.count_ofFn]
      exact (List.perm_iff_count.mp h z).symm)
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  exact (e (g i) ⟨i, rfl⟩).property

theorem equivalent_symm {v w : Fin 11 → ZMod 401} (h : equivalent v w) :
    equivalent w v := by
  obtain ⟨u, hu, π, hπ⟩ := h
  refine ⟨u⁻¹, inv_ne_zero hu, π.symm, fun i => ?_⟩
  have h := hπ (π.symm i)
  rw [Equiv.apply_symm_apply] at h
  rcases h with h | h
  · left
    rw [h, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  · right
    rw [h, mul_neg, ← mul_assoc, inv_mul_cancel₀ hu, one_mul, neg_neg]

theorem equivalent_trans {v w z : Fin 11 → ZMod 401} (h₁ : equivalent v w)
    (h₂ : equivalent w z) : equivalent v z := by
  obtain ⟨u, hu, π, hπ⟩ := h₁
  obtain ⟨t, ht, ρ, hρ⟩ := h₂
  refine ⟨t * u, mul_ne_zero ht hu, ρ.trans π, fun i => ?_⟩
  change z i = (t * u) * v (π (ρ i)) ∨ z i = -((t * u) * v (π (ρ i)))
  rcases hρ i with hz | hz <;> rcases hπ (ρ i) with hw | hw
  · left
    rw [hz, hw, mul_assoc]
  · right
    rw [hz, hw, mul_neg, mul_assoc]
  · right
    rw [hz, hw, mul_assoc]
  · left
    rw [hz, hw, mul_neg, neg_neg, mul_assoc]

private theorem normalize_equiv (v w : Fin 11 → ZMod 401) (u a : ZMod 401)
    (π : Equiv.Perm (Fin 11))
    (hπ : ∀ i, w i = u * v (π i) ∨ w i = -(u * v (π i))) :
    normalize w a = normalize v (a * u) := by
  have hfun : (fun i => dirs (a * w i)) = (fun i => dirs ((a * u) * v i)) ∘ π := by
    funext i
    change dirs (a * w i) = dirs ((a * u) * v (π i))
    rcases hπ i with h | h
    · rw [h, mul_assoc]
    · rw [h, mul_neg, dirs_neg, mul_assoc]
  apply List.Perm.eq_of_pairwise' (normalize_sorted _ _) (normalize_sorted _ _)
  refine (normalize_perm w a).trans ?_
  rw [hfun]
  exact (π.ofFn_comp_perm _).trans (normalize_perm v (a*u)).symm

private theorem code_le_of_equiv {v w : Fin 11 → ZMod 401}
    (h : equivalent v w) : code v ≤ code w := by
  obtain ⟨u, hu, π, hπ⟩ := h
  obtain ⟨a, ha, hw⟩ := code_attained w
  rw [hw, normalize_equiv v w u a π hπ]
  have hle := lo_le (fun a : ZMod 401 =>
    if a = 0 then 401 ^ 11 else encode (normalize v a)) (a * u)
  simpa only [code, ite_eq_right (mul_ne_zero ha hu)] using hle

private theorem representative (v : Fin 11 → ZMod 401) (hv : ∀ i, v i ≠ 0) :
    (∃ a : ZMod 401, a ≠ 0 ∧
      List.ofFn (fun i : Fin 11 => (lift (code v) i).val) = normalize v a) ∧
    equivalent v (lift (code v)) ∧
    (∀ i : Fin 11, 1 ≤ (lift (code v) i).val ∧ (lift (code v) i).val ≤ 200) := by
  obtain ⟨a, ha, hcode⟩ := code_attained v
  have hlist : List.ofFn (fun i : Fin 11 => (lift (code v) i).val) = normalize v a := by
    rw [hcode]
    exact decode_list _ (normalize_length _ _) (fun _ => normalize_digit _ _)
  have hperm := (normalize_perm v a).symm
  rw [← hlist] at hperm
  obtain ⟨π, hπ⟩ := perm_reindex hperm
  refine ⟨⟨a, ha, hlist⟩, ⟨a, ha, π, fun i => ?_⟩, fun i => ?_⟩
  · have h := dirs_val_cast (a * v (π i))
    rw [hπ i, ZMod.natCast_zmod_val] at h
    exact h
  · rw [← hπ i]
    exact dirs_bounds (mul_ne_zero ha (hv _))

theorem normalize_spec : ∀ v : Fin 11 → ZMod 401, (∀ i, v i ≠ 0) →
    (∃ a : ZMod 401, a ≠ 0 ∧
      List.ofFn (fun i : Fin 11 => (lift (code v) i).val) = normalize v a) ∧
    equivalent v (lift (code v)) ∧
    (∀ i : Fin 11, 1 ≤ (lift (code v) i).val ∧ (lift (code v) i).val ≤ 200) ∧
    (∀ w : Fin 11 → ZMod 401, (∀ i, w i ≠ 0) → (code v = code w ↔ equivalent v w)) := by
  intro v hv
  obtain ⟨ha, he, hb⟩ := representative v hv
  refine ⟨ha, he, hb, fun w hw => ⟨?_, ?_⟩⟩
  · intro heq
    have h := (representative w hw).2.1
    rw [← heq] at h
    exact equivalent_trans he (equivalent_symm h)
  · intro h
    exact le_antisymm (code_le_of_equiv h) (code_le_of_equiv (equivalent_symm h))

end
end OrbitCode

namespace OrbitLogic
open scoped Classical
noncomputable section

def arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
  Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)
def lo : (ZMod 401 → ℕ) → ℕ := fun f =>
  (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
def equivalent : (Fin 11 → ZMod 401) → (Fin 11 → ZMod 401) → Prop := fun v w =>
  ∃ u : ZMod 401, u ≠ 0 ∧ ∃ π : Equiv.Perm (Fin 11),
    ∀ i, w i = u * v (π i) ∨ w i = -(u * v (π i))
def score : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
  ∑ r : Fin 11, if r = i ∨ r = j then 0 else
    if v i = v j ∨ v i = -v j then
      18 * lo (fun h => (arc (v i) 0 ∩ arc (v r) h).card)
    else lo (fun s =>
      let U := arc (v i) 0 ∪ arc (v j) s
      (arc (v i) 0 ∩ arc (v j) s).card +
        9 * lo (fun h => (U ∩ arc (v r) h).card))
def miss : (Fin 11 → ZMod 401) → Prop := fun v =>
  ∀ i j : Fin 11, i ≠ j → score v i j ≤ 450
def joint : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
  lo (fun s =>
    let U := arc (v i) 0 ∪ arc (v j) s
    (arc (v i) 0 ∩ arc (v j) s).card +
      ∑ r : Fin 11, if r = i ∨ r = j then 0 else
        lo (fun h => (U ∩ arc (v r) h).card))

private abbrev G := ZMod 401
private theorem fact401 : Fact (Nat.Prime 401) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 401) := fact401

private theorem lo_le (f : G → ℕ) (x : G) : lo f ≤ f x :=
  Finset.inf'_le f (Finset.mem_univ _)

private theorem le_lo (f : G → ℕ) (n : ℕ) (h : ∀ x, n ≤ f x) : n ≤ lo f :=
  Finset.le_inf' _ _ (fun x _ => h x)

private theorem lo_congr {f g : G → ℕ} (h : ∀ x, f x = g x) : lo f = lo g :=
  congrArg lo (funext h)

private theorem lo_reindex (e : Equiv.Perm G) (f : G → ℕ) :
    lo (fun x => f (e x)) = lo f := by
  apply le_antisymm
  · apply le_lo
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact lo_le _ y
  · exact le_lo _ _ fun x => lo_le _ (e x)

private theorem lo_const (n : ℕ) : lo (fun _ => n) = n :=
  le_antisymm (lo_le _ 0) (le_lo _ _ fun _ => le_rfl)

private theorem lo_comm (f : G → G → ℕ) : lo (fun s => lo (f s)) = lo (fun t => lo (fun s => f s t)) := by
  apply le_antisymm
  · exact le_lo _ _ fun t => le_lo _ _ fun s => (lo_le _ s).trans (lo_le _ t)
  · exact le_lo _ _ fun s => le_lo _ _ fun t => (lo_le _ t).trans (lo_le _ s)

private theorem arc_mem {a s x : G} : x ∈ arc a s ↔ (a * (x - s)).val < 41 := by
  simp [arc]

private theorem map_of_mem (e : Equiv.Perm G) (s t : Finset G)
    (h : ∀ x, x ∈ s ↔ e x ∈ t) : s.map e.toEmbedding = t := by
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).1 hy
  · intro hx
    refine ⟨e.symm x, (h _).2 ?_, e.apply_symm_apply _⟩
    simpa using hx

private theorem arc_translate (a s t : G) :
    (arc a s).map (Equiv.addRight t).toEmbedding = arc a (s+t) := by
  apply map_of_mem
  intro x
  simp only [arc_mem]
  change (a * (x-s)).val < 41 ↔ (a * ((x+t)-(s+t))).val < 41
  rw [show x + t - (s + t) = x-s by ring]

private theorem arc_scale (a s u : G) (hu : u ≠ 0) :
    (arc (u*a) s).map (Equiv.mulLeft₀ u hu).toEmbedding = arc a (u*s) := by
  apply map_of_mem
  intro x
  simp only [arc_mem]
  change ((u*a)*(x-s)).val < 41 ↔ (a*(u*x-u*s)).val < 41
  rw [show (u*a)*(x-s) = a*(u*x-u*s) by ring]

private theorem val_reflect (y : G) : ((40 : G) - y).val < 41 ↔ y.val < 41 := by
  have low : ∀ z : G, z.val < 41 → ((40 : G) - z).val < 41 := by
    intro z hz
    have hv : (40 : G).val = 40 := by decide
    rw [ZMod.val_sub (by omega : z.val ≤ (40 : G).val), hv]
    omega
  constructor
  · intro h
    simpa using low (40-y) h
  · exact low y

private theorem arc_neg (a s : G) : arc (-a) s = arc a (s - 40 / a) := by
  by_cases ha : a = 0
  · simp [ha]
  ext x
  rw [arc_mem, arc_mem]
  have hmul : a * (x - (s - 40 / a)) = 40 - (-a) * (x-s) := by
    have h : a * (40 / a) = 40 := by field_simp
    linear_combination h
  rw [hmul, val_reflect]

private def pair (a b s t : G) : ℕ := (arc a s ∩ arc b t).card
private def extra (a b c s t h : G) : ℕ := ((arc a s ∪ arc b t) ∩ arc c h).card
private def extraMin (a b c s t : G) : ℕ := lo (extra a b c s t)
private def single (a b : G) : ℕ := lo (pair a b 0)
private def triple (a b c : G) : ℕ := lo (fun t => pair a b 0 t + 9 * extraMin a b c 0 t)

private theorem pair_translate (a b s t d : G) :
    pair a b (s+d) (t+d) = pair a b s t := by
  unfold pair
  rw [← arc_translate a s d, ← arc_translate b t d, ← Finset.map_inter, Finset.card_map]

private theorem extra_translate (a b c s t h d : G) :
    extra a b c (s+d) (t+d) (h+d) = extra a b c s t h := by
  unfold extra
  rw [← arc_translate a s d, ← arc_translate b t d, ← arc_translate c h d,
    ← Finset.map_union, ← Finset.map_inter, Finset.card_map]

private theorem pair_rel (a b s t : G) : pair a b s t = pair a b 0 (t-s) := by
  simpa [sub_eq_add_neg] using (pair_translate a b s t (-s)).symm

private theorem extraMin_rel (a b c s t : G) : extraMin a b c s t = extraMin a b c 0 (t-s) := by
  unfold extraMin
  rw [← lo_reindex (Equiv.subRight s) (extra a b c 0 (t-s))]
  apply lo_congr
  intro h
  change extra a b c s t h = extra a b c 0 (t-s) (h-s)
  simpa [sub_eq_add_neg] using (extra_translate a b c s t h (-s)).symm

private theorem single_free (a b : G) : single a b = lo (fun s => lo (pair a b s)) := by
  symm
  calc
    _ = lo (fun _ => single a b) := by
      apply lo_congr
      intro s
      unfold single
      rw [← lo_reindex (Equiv.subRight s) (pair a b 0)]
      exact lo_congr (pair_rel a b s)
    _ = _ := lo_const _

private theorem triple_free (a b c : G) :
    triple a b c = lo (fun s => lo (fun t => pair a b s t + 9 * extraMin a b c s t)) := by
  symm
  calc
    _ = lo (fun _ => triple a b c) := by
      apply lo_congr
      intro s
      unfold triple
      rw [← lo_reindex (Equiv.subRight s) (fun t => pair a b 0 t + 9 * extraMin a b c 0 t)]
      apply lo_congr
      intro t
      change _ = pair a b 0 (t-s) + 9 * extraMin a b c 0 (t-s)
      rw [pair_rel a b s t, extraMin_rel a b c s t]
    _ = _ := lo_const _

private theorem joint_free (v : Fin 11 → G) (i j : Fin 11) :
    joint v i j = lo (fun s => lo (fun t => pair (v i) (v j) s t +
      ∑ r : Fin 11, if r = i ∨ r = j then 0 else extraMin (v i) (v j) (v r) s t)) := by
  symm
  calc
    _ = lo (fun _ => joint v i j) := by
      apply lo_congr
      intro s
      change _ = lo (fun t => pair (v i) (v j) 0 t +
        ∑ r : Fin 11, if r = i ∨ r = j then 0 else extraMin (v i) (v j) (v r) 0 t)
      rw [← lo_reindex (Equiv.subRight s) (fun t => pair (v i) (v j) 0 t +
        ∑ r : Fin 11, if r = i ∨ r = j then 0 else extraMin (v i) (v j) (v r) 0 t)]
      apply lo_congr
      intro t
      change _ = pair (v i) (v j) 0 (t-s) +
        ∑ r : Fin 11, if r = i ∨ r = j then 0 else extraMin (v i) (v j) (v r) 0 (t-s)
      rw [pair_rel (v i) (v j) s t]
      apply congrArg (pair (v i) (v j) 0 (t-s) + ·)
      apply Finset.sum_congr rfl
      intro r _
      rw [extraMin_rel]
    _ = _ := lo_const _

private theorem single_transform {a b a' b' : G} (e ea eb : Equiv.Perm G)
    (ha : ∀ s, (arc a' s).map e.toEmbedding = arc a (ea s))
    (hb : ∀ s, (arc b' s).map e.toEmbedding = arc b (eb s)) :
    single a' b' = single a b := by
  rw [single_free, single_free]
  calc
    _ = lo (fun s => lo (fun t => pair a b (ea s) (eb t))) := by
      apply lo_congr
      intro s
      apply lo_congr
      intro t
      unfold pair
      rw [← ha, ← hb, ← Finset.map_inter, Finset.card_map]
    _ = _ := by
      calc
        _ = lo (fun s => lo (pair a b (ea s))) := lo_congr fun s => lo_reindex eb _
        _ = _ := lo_reindex ea (fun s => lo (pair a b s))

private theorem triple_transform {a b c a' b' c' : G} (e ea eb ec : Equiv.Perm G)
    (ha : ∀ s, (arc a' s).map e.toEmbedding = arc a (ea s))
    (hb : ∀ s, (arc b' s).map e.toEmbedding = arc b (eb s))
    (hc : ∀ s, (arc c' s).map e.toEmbedding = arc c (ec s)) :
    triple a' b' c' = triple a b c := by
  rw [triple_free, triple_free]
  calc
    _ = lo (fun s => lo (fun t =>
        pair a b (ea s) (eb t) + 9 * extraMin a b c (ea s) (eb t))) := by
      apply lo_congr
      intro s
      apply lo_congr
      intro t
      have hp : pair a' b' s t = pair a b (ea s) (eb t) := by
        unfold pair
        rw [← ha, ← hb, ← Finset.map_inter, Finset.card_map]
      rw [hp]
      apply congrArg (fun x => pair a b (ea s) (eb t) + 9 * x)
      unfold extraMin
      rw [← lo_reindex ec (extra a b c (ea s) (eb t))]
      apply lo_congr
      intro h
      unfold extra
      rw [← ha, ← hb, ← hc, ← Finset.map_union, ← Finset.map_inter, Finset.card_map]
    _ = _ := by
      calc
        _ = lo (fun s => lo (fun t => pair a b (ea s) t + 9 * extraMin a b c (ea s) t)) :=
          lo_congr fun s => lo_reindex eb _
        _ = _ := lo_reindex ea (fun s => lo (fun t => pair a b s t + 9 * extraMin a b c s t))

private def sameDir (a b : G) : Prop := a = b ∨ a = -b

private theorem sameDir_sq (a b : G) : sameDir a b ↔ a^2 = b^2 := by
  constructor
  · rintro (h|h)
    · rw [h]
    · rw [h]
      ring
  · intro h
    have hzero : (a-b)*(a+b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private theorem single_same {a b : G} (h : sameDir a b) (c : G) : single a c = single b c := by
  rcases h with h | h
  · rw [h]
  · rw [h]
    apply single_transform (Equiv.refl G) (Equiv.subRight (40/b)) (Equiv.refl G)
    · intro s
      simpa using arc_neg b s
    · intro s
      simp

private theorem pair_swap (a b s t : G) : pair a b s t = pair b a t s := by
  simp [pair, Finset.inter_comm]

private theorem extraMin_swap (a b c s t : G) : extraMin a b c s t = extraMin b a c t s := by
  unfold extraMin
  apply lo_congr
  intro h
  unfold extra
  rw [Finset.union_comm (arc a s)]

private theorem triple_swap (a b c : G) : triple a b c = triple b a c := by
  rw [triple_free, triple_free, lo_comm]
  apply lo_congr
  intro t
  apply lo_congr
  intro s
  rw [pair_swap, extraMin_swap]

private def row (a b c : G) : ℕ :=
  if sameDir a b then 18 * single a c else triple a b c

private theorem score_as_rows (v : Fin 11 → G) (i j : Fin 11) : score v i j =
    ∑ r : Fin 11, if r = i ∨ r = j then 0 else row (v i) (v j) (v r) := by
  unfold score
  apply Finset.sum_congr rfl
  intro r _
  apply if_congr Iff.rfl rfl
  unfold row
  exact if_congr Iff.rfl rfl rfl

theorem symmetry (v : Fin 11 → G) (i j : Fin 11) :
    score v i j = score v j i ∧ joint v i j = joint v j i := by
  constructor
  · rw [score_as_rows, score_as_rows]
    apply Finset.sum_congr rfl
    intro r _
    apply if_congr (or_comm (a := r = i)) rfl
    have hs : sameDir (v j) (v i) ↔ sameDir (v i) (v j) := by
      rw [sameDir_sq, sameDir_sq, eq_comm]
    unfold row
    by_cases h : sameDir (v i) (v j)
    · rw [ite_eq_left h, ite_eq_left (hs.2 h), single_same h]
    · rw [ite_eq_right h, ite_eq_right (fun hn => h (hs.1 hn)), triple_swap]
  · rw [joint_free, joint_free, lo_comm]
    apply lo_congr
    intro t
    apply lo_congr
    intro s
    rw [pair_swap]
    apply congrArg (pair (v j) (v i) t s + ·)
    apply Finset.sum_congr rfl
    intro r _
    apply if_congr (or_comm (a := r = i)) rfl
    exact extraMin_swap _ _ _ _ _

private theorem score_transform (v w : Fin 11 → G) (u : G) (hu : u ≠ 0)
    (π : Equiv.Perm (Fin 11)) (hπ : ∀ i, w i = u * v (π i) ∨ w i = -(u * v (π i)))
    (i j : Fin 11) : score w i j = score v (π i) (π j) := by
  let e : Equiv.Perm G := Equiv.mulLeft₀ u hu
  have hm (i : Fin 11) : ∃ ei : Equiv.Perm G, ∀ s,
      (arc (w i) s).map e.toEmbedding = arc (v (π i)) (ei s) := by
    rcases hπ i with h | h
    · refine ⟨e, fun s => ?_⟩
      rw [h]
      exact arc_scale (v (π i)) s u hu
    · refine ⟨(Equiv.subRight (40 / (u * v (π i)))).trans e, fun s => ?_⟩
      rw [h, arc_neg]
      exact arc_scale (v (π i)) _ u hu
  have hs (i : Fin 11) : (w i)^2 = u^2 * (v (π i))^2 := by
    rcases hπ i with h | h <;> rw [h] <;> ring
  rw [score_as_rows, score_as_rows]
  apply Fintype.sum_equiv π
  intro r
  have hh : (π r = π i ∨ π r = π j) ↔ (r = i ∨ r = j) := by simp
  simp only [hh]
  apply if_congr Iff.rfl rfl
  obtain ⟨ei, hi⟩ := hm i
  obtain ⟨ej, hj⟩ := hm j
  obtain ⟨er, hr⟩ := hm r
  have hdir : sameDir (w i) (w j) ↔ sameDir (v (π i)) (v (π j)) := by
    rw [sameDir_sq, sameDir_sq, hs i, hs j]
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu), congrArg (u^2 * ·)⟩
  unfold row
  by_cases h : sameDir (w i) (w j)
  · rw [ite_eq_left h, ite_eq_left (hdir.mp h), single_transform e ei er hi hr]
  · rw [ite_eq_right h, ite_eq_right (fun hn => h (hdir.mpr hn)),
      triple_transform e ei ej er hi hj hr]

theorem invariant (v w : Fin 11 → G) (_hv : ∀ i, v i ≠ 0)
    (he : equivalent v w) : miss v ↔ miss w := by
  obtain ⟨u, hu, π, hπ⟩ := he
  constructor
  · intro h i j hij
    rw [score_transform v w u hu π hπ]
    exact h _ _ (fun heq => hij (π.injective heq))
  · intro h i j hij
    have h' := h (π.symm i) (π.symm j) (fun heq => hij (π.symm.injective heq))
    rwa [score_transform v w u hu π hπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'

private theorem val_sub_mod (x y : G) : (x-y).val = (x.val + 401 - y.val) % 401 := by
  have hcast : ((x.val + 401 - y.val : ℕ) : G) = x-y := by
    have hy := ZMod.val_lt y
    push_cast [Nat.cast_sub (by omega : y.val ≤ x.val + 401)]
    have hz : (401 : G) = 0 := ZMod.natCast_self 401
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hz, add_zero]
  rw [← ZMod.val_natCast 401, hcast]

private theorem parallel_shift (a s t : G) (ha : a ≠ 0) :
    ∃ t', Disjoint (arc a s) (arc a t') ∧
      arc a s ∪ arc a t ⊆ arc a s ∪ arc a t' := by
  let q := (a*(t-s)).val
  have hq : q < 401 := ZMod.val_lt _
  have hcoord (x w : G) : x ∈ arc a w ↔
      ((a*(x-s)).val + 401 - (a*(w-s)).val) % 401 < 41 := by
    rw [arc_mem, show a*(x-w) = a*(x-s) - a*(w-s) by ring, val_sub_mod]
  have hbase (x : G) : x ∈ arc a s ↔ (a*(x-s)).val < 41 := arc_mem
  have newCoord (n : ℕ) (hn : n < 401) : (a*(s+(n : G)/a-s)).val = n := by
    rw [show s+(n : G)/a-s = (n : G)/a by ring,
      show a*((n : G)/a) = (n : G) by field_simp, ZMod.val_natCast_of_lt hn]
  by_cases hlow : q < 41
  · have hnew := newCoord 41 (by decide)
    change (a*(s+(41 : G)/a-s)).val = 41 at hnew
    refine ⟨s+(41 : G)/a, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      have hh := (hbase x).1 hx
      have hh' := (hcoord x _).1 hy
      rw [hnew] at hh'
      omega
    · intro x hx
      rw [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · by_cases hl : x ∈ arc a s
        · exact Or.inl hl
        · right
          have hh := (hcoord x t).1 hx
          change ((a*(x-s)).val + 401 - q) % 401 < 41 at hh
          have hb := ZMod.val_lt (a*(x-s))
          have hnl : 41 ≤ (a*(x-s)).val := Nat.le_of_not_gt (fun h => hl ((hbase x).2 h))
          apply (hcoord x _).2
          rw [hnew]
          omega
  · by_cases hhigh : 360 < q
    · have hnew := newCoord 360 (by decide)
      change (a*(s+(360 : G)/a-s)).val = 360 at hnew
      refine ⟨s+(360 : G)/a, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hy
        have hh := (hbase x).1 hx
        have hh' := (hcoord x _).1 hy
        rw [hnew] at hh'
        omega
      · intro x hx
        rw [Finset.mem_union] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · by_cases hl : x ∈ arc a s
          · exact Or.inl hl
          · right
            have hh := (hcoord x t).1 hx
            change ((a*(x-s)).val + 401 - q) % 401 < 41 at hh
            have hb := ZMod.val_lt (a*(x-s))
            have hnl : 41 ≤ (a*(x-s)).val := Nat.le_of_not_gt (fun h => hl ((hbase x).2 h))
            apply (hcoord x _).2
            rw [hnew]
            omega
    · refine ⟨t, ?_, fun _ hx => hx⟩
      rw [Finset.disjoint_left]
      intro x hx hy
      have hh := (hbase x).1 hx
      have hh' := (hcoord x t).1 hy
      change ((a*(x-s)).val + 401 - q) % 401 < 41 at hh'
      omega

private theorem arc_card (a s : G) (ha : a ≠ 0) : (arc a s).card = 41 := by
  have hs := arc_scale 1 s a ha
  rw [mul_one] at hs
  have ht := arc_translate 1 0 (a*s)
  rw [zero_add] at ht
  rw [← Finset.card_map (Equiv.mulLeft₀ a ha).toEmbedding, hs, ← ht, Finset.card_map]
  let e : Fin 41 ↪ G := ⟨fun x => (x.val : G), fun x y h => by
    apply Fin.ext
    have hxy := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (x.isLt.trans (by decide : 41 < 401)),
      ZMod.val_natCast_of_lt (y.isLt.trans (by decide : 41 < 401))] using hxy⟩
  have he : arc 1 0 = Finset.univ.map e := by
    ext x
    rw [arc_mem, sub_zero, one_mul, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩
    · rintro ⟨y, _, rfl⟩
      change ((y.val : G)).val < 41
      rw [ZMod.val_natCast_of_lt (y.isLt.trans (by decide : 41 < 401))]
      exact y.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem single_le_pair (a b s t : G) : single a b ≤ pair a b s t := by
  rw [single_free]
  exact (lo_le (fun s => lo (pair a b s)) s).trans (lo_le _ t)

private theorem triple_le (a b c s t h : G) :
    triple a b c ≤ pair a b s t + 9 * extra a b c s t h := by
  rw [triple_free]
  refine (lo_le _ s).trans ((lo_le _ t).trans ?_)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (lo_le _ h)) _

private theorem cover_excess (R : Finset (Fin 11)) (hR : R.card = 9)
    (A B : Finset G) (C : Fin 11 → Finset G)
    (hA : A.card = 41) (hB : B.card = 41) (hC : ∀ r ∈ R, (C r).card = 41)
    (hcover : ∀ x : G, x ∈ A ∪ B ∨ ∃ r ∈ R, x ∈ C r) :
    (A ∩ B).card + (∑ r ∈ R, ((A ∪ B) ∩ C r).card) ≤ 50 := by
  let U := A ∪ B
  have hsub : (Finset.univ : Finset G) ⊆ U ∪ R.biUnion (fun r => C r \ U) := by
    intro x _
    rw [Finset.mem_union]
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · right
      rcases hcover x with hx' | ⟨r, hr, hxr⟩
      · exact (hx hx').elim
      · exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_sdiff.mpr ⟨hxr, hx⟩⟩
  have hsum : ∑ r ∈ R, ((C r \ U).card + (U ∩ C r).card) = 9*41 := by
    rw [← hR]
    apply Finset.sum_const_nat
    intro r hr
    rw [Finset.inter_comm U]
    exact (Finset.card_sdiff_add_card_inter (C r) U).trans (hC r hr)
  rw [Finset.sum_add_distrib] at hsum
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, ZMod.card] at hcard
  have hunion := Finset.card_union_le U (R.biUnion (fun r => C r \ U))
  have hbi := Finset.card_biUnion_le (s := R) (t := fun r => C r \ U)
  have hAB : U.card + (A ∩ B).card = 82 := by
    dsimp only [U]
    rw [Finset.card_union_add_card_inter, hA, hB]
  change (A ∩ B).card + (∑ r ∈ R, (U ∩ C r).card) ≤ 50
  omega

set_option maxHeartbeats 400000 in
theorem cover : ∀ (v : Fin 11 → G) (i j : Fin 11), (∀ r, v r ≠ 0) → i ≠ j →
    450 < score v i j → ∀ h : Fin 11 → G,
      ∃ x : G, ∀ r : Fin 11, x ∉ arc (v r) (h r) := by
  classical
  intro v i j hv hij hscore h
  by_contra! hn
  let R := ((Finset.univ : Finset (Fin 11)).erase i).erase j
  let C (r : Fin 11) := arc (v r) (h r)
  have hRmem (r : Fin 11) : r ∈ R ↔ ¬ (r = i ∨ r = j) := by
    simp [R, and_comm]
  have hR : R.card = 9 := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hij] :
      j ∈ (Finset.univ : Finset (Fin 11)).erase i), Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hC (r : Fin 11) : (C r).card = 41 := arc_card _ _ (hv r)
  have hc (x : G) : x ∈ C i ∪ C j ∨ ∃ r ∈ R, x ∈ C r := by
    obtain ⟨r, hr⟩ := hn x
    by_cases he : r = i ∨ r = j
    · rcases he with rfl | rfl
      · exact Or.inl (Finset.mem_union_left _ hr)
      · exact Or.inl (Finset.mem_union_right _ hr)
    · exact Or.inr ⟨r, (hRmem _).2 he, hr⟩
  have hscoreRows : score v i j = ∑ r ∈ R, row (v i) (v j) (v r) := by
    rw [score_as_rows]
    have hfilter : (Finset.univ : Finset (Fin 11)).filter (fun r => ¬ (r = i ∨ r = j)) = R := by
      ext r
      simpa using (hRmem r).symm
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r = i ∨ r = j <;> simp [hr]
  by_cases hsame : sameDir (v i) (v j)
  · obtain ⟨t, ht⟩ : ∃ t, C j = arc (v i) t := by
      rcases hsame with he | he
      · exact ⟨h j, by simp [C, he]⟩
      · have he' : v j = -(v i) := by rw [he, neg_neg]
        exact ⟨h j - 40 / v i, by rw [show C j = arc (v j) (h j) from rfl, he', arc_neg]⟩
    obtain ⟨t', hdis, hslide⟩ := parallel_shift (v i) (h i) t (hv i)
    let B := arc (v i) t'
    have hsub : C i ∪ C j ⊆ C i ∪ B := by simpa only [ht] using hslide
    have hc' (x : G) : x ∈ C i ∪ B ∨ ∃ r ∈ R, x ∈ C r :=
      (hc x).imp (fun hx => hsub hx) id
    have hex := cover_excess R hR (C i) B C (hC i) (arc_card _ _ (hv i))
      (fun r _ => hC r) hc'
    have hrow (r : Fin 11) : row (v i) (v j) (v r) ≤ 9 * ((C i ∪ B) ∩ C r).card := by
      have hset : (C i ∪ B) ∩ C r = (C i ∩ C r) ∪ (B ∩ C r) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hr⟩
          · exact Or.inl ⟨hx, hr⟩
          · exact Or.inr ⟨hx, hr⟩
        · rintro (⟨hx, hr⟩ | ⟨hx, hr⟩)
          · exact ⟨Or.inl hx, hr⟩
          · exact ⟨Or.inr hx, hr⟩
      have hd : Disjoint (C i ∩ C r) (B ∩ C r) :=
        hdis.mono Finset.inter_subset_left Finset.inter_subset_left
      rw [row, ite_eq_left hsame, hset, Finset.card_union_of_disjoint hd]
      have h₁ := single_le_pair (v i) (v r) (h i) (h r)
      have h₂ := single_le_pair (v i) (v r) t' (h r)
      change single (v i) (v r) ≤ (C i ∩ C r).card at h₁
      change single (v i) (v r) ≤ (B ∩ C r).card at h₂
      omega
    have hb := Finset.sum_le_sum (fun r (_ : r ∈ R) => hrow r)
    rw [← Finset.mul_sum, ← hscoreRows] at hb
    omega
  · have hex := cover_excess R hR (C i) (C j) C (hC i) (hC j) (fun r _ => hC r) hc
    have hrow (r : Fin 11) : row (v i) (v j) (v r) ≤
        (C i ∩ C j).card + 9 * ((C i ∪ C j) ∩ C r).card := by
      rw [row, ite_eq_right hsame]
      exact triple_le (v i) (v j) (v r) (h i) (h j) (h r)
    have hb := Finset.sum_le_sum (fun r (_ : r ∈ R) => hrow r)
    rw [← hscoreRows, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const_nat (fun _ _ => rfl), hR] at hb
    omega

end
end OrbitLogic

theorem Conjectures.LonelyRunner.TwoAnchorOrbitReplay : (by
  classical
  exact
    let arc : ZMod 401 → ZMod 401 → Finset (ZMod 401) := fun a s =>
      Finset.univ.filter (fun x : ZMod 401 => (a * (x - s)).val < 41)
    let lo : (ZMod 401 → ℕ) → ℕ := fun f =>
      (Finset.univ : Finset (ZMod 401)).inf' ⟨0, Finset.mem_univ 0⟩ f
    let dirs : ZMod 401 → ℕ := fun x => min x.val ((-x).val)
    let normalize : (Fin 11 → ZMod 401) → ZMod 401 → List ℕ := fun v a =>
      (List.ofFn (fun i : Fin 11 => dirs (a * v i))).mergeSort (· ≤ ·)
    let encode : List ℕ → ℕ := fun A => A.foldl (fun b d => 401 * b + d) 0
    let code : (Fin 11 → ZMod 401) → ℕ := fun v =>
      lo (fun a => if a = 0 then 401 ^ 11 else encode (normalize v a))
    let lift : ℕ → Fin 11 → ZMod 401 := fun n i => ((n / 401 ^ (10 - i.val)) % 401 : ℕ)
    let equivalent : (Fin 11 → ZMod 401) → (Fin 11 → ZMod 401) → Prop := fun v w =>
      ∃ u : ZMod 401, u ≠ 0 ∧ ∃ π : Equiv.Perm (Fin 11),
        ∀ i, w i = u * v (π i) ∨ w i = -(u * v (π i))
    let score : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
      ∑ r : Fin 11, if r = i ∨ r = j then 0 else
        if v i = v j ∨ v i = -v j then
          18 * lo (fun h => (arc (v i) 0 ∩ arc (v r) h).card)
        else lo (fun s =>
          let U := arc (v i) 0 ∪ arc (v j) s
          (arc (v i) 0 ∩ arc (v j) s).card +
            9 * lo (fun h => (U ∩ arc (v r) h).card))
    let miss : (Fin 11 → ZMod 401) → Prop := fun v =>
      ∀ i j : Fin 11, i ≠ j → score v i j ≤ 450
    let uncaught : Finset (Fin 11 → ZMod 401) → Finset ℕ := fun F =>
      (F.image code).filter (fun n => miss (lift n))
    let joint : (Fin 11 → ZMod 401) → Fin 11 → Fin 11 → ℕ := fun v i j =>
      lo (fun s =>
        let U := arc (v i) 0 ∪ arc (v j) s
        (arc (v i) 0 ∩ arc (v j) s).card +
          ∑ r : Fin 11, if r = i ∨ r = j then 0 else
            lo (fun h => (U ∩ arc (v r) h).card))
    let sample : Fin 11 → ZMod 401 := ![8, 10, 20, 28, 41, 67, 69, 96, 112, 154, 173]
    (∀ v : Fin 11 → ZMod 401, (∀ i, v i ≠ 0) →
      (∃ a : ZMod 401, a ≠ 0 ∧
        List.ofFn (fun i : Fin 11 => (lift (code v) i).val) = normalize v a) ∧
      equivalent v (lift (code v)) ∧
      (∀ i : Fin 11, 1 ≤ (lift (code v) i).val ∧ (lift (code v) i).val ≤ 200) ∧
      (∀ w : Fin 11 → ZMod 401, (∀ i, w i ≠ 0) →
        (code v = code w ↔ equivalent v w) ∧
        (equivalent v w → (miss v ↔ miss w)))) ∧
    (∀ (v : Fin 11 → ZMod 401) (i j : Fin 11), (∀ r, v r ≠ 0) → i ≠ j →
      450 < score v i j → ∀ h : Fin 11 → ZMod 401,
        ∃ x : ZMod 401, ∀ r : Fin 11, x ∉ arc (v r) (h r)) ∧
    (∀ F : Finset (Fin 11 → ZMod 401), (∀ v ∈ F, ∀ i, v i ≠ 0) →
      ∀ n : ℕ, (n ∈ uncaught F ↔ ∃ v ∈ F, code v = n ∧ miss v)) ∧
    (∀ i j : Fin 11, i ≠ j → score sample i j ≤ 434 ∧ joint sample i j ≤ 50) ∧
    (∃ i j : Fin 11, i ≠ j ∧ score sample i j = 434) ∧
    (∃ i j : Fin 11, i ≠ j ∧ joint sample i j = 50)) := by
  classical
  intro arc lo dirs normalize encode code lift equivalent score miss uncaught joint sample
  have upper : ∀ i j : Fin 11, i ≠ j → score sample i j ≤ 434 ∧ joint sample i j ≤ 50 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Orbit.upper_ok i j h (Orbit.all_upper i j h)
    · have b := Orbit.upper_ok j i h (Orbit.all_upper j i h)
      have sy := OrbitLogic.symmetry Orbit.sample i j
      exact ⟨sy.1.le.trans b.1, sy.2.le.trans b.2⟩
  have attained := upper 5 8 (by decide)
  have low := Orbit.lower_pair Orbit.all_lower
  refine ⟨?_, OrbitLogic.cover, ?_, upper, ⟨5,8,by decide,le_antisymm attained.1 low.1⟩,
    ⟨5,8,by decide,le_antisymm attained.2 low.2⟩⟩
  · intro v hv
    obtain ⟨a,b,c,d⟩ := OrbitCode.normalize_spec v hv
    exact ⟨a,b,c,fun w hw => ⟨d w hw, OrbitLogic.invariant v w hv⟩⟩
  · intro F hF n
    constructor
    · intro h
      obtain ⟨hn,hm⟩ := Finset.mem_filter.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
      have eq := (OrbitCode.normalize_spec v (hF v hv)).2.1
      exact ⟨v,hv,rfl,(OrbitLogic.invariant v (lift (code v)) (hF v hv) eq).mpr hm⟩
    · rintro ⟨v,hv,rfl,hm⟩
      have eq := (OrbitCode.normalize_spec v (hF v hv)).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem code hv,
        (OrbitLogic.invariant v (lift (code v)) (hF v hv) eq).mp hm⟩
