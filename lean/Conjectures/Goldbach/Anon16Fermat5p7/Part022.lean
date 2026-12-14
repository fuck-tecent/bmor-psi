import Conjectures.Goldbach.Anon16Fermat5p7.Part021

section
namespace Fermat57.DSeptic

structure Cert where
  v : Vec
  w : Vec

def Cert.good (q : ℕ) (c : Cert) : Bool :=
  c.v.weight != 0 && 0 < c.w.v0.natAbs && c.w.v0.natAbs ≤ q && c.v.horner c.w == Vec.z

def Vec.eval32 (v : Vec) (r : ℕ) : ℤ :=
  32*v.v0 + 32*v.v1*r + 16*v.v2*r^2 + 8*v.v3*r^3 + 4*v.v4*r^4 + 2*v.v5*r^5 + v.v6*r^6

def Vec.vanish (p : ℕ) (v : Vec) : Bool :=
  v.v0 % p == 0 && v.v1 % p == 0 && v.v2 % p == 0 && v.v3 % p == 0 &&
  v.v4 % p == 0 && v.v5 % p == 0 && v.v6 % p == 0

def Vec.seventh (v : Vec) : Vec :=
  let v2 := v.mul v
  let v3 := v2.mul v
  (v3.mul v3).mul v

def prods : List Cert → Vec
  | [] => ⟨1,0,0,0,0,0,0⟩
  | c::cs => c.v.mul (prods cs)

inductive Row where
 | ram (c : Cert)
 | empty
 | many (cs : List Cert)
 | one (r k : ℕ) (c : Cert)

def Row.check (p q : ℕ) : Row → Bool
  | .ram c => c.good q && c.v.seventh.vanish p
  | .empty => p != 2 && p != 5 && 7*((q-1)/7)==q-1 && 320^((q-1)/7) % p != 1 % p
  | .many cs => cs.all (Cert.good q) && (prods cs).vanish p
  | .one r k c => p != 2 && r^7 % p == 320 % p && (1+k*(q-1)) % 7 == 0 &&
      c.good q && c.v.eval32 r % p == 0

def rows (p q : ℕ) : List Row → Bool
  | [] => 11463 < q
  | h::l => h.check p q && rows p (q*p) l

def skip (a : ℕ) : List ℕ → Bool
  | [] => true
  | d::l => 1 < d && d < a && a % d == 0 && skip (a+1) l

structure Item where
  ds : List ℕ
  rs : List Row

def segment (a b : ℕ) : List Item → Bool
  | [] => a==b
  | i::l =>
    let p := a + i.ds.length
    skip a i.ds && rows p p i.rs && segment (p+1) b l

end Fermat57.DSeptic
end

section
namespace Fermat57.DSeptic

def Coverage (a b : ℕ) : Prop :=
  ∀ p f : ℕ, Nat.Prime p → a ≤ p → p < b → 0 < f → p^f ≤ 11463 →
    ∃ r : Row, r.check p (p^f) = true

theorem Coverage.trans {a b c : ℕ} (h : Coverage a b) (k : Coverage b c) : Coverage a c := by
  intro p f hp ha hc hf hq
  rcases lt_or_ge p b with hb | hb
  · exact h p f hp ha hb hf hq
  · exact k p f hp hb hc hf hq

private theorem skip_sound {a p : ℕ} (ds : List ℕ) (hs : skip a ds = true)
    (hp : p.Prime) (ha : a ≤ p) : a + ds.length ≤ p := by
  induction ds generalizing a with
  | nil => simpa using ha
  | cons d ds ih =>
    simp only [skip, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hs
    have he : a ≠ p := by
      intro he
      have hd : d ∣ p := he ▸ Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd d hd with h|h <;> omega
    have := ih h4 (by omega)
    simp only [List.length_cons]
    omega

private theorem rows_sound {p n : ℕ} (rs : List Row) (hr : rows p (p^n) rs = true)
    (hp : p.Prime) {f : ℕ} (hf : n ≤ f) (hq : p^f ≤ 11463) :
    ∃ r : Row, r.check p (p^f) = true := by
  induction rs generalizing n with
  | nil =>
    simp only [rows,decide_eq_true_eq] at hr
    have := Nat.pow_le_pow_right hp.pos hf
    omega
  | cons r l ih =>
    simp only [rows, Bool.and_eq_true] at hr
    rcases hf.eq_or_lt with he|hlt
    · exact ⟨r,he ▸ hr.1⟩
    · exact ih (n:=n+1) (by rw [pow_succ]; exact hr.2) hlt

theorem segment_sound {a b : ℕ} (xs : List Item) (hx : segment a b xs = true) :
    Coverage a b := by
  induction xs generalizing a with
  | nil =>
    simp only [segment,beq_iff_eq] at hx
    intro p f hp ha hb
    omega
  | cons i l ih =>
    intro p f hp ha hb hf hq
    simp only [segment, Bool.and_eq_true] at hx
    have hn := skip_sound i.ds hx.1.1 hp ha
    rcases hn.eq_or_lt with he|hlt
    · rw [he] at hx
      exact rows_sound (n:=1) i.rs (by rw [pow_one]; exact hx.1.2) hp hf hq
    · exact ih hx.2 p f hp hlt hb hf hq

end Fermat57.DSeptic
end
