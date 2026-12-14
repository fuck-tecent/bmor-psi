import Conjectures.PlanarJacobian.WindowBranch1Certificate.TopRight
import Conjectures.PlanarJacobian.WindowBranch1Certificate.Poly4
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL1
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL2
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL3
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL4
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL5
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL6
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataL7

namespace B1EvalSystem
open B1BranchRows B1Poly5 B1DataAD B1TopRight B1LayerCommon B1Poly4
open B1DataL1 B1DataL2 B1DataL3 B1DataL4 B1DataL5 B1DataL6 B1DataL7

-- ============================================================================
-- 1. Computable dot products and bilinear pair sums for G1..G7
-- ============================================================================

def dotG {R α : Type*} (z : α) (add : α → α → α) (sc : R → α → α) : List R → List α → α
  | c :: cs, x :: xs => add (sc c x) (dotG z add sc cs xs)
  | _, _ => z

theorem eval_dotG {R α : Type*} [CommRing R]
    (z : α) (add : α → α → α) (sc : R → α → α) (ev : α → R)
    (hz : ev z = 0)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hsc : ∀ c a, ev (sc c a) = c * ev a) :
    ∀ (cs : List R) (xs : List α), cs.length = xs.length →
      ev (dotG z add sc cs xs) =
        ∑ k ∈ Finset.range xs.length, cs.getD k 0 * ev (xs.getD k z)
  | [], [], _ => by simp [dotG, hz]
  | c :: cs, x :: xs, hlen => by
    simp only [dotG, List.length_cons, Finset.sum_range_succ', hadd, hsc]
    have hlen' : cs.length = xs.length := by simpa using hlen
    rw [eval_dotG z add sc ev hz hadd hsc cs xs hlen']
    have h0 : (c :: cs).getD 0 0 = c := rfl
    have hx0 : (x :: xs).getD 0 z = x := rfl
    rw [h0, hx0, add_comm]
    rfl
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem map_dotG {R S α β : Type*}
    (f : R → S) (g : α → β)
    (zA : α) (addA : α → α → α) (scA : R → α → α)
    (zB : β) (addB : β → β → β) (scB : S → β → β)
    (hz : g zA = zB)
    (hadd : ∀ a b, g (addA a b) = addB (g a) (g b))
    (hsc : ∀ c a, g (scA c a) = scB (f c) (g a)) :
    ∀ (cs : List R) (xs : List α),
      g (dotG zA addA scA cs xs) = dotG zB addB scB (cs.map f) (xs.map g)
  | [], [] => by simp [dotG, hz]
  | [], _ :: _ => by simp [dotG, hz]
  | _ :: _, [] => by simp [dotG, hz]
  | c :: cs, x :: xs => by
    simp only [dotG, List.map_cons, hadd, hsc]
    rw [map_dotG f g zA addA scA zB addB scB hz hadd hsc cs xs]

abbrev dotG2 {R : Type*} [CommRing R] : List R → List (G2 R) → G2 R := dotG G2.zero G2.add G2.sc
abbrev dotG3 {R : Type*} [CommRing R] : List R → List (G3 R) → G3 R := dotG G3.zero G3.add G3.sc
abbrev dotG4 {R : Type*} [CommRing R] : List R → List (G4 R) → G4 R := dotG G4.zero G4.add G4.sc
abbrev dotG5 {R : Type*} [CommRing R] : List R → List (G5 R) → G5 R := dotG G5.zero G5.add G5.sc
abbrev dotG6 {R : Type*} [CommRing R] : List R → List (G6 R) → G6 R := dotG G6.zero G6.add G6.sc
abbrev dotG7 {R : Type*} [CommRing R] : List R → List (G7 R) → G7 R := dotG G7.zero G7.add G7.sc

def bilPairAux {R α β γ : Type*} [CommRing R]
    (zero : γ) (add : γ → γ → γ) (sc : R → γ → γ) (mul : α → β → γ)
    (u v puLo qvLo qvLen qvPLen m : ℕ)
    (xsU : List α) (xsV : List β) (zA : α) (zB : β) : ℕ → γ
  | 0 => zero
  | ci + 1 =>
    let i := puLo + ci
    let rest := bilPairAux zero add sc mul u v puLo qvLo qvLen qvPLen m xsU xsV zA zB ci
    if i ≤ m + 1 then
      let j := m + 1 - i
      if qvLo ≤ j ∧ j < qvLo + qvLen then
        let c : ℤ := (2 - (u : ℤ)) * (j : ℤ) - (3 - (v : ℤ)) * (i : ℤ)
        if c = 0 then rest
        else add (sc (c : R) (mul (xsU.getD ci zA) (xsV.getD (qvPLen + (j - qvLo)) zB))) rest
      else rest
    else rest

theorem map_bilPairAux {R S α1 β1 γ1 α2 β2 γ2 : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (mA : α1 → α2) (mB : β1 → β2) (mC : γ1 → γ2)
    (z1 : γ1) (add1 : γ1 → γ1 → γ1) (sc1 : R → γ1 → γ1) (mul1 : α1 → β1 → γ1)
    (z2 : γ2) (add2 : γ2 → γ2 → γ2) (sc2 : S → γ2 → γ2) (mul2 : α2 → β2 → γ2)
    (zA1 : α1) (zB1 : β1) (zA2 : α2) (zB2 : β2)
    (hz : mC z1 = z2) (hadd : ∀ a b, mC (add1 a b) = add2 (mC a) (mC b))
    (hsc : ∀ c a, mC (sc1 c a) = sc2 (φ c) (mC a))
    (hmul : ∀ a b, mC (mul1 a b) = mul2 (mA a) (mB b))
    (hzA : mA zA1 = zA2) (hzB : mB zB1 = zB2)
    (u v puLo qvLo qvLen qvPLen m : ℕ) (xsU : List α1) (xsV : List β1) :
    ∀ n : ℕ,
      mC (bilPairAux z1 add1 sc1 mul1 u v puLo qvLo qvLen qvPLen m xsU xsV zA1 zB1 n) =
        bilPairAux z2 add2 sc2 mul2 u v puLo qvLo qvLen qvPLen m (xsU.map mA) (xsV.map mB) zA2 zB2 n
  | 0 => by simp [bilPairAux, hz]
  | ci + 1 => by
    simp only [bilPairAux]
    have ih := map_bilPairAux φ mA mB mC z1 add1 sc1 mul1 z2 add2 sc2 mul2 zA1 zB1 zA2 zB2
      hz hadd hsc hmul hzA hzB u v puLo qvLo qvLen qvPLen m xsU xsV ci
    have hgetA : mA (xsU.getD ci zA1) = (xsU.map mA).getD ci zA2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xsU[ci]? <;> simp [hzA]
    have hgetB : ∀ k, mB (xsV.getD k zB1) = (xsV.map mB).getD k zB2 := by
      intro k
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xsV[k]? <;> simp [hzB]
    split_ifs
    · exact ih
    · rw [hadd, hsc, map_intCast, hmul, hgetA, hgetB, ih]
    · exact ih
    · exact ih

theorem eval_bilPairAux_range {R α β γ : Type*} [CommRing R]
    (zero : γ) (add : γ → γ → γ) (sc : R → γ → γ) (mul : α → β → γ)
    (evA : α → R) (evB : β → R) (evC : γ → R)
    (hz : evC zero = 0)
    (hadd : ∀ a b, evC (add a b) = evC a + evC b)
    (hsc : ∀ c a, evC (sc c a) = c * evC a)
    (hmul : ∀ a b, evC (mul a b) = evA a * evB b)
    (u v puLo qvLo qvLen qvPLen m : ℕ)
    (xsU : List α) (xsV : List β) (zA : α) (zB : β) :
    ∀ n : ℕ,
      evC (bilPairAux zero add sc mul u v puLo qvLo qvLen qvPLen m xsU xsV zA zB n) =
        ∑ ci ∈ Finset.range n,
          let i := puLo + ci
          if i ≤ m + 1 ∧ qvLo ≤ m + 1 - i ∧ m + 1 - i < qvLo + qvLen then
            (((2 : R) - u) * ((m + 1 - i : ℕ) : R) - ((3 : R) - v) * (i : R)) *
              evA (xsU.getD ci zA) * evB (xsV.getD (qvPLen + (m + 1 - i - qvLo)) zB)
          else 0
  | 0 => by simp [bilPairAux, hz]
  | ci + 1 => by
    rw [Finset.sum_range_succ, ← eval_bilPairAux_range zero add sc mul evA evB evC hz hadd hsc hmul
      u v puLo qvLo qvLen qvPLen m xsU xsV zA zB ci]
    dsimp only [bilPairAux]
    by_cases h1 : puLo + ci ≤ m + 1
    · by_cases h2 : qvLo ≤ m + 1 - (puLo + ci) ∧ m + 1 - (puLo + ci) < qvLo + qvLen
      · have hcond : puLo + ci ≤ m + 1 ∧ qvLo ≤ m + 1 - (puLo + ci) ∧ m + 1 - (puLo + ci) < qvLo + qvLen :=
          ⟨h1, h2.1, h2.2⟩
        by_cases hc : (2 - (u : ℤ)) * ((m + 1 - (puLo + ci) : ℕ) : ℤ) - (3 - (v : ℤ)) * ((puLo + ci : ℕ) : ℤ) = 0
        · rw [if_pos h1, if_pos h2, if_pos hc, if_pos hcond]
          have hcR : (((2 : R) - u) * ((m + 1 - (puLo + ci) : ℕ) : R) - ((3 : R) - v) * ((puLo + ci : ℕ) : R)) = 0 := by
            have hcast := congrArg (Int.cast : ℤ → R) hc
            push_cast at hcast
            simpa using hcast
          rw [hcR, zero_mul, zero_mul, add_zero]
        · rw [if_pos h1, if_pos h2, if_neg hc, if_pos hcond, hadd, hsc, hmul]
          push_cast; ring
      · have hcond : ¬(puLo + ci ≤ m + 1 ∧ qvLo ≤ m + 1 - (puLo + ci) ∧ m + 1 - (puLo + ci) < qvLo + qvLen) :=
          fun h => h2 ⟨h.2.1, h.2.2⟩
        rw [if_pos h1, if_neg h2, if_neg hcond, add_zero]
    · have hcond : ¬(puLo + ci ≤ m + 1 ∧ qvLo ≤ m + 1 - (puLo + ci) ∧ m + 1 - (puLo + ci) < qvLo + qvLen) :=
        fun h => h1 h.1
      rw [if_neg h1, if_neg hcond, add_zero]

-- Bilinear pair helper using LSpec
def bilPair {R α β γ : Type*} [CommRing R]
    (zero : γ) (add : γ → γ → γ) (sc : R → γ → γ) (mul : α → β → γ)
    (spU spV : LSpec) (m : ℕ) (xsU : List α) (xsV : List β) (zA : α) (zB : β) : γ :=
  bilPairAux zero add sc mul spU.L spV.L spU.pLo spV.qLo spV.qLen spV.pLen m xsU xsV zA zB spU.pLen

def rhs2 {R : Type*} [CommRing R] (m21 : R) (x1 : List (G1 R)) : List (G2 R) :=
  (List.range 19).map fun r =>
    (bilPair G2.zero G2.add G2.sc mul11 spec1 spec1 (1 + r) x1 x1 G1.zero G1.zero).sc m21

def rhs3 {R : Type*} [CommRing R] (m31 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) : List (G3 R) :=
  (List.range 19).map fun r =>
    ((bilPair G3.zero G3.add G3.sc mul12 spec1 spec2 (1 + r) x1 x2 G1.zero G2.zero).add
     (bilPair G3.zero G3.add G3.sc (fun a b => mul12 b a) spec2 spec1 (1 + r) x2 x1 G2.zero G1.zero)).sc m31

def rhs4 {R : Type*} [CommRing R] (m41 m42 : R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) : List (G4 R) :=
  (List.range 19).map fun r =>
    (((bilPair G4.zero G4.add G4.sc mul13 spec1 spec3 r x1 x3 G1.zero G3.zero).add
      (bilPair G4.zero G4.add G4.sc (fun a b => mul13 b a) spec3 spec1 r x3 x1 G3.zero G1.zero)).sc m41).add
     ((bilPair G4.zero G4.add G4.sc mul22 spec2 spec2 r x2 x2 G2.zero G2.zero).sc m42)

def rhs5 {R : Type*} [CommRing R] (m51 m52 : R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) (x4 : List (G4 R)) : List (G5 R) :=
  (List.range 18).map fun r =>
    (((bilPair G5.zero G5.add G5.sc mul14 spec1 spec4 r x1 x4 G1.zero G4.zero).add
      (bilPair G5.zero G5.add G5.sc (fun a b => mul14 b a) spec4 spec1 r x4 x1 G4.zero G1.zero)).sc m51).add
    (((bilPair G5.zero G5.add G5.sc mul23 spec2 spec3 r x2 x3 G2.zero G3.zero).add
      (bilPair G5.zero G5.add G5.sc (fun a b => mul23 b a) spec3 spec2 r x3 x2 G3.zero G2.zero)).sc m52)

def rhs6 {R : Type*} [CommRing R] (m61 m62 m63 : R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) : List (G6 R) :=
  (List.range 17).map fun r =>
    ((((bilPair G6.zero G6.add G6.sc mul15 spec1 spec5 r x1 x5 G1.zero G5.zero).add
       (bilPair G6.zero G6.add G6.sc (fun a b => mul15 b a) spec5 spec1 r x5 x1 G5.zero G1.zero)).sc m61).add
     (((bilPair G6.zero G6.add G6.sc mul24 spec2 spec4 r x2 x4 G2.zero G4.zero).add
       (bilPair G6.zero G6.add G6.sc (fun a b => mul24 b a) spec4 spec2 r x4 x2 G4.zero G2.zero)).sc m62)).add
     ((bilPair G6.zero G6.add G6.sc mul33 spec3 spec3 r x3 x3 G3.zero G3.zero).sc m63)

def rhs7 {R : Type*} [CommRing R] (m71 m72 m73 : R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) (x6 : List (G6 R)) : List (G7 R) :=
  (List.range 16).map fun r =>
    ((((bilPair G7.zero G7.add G7.sc mul16 spec1 spec6 r x1 x6 G1.zero G6.zero).add
       (bilPair G7.zero G7.add G7.sc (fun a b => mul16 b a) spec6 spec1 r x6 x1 G6.zero G1.zero)).sc m71).add
     (((bilPair G7.zero G7.add G7.sc mul25 spec2 spec5 r x2 x5 G2.zero G5.zero).add
       (bilPair G7.zero G7.add G7.sc (fun a b => mul25 b a) spec5 spec2 r x5 x2 G5.zero G2.zero)).sc m72)).add
     (((bilPair G7.zero G7.add G7.sc mul34 spec3 spec4 r x3 x4 G3.zero G4.zero).add
       (bilPair G7.zero G7.add G7.sc (fun a b => mul34 b a) spec4 spec3 r x4 x3 G4.zero G3.zero)).sc m73)

-- ============================================================================
-- 2. Layer coefficients structs (flat Lists, DecidableEq, functorial)
-- ============================================================================

structure Coeffs1 (R : Type*) where
  dNb1 : R
  nb1 : List (R × R)
  deriving DecidableEq

structure Coeffs2 (R : Type*) where
  k2 : R
  s2 : R
  m21 : R
  prow : List (List R)
  fcs : List (R × R)
  deriving DecidableEq

structure Coeffs3 (R : Type*) where
  k3 : R
  s3 : R
  k3D11 : R
  s3D11 : R
  m31 : R
  prow : List (List R)
  fcs : List (R × R)
  deriving DecidableEq

structure Coeffs4 (R : Type*) where
  k4 : R
  s4 : R
  m41 : R
  m42 : R
  prow : List (List R)
  fcs : List R
  deriving DecidableEq

structure Coeffs5 (R : Type*) where
  m51 : R
  m52 : R
  prow : List (List R)
  cop0 : List R
  deriving DecidableEq

structure Coeffs6 (R : Type*) where
  m61 : R
  m62 : R
  m63 : R
  prow : List (List R)
  cop0 : List R
  cop1 : List R
  deriving DecidableEq

structure Coeffs7 (R : Type*) where
  m71 : R
  m72 : R
  m73 : R
  cop0 : List R
  cop1 : List R
  cop2 : List R
  deriving DecidableEq

def Coeffs1.map {R S : Type*} (f : R → S) (c : Coeffs1 R) : Coeffs1 S :=
  ⟨f c.dNb1, c.nb1.map fun p => (f p.1, f p.2)⟩
def Coeffs2.map {R S : Type*} (f : R → S) (c : Coeffs2 R) : Coeffs2 S :=
  ⟨f c.k2, f c.s2, f c.m21, c.prow.map (List.map f), c.fcs.map fun p => (f p.1, f p.2)⟩
def Coeffs3.map {R S : Type*} (f : R → S) (c : Coeffs3 R) : Coeffs3 S :=
  ⟨f c.k3, f c.s3, f c.k3D11, f c.s3D11, f c.m31, c.prow.map (List.map f), c.fcs.map fun p => (f p.1, f p.2)⟩
def Coeffs4.map {R S : Type*} (f : R → S) (c : Coeffs4 R) : Coeffs4 S :=
  ⟨f c.k4, f c.s4, f c.m41, f c.m42, c.prow.map (List.map f), c.fcs.map f⟩
def Coeffs5.map {R S : Type*} (f : R → S) (c : Coeffs5 R) : Coeffs5 S :=
  ⟨f c.m51, f c.m52, c.prow.map (List.map f), c.cop0.map f⟩
def Coeffs6.map {R S : Type*} (f : R → S) (c : Coeffs6 R) : Coeffs6 S :=
  ⟨f c.m61, f c.m62, f c.m63, c.prow.map (List.map f), c.cop0.map f, c.cop1.map f⟩
def Coeffs7.map {R S : Type*} (f : R → S) (c : Coeffs7 R) : Coeffs7 S :=
  ⟨f c.m71, f c.m72, f c.m73, c.cop0.map f, c.cop1.map f, c.cop2.map f⟩

def evalListQ5 {R : Type*} [CommRing R] (w : R) (l : List Q5) : List R :=
  l.map fun q => eval5 q w

def fcsPairAt {R : Type*} [CommRing R] (w : R) (l : List (ℕ × Q5)) : R × R :=
  match l with
  | [(_, a), (_, b)] => (eval5 a w, eval5 b w)
  | _ => (0, 0)

def fcsOneAt {R : Type*} [CommRing R] (w : R) (l : List (ℕ × Q5)) : R :=
  match l with
  | [(_, a)] => eval5 a w
  | _ => 0

def pcs3 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,19]
def pcs4 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18]

def coeffs1Of {R : Type*} [CommRing R] (w : R) : Coeffs1 R :=
  ⟨(dNb1 : R), (List.range 17).map fun pc => (eval5 (nb1Row pc).1 w, eval5 (nb1Row pc).2 w)⟩

def coeffs2Of {R : Type*} [CommRing R] (w : R) : Coeffs2 R :=
  let n1 : R := (dNb1 : R)
  let d2 : R := (dL2 : R)
  let k2 : R := n1 ^ 2
  ⟨k2, k2 * d2, (8788 : R),
   (List.range 18).map fun pc => evalListQ5 w (prow2 pc),
   (List.range 18).map fun pc => fcsPairAt w (fcs2 pc)⟩

def coeffs3Of {R : Type*} [CommRing R] (w : R) : Coeffs3 R :=
  let d0 : R := (8788 : R)
  let n1 : R := (dNb1 : R)
  let d2 : R := (dL2 : R)
  let d3 : R := (dL3 : R)
  let k3div : R := n1 ^ 3 * d2
  let s3div : R := k3div * d3
  let d11 : R := eval5 (Dint 11) w
  ⟨d0 * k3div, d0 * s3div, 4 * k3div * d11, 4 * s3div * d11, d0 ^ 2,
   pcs3.map fun pc => evalListQ5 w (prow3 pc),
   pcs3.map fun pc => fcsPairAt w (fcs3 pc)⟩

def coeffs4Of {R : Type*} [CommRing R] (w : R) : Coeffs4 R :=
  let d0 : R := (8788 : R)
  let n1 : R := (dNb1 : R)
  let d2 : R := (dL2 : R)
  let d3 : R := (dL3 : R)
  let d4 : R := (dL4 : R)
  let k4 : R := n1 ^ 4 * d2 ^ 2 * d3
  ⟨k4, k4 * d4, d2, d0 * d3,
   pcs4.map fun pc => evalListQ5 w (prow4 pc),
   pcs4.map fun pc => fcsOneAt w (fcs4 pc)⟩

def coeffs5Of {R : Type*} [CommRing R] (w : R) : Coeffs5 R :=
  ⟨(8788 : R), (dL4 : R),
   (List.range 17).map fun pc => evalListQ5 w (prow5 pc),
   evalListQ5 w (cop5 0)⟩

def coeffs6Of {R : Type*} [CommRing R] (w : R) : Coeffs6 R :=
  let d0 : R := (8788 : R)
  let d2 : R := (dL2 : R)
  let d3 : R := (dL3 : R)
  let d4 : R := (dL4 : R)
  let d5 : R := (dL5 : R)
  ⟨d0 ^ 2 * d2 * d3, d0 ^ 2 * d3 * d5, d2 * d4 * d5,
   (List.range 15).map fun pc => evalListQ5 w (prow6 pc),
   evalListQ5 w (cop6 0),
   evalListQ5 w (cop6 1)⟩

def coeffs7Of {R : Type*} [CommRing R] (w : R) : Coeffs7 R :=
  let d0 : R := (8788 : R)
  let d3 : R := (dL3 : R)
  let d5 : R := (dL5 : R)
  let d6 : R := (dL6 : R)
  ⟨1, d0 * d3 * d6, d5 * d6,
   evalListQ5 w (cop7 0),
   evalListQ5 w (cop7 1),
   evalListQ5 w (cop7 2)⟩

-- ============================================================================
-- 3. Layer-by-layer computable runners runL1..runL7 & runLayers
-- ============================================================================

def runL1 {R : Type*} [CommRing R] (c : Coeffs1 R) : List (G1 R) :=
  (c.nb1.map fun ab => (⟨-(3 * ab.2), -ab.1⟩ : G1 R)) ++
  [G1.varR c.dNb1, G1.const (3 * c.dNb1)]

def runL2FromRhs {R : Type*} [CommRing R] (c : Coeffs2 R) (r2 : List (G2 R)) : List (G2 R) :=
  let kx18 := G2.varH c.k2
  let kx19 := G2.const (3 * c.k2)
  let sols := (c.prow.zip c.fcs).map fun pf =>
    let s := ((dotG2 pf.1 r2).add (kx18.sc pf.2.1)).add (kx19.sc pf.2.2)
    s.sc (-1)
  sols ++ [G2.varH c.s2, G2.const (3 * c.s2)]

def runL2 {R : Type*} [CommRing R] (c : Coeffs2 R) (x1 : List (G1 R)) : List (G2 R) :=
  runL2FromRhs c (rhs2 c.m21 x1)

def runL3FromRhs {R : Type*} [CommRing R] (c : Coeffs3 R) (r3 : List (G3 R)) : List (G3 R) :=
  let kx17 := G3.varA1 c.k3
  let kx18 := G3.varB1 c.k3D11 (-(3 * c.k3)) (2 * c.k3)
  let sols := (c.prow.zip c.fcs).map fun pf =>
    let s := ((dotG3 pf.1 r3).add (kx17.sc pf.2.1)).add (kx18.sc pf.2.2)
    s.sc (-1)
  sols.take 17 ++ [G3.varA1 c.s3, G3.varB1 c.s3D11 (-(3 * c.s3)) (2 * c.s3), sols.getD 17 G3.zero]

def runL3 {R : Type*} [CommRing R] (c : Coeffs3 R) (x1 : List (G1 R)) (x2 : List (G2 R)) : List (G3 R) :=
  runL3FromRhs c (rhs3 c.m31 x1 x2)

def runL4FromRhs {R : Type*} [CommRing R] (c : Coeffs4 R) (r4 : List (G4 R)) : List (G4 R) :=
  let kx17 := G4.varA0 c.k4
  let sols := (c.prow.zip c.fcs).map fun pf =>
    let s := (dotG4 pf.1 r4).add (kx17.sc pf.2)
    s.sc (-1)
  sols.take 17 ++ [G4.varA0 c.s4, sols.getD 17 G4.zero]

def runL4 {R : Type*} [CommRing R] (c : Coeffs4 R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) : List (G4 R) :=
  runL4FromRhs c (rhs4 c.m41 c.m42 x1 x2 x3)

def runL5FromRhs {R : Type*} [CommRing R] (c : Coeffs5 R) (r5 : List (G5 R)) : List (G5 R) × G5 R :=
  let x5 := c.prow.map fun pr => (dotG5 pr r5).sc (-1)
  let f1 := dotG5 c.cop0 r5
  (x5, f1)

def runL5 {R : Type*} [CommRing R] (c : Coeffs5 R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) (x4 : List (G4 R)) : List (G5 R) × G5 R :=
  runL5FromRhs c (rhs5 c.m51 c.m52 x1 x2 x3 x4)

def runL6FromRhs {R : Type*} [CommRing R] (c : Coeffs6 R) (r6 : List (G6 R)) : List (G6 R) × G6 R × G6 R :=
  let x6 := c.prow.map fun pr => (dotG6 pr r6).sc (-1)
  let f2 := dotG6 c.cop0 r6
  let f3 := dotG6 c.cop1 r6
  (x6, f2, f3)

def runL6 {R : Type*} [CommRing R] (c : Coeffs6 R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) : List (G6 R) × G6 R × G6 R :=
  runL6FromRhs c (rhs6 c.m61 c.m62 c.m63 x1 x2 x3 x4 x5)

def runL7FromRhs {R : Type*} [CommRing R] (c : Coeffs7 R) (r7 : List (G7 R)) : G7 R × G7 R × G7 R :=
  (dotG7 c.cop0 r7, dotG7 c.cop1 r7, dotG7 c.cop2 r7)

def runL7 {R : Type*} [CommRing R] (c : Coeffs7 R)
    (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) (x6 : List (G6 R)) : G7 R × G7 R × G7 R :=
  runL7FromRhs c (rhs7 c.m71 c.m72 c.m73 x1 x2 x3 x4 x5 x6)

structure SysOut (R : Type*) where
  f1 : G5 R
  f2 : G6 R
  f3 : G6 R
  g1 : G7 R
  g2 : G7 R
  g3 : G7 R
  deriving DecidableEq

def SysOut.map {R S : Type*} (φ : R → S) (o : SysOut R) : SysOut S :=
  ⟨o.f1.map φ, o.f2.map φ, o.f3.map φ, o.g1.map φ, o.g2.map φ, o.g3.map φ⟩

def runAll {R : Type*} [CommRing R]
    (c1 : Coeffs1 R) (c2 : Coeffs2 R) (c3 : Coeffs3 R) (c4 : Coeffs4 R)
    (c5 : Coeffs5 R) (c6 : Coeffs6 R) (c7 : Coeffs7 R) : SysOut R :=
  let x1 := runL1 c1
  let x2 := runL2 c2 x1
  let x3 := runL3 c3 x1 x2
  let x4 := runL4 c4 x1 x2 x3
  let (x5, f1) := runL5 c5 x1 x2 x3 x4
  let (x6, f2, f3) := runL6 c6 x1 x2 x3 x4 x5
  let (g1, g2, g3) := runL7 c7 x1 x2 x3 x4 x5 x6
  ⟨f1, f2, f3, g1, g2, g3⟩

def sysOf {R : Type*} [CommRing R] (w : R) : SysOut R :=
  runAll (coeffs1Of w) (coeffs2Of w) (coeffs3Of w) (coeffs4Of w)
    (coeffs5Of w) (coeffs6Of w) (coeffs7Of w)

-- ============================================================================
-- 4. Functoriality under any ring homomorphism φ : R →+* S
-- ============================================================================

private theorem map_evalListQ5 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) (l : List Q5) :
    (evalListQ5 w l).map φ = evalListQ5 (φ w) l := by
  simp [evalListQ5, List.map_map, Function.comp_def, map_eval5]

private theorem map_fcsPairAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) (l : List (ℕ × Q5)) :
    let p := fcsPairAt w l; (φ p.1, φ p.2) = fcsPairAt (φ w) l := by
  rcases l with _ | ⟨⟨_, a⟩, _ | ⟨⟨_, b⟩, _ | ⟨_, _⟩⟩⟩ <;> simp [fcsPairAt, map_eval5]

private theorem map_fcsOneAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) (l : List (ℕ × Q5)) :
    φ (fcsOneAt w l) = fcsOneAt (φ w) l := by
  rcases l with _ | ⟨⟨_, a⟩, _ | ⟨_, _⟩⟩ <;> simp [fcsOneAt, map_eval5]

theorem map_coeffs1Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs1Of w).map φ = coeffs1Of (φ w) := by
  simp [Coeffs1.map, coeffs1Of, List.map_map, Function.comp_def, map_eval5]

theorem map_coeffs2Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs2Of w).map φ = coeffs2Of (φ w) := by
  simp [Coeffs2.map, coeffs2Of, List.map_map, Function.comp_def, map_evalListQ5, map_fcsPairAt, map_ofNat]

theorem map_coeffs3Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs3Of w).map φ = coeffs3Of (φ w) := by
  simp [Coeffs3.map, coeffs3Of, List.map_map, Function.comp_def, map_evalListQ5, map_fcsPairAt, map_eval5, map_ofNat]

theorem map_coeffs4Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs4Of w).map φ = coeffs4Of (φ w) := by
  simp [Coeffs4.map, coeffs4Of, List.map_map, Function.comp_def, map_evalListQ5, map_fcsOneAt, map_ofNat]

theorem map_coeffs5Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs5Of w).map φ = coeffs5Of (φ w) := by
  simp [Coeffs5.map, coeffs5Of, List.map_map, Function.comp_def, map_evalListQ5, map_ofNat]

theorem map_coeffs6Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs6Of w).map φ = coeffs6Of (φ w) := by
  simp [Coeffs6.map, coeffs6Of, List.map_map, Function.comp_def, map_evalListQ5, map_ofNat]

theorem map_coeffs7Of {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (coeffs7Of w).map φ = coeffs7Of (φ w) := by
  simp [Coeffs7.map, coeffs7Of, map_evalListQ5, map_ofNat]

private theorem map_zip {α β γ δ : Type*} (f : α → γ) (g : β → δ) :
    ∀ (l1 : List α) (l2 : List β),
      (l1.zip l2).map (fun p => (f p.1, g p.2)) = (l1.map f).zip (l2.map g)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [List.zip_cons_cons, map_zip f g as bs]

private theorem map_getD_eq {α β : Type*} (f : α → β) (l : List α) (n : ℕ) (zA : α) (zB : β) (hz : f zA = zB) :
    f (l.getD n zA) = (l.map f).getD n zB := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp [hz]

private theorem map_runL1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : Coeffs1 R) :
    (runL1 c).map (G1.map φ) = runL1 (c.map φ) := by
  simp [runL1, Coeffs1.map, List.map_append, List.map_map, Function.comp_def, G1.map, G1.varR, G1.const, map_ofNat]

private theorem map_rhs2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m21 : R) (x1 : List (G1 R)) :
    (rhs2 m21 x1).map (G2.map φ) = rhs2 (φ m21) (x1.map (G1.map φ)) := by
  simp only [rhs2, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G2.map_sc φ]
  congr 1
  exact map_bilPairAux φ (G1.map φ) (G1.map φ) (G2.map φ)
    G2.zero G2.add G2.sc mul11 G2.zero G2.add G2.sc mul11 G1.zero G1.zero G1.zero G1.zero
    (G2.map_zero φ) (G2.map_add φ) (G2.map_sc φ) (map_mul11 φ) (G1.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs2 R) (x1 : List (G1 R)) :
    (runL2 c x1).map (G2.map φ) = runL2 (c.map φ) (x1.map (G1.map φ)) := by
  dsimp only [runL2, runL2FromRhs, Coeffs2.map]
  rw [← map_rhs2 φ]
  simp only [List.map_append, List.map_cons, List.map_nil]
  congr 1
  · rw [← map_zip (List.map φ) (fun p : R × R => (φ p.1, φ p.2)), List.map_map, List.map_map]
    apply List.map_congr_left; intro pf _
    simp only [Function.comp_def]
    rw [G2.map_sc φ, map_neg, map_one, G2.map_add φ, G2.map_add φ, G2.map_sc φ, G2.map_sc φ]
    rw [map_dotG φ (G2.map φ) G2.zero G2.add G2.sc G2.zero G2.add G2.sc (G2.map_zero φ) (G2.map_add φ) (G2.map_sc φ)]
    simp [G2.map, G2.varH, G2.const, map_ofNat]
  · simp [G2.map, G2.varH, G2.const, map_ofNat]

private theorem map_rhs3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m31 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) :
    (rhs3 m31 x1 x2).map (G3.map φ) = rhs3 (φ m31) (x1.map (G1.map φ)) (x2.map (G2.map φ)) := by
  simp only [rhs3, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G3.map_sc φ, G3.map_add φ]
  congr 1
  congr 1
  · exact map_bilPairAux φ (G1.map φ) (G2.map φ) (G3.map φ)
      G3.zero G3.add G3.sc mul12 G3.zero G3.add G3.sc mul12 G1.zero G2.zero G1.zero G2.zero
      (G3.map_zero φ) (G3.map_add φ) (G3.map_sc φ) (map_mul12 φ) (G1.map_zero φ) (G2.map_zero φ) _ _ _ _ _ _ _ _ _ _
  · exact map_bilPairAux φ (G2.map φ) (G1.map φ) (G3.map φ)
      G3.zero G3.add G3.sc (fun a b => mul12 b a) G3.zero G3.add G3.sc (fun a b => mul12 b a)
      G2.zero G1.zero G2.zero G1.zero
      (G3.map_zero φ) (G3.map_add φ) (G3.map_sc φ) (fun a b => map_mul12 φ b a)
      (G2.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs3 R) (x1 : List (G1 R)) (x2 : List (G2 R)) :
    (runL3 c x1 x2).map (G3.map φ) = runL3 (c.map φ) (x1.map (G1.map φ)) (x2.map (G2.map φ)) := by
  dsimp only [runL3, runL3FromRhs, Coeffs3.map]
  rw [← map_rhs3 φ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_take]
  have hsols :
      ((c.prow.zip c.fcs).map fun pf =>
        (((dotG3 pf.1 (rhs3 c.m31 x1 x2)).add ((G3.varA1 c.k3).sc pf.2.1)).add
          ((G3.varB1 c.k3D11 (-(3 * c.k3)) (2 * c.k3)).sc pf.2.2)).sc (-1)).map (G3.map φ) =
      ((c.prow.map (List.map φ)).zip (c.fcs.map fun p => (φ p.1, φ p.2))).map fun pf =>
        (((dotG3 pf.1 ((rhs3 c.m31 x1 x2).map (G3.map φ))).add ((G3.varA1 (φ c.k3)).sc pf.2.1)).add
          ((G3.varB1 (φ c.k3D11) (-(3 * φ c.k3)) (2 * φ c.k3)).sc pf.2.2)).sc (-1) := by
    rw [← map_zip (List.map φ) (fun p : R × R => (φ p.1, φ p.2)), List.map_map, List.map_map]
    apply List.map_congr_left; intro pf _
    simp only [Function.comp_def]
    rw [G3.map_sc φ, map_neg, map_one, G3.map_add φ, G3.map_add φ, G3.map_sc φ, G3.map_sc φ]
    rw [map_dotG φ (G3.map φ) G3.zero G3.add G3.sc G3.zero G3.add G3.sc (G3.map_zero φ) (G3.map_add φ) (G3.map_sc φ)]
    simp [G3.map, G3.varA1, G3.varB1, map_ofNat]
  rw [hsols]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨by simp [G3.map, G3.varA1], by simp [G3.map, G3.varB1, map_ofNat], ?_⟩
  rw [map_getD_eq (G3.map φ) _ 17 G3.zero G3.zero (G3.map_zero φ), hsols]

private theorem map_rhs4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m41 m42 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) :
    (rhs4 m41 m42 x1 x2 x3).map (G4.map φ) =
      rhs4 (φ m41) (φ m42) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ)) := by
  simp only [rhs4, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G4.map_add φ, G4.map_sc φ, G4.map_add φ, G4.map_sc φ]
  congr 1
  · congr 1
    congr 1
    · exact map_bilPairAux φ (G1.map φ) (G3.map φ) (G4.map φ)
        G4.zero G4.add G4.sc mul13 G4.zero G4.add G4.sc mul13 G1.zero G3.zero G1.zero G3.zero
        (G4.map_zero φ) (G4.map_add φ) (G4.map_sc φ) (map_mul13 φ) (G1.map_zero φ) (G3.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · exact map_bilPairAux φ (G3.map φ) (G1.map φ) (G4.map φ)
        G4.zero G4.add G4.sc (fun a b => mul13 b a) G4.zero G4.add G4.sc (fun a b => mul13 b a)
        G3.zero G1.zero G3.zero G1.zero
        (G4.map_zero φ) (G4.map_add φ) (G4.map_sc φ) (fun a b => map_mul13 φ b a)
        (G3.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _
  · congr 1
    exact map_bilPairAux φ (G2.map φ) (G2.map φ) (G4.map φ)
      G4.zero G4.add G4.sc mul22 G4.zero G4.add G4.sc mul22 G2.zero G2.zero G2.zero G2.zero
      (G4.map_zero φ) (G4.map_add φ) (G4.map_sc φ) (map_mul22 φ) (G2.map_zero φ) (G2.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs4 R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) :
    (runL4 c x1 x2 x3).map (G4.map φ) =
      runL4 (c.map φ) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ)) := by
  dsimp only [runL4, runL4FromRhs, Coeffs4.map]
  rw [← map_rhs4 φ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_take]
  have hsols :
      ((c.prow.zip c.fcs).map fun pf =>
        ((dotG4 pf.1 (rhs4 c.m41 c.m42 x1 x2 x3)).add ((G4.varA0 c.k4).sc pf.2)).sc (-1)).map (G4.map φ) =
      ((c.prow.map (List.map φ)).zip (c.fcs.map φ)).map fun pf =>
        ((dotG4 pf.1 ((rhs4 c.m41 c.m42 x1 x2 x3).map (G4.map φ))).add ((G4.varA0 (φ c.k4)).sc pf.2)).sc (-1) := by
    rw [← map_zip (List.map φ) φ, List.map_map, List.map_map]
    apply List.map_congr_left; intro pf _
    simp only [Function.comp_def]
    rw [G4.map_sc φ, map_neg, map_one, G4.map_add φ, G4.map_sc φ]
    rw [map_dotG φ (G4.map φ) G4.zero G4.add G4.sc G4.zero G4.add G4.sc (G4.map_zero φ) (G4.map_add φ) (G4.map_sc φ)]
    simp [G4.map, G4.varA0]
  rw [hsols]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨by simp [G4.map, G4.varA0], ?_⟩
  rw [map_getD_eq (G4.map φ) _ 17 G4.zero G4.zero (G4.map_zero φ), hsols]

private theorem map_rhs5 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m51 m52 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) (x4 : List (G4 R)) :
    (rhs5 m51 m52 x1 x2 x3 x4).map (G5.map φ) =
      rhs5 (φ m51) (φ m52) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ)) (x4.map (G4.map φ)) := by
  simp only [rhs5, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G5.map_add φ, G5.map_sc φ, G5.map_add φ, G5.map_sc φ, G5.map_add φ]
  congr 1
  · congr 1; congr 1
    · exact map_bilPairAux φ (G1.map φ) (G4.map φ) (G5.map φ)
        G5.zero G5.add G5.sc mul14 G5.zero G5.add G5.sc mul14 G1.zero G4.zero G1.zero G4.zero
        (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) (map_mul14 φ) (G1.map_zero φ) (G4.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · exact map_bilPairAux φ (G4.map φ) (G1.map φ) (G5.map φ)
        G5.zero G5.add G5.sc (fun a b => mul14 b a) G5.zero G5.add G5.sc (fun a b => mul14 b a)
        G4.zero G1.zero G4.zero G1.zero
        (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) (fun a b => map_mul14 φ b a)
        (G4.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _
  · congr 1; congr 1
    · exact map_bilPairAux φ (G2.map φ) (G3.map φ) (G5.map φ)
        G5.zero G5.add G5.sc mul23 G5.zero G5.add G5.sc mul23 G2.zero G3.zero G2.zero G3.zero
        (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) (map_mul23 φ) (G2.map_zero φ) (G3.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · exact map_bilPairAux φ (G3.map φ) (G2.map φ) (G5.map φ)
        G5.zero G5.add G5.sc (fun a b => mul23 b a) G5.zero G5.add G5.sc (fun a b => mul23 b a)
        G3.zero G2.zero G3.zero G2.zero
        (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) (fun a b => map_mul23 φ b a)
        (G3.map_zero φ) (G2.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL5 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs5 R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R)) (x4 : List (G4 R)) :
    let res := runL5 c x1 x2 x3 x4
    (res.1.map (G5.map φ), res.2.map φ) =
      runL5 (c.map φ) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ)) (x4.map (G4.map φ)) := by
  dsimp only [runL5, runL5FromRhs, Coeffs5.map]
  rw [← map_rhs5 φ]
  apply Prod.ext
  · simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro pr _
    rw [G5.map_sc φ, map_neg, map_one]
    congr 1
    exact map_dotG φ (G5.map φ) G5.zero G5.add G5.sc G5.zero G5.add G5.sc (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) _ _
  · exact map_dotG φ (G5.map φ) G5.zero G5.add G5.sc G5.zero G5.add G5.sc (G5.map_zero φ) (G5.map_add φ) (G5.map_sc φ) _ _

private theorem map_rhs6 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m61 m62 m63 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) :
    (rhs6 m61 m62 m63 x1 x2 x3 x4 x5).map (G6.map φ) =
      rhs6 (φ m61) (φ m62) (φ m63) (x1.map (G1.map φ)) (x2.map (G2.map φ))
        (x3.map (G3.map φ)) (x4.map (G4.map φ)) (x5.map (G5.map φ)) := by
  simp only [rhs6, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G6.map_add φ, G6.map_add φ, G6.map_sc φ, G6.map_add φ, G6.map_sc φ, G6.map_add φ, G6.map_sc φ]
  congr 1
  · congr 1
    · congr 1; congr 1
      · exact map_bilPairAux φ (G1.map φ) (G5.map φ) (G6.map φ)
          G6.zero G6.add G6.sc mul15 G6.zero G6.add G6.sc mul15 G1.zero G5.zero G1.zero G5.zero
          (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) (map_mul15 φ) (G1.map_zero φ) (G5.map_zero φ) _ _ _ _ _ _ _ _ _ _
      · exact map_bilPairAux φ (G5.map φ) (G1.map φ) (G6.map φ)
          G6.zero G6.add G6.sc (fun a b => mul15 b a) G6.zero G6.add G6.sc (fun a b => mul15 b a)
          G5.zero G1.zero G5.zero G1.zero
          (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) (fun a b => map_mul15 φ b a)
          (G5.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · congr 1; congr 1
      · exact map_bilPairAux φ (G2.map φ) (G4.map φ) (G6.map φ)
          G6.zero G6.add G6.sc mul24 G6.zero G6.add G6.sc mul24 G2.zero G4.zero G2.zero G4.zero
          (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) (map_mul24 φ) (G2.map_zero φ) (G4.map_zero φ) _ _ _ _ _ _ _ _ _ _
      · exact map_bilPairAux φ (G4.map φ) (G2.map φ) (G6.map φ)
          G6.zero G6.add G6.sc (fun a b => mul24 b a) G6.zero G6.add G6.sc (fun a b => mul24 b a)
          G4.zero G2.zero G4.zero G2.zero
          (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) (fun a b => map_mul24 φ b a)
          (G4.map_zero φ) (G2.map_zero φ) _ _ _ _ _ _ _ _ _ _
  · congr 1
    exact map_bilPairAux φ (G3.map φ) (G3.map φ) (G6.map φ)
      G6.zero G6.add G6.sc mul33 G6.zero G6.add G6.sc mul33 G3.zero G3.zero G3.zero G3.zero
      (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) (map_mul33 φ) (G3.map_zero φ) (G3.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL6 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs6 R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) :
    let res := runL6 c x1 x2 x3 x4 x5
    (res.1.map (G6.map φ), res.2.1.map φ, res.2.2.map φ) =
      runL6 (c.map φ) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ))
        (x4.map (G4.map φ)) (x5.map (G5.map φ)) := by
  dsimp only [runL6, runL6FromRhs, Coeffs6.map]
  rw [← map_rhs6 φ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro pr _
    rw [G6.map_sc φ, map_neg, map_one]
    congr 1
    exact map_dotG φ (G6.map φ) G6.zero G6.add G6.sc G6.zero G6.add G6.sc (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) _ _
  · exact map_dotG φ (G6.map φ) G6.zero G6.add G6.sc G6.zero G6.add G6.sc (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) _ _
  · exact map_dotG φ (G6.map φ) G6.zero G6.add G6.sc G6.zero G6.add G6.sc (G6.map_zero φ) (G6.map_add φ) (G6.map_sc φ) _ _

private theorem map_rhs7 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m71 m72 m73 : R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) (x6 : List (G6 R)) :
    (rhs7 m71 m72 m73 x1 x2 x3 x4 x5 x6).map (G7.map φ) =
      rhs7 (φ m71) (φ m72) (φ m73) (x1.map (G1.map φ)) (x2.map (G2.map φ))
        (x3.map (G3.map φ)) (x4.map (G4.map φ)) (x5.map (G5.map φ)) (x6.map (G6.map φ)) := by
  simp only [rhs7, List.map_map, Function.comp_def]
  apply List.map_congr_left; intro r _
  rw [G7.map_add φ, G7.map_add φ, G7.map_sc φ, G7.map_add φ, G7.map_sc φ, G7.map_add φ, G7.map_sc φ, G7.map_add φ]
  congr 1
  · congr 1
    · congr 1; congr 1
      · exact map_bilPairAux φ (G1.map φ) (G6.map φ) (G7.map φ)
          G7.zero G7.add G7.sc mul16 G7.zero G7.add G7.sc mul16 G1.zero G6.zero G1.zero G6.zero
          (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (map_mul16 φ) (G1.map_zero φ) (G6.map_zero φ) _ _ _ _ _ _ _ _ _ _
      · exact map_bilPairAux φ (G6.map φ) (G1.map φ) (G7.map φ)
          G7.zero G7.add G7.sc (fun a b => mul16 b a) G7.zero G7.add G7.sc (fun a b => mul16 b a)
          G6.zero G1.zero G6.zero G1.zero
          (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (fun a b => map_mul16 φ b a)
          (G6.map_zero φ) (G1.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · congr 1; congr 1
      · exact map_bilPairAux φ (G2.map φ) (G5.map φ) (G7.map φ)
          G7.zero G7.add G7.sc mul25 G7.zero G7.add G7.sc mul25 G2.zero G5.zero G2.zero G5.zero
          (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (map_mul25 φ) (G2.map_zero φ) (G5.map_zero φ) _ _ _ _ _ _ _ _ _ _
      · exact map_bilPairAux φ (G5.map φ) (G2.map φ) (G7.map φ)
          G7.zero G7.add G7.sc (fun a b => mul25 b a) G7.zero G7.add G7.sc (fun a b => mul25 b a)
          G5.zero G2.zero G5.zero G2.zero
          (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (fun a b => map_mul25 φ b a)
          (G5.map_zero φ) (G2.map_zero φ) _ _ _ _ _ _ _ _ _ _
  · congr 1; congr 1
    · exact map_bilPairAux φ (G3.map φ) (G4.map φ) (G7.map φ)
        G7.zero G7.add G7.sc mul34 G7.zero G7.add G7.sc mul34 G3.zero G4.zero G3.zero G4.zero
        (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (map_mul34 φ) (G3.map_zero φ) (G4.map_zero φ) _ _ _ _ _ _ _ _ _ _
    · exact map_bilPairAux φ (G4.map φ) (G3.map φ) (G7.map φ)
        G7.zero G7.add G7.sc (fun a b => mul34 b a) G7.zero G7.add G7.sc (fun a b => mul34 b a)
        G4.zero G3.zero G4.zero G3.zero
        (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) (fun a b => map_mul34 φ b a)
        (G4.map_zero φ) (G3.map_zero φ) _ _ _ _ _ _ _ _ _ _

private theorem map_runL7 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : Coeffs7 R) (x1 : List (G1 R)) (x2 : List (G2 R)) (x3 : List (G3 R))
    (x4 : List (G4 R)) (x5 : List (G5 R)) (x6 : List (G6 R)) :
    let res := runL7 c x1 x2 x3 x4 x5 x6
    (res.1.map φ, res.2.1.map φ, res.2.2.map φ) =
      runL7 (c.map φ) (x1.map (G1.map φ)) (x2.map (G2.map φ)) (x3.map (G3.map φ))
        (x4.map (G4.map φ)) (x5.map (G5.map φ)) (x6.map (G6.map φ)) := by
  dsimp only [runL7, runL7FromRhs, Coeffs7.map]
  rw [← map_rhs7 φ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact map_dotG φ (G7.map φ) G7.zero G7.add G7.sc G7.zero G7.add G7.sc (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) _ _
  · exact map_dotG φ (G7.map φ) G7.zero G7.add G7.sc G7.zero G7.add G7.sc (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) _ _
  · exact map_dotG φ (G7.map φ) G7.zero G7.add G7.sc G7.zero G7.add G7.sc (G7.map_zero φ) (G7.map_add φ) (G7.map_sc φ) _ _

theorem map_runAll {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c1 : Coeffs1 R) (c2 : Coeffs2 R) (c3 : Coeffs3 R) (c4 : Coeffs4 R)
    (c5 : Coeffs5 R) (c6 : Coeffs6 R) (c7 : Coeffs7 R) :
    (runAll c1 c2 c3 c4 c5 c6 c7).map φ =
      runAll (c1.map φ) (c2.map φ) (c3.map φ) (c4.map φ) (c5.map φ) (c6.map φ) (c7.map φ) := by
  unfold runAll
  dsimp only [SysOut.map]
  rw [← map_runL1 φ, ← map_runL2 φ, ← map_runL3 φ, ← map_runL4 φ]
  have h5 := map_runL5 φ c5 (runL1 c1) (runL2 c2 (runL1 c1))
    (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
    (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))
  dsimp only at h5
  rw [← h5]
  have h6 := map_runL6 φ c6 (runL1 c1) (runL2 c2 (runL1 c1))
    (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
    (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))
    (runL5 c5 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
      (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))).1
  dsimp only at h6
  rw [← h6]
  have h7 := map_runL7 φ c7 (runL1 c1) (runL2 c2 (runL1 c1))
    (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
    (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))
    (runL5 c5 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
      (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))).1
    (runL6 c6 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
      (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))
      (runL5 c5 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1)))
        (runL4 c4 (runL1 c1) (runL2 c2 (runL1 c1)) (runL3 c3 (runL1 c1) (runL2 c2 (runL1 c1))))).1).1
  dsimp only at h7
  rw [← h7]

theorem map_sysOf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : R) :
    (sysOf w).map φ = sysOf (φ w) := by
  unfold sysOf
  rw [map_runAll, map_coeffs1Of, map_coeffs2Of, map_coeffs3Of, map_coeffs4Of,
      map_coeffs5Of, map_coeffs6Of, map_coeffs7Of]

-- ============================================================================
-- 5. Soundness in K: row equations => sysOf w vanishes at (r, h, a1, a0)!
-- ============================================================================

private theorem row_to_linear_gen {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K) (w : K)
    (sp : LSpec) (hL : 1 ≤ sp.L)
    (hpSpec : ∀ i, ((sp.L, i) ∈ ps1 ∧ ¬(sp.L = 2 ∧ i = 0)) ↔ sp.pLo ≤ i ∧ i < sp.pLo + sp.pLen)
    (hqSpec : ∀ j, ((sp.L, j) ∈ qs1 ∧ ¬(sp.L = 3 ∧ j = 0)) ↔ sp.qLo ≤ j ∧ j < sp.qLo + sp.qLen)
    (hA : ∀ i, 1 ≤ i → i ≤ 8 → p 0 i = eval5 (Aint i) w / 8788)
    (hD : ∀ j, 2 ≤ j → j ≤ 12 → q 0 j = eval5 (Dint j) w / 8788)
    (hrow : ∀ m, row p q sp.L m = 0)
    (r : ℕ) (_hr : r < sp.mLen) :
    ∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * xVec p q sp c =
      -(8788 : K) * bilSum p q sp.L (sp.mLo + r) := by
  classical
  let m := sp.mLo + r
  have h0 : row p q sp.L m = 0 := hrow m
  have hsplit :
      row p q sp.L m =
        (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) +
        (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) +
        bilSum p q sp.L m := by
    unfold row bilSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    by_cases hm : e.2 + f.2 = m + 1
    · by_cases hl : e.1 + f.1 = sp.L
      · by_cases he0 : e.1 = 0
        · have hfL : f.1 = sp.L := by omega
          have hL0 : sp.L ≠ 0 := by omega
          simp [hm, he0, hfL, hL0, hL0.symm]
        · by_cases hf0 : f.1 = 0
          · have heL : e.1 = sp.L := by omega
            have hL0 : sp.L ≠ 0 := by omega
            simp [hm, hf0, heL, hL0, hL0.symm]
          · have h1e : 1 ≤ e.1 := by omega
            have h1f : 1 ≤ f.1 := by omega
            simp [hm, hl, he0, hf0, h1e, h1f]
      · have h1 : ¬(e.1 = sp.L ∧ f.1 = 0) := by omega
        have h2 : ¬(e.1 = 0 ∧ f.1 = sp.L) := by omega
        simp [hm, hl, h1, h2]
    · simp [hm]
  have hP0 : ∀ i, (0, i) ∈ ps1 ↔ 1 ≤ i ∧ i ≤ 8 := by
    intro i; simp only [ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hQ0 : ∀ j, (0, j) ∈ qs1 ↔ 2 ≤ j ∧ j ≤ 12 := by
    intro j; simp only [qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsumP :
      (8788 : K) * (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
        ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
      ∑ c ∈ Finset.range sp.pLen, eval5 (lmatEntry sp r c) w * xVec p q sp c := by
    rw [Finset.mul_sum]
    have hinner : ∀ e ∈ ps1,
        (8788 : K) * (∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
        if e.1 = sp.L ∧ ¬(e.1 = 2 ∧ e.2 = 0) ∧ e.2 ≤ m + 1 ∧ 2 ≤ m + 1 - e.2 ∧ m + 1 - e.2 ≤ 12 then
          eval5 (sc5 ((2 - (sp.L : ℤ)) * ((m + 1 - e.2 : ℕ) : ℤ) - 3 * (e.2 : ℤ)) (Dint (m + 1 - e.2))) w *
            p sp.L e.2
        else 0 := by
      intro e _
      by_cases h20 : e.1 = 2 ∧ e.2 = 0
      · rcases h20 with ⟨h2, h0'⟩
        simp [h2, h0']
      · by_cases hcond : e.1 = sp.L ∧ e.2 ≤ m + 1 ∧ 2 ≤ m + 1 - e.2 ∧ m + 1 - e.2 ≤ 12
        · rcases hcond with ⟨heL, hle, hj2, hj12⟩
          have h20' : ¬(sp.L = 2 ∧ e.2 = 0) := heL ▸ h20
          have hmem : (0, m + 1 - e.2) ∈ qs1 := (hQ0 (m + 1 - e.2)).mpr ⟨hj2, hj12⟩
          rw [Finset.sum_eq_single (0, m + 1 - e.2)]
          · have heq : e.2 + (m + 1 - e.2) = m + 1 := by omega
            simp only [heq, heL, h20', not_false_eq_true, true_and, ↓reduceIte, hle, hj2, hj12, eval5_sc5]
            rw [hD (m + 1 - e.2) hj2 hj12]
            push_cast; field_simp; ring
          · intro f _ hne
            rw [ite_eq_right_iff]; rintro ⟨h1, _, h3⟩
            exact absurd (Prod.ext h3 (by omega)) hne
          · intro h; exact absurd hmem h
        · rw [ite_eq_right_iff.mpr (fun h => (hcond ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).elim), Finset.sum_eq_zero, mul_zero]
          intro f hf
          rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
          have hq : (0, f.2) ∈ qs1 := by rwa [← h3]
          have ⟨hj2, hj12⟩ := (hQ0 f.2).mp hq
          exact absurd ⟨h2, by omega, by omega, by omega⟩ hcond
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter_of_ne (p := fun e => e.1 = sp.L ∧ ¬(e.1 = 2 ∧ e.2 = 0)) (by
      intro e _ hne; by_contra h; exact hne (by rw [if_neg]; rintro ⟨ha, hb, _⟩; exact h ⟨ha, hb⟩))]
    symm
    refine Finset.sum_nbij (fun c => (sp.L, sp.pLo + c)) ?_ ?_ ?_ ?_
    · intro c hc
      have h1 := (hpSpec (sp.pLo + c)).mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hc; omega⟩
      exact Finset.mem_filter.mpr ⟨h1.1, rfl, h1.2⟩
    · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; omega
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heP, heL, hne20⟩
      have he' : (sp.L, e.2) ∈ ps1 ∧ ¬(sp.L = 2 ∧ e.2 = 0) := ⟨heL ▸ heP, heL ▸ hne20⟩
      have ⟨hlo, hhi⟩ := (hpSpec e.2).mp he'
      refine ⟨e.2 - sp.pLo, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only; exact Prod.ext heL.symm (by omega)
    · intro c hc
      have hc' : c < sp.pLen := Finset.mem_range.mp hc
      have h1 := (hpSpec (sp.pLo + c)).mpr ⟨Nat.le_add_right _ _, by omega⟩
      simp only [lmatEntry, xVec, hc', h1.2, not_false_eq_true, ↓reduceIte, true_and]
      by_cases hcond : sp.pLo + c ≤ m + 1 ∧ 2 ≤ m + 1 - (sp.pLo + c) ∧ m + 1 - (sp.pLo + c) ≤ 12
      · rcases hcond with ⟨ha, hb, hc2⟩; simp [m, ha, hb, hc2]
      · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
        split_ifs with hle hbd
        · exfalso; exact hcond ⟨hle, hbd.1, hbd.2⟩
        · simp [eval5_zero5]
        · simp [eval5_zero5]
  have hsumQ :
      (8788 : K) * (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
        ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
      ∑ c ∈ Finset.range sp.qLen,
        eval5 (lmatEntry sp r (sp.pLen + c)) w * xVec p q sp (sp.pLen + c) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ f ∈ qs1,
        (8788 : K) * (∑ e ∈ ps1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
        if f.1 = sp.L ∧ ¬(f.1 = 3 ∧ f.2 = 0) ∧ f.2 ≤ m + 1 ∧ 1 ≤ m + 1 - f.2 ∧ m + 1 - f.2 ≤ 8 then
          eval5 (sc5 (2 * (f.2 : ℤ) - (3 - (sp.L : ℤ)) * ((m + 1 - f.2 : ℕ) : ℤ)) (Aint (m + 1 - f.2))) w *
            q sp.L f.2
        else 0 := by
      intro f _
      by_cases h30 : f.1 = 3 ∧ f.2 = 0
      · rcases h30 with ⟨h3, h0'⟩
        simp [h3, h0']
      · by_cases hcond : f.1 = sp.L ∧ f.2 ≤ m + 1 ∧ 1 ≤ m + 1 - f.2 ∧ m + 1 - f.2 ≤ 8
        · rcases hcond with ⟨hfL, hle, hi1, hi8⟩
          have h30' : ¬(sp.L = 3 ∧ f.2 = 0) := hfL ▸ h30
          have hmem : (0, m + 1 - f.2) ∈ ps1 := (hP0 (m + 1 - f.2)).mpr ⟨hi1, hi8⟩
          rw [Finset.sum_eq_single (0, m + 1 - f.2)]
          · have heq : (m + 1 - f.2) + f.2 = m + 1 := by omega
            simp only [heq, hfL, h30', not_false_eq_true, true_and, ↓reduceIte, hle, hi1, hi8, eval5_sc5]
            rw [hA (m + 1 - f.2) hi1 hi8]
            push_cast; field_simp; ring
          · intro e _ hne
            rw [ite_eq_right_iff]; rintro ⟨h1, h2, _⟩
            exact absurd (Prod.ext h2 (by omega)) hne
          · intro h; exact absurd hmem h
        · rw [ite_eq_right_iff.mpr (fun h => (hcond ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).elim), Finset.sum_eq_zero, mul_zero]
          intro e he
          rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
          have hp : (0, e.2) ∈ ps1 := by rwa [← h2]
          have ⟨hi1, hi8⟩ := (hP0 e.2).mp hp
          exact absurd ⟨h3, by omega, by omega, by omega⟩ hcond
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter_of_ne (p := fun f => f.1 = sp.L ∧ ¬(f.1 = 3 ∧ f.2 = 0)) (by
      intro f _ hne; by_contra h; exact hne (by rw [if_neg]; rintro ⟨ha, hb, _⟩; exact h ⟨ha, hb⟩))]
    symm
    refine Finset.sum_nbij (fun c => (sp.L, sp.qLo + c)) ?_ ?_ ?_ ?_
    · intro c hc
      have h1 := (hqSpec (sp.qLo + c)).mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hc; omega⟩
      exact Finset.mem_filter.mpr ⟨h1.1, rfl, h1.2⟩
    · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; omega
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfQ, hfL, hne30⟩
      have hf' : (sp.L, f.2) ∈ qs1 ∧ ¬(sp.L = 3 ∧ f.2 = 0) := ⟨hfL ▸ hfQ, hfL ▸ hne30⟩
      have ⟨hlo, hhi⟩ := (hqSpec f.2).mp hf'
      refine ⟨f.2 - sp.qLo, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only; exact Prod.ext hfL.symm (by omega)
    · intro c hc
      have hc' : c < sp.qLen := Finset.mem_range.mp hc
      have h1 := (hqSpec (sp.qLo + c)).mpr ⟨Nat.le_add_right _ _, by omega⟩
      have hnot : ¬ (sp.pLen + c < sp.pLen) := by omega
      have hlt : sp.pLen + c < sp.nv := by unfold LSpec.nv; omega
      simp only [lmatEntry, xVec, hnot, hlt, h1.2, not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, true_and]
      by_cases hcond : sp.qLo + c ≤ m + 1 ∧ 1 ≤ m + 1 - (sp.qLo + c) ∧ m + 1 - (sp.qLo + c) ≤ 8
      · rcases hcond with ⟨ha, hb, hc2⟩; simp [m, ha, hb, hc2]
      · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
        split_ifs with hle hbd
        · exfalso; exact hcond ⟨hle, hbd.1, hbd.2⟩
        · simp [eval5_zero5]
        · simp [eval5_zero5]
  unfold LSpec.nv
  rw [Finset.sum_range_add, ← hsumP, ← hsumQ]
  rw [hsplit] at h0
  linear_combination 8788 * h0

private def bilPiece {R : Type*} [CommRing R] (p q : ℕ → ℕ → R) (u v m : ℕ) : R :=
  ∑ e ∈ ps1, ∑ f ∈ qs1,
    if e.2 + f.2 = m + 1 ∧ e.1 = u ∧ f.1 = v then
      ((((2 : R) - e.1) * f.2 - ((3 : R) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2)
    else 0

private theorem bilSum_eq_sum_pieces {R : Type*} [CommRing R] (p q : ℕ → ℕ → R) (L m : ℕ) :
    bilSum p q L m = ∑ u ∈ Finset.Ico 1 L, bilPiece p q u (L - u) m := by
  classical
  unfold bilSum bilPiece
  conv_rhs => rw [Finset.sum_comm]
  have hswap :
      (∑ x ∈ ps1, ∑ y ∈ Finset.Ico 1 L, ∑ f ∈ qs1,
        if x.2 + f.2 = m + 1 ∧ x.1 = y ∧ f.1 = L - y then
          ((((2 : R) - x.1) * f.2 - ((3 : R) - f.1) * x.2) * p x.1 x.2 * q f.1 f.2) else 0) =
      (∑ x ∈ ps1, ∑ f ∈ qs1, ∑ y ∈ Finset.Ico 1 L,
        if x.2 + f.2 = m + 1 ∧ x.1 = y ∧ f.1 = L - y then
          ((((2 : R) - x.1) * f.2 - ((3 : R) - f.1) * x.2) * p x.1 x.2 * q f.1 f.2) else 0) := by
    apply Finset.sum_congr rfl; intro e _; exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro f _
  by_cases hcond : e.2 + f.2 = m + 1 ∧ e.1 + f.1 = L ∧ 1 ≤ e.1 ∧ 1 ≤ f.1
  · rcases hcond with ⟨hm, hl, h1e, h1f⟩
    rw [if_pos ⟨hm, hl, h1e, h1f⟩]
    symm
    rw [Finset.sum_eq_single e.1]
    · have hsub : f.1 = L - e.1 := by omega
      simp [hm, hsub]
    · intro u _ hne; rw [if_neg]; rintro ⟨_, h2, _⟩; exact hne h2.symm
    · intro hmem; exact absurd (Finset.mem_Ico.mpr ⟨h1e, by omega⟩) hmem
  · rw [if_neg hcond]
    symm
    apply Finset.sum_eq_zero; intro u hu
    rw [if_neg]; rintro ⟨hm, heu, hfv⟩
    have ⟨hu1, huL⟩ := Finset.mem_Ico.mp hu
    exact hcond ⟨hm, by omega, by omega, by omega⟩

private theorem eval_bilPair_eq_piece {R α β γ : Type*} [CommRing R]
    (zero : γ) (add : γ → γ → γ) (sc : R → γ → γ) (mul : α → β → γ)
    (evA : α → R) (evB : β → R) (evC : γ → R)
    (hz : evC zero = 0)
    (hadd : ∀ a b, evC (add a b) = evC a + evC b)
    (hsc : ∀ c a, evC (sc c a) = c * evC a)
    (hmul : ∀ a b, evC (mul a b) = evA a * evB b)
    (spU spV : LSpec) (m : ℕ) (xsU : List α) (xsV : List β) (zA : α) (zB : β)
    (p q : ℕ → ℕ → R) (SU SV : R)
    (hpSpec : ∀ i, ((spU.L, i) ∈ ps1 ∧ ¬(spU.L = 2 ∧ i = 0)) ↔ spU.pLo ≤ i ∧ i < spU.pLo + spU.pLen)
    (hqSpec : ∀ j, ((spV.L, j) ∈ qs1 ∧ ¬(spV.L = 3 ∧ j = 0)) ↔ spV.qLo ≤ j ∧ j < spV.qLo + spV.qLen)
    (hU : ∀ ci < spU.pLen, evA (xsU.getD ci zA) = SU * p spU.L (spU.pLo + ci))
    (hV : ∀ cj < spV.qLen, evB (xsV.getD (spV.pLen + cj) zB) = SV * q spV.L (spV.qLo + cj)) :
    evC (bilPair zero add sc mul spU spV m xsU xsV zA zB) =
      (SU * SV) * bilPiece p q spU.L spV.L m := by
  classical
  unfold bilPair bilPiece
  rw [eval_bilPairAux_range zero add sc mul evA evB evC hz hadd hsc hmul]
  rw [Finset.mul_sum]
  have hinner : ∀ e ∈ ps1,
      (SU * SV) * (∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = spU.L ∧ f.1 = spV.L then
        ((((2 : R) - e.1) * f.2 - ((3 : R) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
      if e.1 = spU.L ∧ ¬(e.1 = 2 ∧ e.2 = 0) ∧ e.2 ≤ m + 1 ∧
          spV.qLo ≤ m + 1 - e.2 ∧ m + 1 - e.2 < spV.qLo + spV.qLen then
        (((2 : R) - spU.L) * ((m + 1 - e.2 : ℕ) : R) - ((3 : R) - spV.L) * (e.2 : R)) *
          (SU * p spU.L e.2) * (SV * q spV.L (m + 1 - e.2))
      else 0 := by
    intro e _
    by_cases h20 : e.1 = 2 ∧ e.2 = 0
    · rcases h20 with ⟨h2, h0'⟩
      simp [h2, h0']
    · by_cases hcond : e.1 = spU.L ∧ e.2 ≤ m + 1 ∧ spV.qLo ≤ m + 1 - e.2 ∧ m + 1 - e.2 < spV.qLo + spV.qLen
      · rcases hcond with ⟨heU, hle, hjlo, hjhi⟩
        have h20' : ¬(spU.L = 2 ∧ e.2 = 0) := heU ▸ h20
        have hqmem := (hqSpec (m + 1 - e.2)).mpr ⟨hjlo, hjhi⟩
        rw [Finset.sum_eq_single (spV.L, m + 1 - e.2)]
        · have heq : e.2 + (m + 1 - e.2) = m + 1 := by omega
          simp only [heq, heU, h20', not_false_eq_true, true_and, ↓reduceIte, hle, hjlo, hjhi]
          ring
        · intro f _ hne
          rw [ite_eq_right_iff]; rintro ⟨h1, _, h3⟩
          exact absurd (Prod.ext h3 (by omega)) hne
        · intro h; exact absurd hqmem.1 h
      · rw [ite_eq_right_iff.mpr (fun h => (hcond ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).elim), Finset.sum_eq_zero, mul_zero]
        intro f hf
        rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
        by_cases h30 : f.1 = 3 ∧ f.2 = 0
        · rcases h30 with ⟨ha, hb⟩; simp [ha, hb]
        · have hqf : (spV.L, f.2) ∈ qs1 ∧ ¬(spV.L = 3 ∧ f.2 = 0) := ⟨h3 ▸ hf, h3 ▸ h30⟩
          have ⟨hjlo, hjhi⟩ := (hqSpec f.2).mp hqf
          exfalso; exact hcond ⟨h2, by omega, by omega, by omega⟩
  rw [Finset.sum_congr rfl hinner]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun e => e.1 = spU.L ∧ ¬(e.1 = 2 ∧ e.2 = 0)) (by
    intro e _ hne; by_contra h; exact hne (by rw [if_neg]; rintro ⟨ha, hb, _⟩; exact h ⟨ha, hb⟩))]
  symm
  refine Finset.sum_nbij (fun ci => (spU.L, spU.pLo + ci)) ?_ ?_ ?_ ?_
  · intro ci hci
    have h1 := (hpSpec (spU.pLo + ci)).mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hci; omega⟩
    exact Finset.mem_filter.mpr ⟨h1.1, rfl, h1.2⟩
  · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; omega
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heP, heU, hne20⟩
    have ⟨hlo, hhi⟩ := (hpSpec e.2).mp ⟨heU ▸ heP, heU ▸ hne20⟩
    refine ⟨e.2 - spU.pLo, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only; exact Prod.ext heU.symm (by omega)
  · intro ci hci
    have hci' : ci < spU.pLen := Finset.mem_range.mp hci
    have h1 := (hpSpec (spU.pLo + ci)).mpr ⟨Nat.le_add_right _ _, by omega⟩
    simp only [h1.2, not_false_eq_true, true_and]
    split_ifs with hc
    · rcases hc with ⟨_, hjlo, hjhi⟩
      rw [hU ci hci', hV (m + 1 - (spU.pLo + ci) - spV.qLo) (by omega)]
      have hjeq : spV.qLo + (m + 1 - (spU.pLo + ci) - spV.qLo) = m + 1 - (spU.pLo + ci) := by omega
      rw [hjeq]
    · rfl

private theorem ps_spec1 : ∀ i, ((spec1.L, i) ∈ ps1 ∧ ¬(spec1.L = 2 ∧ i = 0)) ↔ spec1.pLo ≤ i ∧ i < spec1.pLo + spec1.pLen := by
  intro i; simp only [spec1, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec1 : ∀ j, ((spec1.L, j) ∈ qs1 ∧ ¬(spec1.L = 3 ∧ j = 0)) ↔ spec1.qLo ≤ j ∧ j < spec1.qLo + spec1.qLen := by
  intro j; simp only [spec1, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem ps_spec2 : ∀ i, ((spec2.L, i) ∈ ps1 ∧ ¬(spec2.L = 2 ∧ i = 0)) ↔ spec2.pLo ≤ i ∧ i < spec2.pLo + spec2.pLen := by
  intro i; simp only [spec2, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range, true_and]; omega
private theorem qs_spec2 : ∀ j, ((spec2.L, j) ∈ qs1 ∧ ¬(spec2.L = 3 ∧ j = 0)) ↔ spec2.qLo ≤ j ∧ j < spec2.qLo + spec2.qLen := by
  intro j; simp only [spec2, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem ps_spec3 : ∀ i, ((spec3.L, i) ∈ ps1 ∧ ¬(spec3.L = 2 ∧ i = 0)) ↔ spec3.pLo ≤ i ∧ i < spec3.pLo + spec3.pLen := by
  intro i; simp only [spec3, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec3 : ∀ j, ((spec3.L, j) ∈ qs1 ∧ ¬(spec3.L = 3 ∧ j = 0)) ↔ spec3.qLo ≤ j ∧ j < spec3.qLo + spec3.qLen := by
  intro j; simp only [spec3, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range, true_and]; omega
private theorem ps_spec4 : ∀ i, ((spec4.L, i) ∈ ps1 ∧ ¬(spec4.L = 2 ∧ i = 0)) ↔ spec4.pLo ≤ i ∧ i < spec4.pLo + spec4.pLen := by
  intro i; simp only [spec4, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec4 : ∀ j, ((spec4.L, j) ∈ qs1 ∧ ¬(spec4.L = 3 ∧ j = 0)) ↔ spec4.qLo ≤ j ∧ j < spec4.qLo + spec4.qLen := by
  intro j; simp only [spec4, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem ps_spec5 : ∀ i, ((spec5.L, i) ∈ ps1 ∧ ¬(spec5.L = 2 ∧ i = 0)) ↔ spec5.pLo ≤ i ∧ i < spec5.pLo + spec5.pLen := by
  intro i; simp only [spec5, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec5 : ∀ j, ((spec5.L, j) ∈ qs1 ∧ ¬(spec5.L = 3 ∧ j = 0)) ↔ spec5.qLo ≤ j ∧ j < spec5.qLo + spec5.qLen := by
  intro j; simp only [spec5, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem ps_spec6 : ∀ i, ((spec6.L, i) ∈ ps1 ∧ ¬(spec6.L = 2 ∧ i = 0)) ↔ spec6.pLo ≤ i ∧ i < spec6.pLo + spec6.pLen := by
  intro i; simp only [spec6, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec6 : ∀ j, ((spec6.L, j) ∈ qs1 ∧ ¬(spec6.L = 3 ∧ j = 0)) ↔ spec6.qLo ≤ j ∧ j < spec6.qLo + spec6.qLen := by
  intro j; simp only [spec6, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem ps_spec7 : ∀ i, ((spec7.L, i) ∈ ps1 ∧ ¬(spec7.L = 2 ∧ i = 0)) ↔ spec7.pLo ≤ i ∧ i < spec7.pLo + spec7.pLen := by
  intro i; simp only [spec7, ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private theorem qs_spec7 : ∀ j, ((spec7.L, j) ∈ qs1 ∧ ¬(spec7.L = 3 ∧ j = 0)) ↔ spec7.qLo ≤ j ∧ j < spec7.qLo + spec7.qLen := by
  intro j; simp only [spec7, qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

private theorem fcs2_keys : ∀ pc < 18, (fcs2 pc).map Prod.fst = [18, 19] := by decide
private theorem fcs3_keys : ∀ pc ∈ pcs3, (fcs3 pc).map Prod.fst = [17, 18] := by decide
private theorem fcs4_keys : ∀ pc ∈ pcs4, (fcs4 pc).map Prod.fst = [17] := by decide
private theorem fcs5_nil : ∀ pc < 17, fcs5 pc = [] := by decide
private theorem fcs6_nil : ∀ pc < 15, fcs6 pc = [] := by decide

private theorem prow2_len : ∀ pc < 18, (prow2 pc).length = 19 := by decide
private theorem prow3_len : ∀ pc ∈ pcs3, (prow3 pc).length = 19 := by decide
private theorem prow4_len : ∀ pc ∈ pcs4, (prow4 pc).length = 19 := by decide
private theorem prow5_len : ∀ pc < 17, (prow5 pc).length = 18 := by decide
private theorem prow6_len : ∀ pc < 15, (prow6 pc).length = 17 := by decide
private theorem cop5_len : (cop5 0).length = 18 := by decide
private theorem cop6_len : (cop6 0).length = 17 ∧ (cop6 1).length = 17 := by decide
private theorem cop7_len : (cop7 0).length = 16 ∧ (cop7 1).length = 16 ∧ (cop7 2).length = 16 := by decide

private theorem fcsPairAt_sum {K : Type*} [CommRing K] (w : K) (l : List (ℕ × Q5)) (k1 k2 : ℕ)
    (hkeys : l.map Prod.fst = [k1, k2]) (x : ℕ → K) :
    (l.map fun p => eval5 p.2 w * x p.1).sum =
      (fcsPairAt w l).1 * x k1 + (fcsPairAt w l).2 * x k2 := by
  rcases l with _ | ⟨⟨a1, q1⟩, _ | ⟨⟨a2, q2⟩, _ | ⟨_, _⟩⟩⟩ <;> simp at hkeys
  rcases hkeys with ⟨rfl, rfl⟩
  simp [fcsPairAt]

private theorem fcsOneAt_sum {K : Type*} [CommRing K] (w : K) (l : List (ℕ × Q5)) (k1 : ℕ)
    (hkeys : l.map Prod.fst = [k1]) (x : ℕ → K) :
    (l.map fun p => eval5 p.2 w * x p.1).sum = fcsOneAt w l * x k1 := by
  rcases l with _ | ⟨⟨a1, q1⟩, _ | ⟨_, _⟩⟩ <;> simp at hkeys
  subst hkeys
  simp [fcsOneAt]

private theorem evalListQ5_getD {K : Type*} [CommRing K] (w : K) (l : List Q5) (k : ℕ) :
    (evalListQ5 w l).getD k 0 = eval5 (l.getD k zero5) w := by
  rw [evalListQ5, map_getD_eq (fun q => eval5 q w) l k zero5 0 (eval5_zero5 w)]

private theorem pcs3_props : ∀ idx < 18,
    pcs3.getD idx 0 ∈ pcs3 ∧ pcs3.getD idx 0 < spec3.nv ∧ pcs3.getD idx 0 ∉ [17, 18] := by decide

private theorem pcs4_props : ∀ idx < 18,
    pcs4.getD idx 0 ∈ pcs4 ∧ pcs4.getD idx 0 < spec4.nv ∧ pcs4.getD idx 0 ∉ [17] := by decide

private theorem getD_take_append_left {α : Type*} (l tail : List α) (n i : ℕ) (z : α)
    (hi : i < n) (hn : n ≤ l.length) :
    (l.take n ++ tail).getD i z = l.getD i z := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]

private theorem getD_take_append_right {α : Type*} (l tail : List α) (n i : ℕ) (z : α)
    (hi : n ≤ i) (hn : n ≤ l.length) :
    (l.take n ++ tail).getD i z = tail.getD (i - n) z := by
  have hlen : (l.take n).length = n := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hlen]

private theorem getD_map_zip_map {α β γ δ : Type*} (f : α → β) (g : α → γ) (h : β × γ → δ)
    (za : α) (zd : δ) :
    ∀ (l : List α) (i : ℕ), i < l.length →
      (((l.map f).zip (l.map g)).map h).getD i zd = h (f (l.getD i za), g (l.getD i za))
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => by
    simp only [List.map_cons, List.zip_cons_cons, List.getD_cons_succ]
    exact getD_map_zip_map f g h za zd as i (Nat.lt_of_succ_lt_succ hi)

-- Master soundness theorem: from B1TopRight output, sysOf w vanishes at (r, h, a1, a0)!
theorem sysOf_zero_of_top_right {K : Type*} [Field K] [CharZero K]
    (w : K) (p q : ℕ → ℕ → K)
    (hHw : Hw w = 0)
    (hrow : ∀ L m, L ≠ 0 → row p q L m = 0)
    (hA : ∀ i, 1 ≤ i → i ≤ 8 → p 0 i = eval5 (Aint i) w / 8788)
    (hD : ∀ j, 2 ≤ j → j ≤ 12 → q 0 j = eval5 (Dint j) w / 8788)
    (hq112 : q 1 12 = 3) (hq212 : q 2 12 = 3)
    (hq311 : q 3 11 = 2 * q 2 11 - 3 * q 1 11 + 4 * q 0 11) :
    let r := q 1 11; let h := q 2 11; let a1 := q 3 10; let a0 := q 4 10
    let o := sysOf w
    o.f1.eval r h a1 a0 = 0 ∧
    o.f2.eval r h a1 a0 = 0 ∧
    o.f3.eval r h a1 a0 = 0 ∧
    o.g1.eval r h a1 a0 = 0 ∧
    o.g2.eval r h a1 a0 = 0 ∧
    o.g3.eval r h a1 a0 = 0 := by
  intro r h a1 a0
  let d0 : K := (8788 : K)
  let n1 : K := (dNb1 : K)
  let d2 : K := (dL2 : K)
  let d3 : K := (dL3 : K)
  let d4 : K := (dL4 : K)
  let d5 : K := (dL5 : K)
  let d6 : K := (dL6 : K)
  let S1 : K := n1
  let K2 : K := n1 ^ 2
  let S2 : K := K2 * d2
  let K3div : K := n1 ^ 3 * d2
  let K3 : K := d0 * K3div
  let S3div : K := K3div * d3
  let S3 : K := d0 * S3div
  let K4 : K := n1 ^ 4 * d2 ^ 2 * d3
  let S4 : K := K4 * d4
  let K5 : K := n1 ^ 5 * d2 ^ 2 * d3 * d4
  let S5 : K := K5 * d5
  let K6 : K := d0 * n1 ^ 6 * d2 ^ 3 * d3 ^ 2 * d4 * d5
  let S6 : K := K6 * d6
  let K7 : K := n1 ^ 7 * d2 ^ 3 * d3 ^ 2 * d4 * d5 * d6
  have hlin1 := row_to_linear_gen p q w spec1 (by decide) ps_spec1 qs_spec1 hA hD (fun m => hrow 1 m (by decide))
  have hlin2 := row_to_linear_gen p q w spec2 (by decide) ps_spec2 qs_spec2 hA hD (fun m => hrow 2 m (by decide))
  have hlin3 := row_to_linear_gen p q w spec3 (by decide) ps_spec3 qs_spec3 hA hD (fun m => hrow 3 m (by decide))
  have hlin4 := row_to_linear_gen p q w spec4 (by decide) ps_spec4 qs_spec4 hA hD (fun m => hrow 4 m (by decide))
  have hlin5 := row_to_linear_gen p q w spec5 (by decide) ps_spec5 qs_spec5 hA hD (fun m => hrow 5 m (by decide))
  have hlin6 := row_to_linear_gen p q w spec6 (by decide) ps_spec6 qs_spec6 hA hD (fun m => hrow 6 m (by decide))
  have hlin7 := row_to_linear_gen p q w spec7 (by decide) ps_spec7 qs_spec7 hA hD (fun m => hrow 7 m (by decide))
  -- Layer 1: x1
  let x1 := runL1 (coeffs1Of w)
  have hx1_eval : ∀ c < spec1.nv, (x1.getD c G1.zero).eval r h a1 a0 = S1 * xVec p q spec1 c := by
    intro c hc
    have hlt19 : c < 19 := hc
    by_cases h17 : c < 17
    · have hbil1 : ∀ m, bilSum p q 1 m = 0 := by
        intro m; rw [bilSum_eq_sum_pieces]; simp
      have hpop := popRow_sound spec1 (prow1 c) c dL1 (fcs1 c) w hHw
        (pop1_ok c hc (by simp; omega)) hc
        (by
          rw [nb1Row_ok c h17]; intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact (by decide : 17 < spec1.nv)
          · exact (by decide : 18 < spec1.nv))
        (xVec p q spec1) (fun k => -(8788 : K) * bilSum p q 1 (spec1.mLo + k)) hlin1
      have hrhs0 : ∑ k ∈ Finset.range spec1.mLen,
          eval5 ((prow1 c).getD k zero5) w * (-(8788 : K) * bilSum p q 1 (spec1.mLo + k)) = 0 := by
        apply Finset.sum_eq_zero; intro k _; simp [hbil1]
      rw [hrhs0, nb1Row_ok c h17, dL1_eq] at hpop
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, Int.cast_mul] at hpop
      have hrat : (nb1Ratio : K) ≠ 0 := by
        have hnz : nb1Ratio ≠ 0 := by decide
        exact Int.cast_ne_zero.mpr hnz
      have hcancel : (dNb1 : K) * xVec p q spec1 c +
          eval5 (nb1Row c).1 w * xVec p q spec1 17 + eval5 (nb1Row c).2 w * xVec p q spec1 18 = 0 := by
        apply mul_left_cancel₀ hrat
        rw [mul_zero]; linear_combination hpop
      have hx17 : xVec p q spec1 17 = r := by simp [xVec, spec1, r]
      have hx18 : xVec p q spec1 18 = 3 := by simp [xVec, spec1, hq112]
      rw [hx17, hx18] at hcancel
      have hget : x1.getD c G1.zero = ⟨-(3 * eval5 (nb1Row c).2 w), -eval5 (nb1Row c).1 w⟩ := by
        simp [x1, runL1, coeffs1Of, List.getD_eq_getElem?_getD, List.getElem?_append_left, h17]
      rw [hget, G1.eval]
      linear_combination -hcancel
    · have hcase : c = 17 ∨ c = 18 := by omega
      rcases hcase with rfl | rfl
      · have hget : x1.getD 17 G1.zero = G1.varR (dNb1 : K) := by
          simp [x1, runL1, coeffs1Of, List.getD_eq_getElem?_getD]
        rw [hget]; simp [G1.eval, G1.varR, xVec, spec1, S1, n1, r]
      · have hget : x1.getD 18 G1.zero = G1.const (3 * (dNb1 : K)) := by
          simp [x1, runL1, coeffs1Of, List.getD_eq_getElem?_getD]
        rw [hget]; simp [G1.eval, G1.const, xVec, spec1, S1, n1, hq112]; ring
  have hx1_p : ∀ ci < spec1.pLen, (x1.getD ci G1.zero).eval r h a1 a0 = S1 * p 1 (spec1.pLo + ci) := by
    intro ci hci
    have := hx1_eval ci (by unfold LSpec.nv spec1 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx1_q : ∀ cj < spec1.qLen, (x1.getD (spec1.pLen + cj) G1.zero).eval r h a1 a0 = S1 * q 1 (spec1.qLo + cj) := by
    intro cj hcj
    have := hx1_eval (spec1.pLen + cj) (by unfold LSpec.nv spec1 at *; omega)
    have hnot : ¬(spec1.pLen + cj < spec1.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 2: rhs2, x2
  let r2 := rhs2 (coeffs2Of w).m21 x1
  have hr2_len : r2.length = 19 := by simp [r2, rhs2]
  have hr2_eval : ∀ k < 19, (r2.getD k G2.zero).eval r h a1 a0 = K2 * (8788 * bilSum p q 2 (spec2.mLo + k)) := by
    intro k hk
    have hget : r2.getD k G2.zero =
        (bilPair G2.zero G2.add G2.sc mul11 spec1 spec1 (1 + k) x1 x1 G1.zero G1.zero).sc (8788 : K) := by
      simp [r2, rhs2, coeffs2Of, List.getD_eq_getElem?_getD, hk]
    rw [hget, G2.eval_sc]
    rw [eval_bilPair_eq_piece G2.zero G2.add G2.sc mul11
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G2.eval_zero r h a1 a0) (fun a b => G2.eval_add a b r h a1 a0)
      (fun c a => G2.eval_sc c a r h a1 a0) (fun a b => eval_mul11 a b r h a1 a0)
      spec1 spec1 (1 + k) x1 x1 G1.zero G1.zero p q S1 S1 ps_spec1 qs_spec1 hx1_p hx1_q]
    have hbil : bilSum p q 2 (1 + k) = bilPiece p q 1 1 (1 + k) := by
      rw [bilSum_eq_sum_pieces, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    rw [show spec2.mLo + k = 1 + k from rfl, hbil]
    dsimp only [K2, S1, n1, spec1]; ring
  let x2 := runL2 (coeffs2Of w) x1
  have hx2_eval : ∀ c < spec2.nv, (x2.getD c G2.zero).eval r h a1 a0 = S2 * xVec p q spec2 c := by
    intro c hc
    have hlt20 : c < 20 := hc
    by_cases h18 : c < 18
    · have hpop := popRow_sound spec2 (prow2 c) c dL2 (fcs2 c) w hHw
        (pop2_ok c hc (by simp; omega)) hc
        (by
          have hk := fcs2_keys c h18
          intro z hz
          have hm : z.1 ∈ [18, 19] := hk ▸ List.mem_map_of_mem hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h1 | h1 <;> rw [h1] <;> decide)
        (xVec p q spec2) (fun k => -(8788 : K) * bilSum p q 2 (spec2.mLo + k)) hlin2
      rw [fcsPairAt_sum w (fcs2 c) 18 19 (fcs2_keys c h18)] at hpop
      have hx18 : xVec p q spec2 18 = h := by simp [xVec, spec2, h]
      have hx19 : xVec p q spec2 19 = 3 := by simp [xVec, spec2, hq212]
      rw [hx18, hx19] at hpop
      have hget : x2.getD c G2.zero =
          (((dotG2 (evalListQ5 w (prow2 c)) r2).add ((G2.varH K2).sc (fcsPairAt w (fcs2 c)).1)).add
            ((G2.const (3 * K2)).sc (fcsPairAt w (fcs2 c)).2)).sc (-1) := by
        simp [x2, runL2, runL2FromRhs, coeffs2Of, r2, K2, n1,
          List.getD_eq_getElem?_getD, List.getElem?_append_left, h18]
      rw [hget, G2.eval_sc, G2.eval_add, G2.eval_add, G2.eval_sc, G2.eval_sc]
      rw [eval_dotG G2.zero G2.add G2.sc (fun z => z.eval r h a1 a0)
        (G2.eval_zero r h a1 a0) (fun a b => G2.eval_add a b r h a1 a0)
        (fun s a => G2.eval_sc s a r h a1 a0) (evalListQ5 w (prow2 c)) r2
        (by rw [evalListQ5, List.length_map, prow2_len c h18, hr2_len])]
      have hdot :
          ∑ k ∈ Finset.range r2.length, (evalListQ5 w (prow2 c)).getD k 0 * (r2.getD k G2.zero).eval r h a1 a0 =
          -K2 * ∑ k ∈ Finset.range spec2.mLen,
            eval5 ((prow2 c).getD k zero5) w * (-(8788 : K) * bilSum p q 2 (spec2.mLo + k)) := by
        rw [hr2_len, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk
        rw [evalListQ5_getD, hr2_eval k (Finset.mem_range.mp hk)]; ring
      rw [hdot]
      simp only [G2.eval, G2.varH, G2.const, zero_mul, add_zero, zero_add]
      dsimp only [S2, d2]
      linear_combination -K2 * hpop
    · have hcase : c = 18 ∨ c = 19 := by omega
      rcases hcase with rfl | rfl
      · have hget : x2.getD 18 G2.zero = G2.varH S2 := by
          simp [x2, runL2, runL2FromRhs, coeffs2Of, S2, K2, n1, d2,
            List.getD_eq_getElem?_getD]
        rw [hget]; simp [G2.eval, G2.varH, xVec, spec2, h]
      · have hget : x2.getD 19 G2.zero = G2.const (3 * S2) := by
          simp [x2, runL2, runL2FromRhs, coeffs2Of, S2, K2, n1, d2,
            List.getD_eq_getElem?_getD]
        rw [hget]; simp [G2.eval, G2.const, xVec, spec2, hq212]; ring
  have hx2_p : ∀ ci < spec2.pLen, (x2.getD ci G2.zero).eval r h a1 a0 = S2 * p 2 (spec2.pLo + ci) := by
    intro ci hci
    have := hx2_eval ci (by unfold LSpec.nv spec2 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx2_q : ∀ cj < spec2.qLen, (x2.getD (spec2.pLen + cj) G2.zero).eval r h a1 a0 = S2 * q 2 (spec2.qLo + cj) := by
    intro cj hcj
    have := hx2_eval (spec2.pLen + cj) (by unfold LSpec.nv spec2 at *; omega)
    have hnot : ¬(spec2.pLen + cj < spec2.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 3: rhs3, x3
  let r3 := rhs3 (coeffs3Of w).m31 x1 x2
  have hr3_len : r3.length = 19 := by simp [r3, rhs3]
  have hr3_eval : ∀ k < 19, (r3.getD k G3.zero).eval r h a1 a0 = K3 * (8788 * bilSum p q 3 (spec3.mLo + k)) := by
    intro k hk
    have hget : r3.getD k G3.zero =
        ((bilPair G3.zero G3.add G3.sc mul12 spec1 spec2 (1 + k) x1 x2 G1.zero G2.zero).add
         (bilPair G3.zero G3.add G3.sc (fun a b => mul12 b a) spec2 spec1 (1 + k) x2 x1 G2.zero G1.zero)).sc (d0 ^ 2) := by
      simp [r3, rhs3, coeffs3Of, d0, List.getD_eq_getElem?_getD, hk]
    rw [hget, G3.eval_sc, G3.eval_add]
    rw [eval_bilPair_eq_piece G3.zero G3.add G3.sc mul12
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G3.eval_zero r h a1 a0) (fun a b => G3.eval_add a b r h a1 a0)
      (fun c a => G3.eval_sc c a r h a1 a0) (fun a b => eval_mul12 a b r h a1 a0)
      spec1 spec2 (1 + k) x1 x2 G1.zero G2.zero p q S1 S2 ps_spec1 qs_spec2 hx1_p hx2_q]
    rw [eval_bilPair_eq_piece G3.zero G3.add G3.sc (fun a b => mul12 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G3.eval_zero r h a1 a0) (fun a b => G3.eval_add a b r h a1 a0)
      (fun c a => G3.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul12]; ring)
      spec2 spec1 (1 + k) x2 x1 G2.zero G1.zero p q S2 S1 ps_spec2 qs_spec1 hx2_p hx1_q]
    have hbil : bilSum p q 3 (1 + k) = bilPiece p q 1 2 (1 + k) + bilPiece p q 2 1 (1 + k) := by
      rw [bilSum_eq_sum_pieces]; simp [Finset.sum_Ico_succ_top]
    rw [show spec3.mLo + k = 1 + k from rfl, hbil]
    dsimp only [K3, K3div, S1, S2, K2, d0, n1, d2, spec1, spec2]; ring
  let x3 := runL3 (coeffs3Of w) x1 x2
  have hD11 : q 0 11 = eval5 (Dint 11) w / 8788 := hD 11 (by decide) (by decide)
  have hb1_k3 : (G3.varB1 (4 * K3div * eval5 (Dint 11) w) (-(3 * K3)) (2 * K3)).eval r h a1 a0 = K3 * q 3 11 := by
    simp only [G3.eval, G3.varB1, zero_mul, add_zero]
    rw [hq311, hD11]
    dsimp only [K3, d0, r, h]
    have h8 : (8788 : K) ≠ 0 := by norm_num
    field_simp [h8]; ring
  have hb1_s3 : (G3.varB1 (4 * S3div * eval5 (Dint 11) w) (-(3 * S3)) (2 * S3)).eval r h a1 a0 = S3 * q 3 11 := by
    simp only [G3.eval, G3.varB1, zero_mul, add_zero]
    rw [hq311, hD11]
    dsimp only [S3, d0, r, h]
    have h8 : (8788 : K) ≠ 0 := by norm_num
    field_simp [h8]; ring
  have hsol3_eval : ∀ idx < 18,
      let pc := pcs3.getD idx 0
      ((((dotG3 (evalListQ5 w (prow3 pc)) r3).add ((G3.varA1 K3).sc (fcsPairAt w (fcs3 pc)).1)).add
        ((G3.varB1 (4 * K3div * eval5 (Dint 11) w) (-(3 * K3)) (2 * K3)).sc (fcsPairAt w (fcs3 pc)).2)).sc (-1)).eval r h a1 a0 =
      S3 * xVec p q spec3 pc := by
    intro idx hidx
    dsimp only
    obtain ⟨hmem, hpc, hnf⟩ := pcs3_props idx hidx
    set pc := pcs3.getD idx 0
    have hpop := popRow_sound spec3 (prow3 pc) pc dL3 (fcs3 pc) w hHw
      (pop3_ok pc hpc hnf) hpc
      (by
        have hk := fcs3_keys pc hmem
        intro z hz
        have hm : z.1 ∈ [17, 18] := hk ▸ List.mem_map_of_mem hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h1 <;> rw [h1] <;> decide)
      (xVec p q spec3) (fun k => -(8788 : K) * bilSum p q 3 (spec3.mLo + k)) hlin3
    rw [fcsPairAt_sum w (fcs3 pc) 17 18 (fcs3_keys pc hmem)] at hpop
    have hx17 : xVec p q spec3 17 = a1 := by simp [xVec, spec3, a1]
    have hx18 : xVec p q spec3 18 = q 3 11 := by simp [xVec, spec3]
    rw [hx17, hx18] at hpop
    rw [G3.eval_sc, G3.eval_add, G3.eval_add, G3.eval_sc, G3.eval_sc, hb1_k3]
    rw [eval_dotG G3.zero G3.add G3.sc (fun z => z.eval r h a1 a0)
      (G3.eval_zero r h a1 a0) (fun a b => G3.eval_add a b r h a1 a0)
      (fun s a => G3.eval_sc s a r h a1 a0) (evalListQ5 w (prow3 pc)) r3
      (by rw [evalListQ5, List.length_map, prow3_len pc hmem, hr3_len])]
    have hdot :
        ∑ k ∈ Finset.range r3.length, (evalListQ5 w (prow3 pc)).getD k 0 * (r3.getD k G3.zero).eval r h a1 a0 =
        -K3 * ∑ k ∈ Finset.range spec3.mLen,
          eval5 ((prow3 pc).getD k zero5) w * (-(8788 : K) * bilSum p q 3 (spec3.mLo + k)) := by
      rw [hr3_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr3_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot]
    have ha1v : (G3.varA1 K3).eval r h a1 a0 = K3 * a1 := by simp [G3.eval, G3.varA1]
    rw [ha1v]
    have hS3 : S3 = K3 * d3 := by dsimp only [S3, S3div, K3]; ring
    rw [hS3]
    dsimp only [d3]
    linear_combination -K3 * hpop
  have hx3_eval : ∀ c < spec3.nv, (x3.getD c G3.zero).eval r h a1 a0 = S3 * xVec p q spec3 c := by
    intro c hc
    have hlt20 : c < 20 := hc
    by_cases h17 : c < 17
    · have hpcs : pcs3.getD c 0 = c := by interval_cases c <;> rfl
      have hget : x3.getD c G3.zero =
          ((((dotG3 (evalListQ5 w (prow3 c)) r3).add ((G3.varA1 K3).sc (fcsPairAt w (fcs3 c)).1)).add
            ((G3.varB1 (4 * K3div * eval5 (Dint 11) w) (-(3 * K3)) (2 * K3)).sc (fcsPairAt w (fcs3 c)).2)).sc (-1)) := by
        dsimp only [x3, runL3, runL3FromRhs, coeffs3Of]
        change (List.take 17 _ ++ _).getD c G3.zero = _
        rw [getD_take_append_left _ _ 17 c G3.zero h17 (by simp [pcs3])]
        rw [getD_map_zip_map (fun pc => evalListQ5 w (prow3 pc)) (fun pc => fcsPairAt w (fcs3 pc)) _ 0 G3.zero pcs3 c (by simp [pcs3]; omega)]
        rw [hpcs]; rfl
      rw [hget]
      simpa only [hpcs] using hsol3_eval c (by omega)
    · have hcase : c = 17 ∨ c = 18 ∨ c = 19 := by omega
      rcases hcase with rfl | rfl | rfl
      · have hget : x3.getD 17 G3.zero = G3.varA1 S3 := by
          dsimp only [x3, runL3, runL3FromRhs, coeffs3Of]
          rw [getD_take_append_right _ _ 17 17 G3.zero (le_refl 17) (by simp [pcs3])]
          rfl
        rw [hget]; simp [G3.eval, G3.varA1, xVec, spec3, a1]
      · have hget : x3.getD 18 G3.zero = G3.varB1 (4 * S3div * eval5 (Dint 11) w) (-(3 * S3)) (2 * S3) := by
          dsimp only [x3, runL3, runL3FromRhs, coeffs3Of]
          rw [getD_take_append_right _ _ 17 18 G3.zero (by decide) (by simp [pcs3])]
          rfl
        rw [hget, hb1_s3]; simp [xVec, spec3]
      · have hget : x3.getD 19 G3.zero =
            ((((dotG3 (evalListQ5 w (prow3 19)) r3).add ((G3.varA1 K3).sc (fcsPairAt w (fcs3 19)).1)).add
              ((G3.varB1 (4 * K3div * eval5 (Dint 11) w) (-(3 * K3)) (2 * K3)).sc (fcsPairAt w (fcs3 19)).2)).sc (-1)) := by
          dsimp only [x3, runL3, runL3FromRhs, coeffs3Of]
          rw [getD_take_append_right _ _ 17 19 G3.zero (by decide) (by simp [pcs3])]
          simp only [show 19 - 17 = 2 from rfl, List.getD_cons_succ, List.getD_cons_zero]
          rw [getD_map_zip_map (fun pc => evalListQ5 w (prow3 pc)) (fun pc => fcsPairAt w (fcs3 pc)) _ 0 G3.zero pcs3 17 (by decide)]
          rfl
        rw [hget]
        simpa only [show pcs3.getD 17 0 = 19 from rfl] using hsol3_eval 17 (by decide)
  have hx3_p : ∀ ci < spec3.pLen, (x3.getD ci G3.zero).eval r h a1 a0 = S3 * p 3 (spec3.pLo + ci) := by
    intro ci hci
    have := hx3_eval ci (by unfold LSpec.nv spec3 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx3_q : ∀ cj < spec3.qLen, (x3.getD (spec3.pLen + cj) G3.zero).eval r h a1 a0 = S3 * q 3 (spec3.qLo + cj) := by
    intro cj hcj
    have := hx3_eval (spec3.pLen + cj) (by unfold LSpec.nv spec3 at *; omega)
    have hnot : ¬(spec3.pLen + cj < spec3.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 4: rhs4, x4
  let r4 := rhs4 (coeffs4Of w).m41 (coeffs4Of w).m42 x1 x2 x3
  have hr4_len : r4.length = 19 := by simp [r4, rhs4]
  have hr4_eval : ∀ k < 19, (r4.getD k G4.zero).eval r h a1 a0 = K4 * (8788 * bilSum p q 4 (spec4.mLo + k)) := by
    intro k hk
    have hget : r4.getD k G4.zero =
        (((bilPair G4.zero G4.add G4.sc mul13 spec1 spec3 k x1 x3 G1.zero G3.zero).add
          (bilPair G4.zero G4.add G4.sc (fun a b => mul13 b a) spec3 spec1 k x3 x1 G3.zero G1.zero)).sc d2).add
         ((bilPair G4.zero G4.add G4.sc mul22 spec2 spec2 k x2 x2 G2.zero G2.zero).sc (d0 * d3)) := by
      simp [r4, rhs4, coeffs4Of, d0, d2, d3, List.getD_eq_getElem?_getD, hk]
    rw [hget, G4.eval_add, G4.eval_sc, G4.eval_add, G4.eval_sc]
    rw [eval_bilPair_eq_piece G4.zero G4.add G4.sc mul13
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G4.eval_zero r h a1 a0) (fun a b => G4.eval_add a b r h a1 a0)
      (fun c a => G4.eval_sc c a r h a1 a0) (fun a b => eval_mul13 a b r h a1 a0)
      spec1 spec3 k x1 x3 G1.zero G3.zero p q S1 S3 ps_spec1 qs_spec3 hx1_p hx3_q]
    rw [eval_bilPair_eq_piece G4.zero G4.add G4.sc (fun a b => mul13 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G4.eval_zero r h a1 a0) (fun a b => G4.eval_add a b r h a1 a0)
      (fun c a => G4.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul13]; ring)
      spec3 spec1 k x3 x1 G3.zero G1.zero p q S3 S1 ps_spec3 qs_spec1 hx3_p hx1_q]
    rw [eval_bilPair_eq_piece G4.zero G4.add G4.sc mul22
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G4.eval_zero r h a1 a0) (fun a b => G4.eval_add a b r h a1 a0)
      (fun c a => G4.eval_sc c a r h a1 a0) (fun a b => eval_mul22 a b r h a1 a0)
      spec2 spec2 k x2 x2 G2.zero G2.zero p q S2 S2 ps_spec2 qs_spec2 hx2_p hx2_q]
    have hbil : bilSum p q 4 k = bilPiece p q 1 3 k + bilPiece p q 2 2 k + bilPiece p q 3 1 k := by
      rw [bilSum_eq_sum_pieces]; simp [Finset.sum_Ico_succ_top]
    rw [show spec4.mLo + k = k from Nat.zero_add k, hbil]
    dsimp only [K4, S1, S2, K2, S3, S3div, K3div, d0, n1, d2, d3, spec1, spec2, spec3]; ring
  let x4 := runL4 (coeffs4Of w) x1 x2 x3
  have hsol4_eval : ∀ idx < 18,
      let pc := pcs4.getD idx 0
      (((dotG4 (evalListQ5 w (prow4 pc)) r4).add ((G4.varA0 K4).sc (fcsOneAt w (fcs4 pc)))).sc (-1)).eval r h a1 a0 =
      S4 * xVec p q spec4 pc := by
    intro idx hidx
    dsimp only
    obtain ⟨hmem, hpc, hnf⟩ := pcs4_props idx hidx
    set pc := pcs4.getD idx 0
    have hpop := popRow_sound spec4 (prow4 pc) pc dL4 (fcs4 pc) w hHw
      (pop4_ok pc hpc hnf) hpc
      (by
        have hk := fcs4_keys pc hmem
        intro z hz
        have hm : z.1 ∈ [17] := hk ▸ List.mem_map_of_mem hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rw [hm]; decide)
      (xVec p q spec4) (fun k => -(8788 : K) * bilSum p q 4 (spec4.mLo + k)) hlin4
    rw [fcsOneAt_sum w (fcs4 pc) 17 (fcs4_keys pc hmem)] at hpop
    have hx17 : xVec p q spec4 17 = a0 := by simp [xVec, spec4, a0]
    rw [hx17] at hpop
    rw [G4.eval_sc, G4.eval_add, G4.eval_sc]
    rw [eval_dotG G4.zero G4.add G4.sc (fun z => z.eval r h a1 a0)
      (G4.eval_zero r h a1 a0) (fun a b => G4.eval_add a b r h a1 a0)
      (fun s a => G4.eval_sc s a r h a1 a0) (evalListQ5 w (prow4 pc)) r4
      (by rw [evalListQ5, List.length_map, prow4_len pc hmem, hr4_len])]
    have hdot :
        ∑ k ∈ Finset.range r4.length, (evalListQ5 w (prow4 pc)).getD k 0 * (r4.getD k G4.zero).eval r h a1 a0 =
        -K4 * ∑ k ∈ Finset.range spec4.mLen,
          eval5 ((prow4 pc).getD k zero5) w * (-(8788 : K) * bilSum p q 4 (spec4.mLo + k)) := by
      rw [hr4_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr4_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot]
    have ha0v : (G4.varA0 K4).eval r h a1 a0 = K4 * a0 := by simp [G4.eval, G4.varA0]
    rw [ha0v]
    dsimp only [S4, d4]
    linear_combination -K4 * hpop
  have hx4_eval : ∀ c < spec4.nv, (x4.getD c G4.zero).eval r h a1 a0 = S4 * xVec p q spec4 c := by
    intro c hc
    have hlt19 : c < 19 := hc
    by_cases h17 : c < 17
    · have hpcs : pcs4.getD c 0 = c := by interval_cases c <;> rfl
      have hget : x4.getD c G4.zero =
          (((dotG4 (evalListQ5 w (prow4 c)) r4).add ((G4.varA0 K4).sc (fcsOneAt w (fcs4 c)))).sc (-1)) := by
        dsimp only [x4, runL4, runL4FromRhs, coeffs4Of]
        change (List.take 17 _ ++ _).getD c G4.zero = _
        rw [getD_take_append_left _ _ 17 c G4.zero h17 (by simp [pcs4])]
        rw [getD_map_zip_map (fun pc => evalListQ5 w (prow4 pc)) (fun pc => fcsOneAt w (fcs4 pc)) _ 0 G4.zero pcs4 c (by simp [pcs4]; omega)]
        rw [hpcs]; rfl
      rw [hget]
      simpa only [hpcs] using hsol4_eval c (by omega)
    · have hcase : c = 17 ∨ c = 18 := by omega
      rcases hcase with rfl | rfl
      · have hget : x4.getD 17 G4.zero = G4.varA0 S4 := by
          dsimp only [x4, runL4, runL4FromRhs, coeffs4Of]
          rw [getD_take_append_right _ _ 17 17 G4.zero (le_refl 17) (by simp [pcs4])]
          rfl
        rw [hget]; simp [G4.eval, G4.varA0, xVec, spec4, a0]
      · have hget : x4.getD 18 G4.zero =
            (((dotG4 (evalListQ5 w (prow4 18)) r4).add ((G4.varA0 K4).sc (fcsOneAt w (fcs4 18)))).sc (-1)) := by
          dsimp only [x4, runL4, runL4FromRhs, coeffs4Of]
          rw [getD_take_append_right _ _ 17 18 G4.zero (by decide) (by simp [pcs4])]
          simp only [show 18 - 17 = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]
          rw [getD_map_zip_map (fun pc => evalListQ5 w (prow4 pc)) (fun pc => fcsOneAt w (fcs4 pc)) _ 0 G4.zero pcs4 17 (by decide)]
          rfl
        rw [hget]
        simpa only [show pcs4.getD 17 0 = 18 from rfl] using hsol4_eval 17 (by decide)
  have hx4_p : ∀ ci < spec4.pLen, (x4.getD ci G4.zero).eval r h a1 a0 = S4 * p 4 (spec4.pLo + ci) := by
    intro ci hci
    have := hx4_eval ci (by unfold LSpec.nv spec4 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx4_q : ∀ cj < spec4.qLen, (x4.getD (spec4.pLen + cj) G4.zero).eval r h a1 a0 = S4 * q 4 (spec4.qLo + cj) := by
    intro cj hcj
    have := hx4_eval (spec4.pLen + cj) (by unfold LSpec.nv spec4 at *; omega)
    have hnot : ¬(spec4.pLen + cj < spec4.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 5: rhs5, x5, f1
  let r5 := rhs5 (coeffs5Of w).m51 (coeffs5Of w).m52 x1 x2 x3 x4
  have hr5_len : r5.length = 18 := by simp [r5, rhs5]
  have hr5_eval : ∀ k < 18, (r5.getD k G5.zero).eval r h a1 a0 = K5 * (8788 * bilSum p q 5 (spec5.mLo + k)) := by
    intro k hk
    have hget : r5.getD k G5.zero =
        (((bilPair G5.zero G5.add G5.sc mul14 spec1 spec4 k x1 x4 G1.zero G4.zero).add
          (bilPair G5.zero G5.add G5.sc (fun a b => mul14 b a) spec4 spec1 k x4 x1 G4.zero G1.zero)).sc d0).add
        (((bilPair G5.zero G5.add G5.sc mul23 spec2 spec3 k x2 x3 G2.zero G3.zero).add
          (bilPair G5.zero G5.add G5.sc (fun a b => mul23 b a) spec3 spec2 k x3 x2 G3.zero G2.zero)).sc d4) := by
      simp [r5, rhs5, coeffs5Of, d0, d4, List.getD_eq_getElem?_getD, hk]
    rw [hget, G5.eval_add, G5.eval_sc, G5.eval_add, G5.eval_sc, G5.eval_add]
    rw [eval_bilPair_eq_piece G5.zero G5.add G5.sc mul14
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun c a => G5.eval_sc c a r h a1 a0) (fun a b => eval_mul14 a b r h a1 a0)
      spec1 spec4 k x1 x4 G1.zero G4.zero p q S1 S4 ps_spec1 qs_spec4 hx1_p hx4_q]
    rw [eval_bilPair_eq_piece G5.zero G5.add G5.sc (fun a b => mul14 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun c a => G5.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul14]; ring)
      spec4 spec1 k x4 x1 G4.zero G1.zero p q S4 S1 ps_spec4 qs_spec1 hx4_p hx1_q]
    rw [eval_bilPair_eq_piece G5.zero G5.add G5.sc mul23
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun c a => G5.eval_sc c a r h a1 a0) (fun a b => eval_mul23 a b r h a1 a0)
      spec2 spec3 k x2 x3 G2.zero G3.zero p q S2 S3 ps_spec2 qs_spec3 hx2_p hx3_q]
    rw [eval_bilPair_eq_piece G5.zero G5.add G5.sc (fun a b => mul23 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun c a => G5.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul23]; ring)
      spec3 spec2 k x3 x2 G3.zero G2.zero p q S3 S2 ps_spec3 qs_spec2 hx3_p hx2_q]
    have hbil : bilSum p q 5 k =
        bilPiece p q 1 4 k + bilPiece p q 2 3 k + bilPiece p q 3 2 k + bilPiece p q 4 1 k := by
      rw [bilSum_eq_sum_pieces]; simp [Finset.sum_Ico_succ_top]
    rw [show spec5.mLo + k = k from Nat.zero_add k, hbil]
    dsimp only [K5, S1, S2, K2, S3, S3div, K3div, S4, K4, d0, n1, d2, d3, d4, spec1, spec2, spec3, spec4]; ring
  let res5 := runL5 (coeffs5Of w) x1 x2 x3 x4
  let x5 := res5.1
  have hf1_zero : res5.2.eval r h a1 a0 = 0 := by
    have hcop := copRow_sound spec5 (cop5 0) w hHw (cop5_ok 0 (by decide))
      (xVec p q spec5) (fun k => -(8788 : K) * bilSum p q 5 (spec5.mLo + k)) hlin5
    change (dotG5 (evalListQ5 w (cop5 0)) r5).eval r h a1 a0 = 0
    rw [eval_dotG G5.zero G5.add G5.sc (fun z => z.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun s a => G5.eval_sc s a r h a1 a0) (evalListQ5 w (cop5 0)) r5
      (by rw [evalListQ5, List.length_map, cop5_len, hr5_len])]
    have hdot :
        ∑ k ∈ Finset.range r5.length, (evalListQ5 w (cop5 0)).getD k 0 * (r5.getD k G5.zero).eval r h a1 a0 =
        -K5 * ∑ k ∈ Finset.range spec5.mLen,
          eval5 ((cop5 0).getD k zero5) w * (-(8788 : K) * bilSum p q 5 (spec5.mLo + k)) := by
      rw [hr5_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr5_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot, hcop, mul_zero]
  have hx5_eval : ∀ c < spec5.nv, (x5.getD c G5.zero).eval r h a1 a0 = S5 * xVec p q spec5 c := by
    intro c hc
    have hlt17 : c < 17 := hc
    have hpop := popRow_sound spec5 (prow5 c) c dL5 (fcs5 c) w hHw
      (pop5_ok c hc (by simp)) hc
      (by rw [fcs5_nil c hlt17]; simp)
      (xVec p q spec5) (fun k => -(8788 : K) * bilSum p q 5 (spec5.mLo + k)) hlin5
    rw [fcs5_nil c hlt17] at hpop
    simp only [List.map_nil, List.sum_nil, add_zero] at hpop
    have hget : x5.getD c G5.zero = (dotG5 (evalListQ5 w (prow5 c)) r5).sc (-1) := by
      simp [x5, res5, runL5, runL5FromRhs, coeffs5Of, r5, List.getD_eq_getElem?_getD, hlt17]
    rw [hget, G5.eval_sc]
    rw [eval_dotG G5.zero G5.add G5.sc (fun z => z.eval r h a1 a0)
      (G5.eval_zero r h a1 a0) (fun a b => G5.eval_add a b r h a1 a0)
      (fun s a => G5.eval_sc s a r h a1 a0) (evalListQ5 w (prow5 c)) r5
      (by rw [evalListQ5, List.length_map, prow5_len c hlt17, hr5_len])]
    have hdot :
        ∑ k ∈ Finset.range r5.length, (evalListQ5 w (prow5 c)).getD k 0 * (r5.getD k G5.zero).eval r h a1 a0 =
        -K5 * ∑ k ∈ Finset.range spec5.mLen,
          eval5 ((prow5 c).getD k zero5) w * (-(8788 : K) * bilSum p q 5 (spec5.mLo + k)) := by
      rw [hr5_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr5_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot]
    dsimp only [S5, d5]
    linear_combination -K5 * hpop
  have hx5_p : ∀ ci < spec5.pLen, (x5.getD ci G5.zero).eval r h a1 a0 = S5 * p 5 (spec5.pLo + ci) := by
    intro ci hci
    have := hx5_eval ci (by unfold LSpec.nv spec5 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx5_q : ∀ cj < spec5.qLen, (x5.getD (spec5.pLen + cj) G5.zero).eval r h a1 a0 = S5 * q 5 (spec5.qLo + cj) := by
    intro cj hcj
    have := hx5_eval (spec5.pLen + cj) (by unfold LSpec.nv spec5 at *; omega)
    have hnot : ¬(spec5.pLen + cj < spec5.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 6: rhs6, x6, f2, f3
  let r6 := rhs6 (coeffs6Of w).m61 (coeffs6Of w).m62 (coeffs6Of w).m63 x1 x2 x3 x4 x5
  have hr6_len : r6.length = 17 := by simp [r6, rhs6]
  have hr6_eval : ∀ k < 17, (r6.getD k G6.zero).eval r h a1 a0 = K6 * (8788 * bilSum p q 6 (spec6.mLo + k)) := by
    intro k hk
    have hget : r6.getD k G6.zero =
        ((((bilPair G6.zero G6.add G6.sc mul15 spec1 spec5 k x1 x5 G1.zero G5.zero).add
           (bilPair G6.zero G6.add G6.sc (fun a b => mul15 b a) spec5 spec1 k x5 x1 G5.zero G1.zero)).sc (d0 ^ 2 * d2 * d3)).add
         (((bilPair G6.zero G6.add G6.sc mul24 spec2 spec4 k x2 x4 G2.zero G4.zero).add
           (bilPair G6.zero G6.add G6.sc (fun a b => mul24 b a) spec4 spec2 k x4 x2 G4.zero G2.zero)).sc (d0 ^ 2 * d3 * d5))).add
         ((bilPair G6.zero G6.add G6.sc mul33 spec3 spec3 k x3 x3 G3.zero G3.zero).sc (d2 * d4 * d5)) := by
      simp [r6, rhs6, coeffs6Of, d0, d2, d3, d4, d5, List.getD_eq_getElem?_getD, hk]
    rw [hget, G6.eval_add, G6.eval_add, G6.eval_sc, G6.eval_add, G6.eval_sc, G6.eval_add, G6.eval_sc]
    rw [eval_bilPair_eq_piece G6.zero G6.add G6.sc mul15
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun c a => G6.eval_sc c a r h a1 a0) (fun a b => eval_mul15 a b r h a1 a0)
      spec1 spec5 k x1 x5 G1.zero G5.zero p q S1 S5 ps_spec1 qs_spec5 hx1_p hx5_q]
    rw [eval_bilPair_eq_piece G6.zero G6.add G6.sc (fun a b => mul15 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun c a => G6.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul15]; ring)
      spec5 spec1 k x5 x1 G5.zero G1.zero p q S5 S1 ps_spec5 qs_spec1 hx5_p hx1_q]
    rw [eval_bilPair_eq_piece G6.zero G6.add G6.sc mul24
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun c a => G6.eval_sc c a r h a1 a0) (fun a b => eval_mul24 a b r h a1 a0)
      spec2 spec4 k x2 x4 G2.zero G4.zero p q S2 S4 ps_spec2 qs_spec4 hx2_p hx4_q]
    rw [eval_bilPair_eq_piece G6.zero G6.add G6.sc (fun a b => mul24 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun c a => G6.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul24]; ring)
      spec4 spec2 k x4 x2 G4.zero G2.zero p q S4 S2 ps_spec4 qs_spec2 hx4_p hx2_q]
    rw [eval_bilPair_eq_piece G6.zero G6.add G6.sc mul33
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun c a => G6.eval_sc c a r h a1 a0) (fun a b => eval_mul33 a b r h a1 a0)
      spec3 spec3 k x3 x3 G3.zero G3.zero p q S3 S3 ps_spec3 qs_spec3 hx3_p hx3_q]
    have hbil : bilSum p q 6 k =
        bilPiece p q 1 5 k + bilPiece p q 2 4 k + bilPiece p q 3 3 k +
        bilPiece p q 4 2 k + bilPiece p q 5 1 k := by
      rw [bilSum_eq_sum_pieces]; simp [Finset.sum_Ico_succ_top]
    rw [show spec6.mLo + k = k from Nat.zero_add k, hbil]
    dsimp only [K6, S1, S2, K2, S3, S3div, K3div, S4, K4, S5, K5, d0, n1, d2, d3, d4, d5,
      spec1, spec2, spec3, spec4, spec5]; ring
  let res6 := runL6 (coeffs6Of w) x1 x2 x3 x4 x5
  let x6 := res6.1
  have hcop6_zero : ∀ i < 2, (cop6 i).length = 17 → (dotG6 (evalListQ5 w (cop6 i)) r6).eval r h a1 a0 = 0 := by
    intro i hi hlen
    have hcop := copRow_sound spec6 (cop6 i) w hHw (cop6_ok i hi)
      (xVec p q spec6) (fun k => -(8788 : K) * bilSum p q 6 (spec6.mLo + k)) hlin6
    rw [eval_dotG G6.zero G6.add G6.sc (fun z => z.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun s a => G6.eval_sc s a r h a1 a0) (evalListQ5 w (cop6 i)) r6
      (by rw [evalListQ5, List.length_map, hlen, hr6_len])]
    have hdot :
        ∑ k ∈ Finset.range r6.length, (evalListQ5 w (cop6 i)).getD k 0 * (r6.getD k G6.zero).eval r h a1 a0 =
        -K6 * ∑ k ∈ Finset.range spec6.mLen,
          eval5 ((cop6 i).getD k zero5) w * (-(8788 : K) * bilSum p q 6 (spec6.mLo + k)) := by
      rw [hr6_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr6_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot, hcop, mul_zero]
  have hf2_zero : res6.2.1.eval r h a1 a0 = 0 := hcop6_zero 0 (by decide) cop6_len.1
  have hf3_zero : res6.2.2.eval r h a1 a0 = 0 := hcop6_zero 1 (by decide) cop6_len.2
  have hx6_eval : ∀ c < spec6.nv, (x6.getD c G6.zero).eval r h a1 a0 = S6 * xVec p q spec6 c := by
    intro c hc
    have hlt15 : c < 15 := hc
    have hpop := popRow_sound spec6 (prow6 c) c dL6 (fcs6 c) w hHw
      (pop6_ok c hc (by simp)) hc
      (by rw [fcs6_nil c hlt15]; simp)
      (xVec p q spec6) (fun k => -(8788 : K) * bilSum p q 6 (spec6.mLo + k)) hlin6
    rw [fcs6_nil c hlt15] at hpop
    simp only [List.map_nil, List.sum_nil, add_zero] at hpop
    have hget : x6.getD c G6.zero = (dotG6 (evalListQ5 w (prow6 c)) r6).sc (-1) := by
      simp [x6, res6, runL6, runL6FromRhs, coeffs6Of, r6, List.getD_eq_getElem?_getD, hlt15]
    rw [hget, G6.eval_sc]
    rw [eval_dotG G6.zero G6.add G6.sc (fun z => z.eval r h a1 a0)
      (G6.eval_zero r h a1 a0) (fun a b => G6.eval_add a b r h a1 a0)
      (fun s a => G6.eval_sc s a r h a1 a0) (evalListQ5 w (prow6 c)) r6
      (by rw [evalListQ5, List.length_map, prow6_len c hlt15, hr6_len])]
    have hdot :
        ∑ k ∈ Finset.range r6.length, (evalListQ5 w (prow6 c)).getD k 0 * (r6.getD k G6.zero).eval r h a1 a0 =
        -K6 * ∑ k ∈ Finset.range spec6.mLen,
          eval5 ((prow6 c).getD k zero5) w * (-(8788 : K) * bilSum p q 6 (spec6.mLo + k)) := by
      rw [hr6_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr6_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot]
    dsimp only [S6, d6]
    linear_combination -K6 * hpop
  have hx6_p : ∀ ci < spec6.pLen, (x6.getD ci G6.zero).eval r h a1 a0 = S6 * p 6 (spec6.pLo + ci) := by
    intro ci hci
    have := hx6_eval ci (by unfold LSpec.nv spec6 at *; omega)
    rw [xVec, if_pos hci] at this; exact this
  have hx6_q : ∀ cj < spec6.qLen, (x6.getD (spec6.pLen + cj) G6.zero).eval r h a1 a0 = S6 * q 6 (spec6.qLo + cj) := by
    intro cj hcj
    have := hx6_eval (spec6.pLen + cj) (by unfold LSpec.nv spec6 at *; omega)
    have hnot : ¬(spec6.pLen + cj < spec6.pLen) := by omega
    rw [xVec, if_neg hnot, Nat.add_sub_cancel_left] at this; exact this
  -- Layer 7: rhs7, g1, g2, g3
  let r7 := rhs7 (coeffs7Of w).m71 (coeffs7Of w).m72 (coeffs7Of w).m73 x1 x2 x3 x4 x5 x6
  have hr7_len : r7.length = 16 := by simp [r7, rhs7]
  have hr7_eval : ∀ k < 16, (r7.getD k G7.zero).eval r h a1 a0 = K7 * (8788 * bilSum p q 7 (spec7.mLo + k)) := by
    intro k hk
    have hget : r7.getD k G7.zero =
        ((((bilPair G7.zero G7.add G7.sc mul16 spec1 spec6 k x1 x6 G1.zero G6.zero).add
           (bilPair G7.zero G7.add G7.sc (fun a b => mul16 b a) spec6 spec1 k x6 x1 G6.zero G1.zero)).sc 1).add
         (((bilPair G7.zero G7.add G7.sc mul25 spec2 spec5 k x2 x5 G2.zero G5.zero).add
           (bilPair G7.zero G7.add G7.sc (fun a b => mul25 b a) spec5 spec2 k x5 x2 G5.zero G2.zero)).sc (d0 * d3 * d6))).add
         (((bilPair G7.zero G7.add G7.sc mul34 spec3 spec4 k x3 x4 G3.zero G4.zero).add
           (bilPair G7.zero G7.add G7.sc (fun a b => mul34 b a) spec4 spec3 k x4 x3 G4.zero G3.zero)).sc (d5 * d6)) := by
      simp [r7, rhs7, coeffs7Of, d0, d3, d5, d6, List.getD_eq_getElem?_getD, hk]
    rw [hget, G7.eval_add, G7.eval_add, G7.eval_sc, G7.eval_add, G7.eval_sc, G7.eval_add, G7.eval_sc, G7.eval_add]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc mul16
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => eval_mul16 a b r h a1 a0)
      spec1 spec6 k x1 x6 G1.zero G6.zero p q S1 S6 ps_spec1 qs_spec6 hx1_p hx6_q]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc (fun a b => mul16 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul16]; ring)
      spec6 spec1 k x6 x1 G6.zero G1.zero p q S6 S1 ps_spec6 qs_spec1 hx6_p hx1_q]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc mul25
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => eval_mul25 a b r h a1 a0)
      spec2 spec5 k x2 x5 G2.zero G5.zero p q S2 S5 ps_spec2 qs_spec5 hx2_p hx5_q]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc (fun a b => mul25 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul25]; ring)
      spec5 spec2 k x5 x2 G5.zero G2.zero p q S5 S2 ps_spec5 qs_spec2 hx5_p hx2_q]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc mul34
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => eval_mul34 a b r h a1 a0)
      spec3 spec4 k x3 x4 G3.zero G4.zero p q S3 S4 ps_spec3 qs_spec4 hx3_p hx4_q]
    rw [eval_bilPair_eq_piece G7.zero G7.add G7.sc (fun a b => mul34 b a)
      (fun a => a.eval r h a1 a0) (fun b => b.eval r h a1 a0) (fun c => c.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun c a => G7.eval_sc c a r h a1 a0) (fun a b => by rw [eval_mul34]; ring)
      spec4 spec3 k x4 x3 G4.zero G3.zero p q S4 S3 ps_spec4 qs_spec3 hx4_p hx3_q]
    have hbil : bilSum p q 7 k =
        bilPiece p q 1 6 k + bilPiece p q 2 5 k + bilPiece p q 3 4 k +
        bilPiece p q 4 3 k + bilPiece p q 5 2 k + bilPiece p q 6 1 k := by
      rw [bilSum_eq_sum_pieces]; simp [Finset.sum_Ico_succ_top]
    rw [show spec7.mLo + k = k from Nat.zero_add k, hbil]
    dsimp only [K7, S1, S2, K2, S3, S3div, K3div, S4, K4, S5, K5, S6, K6, d0, n1, d2, d3, d4, d5, d6,
      spec1, spec2, spec3, spec4, spec5, spec6]; ring
  have hcop7_zero : ∀ i < 3, (cop7 i).length = 16 → (dotG7 (evalListQ5 w (cop7 i)) r7).eval r h a1 a0 = 0 := by
    intro i hi hlen
    have hcop := copRow_sound spec7 (cop7 i) w hHw (cop7_ok i hi)
      (xVec p q spec7) (fun k => -(8788 : K) * bilSum p q 7 (spec7.mLo + k)) hlin7
    rw [eval_dotG G7.zero G7.add G7.sc (fun z => z.eval r h a1 a0)
      (G7.eval_zero r h a1 a0) (fun a b => G7.eval_add a b r h a1 a0)
      (fun s a => G7.eval_sc s a r h a1 a0) (evalListQ5 w (cop7 i)) r7
      (by rw [evalListQ5, List.length_map, hlen, hr7_len])]
    have hdot :
        ∑ k ∈ Finset.range r7.length, (evalListQ5 w (cop7 i)).getD k 0 * (r7.getD k G7.zero).eval r h a1 a0 =
        -K7 * ∑ k ∈ Finset.range spec7.mLen,
          eval5 ((cop7 i).getD k zero5) w * (-(8788 : K) * bilSum p q 7 (spec7.mLo + k)) := by
      rw [hr7_len, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [evalListQ5_getD, hr7_eval k (Finset.mem_range.mp hk)]; ring
    rw [hdot, hcop, mul_zero]
  exact ⟨hf1_zero, hf2_zero, hf3_zero,
    hcop7_zero 0 (by decide) cop7_len.1,
    hcop7_zero 1 (by decide) cop7_len.2.1,
    hcop7_zero 2 (by decide) cop7_len.2.2⟩

end B1EvalSystem
