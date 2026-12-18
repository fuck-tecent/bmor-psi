import Conjectures.ArxivProblems.CrossingPower.FpPhaseBOutput

noncomputable section
open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar Diagonal.Recut
namespace CharPTensorPrice.FpRecut
variable {p : ℕ} [Fact p.Prime] {s : Scale}
private abbrev gradeIndexPhaseBOutput0 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput1 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput2 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput3 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput4 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput5 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput6 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput7 : ℕ :=
    10000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput8 : ℕ :=
    20000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput9 : ℕ :=
    30000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput10 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput11 : ℕ :=
    200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput12 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput13 : ℕ :=
    1000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput14 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput15 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput16 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput17 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput18 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput19 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexPhaseBOutput20 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseBOutput21 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000

namespace Stage
variable {A : Starter s} (E : Stage p A)
local instance fastColorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance
open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

set_option maxRecDepth 10000 in
private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by exact (@Nat.le_trans ((Nat.clog 2 (Nat.card X) + 3) * 3) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 6)) (s.B 21000) (@BoundCore.R_mul s true (Nat.clog 2 (Nat.card X) + 3) 3 (@BoundCore.G.mk 0
      20000 0 2) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.R_add s true (Nat.clog 2 (Nat.card X)) 3 (@BoundCore.G.mk 0 20000 0 1) 1 1 (@BoundCore.R_trans true (Nat.clog 2 (Nat.card X)) (s.B
      20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) hlen (@BoundCore.R_of_eq true (s.B 20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.v_B s 20000)))
      (@BoundCore.R_trans true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0
      3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3)
      (@BoundCore.G.mk 0 20000 0 1) rfl)))) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0
      20000 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (s.B 21000) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 20000 0 6) (@BoundCore.G.mk 0 21000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1))
      (@BoundCore.v_B s 21000)))))

set_option maxRecDepth 10000 in
private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (@Nat.le_trans (packetLimit s * 2 ^ s.B 10100) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 2))) (2 ^ s.B 20000) (@BoundCore.L_mul s true (packetLimit s) (2 ^ s.B 10100)
      (@BoundCore.G.mk 0 10100 0 1) 1 1 (@BoundCore.R_trans true (packetLimit s) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 10100 0 1))) (@BoundCore.R_of_eq true (s.B (10 ^ 960)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))) (@BoundCore.L_B s
      gradeIndexPhaseBOutput16)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 1)))
      (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16)) (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1
      gradeIndexPhaseBOutput16) (@BoundCore.G.mk 0 10100 0 1) rfl)))) (@BoundCore.L_pow s true 2 (s.B 10100) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 10100 0 1) (@BoundCore.L_lit_hi s 2
      1 rfl) (@BoundCore.R_of_eq true (s.B 10100) (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 1)) (@BoundCore.v_B s 10100)))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0
      10100 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (2 ^ s.B 20000) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 2))) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 10100 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 10100 0 2) (@BoundCore.G.mk 0 20000 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B 20000) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 20000 0 1) (@BoundCore.L_lit_lo
      s 2 1 rfl) (@BoundCore.R_of_eq false (s.B 20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.v_B s 20000)))))

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

set_option maxRecDepth 10000 in
private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  exact (@Nat.le_trans ((tiny E.Tile).len) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (max 4 (w s)) (@BoundCore.R_trans true ((tiny E.Tile).len) (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0
      21000 0 1)) ((tile_fast E).len_le) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (max 4 (w s)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 1) (@BoundCore.G.mk 0 30000 0 1) rfl)) (@BoundCore.R_trans false (max 4 (w s)) (w s) (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 1)) (Nat.le_max_right 4 (w s)) (@BoundCore.R_of_eq false (s.B 30000) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000)))))

set_option maxRecDepth 10000 in
private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact (@Nat.le_trans (Nat.card E.C.D + 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 2)) (s.B 2) (@BoundCore.R_add s true (Nat.card E.C.D) 1 (@BoundCore.G.mk 0 1 0 1) 1 1 (@BoundCore.R_trans true
      (Nat.card E.C.D) (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) E.C.dim (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1)))
      (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (s.B 2) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 1 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1 0 2) (@BoundCore.G.mk 0 2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B
      2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v_B s 2))))

set_option maxRecDepth 10000 in
private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (@Nat.le_trans (tape s * 2) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0 2)) (s.B (10 ^ 240)) (@BoundCore.R_mul s true (tape s) 2 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0
      1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true (s.B (10 ^ 230)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput4))
      (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (s.B (10 ^ 240)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput4 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B (10 ^ 240)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput5))))

set_option maxRecDepth 10000 in
private theorem widen : width s ≤ w s := by exact (@Nat.le_trans (width s) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) (w s) (@BoundCore.R_of_eq true (s.B 1000) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.v_B s 1000))
    (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (w s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1))
    (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000 0 1) (@BoundCore.G.mk 0 30000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 30000)
    (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000))))

set_option maxRecDepth 10000 in
private theorem coord_fast : E.coordCodec.Fast (w s) (budget s) := by
  have C : (tiny E.Color).Fast (w s) (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_fin]; exact (@Nat.le_trans (packetLimit s) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))) (2 ^ s.B 20000) (@BoundCore.R_of_eq true (s.B (10 ^ 960)) (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))) (@BoundCore.L_B s gradeIndexPhaseBOutput16)) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
        gradeIndexPhaseBOutput16))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (2 ^ s.B 20000) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
        gradeIndexPhaseBOutput16))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16))
        (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput16) (@BoundCore.G.mk 0 20000 0 1) rfl))) (@BoundCore.L_pow s false
        2 (s.B 20000) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 20000 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B 20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0
        1)) (@BoundCore.v_B s 20000))))))
  have D : (tiny E.Small).Fast (w s) (s.B 21000) :=
    short (by exact (@Nat.le_trans (Nat.card E.Small) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 2))) (2 ^ s.B 20000) (@BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 1 2))) (small_card E) (@BoundCore.R_of_eq true (s.B 2) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 2))) (@BoundCore.L_B s 2))) (@Nat.le_trans (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 1 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (2 ^ s.B 20000) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0
        0 1 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 2)) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 2) (@BoundCore.G.mk 0 20000 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B 20000) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 20000 0 1)
        (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B 20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.v_B s 20000))))))
  have Q : (tiny (Query s)).Fast (w s) (s.B 21000) :=
    short (by rw [Nat.card_eq_fintype_card]; exact (@Nat.le_trans (Fintype.card (Query s)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput5))) (2 ^ s.B 20000) (@BoundCore.R_trans true (Fintype.card (Query s)) (s.B
        (10 ^ 240)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput5))) query_card (@BoundCore.R_of_eq true (s.B (10 ^ 240)) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput5))) (@BoundCore.L_B s gradeIndexPhaseBOutput5))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
        gradeIndexPhaseBOutput5))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (2 ^ s.B 20000) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
        gradeIndexPhaseBOutput5))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput5))
        (@BoundCore.v s (@BoundCore.G.mk 0 20000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput5) (@BoundCore.G.mk 0 20000 0 1) rfl))) (@BoundCore.L_pow s false
        2 (s.B 20000) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 20000 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B 20000) (@BoundCore.v s (@BoundCore.G.mk 0 20000 0
        1)) (@BoundCore.v_B s 20000))))))
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono
    (by exact (@Nat.le_trans (3 * (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5)) + 5)
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 7)) (budget s) (@BoundCore.R_add s true (3 * (s.B (10 ^ 210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 +
        (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5))) 5 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 6) 6 1 (@BoundCore.R_mul s true 3 (s.B (10 ^
        210) + (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5)) (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 2) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@BoundCore.R_add s true (s.B (10 ^
        210)) (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) + 5) (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput1 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 210)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1)) (@BoundCore.v_B s
        gradeIndexPhaseBOutput1)) (@BoundCore.R_trans true (3 * (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) +
        1)) + 5)) + 5) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 61)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1)) (@BoundCore.R_add s true (3 * (s.B
        21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5))) 5 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 60)
        60 1 (@BoundCore.R_mul s true 3 (s.B 21000 + (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5)) (@BoundCore.G.mk
        0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 20) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@BoundCore.R_add s true (s.B
        21000) (3 * (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) + 5) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 19
        (@BoundCore.R_trans true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true (s.B
        21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.R_add s true (3 * (fuel s +
        (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1))) 5 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 18) 18 1 (@BoundCore.R_mul s true
        3 (fuel s + (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1)) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0
        6) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@BoundCore.R_add s true (fuel s) (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B
        21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) + 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 5 (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)) (@BoundCore.R_add s true (fuel s + s.B 21000 + 1 + (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000
        + 1)) + 5)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 4) 4 1 (@BoundCore.R_add s true (fuel s + s.B 21000 + 1) (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) +
        5) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3) 3 1 (@BoundCore.R_add s true (fuel s + s.B 21000) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 2) 2 1 (@BoundCore.R_add s true
        (fuel s) (s.B 21000) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseBOutput0)) (@BoundCore.R_trans true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 1) (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))) (@BoundCore.R_trans true (3
        * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1)) + 5) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 19)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
        (@BoundCore.R_add s true (3 * (s.B 21000 + s.B 21000 + 1 + (s.B 21000 + s.B 21000 + 1))) 5 (@BoundCore.G.mk 0 21000 0 18) 18 1 (@BoundCore.R_mul s true 3 (s.B 21000 + s.B 21000 + 1 +
        (s.B 21000 + s.B 21000 + 1)) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 21000 0 6) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))
        (@BoundCore.R_add s true (s.B 21000 + s.B 21000 + 1) (s.B 21000 + s.B 21000 + 1) (@BoundCore.G.mk 0 21000 0 3) 3 3 (@BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 (@BoundCore.G.mk
        0 21000 0 2) 2 1 (@BoundCore.R_add s true (s.B 21000) (s.B 21000) (@BoundCore.G.mk 0 21000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0
        1)) (@BoundCore.v_B s 21000)) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000))) (@BoundCore.R_trans true 1 (@BoundCore.v
        s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))
        (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 21000 0
        1) rfl)))) (@BoundCore.R_add s true (s.B 21000 + s.B 21000) 1 (@BoundCore.G.mk 0 21000 0 2) 2 1 (@BoundCore.R_add s true (s.B 21000) (s.B 21000) (@BoundCore.G.mk 0 21000 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000)) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0
        21000 0 1)) (@BoundCore.v_B s 21000))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 21000 0 1) rfl)))))) (@BoundCore.R_trans true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s
        (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v_lit s 5)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5))
        (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 5) (@BoundCore.G.mk 0 21000 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk
        0 21000 0 19)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 19) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)
        rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))))) (@BoundCore.R_trans true 5 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v_lit s
        5)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 5)
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))))) (@BoundCore.R_trans true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v_lit s 5)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 5) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))))
        (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 61)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 61) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1) rfl))))) (@BoundCore.R_trans true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1)) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v_lit s 5)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 5) (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 7)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1))
        (budget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 7)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput1 0 7) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput15 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput15)))))

set_option maxRecDepth 10000 in
private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (budget s) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by exact
          (@Nat.le_trans (fuel s + 0 + 1 + (0 + (0 + 0 + 1) + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 4)) (budget s) (@BoundCore.R_add s true (fuel s + 0 + 1 + (0 + (0 + 0
              + 1) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3) 3 1 (@BoundCore.R_add s true (fuel s + 0 + 1) (0 + (0 + 0 + 1) + 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 2)
              2 1 (@BoundCore.R_add s true (fuel s + 0) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 1 (@BoundCore.R_add s true (fuel s) 0 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0
              1) 1 0 (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0))
              (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v
              s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 0)))) (@BoundCore.R_trans
              true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0
              0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom
              s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))) (@BoundCore.R_trans true (0 + (0 + 0 + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
              (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_add s true (0 + (0 + 0 + 1)) 1 (@BoundCore.G.mk 0 0 0 1) 1 1 (@BoundCore.R_add s true 0 (0 + 0 +
              1) (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_add s true (0 + 0) 1
              (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_add s true 0 0 (@BoundCore.G.mk 0 0 0 0) 0 0 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit
              s 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
              (@BoundCore.v_lit s 1)))) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0
              2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))))
              (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v
              s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
              (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0
              gradeIndexPhaseBOutput0 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (budget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0
              gradeIndexPhaseBOutput0 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 4)
              (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1))
              (@BoundCore.v_B s gradeIndexPhaseBOutput15)))))

set_option maxRecDepth 10000 in
private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; exact (@Nat.le_trans (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1 + (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 8)) (budget s)
      (@BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1 + (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 7) 7 1
      (@BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225) + 1) (0 + 1 + 1 + A.packetCodec.len * (0 + 2) + 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 3) 3 4
      (@BoundCore.R_add s true (fuel s + s.B 21000 + 1 + s.B (10 ^ 225)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 2) 2 1 (@BoundCore.R_add s true (fuel s + s.B 21000 + 1) (s.B (10 ^
      225)) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) 1 1 (@BoundCore.R_trans true (fuel s + s.B 21000 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.R_add s true (fuel s + s.B 21000) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 2) 2 1 (@BoundCore.R_add s
      true (fuel s) (s.B 21000) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
      (@BoundCore.v_B s gradeIndexPhaseBOutput0)) (@BoundCore.R_trans true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 1) (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput0 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk
      0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0
      3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 225)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.v_B s
      gradeIndexPhaseBOutput3))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.R_of_eq
      true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) rfl)))) (@BoundCore.R_add s true (0 + 1 + 1 +
      A.packetCodec.len * (0 + 2)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 3) 3 1 (@BoundCore.R_add s true (0 + 1 + 1) (A.packetCodec.len * (0 + 2)) (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput3 0 1) 1 2 (@BoundCore.R_trans true (0 + 1 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1))
      (@BoundCore.R_add s true (0 + 1) 1 (@BoundCore.G.mk 0 0 0 1) 1 1 (@BoundCore.R_add s true 0 1 (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk
      0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) rfl))) (@BoundCore.R_mul s true A.packetCodec.len (0 + 2) (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput3 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_trans true A.packetCodec.len (s.B (10 ^ 225)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1))
      ((Starter.packet_fast A).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 225)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput3)))
      (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput3 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) rfl)))))
      (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0
      8)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (budget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 8)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput3 0 8) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput15))))

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/- ### Gate fees -/

set_option maxRecDepth 10000 in
private theorem post_emits :
    A.publicCodec.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by exact (@Nat.le_trans (1 + amountFuel s + 0 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (s.B (10 ^ 250)) (@BoundCore.R_add s true (1 + amountFuel s + 0) 1 (@BoundCore.G.mk
        0 gradeIndexPhaseBOutput2 0 2) 2 1 (@BoundCore.R_add s true (1 + amountFuel s) 0 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 2) 2 0 (@BoundCore.R_add s true 1 (amountFuel s)
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1) 1 1 (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0
        1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1) rfl))) (@BoundCore.R_of_eq true
        (s.B (10 ^ 220)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput2))) (@BoundCore.R_trans true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s
        0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput2 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1))
        (s.B (10 ^ 250)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 250)) (@BoundCore.v
        s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput6)))))

set_option maxRecDepth 10000 in
private theorem mix_fast (d : E.C.D) :
    Digits (w s) E.rowCodec.src (s.B (10^300))
      (fun r => E.mix r d (E.gate.slope d)) ∧
      ∀ r, (E.mix r d (E.gate.slope d)).natAbs ≤ 2 ^ s.B (10^270) := by
  have hs : E.gate.slope d = 0 := E.C.slope_zero d
  constructor
  · simpa only [mix, hs, zero_mul, add_zero] using
      (E.any_amount (E.fee · d)).mono (s.B_pos _)
  · intro r
    simp only [mix, hs, zero_mul, add_zero]
    have h : (E.fee (E.tile r) d).natAbs ≤ 2 ^ s.B 1 := by
      rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow ]
      exact (E.C.tiny (E.tile r).1).charge (E.tile r).2 d
    exact h.trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

set_option maxRecDepth 10000 in
private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d).2 r).trans (by exact (@Nat.le_trans (2 ^ s.B (10 ^ 270)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0 1))) (2 ^ s.B (10 ^ 300)) (@BoundCore.L_pow s true 2 (s.B (10 ^ 270))
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0 1) (@BoundCore.L_lit_hi s 2 1 rfl) (@BoundCore.R_of_eq true (s.B (10 ^ 270)) (@BoundCore.v s (@BoundCore.G.mk
        0 gradeIndexPhaseBOutput12 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput12))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0 1))) (@Nat.pow
        2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1))) (2 ^ s.B (10 ^ 300)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0
        1))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0 1)) (@BoundCore.v
        s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput12 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) rfl)))
        (@BoundCore.L_pow s false 2 (s.B (10 ^ 300)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B
        (10 ^ 300)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput14))))))
  · rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans (Nat.card E.Small) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (s.B (10 ^ 300)) (@BoundCore.R_trans true (Nat.card E.Small) (s.B 2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1))
      (small_card E) (@BoundCore.R_of_eq true (s.B 2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v_B s 2))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (s.B (10 ^ 300)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput14 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 2 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 300))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput14))))

/- ### Local checks -/

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

set_option maxRecDepth 10000 in
private theorem ballot_emits :
    (tiny (Query s)).Emits (w s) E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ (by exact (@Nat.le_trans (Fintype.card (Query s)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (s.B (10 ^ 250)) (@BoundCore.R_trans true (Fintype.card (Query s)) (s.B (10 ^ 240))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) query_card (@BoundCore.R_of_eq true (s.B (10 ^ 240)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1))
      (@BoundCore.v_B s gradeIndexPhaseBOutput5))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6
      0 1)) (s.B (10 ^ 250)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput5 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 250)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput6)))))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]; exact (@Nat.le_trans ((tiny E.Tile).len + 1) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 2)) (max 4 (w s)) (@BoundCore.R_add s true ((tiny E.Tile).len) 1 (@BoundCore.G.mk 0 21000 0 1) 1 1
        (@BoundCore.R_trans true ((tiny E.Tile).len) (s.B 21000) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1)) ((tile_fast E).len_le) (@BoundCore.R_of_eq true (s.B 21000) (@BoundCore.v s
        (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.v_B s 21000))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 21000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 21000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (max 4 (w s)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 21000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 21000 0 2) (@BoundCore.G.mk 0 30000 0 1) rfl)) (@BoundCore.R_trans false (max 4 (w s)) (w s) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1))
        (Nat.le_max_right 4 (w s)) (@BoundCore.R_of_eq false (s.B 30000) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000)))))
    · rw [Nat.mul_zero]; exact (@Nat.le_trans (0 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (s.B (10 ^ 250)) (@BoundCore.R_add s true 0 1 (@BoundCore.G.mk 0 0 0 0) 0 1 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (s.B (10 ^ 250)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) rfl)) (@BoundCore.R_of_eq false
        (s.B (10 ^ 250)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput6))))
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

set_option maxRecDepth 10000 in
private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact (@Nat.le_trans (4 * (1 + 1) + s.B (10 ^ 250)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 2)) (s.B (10 ^ 260)) (@BoundCore.R_add s true (4 * (1 + 1)) (s.B (10 ^ 250))
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) 1 1 (@BoundCore.R_trans true (4 * (1 + 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 0 8)) (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput6 0 1)) (@BoundCore.R_mul s true 4 (1 + 1) (@BoundCore.G.mk 0 0 0 4) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true 4 (@BoundCore.v s (@BoundCore.G.mk 0 0 0
      4)) (@BoundCore.v_lit s 4)) (@BoundCore.R_add s true 1 1 (@BoundCore.G.mk 0 0 0 1) 1 1 (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 8)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 8) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) rfl))) (@BoundCore.R_of_eq true (s.B
      (10 ^ 250)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput6))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput6 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1)) (s.B (10 ^ 260)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput6 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 2) (@BoundCore.G.mk
      0 gradeIndexPhaseBOutput10 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 260)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1)) (@BoundCore.v_B s
      gradeIndexPhaseBOutput10))))

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

set_option maxRecDepth 10000 in
private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (budget s) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (by exact (@Nat.le_trans (s.B (10 ^ 250) + (s.B (10 ^ 300) + (1 + s.B (10 ^ 260)))) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 3)) (budget s) (@BoundCore.R_add s true (s.B (10 ^
        250)) (s.B (10 ^ 300) + (1 + s.B (10 ^ 260))) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) 1 2 (@BoundCore.R_trans true (s.B (10 ^ 250)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 250)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput6)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput6 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) rfl)))
        (@BoundCore.R_add s true (s.B (10 ^ 300)) (1 + s.B (10 ^ 260)) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 300)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput14)) (@BoundCore.R_trans true (1 + s.B (10 ^ 260)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput10 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.R_add s true 1 (s.B (10 ^ 260)) (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput10 0 1) 1 1 (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1) rfl))) (@BoundCore.R_of_eq true
        (s.B (10 ^ 260)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput10))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput10 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput10 0 2)
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput15 0 1)) (budget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15
        0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput14 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 600))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput15)))))

/- ### Exterior charges -/

set_option maxRecDepth 10000 in
private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans (Nat.card X) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (s.B (10 ^ 200)) (@BoundCore.R_trans true (Nat.card X) (s.B 2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) hc
        (@BoundCore.R_of_eq true (s.B 2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v_B s 2))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (s.B (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0
        0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 2 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)))))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; exact (@Nat.le_trans (s.L * (0 + 2) + s.B (10 ^ 200) + 0 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3)) (s.B (10 ^ 220)) (@BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^
      200) + 0) 1 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 2) 2 1 (@BoundCore.R_add s true (s.L * (0 + 2) + s.B (10 ^ 200)) 0 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 2) 2 0
      (@BoundCore.R_add s true (s.L * (0 + 2)) (s.B (10 ^ 200)) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) 1 1 (@BoundCore.R_trans true (s.L * (0 + 2)) (@BoundCore.v s (@BoundCore.G.mk
      0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.R_mul s true s.L (0 + 2) (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2)
      (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)) (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2
      (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s
      2)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0
      1000000 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
      (@BoundCore.v_B s gradeIndexPhaseBOutput0))) (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 0))
      (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput0 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk
      0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (s.B (10 ^ 220)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0
      gradeIndexPhaseBOutput0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 3) (@BoundCore.G.mk
      0 gradeIndexPhaseBOutput2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 220)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.v_B s
      gradeIndexPhaseBOutput2))))

set_option maxRecDepth 10000 in
private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (budget s)
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (@Nat.le_trans A.cap (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ s.B (10 ^ 200)) (@BoundCore.R_trans true A.cap (s.N * s.B (peak + 10 ^ 20)) (@Nat.pow 2 (@BoundCore.v
          s (@BoundCore.G.mk 0 1000000 0 2))) A.small.cap (@BoundCore.L_mul s true s.N (s.B (peak + 10 ^ 20)) (@BoundCore.G.mk 0 1000000 0 1) 1 1 (@BoundCore.R_of_eq true s.N (@Nat.pow 2
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_trans true (s.B (peak + 10 ^ 20)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
          gradeIndexPhaseBOutput21))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.R_of_eq true (s.B (peak + 10 ^ 20)) (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput21))) (@BoundCore.L_B s gradeIndexPhaseBOutput21)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1
          gradeIndexPhaseBOutput21))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput21))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput21) (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans
          (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))) (2 ^ s.B (10 ^ 200)) (@Nat.le_of_lt
          (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))) (@BoundCore.two_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.G.mk 0
          gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 200)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) (@BoundCore.L_lit_lo s 2
          1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)))))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact (@Nat.le_trans s.D (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ s.B (10 ^ 200)) (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)))
          (2 ^ s.B (10 ^ 200)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)))
          (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0
          1000000 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 200)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0
          gradeIndexPhaseBOutput0 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
          (@BoundCore.v_B s gradeIndexPhaseBOutput0)))))
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]; exact (@Nat.le_trans (quota s) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (2 ^ s.B (10 ^ 200)) (@BoundCore.L_mul s true 3 (s.N * s.B (peak - gap)) (@BoundCore.G.mk 0 1000000 0
          1) 1 2 (@BoundCore.R_trans true 3 (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_lit_hi s 3 2
          rfl) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000 0 1) rfl))))
          (@BoundCore.L_mul s true s.N (s.B (peak - gap)) (@BoundCore.G.mk 0 1000000 0 1) 1 1 (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)))
          (@BoundCore.L_N s)) (@BoundCore.R_trans true (s.B (peak - gap)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput17))) (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.R_of_eq true (s.B (peak - gap)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput17))) (@BoundCore.L_B s
          gradeIndexPhaseBOutput17)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput17))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0
          1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexPhaseBOutput17)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk
          0 0 1 gradeIndexPhaseBOutput17) (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))) (2 ^ s.B (10 ^ 200)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0
          1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 200)) (@BoundCore.G.mk 0 0
          0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0
          gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)))))
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by exact (@Nat.le_trans s.D (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ s.B (10 ^ 200)) (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
          (@BoundCore.v_lit s 2))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)))
          (2 ^ s.B (10 ^ 200)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)))
          (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0
          1000000 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B (10 ^ 200)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0
          gradeIndexPhaseBOutput0 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1))
          (@BoundCore.v_B s gradeIndexPhaseBOutput0))))))
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact (@Nat.le_trans (2 + 1) (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (s.B 2) (@BoundCore.R_add s true 2 1 (@BoundCore.G.mk 0 0 0 2) 2 1 (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (s.B 2) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 2) (@BoundCore.v s (@BoundCore.G.mk 0 2 0 1)) (@BoundCore.v_B s 2))))
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by exact (@Nat.le_trans (fuel s + s.B (10 ^ 220) + (s.B (10 ^ 220) + 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (budget s) (@BoundCore.R_add s true (fuel s + s.B (10 ^ 220))
        (s.B (10 ^ 220) + 0) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 2) 2 1 (@BoundCore.R_add s true (fuel s) (s.B (10 ^ 220)) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1) 1 1
        (@BoundCore.R_trans true (fuel s) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0
        1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 220)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.v_B s
        gradeIndexPhaseBOutput2))) (@BoundCore.R_add s true (s.B (10 ^ 220)) 0 (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1) 1 0 (@BoundCore.R_of_eq true (s.B (10 ^ 220)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput2)) (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s
        (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 0))))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (budget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput15 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput2 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl)) (@BoundCore.R_of_eq
        false (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput15)))))

set_option maxRecDepth 10000 in
theorem fast : E.output.FastB := by
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by exact (@Nat.le_trans (fuel s) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (s.B (10 ^ 600)) (@BoundCore.R_of_eq true (s.B (10 ^ 200)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput0)) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (s.B (10 ^ 600)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0
        gradeIndexPhaseBOutput15 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1) rfl)) (@BoundCore.R_of_eq
        false (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseBOutput15 0 1)) (@BoundCore.v_B s gradeIndexPhaseBOutput15)))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := by simp [output]
    exp_easy := (E.any_amount (fun _ => 0)).mono (s.B_pos _)
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage
end CharPTensorPrice.FpRecut

namespace CharPTensorPrice

/-- Exact Phase B with a single output soup chosen before the input. -/
theorem compression_to_phaseB_proved {p : ℕ} [Fact p.Prime]
    (h : FpHasCompression p) : FpPhaseB p := by
  obtain ⟨T, hT⟩ := FpRecut.Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A hAs ⟨hf⟩ hz
  let start : Recut.Starter s := ⟨A, hAs, hf⟩
  obtain ⟨E⟩ := hT s hs start
  refine ⟨E.output, E.small, E.fast, E.exp_zero, ?_⟩
  intro x
  exact E.pinCounts_eq hz x

end CharPTensorPrice
