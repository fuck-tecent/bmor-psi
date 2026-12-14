import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Propagation

/- Modified for order thirteen from Search by the goldbach-proofs contributors.
   Apache 2.0. Upstream CGandGameEngineLearner/goldbach-proofs,
   d9c12be172f775f229c925a9acfad4811f14a6f3, Vizing/TwelveVertexRankFourAllPartners.
   The bit-routing method follows Hacker’s Delight, second edition, section 7-4. -/
namespace Vizing13Inter
def toBank (depth base : ℕ) (bank : Deck) (s : Gate) : Bool :=
  s.valid && (s.output.width == 0 ||
    (decide (base + s.output.width ≤ bank.width) &&
      ((anyBits 12 fun j => anyBits (min j depth) fun i =>
        s.output.cols i j ^^^ (bank.cols i j >>> base)) &&& ones s.output.width == 0)))

theorem toBank_sound {G : SimpleGraph V} {depth base : ℕ} {bank : Deck} {s : Gate}
    (hs : s.valid = true → Present G depth s.output.block)
    (hv : toBank depth base bank s = true) : Present G depth bank.block := by
  rw [toBank, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, beq_iff_eq] at hv
  obtain ⟨h,hh,hc⟩ := hs hv.1
  have hl := ones_bit.mp hh
  rcases hv.2 with e | ⟨hbase,hall⟩
  · omega
  refine ⟨base+h,ones_bit.mpr (by omega),?_⟩
  intro i j hij hi hj
  have he : (s.output.cols i j ^^^ (bank.cols i j >>> base)).testBit h ≠ true := by
    intro hp
    have ha : ((anyBits 12 fun y => anyBits (min y depth) fun x =>
        s.output.cols x y ^^^ (bank.cols x y >>> base)) &&& ones s.output.width).testBit h = true :=
      and_bit.mpr ⟨anyBits_bit.mpr ⟨j,hj,
      anyBits_bit.mpr ⟨i,lt_min hij hi,hp⟩⟩,hh⟩
    rw [hall] at ha
    simp at ha
  rw [Nat.testBit_xor,Nat.testBit_shiftRight] at he
  have hbit : (s.output.cols i j).testBit h = (bank.cols i j).testBit (base+h) := by
    cases ha : (s.output.cols i j).testBit h <;>
      cases hb : (bank.cols i j).testBit (base+h) <;> simp_all only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  change (bank.cols i j).testBit (base+h) = true ↔ _
  rw [← hbit]
  exact hc i j hij hi hj

def sample (w : ℕ) (rows : List ℕ) : Deck :=
  ⟨w, fun i j => rows[edgePos i j]?.getD 0 ⟩

def links (m r : ℕ) (src dst : Deck) (a b : ℕ) : Prop :=
  ∀ (G : SimpleGraph V), Good G → Normal G m →
    ∀ h, a ≤ h → h < b → Carries G r src.cols h → Present G (r+1) dst.block

def checkLink (m r n a len base : ℕ) (src dst : Deck) : Bool :=
  toBank (r+1) base dst (promote m r n (src.slice a len))

theorem checked {m r n a len base : ℕ} {src dst : Deck}
    (hr : r < 11) (hm : m ≤ 6) (hh : checkLink m r n a len base src dst = true) :
    links m r src dst a (a+len) := by
  intro G hg hn h h1 h2 hc
  have hp := sliced_present (D := src) hc h1 h2
  exact toBank_sound (promoted hr hm hg hn hp) hh

theorem links.join {m r a b c : ℕ} {src dst : Deck}
    (h : links m r src dst a b) (k : links m r src dst b c) :
    links m r src dst a c := by
  intro G hg hn i h1 h2 hc
  rcases lt_or_ge i b with hb|hb
  · exact h G hg hn i h1 hb hc
  · exact k G hg hn i hb h2 hc

def Covered (m r : ℕ) (D : Deck) : Prop :=
  ∀ G : SimpleGraph V, Good G → Normal G m → Present G r D.block

theorem Covered.push {m r width : ℕ} {src dst : Deck}
    (hs : Covered m r src) (h : links m r src dst 0 width)
    (hw : src.width ≤ width) : Covered m (r+1) dst := by
  intro G hg hn
  obtain ⟨i,hi,hc⟩ := hs G hg hn
  exact h G hg hn i (Nat.zero_le i) ((ones_bit.mp hi).trans_le hw) hc

theorem startCov (m : ℕ) : Covered m 0 seed := by
  intro G _ _
  refine ⟨0,by decide,fun _ _ _ hi => by omega⟩

theorem emptyCov {m r : ℕ} {D : Deck} (hp : Covered m r D) (he : D.width = 0)
    (G : SimpleGraph V) (hg : Good G) (hn : Normal G m) : False := by
  obtain ⟨h,hh,_⟩ := hp G hg hn
  have := ones_bit.mp hh
  omega

end Vizing13Inter
