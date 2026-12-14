import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Conjectures.Erdos.P708.Part017

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

private noncomputable abbrev windowHarmonic := harmonic

-- FloorTangent.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
def qH (g : ℝ → ℝ) (H t : ℝ) : ℝ := t^2*(H-g t)
def qSlope (g : ℝ → ℝ) (H z : ℝ) := z*(2*(H-g z)-1)
def qBias (g : ℝ → ℝ) (H z : ℝ) := z^2*(1-H+g z)
theorem supporting {g : ℝ → ℝ} (h : LogLaws g) {H z t : ℝ}
    (hz : 0 < z) (ht : 0 < t) (hc : H-g z ≤ 1) :
    qH g H t ≤ qSlope g H z*t+qBias g H z := by
  have hl := mul_le_mul_of_nonneg_left (h.tangent ht hz) ht.le
  have he := mul_le_mul_of_nonneg_left hc (sq_nonneg (t-z))
  unfold qH qSlope qBias
  linarith only [hl,he]
theorem affine_cap {a b t m c : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hl : m*a+c ≤ 0) (hu : m*b+c ≤ 0) : m*t+c ≤ 0 := by
  rcases le_total m 0 with h | h
  · linarith only [hl,mul_le_mul_of_nonpos_left ha h]
  linarith only [hu,mul_le_mul_of_nonneg_left hb h]
def Endpoints (a b : ℝ) (f : ℝ → ℝ) : Prop := f a ≤ 0 ∧ f b ≤ 0
namespace Endpoints
variable {a b t A B z H : ℝ}
theorem count (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => A*u+B)) :
    A*t+B ≤ 0 := affine_cap ha hb he.1 he.2
theorem firstPlus (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => u^2+A*u+B)) :
    t^2+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have h := affine_cap (m := 2*t+A) (c := B-t^2) ha hb
    (by linarith only [h₁,sq_nonneg (a-t)]) (by linarith only [h₂,sq_nonneg (b-t)])
  linarith only [h]
theorem firstMinus (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => -2*z*u+z^2+A*u+B)) :
    -(t^2)+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have h := affine_cap (m := A-2*z) (c := B+z^2) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [h,sq_nonneg (t-z)]
theorem secondPlus {g : ℝ → ℝ} (h : LogLaws g) (ha : a ≤ t) (hb : t ≤ b)
    (ht : 0 < t) (hz : 0 < z) (hc : H-g z ≤ 1)
    (he : Endpoints a b (fun u => qSlope g H z*u+qBias g H z+A*u+B)) :
    qH g H t + A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have he' := affine_cap (m := A+qSlope g H z) (c := B+qBias g H z) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [he',supporting h hz ht hc]
theorem secondMinus {g : ℝ → ℝ} (h : LogLaws g) (ha : a ≤ t) (hb : t ≤ b)
    (ha' : 0 < a) (hc : H-g t ≤ 1)
    (he : Endpoints a b (fun u => -qH g H u+A*u+B)) :
    -qH g H t+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have ht := ha'.trans_le ha
  have he' := affine_cap (m := A-qSlope g H t) (c := B-qBias g H t) ha hb
    (by linarith only [h₁,supporting h ht ha' hc])
    (by linarith only [h₂,supporting h ht (ht.trans_le hb) hc])
  unfold qH qBias qSlope at *
  linarith only [he']
end Endpoints
theorem harmonic_nat (g : ℝ → ℝ) (h : LogLaws g) (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Icc 1 n, (1:ℝ)/j) - g n ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      simp [h.one]
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp), Nat.cast_succ]
    have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hn' : 0 < (n:ℝ)+1 := by linarith
    have hh : 1/((n:ℝ)+1) ≤ g (n+1)-g n := by
      apply (div_le_iff₀ hn').mpr
      linarith only [h.tangent hn' hp]
    linarith only [hh,ih (by omega)]
theorem harmonic_cap {g : ℝ → ℝ} (h : LogLaws g) {z : ℝ} (hz : 1 ≤ z) :
    harmonic z - g z ≤ 1 := by
  have hz' : 0 ≤ z := by linarith
  have hn : 1 ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz').mpr (by simpa using hz)
  have hp : (0:ℝ)<⌊z⌋₊ := by exact_mod_cast hn
  unfold harmonic rows
  linarith only [harmonic_nat g h _ hn, h.mono hp (Nat.floor_le hz')]
end
end Erdos708.FloorKernels
end

-- FloorBlocks.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
theorem Mix.adjoin (P : Mix ℕ) (k c : ℝ) (hk : 1 ≤ k) (b : Bool) :
    ∃ Q : Mix ℕ,
      (∀ t, Q.eval t = c*atom b k t + P.eval t) ∧
      Q.linear = c*slope b k + P.linear ∧
      (∀ g, Q.offset g = c*bias g b k+P.offset g) ∧ Q.mass = |c|+P.mass := by
  let i := P.cells.sup id + 1
  have hne : i ∉ P.cells := fun hi =>
    (Nat.not_succ_le_self _) (show i ≤ P.cells.sup id from le_sup (f := id) hi)
  let Q : Mix ℕ := {
    cells := insert i P.cells
    isTri := fun j => if j=i then b else P.isTri j
    width := fun j => if j=i then k else P.width j
    coeff := fun j => if j=i then c else P.coeff j
    admissible := by
      intro j hj
      split
      · exact hk
      exact P.admissible j ((mem_insert.mp hj).resolve_left (by assumption))
  }
  have hh : ∀ j ∈ P.cells, j ≠ i := fun j hj he => hne (he ▸ hj)
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro t
    simp only [Q,Mix.eval,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  · simp only [Q,Mix.linear,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  · intro g
    simp only [Q,Mix.offset,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  simp only [Q,Mix.mass,sum_insert hne, ↓reduceIte]
  congr 1
  exact sum_congr rfl fun j hj => by simp [hh j hj]
namespace Block
def C : ℕ := 10^12
structure Row where
  denom : ℕ
  weight : ℤ
  triangle : Bool
  deriving Repr
def k (r : Row) : ℝ := (r.denom:ℝ)/2
def wt (r : Row) : ℝ := (r.weight:ℝ)/C
def good (D : List Row) : Prop := ∀ r ∈ D, 2 ≤ r.denom
def value (D : List Row) (t : ℝ) :=
  (D.map (fun r => wt r * atom r.triangle (k r) t)).sum
def sl (D : List Row) :=
  (D.map (fun r => wt r * slope r.triangle (k r))).sum
def off (D : List Row) (g : ℝ → ℝ) :=
  (D.map (fun r => wt r * bias g r.triangle (k r))).sum
def norm (D : List Row) :=
  (D.map (fun r => |wt r|)).sum
theorem lift {D : List Row} (hd : good D) :
    ∃ P : Mix ℕ, (∀ t, P.eval t = value D t) ∧ P.linear = sl D ∧
      (∀ g, P.offset g = off D g) ∧ P.mass = norm D := by
  induction D with
  | nil =>
    refine ⟨⟨∅,fun _ => false,fun _ => 1,fun _ => 0,by simp⟩,?_⟩
    simp [Mix.eval,Mix.linear,Mix.offset,Mix.mass,value,sl,off,norm]
  | cons r D ih =>
    obtain ⟨P,hv,hl,ho,hn⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hk : 1 ≤ k r := by
      have h' : (2:ℝ) ≤ r.denom := by exact_mod_cast hd r (by simp)
      unfold k
      linarith
    obtain ⟨Q,hq,hs,hg,hm⟩ := P.adjoin (k r) (wt r) hk r.triangle
    refine ⟨Q,?_,?_,?_,?_⟩
    · intro t; rw [hq, hv]; simp [value]
    · rw [hs,hl]; simp [sl]
    · intro g; rw [hg,ho]; simp [off]
    rw [hm,hn]; simp [norm]
def lin (j : ℕ) (r : Row) : ℤ := r.weight * (j/r.denom:ℕ)
def con (j : ℕ) (r : Row) : ℤ :=
  if r.triangle then -lin j r * ((j/r.denom:ℕ)+1:ℤ) * r.denom else 0
def A (D : List Row) (j : ℕ) := (D.map (lin j)).sum
def B (D : List Row) (j : ℕ) := (D.map (con j)).sum
theorem index {t : ℝ} {j d : ℕ} (hd : 0 < d) (ha : (j:ℝ) ≤ 2*t)
    (hb : 2*t < (j:ℝ)+1) : ⌊t / (d/2:ℝ)⌋₊ = j/d := by
  have hp : 0 < (d:ℝ)/2 := by
    have : (0:ℝ)<d := by exact_mod_cast hd
    linarith
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  apply Nat.floor_eq_iff (div_nonneg ht hp.le) |>.mpr
  constructor
  · apply (le_div_iff₀ hp).mpr
    have h := Nat.div_mul_le_self j d
    have h' : ((j/d:ℕ):ℝ)*d ≤ j := by exact_mod_cast h
    linarith
  apply (div_lt_iff₀ hp).mpr
  have h := Nat.lt_mul_div_succ j hd
  have h' : (j:ℝ)+1 ≤ d*(((j/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith
theorem frame {D : List Row} (hd : good D) {j : ℕ} {t : ℝ} (ht : 0 < t)
    (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < (j:ℝ)+1) :
    4*C*t*value D t = 4*A D j*t + B D j := by
  induction D with
  | nil => simp [A,B,value]
  | cons r D ih =>
    have hh := hd r (by simp)
    have hk : 0 < r.denom := by omega
    have hidx : floorK (k r) t = ((j/r.denom:ℕ):ℝ) := by
      unfold floorK k
      rw [index hk ha hb]
    have hrow : 4*C*t*(wt r * atom r.triangle (k r) t) = 4*lin j r*t + con j r := by
      have hk' : (0:ℝ) < r.denom := by exact_mod_cast hk
      have hC : (0:ℝ) < C := by norm_num [C]
      cases he : r.triangle <;> simp only [atom,triK,wt,con,he,hidx,lin,Bool.false_eq_true,↓reduceIte]
      all_goals simp only [k, Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one]; field_simp; ring
    have hi := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    simp only [value,A,B,List.map_cons,List.sum_cons,Int.cast_add] at hi ⊢
    linarith only [hi,hrow]
end Block
end
end Erdos708.FloorKernels
end

-- FloorInputs.lean
section
namespace Erdos708.FloorKernels.Block
set_option maxRecDepth 100000 in
def Eplus : List Row := [
  ⟨2,1000000000000,false⟩,
  ⟨2,1500000000000,true⟩,
  ⟨3,1000000000000,true⟩,
  ⟨4,-1000000000000,false⟩,
  ⟨4,-500000000000,true⟩,
  ⟨5,1000000000000,true⟩,
  ⟨6,-1000000000000,false⟩,
  ⟨6,-333333333333,true⟩,
  ⟨7,-166666666667,false⟩,
  ⟨10,-1000000000000,false⟩,
  ⟨10,-600000000000,true⟩,
  ⟨11,-66666666667,false⟩,
  ⟨12,1000000000000,false⟩,
  ⟨14,-820890612320,false⟩,
  ⟨14,-179928908459,true⟩,
  ⟨15,-447460449,false⟩,
  ⟨16,-52004147007,false⟩,
  ⟨17,-31118022789,false⟩,
  ⟨19,-841960007,false⟩,
  ⟨20,959280875110,false⟩,
  ⟨21,153616677901,false⟩,
  ⟨22,-323378020504,false⟩,
  ⟨23,-429381626875,false⟩,
  ⟨24,-204259432821,false⟩,
  ⟨25,-24740883850,false⟩,
  ⟨26,-51034552187,false⟩,
  ⟨28,520742841992,false⟩,
  ⟨29,22109735310,false⟩,
  ⟨30,411642006341,false⟩,
  ⟨31,-11260569871,false⟩,
  ⟨32,20675163034,false⟩,
  ⟨33,62459293708,false⟩,
  ⟨34,-138309320993,false⟩,
  ⟨35,58928193497,false⟩,
  ⟨37,-451076460725,false⟩,
  ⟨38,-105869288287,false⟩,
  ⟨42,85365966079,false⟩,
  ⟨43,-153612666310,false⟩,
  ⟨47,-105472508086,false⟩,
  ⟨48,-62023302608,false⟩,
  ⟨52,51034552187,false⟩,
  ⟨53,7326938172,false⟩,
  ⟨54,191788865138,false⟩,
  ⟨55,48212572341,false⟩,
  ⟨56,178190077211,false⟩,
  ⟨57,-14762661802,false⟩,
  ⟨58,-2479819654,false⟩,
  ⟨60,-123080305328,false⟩,
  ⟨60,-2113676942448,true⟩]
set_option maxRecDepth 100000 in
def Eminus : List Row := [
  ⟨2,875000000000,false⟩,
  ⟨2,1875000000000,true⟩,
  ⟨3,500000000000,true⟩,
  ⟨4,-868660035649,false⟩,
  ⟨4,-432059679157,true⟩,
  ⟨5,5071971481,false⟩,
  ⟨5,294758351818,true⟩,
  ⟨6,-833185101416,false⟩,
  ⟨6,-665925507078,true⟩,
  ⟨7,334925782948,true⟩,
  ⟨8,26147231550,false⟩,
  ⟨9,10535927795,false⟩,
  ⟨10,-862160894229,false⟩,
  ⟨10,-508558656557,true⟩,
  ⟨11,111676442070,true⟩,
  ⟨12,362537962191,false⟩,
  ⟨14,-251269892239,false⟩,
  ⟨15,1030018998,false⟩,
  ⟨16,-34327830712,false⟩,
  ⟨18,-17460947810,false⟩,
  ⟨20,347109904838,false⟩,
  ⟨21,-4619357847,false⟩,
  ⟨22,-246494229557,false⟩,
  ⟨23,1848826703,false⟩,
  ⟨24,-87482264478,false⟩,
  ⟨25,-23602794035,false⟩,
  ⟨26,-228872984044,false⟩,
  ⟨28,235919090220,false⟩,
  ⟨30,227416308481,false⟩,
  ⟨31,-26613184835,false⟩,
  ⟨34,-66246222487,false⟩,
  ⟨35,-63538236929,false⟩,
  ⟨36,-46440273429,false⟩,
  ⟨37,-84639854797,false⟩,
  ⟨38,-132542976036,false⟩,
  ⟨39,13418929752,false⟩,
  ⟨40,70421100809,false⟩,
  ⟨42,220124195143,false⟩,
  ⟨43,-137922437034,false⟩,
  ⟨44,72884796482,false⟩,
  ⟨52,64569019021,false⟩,
  ⟨55,-4636250392,false⟩,
  ⟨57,39205829993,false⟩,
  ⟨60,1184126525620,true⟩]
set_option maxRecDepth 100000 in
def ZEminus : List ℕ := [0,0,13693,16201,23475,25000,33726,35422,42800,45353,53735,55000,60951,65000,72540,76538,83740,85000,92469,95000,100000,105000,113321,115000,120000,125000,131073,135000,142633,145000,150290,155000,160000,165000,170565,175000,180258,185000,190000,195000,200000,205000,210000,215000,220000,225000,230872,235000,240000,245000,250000,255000,260000,265000,270000,275000,280000,285000,290000,295000,301134,305000,310635,315000,322089,325000,332728,335000,340021,345000,352598,355000,360000,365000,370000,375000,380000,385000,390779,395000,400000,405000,410000,415000,420000,425000,430000,435000,440000,445000,450000,455000,460000,465000,470000,475000,480000,485000,490000,495000,500000,505000,510000,515000,520000,525000,530000,535000,540000,545000,550000,555000,560000,565000,570000,575000,580000,585000,590000,595000,600000,605000,610000,615000,620000,625000,630000,635000,640000,645000,650000,655000,660000,665000,670000,675000,680000,685000,690000,695000,700000,705000,710000,715000,720000,725000,730000,735000,740000,745000,750000,755000,760000,765000,770000,775000,780000,785000,790000,795000,800000,805000,810000,815000,820000,825000,830000,835000,840000,845000,850000,855000,860000,865000,870000,875000,880000,885000,890000,895000,900000,905000,910000,915000,920000,925000,930000,935000,940000,945000,950000,955000,960000,965000,970000,975000,980000,985000,990000,995000,1000000,1005000,1010000,1015000,1020000,1025000,1030000,1035000,1040000,1045000,1050000,1055000,1060000,1065000,1070000,1075000,1080000,1085000,1090000,1095000,1100000,1105000,1110000,1115000,1120000,1125000,1130000,1135000,1140000,1145000,1150000,1155000,1160000,1165000,1170000,1175000,1180000,1185000,1190000,1195000,1200000,1205000,1210000,1215000,1220000,1225000,1230000,1235000,1240000,1245000,1250000,1255000,1260000,1265000,1270000,1275000,1280000,1285000,1290000,1295000,1300000,1305000,1310000,1315000,1320000,1325000,1330000,1335000,1340000,1345000,1350000,1355000,1360000,1365000,1370000,1375000,1380000,1385000,1390000,1395000,1400000,1405000,1410000,1415000,1420000,1425000,1430000,1435000,1440000,1445000,1450000,1455000,1460000,1465000,1470000,1475000,1480000,1485000,1490000,1495000,1500000,1505000,1510000,1515000,1520000,1525000,1530000,1535000,1540000,1545000,1550000,1555000,1560000,1565000,1570000,1575000,1580000,1585000,1590000,1595000,1600000,1605000,1610000,1615000,1620000,1625000,1630000,1635000,1640000,1645000,1650000,1655000,1660000,1665000,1670000,1675000,1680000,1685000,1690000,1695000,1700000,1705000,1710000,1715000,1720000,1725000,1730000,1735000,1740000,1745000,1750000,1755000,1760000,1765000,1770000,1775000,1780000,1785000,1790000,1795000,1800000,1805000,1810000,1815000,1820000,1825000,1830000,1835000,1840000,1845000,1850000,1855000,1860000,1865000,1870000,1875000,1880000,1885000,1890000,1895000,1900000,1905000,1910000,1915000,1920000,1925000,1930000,1935000,1940000,1945000,1950000,1955000,1960000,1965000,1970000,1975000,1980000,1985000,1990000,1995000,2000000,2005000,2010000,2015000,2020000,2025000,2030000,2035000,2040000,2045000,2050000,2055000,2060000,2065000,2070000,2075000,2080000,2085000,2090000,2095000,2100000,2105000,2110000,2115000,2120000,2125000,2130000,2135000,2140000,2145000,2150000,2155000,2160000,2165000,2170000,2175000,2180000,2185000,2190000,2195000,2200000,2205000,2210000,2215000,2220000,2225000,2230000,2235000,2240000,2245000,2250000,2255000,2260000,2265000,2270000,2275000,2280000,2285000,2290000,2295000,2300000,2305000,2310000,2315000,2320000,2325000,2330000,2335000,2340000,2345000,2350000,2355000,2360000,2365000,2370000,2375000,2380000,2385000,2390000,2395000,2400000,2405000,2410000,2415000,2420000,2425000,2430000,2435000,2440000,2445000,2450000,2455000,2460000,2465000,2470000,2475000,2480000,2485000,2490000,2495000,2500000,2505000,2510000,2515000,2520000,2525000,2530000,2535000,2540000,2545000,2550000,2555000,2560000,2565000,2570000,2575000,2580000,2585000,2590000,2595000,2600000,2605000,2610000,2615000,2620000,2625000,2630000,2635000,2640000,2645000,2650000,2655000,2660000,2665000,2670000,2675000,2680000,2685000,2690000,2695000,2700000,2705000,2710000,2715000,2720000,2725000,2730000,2735000,2740000,2745000,2750000,2755000,2760000,2765000,2770000,2775000,2780000,2785000,2790000,2795000,2800000,2805000,2810000,2815000,2820000,2825000,2830000,2835000,2840000,2845000,2850000,2855000,2860000,2865000,2870000,2875000,2880000,2885000,2890000,2895000,2900000,2905000,2910000,2915000,2920000,2925000,2930000,2935000,2940000,2945000,2950000,2955000,2960000,2965000,2970000,2975000,2980000,2985000,2990000,2995000,3000000]
set_option maxRecDepth 100000 in
def Fplus : List Row := [
  ⟨2,1000000000000,false⟩,
  ⟨2,-144647195714,true⟩,
  ⟨3,-43129591170,false⟩,
  ⟨3,-869444676875,true⟩,
  ⟨4,-6258855653,false⟩,
  ⟨4,-125623652062,true⟩,
  ⟨5,-2718025129,false⟩,
  ⟨5,-385916012701,true⟩,
  ⟨6,20163783306,false⟩,
  ⟨6,547231024633,true⟩,
  ⟨7,-459502015227,true⟩,
  ⟨8,339660519,false⟩,
  ⟨8,105953369327,true⟩,
  ⟨9,20563977706,false⟩,
  ⟨9,212511533498,true⟩,
  ⟨10,13445613954,false⟩,
  ⟨12,-3608480679,false⟩,
  ⟨13,-3446600592,false⟩,
  ⟨14,-2238214941,false⟩,
  ⟨15,12455159502,false⟩,
  ⟨16,29830080978,false⟩,
  ⟨18,-18503042873,false⟩,
  ⟨19,-6697658792,false⟩,
  ⟨20,-7565144430,false⟩,
  ⟨21,6965183622,false⟩,
  ⟨22,3489267819,false⟩,
  ⟨23,5369651387,false⟩,
  ⟨24,10645562129,false⟩,
  ⟨25,-839671793,false⟩,
  ⟨30,-7952909817,false⟩,
  ⟨31,-1663465078,false⟩,
  ⟨32,-9466995134,false⟩,
  ⟨34,3966339623,false⟩,
  ⟨35,3678013663,false⟩,
  ⟨36,11230625293,false⟩,
  ⟨37,2924556687,false⟩,
  ⟨38,6611891308,false⟩,
  ⟨39,14365333970,false⟩,
  ⟨44,1057992163,false⟩,
  ⟨47,2689634903,false⟩,
  ⟨48,-5395241608,false⟩,
  ⟨49,3535725718,false⟩,
  ⟨50,-147550038,false⟩,
  ⟨52,1934249656,false⟩,
  ⟨53,4248218985,false⟩,
  ⟨54,209664979,false⟩,
  ⟨56,1772166290,false⟩,
  ⟨57,5144915578,false⟩,
  ⟨58,5442471487,false⟩,
  ⟨60,9137389460,false⟩,
  ⟨60,-23664687198,true⟩]
set_option maxRecDepth 100000 in
def ZFplus : List ℕ := [0,0,11218,16754,23579,25745,33735,36235,42572,46239,54483,55000,63251,65000,72196,78899,84999,85151,92001,95000,101260,108481,114653,115000,122773,125000,131140,135000,144217,145000,154306,155000,160653,165482,171701,176336,183811,185000,190048,195000,203320,205000,213833,215000,220760,226484,232689,235000,240827,245000,251737,256482,263366,265000,270203,275000,281241,286000,292209,295000,303149,305000,310000,315530,321848,325000,331952,335000,340000,345000,354515,355000,361438,365000,370000,375000,381523,385000,392020,395000,400484,405000,410310,415000,421551,425000,430000,435000,440978,445000,450000,455000,460000,465000,470387,475000,480609,485000,490000,495000,502008,505000,510002,515000,520000,525781,531988,535000,540000,545000,550000,555000,561506,565000,570000,575000,580000,585000,590000,595000,601258,605000,610000,615000,620000,625000,630647,635000,640000,645000,650111,655000,660000,665000,670000,675000,680000,685000,690000,695000,700000,705000,710163,715000,720000,725000,730000,735000,740000,745000,750000,755000,760000,765000,770000,775000,780000,785000,790000,795000,800000,805000,810000,815000,820000,825000,830000,835000,840000,845000,850000,855000,860000,865000,870000,875000,880000,885000,890000,895000,900000,905000,910000,915000,920000,925000,930000,935000,940000,945000,950000,955000,960000,965000,970000,975000,980000,985000,990000,995000,1000000,1005000,1010000,1015000,1020000,1025000,1030000,1035000,1040000,1045000,1050000,1055000,1060000,1065000,1070000,1075000,1080000,1085000,1090000,1095000,1100000,1105000,1110000,1115000,1120000,1125000,1130000,1135000,1140000,1145000,1150000,1155000,1160000,1165000,1170000,1175000,1180000,1185000,1190000,1195000,1200000,1205000,1210000,1215000,1220000,1225000,1230000,1235000,1240000,1245000,1250000,1255000,1260000,1265000,1270000,1275000,1280000,1285000,1290000,1295000,1300000,1305000,1310000,1315000,1320000,1325000,1330000,1335000,1340000,1345000,1350000,1355000,1360000,1365000,1370000,1375000,1380000,1385000,1390000,1395000,1400000,1405000,1410000,1415000,1420000,1425000,1430000,1435000,1440000,1445000,1450000,1455000,1460000,1465000,1470000,1475000,1480000,1485000,1490000,1495000,1500000,1505000,1510000,1515000,1520000,1525000,1530000,1535000,1540000,1545000,1550000,1555000,1560000,1565000,1570000,1575000,1580000,1585000,1590000,1595000,1600000,1605000,1610000,1615000,1620000,1625000,1630000,1635000,1640000,1645000,1650000,1655000,1660000,1665000,1670000,1675000,1680000,1685000,1690000,1695000,1700000,1705000,1710000,1715000,1720000,1725000,1730000,1735000,1740000,1745000,1750000,1755000,1760000,1765000,1770000,1775000,1780000,1785000,1790000,1795000,1800000,1805000,1810000,1815000,1820000,1825000,1830000,1835000,1840000,1845000,1850000,1855000,1860000,1865000,1870000,1875000,1880000,1885000,1890000,1895000,1900000,1905000,1910000,1915000,1920000,1925000,1930000,1935000,1940000,1945000,1950000,1955000,1960000,1965000,1970000,1975000,1980000,1985000,1990000,1995000,2000000,2005000,2010000,2015000,2020000,2025000,2030000,2035000,2040000,2045000,2050000,2055000,2060000,2065000,2070000,2075000,2080000,2085000,2090000,2095000,2100000,2105000,2110000,2115000,2120000,2125000,2130000,2135000,2140000,2145000,2150000,2155000,2160000,2165000,2170000,2175000,2180000,2185000,2190000,2195000,2200000,2205000,2210000,2215000,2220000,2225000,2230000,2235000,2240000,2245000,2250000,2255000,2260000,2265000,2270000,2275000,2280000,2285000,2290000,2295000,2300000,2305000,2310000,2315000,2320000,2325000,2330000,2335000,2340000,2345000,2350000,2355000,2360000,2365000,2370000,2375000,2380000,2385000,2390000,2395000,2400000,2405000,2410000,2415000,2420000,2425000,2430000,2435000,2440000,2445000,2450000,2455000,2460000,2465000,2470000,2475000,2480000,2485000,2490000,2495000,2500000,2505000,2510000,2515000,2520000,2525000,2530000,2535000,2540000,2545000,2550000,2555000,2560000,2565000,2570000,2575000,2580000,2585000,2590000,2595000,2600000,2605000,2610000,2615000,2620000,2625000,2630000,2635000,2640000,2645000,2650000,2655000,2660000,2665000,2670000,2675000,2680000,2685000,2690000,2695000,2700000,2705000,2710000,2715000,2720000,2725000,2730000,2735000,2740000,2745000,2750000,2755000,2760000,2765000,2770000,2775000,2780000,2785000,2790000,2795000,2800000,2805000,2810000,2815000,2820000,2825000,2830000,2835000,2840000,2845000,2850000,2855000,2860000,2865000,2870000,2875000,2880000,2885000,2890000,2895000,2900000,2905000,2910000,2915000,2920000,2925000,2930000,2935000,2940000,2945000,2950000,2955000,2960000,2965000,2970000,2975000,2980000,2985000,2990000,2995000,3000000]
set_option maxRecDepth 100000 in
def Fminus : List Row := [
  ⟨2,1000000000000,false⟩,
  ⟨2,-324592986487,true⟩,
  ⟨3,-895991471506,true⟩,
  ⟨4,386720740532,true⟩,
  ⟨5,-2669302485,false⟩,
  ⟨5,-896914528742,true⟩,
  ⟨6,1000547002826,true⟩,
  ⟨7,2722091471,false⟩,
  ⟨7,-385352444230,true⟩,
  ⟨8,-246801091214,true⟩,
  ⟨9,-1504392490,false⟩,
  ⟨9,-8677308928,true⟩,
  ⟨10,2669302485,false⟩,
  ⟨10,428796982050,true⟩,
  ⟨11,4883133301,false⟩,
  ⟨12,2249854689,false⟩,
  ⟨12,-219368227934,true⟩,
  ⟨13,-7956860973,false⟩,
  ⟨14,-7605224772,false⟩,
  ⟨15,2669302485,false⟩,
  ⟨15,230358847025,true⟩,
  ⟨16,31122662296,false⟩,
  ⟨17,4309318570,false⟩,
  ⟨18,5630686232,false⟩,
  ⟨19,1875020746,false⟩,
  ⟨20,-12584851508,false⟩,
  ⟨21,-2722091471,false⟩,
  ⟨23,736777718,false⟩,
  ⟨24,-1260248422,false⟩,
  ⟨26,7956860973,false⟩,
  ⟨27,2301960195,false⟩,
  ⟨28,4883133301,false⟩,
  ⟨29,5794460551,false⟩,
  ⟨32,-25376833130,false⟩,
  ⟨33,-13724763112,false⟩,
  ⟨34,-4309318570,false⟩,
  ⟨35,1012548799,false⟩,
  ⟨36,4621299837,false⟩,
  ⟨37,1363938941,false⟩,
  ⟨39,2346844240,false⟩,
  ⟨42,-41313434762,true⟩,
  ⟨45,-1926769119,false⟩,
  ⟨48,-3008647780,false⟩,
  ⟨51,-881750075,false⟩,
  ⟨53,-3859292218,false⟩,
  ⟨54,-472703655,false⟩,
  ⟨55,-2565186582,false⟩,
  ⟨57,1197854442,false⟩,
  ⟨59,2675076716,false⟩,
  ⟨60,4035292598,false⟩]
set_option maxRecDepth 100000 in
def Pplus : List Row := [
  ⟨2,1000000000000,false⟩,
  ⟨4,-1000000000000,false⟩,
  ⟨6,-1000000000000,false⟩,
  ⟨10,-963914192049,false⟩,
  ⟨11,-36085807951,false⟩,
  ⟨12,1000000000000,false⟩,
  ⟨14,-1000000000000,false⟩,
  ⟨20,963914192049,false⟩,
  ⟨22,-213517552831,false⟩,
  ⟨23,-399906392672,false⟩,
  ⟨24,-213981794778,false⟩,
  ⟨25,-136508451768,false⟩,
  ⟨26,-88678904687,false⟩,
  ⟨27,15605146736,false⟩,
  ⟨28,565977337807,false⟩,
  ⟨29,54213025623,false⟩,
  ⟨30,416797586571,false⟩,
  ⟨33,36085807951,false⟩,
  ⟨34,-184287109697,false⟩,
  ⟨37,-427903368085,false⟩,
  ⟨38,-110306491537,false⟩,
  ⟨39,-34032588496,false⟩,
  ⟨42,188972708474,false⟩,
  ⟨43,-182839789877,false⟩,
  ⟨46,-104405802867,false⟩,
  ⟨47,-48861000895,false⟩,
  ⟨48,-36548474261,false⟩,
  ⟨52,122038459639,false⟩,
  ⟨54,120806971977,false⟩,
  ⟨56,204462905770,false⟩,
  ⟨60,-59906100845,false⟩,
  ⟨60,-2301915194992,true⟩]
set_option maxRecDepth 100000 in
def Pminus : List Row := [
  ⟨2,1000000000000,false⟩,
  ⟨4,-1000000000000,false⟩,
  ⟨6,-1000000000000,false⟩,
  ⟨10,-1000000000000,false⟩,
  ⟨12,402969519238,false⟩,
  ⟨13,-29061612332,false⟩,
  ⟨14,-373907906906,false⟩,
  ⟨18,-392768972403,true⟩,
  ⟨20,436393404258,false⟩,
  ⟨21,-12274030388,false⟩,
  ⟨22,-352706833433,false⟩,
  ⟨23,13972018781,false⟩,
  ⟨24,-11025564433,false⟩,
  ⟨25,-43746827817,false⟩,
  ⟨26,-283668082367,false⟩,
  ⟨27,10070999292,false⟩,
  ⟨28,277901570897,false⟩,
  ⟨29,-2770314069,false⟩,
  ⟨30,270482756331,false⟩,
  ⟨31,-34489694956,false⟩,
  ⟨32,-11896367914,false⟩,
  ⟨34,-71410576582,false⟩,
  ⟨35,-75574827104,false⟩,
  ⟨36,-84932908096,false⟩,
  ⟨38,-199901678670,false⟩,
  ⟨39,43373032379,false⟩,
  ⟨40,112646310521,false⟩,
  ⟨42,314039073321,false⟩,
  ⟨43,-197966016619,false⟩,
  ⟨44,142561322476,false⟩,
  ⟨47,-9428468082,false⟩,
  ⟨52,90231796079,false⟩,
  ⟨55,-45536749229,false⟩,
  ⟨57,48702063185,false⟩,
  ⟨58,1498136286,false⟩,
  ⟨60,1531798992371,true⟩]
end Erdos708.FloorKernels.Block
end

-- FloorCheck.lean
section
namespace Erdos708.FloorKernels.Block
open Erdos708.Slim
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def den : ℕ := 10000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hb (n : ℕ) := nsum (fun i => S/(i+1)) n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lval (a b : ℕ) : ℤ := (binaryLo a:ℤ) - binaryHi b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hval (a b : ℕ) : ℤ := (binaryHi a:ℤ) - binaryLo b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ends (j : ℕ) (f : ℤ → ℤ) := decide (f j ≤ 0) && decide (f (j+1:ℕ) ≤ 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ep (j : ℕ) :=
  let a := -A Eplus j-1000000
  let b := -B Eplus j
  ends j (fun i => C*i*i+2*a*i+b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def em (j : ℕ) :=
  let a := A Eminus j-12000000000
  let b := B Eminus j
  let z : ℤ := ZEminus[j]?.getD 0
  ends j (fun i => ((den:ℤ)^2)*(2*a*i+b)+4*C*z*(z-i*den))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pp (j : ℕ) :=
  let a := -A Pplus j-1000000
  let b := -B Pplus j
  ends j (fun i => 2*(a+C)*i+b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pm (j : ℕ) :=
  let a := A Pminus j-1000000
  let b := B Pminus j
  ends j (fun i => 2*(a-C)*i+b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fm (j : ℕ) :=
  let a := A Fminus j-1000000
  let b := B Fminus j
  let m : ℤ := hb (j/2)
  let f (i : ℕ) := decide ((S:ℤ)*(2*a*i+b)+C*i*i*(hval i 2-m) ≤ 0)
  f j && f (j+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def fp (j : ℕ) :=
  let a := -A Fplus j-8650000000
  let b := -B Fplus j
  let z := ZFplus[j]?.getD 0
  let m : ℤ := (hb (j/2) : ℤ)+(j/2:ℕ)-lval z den
  decide (j*den≤2*z) && decide (2*z≤(j+1)*den) &&
  ends j (fun i => (S:ℤ)*((den:ℤ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+4*C*z*(i*den-z)*m)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def check6 (j : ℕ) := ep j && em j && pp j && pm j && fm j && fp j
end Erdos708.FloorKernels.Block
end

-- FloorPages.lean
section
namespace Erdos708.FloorKernels.Block
open Erdos708.Slim Erdos708.ProductClock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells2 : span 2 27 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells27 : span 27 52 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells52 : span 52 77 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells77 : span 77 102 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells102 : span 102 127 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells127 : span 127 152 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells152 : span 152 177 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells177 : span 177 202 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells202 : span 202 227 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells227 : span 227 252 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells252 : span 252 277 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells277 : span 277 302 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells302 : span 302 327 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells327 : span 327 352 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells352 : span 352 377 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells377 : span 377 402 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells402 : span 402 427 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells427 : span 427 452 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells452 : span 452 477 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells477 : span 477 502 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells502 : span 502 527 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells527 : span 527 552 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells552 : span 552 577 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cells577 : span 577 601 check6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_all (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 600) : check6 j = true := by
  by_cases h2 : j < 27
  · exact span_elim cells2 (by omega) h2
  by_cases h27 : j < 52
  · exact span_elim cells27 (by omega) h27
  by_cases h52 : j < 77
  · exact span_elim cells52 (by omega) h52
  by_cases h77 : j < 102
  · exact span_elim cells77 (by omega) h77
  by_cases h102 : j < 127
  · exact span_elim cells102 (by omega) h102
  by_cases h127 : j < 152
  · exact span_elim cells127 (by omega) h127
  by_cases h152 : j < 177
  · exact span_elim cells152 (by omega) h152
  by_cases h177 : j < 202
  · exact span_elim cells177 (by omega) h177
  by_cases h202 : j < 227
  · exact span_elim cells202 (by omega) h202
  by_cases h227 : j < 252
  · exact span_elim cells227 (by omega) h227
  by_cases h252 : j < 277
  · exact span_elim cells252 (by omega) h252
  by_cases h277 : j < 302
  · exact span_elim cells277 (by omega) h277
  by_cases h302 : j < 327
  · exact span_elim cells302 (by omega) h302
  by_cases h327 : j < 352
  · exact span_elim cells327 (by omega) h327
  by_cases h352 : j < 377
  · exact span_elim cells352 (by omega) h352
  by_cases h377 : j < 402
  · exact span_elim cells377 (by omega) h377
  by_cases h402 : j < 427
  · exact span_elim cells402 (by omega) h402
  by_cases h427 : j < 452
  · exact span_elim cells427 (by omega) h427
  by_cases h452 : j < 477
  · exact span_elim cells452 (by omega) h452
  by_cases h477 : j < 502
  · exact span_elim cells477 (by omega) h477
  by_cases h502 : j < 527
  · exact span_elim cells502 (by omega) h502
  by_cases h527 : j < 552
  · exact span_elim cells527 (by omega) h527
  by_cases h552 : j < 577
  · exact span_elim cells552 (by omega) h552
  by_cases h577 : j < 601
  · exact span_elim cells577 (by omega) h577
  omega
end Erdos708.FloorKernels.Block
end

-- FloorFront.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
theorem Cpos : 0 < (C:ℝ) := by norm_num [C]
def Front (D : List Row) (f : ℝ → ℝ) (s e : ℤ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ 300 → s*(f t - value D t) ≤ (e:ℝ)/C
theorem front {D : List Row} {f : ℝ → ℝ} {s e : ℤ}
    (hd : good D)
    (h : ∀ (j : ℕ), 2 ≤ j → j ≤ 600 →
      ∀ t : ℝ, 1 ≤ t → (j:ℝ) ≤ 2*t → 2*t < j+1 →
      s*(t*f t) + (((-s*A D j-e:ℤ):ℝ)/C)*t + ((-s*B D j:ℤ):ℝ)/(4*C) ≤ 0) :
    Front D f s e := by
  intro t ht ht'
  let j := ⌊2*t⌋₊
  have h0 : 0 < t := by linarith
  have ha : (j:ℝ) ≤ 2*t := Nat.floor_le (by linarith)
  have hb : 2*t < j+1 := Nat.lt_floor_add_one _
  have hlo : 2 ≤ j := (Nat.le_floor_iff (by linarith : 0 ≤ 2*t)).mpr (by norm_num; linarith)
  have hhi : j ≤ 600 := by exact_mod_cast (show (j:ℝ) ≤ 600 by linarith)
  have hq := h j hlo hhi t ht ha hb
  have hf := frame hd h0 ha hb
  have hc := Cpos
  push_cast at hq
  field_simp at hq
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ)<4*C*t by positivity)).mp
  rw [show 4*(C:ℝ)*t*(e/C)=4*t*e by field_simp]
  linarith only [hq,congrArg (fun z : ℝ => (s:ℝ)*z) hf]
theorem ep_cell {a b : ℤ} {j : ℕ}
    (he : ends j (fun i => C*i*i + 2*a*i + b) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    t^2 + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have e (i : ℕ) (hi : (C:ℤ)*i*i+2*a*i+b ≤ 0) :
      ((i:ℝ)/2)^2 + ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : (C:ℝ)*(i:ℝ)*i+2*a*i+b ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Endpoints.firstPlus (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩
theorem pe_cell {a b s : ℤ} {j : ℕ}
    (he : ends j (fun i => 2*(a+s*C)*i + b) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    s*(t*1) + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have e (i : ℕ) (hi : 2*(a+s*C)*i+b ≤ 0) :
      ((s:ℝ)+(a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : 2*((a:ℝ)+(s:ℝ)*C)*(i:ℝ)+b ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [mul_one,← add_mul]
  exact Endpoints.count (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩
theorem em_cell {a b : ℤ} {z j : ℕ}
    (he : ends j (fun i => ((den:ℤ)^2)*(2*a*i+b)+4*C*z*(z-i*den)) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    -(t^2) + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have hd : (0:ℝ)<den := by norm_num [den]
  have e (i : ℕ) (hi : (den:ℤ)^2*(2*a*i+b)+4*C*z*(z-(i:ℤ)*den) ≤ 0) :
      -2*((z:ℝ)/den)*(i/2)+((z:ℝ)/den)^2+((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : (den:ℝ)^2*(2*a*i+b)+4*C*z*((z:ℝ)-i*den) ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Endpoints.firstMinus (z := (z:ℝ)/den) (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩
theorem six (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 600) :
    ep j = true ∧ em j = true ∧ pp j = true ∧ pm j = true ∧ fm j = true ∧ fp j = true := by
  have h := check_all j hj hu
  simp only [check6,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩
theorem good_of {D : List Row} (h : D.all (fun r => decide (2 ≤ r.denom)) = true) :
    good D := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)
theorem eplus_good : good Eplus := good_of (by decide +kernel)
theorem eminus_good : good Eminus := good_of (by decide +kernel)
theorem pplus_good : good Pplus := good_of (by decide +kernel)
theorem pminus_good : good Pminus := good_of (by decide +kernel)
theorem fplus_good : good Fplus := good_of (by decide +kernel)
theorem fminus_good : good Fminus := good_of (by decide +kernel)
theorem Epos : Front Eplus id 1 1000000 := by
  apply front eplus_good
  intro j hj hu t _ ha hb
  have he := ep_cell (a := -A Eplus j - 1000000) (b := -B Eplus j) (six j hj hu).1 ha hb
  simpa only [Int.cast_one,one_mul,neg_mul,id,sq] using he
theorem Eneg : Front Eminus id (-1) 12000000000 := by
  apply front eminus_good
  intro j hj hu t _ ha hb
  have he := em_cell (a := A Eminus j - 12000000000) (b := B Eminus j)
    (z := ZEminus[j]?.getD 0) (six j hj hu).2.1 ha hb
  simpa only [Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_mul,id,sq] using he
theorem Ppos : Front Pplus (fun _ => 1) 1 1000000 := by
  apply front pplus_good
  intro j hj hu t _ ha hb
  have he := pe_cell (a := -A Pplus j - 1000000) (b := -B Pplus j) (s := 1)
    (by simpa only [pp,one_mul] using (six j hj hu).2.2.1) ha hb
  simpa only [neg_mul,one_mul] using he
theorem Pneg : Front Pminus (fun _ => 1) (-1) 1000000 := by
  apply front pminus_good
  intro j hj hu t _ ha hb
  have he := pe_cell (a := A Pminus j - 1000000) (b := B Pminus j) (s := -1)
    (by simpa only [pm,neg_mul,one_mul,sub_eq_add_neg] using (six j hj hu).2.2.2.1) ha hb
  simpa only [neg_neg,one_mul] using he
end Block
end
end Erdos708.FloorKernels
end

-- FloorHarm.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
open Erdos708.Slim Erdos708.ProductClock
def Hn (n : ℕ) := ∑ i ∈ Icc 1 n, (1:ℝ)/i
theorem hb_bounds (n : ℕ) :
    (hb n:ℝ) ≤ S*Hn n ∧ S*Hn n ≤ (hb n:ℝ)+n := by
  induction n with
  | zero => simp [hb,nsum,Hn]
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hs : Hn (n+1) = Hn n+1/((n:ℝ)+1) := by
      unfold Hn
      rw [he,sum_insert (by simp),Nat.cast_succ,add_comm]
    have hp : (0:ℝ)<n+1 := by positivity
    have ha : (↑(S/(n+1):ℕ):ℝ)*((n:ℝ)+1) ≤ S := by exact_mod_cast Nat.div_mul_le_self S (n+1)
    have hb' : (S:ℝ) ≤ (↑(S/(n+1):ℕ)+1:ℝ)*((n:ℝ)+1) := by
      have hh := Nat.lt_mul_div_succ S (show 0<n+1 by omega)
      rw [Nat.mul_comm] at hh
      exact_mod_cast hh.le
    have hx := (le_div_iff₀ hp).mpr ha
    have hy := (div_le_iff₀ hp).mpr hb'
    rw [hs,show hb (n+1) = hb n + S/(n+1) by rfl,Nat.cast_add,Nat.cast_succ,mul_add,mul_one_div]
    constructor <;> linarith
theorem ln_bounds {g : ℝ → ℝ} (h : LogSeries g) {a b : ℕ}
    (ha : 0<a) (hb' : 0<b) :
    (lval a b:ℝ) ≤ S*g ((a:ℝ)/b) ∧ S*g ((a:ℝ)/b) ≤ hval a b := by
  have h₁ := binary_bounds h ha
  have h₂ := binary_bounds h hb'
  have hu := (div_le_iff₀ Spos).mp h₁.1
  have hv := (div_le_iff₀ Spos).mp h₂.1
  have hm := (le_div_iff₀ Spos).mp h₁.2
  have hn := (le_div_iff₀ Spos).mp h₂.2
  rw [h.div (by exact_mod_cast ha) (by exact_mod_cast hb')]
  unfold lval hval
  push_cast
  constructor <;> linarith
theorem hcell {j : ℕ} {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb' : 2*t < j+1) :
    harmonic t = Hn (j/2) := by
  have he := index (d := 2) (by decide) ha hb'
  norm_num at he
  unfold harmonic rows
  rw [he]; rfl
theorem hsupport {g : ℝ → ℝ} (h : LogLaws g) {j : ℕ} (hj : 2 ≤ j)
    {z : ℝ} (hz : (j:ℝ) ≤ 2*z) : Hn (j/2)-g z ≤ 1 := by
  have hn : 1 ≤ j/2 := by omega
  have hle : (↑(j/2:ℕ):ℝ)*2 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 2
  have hpos : (0:ℝ)<(j/2:ℕ) := by exact_mod_cast hn
  unfold Hn
  linarith only [harmonic_nat g h _ hn,h.mono hpos (show (↑(j/2:ℕ):ℝ) ≤ z by linarith)]
set_option maxHeartbeats 800000 in
theorem fm_end {g : ℝ → ℝ} (h : LogSeries g) {i n : ℕ} (hi : 0 < i)
    {a b : ℤ} (he : (S:ℤ)*(2*a*i+b)+C*i*i*(hval i 2-(hb n:ℤ)) ≤ 0) :
    -qH g (Hn n) (i/2) + ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
  have hs := Spos
  have hc := Cpos
  have hy := (ln_bounds h hi (show 0<2 by decide)).2
  norm_num at hy
  have ht : S*(g (i/2)-Hn n) ≤ (hval i 2:ℝ)-hb n := by
    linarith [ (hb_bounds n).1 ]
  have hv : (S:ℝ)*(2*a*i+b)+C*i*i*((hval i 2:ℝ)-(hb n:ℝ)) ≤ 0 := by exact_mod_cast he
  have hl := mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤C*i*i by positivity)
  unfold qH
  have kk : (S:ℝ)* (2*(a:ℝ)*i+b+C*i*i*(g (i/2)-Hn n)) ≤ 0 := by linarith only [hv,hl]
  have hk := nonpos_of_mul_nonpos_right kk hs
  field_simp
  linarith only [hk]
theorem Fneg {g : ℝ → ℝ} (h : LogSeries g) (hl : LogLaws g) :
    Front Fminus (second g) (-1) 1000000 := by
  apply front fminus_good
  intro j hj hu t _ ha hb'
  have hx := (six j hj hu).2.2.2.2.1
  simp only [fm,Bool.and_eq_true,decide_eq_true_eq] at hx
  have he := Endpoints.secondMinus (A := ((A Fminus j-1000000:ℤ):ℝ)/C)
    (B := (B Fminus j:ℝ)/(4*C)) (a := j/2) (b := ((j+1:ℕ):ℝ)/2)
    hl (t := t) (by linarith) (by push_cast;linarith)
    (by have : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
        positivity) (hsupport hl hj ha)
    ⟨fm_end h (by omega : 0<j) hx.1, fm_end h (by omega : 0<j+1) hx.2⟩
  simpa only [second,hcell ha hb',qH,Int.cast_neg,Int.cast_one,neg_neg,neg_mul,one_mul,sq,mul_assoc] using he
set_option maxHeartbeats 1600000 in
theorem fp_end {g : ℝ → ℝ} (h : LogSeries g) {i n z : ℕ} (hz : 0 < z)
    (hi : z ≤ i*den)
    {a b : ℤ} (he : (S:ℤ)*((den:ℤ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+
      4*C*z*((i:ℤ)*den-z)*((hb n : ℤ)+n-lval z den) ≤ 0) :
    qSlope g (Hn n) (z/den)*(i/2)+ qBias g (Hn n) (z/den) +
      ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
  have hs := Spos
  have hc := Cpos
  have hd : (0:ℝ)<den := by norm_num [den]
  have hy := (ln_bounds h hz (show 0<den by decide)).1
  have ht : S*(Hn n-g (z/den)) ≤ (hb n:ℝ)+n-(lval z den:ℝ) := by
    linarith [ (hb_bounds n).2 ]
  have hv : (S:ℝ)*((den:ℝ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+
      4*C*z*((i:ℝ)*den-z)*((hb n:ℝ)+n-lval z den) ≤ 0 := by exact_mod_cast he
  have hz' : (z:ℝ) ≤ i*den := by exact_mod_cast hi
  have hl := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by positivity : (0:ℝ) ≤ 4*C*z) (sub_nonneg.mpr hz'))
  have kk : (S:ℝ)* ((den:ℝ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den+
      4*C*z*((i:ℝ)*den-z)*(Hn n-g (z/den))) ≤ 0 := by linarith only [hv,hl]
  have hk := nonpos_of_mul_nonpos_right kk hs
  unfold qSlope qBias
  field_simp
  linarith only [hk]
set_option maxHeartbeats 1000000 in
theorem Fpos {g : ℝ → ℝ} (h : LogSeries g) (hl : LogLaws g) :
    Front Fplus (second g) 1 8650000000 := by
  apply front fplus_good
  intro j hj hu t ht ha hb'
  have hx := (six j hj hu).2.2.2.2.2
  simp only [fp,ends,Bool.and_eq_true,decide_eq_true_eq] at hx
  let z := ZFplus[j]?.getD 0
  have hz : j*den ≤ 2*z := hx.1.1
  have hy : 2*z ≤ (j+1)*den := hx.1.2
  have hz' : (j:ℝ) * den ≤ 2*z := by exact_mod_cast hz
  have hp : 0<z := by unfold den at hz; omega
  have hd : (0:ℝ)<den := by norm_num [den]
  have h₁ : z ≤ j*den := by unfold den at *; omega
  have h₂ : z ≤ (j+1)*den := by omega
  have he := Endpoints.secondPlus (A := ((-A Fplus j-8650000000:ℤ):ℝ)/C)
    (B := ((-B Fplus j:ℤ):ℝ)/(4*C)) (a := j/2) (b := ((j+1:ℕ):ℝ)/2)
    hl (t := t) (z := (z:ℝ)/den) (by linarith) (by push_cast;linarith)
    (by linarith) (by positivity) (hsupport hl hj (by rw [← mul_div_assoc]; exact (le_div_iff₀ hd).mpr hz'))
    ⟨fp_end h hp h₁ hx.2.1, fp_end h hp h₂ hx.2.2⟩
  simpa only [second,hcell ha hb',qH,Int.cast_neg,Int.cast_one,neg_neg,neg_mul,one_mul,sq,mul_assoc] using he
end Block
end
end Erdos708.FloorKernels
end

-- FloorAtom.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
def atomTail (s : ℤ) (r : Row) :=
  if r.triangle then (s:ℝ)*wt r/2+max 0 (-(s:ℝ)*wt r)*k r/2400
  else max 0 ((s:ℝ)*wt r)
def tail (D : List Row) (s : ℤ) := (D.map (atomTail s)).sum
def TailBound : Prop :=
  ∀ {D : List Row}, good D → ∀ {s : ℤ}, |(s:ℝ)| ≤ 1 →
  ∀ {r R : ℝ} {f : ℝ → ℝ}, (∀ t : ℝ, 300 < t → (s:ℝ)*(f t-r*t) ≤ R) →
    |r-sl D| ≤ 1/4000000 →
    ∀ t : ℝ, 300 < t → (s:ℝ)*(f t-(value D t+(r-sl D)*floorK 1 t)) ≤ R+1/4000000+tail D s
end Block
end
end Erdos708.FloorKernels
end

-- FloorWitness.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
open Erdos708.Slim Erdos708.ProductClock
set_option maxHeartbeats 800000 in
theorem to_signed {g f : ℝ → ℝ} (h : LogLaws g) (ht : TailBound)
    {D : List Row} (hd : good D) {s e : ℤ} (hs : |(s:ℝ)| ≤ 1)
    (he : (0:ℝ) ≤ e) (hf : Front D f s e)
    {r R b : ℝ} (hr : ∀ t, 300 < t → (s:ℝ)*(f t-r*t) ≤ R)
    (hx : |r-sl D| ≤ 1/4000000)
    (hp : 0 ≤ R+1/4000000+tail D s)
    (hb : (s:ℝ)*off D g + 1/4000000 + (norm D + 1/4000000)*(14/250000) +
      1.4*((e:ℝ)/C+300*(1/4000000)+(R+1/4000000+tail D s)/300) ≤ b) :
    SignedCert g f (s:ℝ) r b := by
  obtain ⟨P,hv,hl,ho,hn⟩ := lift hd
  obtain ⟨Q,hq,hL,hO,hN⟩ := P.adjoin 1 (r-sl D) le_rfl false
  have hc := Cpos
  have hvq (t : ℝ) : Q.eval t = value D t+(r-sl D)*floorK 1 t := by
    rw [hq,hv,add_comm]; rfl
  have hy : |-(s:ℝ)*(r-sl D)| ≤ 1/4000000 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul hs hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨Q,(e:ℝ)/C+300*(1/4000000),R+1/4000000+tail D s,by positivity,hp,?_,⟨?_,?_⟩,?_⟩
  · simp [hL,hl,slope]
  · intro t ha hb'
    simp only [hvq]
    have hfl : 0 ≤ floorK 1 t := Nat.cast_nonneg _
    have hfu : floorK 1 t ≤ 300 := by
      simp only [floorK,div_one]
      exact (Nat.floor_le (by linarith : 0 ≤ t)).trans hb'
    linarith only [hf t ha hb',mul_le_mul (abs_le.mp hy).2 hfu hfl (by norm_num : (0:ℝ) ≤ 1/4000000)]
  · intro t ha
    simp only [hvq]
    exact ht hd hs hr hx t ha
  rw [hO,hN,ho,hn]
  simp only [bias,Bool.false_eq_true,↓reduceIte,h.one,neg_zero,div_one]
  linarith only [hb,hx,(abs_le.mp hy).2]
theorem div_bounds (a b : ℤ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have h : (0:ℝ)<b := by exact_mod_cast hb
  have hi := Int.mul_ediv_add_emod a b
  have hl := Int.emod_nonneg a hb.ne'
  have hu := Int.emod_lt_of_pos a hb
  constructor
  · apply (le_div_iff₀ h).mpr
    exact_mod_cast (show a/b*b ≤ a by rw [mul_comm];omega)
  apply (div_le_iff₀ h).mpr
  exact_mod_cast (show a ≤ (a/b+1)*b by rw [add_mul,one_mul,mul_comm];omega)
def slInt (r : Row) : ℤ := (if r.triangle then r.weight else 2*r.weight)/r.denom
def tlInt (s : ℤ) (r : Row) : ℤ :=
  if r.triangle then (s*r.weight*2400 + max 0 (-s*r.weight)*r.denom)/4800
  else max 0 (s*r.weight)
def ofInt (s : ℤ) (r : Row) : ℤ :=
  let z := -s*r.weight
  let m := if 0 ≤ z then hval r.denom 2 else lval r.denom 2
  z*(2*m+(if r.triangle then 3 else 2)*S)/((if r.triangle then 2 else 1)*r.denom*(S:ℤ))
theorem sl_bounds {r : Row} (h : 2 ≤ r.denom) :
    (slInt r:ℝ) ≤ C*(wt r*slope r.triangle (k r)) ∧
    C*(wt r*slope r.triangle (k r)) ≤ (slInt r:ℝ)+1 := by
  have hc := Cpos
  have hd : (0:ℝ)<r.denom := by exact_mod_cast (by omega : 0<r.denom)
  have hl := div_bounds (if r.triangle then r.weight else 2*r.weight) r.denom (by omega)
  have he : (C:ℝ)*(wt r*slope r.triangle (k r)) =
      (↑(if r.triangle then r.weight else 2*r.weight):ℝ)/r.denom := by
    unfold wt slope k
    split <;> push_cast <;> field_simp
  rw [he]
  exact hl
theorem tl_bounds (r : Row) (s : ℤ) :
    (tlInt s r:ℝ) ≤ C*atomTail s r ∧ C*atomTail s r ≤ (tlInt s r:ℝ)+1 := by
  have hc := Cpos
  have eq (a : ℤ) : (C:ℝ)*max 0 ((a:ℝ)*wt r) = (↑(max 0 (a*r.weight)):ℝ) := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
    push_cast
    unfold wt
    congr 1
    field_simp
  unfold tlInt atomTail
  split
  · have he : (C:ℝ)*((s:ℝ)*wt r/2+max 0 (-(s:ℝ)*wt r)*k r/2400) =
        (↑(s*r.weight*2400 + max 0 (-s*r.weight)*r.denom):ℝ)/↑(4800:ℤ) := by
      have hq := eq (-s)
      rw [Int.cast_neg] at hq
      have hr : (C:ℝ)*wt r = r.weight := by unfold wt; field_simp
      simp only [Int.cast_add,Int.cast_mul,← hq]
      unfold k
      norm_num
      linarith only [congrArg (fun x : ℝ => (s:ℝ)*x) hr]
    rw [he]
    exact div_bounds _ _ (by decide)
  rw [eq]
  exact ⟨le_rfl,by linarith⟩
set_option maxHeartbeats 1000000 in
theorem of_bound {g : ℝ → ℝ} (h : LogSeries g) (s : ℤ) {r : Row} (hr : 2 ≤ r.denom) :
    (C:ℝ)*((s:ℝ)*(wt r*bias g r.triangle (k r))) ≤ (ofInt s r:ℝ)+1 := by
  let z := -s*r.weight
  let m := if 0 ≤ z then hval r.denom 2 else lval r.denom 2
  have hdn : 0 < r.denom := by omega
  have hl := ln_bounds h hdn (show 0<2 by decide)
  norm_num at hl
  have he : (z:ℝ)*(S*g (k r)) ≤ (z:ℝ)*m := by
    unfold m k
    split
    next hz => exact mul_le_mul_of_nonneg_left hl.2 (by exact_mod_cast hz)
    next hz => exact mul_le_mul_of_nonpos_left hl.1 (by exact_mod_cast le_of_not_ge hz)
  have hc := Cpos
  have hs := Spos
  have hd : (0:ℝ)<r.denom := by exact_mod_cast hdn
  have hb (u v : ℤ) (hu : 0<u) :
      (z:ℝ)*(2*g (k r)+v)/((u:ℝ)*r.denom) ≤
        (↑(z*(2*m+v*S)/(u*r.denom*(S:ℤ))):ℝ)+1 := by
    have hi := (div_bounds (z*(2*m+v*S)) (u*r.denom*(S:ℤ)) (by unfold S; positivity)).2
    apply le_trans _ hi
    push_cast
    have hp : (0:ℝ)<u := by exact_mod_cast hu
    field_simp
    linarith only [he]
  unfold ofInt
  change _ ≤ (↑(z*(2*m+(if r.triangle then 3 else 2)*S)/((if r.triangle then 2 else 1)*r.denom*(S:ℤ))):ℝ)+1
  unfold bias
  split
  · apply le_trans _ (hb 2 3 (by decide))
    unfold z wt k
    push_cast
    field_simp
    linarith
  apply le_trans _ (hb 1 2 (by decide))
  unfold z wt k
  push_cast
  field_simp
  linarith
def massInt (r : Row) : ℤ := |r.weight|
def total (code : Row → ℤ) (D : List Row) : ℤ := (D.map code).sum
theorem mass_eq (r : Row) : (C:ℝ)*|wt r| = (massInt r:ℝ) := by
  have hc := Cpos
  unfold wt massInt
  rw [abs_div,abs_of_pos hc,Int.cast_abs]
  field_simp
set_option maxHeartbeats 1000000 in
theorem total_bounds {g : ℝ → ℝ} (h : LogSeries g) (s : ℤ) {D : List Row} (hd : good D) :
    (total slInt D:ℝ) ≤ C*sl D ∧ C*sl D ≤ (total slInt D:ℝ)+D.length ∧
    (total (tlInt s) D:ℝ) ≤ C*tail D s ∧ C*tail D s ≤ (total (tlInt s) D:ℝ)+D.length ∧
    (C:ℝ)*((s:ℝ)*off D g) ≤ (total (ofInt s) D:ℝ)+D.length ∧
    (C:ℝ)*norm D = (total massInt D:ℝ) := by
  induction D with
  | nil => simp [total,sl,tail,off,norm]
  | cons r D ih =>
    have hr := hd r (by simp)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih (fun x hx => hd x (by simp [hx]))
    obtain ⟨ha,hb⟩ := sl_bounds hr
    obtain ⟨hc,hd'⟩ := tl_bounds r s
    have he := of_bound h s hr
    have hf := mass_eq r
    simp only [sl,total,tail,off,norm,List.map_cons,List.sum_cons,List.length_cons,
      Int.cast_add,Nat.cast_add,Nat.cast_one] at *
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linarith only [h₁,ha]
    · linarith only [h₂,hb]
    · linarith only [h₃,hc]
    · linarith only [h₄,hd']
    · linarith only [h₅,he]
    · linarith only [h₆,hf]
def scalarGate (D : List Row) (s l t o m : ℤ) :=
  decide (l-1000 ≤ total slInt D ∧ total slInt D+D.length ≤ l+1000 ∧
    t-10000000 ≤ total (tlInt s) D ∧ total (tlInt s) D+D.length ≤ t+10000000 ∧
    total (ofInt s) D+D.length ≤ o+10000000 ∧ total massInt D ≤ m)
theorem scalar_bounds {g : ℝ → ℝ} (h : LogSeries g) {D : List Row} (hd : good D)
    {s l t o m : ℤ} (hcheck : scalarGate D s l t o m = true) :
    (l:ℝ)-1000 ≤ C*sl D ∧ C*sl D ≤ (l:ℝ)+1000 ∧
    (t:ℝ)-10000000 ≤ C*tail D s ∧ C*tail D s ≤ (t:ℝ)+10000000 ∧
    (C:ℝ)*((s:ℝ)*off D g) ≤ (o:ℝ)+10000000 ∧ (C:ℝ)*norm D ≤ m := by
  obtain ⟨a,b,c,d,e,f⟩ := total_bounds h s hd
  unfold scalarGate at hcheck
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hcheck
  refine ⟨le_trans ?_ a,b.trans ?_,le_trans ?_ c,d.trans ?_,e.trans ?_,f.le.trans ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₅
  · exact_mod_cast h₆
end Block
end
end Erdos708.FloorKernels
end

-- FloorPrices.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
namespace Block
open Erdos708.Slim
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Eplus_gate : scalarGate Eplus (1) 1000000000000 4686933253663 (-494321948147) 18337689898068 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Eminus_gate : scalarGate Eminus (-1) 1000000000000 2690690868253 (651825457100) 12500987826660 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Fplus_gate : scalarGate Fplus (1) 577215664900 631742245028 (-250181249724) 4195342745647 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Fminus_gate : scalarGate Fminus (-1) 577215664900 581908346524 (284142834114) 6254920723184 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Pplus_gate : scalarGate Pplus (1) 0 3566690485038 (1058338570310) 13232473160885 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem Pminus_gate : scalarGate Pminus (-1) 0 4289930936417 (-932322747028) 9929708426815 = true := by decide +kernel
end Block
end
end Erdos708.FloorKernels
end

-- SlimCorrection.lean
section
namespace Erdos708.Slim
set_option maxHeartbeats 1600000 in
private theorem correction_aux {z w : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/3)
    (hl : 2*z ≤ w) (hh : w ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    z^3/(1-z^2)^2 ≤ 2*z/(1-z^2)-w ∧
    2*z/(1-z^2)-w ≤ 2*z^3/(1-z^2)^2 := by
  have h₂ := pow_le_pow_left₀ hz hu 2
  have h₃ : 8/9 ≤ 1-z^2 := by linarith only [h₂]
  have hd : 0 < 1-z^2 := by linarith only [h₃]
  have hn := pow_nonneg hz 3
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/9) h₃ 2
  constructor
  · calc
      _ ≤ 4*z^3/3 := by
        apply (div_le_iff₀ (pow_pos hd 2)).mpr
        linarith only [hn,mul_le_mul_of_nonneg_left hc hn]
      _ = 2*z/(1-z^2) - (2*z+2*z^3/3+2*z^5/(1-z^2)) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hh _
  · calc
      _ ≤ 2*z/(1-z^2)-2*z := sub_le_sub_left hl _
      _ = 2*z^3/(1-z^2) := by field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by linarith only [hn]) (pow_pos hd 2)
        rw [pow_two]
        exact mul_le_of_le_one_right hd.le (sub_le_self _ (sq_nonneg _))
set_option maxHeartbeats 1600000 in
theorem correction_step {x w : ℝ} (hx : 1 ≤ x)
    (hl : 2*(1/(2*x+1)) ≤ w)
    (hh : w ≤ 2*(1/(2*x+1))+2*(1/(2*x+1))^3/3+
      2*(1/(2*x+1))^5/(1-(1/(2*x+1))^2)) :
    1/(16*x^2)-1/(16*(x+1)^2) ≤ 1/(x+1)+1/(2*x)-1/(2*(x+1))-w ∧
    1/(x+1)+1/(2*x)-1/(2*(x+1))-w ≤ 1/(8*x^2)-1/(8*(x+1)^2) := by
  have hx' : 0 < x := by linarith only [hx]
  have hd : 0 < 2*x+1 := by linarith only [hx]
  have hz : (0:ℝ) ≤ 1/(2*x+1) := by positivity
  have hu : (1:ℝ)/(2*x+1) ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith only [hx])
  have h := correction_aux hz hu hl hh
  have he : 1-(1/(2*x+1))^2 = 4*x*(x+1)/(2*x+1)^2 := by field_simp; ring
  rw [he] at h
  have h₁ : 1/(x+1)+1/(2*x)-1/(2*(x+1)) = 2*(1/(2*x+1))/(4*x*(x+1)/(2*x+1)^2) :=
    by field_simp; ring
  have h₂ : 1/(16*x^2)-1/(16*(x+1)^2) = (1/(2*x+1))^3/(4*x*(x+1)/(2*x+1)^2)^2 :=
    by field_simp; ring
  have h₃ : 1/(8*x^2)-1/(8*(x+1)^2) = 2*(1/(2*x+1))^3/(4*x*(x+1)/(2*x+1)^2)^2 :=
    by field_simp; ring
  rw [h₁,h₂,h₃]
  exact h
end Erdos708.Slim
end

-- HarmonicFloor.lean
section
namespace Erdos708.Slim
set_option maxHeartbeats 1400000 in
private theorem squeeze (k : ℕ) (hk : 1 ≤ k) (a b : ℝ) (h : ∀ n : ℕ, k ≤ n → a ≤ b + 1/(n:ℝ)) :
    a ≤ b := by
  by_contra! hlt
  have hd : 0 < a-b := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a-b))
  let n := max k m
  have hn : k ≤ n := le_max_left _ _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right k m)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc := (div_lt_iff₀ hd).mp (hm.trans_le hm')
  rw [mul_comm] at hc
  have hi := (div_lt_iff₀ hn').mpr hc
  linarith only [hi,h n hn]
set_option maxHeartbeats 1400000 in
theorem bracket_all (k : ℕ) (hk : 1 ≤ k) {L : ℝ → ℝ} {H : ℕ → ℝ} {γ : ℝ}
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : ∀ n : ℕ, k ≤ n → γ ≤ H n - L n ∧ H n - L n ≤ γ+1/(n:ℝ))
    (hlog : ∀ x : ℝ, 1 ≤ x →
      let z := 1/(2*x+1)
      2*z ≤ L (x+1)-L x ∧ L (x+1)-L x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    H k - L k - 1/(2*k:ℝ) + 1/(16*(k:ℝ)^2) ≤ γ ∧
      γ ≤ H k - L k - 1/(2*k:ℝ) + 1/(8*(k:ℝ)^2) := by
  let q (c : ℝ) (n : ℕ) := H n - L n - 1/(2*(n:ℝ)) + 1/(c*(n:ℝ)^2)
  have hm : ∀ n : ℕ, k ≤ n →
      q 16 k ≤ q 16 n ∧ q 8 n ≤ q 8 k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have he := correction_step hn' (hlog _ hn').1 (hlog _ hn').2
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.1]
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.2]
  suffices hq : q 16 k ≤ γ ∧ γ ≤ q 8 k by
    unfold q at hq
    exact hq
  constructor
  · apply squeeze k hk
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(16*(n:ℝ)^2) ≤ 1/(2*(n:ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hn']
    apply (hm n hn).1.trans
    unfold q
    linarith only [(hc n hn).2,hh]
  · apply squeeze k hk
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(2*(n:ℝ)) ≤ 1/(n:ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hn']
    have hp : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
    apply le_trans _ (add_le_add_left (hm n hn).2 (1/(n:ℝ)))
    unfold q
    linarith only [(hc n hn).1,hh,hp]
end Erdos708.Slim
namespace Erdos708.FloorKernels
open Finset
set_option maxHeartbeats 1400000 in
theorem harmonic_cast (x : ℝ) :
    harmonic x = (windowHarmonic ⌊x⌋₊ : ℝ) := by
  unfold harmonic rows
  generalize ⌊x⌋₊ = n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih, windowHarmonic, harmonic_succ]
    push_cast
    ring
set_option maxHeartbeats 1400000 in
theorem floor_transfer {x γ H : ℝ} (hx : 300 < x)
    (h : H - Real.log ⌊x⌋₊ - 1/(2*(⌊x⌋₊:ℝ)) + 1/(16*(⌊x⌋₊:ℝ)^2) ≤ γ ∧
      γ ≤ H - Real.log ⌊x⌋₊ - 1/(2*(⌊x⌋₊:ℝ)) + 1/(8*(⌊x⌋₊:ℝ)^2)) :
    |x*(H-Real.log x-γ)| ≤ 58/100 := by
  have hx' : 0 < x := by linarith
  set n := (⌊x⌋₊ : ℝ)
  have hn : n ≤ x := Nat.floor_le hx'.le
  have hu : x < n+1 := Nat.lt_floor_add_one _
  have hp : 299 < n := by linarith
  have hn' : 0 < n := by linarith
  have hl := Real.log_le_log hn' hn
  have hd := Real.log_le_sub_one_of_pos (div_pos hx' hn')
  rw [Real.log_div hx'.ne' hn'.ne'] at hd
  have hu' : x/n - 1 ≤ 1/n := by field_simp; linarith
  have h1 : 1/(2*n) + 1/(8*n^2) ≤ 51/(100*n) := by field_simp; linarith
  have h2 : 0 ≤ 1/(16*n^2) := by positivity
  have h3 : 1/(2*n) + 1/(2*n) = 1/n := by ring
  have h4 : 0 ≤ 1/(8*n^2) := by positivity
  have hw : |H-Real.log x-γ| ≤ 51/(100*n) :=
    abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [abs_mul,abs_of_pos hx']
  apply (mul_le_mul_of_nonneg_left hw hx'.le).trans
  field_simp
  linarith
end Erdos708.FloorKernels
end

-- HarmonicActual.lean
section
namespace Erdos708.FloorKernels
open Finset
noncomputable section
open Real
theorem harmonic_remainder {x : ℝ} (hx : 300 < x) :
    |x*(harmonic x - Real.log x - Real.eulerMascheroniConstant)| ≤ 58/100 := by
  have hk : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  rw [harmonic_cast]
  apply floor_transfer hx
  apply Slim.bracket_all ⌊x⌋₊ hk (H:=fun n ↦ (windowHarmonic n:ℝ))
    (L:=Real.log) _ _ Slim.actual_local
  · intro n
    rw [windowHarmonic, harmonic_succ]
    push_cast
    ring
  intro n hn
  have hp : 0 < n := hk.trans hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hp
  have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq',ite_eq_right hp.ne'] at h1
  refine ⟨h1.le,?_⟩
  have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold eulerMascheroniSeq at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hpos.ne',
    show ((n:ℝ)+1)/n-1=1/(n:ℝ) by field_simp;ring] at h3
  linarith only [h2,h3]
end
end Erdos708.FloorKernels
end

-- SlimKappa.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
private theorem brackets :
    (0 < kl ∧ kl ≤ S ∧ S ≤ 2*kl) ∧ (0 < kh ∧ kh ≤ S ∧ S ≤ 2*kh) ∧
    16000000 * (lowLog S kh + 10000 + hiLog 1000) + 8000*S ≤
      16000000*harm + S ∧
    8000000*(harm + 1000) + S ≤
      8000000*(lowLog S kl + loLog 1000) + 4000*S := by decide +kernel
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
private theorem harmonic_grid {H : ℕ → ℝ} (h₀ : H 0 = 0)
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ)) (n : ℕ) :
    let a := nsum (fun i => S/(i+1)) n
    (a:ℝ) ≤ S*H n ∧ S*H n ≤ a + (n:ℝ) := by
  dsimp only
  induction n with
  | zero => simp [nsum,h₀]
  | succ n ih =>
    have hl := round_down S (n+1) (Nat.succ_pos n)
    have h₁ := Nat.mod_add_div S (n+1)
    rw [Nat.mul_comm (n+1)] at h₁
    have h₂ : S % (n+1) < n+1 := Nat.mod_lt S (Nat.succ_pos n)
    have hr : S ≤ (S/(n+1)+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hu : (S:ℝ)/((n+1:ℕ):ℝ) ≤ ((S/(n+1):ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast Nat.succ_pos n : (0:ℝ) < (↑(n+1:ℕ):ℝ))).mpr
      exact_mod_cast hr
    rw [nsum,hs,Nat.cast_add,Nat.cast_succ,mul_add,← mul_div_assoc,mul_one]
    rw [Nat.cast_succ] at hl hu
    exact ⟨by linarith only [ih.1,hl],by linarith only [ih.2,hu]⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
theorem kappa_of_correction {L : ℝ → ℝ} (hL : LogSeries L) (hmono : StrictMonoOn L {x | 0 < x})
    {κ γ : ℝ} (hκ : 0 < κ) (he : L κ = -γ)
    {H : ℕ → ℝ} (h₀ : H 0 = 0) (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : H 1000 - L 1000 - 1/2000 + 1/16000000 ≤ γ ∧
      γ ≤ H 1000 - L 1000 - 1/2000 + 1/8000000) :
    (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh := by
  obtain ⟨⟨hl,hl',hl''⟩,⟨hu,hu',hu''⟩,hb,ha⟩ := brackets
  have h₁ := (lowLog_bounds hL hl hl' hl'').1
  have h₂ := (lowLog_bounds hL hu hu' hu'').2
  have h₃ := log_bounds hL (show 1 ≤ 1000 by decide) le_rfl
  have h₄ : (harm:ℝ) ≤ S*H 1000 ∧ S*H 1000 ≤ harm + (↑(1000:ℕ):ℝ) :=
    harmonic_grid h₀ hs 1000
  have hal : (8000000:ℝ)*(harm+1000) + S ≤ 8000000*(↑(lowLog S kl)+↑(loLog 1000)) + 4000*S :=
    by exact_mod_cast ha
  have hbu : (16000000:ℝ)*(↑(lowLog S kh)+10000+↑(hiLog 1000)) + 8000*S ≤
      16000000*harm + S := by exact_mod_cast hb
  have hlκ : (0:ℝ) < kl := by exact_mod_cast hl
  have huκ : (0:ℝ) < kh := by exact_mod_cast hu
  have hp := mul_pos Spos hκ
  have heq : L ((S:ℝ)*κ) = L S - γ := by
    have h := hL.div hp Spos
    rw [mul_div_cancel_left₀ _ Spos.ne',he] at h
    linarith only [h]
  have h5 := (div_le_iff₀ Spos).mp h₃.1
  have h6 := (le_div_iff₀ Spos).mp h₃.2
  rw [Nat.cast_ofNat] at h5 h6
  rw [Nat.cast_ofNat] at h₄
  constructor
  · by_contra! hn
    have hh : L (S * κ) < L kl := hmono hp hlκ hn
    rw [heq] at hh
    linarith only [mul_lt_mul_of_pos_left hh Spos,h₁,h₄.2,h5,hal,mul_le_mul_of_nonneg_left hc.2 Spos.le]
  · by_contra! hn
    have hh : L kh < L (S * κ) := hmono huκ hp hn
    rw [heq] at hh
    linarith only [mul_lt_mul_of_pos_left hh Spos,h₂,h₄.1,h6,hbu,mul_le_mul_of_nonneg_left hc.1 Spos.le]
end Erdos708.Slim
end
