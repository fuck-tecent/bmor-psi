import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh

namespace PrimePowerAP.CertificateNumbers

abbrev xed1ada0a573e : Nat := 0xbef210bef194bef0a0beed52beed46beed30beeb11beeab9beea1dbee6a6bee5e1bee50dbee338bee244bee23fbee0bfbee04abee02fbedfcdbedf6bbedf0cbedc2fbedb13beda68bed9acbed6acbed635bed3c3bed339bed1d3bed121becfb2becc3bbecc3bbec7d9bec7d4bec6c5bec6b2bec512bec4a1bebe8fbebccbbebb4dbebb18bebab6beb6e4beb6b6beb433beb22cbeb138beb0bcbeadb0bead4cbeac5abeaa39beaa2abea90cbea6c2bea5d7bea2a7bea260bea0c7bea0c5be9fe9be9fcebe9f28be9dfebe9dd9be9c79be9a84be9a3bbe97f7be9756be96cdbe9613be95d4be93dfbe92f0be91efbe913dbe8f7dbe8dfdbe8b6cbe87f5be86e1be85aabe84f8be8393be826cbe805ebe7b4ebe7ad2be7ac5be7885be7707be7700be76d2be74cbbe744fbe7154be6e4bbe6dccbe6cf2be6c76be6bf9be6a55be6a04be66debe65f3be6451be6422be5feabe5f44be5e71be5e1abe5dcebe5cf3be5c7fbe5a57be5967be55f5be55f0be52bdbe5287be518ebe5159be4f99be49b7be4779be4502be44d2be43afbe407abe3be6be3b6abe3a76be371cbe3706be34e7be3170be307cbe2d0ebe2c15be2a95be2a20be2a05be2941be260fbe24e9be243ebe2082be200bbe1d0fbe1988be1611be11afbe11aabe0ee8be0e77be0865be0795be06a1be04eebe048cbe008cbdfe09bdfc02bdfa92bdf722bdf630bdf40fbdf098bdf098bded2abdec7dbdec36bdec31bdea3cbde9bfbde8febde7afbde64fbde45abde0a3bddfaabdddb5bddbc5bddb13bdd7d3bdd542bdd1cbbdd0b7bdcf80bdcecebdcd69bdca34bdc6bdbdc524bdc4a8bdc25bbdc0d6bdc0a8bdbe25bdbb2abdbaaebdb7a2bdb64cbdb42bbdb3dabdb0b4bdafc9bdae27bdac52bda9c0bda91abda7f0bda6c9bda42dbda33dbd9fc6bd9ce2bd9c5dbd9b64bd9b2fbd996fbd938dbd914fbd90d3bd8d85bd8a50bd8540bd8277bd80f2bd80dcbd7ebdbd7b46bd7a52bd76e4bd7668bd75ebbd73f6bd7317bd6fe5bd6e14bd6a58bd69e1bd680cbd66e5bd5fe7bd5b80bd5b4bbd58bebd516bbd4ec4bd4e62bd4a6cbd45d8bd4468bd40f8bd3de5bd3a6ebd3700bd360cbd3607bd3412bd3395bd32d4bd2e30bd278bbd259bbd24e9bd1ba1bd1a8dbd1187bd1093bd0e7ebd0aacbd0a7ebd07fbbd0500bd0484bd0178bd0022bcfe01bcfa8abcfa8abcf99fbcf628bcf623bcf396bcf2f0bcf1c6bcee03bce99cbce6b8bce505bce345bcdaa9bcd75bbcd426bcd0afbccf16bccc4dbccac8bcc893bcc51cbcc0babcc03ebcbfc1bcbdccbcb9bbbcb7eabcb644bcb1e2bcb0bbbca9bdbca6d4bca556bca521bc9b41bc9ac5bc989abc9442bc8faebc8e3ebc8c69bc8acebc8444bc80d6bc7fddbc7de8bc7806bc71febc6577bc5b5dbc5a69bc5854bc545ebc5454bc51d1bc4e5abc49f8bc47d7bc4460bc4460bc3ffebc3ff9bc3cc6bc3372bc2edbbc247fbc2131bc1dfcbc1b79bc1a85bc18ecbc1623bc149ebc0ef2bc0a14bc07a2bc0391bc001abbfbb8bbfa91bbf0aabbef2cbbeef7bbe517bbe49bbbde18bbdaa1bbd63fbbd4a4bbce1abbcaacbbc9b3bbc7bebbc1dcbbbbd4bbb0c6bba533bba4b7bba22abb9e34bb9830bb965bbb91adbb8e36bb89d4bb89cfbb869cbb78b1bb6e55bb654fbb645bbb5e74bb58c8bb53eabb4d67bb49f0bb458ebb3a80bb38cdbb2e71bb27eebb2477bb2015bb1482bb1389bb1194bb0bb2bb05aabafa9cbaef09baee8dbae80abae493bae206bae031bad80cbad3a5babab8baaf25baae31baa04dba9dc0ba93c6ba82a3ba7847ba71c4ba6e4dba69ebba5b6aba4f80ba4472ba38dfba3863ba31e0ba2e69ba2a07ba21e2ba1d7bba048eb9f8fbb9ea23b9dd9cb9cc79b9c4aab9c21db9b823b99956b98e48b98239b97bb6b9783fb973ddb96751b94e64b942d1b933f9b90e80b901f9b8ce9cb8cc0fb8c58cb8c215b8bdb3b8983ab88ca7b87dcfb85856b81872b815e5b80bebb7e210b7c7a5b7a22cb76248b755c1b7117bb6ec02b6ac1eb635d8b5f5f4b53fcab489a0

end PrimePowerAP.CertificateNumbers

namespace PrimePowerAP.Seventh
open Finset AtomTuples BinTransfer

abbrev B : ℕ := 1000000000
abbrev o : ℕ := 1971952
abbrev j₀ : ℕ := 14486612
noncomputable abbrev b (n : ℕ) := logBin 524288 n
def small : Finset ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157].toFinset
def bin : ℕ → ℕ
  | 43 => 1971952
  | 47 => 2018586
  | 53 => 2081576
  | 59 => 2137803
  | 61 => 2155281
  | 67 => 2204469
  | 71 => 2234871
  | 73 => 2249436
  | 79 => 2290849
  | 83 => 2316745
  | 89 => 2353338
  | 97 => 2398466
  | 101 => 2419652
  | 103 => 2429932
  | 107 => 2449908
  | 109 => 2459617
  | 113 => 2478512
  | 127 => 2539749
  | 131 => 2556007
  | 137 => 2579486
  | 139 => 2587085
  | 149 => 2623509
  | 151 => 2630499
  | 157 => 2650929
  | _ => 0

private theorem table :
    (∀ n : Fin 159, n.val ∈ small ↔ 1 < n.val ∧ n.val.Coprime LogShort.wheel) ∧
    (∀ n ∈ small, n < 159 ∧ Mesh.pins Edges.seed524288 n (bin n) = true) := by
  decide +kernel

private theorem bin_eq {n : ℕ} (hn : n ∈ small) : b n = bin n := by
  have ht := table.2 n hn
  have h : 1 < n ∧ n.Coprime LogShort.wheel := (table.1 ⟨n,ht.1⟩).1 hn
  exact Mesh.pins_sound Edges.unit524288 (by omega) ht.2

private theorem mono {u v : ℕ} (hu : 0 < u) (hv : u ≤ v) : b u ≤ b v := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast hv))
    (Nat.cast_nonneg _)

private theorem first (u : Atom B) : o ≤ b (value u) := by
  have sm : ∀ n : Fin 43, n.val.Coprime LogShort.wheel → n.val = 1 := by decide +kernel
  have low : 43 ≤ value u := by
    by_contra! h
    have eqn := sm ⟨value u,h⟩ u.prop.2
    exact (Nat.ne_of_gt u.prop.1) eqn
  have e : b 43 = o := (Mesh.pin_constants (q:=9) (Or.inl rfl)).1
  exact e ▸ mono (by decide : 0 < 43) low

private theorem gate {n : ℕ} (hn : 159 ≤ n) : 2657565 ≤ b n := by
  have e : b 159 = 2657565 := Mesh.pins_sound Edges.unit524288 (by decide) (by decide +kernel)
  exact e ▸ mono (by decide : 0 < 159) hn

private theorem index_min {k : ℕ} (t : Tuple B k) : k*o ≤ index b t := by
  calc
    k*o = ∑ _i : Fin k, o := by simp
    _ ≤ _ := sum_le_sum (fun i _ => first (t i))

noncomputable def spec (j k s r : ℕ) : ℕ × ℕ :=
  ∑ t : Tuple B k, if s + index b t ≤ j ∧ Nat.mod (r * product t) 9 = 1
    then (1, s + index b t) else 0

private theorem zero_of_large {j k s r : ℕ} (h : j < s+k*o) : spec j k s r = 0 := by
  unfold spec
  apply sum_eq_zero
  intro t _
  have lo := index_min t
  exact ite_eq_right (by rintro ⟨hs,_⟩; omega)

private theorem step (j k s r : ℕ) :
    spec j (k+1) s r = ∑ u : Atom B, spec j k (s+b (value u)) (r*value u) := by
  unfold spec
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Atom B))
    (fun t : Tuple B (k+1) => if s+index b t ≤ j ∧ Nat.mod (r*product t) 9 = 1
      then (1, s+index b t) else (0 : ℕ × ℕ)), Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  change (if s+index b (Fin.cons u t) ≤ j ∧ Nat.mod (r*product (Fin.cons u t)) 9 = 1
    then (1, s+index b (Fin.cons u t)) else 0) = _
  simp only [index, product, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Nat.add_assoc, Nat.mul_assoc]

private theorem restrict_sum (F : Atom B → ℕ × ℕ) (G : ℕ → ℕ × ℕ)
    (small_ok : ∀ u, value u < 159 → F u = G (value u))
    (large_zero : ∀ u, 159 ≤ value u → F u = 0) :
    (∑ u, F u) = ∑ n ∈ small, G n := by
  let S := (univ : Finset (Atom B)).filter (fun u => value u < 159)
  calc
    _ = ∑ u ∈ S, F u := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ h
      exact large_zero u (by by_contra! hlt; exact h (mem_filter.mpr ⟨mem_univ _,hlt⟩))
    _ = _ := by
      apply sum_bij (fun u _ => value u)
      · intro u hu
        exact (table.1 ⟨_,(mem_filter.mp hu).2⟩).2 u.prop
      · intro u _ v _ h
        exact Subtype.ext (Fin.ext h)
      · intro n hn
        have h := table.2 n hn
        have hp := (table.1 ⟨_,h.1⟩).1 hn
        let u : Atom B := ⟨⟨n,by dsimp [B]; omega⟩, hp⟩
        exact ⟨u, mem_filter.mpr ⟨mem_univ _,h.1⟩, rfl⟩
      · intro u hu
        exact small_ok u (mem_filter.mp hu).2

def walk (j : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, s, r => if s ≤ j ∧ Nat.mod r 9 = 1 then (1,s) else 0
  | k+1, s, r => ∑ n ∈ small,
      if s+bin n+k*o ≤ j then walk j k (s+bin n) (r*n) else 0

theorem walk_sound (j k s r : ℕ) (keep : j+o < s+k*o+2657565) :
    walk j k s r = spec j k s r := by
  induction k generalizing s r with
  | zero => simp [walk,spec,index,product]
  | succ k ih =>
    rw [step,walk]
    symm
    apply restrict_sum
    · intro u hu
      have hu' : value u ∈ small := (table.1 ⟨_,hu⟩).2 u.prop
      rw [← bin_eq hu']
      have hu0 := first u
      have hi : j+o < s+b (value u)+k*o+2657565 := by
        rw [Nat.succ_mul] at keep
        omega
      split_ifs with h
      · exact (ih _ _ hi).symm
      · exact zero_of_large (by omega)
    · intro u hu
      have hhi := gate hu
      apply zero_of_large
      rw [Nat.succ_mul] at keep
      omega

end PrimePowerAP.Seventh

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7296k7 : Cache ((collect FineGeometry.Nine.source 7 7296).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7296k7 : valid FineGeometry.Nine.source 7 7296 eb7296k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7296k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7296)) eb7296k7.val (endValue FineGeometry.Nine.source 7 7296)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7296) (by decide) FineGeometry.Nine.source eb7296k7 singleInputb7296k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7296k7 := input (q:=9) (k:=7) (t:=7296) (by decide) FineGeometry.Nine.source eb7296k7 vb7296k7 singleInputb7296k7
private noncomputable abbrev originalhb7296k7 := coarsen b7296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7296k7 : Cache (originalhb7296k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7296k7 : Cache (originalhb7296k7.data) := by
  refine SinglePair.cached b7296k7 ehb7296k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7296k7 := memo originalhb7296k7 ehb7296k7 vhb7296k7
private noncomputable abbrev originalub7296k7 := coarsen hb7296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7296k7 : Cache (originalub7296k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7296k7 : Cache (originalub7296k7.data) := by
  refine SinglePair.cached hb7296k7 eub7296k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7296k7 := memo originalub7296k7 eub7296k7 vub7296k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7424k7 : Cache ((collect FineGeometry.Nine.source 7 7424).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7424k7 : valid FineGeometry.Nine.source 7 7424 eb7424k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7424k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7424)) eb7424k7.val (endValue FineGeometry.Nine.source 7 7424)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7424) (by decide) FineGeometry.Nine.source eb7424k7 singleInputb7424k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7424k7 := input (q:=9) (k:=7) (t:=7424) (by decide) FineGeometry.Nine.source eb7424k7 vb7424k7 singleInputb7424k7
private noncomputable abbrev originalhb7424k7 := coarsen b7424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7424k7 : Cache (originalhb7424k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7424k7 : Cache (originalhb7424k7.data) := by
  refine SinglePair.cached b7424k7 ehb7424k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7424k7 := memo originalhb7424k7 ehb7424k7 vhb7424k7
private noncomputable abbrev originalub7424k7 := coarsen hb7424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7424k7 : Cache (originalub7424k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7424k7 : Cache (originalub7424k7.data) := by
  refine SinglePair.cached hb7424k7 eub7424k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7424k7 := memo originalub7424k7 eub7424k7 vub7424k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7552k7 : Cache ((collect FineGeometry.Nine.source 7 7552).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7552k7 : valid FineGeometry.Nine.source 7 7552 eb7552k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7552k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7552)) eb7552k7.val (endValue FineGeometry.Nine.source 7 7552)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7552) (by decide) FineGeometry.Nine.source eb7552k7 singleInputb7552k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7552k7 := input (q:=9) (k:=7) (t:=7552) (by decide) FineGeometry.Nine.source eb7552k7 vb7552k7 singleInputb7552k7
private noncomputable abbrev originalhb7552k7 := coarsen b7552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7552k7 : Cache (originalhb7552k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7552k7 : Cache (originalhb7552k7.data) := by
  refine SinglePair.cached b7552k7 ehb7552k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7552k7 := memo originalhb7552k7 ehb7552k7 vhb7552k7
private noncomputable abbrev originalub7552k7 := coarsen hb7552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7552k7 : Cache (originalub7552k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7552k7 : Cache (originalub7552k7.data) := by
  refine SinglePair.cached hb7552k7 eub7552k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7552k7 := memo originalub7552k7 eub7552k7 vub7552k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7680k7 : Cache ((collect FineGeometry.Nine.source 7 7680).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7680k7 : valid FineGeometry.Nine.source 7 7680 eb7680k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7680k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7680)) eb7680k7.val (endValue FineGeometry.Nine.source 7 7680)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7680) (by decide) FineGeometry.Nine.source eb7680k7 singleInputb7680k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7680k7 := input (q:=9) (k:=7) (t:=7680) (by decide) FineGeometry.Nine.source eb7680k7 vb7680k7 singleInputb7680k7
private noncomputable abbrev originalhb7680k7 := coarsen b7680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7680k7 : Cache (originalhb7680k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7680k7 : Cache (originalhb7680k7.data) := by
  refine SinglePair.cached b7680k7 ehb7680k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7680k7 := memo originalhb7680k7 ehb7680k7 vhb7680k7
private noncomputable abbrev originalub7680k7 := coarsen hb7680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7680k7 : Cache (originalub7680k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7680k7 : Cache (originalub7680k7.data) := by
  refine SinglePair.cached hb7680k7 eub7680k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7680k7 := memo originalub7680k7 eub7680k7 vub7680k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7808k7 : Cache ((collect FineGeometry.Nine.source 7 7808).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7808k7 : valid FineGeometry.Nine.source 7 7808 eb7808k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7808k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7808)) eb7808k7.val (endValue FineGeometry.Nine.source 7 7808)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7808) (by decide) FineGeometry.Nine.source eb7808k7 singleInputb7808k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7808k7 := input (q:=9) (k:=7) (t:=7808) (by decide) FineGeometry.Nine.source eb7808k7 vb7808k7 singleInputb7808k7
private noncomputable abbrev originalhb7808k7 := coarsen b7808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7808k7 : Cache (originalhb7808k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7808k7 : Cache (originalhb7808k7.data) := by
  refine SinglePair.cached b7808k7 ehb7808k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7808k7 := memo originalhb7808k7 ehb7808k7 vhb7808k7
private noncomputable abbrev originalub7808k7 := coarsen hb7808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7808k7 : Cache (originalub7808k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7808k7 : Cache (originalub7808k7.data) := by
  refine SinglePair.cached hb7808k7 eub7808k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7808k7 := memo originalub7808k7 eub7808k7 vub7808k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb7936k7 : Cache ((collect FineGeometry.Nine.source 7 7936).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb7936k7 : valid FineGeometry.Nine.source 7 7936 eb7936k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7936k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 7936)) eb7936k7.val (endValue FineGeometry.Nine.source 7 7936)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=7936) (by decide) FineGeometry.Nine.source eb7936k7 singleInputb7936k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7936k7 := input (q:=9) (k:=7) (t:=7936) (by decide) FineGeometry.Nine.source eb7936k7 vb7936k7 singleInputb7936k7
private noncomputable abbrev originalhb7936k7 := coarsen b7936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb7936k7 : Cache (originalhb7936k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb7936k7 : Cache (originalhb7936k7.data) := by
  refine SinglePair.cached b7936k7 ehb7936k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb7936k7 := memo originalhb7936k7 ehb7936k7 vhb7936k7
private noncomputable abbrev originalub7936k7 := coarsen hb7936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub7936k7 : Cache (originalub7936k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub7936k7 : Cache (originalub7936k7.data) := by
  refine SinglePair.cached hb7936k7 eub7936k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub7936k7 := memo originalub7936k7 eub7936k7 vub7936k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8064k7 : Cache ((collect FineGeometry.Nine.source 7 8064).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8064k7 : valid FineGeometry.Nine.source 7 8064 eb8064k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8064k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8064)) eb8064k7.val (endValue FineGeometry.Nine.source 7 8064)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8064) (by decide) FineGeometry.Nine.source eb8064k7 singleInputb8064k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8064k7 := input (q:=9) (k:=7) (t:=8064) (by decide) FineGeometry.Nine.source eb8064k7 vb8064k7 singleInputb8064k7
private noncomputable abbrev originalhb8064k7 := coarsen b8064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8064k7 : Cache (originalhb8064k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8064k7 : Cache (originalhb8064k7.data) := by
  refine SinglePair.cached b8064k7 ehb8064k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8064k7 := memo originalhb8064k7 ehb8064k7 vhb8064k7
private noncomputable abbrev originalub8064k7 := coarsen hb8064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8064k7 : Cache (originalub8064k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8064k7 : Cache (originalub8064k7.data) := by
  refine SinglePair.cached hb8064k7 eub8064k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8064k7 := memo originalub8064k7 eub8064k7 vub8064k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8192k7 : Cache ((collect FineGeometry.Nine.source 7 8192).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8192k7 : valid FineGeometry.Nine.source 7 8192 eb8192k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8192k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8192)) eb8192k7.val (endValue FineGeometry.Nine.source 7 8192)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8192) (by decide) FineGeometry.Nine.source eb8192k7 singleInputb8192k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8192k7 := input (q:=9) (k:=7) (t:=8192) (by decide) FineGeometry.Nine.source eb8192k7 vb8192k7 singleInputb8192k7
private noncomputable abbrev originalhb8192k7 := coarsen b8192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8192k7 : Cache (originalhb8192k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8192k7 : Cache (originalhb8192k7.data) := by
  refine SinglePair.cached b8192k7 ehb8192k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8192k7 := memo originalhb8192k7 ehb8192k7 vhb8192k7
private noncomputable abbrev originalub8192k7 := coarsen hb8192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8192k7 : Cache (originalub8192k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8192k7 : Cache (originalub8192k7.data) := by
  refine SinglePair.cached hb8192k7 eub8192k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8192k7 := memo originalub8192k7 eub8192k7 vub8192k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8320k7 : Cache ((collect FineGeometry.Nine.source 7 8320).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8320k7 : valid FineGeometry.Nine.source 7 8320 eb8320k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8320k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8320)) eb8320k7.val (endValue FineGeometry.Nine.source 7 8320)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8320) (by decide) FineGeometry.Nine.source eb8320k7 singleInputb8320k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8320k7 := input (q:=9) (k:=7) (t:=8320) (by decide) FineGeometry.Nine.source eb8320k7 vb8320k7 singleInputb8320k7
private noncomputable abbrev originalhb8320k7 := coarsen b8320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8320k7 : Cache (originalhb8320k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8320k7 : Cache (originalhb8320k7.data) := by
  refine SinglePair.cached b8320k7 ehb8320k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8320k7 := memo originalhb8320k7 ehb8320k7 vhb8320k7
private noncomputable abbrev originalub8320k7 := coarsen hb8320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8320k7 : Cache (originalub8320k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8320k7 : Cache (originalub8320k7.data) := by
  refine SinglePair.cached hb8320k7 eub8320k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8320k7 := memo originalub8320k7 eub8320k7 vub8320k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8448k7 : Cache ((collect FineGeometry.Nine.source 7 8448).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8448k7 : valid FineGeometry.Nine.source 7 8448 eb8448k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8448k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8448)) eb8448k7.val (endValue FineGeometry.Nine.source 7 8448)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8448) (by decide) FineGeometry.Nine.source eb8448k7 singleInputb8448k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8448k7 := input (q:=9) (k:=7) (t:=8448) (by decide) FineGeometry.Nine.source eb8448k7 vb8448k7 singleInputb8448k7
private noncomputable abbrev originalhb8448k7 := coarsen b8448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8448k7 : Cache (originalhb8448k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8448k7 : Cache (originalhb8448k7.data) := by
  refine SinglePair.cached b8448k7 ehb8448k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8448k7 := memo originalhb8448k7 ehb8448k7 vhb8448k7
private noncomputable abbrev originalub8448k7 := coarsen hb8448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8448k7 : Cache (originalub8448k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8448k7 : Cache (originalub8448k7.data) := by
  refine SinglePair.cached hb8448k7 eub8448k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8448k7 := memo originalub8448k7 eub8448k7 vub8448k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8576k7 : Cache ((collect FineGeometry.Nine.source 7 8576).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8576k7 : valid FineGeometry.Nine.source 7 8576 eb8576k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8576k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8576)) eb8576k7.val (endValue FineGeometry.Nine.source 7 8576)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8576) (by decide) FineGeometry.Nine.source eb8576k7 singleInputb8576k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8576k7 := input (q:=9) (k:=7) (t:=8576) (by decide) FineGeometry.Nine.source eb8576k7 vb8576k7 singleInputb8576k7
private noncomputable abbrev originalhb8576k7 := coarsen b8576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8576k7 : Cache (originalhb8576k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8576k7 : Cache (originalhb8576k7.data) := by
  refine SinglePair.cached b8576k7 ehb8576k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8576k7 := memo originalhb8576k7 ehb8576k7 vhb8576k7
private noncomputable abbrev originalub8576k7 := coarsen hb8576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8576k7 : Cache (originalub8576k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8576k7 : Cache (originalub8576k7.data) := by
  refine SinglePair.cached hb8576k7 eub8576k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8576k7 := memo originalub8576k7 eub8576k7 vub8576k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8704k7 : Cache ((collect FineGeometry.Nine.source 7 8704).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8704k7 : valid FineGeometry.Nine.source 7 8704 eb8704k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8704k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8704)) eb8704k7.val (endValue FineGeometry.Nine.source 7 8704)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8704) (by decide) FineGeometry.Nine.source eb8704k7 singleInputb8704k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8704k7 := input (q:=9) (k:=7) (t:=8704) (by decide) FineGeometry.Nine.source eb8704k7 vb8704k7 singleInputb8704k7
private noncomputable abbrev originalhb8704k7 := coarsen b8704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8704k7 : Cache (originalhb8704k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8704k7 : Cache (originalhb8704k7.data) := by
  refine SinglePair.cached b8704k7 ehb8704k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8704k7 := memo originalhb8704k7 ehb8704k7 vhb8704k7
private noncomputable abbrev originalub8704k7 := coarsen hb8704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8704k7 : Cache (originalub8704k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8704k7 : Cache (originalub8704k7.data) := by
  refine SinglePair.cached hb8704k7 eub8704k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8704k7 := memo originalub8704k7 eub8704k7 vub8704k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8832k7 : Cache ((collect FineGeometry.Nine.source 7 8832).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8832k7 : valid FineGeometry.Nine.source 7 8832 eb8832k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8832k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8832)) eb8832k7.val (endValue FineGeometry.Nine.source 7 8832)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8832) (by decide) FineGeometry.Nine.source eb8832k7 singleInputb8832k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8832k7 := input (q:=9) (k:=7) (t:=8832) (by decide) FineGeometry.Nine.source eb8832k7 vb8832k7 singleInputb8832k7
private noncomputable abbrev originalhb8832k7 := coarsen b8832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8832k7 : Cache (originalhb8832k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8832k7 : Cache (originalhb8832k7.data) := by
  refine SinglePair.cached b8832k7 ehb8832k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8832k7 := memo originalhb8832k7 ehb8832k7 vhb8832k7
private noncomputable abbrev originalub8832k7 := coarsen hb8832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8832k7 : Cache (originalub8832k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8832k7 : Cache (originalub8832k7.data) := by
  refine SinglePair.cached hb8832k7 eub8832k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8832k7 := memo originalub8832k7 eub8832k7 vub8832k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb8960k7 : Cache ((collect FineGeometry.Nine.source 7 8960).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb8960k7 : valid FineGeometry.Nine.source 7 8960 eb8960k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8960k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 8960)) eb8960k7.val (endValue FineGeometry.Nine.source 7 8960)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=8960) (by decide) FineGeometry.Nine.source eb8960k7 singleInputb8960k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8960k7 := input (q:=9) (k:=7) (t:=8960) (by decide) FineGeometry.Nine.source eb8960k7 vb8960k7 singleInputb8960k7
private noncomputable abbrev originalhb8960k7 := coarsen b8960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb8960k7 : Cache (originalhb8960k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb8960k7 : Cache (originalhb8960k7.data) := by
  refine SinglePair.cached b8960k7 ehb8960k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb8960k7 := memo originalhb8960k7 ehb8960k7 vhb8960k7
private noncomputable abbrev originalub8960k7 := coarsen hb8960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub8960k7 : Cache (originalub8960k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub8960k7 : Cache (originalub8960k7.data) := by
  refine SinglePair.cached hb8960k7 eub8960k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub8960k7 := memo originalub8960k7 eub8960k7 vub8960k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9088k7 : Cache ((collect FineGeometry.Nine.source 7 9088).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9088k7 : valid FineGeometry.Nine.source 7 9088 eb9088k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9088k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9088)) eb9088k7.val (endValue FineGeometry.Nine.source 7 9088)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9088) (by decide) FineGeometry.Nine.source eb9088k7 singleInputb9088k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9088k7 := input (q:=9) (k:=7) (t:=9088) (by decide) FineGeometry.Nine.source eb9088k7 vb9088k7 singleInputb9088k7
private noncomputable abbrev originalhb9088k7 := coarsen b9088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9088k7 : Cache (originalhb9088k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9088k7 : Cache (originalhb9088k7.data) := by
  refine SinglePair.cached b9088k7 ehb9088k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9088k7 := memo originalhb9088k7 ehb9088k7 vhb9088k7
private noncomputable abbrev originalub9088k7 := coarsen hb9088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9088k7 : Cache (originalub9088k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9088k7 : Cache (originalub9088k7.data) := by
  refine SinglePair.cached hb9088k7 eub9088k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9088k7 := memo originalub9088k7 eub9088k7 vub9088k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9216k7 : Cache ((collect FineGeometry.Nine.source 7 9216).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9216k7 : valid FineGeometry.Nine.source 7 9216 eb9216k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9216k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9216)) eb9216k7.val (endValue FineGeometry.Nine.source 7 9216)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9216) (by decide) FineGeometry.Nine.source eb9216k7 singleInputb9216k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9216k7 := input (q:=9) (k:=7) (t:=9216) (by decide) FineGeometry.Nine.source eb9216k7 vb9216k7 singleInputb9216k7
private noncomputable abbrev originalhb9216k7 := coarsen b9216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9216k7 : Cache (originalhb9216k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9216k7 : Cache (originalhb9216k7.data) := by
  refine SinglePair.cached b9216k7 ehb9216k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9216k7 := memo originalhb9216k7 ehb9216k7 vhb9216k7
private noncomputable abbrev originalub9216k7 := coarsen hb9216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9216k7 : Cache (originalub9216k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9216k7 : Cache (originalub9216k7.data) := by
  refine SinglePair.cached hb9216k7 eub9216k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9216k7 := memo originalub9216k7 eub9216k7 vub9216k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9344k7 : Cache ((collect FineGeometry.Nine.source 7 9344).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9344k7 : valid FineGeometry.Nine.source 7 9344 eb9344k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9344k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9344)) eb9344k7.val (endValue FineGeometry.Nine.source 7 9344)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9344) (by decide) FineGeometry.Nine.source eb9344k7 singleInputb9344k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9344k7 := input (q:=9) (k:=7) (t:=9344) (by decide) FineGeometry.Nine.source eb9344k7 vb9344k7 singleInputb9344k7
private noncomputable abbrev originalhb9344k7 := coarsen b9344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9344k7 : Cache (originalhb9344k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9344k7 : Cache (originalhb9344k7.data) := by
  refine SinglePair.cached b9344k7 ehb9344k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9344k7 := memo originalhb9344k7 ehb9344k7 vhb9344k7
private noncomputable abbrev originalub9344k7 := coarsen hb9344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9344k7 : Cache (originalub9344k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9344k7 : Cache (originalub9344k7.data) := by
  refine SinglePair.cached hb9344k7 eub9344k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9344k7 := memo originalub9344k7 eub9344k7 vub9344k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9472k7 : Cache ((collect FineGeometry.Nine.source 7 9472).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9472k7 : valid FineGeometry.Nine.source 7 9472 eb9472k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9472k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9472)) eb9472k7.val (endValue FineGeometry.Nine.source 7 9472)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9472) (by decide) FineGeometry.Nine.source eb9472k7 singleInputb9472k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9472k7 := input (q:=9) (k:=7) (t:=9472) (by decide) FineGeometry.Nine.source eb9472k7 vb9472k7 singleInputb9472k7
private noncomputable abbrev originalhb9472k7 := coarsen b9472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9472k7 : Cache (originalhb9472k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9472k7 : Cache (originalhb9472k7.data) := by
  refine SinglePair.cached b9472k7 ehb9472k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9472k7 := memo originalhb9472k7 ehb9472k7 vhb9472k7
private noncomputable abbrev originalub9472k7 := coarsen hb9472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9472k7 : Cache (originalub9472k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9472k7 : Cache (originalub9472k7.data) := by
  refine SinglePair.cached hb9472k7 eub9472k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9472k7 := memo originalub9472k7 eub9472k7 vub9472k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9600k7 : Cache ((collect FineGeometry.Nine.source 7 9600).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9600k7 : valid FineGeometry.Nine.source 7 9600 eb9600k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9600k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9600)) eb9600k7.val (endValue FineGeometry.Nine.source 7 9600)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9600) (by decide) FineGeometry.Nine.source eb9600k7 singleInputb9600k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9600k7 := input (q:=9) (k:=7) (t:=9600) (by decide) FineGeometry.Nine.source eb9600k7 vb9600k7 singleInputb9600k7
private noncomputable abbrev originalhb9600k7 := coarsen b9600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9600k7 : Cache (originalhb9600k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9600k7 : Cache (originalhb9600k7.data) := by
  refine SinglePair.cached b9600k7 ehb9600k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9600k7 := memo originalhb9600k7 ehb9600k7 vhb9600k7
private noncomputable abbrev originalub9600k7 := coarsen hb9600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9600k7 : Cache (originalub9600k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9600k7 : Cache (originalub9600k7.data) := by
  refine SinglePair.cached hb9600k7 eub9600k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9600k7 := memo originalub9600k7 eub9600k7 vub9600k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9728k7 : Cache ((collect FineGeometry.Nine.source 7 9728).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9728k7 : valid FineGeometry.Nine.source 7 9728 eb9728k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9728k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9728)) eb9728k7.val (endValue FineGeometry.Nine.source 7 9728)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9728) (by decide) FineGeometry.Nine.source eb9728k7 singleInputb9728k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9728k7 := input (q:=9) (k:=7) (t:=9728) (by decide) FineGeometry.Nine.source eb9728k7 vb9728k7 singleInputb9728k7
private noncomputable abbrev originalhb9728k7 := coarsen b9728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9728k7 : Cache (originalhb9728k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9728k7 : Cache (originalhb9728k7.data) := by
  refine SinglePair.cached b9728k7 ehb9728k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9728k7 := memo originalhb9728k7 ehb9728k7 vhb9728k7
private noncomputable abbrev originalub9728k7 := coarsen hb9728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9728k7 : Cache (originalub9728k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9728k7 : Cache (originalub9728k7.data) := by
  refine SinglePair.cached hb9728k7 eub9728k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9728k7 := memo originalub9728k7 eub9728k7 vub9728k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9856k7 : Cache ((collect FineGeometry.Nine.source 7 9856).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9856k7 : valid FineGeometry.Nine.source 7 9856 eb9856k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9856k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9856)) eb9856k7.val (endValue FineGeometry.Nine.source 7 9856)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9856) (by decide) FineGeometry.Nine.source eb9856k7 singleInputb9856k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9856k7 := input (q:=9) (k:=7) (t:=9856) (by decide) FineGeometry.Nine.source eb9856k7 vb9856k7 singleInputb9856k7
private noncomputable abbrev originalhb9856k7 := coarsen b9856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9856k7 : Cache (originalhb9856k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9856k7 : Cache (originalhb9856k7.data) := by
  refine SinglePair.cached b9856k7 ehb9856k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9856k7 := memo originalhb9856k7 ehb9856k7 vhb9856k7
private noncomputable abbrev originalub9856k7 := coarsen hb9856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9856k7 : Cache (originalub9856k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9856k7 : Cache (originalub9856k7.data) := by
  refine SinglePair.cached hb9856k7 eub9856k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9856k7 := memo originalub9856k7 eub9856k7 vub9856k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb9984k7 : Cache ((collect FineGeometry.Nine.source 7 9984).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb9984k7 : valid FineGeometry.Nine.source 7 9984 eb9984k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9984k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 9984)) eb9984k7.val (endValue FineGeometry.Nine.source 7 9984)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=9984) (by decide) FineGeometry.Nine.source eb9984k7 singleInputb9984k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9984k7 := input (q:=9) (k:=7) (t:=9984) (by decide) FineGeometry.Nine.source eb9984k7 vb9984k7 singleInputb9984k7
private noncomputable abbrev originalhb9984k7 := coarsen b9984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb9984k7 : Cache (originalhb9984k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb9984k7 : Cache (originalhb9984k7.data) := by
  refine SinglePair.cached b9984k7 ehb9984k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb9984k7 := memo originalhb9984k7 ehb9984k7 vhb9984k7
private noncomputable abbrev originalub9984k7 := coarsen hb9984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub9984k7 : Cache (originalub9984k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub9984k7 : Cache (originalub9984k7.data) := by
  refine SinglePair.cached hb9984k7 eub9984k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub9984k7 := memo originalub9984k7 eub9984k7 vub9984k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10112k7 : Cache ((collect FineGeometry.Nine.source 7 10112).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10112k7 : valid FineGeometry.Nine.source 7 10112 eb10112k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10112k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10112)) eb10112k7.val (endValue FineGeometry.Nine.source 7 10112)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10112) (by decide) FineGeometry.Nine.source eb10112k7 singleInputb10112k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10112k7 := input (q:=9) (k:=7) (t:=10112) (by decide) FineGeometry.Nine.source eb10112k7 vb10112k7 singleInputb10112k7
private noncomputable abbrev originalhb10112k7 := coarsen b10112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10112k7 : Cache (originalhb10112k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10112k7 : Cache (originalhb10112k7.data) := by
  refine SinglePair.cached b10112k7 ehb10112k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10112k7 := memo originalhb10112k7 ehb10112k7 vhb10112k7
private noncomputable abbrev originalub10112k7 := coarsen hb10112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10112k7 : Cache (originalub10112k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10112k7 : Cache (originalub10112k7.data) := by
  refine SinglePair.cached hb10112k7 eub10112k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10112k7 := memo originalub10112k7 eub10112k7 vub10112k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10240k7 : Cache ((collect FineGeometry.Nine.source 7 10240).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10240k7 : valid FineGeometry.Nine.source 7 10240 eb10240k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10240k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10240)) eb10240k7.val (endValue FineGeometry.Nine.source 7 10240)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10240) (by decide) FineGeometry.Nine.source eb10240k7 singleInputb10240k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10240k7 := input (q:=9) (k:=7) (t:=10240) (by decide) FineGeometry.Nine.source eb10240k7 vb10240k7 singleInputb10240k7
private noncomputable abbrev originalhb10240k7 := coarsen b10240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10240k7 : Cache (originalhb10240k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10240k7 : Cache (originalhb10240k7.data) := by
  refine SinglePair.cached b10240k7 ehb10240k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10240k7 := memo originalhb10240k7 ehb10240k7 vhb10240k7
private noncomputable abbrev originalub10240k7 := coarsen hb10240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10240k7 : Cache (originalub10240k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10240k7 : Cache (originalub10240k7.data) := by
  refine SinglePair.cached hb10240k7 eub10240k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10240k7 := memo originalub10240k7 eub10240k7 vub10240k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10368k7 : Cache ((collect FineGeometry.Nine.source 7 10368).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10368k7 : valid FineGeometry.Nine.source 7 10368 eb10368k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10368k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10368)) eb10368k7.val (endValue FineGeometry.Nine.source 7 10368)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10368) (by decide) FineGeometry.Nine.source eb10368k7 singleInputb10368k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10368k7 := input (q:=9) (k:=7) (t:=10368) (by decide) FineGeometry.Nine.source eb10368k7 vb10368k7 singleInputb10368k7
private noncomputable abbrev originalhb10368k7 := coarsen b10368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10368k7 : Cache (originalhb10368k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10368k7 : Cache (originalhb10368k7.data) := by
  refine SinglePair.cached b10368k7 ehb10368k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10368k7 := memo originalhb10368k7 ehb10368k7 vhb10368k7
private noncomputable abbrev originalub10368k7 := coarsen hb10368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10368k7 : Cache (originalub10368k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10368k7 : Cache (originalub10368k7.data) := by
  refine SinglePair.cached hb10368k7 eub10368k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10368k7 := memo originalub10368k7 eub10368k7 vub10368k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10496k7 : Cache ((collect FineGeometry.Nine.source 7 10496).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10496k7 : valid FineGeometry.Nine.source 7 10496 eb10496k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10496k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10496)) eb10496k7.val (endValue FineGeometry.Nine.source 7 10496)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10496) (by decide) FineGeometry.Nine.source eb10496k7 singleInputb10496k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10496k7 := input (q:=9) (k:=7) (t:=10496) (by decide) FineGeometry.Nine.source eb10496k7 vb10496k7 singleInputb10496k7
private noncomputable abbrev originalhb10496k7 := coarsen b10496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10496k7 : Cache (originalhb10496k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10496k7 : Cache (originalhb10496k7.data) := by
  refine SinglePair.cached b10496k7 ehb10496k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10496k7 := memo originalhb10496k7 ehb10496k7 vhb10496k7
private noncomputable abbrev originalub10496k7 := coarsen hb10496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10496k7 : Cache (originalub10496k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10496k7 : Cache (originalub10496k7.data) := by
  refine SinglePair.cached hb10496k7 eub10496k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10496k7 := memo originalub10496k7 eub10496k7 vub10496k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10624k7 : Cache ((collect FineGeometry.Nine.source 7 10624).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10624k7 : valid FineGeometry.Nine.source 7 10624 eb10624k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10624k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10624)) eb10624k7.val (endValue FineGeometry.Nine.source 7 10624)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10624) (by decide) FineGeometry.Nine.source eb10624k7 singleInputb10624k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10624k7 := input (q:=9) (k:=7) (t:=10624) (by decide) FineGeometry.Nine.source eb10624k7 vb10624k7 singleInputb10624k7
private noncomputable abbrev originalhb10624k7 := coarsen b10624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10624k7 : Cache (originalhb10624k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10624k7 : Cache (originalhb10624k7.data) := by
  refine SinglePair.cached b10624k7 ehb10624k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10624k7 := memo originalhb10624k7 ehb10624k7 vhb10624k7
private noncomputable abbrev originalub10624k7 := coarsen hb10624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10624k7 : Cache (originalub10624k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10624k7 : Cache (originalub10624k7.data) := by
  refine SinglePair.cached hb10624k7 eub10624k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10624k7 := memo originalub10624k7 eub10624k7 vub10624k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10752k7 : Cache ((collect FineGeometry.Nine.source 7 10752).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10752k7 : valid FineGeometry.Nine.source 7 10752 eb10752k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10752k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10752)) eb10752k7.val (endValue FineGeometry.Nine.source 7 10752)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10752) (by decide) FineGeometry.Nine.source eb10752k7 singleInputb10752k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10752k7 := input (q:=9) (k:=7) (t:=10752) (by decide) FineGeometry.Nine.source eb10752k7 vb10752k7 singleInputb10752k7
private noncomputable abbrev originalhb10752k7 := coarsen b10752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10752k7 : Cache (originalhb10752k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10752k7 : Cache (originalhb10752k7.data) := by
  refine SinglePair.cached b10752k7 ehb10752k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10752k7 := memo originalhb10752k7 ehb10752k7 vhb10752k7
private noncomputable abbrev originalub10752k7 := coarsen hb10752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10752k7 : Cache (originalub10752k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10752k7 : Cache (originalub10752k7.data) := by
  refine SinglePair.cached hb10752k7 eub10752k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10752k7 := memo originalub10752k7 eub10752k7 vub10752k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb10880k7 : Cache ((collect FineGeometry.Nine.source 7 10880).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb10880k7 : valid FineGeometry.Nine.source 7 10880 eb10880k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10880k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 10880)) eb10880k7.val (endValue FineGeometry.Nine.source 7 10880)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=10880) (by decide) FineGeometry.Nine.source eb10880k7 singleInputb10880k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10880k7 := input (q:=9) (k:=7) (t:=10880) (by decide) FineGeometry.Nine.source eb10880k7 vb10880k7 singleInputb10880k7
private noncomputable abbrev originalhb10880k7 := coarsen b10880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb10880k7 : Cache (originalhb10880k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb10880k7 : Cache (originalhb10880k7.data) := by
  refine SinglePair.cached b10880k7 ehb10880k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb10880k7 := memo originalhb10880k7 ehb10880k7 vhb10880k7
private noncomputable abbrev originalub10880k7 := coarsen hb10880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub10880k7 : Cache (originalub10880k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub10880k7 : Cache (originalub10880k7.data) := by
  refine SinglePair.cached hb10880k7 eub10880k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub10880k7 := memo originalub10880k7 eub10880k7 vub10880k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11008k7 : Cache ((collect FineGeometry.Nine.source 7 11008).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11008k7 : valid FineGeometry.Nine.source 7 11008 eb11008k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11008k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11008)) eb11008k7.val (endValue FineGeometry.Nine.source 7 11008)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11008) (by decide) FineGeometry.Nine.source eb11008k7 singleInputb11008k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11008k7 := input (q:=9) (k:=7) (t:=11008) (by decide) FineGeometry.Nine.source eb11008k7 vb11008k7 singleInputb11008k7
private noncomputable abbrev originalhb11008k7 := coarsen b11008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11008k7 : Cache (originalhb11008k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11008k7 : Cache (originalhb11008k7.data) := by
  refine SinglePair.cached b11008k7 ehb11008k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11008k7 := memo originalhb11008k7 ehb11008k7 vhb11008k7
private noncomputable abbrev originalub11008k7 := coarsen hb11008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11008k7 : Cache (originalub11008k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11008k7 : Cache (originalub11008k7.data) := by
  refine SinglePair.cached hb11008k7 eub11008k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11008k7 := memo originalub11008k7 eub11008k7 vub11008k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11136k7 : Cache ((collect FineGeometry.Nine.source 7 11136).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11136k7 : valid FineGeometry.Nine.source 7 11136 eb11136k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11136k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11136)) eb11136k7.val (endValue FineGeometry.Nine.source 7 11136)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11136) (by decide) FineGeometry.Nine.source eb11136k7 singleInputb11136k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11136k7 := input (q:=9) (k:=7) (t:=11136) (by decide) FineGeometry.Nine.source eb11136k7 vb11136k7 singleInputb11136k7
private noncomputable abbrev originalhb11136k7 := coarsen b11136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11136k7 : Cache (originalhb11136k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11136k7 : Cache (originalhb11136k7.data) := by
  refine SinglePair.cached b11136k7 ehb11136k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11136k7 := memo originalhb11136k7 ehb11136k7 vhb11136k7
private noncomputable abbrev originalub11136k7 := coarsen hb11136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11136k7 : Cache (originalub11136k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11136k7 : Cache (originalub11136k7.data) := by
  refine SinglePair.cached hb11136k7 eub11136k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11136k7 := memo originalub11136k7 eub11136k7 vub11136k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11264k7 : Cache ((collect FineGeometry.Nine.source 7 11264).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11264k7 : valid FineGeometry.Nine.source 7 11264 eb11264k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11264k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11264)) eb11264k7.val (endValue FineGeometry.Nine.source 7 11264)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11264) (by decide) FineGeometry.Nine.source eb11264k7 singleInputb11264k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11264k7 := input (q:=9) (k:=7) (t:=11264) (by decide) FineGeometry.Nine.source eb11264k7 vb11264k7 singleInputb11264k7
private noncomputable abbrev originalhb11264k7 := coarsen b11264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11264k7 : Cache (originalhb11264k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11264k7 : Cache (originalhb11264k7.data) := by
  refine SinglePair.cached b11264k7 ehb11264k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11264k7 := memo originalhb11264k7 ehb11264k7 vhb11264k7
private noncomputable abbrev originalub11264k7 := coarsen hb11264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11264k7 : Cache (originalub11264k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11264k7 : Cache (originalub11264k7.data) := by
  refine SinglePair.cached hb11264k7 eub11264k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11264k7 := memo originalub11264k7 eub11264k7 vub11264k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11392k7 : Cache ((collect FineGeometry.Nine.source 7 11392).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11392k7 : valid FineGeometry.Nine.source 7 11392 eb11392k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11392k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11392)) eb11392k7.val (endValue FineGeometry.Nine.source 7 11392)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11392) (by decide) FineGeometry.Nine.source eb11392k7 singleInputb11392k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11392k7 := input (q:=9) (k:=7) (t:=11392) (by decide) FineGeometry.Nine.source eb11392k7 vb11392k7 singleInputb11392k7
private noncomputable abbrev originalhb11392k7 := coarsen b11392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11392k7 : Cache (originalhb11392k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11392k7 : Cache (originalhb11392k7.data) := by
  refine SinglePair.cached b11392k7 ehb11392k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11392k7 := memo originalhb11392k7 ehb11392k7 vhb11392k7
private noncomputable abbrev originalub11392k7 := coarsen hb11392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11392k7 : Cache (originalub11392k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11392k7 : Cache (originalub11392k7.data) := by
  refine SinglePair.cached hb11392k7 eub11392k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11392k7 := memo originalub11392k7 eub11392k7 vub11392k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11520k7 : Cache ((collect FineGeometry.Nine.source 7 11520).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11520k7 : valid FineGeometry.Nine.source 7 11520 eb11520k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11520k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11520)) eb11520k7.val (endValue FineGeometry.Nine.source 7 11520)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11520) (by decide) FineGeometry.Nine.source eb11520k7 singleInputb11520k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11520k7 := input (q:=9) (k:=7) (t:=11520) (by decide) FineGeometry.Nine.source eb11520k7 vb11520k7 singleInputb11520k7
private noncomputable abbrev originalhb11520k7 := coarsen b11520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11520k7 : Cache (originalhb11520k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11520k7 : Cache (originalhb11520k7.data) := by
  refine SinglePair.cached b11520k7 ehb11520k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11520k7 := memo originalhb11520k7 ehb11520k7 vhb11520k7
private noncomputable abbrev originalub11520k7 := coarsen hb11520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11520k7 : Cache (originalub11520k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11520k7 : Cache (originalub11520k7.data) := by
  refine SinglePair.cached hb11520k7 eub11520k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11520k7 := memo originalub11520k7 eub11520k7 vub11520k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11648k7 : Cache ((collect FineGeometry.Nine.source 7 11648).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11648k7 : valid FineGeometry.Nine.source 7 11648 eb11648k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11648k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11648)) eb11648k7.val (endValue FineGeometry.Nine.source 7 11648)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11648) (by decide) FineGeometry.Nine.source eb11648k7 singleInputb11648k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11648k7 := input (q:=9) (k:=7) (t:=11648) (by decide) FineGeometry.Nine.source eb11648k7 vb11648k7 singleInputb11648k7
private noncomputable abbrev originalhb11648k7 := coarsen b11648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11648k7 : Cache (originalhb11648k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11648k7 : Cache (originalhb11648k7.data) := by
  refine SinglePair.cached b11648k7 ehb11648k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11648k7 := memo originalhb11648k7 ehb11648k7 vhb11648k7
private noncomputable abbrev originalub11648k7 := coarsen hb11648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11648k7 : Cache (originalub11648k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11648k7 : Cache (originalub11648k7.data) := by
  refine SinglePair.cached hb11648k7 eub11648k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11648k7 := memo originalub11648k7 eub11648k7 vub11648k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11776k7 : Cache ((collect FineGeometry.Nine.source 7 11776).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11776k7 : valid FineGeometry.Nine.source 7 11776 eb11776k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11776k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11776)) eb11776k7.val (endValue FineGeometry.Nine.source 7 11776)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11776) (by decide) FineGeometry.Nine.source eb11776k7 singleInputb11776k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11776k7 := input (q:=9) (k:=7) (t:=11776) (by decide) FineGeometry.Nine.source eb11776k7 vb11776k7 singleInputb11776k7
private noncomputable abbrev originalhb11776k7 := coarsen b11776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11776k7 : Cache (originalhb11776k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11776k7 : Cache (originalhb11776k7.data) := by
  refine SinglePair.cached b11776k7 ehb11776k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11776k7 := memo originalhb11776k7 ehb11776k7 vhb11776k7
private noncomputable abbrev originalub11776k7 := coarsen hb11776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11776k7 : Cache (originalub11776k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11776k7 : Cache (originalub11776k7.data) := by
  refine SinglePair.cached hb11776k7 eub11776k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11776k7 := memo originalub11776k7 eub11776k7 vub11776k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb11904k7 : Cache ((collect FineGeometry.Nine.source 7 11904).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb11904k7 : valid FineGeometry.Nine.source 7 11904 eb11904k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb11904k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 11904)) eb11904k7.val (endValue FineGeometry.Nine.source 7 11904)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=11904) (by decide) FineGeometry.Nine.source eb11904k7 singleInputb11904k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b11904k7 := input (q:=9) (k:=7) (t:=11904) (by decide) FineGeometry.Nine.source eb11904k7 vb11904k7 singleInputb11904k7
private noncomputable abbrev originalhb11904k7 := coarsen b11904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb11904k7 : Cache (originalhb11904k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb11904k7 : Cache (originalhb11904k7.data) := by
  refine SinglePair.cached b11904k7 ehb11904k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb11904k7 := memo originalhb11904k7 ehb11904k7 vhb11904k7
private noncomputable abbrev originalub11904k7 := coarsen hb11904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub11904k7 : Cache (originalub11904k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub11904k7 : Cache (originalub11904k7.data) := by
  refine SinglePair.cached hb11904k7 eub11904k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub11904k7 := memo originalub11904k7 eub11904k7 vub11904k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12032k7 : Cache ((collect FineGeometry.Nine.source 7 12032).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12032k7 : valid FineGeometry.Nine.source 7 12032 eb12032k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12032k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12032)) eb12032k7.val (endValue FineGeometry.Nine.source 7 12032)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12032) (by decide) FineGeometry.Nine.source eb12032k7 singleInputb12032k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12032k7 := input (q:=9) (k:=7) (t:=12032) (by decide) FineGeometry.Nine.source eb12032k7 vb12032k7 singleInputb12032k7
private noncomputable abbrev originalhb12032k7 := coarsen b12032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12032k7 : Cache (originalhb12032k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12032k7 : Cache (originalhb12032k7.data) := by
  refine SinglePair.cached b12032k7 ehb12032k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12032k7 := memo originalhb12032k7 ehb12032k7 vhb12032k7
private noncomputable abbrev originalub12032k7 := coarsen hb12032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12032k7 : Cache (originalub12032k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12032k7 : Cache (originalub12032k7.data) := by
  refine SinglePair.cached hb12032k7 eub12032k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12032k7 := memo originalub12032k7 eub12032k7 vub12032k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12160k7 : Cache ((collect FineGeometry.Nine.source 7 12160).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12160k7 : valid FineGeometry.Nine.source 7 12160 eb12160k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12160k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12160)) eb12160k7.val (endValue FineGeometry.Nine.source 7 12160)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12160) (by decide) FineGeometry.Nine.source eb12160k7 singleInputb12160k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12160k7 := input (q:=9) (k:=7) (t:=12160) (by decide) FineGeometry.Nine.source eb12160k7 vb12160k7 singleInputb12160k7
private noncomputable abbrev originalhb12160k7 := coarsen b12160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12160k7 : Cache (originalhb12160k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12160k7 : Cache (originalhb12160k7.data) := by
  refine SinglePair.cached b12160k7 ehb12160k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12160k7 := memo originalhb12160k7 ehb12160k7 vhb12160k7
private noncomputable abbrev originalub12160k7 := coarsen hb12160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12160k7 : Cache (originalub12160k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12160k7 : Cache (originalub12160k7.data) := by
  refine SinglePair.cached hb12160k7 eub12160k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12160k7 := memo originalub12160k7 eub12160k7 vub12160k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12288k7 : Cache ((collect FineGeometry.Nine.source 7 12288).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12288k7 : valid FineGeometry.Nine.source 7 12288 eb12288k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12288k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12288)) eb12288k7.val (endValue FineGeometry.Nine.source 7 12288)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12288) (by decide) FineGeometry.Nine.source eb12288k7 singleInputb12288k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12288k7 := input (q:=9) (k:=7) (t:=12288) (by decide) FineGeometry.Nine.source eb12288k7 vb12288k7 singleInputb12288k7
private noncomputable abbrev originalhb12288k7 := coarsen b12288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12288k7 : Cache (originalhb12288k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12288k7 : Cache (originalhb12288k7.data) := by
  refine SinglePair.cached b12288k7 ehb12288k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12288k7 := memo originalhb12288k7 ehb12288k7 vhb12288k7
private noncomputable abbrev originalub12288k7 := coarsen hb12288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12288k7 : Cache (originalub12288k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12288k7 : Cache (originalub12288k7.data) := by
  refine SinglePair.cached hb12288k7 eub12288k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12288k7 := memo originalub12288k7 eub12288k7 vub12288k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12416k7 : Cache ((collect FineGeometry.Nine.source 7 12416).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12416k7 : valid FineGeometry.Nine.source 7 12416 eb12416k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12416k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12416)) eb12416k7.val (endValue FineGeometry.Nine.source 7 12416)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12416) (by decide) FineGeometry.Nine.source eb12416k7 singleInputb12416k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12416k7 := input (q:=9) (k:=7) (t:=12416) (by decide) FineGeometry.Nine.source eb12416k7 vb12416k7 singleInputb12416k7
private noncomputable abbrev originalhb12416k7 := coarsen b12416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12416k7 : Cache (originalhb12416k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12416k7 : Cache (originalhb12416k7.data) := by
  refine SinglePair.cached b12416k7 ehb12416k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12416k7 := memo originalhb12416k7 ehb12416k7 vhb12416k7
private noncomputable abbrev originalub12416k7 := coarsen hb12416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12416k7 : Cache (originalub12416k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12416k7 : Cache (originalub12416k7.data) := by
  refine SinglePair.cached hb12416k7 eub12416k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12416k7 := memo originalub12416k7 eub12416k7 vub12416k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12544k7 : Cache ((collect FineGeometry.Nine.source 7 12544).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12544k7 : valid FineGeometry.Nine.source 7 12544 eb12544k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12544k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12544)) eb12544k7.val (endValue FineGeometry.Nine.source 7 12544)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12544) (by decide) FineGeometry.Nine.source eb12544k7 singleInputb12544k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12544k7 := input (q:=9) (k:=7) (t:=12544) (by decide) FineGeometry.Nine.source eb12544k7 vb12544k7 singleInputb12544k7
private noncomputable abbrev originalhb12544k7 := coarsen b12544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12544k7 : Cache (originalhb12544k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12544k7 : Cache (originalhb12544k7.data) := by
  refine SinglePair.cached b12544k7 ehb12544k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12544k7 := memo originalhb12544k7 ehb12544k7 vhb12544k7
private noncomputable abbrev originalub12544k7 := coarsen hb12544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12544k7 : Cache (originalub12544k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12544k7 : Cache (originalub12544k7.data) := by
  refine SinglePair.cached hb12544k7 eub12544k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12544k7 := memo originalub12544k7 eub12544k7 vub12544k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12672k7 : Cache ((collect FineGeometry.Nine.source 7 12672).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12672k7 : valid FineGeometry.Nine.source 7 12672 eb12672k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12672k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12672)) eb12672k7.val (endValue FineGeometry.Nine.source 7 12672)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12672) (by decide) FineGeometry.Nine.source eb12672k7 singleInputb12672k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12672k7 := input (q:=9) (k:=7) (t:=12672) (by decide) FineGeometry.Nine.source eb12672k7 vb12672k7 singleInputb12672k7
private noncomputable abbrev originalhb12672k7 := coarsen b12672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12672k7 : Cache (originalhb12672k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12672k7 : Cache (originalhb12672k7.data) := by
  refine SinglePair.cached b12672k7 ehb12672k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12672k7 := memo originalhb12672k7 ehb12672k7 vhb12672k7
private noncomputable abbrev originalub12672k7 := coarsen hb12672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12672k7 : Cache (originalub12672k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12672k7 : Cache (originalub12672k7.data) := by
  refine SinglePair.cached hb12672k7 eub12672k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12672k7 := memo originalub12672k7 eub12672k7 vub12672k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12800k7 : Cache ((collect FineGeometry.Nine.source 7 12800).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12800k7 : valid FineGeometry.Nine.source 7 12800 eb12800k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12800k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12800)) eb12800k7.val (endValue FineGeometry.Nine.source 7 12800)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12800) (by decide) FineGeometry.Nine.source eb12800k7 singleInputb12800k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12800k7 := input (q:=9) (k:=7) (t:=12800) (by decide) FineGeometry.Nine.source eb12800k7 vb12800k7 singleInputb12800k7
private noncomputable abbrev originalhb12800k7 := coarsen b12800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12800k7 : Cache (originalhb12800k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12800k7 : Cache (originalhb12800k7.data) := by
  refine SinglePair.cached b12800k7 ehb12800k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12800k7 := memo originalhb12800k7 ehb12800k7 vhb12800k7
private noncomputable abbrev originalub12800k7 := coarsen hb12800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12800k7 : Cache (originalub12800k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12800k7 : Cache (originalub12800k7.data) := by
  refine SinglePair.cached hb12800k7 eub12800k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12800k7 := memo originalub12800k7 eub12800k7 vub12800k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb12928k7 : Cache ((collect FineGeometry.Nine.source 7 12928).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb12928k7 : valid FineGeometry.Nine.source 7 12928 eb12928k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb12928k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 12928)) eb12928k7.val (endValue FineGeometry.Nine.source 7 12928)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=12928) (by decide) FineGeometry.Nine.source eb12928k7 singleInputb12928k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b12928k7 := input (q:=9) (k:=7) (t:=12928) (by decide) FineGeometry.Nine.source eb12928k7 vb12928k7 singleInputb12928k7
private noncomputable abbrev originalhb12928k7 := coarsen b12928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb12928k7 : Cache (originalhb12928k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb12928k7 : Cache (originalhb12928k7.data) := by
  refine SinglePair.cached b12928k7 ehb12928k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb12928k7 := memo originalhb12928k7 ehb12928k7 vhb12928k7
private noncomputable abbrev originalub12928k7 := coarsen hb12928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub12928k7 : Cache (originalub12928k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub12928k7 : Cache (originalub12928k7.data) := by
  refine SinglePair.cached hb12928k7 eub12928k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub12928k7 := memo originalub12928k7 eub12928k7 vub12928k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13056k7 : Cache ((collect FineGeometry.Nine.source 7 13056).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13056k7 : valid FineGeometry.Nine.source 7 13056 eb13056k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13056k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13056)) eb13056k7.val (endValue FineGeometry.Nine.source 7 13056)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13056) (by decide) FineGeometry.Nine.source eb13056k7 singleInputb13056k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13056k7 := input (q:=9) (k:=7) (t:=13056) (by decide) FineGeometry.Nine.source eb13056k7 vb13056k7 singleInputb13056k7
private noncomputable abbrev originalhb13056k7 := coarsen b13056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13056k7 : Cache (originalhb13056k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13056k7 : Cache (originalhb13056k7.data) := by
  refine SinglePair.cached b13056k7 ehb13056k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13056k7 := memo originalhb13056k7 ehb13056k7 vhb13056k7
private noncomputable abbrev originalub13056k7 := coarsen hb13056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13056k7 : Cache (originalub13056k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13056k7 : Cache (originalub13056k7.data) := by
  refine SinglePair.cached hb13056k7 eub13056k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13056k7 := memo originalub13056k7 eub13056k7 vub13056k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13184k7 : Cache ((collect FineGeometry.Nine.source 7 13184).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13184k7 : valid FineGeometry.Nine.source 7 13184 eb13184k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13184k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13184)) eb13184k7.val (endValue FineGeometry.Nine.source 7 13184)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13184) (by decide) FineGeometry.Nine.source eb13184k7 singleInputb13184k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13184k7 := input (q:=9) (k:=7) (t:=13184) (by decide) FineGeometry.Nine.source eb13184k7 vb13184k7 singleInputb13184k7
private noncomputable abbrev originalhb13184k7 := coarsen b13184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13184k7 : Cache (originalhb13184k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13184k7 : Cache (originalhb13184k7.data) := by
  refine SinglePair.cached b13184k7 ehb13184k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13184k7 := memo originalhb13184k7 ehb13184k7 vhb13184k7
private noncomputable abbrev originalub13184k7 := coarsen hb13184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13184k7 : Cache (originalub13184k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13184k7 : Cache (originalub13184k7.data) := by
  refine SinglePair.cached hb13184k7 eub13184k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13184k7 := memo originalub13184k7 eub13184k7 vub13184k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13312k7 : Cache ((collect FineGeometry.Nine.source 7 13312).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13312k7 : valid FineGeometry.Nine.source 7 13312 eb13312k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13312k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13312)) eb13312k7.val (endValue FineGeometry.Nine.source 7 13312)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13312) (by decide) FineGeometry.Nine.source eb13312k7 singleInputb13312k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13312k7 := input (q:=9) (k:=7) (t:=13312) (by decide) FineGeometry.Nine.source eb13312k7 vb13312k7 singleInputb13312k7
private noncomputable abbrev originalhb13312k7 := coarsen b13312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13312k7 : Cache (originalhb13312k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13312k7 : Cache (originalhb13312k7.data) := by
  refine SinglePair.cached b13312k7 ehb13312k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13312k7 := memo originalhb13312k7 ehb13312k7 vhb13312k7
private noncomputable abbrev originalub13312k7 := coarsen hb13312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13312k7 : Cache (originalub13312k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13312k7 : Cache (originalub13312k7.data) := by
  refine SinglePair.cached hb13312k7 eub13312k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13312k7 := memo originalub13312k7 eub13312k7 vub13312k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13440k7 : Cache ((collect FineGeometry.Nine.source 7 13440).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13440k7 : valid FineGeometry.Nine.source 7 13440 eb13440k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13440k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13440)) eb13440k7.val (endValue FineGeometry.Nine.source 7 13440)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13440) (by decide) FineGeometry.Nine.source eb13440k7 singleInputb13440k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13440k7 := input (q:=9) (k:=7) (t:=13440) (by decide) FineGeometry.Nine.source eb13440k7 vb13440k7 singleInputb13440k7
private noncomputable abbrev originalhb13440k7 := coarsen b13440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13440k7 : Cache (originalhb13440k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13440k7 : Cache (originalhb13440k7.data) := by
  refine SinglePair.cached b13440k7 ehb13440k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13440k7 := memo originalhb13440k7 ehb13440k7 vhb13440k7
private noncomputable abbrev originalub13440k7 := coarsen hb13440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13440k7 : Cache (originalub13440k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13440k7 : Cache (originalub13440k7.data) := by
  refine SinglePair.cached hb13440k7 eub13440k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13440k7 := memo originalub13440k7 eub13440k7 vub13440k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13568k7 : Cache ((collect FineGeometry.Nine.source 7 13568).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13568k7 : valid FineGeometry.Nine.source 7 13568 eb13568k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13568k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13568)) eb13568k7.val (endValue FineGeometry.Nine.source 7 13568)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13568) (by decide) FineGeometry.Nine.source eb13568k7 singleInputb13568k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13568k7 := input (q:=9) (k:=7) (t:=13568) (by decide) FineGeometry.Nine.source eb13568k7 vb13568k7 singleInputb13568k7
private noncomputable abbrev originalhb13568k7 := coarsen b13568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13568k7 : Cache (originalhb13568k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13568k7 : Cache (originalhb13568k7.data) := by
  refine SinglePair.cached b13568k7 ehb13568k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13568k7 := memo originalhb13568k7 ehb13568k7 vhb13568k7
private noncomputable abbrev originalub13568k7 := coarsen hb13568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13568k7 : Cache (originalub13568k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13568k7 : Cache (originalub13568k7.data) := by
  refine SinglePair.cached hb13568k7 eub13568k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13568k7 := memo originalub13568k7 eub13568k7 vub13568k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13696k7 : Cache ((collect FineGeometry.Nine.source 7 13696).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13696k7 : valid FineGeometry.Nine.source 7 13696 eb13696k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13696k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13696)) eb13696k7.val (endValue FineGeometry.Nine.source 7 13696)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13696) (by decide) FineGeometry.Nine.source eb13696k7 singleInputb13696k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13696k7 := input (q:=9) (k:=7) (t:=13696) (by decide) FineGeometry.Nine.source eb13696k7 vb13696k7 singleInputb13696k7
private noncomputable abbrev originalhb13696k7 := coarsen b13696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13696k7 : Cache (originalhb13696k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13696k7 : Cache (originalhb13696k7.data) := by
  refine SinglePair.cached b13696k7 ehb13696k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13696k7 := memo originalhb13696k7 ehb13696k7 vhb13696k7
private noncomputable abbrev originalub13696k7 := coarsen hb13696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13696k7 : Cache (originalub13696k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13696k7 : Cache (originalub13696k7.data) := by
  refine SinglePair.cached hb13696k7 eub13696k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13696k7 := memo originalub13696k7 eub13696k7 vub13696k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13824k7 : Cache ((collect FineGeometry.Nine.source 7 13824).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13824k7 : valid FineGeometry.Nine.source 7 13824 eb13824k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13824k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13824)) eb13824k7.val (endValue FineGeometry.Nine.source 7 13824)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13824) (by decide) FineGeometry.Nine.source eb13824k7 singleInputb13824k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13824k7 := input (q:=9) (k:=7) (t:=13824) (by decide) FineGeometry.Nine.source eb13824k7 vb13824k7 singleInputb13824k7
private noncomputable abbrev originalhb13824k7 := coarsen b13824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13824k7 : Cache (originalhb13824k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13824k7 : Cache (originalhb13824k7.data) := by
  refine SinglePair.cached b13824k7 ehb13824k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13824k7 := memo originalhb13824k7 ehb13824k7 vhb13824k7
private noncomputable abbrev originalub13824k7 := coarsen hb13824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13824k7 : Cache (originalub13824k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13824k7 : Cache (originalub13824k7.data) := by
  refine SinglePair.cached hb13824k7 eub13824k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13824k7 := memo originalub13824k7 eub13824k7 vub13824k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb13952k7 : Cache ((collect FineGeometry.Nine.source 7 13952).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb13952k7 : valid FineGeometry.Nine.source 7 13952 eb13952k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb13952k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 13952)) eb13952k7.val (endValue FineGeometry.Nine.source 7 13952)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=13952) (by decide) FineGeometry.Nine.source eb13952k7 singleInputb13952k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b13952k7 := input (q:=9) (k:=7) (t:=13952) (by decide) FineGeometry.Nine.source eb13952k7 vb13952k7 singleInputb13952k7
private noncomputable abbrev originalhb13952k7 := coarsen b13952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb13952k7 : Cache (originalhb13952k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb13952k7 : Cache (originalhb13952k7.data) := by
  refine SinglePair.cached b13952k7 ehb13952k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb13952k7 := memo originalhb13952k7 ehb13952k7 vhb13952k7
private noncomputable abbrev originalub13952k7 := coarsen hb13952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub13952k7 : Cache (originalub13952k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub13952k7 : Cache (originalub13952k7.data) := by
  refine SinglePair.cached hb13952k7 eub13952k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub13952k7 := memo originalub13952k7 eub13952k7 vub13952k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14080k7 : Cache ((collect FineGeometry.Nine.source 7 14080).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14080k7 : valid FineGeometry.Nine.source 7 14080 eb14080k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14080k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14080)) eb14080k7.val (endValue FineGeometry.Nine.source 7 14080)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14080) (by decide) FineGeometry.Nine.source eb14080k7 singleInputb14080k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14080k7 := input (q:=9) (k:=7) (t:=14080) (by decide) FineGeometry.Nine.source eb14080k7 vb14080k7 singleInputb14080k7
private noncomputable abbrev originalhb14080k7 := coarsen b14080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14080k7 : Cache (originalhb14080k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14080k7 : Cache (originalhb14080k7.data) := by
  refine SinglePair.cached b14080k7 ehb14080k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14080k7 := memo originalhb14080k7 ehb14080k7 vhb14080k7
private noncomputable abbrev originalub14080k7 := coarsen hb14080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14080k7 : Cache (originalub14080k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14080k7 : Cache (originalub14080k7.data) := by
  refine SinglePair.cached hb14080k7 eub14080k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14080k7 := memo originalub14080k7 eub14080k7 vub14080k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14208k7 : Cache ((collect FineGeometry.Nine.source 7 14208).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14208k7 : valid FineGeometry.Nine.source 7 14208 eb14208k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14208k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14208)) eb14208k7.val (endValue FineGeometry.Nine.source 7 14208)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14208) (by decide) FineGeometry.Nine.source eb14208k7 singleInputb14208k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14208k7 := input (q:=9) (k:=7) (t:=14208) (by decide) FineGeometry.Nine.source eb14208k7 vb14208k7 singleInputb14208k7
private noncomputable abbrev originalhb14208k7 := coarsen b14208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14208k7 : Cache (originalhb14208k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14208k7 : Cache (originalhb14208k7.data) := by
  refine SinglePair.cached b14208k7 ehb14208k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14208k7 := memo originalhb14208k7 ehb14208k7 vhb14208k7
private noncomputable abbrev originalub14208k7 := coarsen hb14208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14208k7 : Cache (originalub14208k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14208k7 : Cache (originalub14208k7.data) := by
  refine SinglePair.cached hb14208k7 eub14208k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14208k7 := memo originalub14208k7 eub14208k7 vub14208k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14336k7 : Cache ((collect FineGeometry.Nine.source 7 14336).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14336k7 : valid FineGeometry.Nine.source 7 14336 eb14336k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14336k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14336)) eb14336k7.val (endValue FineGeometry.Nine.source 7 14336)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14336) (by decide) FineGeometry.Nine.source eb14336k7 singleInputb14336k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14336k7 := input (q:=9) (k:=7) (t:=14336) (by decide) FineGeometry.Nine.source eb14336k7 vb14336k7 singleInputb14336k7
private noncomputable abbrev originalhb14336k7 := coarsen b14336k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14336k7 : Cache (originalhb14336k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14336k7 : Cache (originalhb14336k7.data) := by
  refine SinglePair.cached b14336k7 ehb14336k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14336k7 := memo originalhb14336k7 ehb14336k7 vhb14336k7
private noncomputable abbrev originalub14336k7 := coarsen hb14336k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14336k7 : Cache (originalub14336k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14336k7 : Cache (originalub14336k7.data) := by
  refine SinglePair.cached hb14336k7 eub14336k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14336k7 := memo originalub14336k7 eub14336k7 vub14336k7
end PrimePowerAP.CommonBands
