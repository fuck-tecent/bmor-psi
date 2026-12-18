import Conjectures.BenGreen.AffineZeroOneThree.A013Part000
import Conjectures.BenGreen.AffineZeroOneThree.A013Part001
import Conjectures.BenGreen.AffineZeroOneThree.A013Part002
import Conjectures.BenGreen.AffineZeroOneThree.A013Part003
import Conjectures.BenGreen.AffineZeroOneThree.A013Part004
import Conjectures.BenGreen.AffineZeroOneThree.A013Part005
import Conjectures.BenGreen.AffineZeroOneThree.A013Part006
import Conjectures.BenGreen.AffineZeroOneThree.A013Part007
import Conjectures.BenGreen.AffineZeroOneThree.A013Part008
import Conjectures.BenGreen.AffineZeroOneThree.A013Part009
import Conjectures.BenGreen.AffineZeroOneThree.A013Part010
import Conjectures.BenGreen.AffineZeroOneThree.A013Part011
import Conjectures.BenGreen.AffineZeroOneThree.A013Part012
import Conjectures.BenGreen.AffineZeroOneThree.A013Part013
import Conjectures.BenGreen.AffineZeroOneThree.A013Part014
import Conjectures.BenGreen.AffineZeroOneThree.A013Part015
import Conjectures.BenGreen.AffineZeroOneThree.A013Part016
import Conjectures.BenGreen.AffineZeroOneThree.A013Part017
import Conjectures.BenGreen.AffineZeroOneThree.A013Part018
import Conjectures.BenGreen.AffineZeroOneThree.A013Part019
import Conjectures.BenGreen.AffineZeroOneThree.A013Part020
import Conjectures.BenGreen.AffineZeroOneThree.A013Part021
import Conjectures.BenGreen.AffineZeroOneThree.A013Part022
import Conjectures.BenGreen.AffineZeroOneThree.A013Part023
import Conjectures.BenGreen.AffineZeroOneThree.A013Part024
import Conjectures.BenGreen.AffineZeroOneThree.A013Part025
import Conjectures.BenGreen.AffineZeroOneThree.A013Part026
import Conjectures.BenGreen.AffineZeroOneThree.A013Part027
import Conjectures.BenGreen.AffineZeroOneThree.A013Part028
import Conjectures.BenGreen.AffineZeroOneThree.A013Part029
import Conjectures.BenGreen.AffineZeroOneThree.A013Part030
import Conjectures.BenGreen.AffineZeroOneThree.A013Part031
import Conjectures.BenGreen.AffineZeroOneThree.A013Part032
import Conjectures.BenGreen.AffineZeroOneThree.A013Part033
import Conjectures.BenGreen.AffineZeroOneThree.A013Part034
import Conjectures.BenGreen.AffineZeroOneThree.A013Part035
import Conjectures.BenGreen.AffineZeroOneThree.A013Part036
import Conjectures.BenGreen.AffineZeroOneThree.A013Part037
import Conjectures.BenGreen.AffineZeroOneThree.A013Part038
import Conjectures.BenGreen.AffineZeroOneThree.A013Part039
import Conjectures.BenGreen.AffineZeroOneThree.A013Part040
import Conjectures.BenGreen.AffineZeroOneThree.A013Part041
import Conjectures.BenGreen.AffineZeroOneThree.A013Part042
import Conjectures.BenGreen.AffineZeroOneThree.A013Part043
import Conjectures.BenGreen.AffineZeroOneThree.A013Part044
import Conjectures.BenGreen.AffineZeroOneThree.A013Part045
import Conjectures.BenGreen.AffineZeroOneThree.A013Part046
import Conjectures.BenGreen.AffineZeroOneThree.A013Part047
import Conjectures.BenGreen.AffineZeroOneThree.A013Part048
import Conjectures.BenGreen.AffineZeroOneThree.A013Part049
import Conjectures.BenGreen.AffineZeroOneThree.A013Part050
import Conjectures.BenGreen.AffineZeroOneThree.A013Part051
import Conjectures.BenGreen.AffineZeroOneThree.A013Part052
import Conjectures.BenGreen.AffineZeroOneThree.A013Part053
import Conjectures.BenGreen.AffineZeroOneThree.A013Part054
import Conjectures.BenGreen.AffineZeroOneThree.A013Part055

namespace Affine013.Cert

private theorem ct000xxyyllllrlProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2).sub 3 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2).sub 3 2) 2 4 (by decide +kernel) ct000xxyyllllrllProof ct000xxyyllllrlrProof

private theorem ct000xxyyllllrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1).sub 0 2) 2 3 (by decide +kernel) ct000xxyyllllrlProof ct000xxyyllllrrProof

private theorem ct000xxyyllllProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 3 1) 0 2 (by decide +kernel) ct000xxyylllllProof ct000xxyyllllrProof

private theorem ct000xxyylllrlrlProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2).sub 4 2) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2).sub 4 2) (by decide +kernel) ct000xxyylllrlrllProof ct000xxyylllrlrlrProof

private theorem ct000xxyylllrlrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2).sub 0 2) 2 4 (by decide +kernel) ct000xxyylllrlrlProof ct000xxyylllrlrrProof

private theorem ct000xxyylllrlProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3).sub 3 2) 0 2 (by decide +kernel) ct000xxyylllrllProof ct000xxyylllrlrProof

private theorem ct000xxyylllrProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0).sub 1 3) 2 3 (by decide +kernel) ct000xxyylllrlProof ct000xxyylllrrProof

private theorem ct000xxyylllProof : Seen false ((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0) :=
  seen_bis false ((((rootSlice false false false .xxyy).lower).sub 3 0).sub 4 0) 1 3 (by decide +kernel) ct000xxyyllllProof ct000xxyylllrProof

private theorem ct000xxyyllrlrlrlProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2).sub 0 2).lower) :=
  seen_bis false (((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2).sub 0 2).lower) 1 4 (by decide +kernel) ct000xxyyllrlrlrllProof ct000xxyyllrlrlrlrProof

private theorem ct000xxyyllrlrlrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2).sub 0 2) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2).sub 0 2) (by decide +kernel) ct000xxyyllrlrlrlProof ct000xxyyllrlrlrrProof

private theorem ct000xxyyllrlrlProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3).sub 3 2) 0 2 (by decide +kernel) ct000xxyyllrlrllProof ct000xxyyllrlrlrProof

private theorem ct000xxyyllrlrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 1 3) 2 3 (by decide +kernel) ct000xxyyllrlrlProof ct000xxyyllrlrrProof

private theorem ct000xxyyllrlProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2) 1 3 (by decide +kernel) ct000xxyyllrllProof ct000xxyyllrlrProof

private theorem ct000xxyyllrrlProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 4 1) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 4 1) 1 3 (by decide +kernel) ct000xxyyllrrllProof ct000xxyyllrrlrProof

private theorem ct000xxyyllrrrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 1 4) 0 4 (by decide +kernel) ct000xxyyllrrrlProof ct000xxyyllrrrrProof

private theorem ct000xxyyllrrProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4) 1 4 (by decide +kernel) ct000xxyyllrrlProof ct000xxyyllrrrProof

private theorem ct000xxyyllrProof : Seen false ((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4) :=
  seen_bis false ((((rootSlice false false false .xxyy).lower).sub 3 0).sub 0 4) 2 4 (by decide +kernel) ct000xxyyllrlProof ct000xxyyllrrProof

private theorem ct000xxyyllProof : Seen false (((rootSlice false false false .xxyy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false false false .xxyy).lower).sub 3 0) 0 4 (by decide +kernel) ct000xxyylllProof ct000xxyyllrProof

private theorem ct000xxyylrllllrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0).sub 0 4) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0).sub 0 4) (by decide +kernel) ct000xxyylrllllrlProof ct000xxyylrllllrrProof

private theorem ct000xxyylrllllProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 2 0) 0 4 (by decide +kernel) ct000xxyylrlllllProof ct000xxyylrllllrProof

private theorem ct000xxyylrlllrlllProof : Seen false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 4 1) :=
  seen_bis false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 4 1) 2 4 (by decide +kernel) ct000xxyylrlllrllllProof ct000xxyylrlllrlllrProof

private theorem ct000xxyylrlllrllrProof : Seen false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 1 4) :=
  seen_bis false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower).sub 1 4) 1 2 (by decide +kernel) ct000xxyylrlllrllrlProof ct000xxyylrlllrllrrProof

private theorem ct000xxyylrlllrllProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower) :=
  seen_bis false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2).lower) 1 4 (by decide +kernel) ct000xxyylrlllrlllProof ct000xxyylrlllrllrProof

private theorem ct000xxyylrlllrlProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 3 2) (by decide +kernel) ct000xxyylrlllrllProof ct000xxyylrlllrlrProof

private theorem ct000xxyylrlllrrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 2 3) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2).sub 2 3) (by decide +kernel) ct000xxyylrlllrrlProof ct000xxyylrlllrrrProof

private theorem ct000xxyylrlllrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0).sub 0 2) 2 3 (by decide +kernel) ct000xxyylrlllrlProof ct000xxyylrlllrrProof

private theorem ct000xxyylrlllProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 1 0) 0 2 (by decide +kernel) ct000xxyylrllllProof ct000xxyylrlllrProof

private theorem ct000xxyylrllrlProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1).sub 3 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1).sub 3 2) 0 4 (by decide +kernel) ct000xxyylrllrllProof ct000xxyylrllrlrProof

private theorem ct000xxyylrllrrProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1).sub 2 3) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1).sub 2 3) 3 4 (by decide +kernel) ct000xxyylrllrrlProof ct000xxyylrllrrrProof

private theorem ct000xxyylrllrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 1) 2 3 (by decide +kernel) ct000xxyylrllrlProof ct000xxyylrllrrProof

private theorem ct000xxyylrllProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2) 0 1 (by decide +kernel) ct000xxyylrlllProof ct000xxyylrllrProof

private theorem ct000xxyylrlrllrlrProof : Seen false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4).lower).sub 3 4) :=
  seen_bis false ((((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4).lower).sub 3 4) 0 4 (by decide +kernel) ct000xxyylrlrllrlrlProof ct000xxyylrlrllrlrrProof

private theorem ct000xxyylrlrllrlProof : Seen false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4).lower) :=
  seen_bis false (((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4).lower) 3 4 (by decide +kernel) ct000xxyylrlrllrllProof ct000xxyylrlrllrlrProof

private theorem ct000xxyylrlrllrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0).sub 0 4) (by decide +kernel) ct000xxyylrlrllrlProof ct000xxyylrlrllrrProof

private theorem ct000xxyylrlrllProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1).sub 1 0) 0 4 (by decide +kernel) ct000xxyylrlrlllProof ct000xxyylrlrllrProof

private theorem ct000xxyylrlrlProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1) 0 1 (by decide +kernel) ct000xxyylrlrllProof ct000xxyylrlrlrProof

private theorem ct000xxyylrlrrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4) 0 4 (by decide +kernel) ct000xxyylrlrrlProof ct000xxyylrlrrrProof

private theorem ct000xxyylrlrProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4) 1 4 (by decide +kernel) ct000xxyylrlrlProof ct000xxyylrlrrProof

private theorem ct000xxyylrlProof : Seen false ((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1) :=
  seen_bis false ((((rootSlice false false false .xxyy).lower).sub 0 3).sub 3 1) 2 4 (by decide +kernel) ct000xxyylrllProof ct000xxyylrlrProof

private theorem ct000xxyylrrlrlrProof : Seen false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4) :=
  seen_half false ((((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4) (by decide +kernel) ct000xxyylrrlrlrlProof ct000xxyylrrlrlrrProof

private theorem ct000xxyylrrlrlProof : Seen false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2) 1 4 (by decide +kernel) ct000xxyylrrlrllProof ct000xxyylrrlrlrProof

private theorem ct000xxyylrrlrProof : Seen false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4) :=
  seen_bis false ((((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4) 2 3 (by decide +kernel) ct000xxyylrrlrlProof ct000xxyylrrlrrProof

private theorem ct000xxyylrrlProof : Seen false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2) 0 4 (by decide +kernel) ct000xxyylrrllProof ct000xxyylrrlrProof

private theorem ct000xxyylrrProof : Seen false ((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3) :=
  seen_bis false ((((rootSlice false false false .xxyy).lower).sub 0 3).sub 1 3) 2 3 (by decide +kernel) ct000xxyylrrlProof ct000xxyylrrrProof

private theorem ct000xxyylrProof : Seen false (((rootSlice false false false .xxyy).lower).sub 0 3) :=
  seen_bis false (((rootSlice false false false .xxyy).lower).sub 0 3) 1 3 (by decide +kernel) ct000xxyylrlProof ct000xxyylrrProof

private theorem ct000xxyylProof : Seen false ((rootSlice false false false .xxyy).lower) :=
  seen_bis false ((rootSlice false false false .xxyy).lower) 0 3 (by decide +kernel) ct000xxyyllProof ct000xxyylrProof

private theorem ct000xxyyrllrlllProof : Seen false ((((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0).sub 4 2) :=
  seen_half false ((((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0).sub 4 2) (by decide +kernel) ct000xxyyrllrllllProof ct000xxyyrllrlllrProof

private theorem ct000xxyyrllrllProof : Seen false (((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0) :=
  seen_bis false (((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1).sub 1 0) 2 4 (by decide +kernel) ct000xxyyrllrlllProof ct000xxyyrllrllrProof

private theorem ct000xxyyrllrlProof : Seen false ((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1) :=
  seen_bis false ((((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2).sub 3 1) 0 1 (by decide +kernel) ct000xxyyrllrllProof ct000xxyyrllrlrProof

private theorem ct000xxyyrllrProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0).sub 0 2) 1 3 (by decide +kernel) ct000xxyyrllrlProof ct000xxyyrllrrProof

private theorem ct000xxyyrllProof : Seen false ((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0) :=
  seen_bis false ((((rootSlice false false false .xxyy).upper).sub 3 0).sub 4 0) 0 2 (by decide +kernel) ct000xxyyrlllProof ct000xxyyrllrProof

private theorem ct000xxyyrlrlProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4).sub 4 3) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4).sub 4 3) 1 3 (by decide +kernel) ct000xxyyrlrllProof ct000xxyyrlrlrProof

private theorem ct000xxyyrlrrProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4).sub 3 4) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4).sub 3 4) 1 4 (by decide +kernel) ct000xxyyrlrrlProof ct000xxyyrlrrrProof

private theorem ct000xxyyrlrProof : Seen false ((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4) :=
  seen_bis false ((((rootSlice false false false .xxyy).upper).sub 3 0).sub 0 4) 3 4 (by decide +kernel) ct000xxyyrlrlProof ct000xxyyrlrrProof

private theorem ct000xxyyrlProof : Seen false (((rootSlice false false false .xxyy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false false false .xxyy).upper).sub 3 0) 0 4 (by decide +kernel) ct000xxyyrllProof ct000xxyyrlrProof

private theorem ct000xxyyrrllProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 4 0) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 4 0) 0 1 (by decide +kernel) ct000xxyyrrlllProof ct000xxyyrrllrProof

private theorem ct000xxyyrrlrrrProof : Seen false (((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4).sub 0 2) :=
  seen_bis false (((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4).sub 0 2) 2 4 (by decide +kernel) ct000xxyyrrlrrrlProof ct000xxyyrrlrrrrProof

private theorem ct000xxyyrrlrrProof : Seen false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4) 0 2 (by decide +kernel) ct000xxyyrrlrrlProof ct000xxyyrrlrrrProof

private theorem ct000xxyyrrlrProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4) 1 4 (by decide +kernel) ct000xxyyrrlrlProof ct000xxyyrrlrrProof

private theorem ct000xxyyrrlProof : Seen false ((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1) :=
  seen_bis false ((((rootSlice false false false .xxyy).upper).sub 0 3).sub 3 1) 0 4 (by decide +kernel) ct000xxyyrrllProof ct000xxyyrrlrProof

private theorem ct000xxyyrrrlrProof : Seen false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2).sub 0 4) :=
  seen_bis false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2).sub 0 4) 0 2 (by decide +kernel) ct000xxyyrrrlrlProof ct000xxyyrrrlrrProof

private theorem ct000xxyyrrrlProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2) 0 4 (by decide +kernel) ct000xxyyrrrllProof ct000xxyyrrrlrProof

private theorem ct000xxyyrrrrrProof : Seen false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 2 3).sub 0 1) :=
  seen_bis false ((((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 2 3).sub 0 1) 0 1 (by decide +kernel) ct000xxyyrrrrrlProof ct000xxyyrrrrrrProof

private theorem ct000xxyyrrrrProof : Seen false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 2 3) :=
  seen_bis false (((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3).sub 2 3) 0 1 (by decide +kernel) ct000xxyyrrrrlProof ct000xxyyrrrrrProof

private theorem ct000xxyyrrrProof : Seen false ((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3) :=
  seen_bis false ((((rootSlice false false false .xxyy).upper).sub 0 3).sub 1 3) 2 3 (by decide +kernel) ct000xxyyrrrlProof ct000xxyyrrrrProof

private theorem ct000xxyyrrProof : Seen false (((rootSlice false false false .xxyy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false false false .xxyy).upper).sub 0 3) 1 3 (by decide +kernel) ct000xxyyrrlProof ct000xxyyrrrProof

private theorem ct000xxyyrProof : Seen false ((rootSlice false false false .xxyy).upper) :=
  seen_bis false ((rootSlice false false false .xxyy).upper) 0 3 (by decide +kernel) ct000xxyyrlProof ct000xxyyrrProof

theorem ct000xxyyProof : Seen false (rootSlice false false false .xxyy) :=
  seen_half false (rootSlice false false false .xxyy) (by decide +kernel) ct000xxyylProof ct000xxyyrProof

private theorem ct000xyxyllProof : Seen false (((rootSlice false false false .xyxy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false false false .xyxy).lower).sub 3 0) 2 4 (by decide +kernel) ct000xyxylllProof ct000xyxyllrProof

private theorem ct000xyxylrProof : Seen false (((rootSlice false false false .xyxy).lower).sub 0 3) :=
  seen_bis false (((rootSlice false false false .xyxy).lower).sub 0 3) 1 3 (by decide +kernel) ct000xyxylrlProof ct000xyxylrrProof

private theorem ct000xyxylProof : Seen false ((rootSlice false false false .xyxy).lower) :=
  seen_bis false ((rootSlice false false false .xyxy).lower) 0 3 (by decide +kernel) ct000xyxyllProof ct000xyxylrProof

private theorem ct000xyxyrlrrrllProof : Seen false ((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 1 0) :=
  seen_half false ((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 1 0) (by decide +kernel) ct000xyxyrlrrrlllProof ct000xyxyrlrrrllrProof

private theorem ct000xyxyrlrrrlrrrrlProof : Seen false ((((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3).sub 3 1) :=
  seen_bis false ((((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3).sub 3 1) 0 1 (by decide +kernel) ct000xyxyrlrrrlrrrrllProof ct000xyxyrlrrrlrrrrlrProof

private theorem ct000xyxyrlrrrlrrrrProof : Seen false (((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3) :=
  seen_bis false (((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3).sub 0 3) 1 3 (by decide +kernel) ct000xyxyrlrrrlrrrrlProof ct000xyxyrlrrrlrrrrrProof

private theorem ct000xyxyrlrrrlrrrProof : Seen false ((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3) :=
  seen_bis false ((((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper).sub 1 3) 0 3 (by decide +kernel) ct000xyxyrlrrrlrrrlProof ct000xyxyrlrrrlrrrrProof

private theorem ct000xyxyrlrrrlrrProof : Seen false (((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper) :=
  seen_bis false (((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1).upper) 1 3 (by decide +kernel) ct000xyxyrlrrrlrrlProof ct000xyxyrlrrrlrrrProof

private theorem ct000xyxyrlrrrlrProof : Seen false ((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1) :=
  seen_half false ((((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1).sub 0 1) (by decide +kernel) ct000xyxyrlrrrlrlProof ct000xyxyrlrrrlrrProof

private theorem ct000xyxyrlrrrlProof : Seen false (((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1) :=
  seen_bis false (((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1).sub 3 1) 0 1 (by decide +kernel) ct000xyxyrlrrrllProof ct000xyxyrlrrrlrProof

private theorem ct000xyxyrlrrrProof : Seen false ((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1) :=
  seen_bis false ((((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4).sub 0 1) 1 3 (by decide +kernel) ct000xyxyrlrrrlProof ct000xyxyrlrrrrProof

private theorem ct000xyxyrlrrProof : Seen false (((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4) :=
  seen_bis false (((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4).sub 1 4) 0 1 (by decide +kernel) ct000xyxyrlrrlProof ct000xyxyrlrrrProof

private theorem ct000xyxyrlrProof : Seen false ((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4) :=
  seen_bis false ((((rootSlice false false false .xyxy).upper).sub 3 0).sub 0 4) 1 4 (by decide +kernel) ct000xyxyrlrlProof ct000xyxyrlrrProof

private theorem ct000xyxyrlProof : Seen false (((rootSlice false false false .xyxy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false false false .xyxy).upper).sub 3 0) 0 4 (by decide +kernel) ct000xyxyrllProof ct000xyxyrlrProof

private theorem ct000xyxyrrrrrProof : Seen false ((((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 0 1) :=
  seen_bis false ((((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 0 1) 0 1 (by decide +kernel) ct000xyxyrrrrrlProof ct000xyxyrrrrrrProof

private theorem ct000xyxyrrrrProof : Seen false (((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3) :=
  seen_bis false (((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3) 0 1 (by decide +kernel) ct000xyxyrrrrlProof ct000xyxyrrrrrProof

private theorem ct000xyxyrrrProof : Seen false ((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4) :=
  seen_bis false ((((rootSlice false false false .xyxy).upper).sub 0 3).sub 2 4) 1 3 (by decide +kernel) ct000xyxyrrrlProof ct000xyxyrrrrProof

private theorem ct000xyxyrrProof : Seen false (((rootSlice false false false .xyxy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false false false .xyxy).upper).sub 0 3) 2 4 (by decide +kernel) ct000xyxyrrlProof ct000xyxyrrrProof

private theorem ct000xyxyrProof : Seen false ((rootSlice false false false .xyxy).upper) :=
  seen_bis false ((rootSlice false false false .xyxy).upper) 0 3 (by decide +kernel) ct000xyxyrlProof ct000xyxyrrProof

theorem ct000xyxyProof : Seen false (rootSlice false false false .xyxy) :=
  seen_half false (rootSlice false false false .xyxy) (by decide +kernel) ct000xyxylProof ct000xyxyrProof

private theorem ct000xyyxrrrrlProof : Seen false ((((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1).sub 1 0) :=
  seen_bis false ((((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1).sub 1 0) 0 1 (by decide +kernel) ct000xyyxrrrrllProof ct000xyyxrrrrlrProof

private theorem ct000xyyxrrrrProof : Seen false (((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1) :=
  seen_bis false (((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4).sub 0 1) 0 1 (by decide +kernel) ct000xyyxrrrrlProof ct000xyyxrrrrrProof

private theorem ct000xyyxrrrProof : Seen false ((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4) :=
  seen_bis false ((((rootSlice false false false .xyyx).upper).sub 0 4).sub 1 4) 0 1 (by decide +kernel) ct000xyyxrrrlProof ct000xyyxrrrrProof

private theorem ct000xyyxrrProof : Seen false (((rootSlice false false false .xyyx).upper).sub 0 4) :=
  seen_bis false (((rootSlice false false false .xyyx).upper).sub 0 4) 1 4 (by decide +kernel) ct000xyyxrrlProof ct000xyyxrrrProof

private theorem ct000xyyxrProof : Seen false ((rootSlice false false false .xyyx).upper) :=
  seen_bis false ((rootSlice false false false .xyyx).upper) 0 4 (by decide +kernel) ct000xyyxrlProof ct000xyyxrrProof

theorem ct000xyyxProof : Seen false (rootSlice false false false .xyyx) :=
  seen_half false (rootSlice false false false .xyyx) (by decide +kernel) ct000xyyxlProof ct000xyyxrProof

private theorem ct000yxxyllProof : Seen false (((rootSlice false false false .yxxy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false false false .yxxy).lower).sub 3 0) 1 4 (by decide +kernel) ct000yxxylllProof ct000yxxyllrProof

private theorem ct000yxxylProof : Seen false ((rootSlice false false false .yxxy).lower) :=
  seen_bis false ((rootSlice false false false .yxxy).lower) 0 3 (by decide +kernel) ct000yxxyllProof ct000yxxylrProof

private theorem ct000yxxyrProof : Seen false ((rootSlice false false false .yxxy).upper) :=
  seen_bis false ((rootSlice false false false .yxxy).upper) 0 3 (by decide +kernel) ct000yxxyrlProof ct000yxxyrrProof

theorem ct000yxxyProof : Seen false (rootSlice false false false .yxxy) :=
  seen_half false (rootSlice false false false .yxxy) (by decide +kernel) ct000yxxylProof ct000yxxyrProof

theorem ct000yxyxProof : Seen false (rootSlice false false false .yxyx) :=
  seen_half false (rootSlice false false false .yxyx) (by decide +kernel) ct000yxyxlProof ct000yxyxrProof

private theorem ct001xxyylProof : Seen false ((rootSlice false false true .xxyy).lower) :=
  seen_bis false ((rootSlice false false true .xxyy).lower) 0 3 (by decide +kernel) ct001xxyyllProof ct001xxyylrProof

private theorem ct001xxyyrlrlllProof : Seen false (((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0).sub 3 2) :=
  seen_bis false (((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0).sub 3 2) 0 1 (by decide +kernel) ct001xxyyrlrllllProof ct001xxyyrlrlllrProof

private theorem ct001xxyyrlrllProof : Seen false ((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0) :=
  seen_bis false ((((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0).sub 1 0) 2 3 (by decide +kernel) ct001xxyyrlrlllProof ct001xxyyrlrllrProof

private theorem ct001xxyyrlrlProof : Seen false (((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0) :=
  seen_bis false (((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2).sub 4 0) 0 1 (by decide +kernel) ct001xxyyrlrllProof ct001xxyyrlrlrProof

private theorem ct001xxyyrlrProof : Seen false ((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2) :=
  seen_bis false ((((rootSlice false false true .xxyy).upper).sub 3 0).sub 0 2) 0 4 (by decide +kernel) ct001xxyyrlrlProof ct001xxyyrlrrProof

private theorem ct001xxyyrlProof : Seen false (((rootSlice false false true .xxyy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false false true .xxyy).upper).sub 3 0) 0 2 (by decide +kernel) ct001xxyyrllProof ct001xxyyrlrProof

private theorem ct001xxyyrProof : Seen false ((rootSlice false false true .xxyy).upper) :=
  seen_bis false ((rootSlice false false true .xxyy).upper) 0 3 (by decide +kernel) ct001xxyyrlProof ct001xxyyrrProof

theorem ct001xxyyProof : Seen false (rootSlice false false true .xxyy) :=
  seen_half false (rootSlice false false true .xxyy) (by decide +kernel) ct001xxyylProof ct001xxyyrProof

private theorem ct001xyxylrProof : Seen false (((rootSlice false false true .xyxy).lower).sub 2 4) :=
  seen_bis false (((rootSlice false false true .xyxy).lower).sub 2 4) 3 4 (by decide +kernel) ct001xyxylrlProof ct001xyxylrrProof

private theorem ct001xyxylProof : Seen false ((rootSlice false false true .xyxy).lower) :=
  seen_bis false ((rootSlice false false true .xyxy).lower) 2 4 (by decide +kernel) ct001xyxyllProof ct001xyxylrProof

theorem ct001xyxyProof : Seen false (rootSlice false false true .xyxy) :=
  seen_half false (rootSlice false false true .xyxy) (by decide +kernel) ct001xyxylProof ct001xyxyrProof

theorem ct001xyyxProof : Seen false (rootSlice false false true .xyyx) :=
  seen_half false (rootSlice false false true .xyyx) (by decide +kernel) ct001xyyxlProof ct001xyyxrProof

private theorem ct001yxxyllrrrProof : Seen false ((((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4).sub 0 4) :=
  seen_bis false ((((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4).sub 0 4) 0 2 (by decide +kernel) ct001yxxyllrrrlProof ct001yxxyllrrrrProof

private theorem ct001yxxyllrrProof : Seen false (((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4) :=
  seen_bis false (((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4).sub 2 4) 0 4 (by decide +kernel) ct001yxxyllrrlProof ct001yxxyllrrrProof

private theorem ct001yxxyllrProof : Seen false ((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4) :=
  seen_bis false ((((rootSlice false false true .yxxy).lower).sub 3 0).sub 1 4) 2 4 (by decide +kernel) ct001yxxyllrlProof ct001yxxyllrrProof

private theorem ct001yxxyllProof : Seen false (((rootSlice false false true .yxxy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false false true .yxxy).lower).sub 3 0) 1 4 (by decide +kernel) ct001yxxylllProof ct001yxxyllrProof

private theorem ct001yxxylrrProof : Seen false ((((rootSlice false false true .yxxy).lower).sub 0 3).sub 1 4) :=
  seen_bis false ((((rootSlice false false true .yxxy).lower).sub 0 3).sub 1 4) 2 4 (by decide +kernel) ct001yxxylrrlProof ct001yxxylrrrProof

private theorem ct001yxxylrProof : Seen false (((rootSlice false false true .yxxy).lower).sub 0 3) :=
  seen_bis false (((rootSlice false false true .yxxy).lower).sub 0 3) 1 4 (by decide +kernel) ct001yxxylrlProof ct001yxxylrrProof

private theorem ct001yxxylProof : Seen false ((rootSlice false false true .yxxy).lower) :=
  seen_bis false ((rootSlice false false true .yxxy).lower) 0 3 (by decide +kernel) ct001yxxyllProof ct001yxxylrProof

private theorem ct001yxxyrlProof : Seen false (((rootSlice false false true .yxxy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false false true .yxxy).upper).sub 3 0) 1 2 (by decide +kernel) ct001yxxyrllProof ct001yxxyrlrProof

private theorem ct001yxxyrrProof : Seen false (((rootSlice false false true .yxxy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false false true .yxxy).upper).sub 0 3) 1 2 (by decide +kernel) ct001yxxyrrlProof ct001yxxyrrrProof

private theorem ct001yxxyrProof : Seen false ((rootSlice false false true .yxxy).upper) :=
  seen_bis false ((rootSlice false false true .yxxy).upper) 0 3 (by decide +kernel) ct001yxxyrlProof ct001yxxyrrProof

theorem ct001yxxyProof : Seen false (rootSlice false false true .yxxy) :=
  seen_half false (rootSlice false false true .yxxy) (by decide +kernel) ct001yxxylProof ct001yxxyrProof

private theorem ct001yxyxrlProof : Seen false (((rootSlice false false true .yxyx).upper).sub 3 1) :=
  seen_bis false (((rootSlice false false true .yxyx).upper).sub 3 1) 1 2 (by decide +kernel) ct001yxyxrllProof ct001yxyxrlrProof

private theorem ct001yxyxrProof : Seen false ((rootSlice false false true .yxyx).upper) :=
  seen_bis false ((rootSlice false false true .yxyx).upper) 1 3 (by decide +kernel) ct001yxyxrlProof ct001yxyxrrProof

theorem ct001yxyxProof : Seen false (rootSlice false false true .yxyx) :=
  seen_half false (rootSlice false false true .yxyx) (by decide +kernel) ct001yxyxlProof ct001yxyxrProof

private theorem ct001yyxxrProof : Seen false ((rootSlice false false true .yyxx).upper) :=
  seen_bis false ((rootSlice false false true .yyxx).upper) 1 3 (by decide +kernel) ct001yyxxrlProof ct001yyxxrrProof

theorem ct001yyxxProof : Seen false (rootSlice false false true .yyxx) :=
  seen_half false (rootSlice false false true .yyxx) (by decide +kernel) ct001yyxxlProof ct001yyxxrProof

private theorem ct010xxyyllllllrlrrProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower).sub 1 2).sub 1 2) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower).sub 1 2).sub 1 2) 1 2 (by decide +kernel) ct010xxyyllllllrlrrlProof ct010xxyyllllllrlrrrProof

private theorem ct010xxyyllllllrlrProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower).sub 1 2) :=
  seen_bis false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower).sub 1 2) 1 2 (by decide +kernel) ct010xxyyllllllrlrlProof ct010xxyyllllllrlrrProof

private theorem ct010xxyyllllllrlProof : Seen false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower) :=
  seen_bis false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3).lower) 1 2 (by decide +kernel) ct010xxyyllllllrllProof ct010xxyyllllllrlrProof

private theorem ct010xxyyllllllrProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0).sub 0 3) (by decide +kernel) ct010xxyyllllllrlProof ct010xxyyllllllrrProof

private theorem ct010xxyyllllllProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 1 0) 0 3 (by decide +kernel) ct010xxyylllllllProof ct010xxyyllllllrProof

private theorem ct010xxyylllllrrlrrProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower).sub 0 2).sub 0 2) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower).sub 0 2).sub 0 2) 0 2 (by decide +kernel) ct010xxyylllllrrlrrlProof ct010xxyylllllrrlrrrProof

private theorem ct010xxyylllllrrlrProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower).sub 0 2) :=
  seen_bis false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower).sub 0 2) 0 2 (by decide +kernel) ct010xxyylllllrrlrlProof ct010xxyylllllrrlrrProof

private theorem ct010xxyylllllrrlProof : Seen false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower) :=
  seen_bis false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2).lower) 0 2 (by decide +kernel) ct010xxyylllllrrllProof ct010xxyylllllrrlrProof

private theorem ct010xxyylllllrrProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1).sub 1 2) (by decide +kernel) ct010xxyylllllrrlProof ct010xxyylllllrrrProof

private theorem ct010xxyylllllrProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0).sub 0 1) 1 2 (by decide +kernel) ct010xxyylllllrlProof ct010xxyylllllrrProof

private theorem ct010xxyylllllProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 2 0) 0 1 (by decide +kernel) ct010xxyyllllllProof ct010xxyylllllrProof

private theorem ct010xxyyllllrProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 0 2) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2).sub 0 2) 2 4 (by decide +kernel) ct010xxyyllllrlProof ct010xxyyllllrrProof

private theorem ct010xxyyllllProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0).sub 3 2) 0 2 (by decide +kernel) ct010xxyylllllProof ct010xxyyllllrProof

private theorem ct010xxyylllProof : Seen false ((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0) :=
  seen_bis false ((((rootSlice false true false .xxyy).lower).sub 3 0).sub 4 0) 2 3 (by decide +kernel) ct010xxyyllllProof ct010xxyylllrProof

private theorem ct010xxyyllrlllrlrrrProof : Seen false ((((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4).sub 1 4).sub 1 4) :=
  seen_bis false ((((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4).sub 1 4).sub 1 4) 1 4 (by decide +kernel) ct010xxyyllrlllrlrrrlProof ct010xxyyllrlllrlrrrrProof

private theorem ct010xxyyllrlllrlrrProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4).sub 1 4) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4).sub 1 4) 1 4 (by decide +kernel) ct010xxyyllrlllrlrrlProof ct010xxyyllrlllrlrrrProof

private theorem ct010xxyyllrlllrlrProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4) :=
  seen_bis false ((((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower).sub 1 4) 1 4 (by decide +kernel) ct010xxyyllrlllrlrlProof ct010xxyyllrlllrlrrProof

private theorem ct010xxyyllrlllrlProof : Seen false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower) :=
  seen_bis false (((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2).lower) 1 4 (by decide +kernel) ct010xxyyllrlllrllProof ct010xxyyllrlllrlrProof

private theorem ct010xxyyllrlllrProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1).sub 0 2) (by decide +kernel) ct010xxyyllrlllrlProof ct010xxyyllrlllrrProof

private theorem ct010xxyyllrlllProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2).sub 4 1) 0 2 (by decide +kernel) ct010xxyyllrllllProof ct010xxyyllrlllrProof

private theorem ct010xxyyllrllProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2).sub 3 2) 1 4 (by decide +kernel) ct010xxyyllrlllProof ct010xxyyllrllrProof

private theorem ct010xxyyllrlProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 4 2) 2 3 (by decide +kernel) ct010xxyyllrllProof ct010xxyyllrlrProof

private theorem ct010xxyyllrrrProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4).sub 1 4) 0 4 (by decide +kernel) ct010xxyyllrrrlProof ct010xxyyllrrrrProof

private theorem ct010xxyyllrrProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4).sub 2 4) 1 4 (by decide +kernel) ct010xxyyllrrlProof ct010xxyyllrrrProof

private theorem ct010xxyyllrProof : Seen false ((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4) :=
  seen_bis false ((((rootSlice false true false .xxyy).lower).sub 3 0).sub 0 4) 2 4 (by decide +kernel) ct010xxyyllrlProof ct010xxyyllrrProof

private theorem ct010xxyyllProof : Seen false (((rootSlice false true false .xxyy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false true false .xxyy).lower).sub 3 0) 0 4 (by decide +kernel) ct010xxyylllProof ct010xxyyllrProof

private theorem ct010xxyylrlllrProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 2 0).sub 0 4) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 2 0).sub 0 4) 3 4 (by decide +kernel) ct010xxyylrlllrlProof ct010xxyylrlllrrProof

private theorem ct010xxyylrlllProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 2 0) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 2 0) 0 4 (by decide +kernel) ct010xxyylrllllProof ct010xxyylrlllrProof

private theorem ct010xxyylrllrlProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 3 2) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 3 2) 0 2 (by decide +kernel) ct010xxyylrllrllProof ct010xxyylrllrlrProof

private theorem ct010xxyylrllrrrProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 2 3).sub 3 4) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 2 3).sub 3 4) (by decide +kernel) ct010xxyylrllrrrlProof ct010xxyylrllrrrrProof

private theorem ct010xxyylrllrrProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 2 3) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2).sub 2 3) 3 4 (by decide +kernel) ct010xxyylrllrrlProof ct010xxyylrllrrrProof

private theorem ct010xxyylrllrProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2).sub 0 2) 2 3 (by decide +kernel) ct010xxyylrllrlProof ct010xxyylrllrrProof

private theorem ct010xxyylrllProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 4 2) 0 2 (by decide +kernel) ct010xxyylrlllProof ct010xxyylrllrProof

private theorem ct010xxyylrlrlProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 4 1) 0 2 (by decide +kernel) ct010xxyylrlrllProof ct010xxyylrlrlrProof

private theorem ct010xxyylrlrrllrlrrrProof : Seen false (((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3).sub 0 3).sub 1 3) :=
  seen_bis false (((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3).sub 0 3).sub 1 3) 0 3 (by decide +kernel) ct010xxyylrlrrllrlrrrlProof ct010xxyylrlrrllrlrrrrProof

private theorem ct010xxyylrlrrllrlrrProof : Seen false ((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3).sub 0 3) :=
  seen_bis false ((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3).sub 0 3) 1 3 (by decide +kernel) ct010xxyylrlrrllrlrrlProof ct010xxyylrlrrllrlrrrProof

private theorem ct010xxyylrlrrllrlrProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0).sub 0 3) 0 3 (by decide +kernel) ct010xxyylrlrrllrlrlProof ct010xxyylrlrrllrlrrProof

private theorem ct010xxyylrlrrllrlProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0) :=
  seen_bis false ((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 1 0) 0 3 (by decide +kernel) ct010xxyylrlrrllrllProof ct010xxyylrlrrllrlrProof

private theorem ct010xxyylrlrrllrrlrlProof : Seen false (((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0).sub 0 3).sub 3 0) :=
  seen_bis false (((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0).sub 0 3).sub 3 0) 0 3 (by decide +kernel) ct010xxyylrlrrllrrlrllProof ct010xxyylrlrrllrrlrlrProof

private theorem ct010xxyylrlrrllrrlrProof : Seen false ((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0).sub 0 3) :=
  seen_bis false ((((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0).sub 0 3) 0 3 (by decide +kernel) ct010xxyylrlrrllrrlrlProof ct010xxyylrlrrllrrlrrProof

private theorem ct010xxyylrlrrllrrlProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 1 0) 0 3 (by decide +kernel) ct010xxyylrlrrllrrllProof ct010xxyylrlrrllrrlrProof

private theorem ct010xxyylrlrrllrrrProof : Seen false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 0 1) :=
  seen_bis false (((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1).sub 0 1) 0 1 (by decide +kernel) ct010xxyylrlrrllrrrlProof ct010xxyylrlrrllrrrrProof

private theorem ct010xxyylrlrrllrrProof : Seen false ((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1) :=
  seen_bis false ((((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper).sub 0 1) 0 1 (by decide +kernel) ct010xxyylrlrrllrrlProof ct010xxyylrlrrllrrrProof

private theorem ct010xxyylrlrrllrProof : Seen false (((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper) :=
  seen_bis false (((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0).upper) 0 1 (by decide +kernel) ct010xxyylrlrrllrlProof ct010xxyylrlrrllrrProof

private theorem ct010xxyylrlrrllProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0).sub 4 0) (by decide +kernel) ct010xxyylrlrrlllProof ct010xxyylrlrrllrProof

private theorem ct010xxyylrlrrlProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4).sub 4 0) 0 4 (by decide +kernel) ct010xxyylrlrrllProof ct010xxyylrlrrlrProof

private theorem ct010xxyylrlrrProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4).sub 1 4) 0 4 (by decide +kernel) ct010xxyylrlrrlProof ct010xxyylrlrrrProof

private theorem ct010xxyylrlrProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1).sub 2 4) 1 4 (by decide +kernel) ct010xxyylrlrlProof ct010xxyylrlrrProof

private theorem ct010xxyylrlProof : Seen false ((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1) :=
  seen_bis false ((((rootSlice false true false .xxyy).lower).sub 0 3).sub 3 1) 2 4 (by decide +kernel) ct010xxyylrllProof ct010xxyylrlrProof

private theorem ct010xxyylrrllllProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0).sub 3 2).sub 4 2) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0).sub 3 2).sub 4 2) (by decide +kernel) ct010xxyylrrlllllProof ct010xxyylrrllllrProof

private theorem ct010xxyylrrlllProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0).sub 3 2) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0).sub 3 2) 2 4 (by decide +kernel) ct010xxyylrrllllProof ct010xxyylrrlllrProof

private theorem ct010xxyylrrllProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 4 0) 2 3 (by decide +kernel) ct010xxyylrrlllProof ct010xxyylrrllrProof

private theorem ct010xxyylrrlrllProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 4 1) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 4 1) (by decide +kernel) ct010xxyylrrlrlllProof ct010xxyylrrlrllrProof

private theorem ct010xxyylrrlrlrProof : Seen false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4) :=
  seen_half false ((((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2).sub 1 4) (by decide +kernel) ct010xxyylrrlrlrlProof ct010xxyylrrlrlrrProof

private theorem ct010xxyylrrlrlProof : Seen false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2) :=
  seen_bis false (((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4).sub 3 2) 1 4 (by decide +kernel) ct010xxyylrrlrllProof ct010xxyylrrlrlrProof

private theorem ct010xxyylrrlrProof : Seen false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4) :=
  seen_bis false ((((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2).sub 0 4) 2 3 (by decide +kernel) ct010xxyylrrlrlProof ct010xxyylrrlrrProof

private theorem ct010xxyylrrlProof : Seen false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3).sub 3 2) 0 4 (by decide +kernel) ct010xxyylrrllProof ct010xxyylrrlrProof

private theorem ct010xxyylrrProof : Seen false ((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3) :=
  seen_bis false ((((rootSlice false true false .xxyy).lower).sub 0 3).sub 1 3) 2 3 (by decide +kernel) ct010xxyylrrlProof ct010xxyylrrrProof

private theorem ct010xxyylrProof : Seen false (((rootSlice false true false .xxyy).lower).sub 0 3) :=
  seen_bis false (((rootSlice false true false .xxyy).lower).sub 0 3) 1 3 (by decide +kernel) ct010xxyylrlProof ct010xxyylrrProof

private theorem ct010xxyylProof : Seen false ((rootSlice false true false .xxyy).lower) :=
  seen_bis false ((rootSlice false true false .xxyy).lower) 0 3 (by decide +kernel) ct010xxyyllProof ct010xxyylrProof

private theorem ct010xxyyrlProof : Seen false (((rootSlice false true false .xxyy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false true false .xxyy).upper).sub 3 0) 0 4 (by decide +kernel) ct010xxyyrllProof ct010xxyyrlrProof

private theorem ct010xxyyrrlrrProof : Seen false ((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4) :=
  seen_bis false ((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4).sub 1 4) 0 2 (by decide +kernel) ct010xxyyrrlrrlProof ct010xxyyrrlrrrProof

private theorem ct010xxyyrrlrProof : Seen false (((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4) :=
  seen_bis false (((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1).sub 0 4) 1 4 (by decide +kernel) ct010xxyyrrlrlProof ct010xxyyrrlrrProof

private theorem ct010xxyyrrlProof : Seen false ((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1) :=
  seen_bis false ((((rootSlice false true false .xxyy).upper).sub 0 3).sub 3 1) 0 4 (by decide +kernel) ct010xxyyrrllProof ct010xxyyrrlrProof

private theorem ct010xxyyrrrlrProof : Seen false ((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2).sub 0 4) :=
  seen_bis false ((((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2).sub 0 4) 0 2 (by decide +kernel) ct010xxyyrrrlrlProof ct010xxyyrrrlrrProof

private theorem ct010xxyyrrrlProof : Seen false (((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3).sub 3 2) 0 4 (by decide +kernel) ct010xxyyrrrllProof ct010xxyyrrrlrProof

private theorem ct010xxyyrrrProof : Seen false ((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3) :=
  seen_bis false ((((rootSlice false true false .xxyy).upper).sub 0 3).sub 1 3) 2 3 (by decide +kernel) ct010xxyyrrrlProof ct010xxyyrrrrProof

private theorem ct010xxyyrrProof : Seen false (((rootSlice false true false .xxyy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false true false .xxyy).upper).sub 0 3) 1 3 (by decide +kernel) ct010xxyyrrlProof ct010xxyyrrrProof

private theorem ct010xxyyrProof : Seen false ((rootSlice false true false .xxyy).upper) :=
  seen_bis false ((rootSlice false true false .xxyy).upper) 0 3 (by decide +kernel) ct010xxyyrlProof ct010xxyyrrProof

theorem ct010xxyyProof : Seen false (rootSlice false true false .xxyy) :=
  seen_half false (rootSlice false true false .xxyy) (by decide +kernel) ct010xxyylProof ct010xxyyrProof

private theorem ct010xyxyllProof : Seen false (((rootSlice false true false .xyxy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false true false .xyxy).lower).sub 3 0) 0 2 (by decide +kernel) ct010xyxylllProof ct010xyxyllrProof

private theorem ct010xyxylProof : Seen false ((rootSlice false true false .xyxy).lower) :=
  seen_bis false ((rootSlice false true false .xyxy).lower) 0 3 (by decide +kernel) ct010xyxyllProof ct010xyxylrProof

private theorem ct010xyxyrlrrrlProof : Seen false (((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 3 2) :=
  seen_bis false (((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 3 2) 2 3 (by decide +kernel) ct010xyxyrlrrrllProof ct010xyxyrlrrrlrProof

private theorem ct010xyxyrlrrrrrProof : Seen false ((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3).sub 1 3) :=
  seen_half false ((((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3).sub 1 3) (by decide +kernel) ct010xyxyrlrrrrrlProof ct010xyxyrlrrrrrrProof

private theorem ct010xyxyrlrrrrProof : Seen false (((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3) :=
  seen_bis false (((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4).sub 2 3) 1 3 (by decide +kernel) ct010xyxyrlrrrrlProof ct010xyxyrlrrrrrProof

private theorem ct010xyxyrlrrrProof : Seen false ((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4) :=
  seen_bis false ((((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4).sub 0 4) 2 3 (by decide +kernel) ct010xyxyrlrrrlProof ct010xyxyrlrrrrProof

private theorem ct010xyxyrlrrProof : Seen false (((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4) :=
  seen_bis false (((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2).sub 1 4) 0 4 (by decide +kernel) ct010xyxyrlrrlProof ct010xyxyrlrrrProof

private theorem ct010xyxyrlrProof : Seen false ((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2) :=
  seen_bis false ((((rootSlice false true false .xyxy).upper).sub 3 0).sub 0 2) 1 4 (by decide +kernel) ct010xyxyrlrlProof ct010xyxyrlrrProof

private theorem ct010xyxyrlProof : Seen false (((rootSlice false true false .xyxy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false true false .xyxy).upper).sub 3 0) 0 2 (by decide +kernel) ct010xyxyrllProof ct010xyxyrlrProof

private theorem ct010xyxyrrrrlProof : Seen false ((((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 2 0) :=
  seen_bis false ((((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3).sub 2 0) 0 1 (by decide +kernel) ct010xyxyrrrrllProof ct010xyxyrrrrlrProof

private theorem ct010xyxyrrrrProof : Seen false (((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3) :=
  seen_bis false (((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4).sub 1 3) 0 2 (by decide +kernel) ct010xyxyrrrrlProof ct010xyxyrrrrrProof

private theorem ct010xyxyrrrProof : Seen false ((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4) :=
  seen_bis false ((((rootSlice false true false .xyxy).upper).sub 0 3).sub 2 4) 1 3 (by decide +kernel) ct010xyxyrrrlProof ct010xyxyrrrrProof

private theorem ct010xyxyrrProof : Seen false (((rootSlice false true false .xyxy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false true false .xyxy).upper).sub 0 3) 2 4 (by decide +kernel) ct010xyxyrrlProof ct010xyxyrrrProof

private theorem ct010xyxyrProof : Seen false ((rootSlice false true false .xyxy).upper) :=
  seen_bis false ((rootSlice false true false .xyxy).upper) 0 3 (by decide +kernel) ct010xyxyrlProof ct010xyxyrrProof

theorem ct010xyxyProof : Seen false (rootSlice false true false .xyxy) :=
  seen_half false (rootSlice false true false .xyxy) (by decide +kernel) ct010xyxylProof ct010xyxyrProof

theorem ct010xyyxProof : Seen false (rootSlice false true false .xyyx) :=
  seen_half false (rootSlice false true false .xyyx) (by decide +kernel) ct010xyyxlProof ct010xyyxrProof

private theorem ct010yxxyllrrrlProof : Seen false (((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4).sub 2 1) :=
  seen_bis false (((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4).sub 2 1) 1 2 (by decide +kernel) ct010yxxyllrrrllProof ct010yxxyllrrrlrProof

private theorem ct010yxxyllrrrProof : Seen false ((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4) :=
  seen_bis false ((((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4).sub 3 4) 1 2 (by decide +kernel) ct010yxxyllrrrlProof ct010yxxyllrrrrProof

private theorem ct010yxxyllrrProof : Seen false (((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4) :=
  seen_bis false (((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2).sub 0 4) 3 4 (by decide +kernel) ct010yxxyllrrlProof ct010yxxyllrrrProof

private theorem ct010yxxyllrProof : Seen false ((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2) :=
  seen_bis false ((((rootSlice false true false .yxxy).lower).sub 3 0).sub 0 2) 0 4 (by decide +kernel) ct010yxxyllrlProof ct010yxxyllrrProof

private theorem ct010yxxyllProof : Seen false (((rootSlice false true false .yxxy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false true false .yxxy).lower).sub 3 0) 0 2 (by decide +kernel) ct010yxxylllProof ct010yxxyllrProof

private theorem ct010yxxylrProof : Seen false (((rootSlice false true false .yxxy).lower).sub 0 3) :=
  seen_bis false (((rootSlice false true false .yxxy).lower).sub 0 3) 0 3 (by decide +kernel) ct010yxxylrlProof ct010yxxylrrProof

private theorem ct010yxxylProof : Seen false ((rootSlice false true false .yxxy).lower) :=
  seen_bis false ((rootSlice false true false .yxxy).lower) 0 3 (by decide +kernel) ct010yxxyllProof ct010yxxylrProof

private theorem ct010yxxyrlrlrrrlrlProof : Seen false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower).sub 0 2).sub 3 2) :=
  seen_bis false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower).sub 0 2).sub 3 2) 1 4 (by decide +kernel) ct010yxxyrlrlrrrlrllProof ct010yxxyrlrlrrrlrlrProof

private theorem ct010yxxyrlrlrrrlrProof : Seen false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower).sub 0 2) :=
  seen_bis false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower).sub 0 2) 2 3 (by decide +kernel) ct010yxxyrlrlrrrlrlProof ct010yxxyrlrlrrrlrrProof

private theorem ct010yxxyrlrlrrrlProof : Seen false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2).lower) 0 2 (by decide +kernel) ct010yxxyrlrlrrrllProof ct010yxxyrlrlrrrlrProof

private theorem ct010yxxyrlrlrrrProof : Seen false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2) :=
  seen_half false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2).sub 1 2) (by decide +kernel) ct010yxxyrlrlrrrlProof ct010yxxyrlrlrrrrProof

private theorem ct010yxxyrlrlrrProof : Seen false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2) :=
  seen_bis false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2).sub 1 2) 1 2 (by decide +kernel) ct010yxxyrlrlrrlProof ct010yxxyrlrlrrrProof

private theorem ct010yxxyrlrlrProof : Seen false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2) :=
  seen_bis false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1).sub 1 2) 1 2 (by decide +kernel) ct010yxxyrlrlrlProof ct010yxxyrlrlrrProof

private theorem ct010yxxyrlrlProof : Seen false (((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1) :=
  seen_bis false (((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 2 1) 1 2 (by decide +kernel) ct010yxxyrlrllProof ct010yxxyrlrlrProof

private theorem ct010yxxyrlrrlrrlProof : Seen false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4).sub 3 4).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4).sub 3 4).lower) 0 1 (by decide +kernel) ct010yxxyrlrrlrrllProof ct010yxxyrlrrlrrlrProof

private theorem ct010yxxyrlrrlrrProof : Seen false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4).sub 3 4) :=
  seen_half false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4).sub 3 4) (by decide +kernel) ct010yxxyrlrrlrrlProof ct010yxxyrlrrlrrrProof

private theorem ct010yxxyrlrrlrProof : Seen false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4) :=
  seen_bis false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0).sub 1 4) 3 4 (by decide +kernel) ct010yxxyrlrrlrlProof ct010yxxyrlrrlrrProof

private theorem ct010yxxyrlrrlProof : Seen false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0) :=
  seen_bis false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 2 0) 1 4 (by decide +kernel) ct010yxxyrlrrllProof ct010yxxyrlrrlrProof

private theorem ct010yxxyrlrrrlrrllrrProof : Seen false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0).sub 0 2).sub 2 3) :=
  seen_bis false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0).sub 0 2).sub 2 3) 0 3 (by decide +kernel) ct010yxxyrlrrrlrrllrrlProof ct010yxxyrlrrrlrrllrrrProof

private theorem ct010yxxyrlrrrlrrllrProof : Seen false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0).sub 0 2) :=
  seen_bis false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0).sub 0 2) 2 3 (by decide +kernel) ct010yxxyrlrrrlrrllrlProof ct010yxxyrlrrrlrrllrrProof

private theorem ct010yxxyrlrrrlrrllProof : Seen false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0) :=
  seen_bis false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 2 0) 0 2 (by decide +kernel) ct010yxxyrlrrrlrrlllProof ct010yxxyrlrrrlrrllrProof

private theorem ct010yxxyrlrrrlrrlrrrProof : Seen false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2).sub 2 3).sub 0 3) :=
  seen_bis false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2).sub 2 3).sub 0 3) 2 3 (by decide +kernel) ct010yxxyrlrrrlrrlrrrlProof ct010yxxyrlrrrlrrlrrrrProof

private theorem ct010yxxyrlrrrlrrlrrProof : Seen false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2).sub 2 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2).sub 2 3) 0 3 (by decide +kernel) ct010yxxyrlrrrlrrlrrlProof ct010yxxyrlrrrlrrlrrrProof

private theorem ct010yxxyrlrrrlrrlrProof : Seen false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2) :=
  seen_bis false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0).sub 0 2) 2 3 (by decide +kernel) ct010yxxyrlrrrlrrlrlProof ct010yxxyrlrrrlrrlrrProof

private theorem ct010yxxyrlrrrlrrlProof : Seen false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0) :=
  seen_bis false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 2 0) 0 2 (by decide +kernel) ct010yxxyrlrrrlrrllProof ct010yxxyrlrrrlrrlrProof

private theorem ct010yxxyrlrrrlrrrrrrProof : Seen false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3).sub 0 3).sub 2 3) :=
  seen_bis false (((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3).sub 0 3).sub 2 3) 0 3 (by decide +kernel) ct010yxxyrlrrrlrrrrrrlProof ct010yxxyrlrrrlrrrrrrrProof

private theorem ct010yxxyrlrrrlrrrrrProof : Seen false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3).sub 0 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3).sub 0 3) 2 3 (by decide +kernel) ct010yxxyrlrrrlrrrrrlProof ct010yxxyrlrrrlrrrrrrProof

private theorem ct010yxxyrlrrrlrrrrProof : Seen false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3) :=
  seen_bis false (((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2).sub 2 3) 0 3 (by decide +kernel) ct010yxxyrlrrrlrrrrlProof ct010yxxyrlrrrlrrrrrProof

private theorem ct010yxxyrlrrrlrrrProof : Seen false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2) :=
  seen_bis false ((((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper).sub 0 2) 2 3 (by decide +kernel) ct010yxxyrlrrrlrrrlProof ct010yxxyrlrrrlrrrrProof

private theorem ct010yxxyrlrrrlrrProof : Seen false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper) :=
  seen_bis false (((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4).upper) 0 2 (by decide +kernel) ct010yxxyrlrrrlrrlProof ct010yxxyrlrrrlrrrProof

private theorem ct010yxxyrlrrrlrProof : Seen false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4) :=
  seen_half false ((((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2).sub 1 4) (by decide +kernel) ct010yxxyrlrrrlrlProof ct010yxxyrlrrrlrrProof

private theorem ct010yxxyrlrrrlProof : Seen false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2) :=
  seen_bis false (((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2).sub 3 2) 1 4 (by decide +kernel) ct010yxxyrlrrrllProof ct010yxxyrlrrrlrProof

private theorem ct010yxxyrlrrrProof : Seen false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2) :=
  seen_bis false ((((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2).sub 0 2) 2 3 (by decide +kernel) ct010yxxyrlrrrlProof ct010yxxyrlrrrrProof

private theorem ct010yxxyrlrrProof : Seen false (((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2) :=
  seen_bis false (((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4).sub 1 2) 0 2 (by decide +kernel) ct010yxxyrlrrlProof ct010yxxyrlrrrProof

private theorem ct010yxxyrlrProof : Seen false ((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4) :=
  seen_bis false ((((rootSlice false true false .yxxy).upper).sub 3 0).sub 0 4) 1 2 (by decide +kernel) ct010yxxyrlrlProof ct010yxxyrlrrProof

private theorem ct010yxxyrlProof : Seen false (((rootSlice false true false .yxxy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false true false .yxxy).upper).sub 3 0) 0 4 (by decide +kernel) ct010yxxyrllProof ct010yxxyrlrProof

private theorem ct010yxxyrrlrrrrProof : Seen false ((((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2).sub 1 2).sub 1 4) :=
  seen_half false ((((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2).sub 1 2).sub 1 4) (by decide +kernel) ct010yxxyrrlrrrrlProof ct010yxxyrrlrrrrrProof

private theorem ct010yxxyrrlrrrProof : Seen false (((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2).sub 1 2) :=
  seen_bis false (((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2).sub 1 2) 1 4 (by decide +kernel) ct010yxxyrrlrrrlProof ct010yxxyrrlrrrrProof

private theorem ct010yxxyrrlrrProof : Seen false ((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2) :=
  seen_bis false ((((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2).sub 1 2) 1 2 (by decide +kernel) ct010yxxyrrlrrlProof ct010yxxyrrlrrrProof

private theorem ct010yxxyrrlrProof : Seen false (((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2) :=
  seen_bis false (((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1).sub 1 2) 1 2 (by decide +kernel) ct010yxxyrrlrlProof ct010yxxyrrlrrProof

private theorem ct010yxxyrrlProof : Seen false ((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1) :=
  seen_bis false ((((rootSlice false true false .yxxy).upper).sub 0 3).sub 2 1) 1 2 (by decide +kernel) ct010yxxyrrllProof ct010yxxyrrlrProof

private theorem ct010yxxyrrrrProof : Seen false (((((rootSlice false true false .yxxy).upper).sub 0 3).sub 1 2).sub 0 2) :=
  seen_bis false (((((rootSlice false true false .yxxy).upper).sub 0 3).sub 1 2).sub 0 2) 1 4 (by decide +kernel) ct010yxxyrrrrlProof ct010yxxyrrrrrProof

private theorem ct010yxxyrrrProof : Seen false ((((rootSlice false true false .yxxy).upper).sub 0 3).sub 1 2) :=
  seen_bis false ((((rootSlice false true false .yxxy).upper).sub 0 3).sub 1 2) 0 2 (by decide +kernel) ct010yxxyrrrlProof ct010yxxyrrrrProof

private theorem ct010yxxyrrProof : Seen false (((rootSlice false true false .yxxy).upper).sub 0 3) :=
  seen_bis false (((rootSlice false true false .yxxy).upper).sub 0 3) 1 2 (by decide +kernel) ct010yxxyrrlProof ct010yxxyrrrProof

private theorem ct010yxxyrProof : Seen false ((rootSlice false true false .yxxy).upper) :=
  seen_bis false ((rootSlice false true false .yxxy).upper) 0 3 (by decide +kernel) ct010yxxyrlProof ct010yxxyrrProof

theorem ct010yxxyProof : Seen false (rootSlice false true false .yxxy) :=
  seen_half false (rootSlice false true false .yxxy) (by decide +kernel) ct010yxxylProof ct010yxxyrProof

private theorem ct010yxyxlrrllllllrlrProof : Seen false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 3 1).sub 1 3) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 3 1).sub 1 3) 2 3 (by decide +kernel) ct010yxyxlrrllllllrlrlProof ct010yxyxlrrllllllrlrrProof

private theorem ct010yxyxlrrllllllrlProof : Seen false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 3 1) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 3 1) 1 3 (by decide +kernel) ct010yxyxlrrllllllrllProof ct010yxyxlrrllllllrlrProof

private theorem ct010yxyxlrrllllllrrlrProof : Seen false ((((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3).sub 3 2).sub 1 2) :=
  seen_bis false ((((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3).sub 3 2).sub 1 2) 2 3 (by decide +kernel) ct010yxyxlrrllllllrrlrlProof ct010yxyxlrrllllllrrlrrProof

private theorem ct010yxyxlrrllllllrrlProof : Seen false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3).sub 3 2) 1 2 (by decide +kernel) ct010yxyxlrrllllllrrllProof ct010yxyxlrrllllllrrlrProof

private theorem ct010yxyxlrrllllllrrProof : Seen false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3).sub 1 3) 2 3 (by decide +kernel) ct010yxyxlrrllllllrrlProof ct010yxyxlrrllllllrrrProof

private theorem ct010yxyxlrrllllllrProof : Seen false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1).sub 1 3) 1 3 (by decide +kernel) ct010yxyxlrrllllllrlProof ct010yxyxlrrllllllrrProof

private theorem ct010yxyxlrrllllllProof : Seen false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 2 1) 1 3 (by decide +kernel) ct010yxyxlrrlllllllProof ct010yxyxlrrllllllrProof

private theorem ct010yxyxlrrlllllrlllProof : Seen false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1).sub 3 1).sub 2 1) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1).sub 3 1).sub 2 1) 1 3 (by decide +kernel) ct010yxyxlrrlllllrllllProof ct010yxyxlrrlllllrlllrProof

private theorem ct010yxyxlrrlllllrllProof : Seen false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1).sub 3 1) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1).sub 3 1) 1 2 (by decide +kernel) ct010yxyxlrrlllllrlllProof ct010yxyxlrrlllllrllrProof

private theorem ct010yxyxlrrlllllrlProof : Seen false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2).sub 2 1) 1 3 (by decide +kernel) ct010yxyxlrrlllllrllProof ct010yxyxlrrlllllrlrProof

private theorem ct010yxyxlrrlllllrProof : Seen false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower).sub 1 2) 1 2 (by decide +kernel) ct010yxyxlrrlllllrlProof ct010yxyxlrrlllllrrProof

private theorem ct010yxyxlrrlllllProof : Seen false (((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1).lower) 1 2 (by decide +kernel) ct010yxyxlrrllllllProof ct010yxyxlrrlllllrProof

private theorem ct010yxyxlrrllllProof : Seen false ((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1) :=
  seen_half false ((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 3 1) (by decide +kernel) ct010yxyxlrrlllllProof ct010yxyxlrrllllrProof

private theorem ct010yxyxlrrlllrrllProof : Seen false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1).sub 3 1) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1).sub 3 1) 1 3 (by decide +kernel) ct010yxyxlrrlllrrlllProof ct010yxyxlrrlllrrllrProof

private theorem ct010yxyxlrrlllrrlProof : Seen false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper).sub 3 1) 1 3 (by decide +kernel) ct010yxyxlrrlllrrllProof ct010yxyxlrrlllrrlrProof

private theorem ct010yxyxlrrlllrrProof : Seen false (((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).upper) 1 3 (by decide +kernel) ct010yxyxlrrlllrrlProof ct010yxyxlrrlllrrrProof

private theorem ct010yxyxlrrlllrProof : Seen false ((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3) :=
  seen_half false ((((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3) (by decide +kernel) ct010yxyxlrrlllrlProof ct010yxyxlrrlllrrProof

private theorem ct010yxyxlrrlllProof : Seen false (((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1) :=
  seen_bis false (((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1).sub 2 1) 1 3 (by decide +kernel) ct010yxyxlrrllllProof ct010yxyxlrrlllrProof

private theorem ct010yxyxlrrllProof : Seen false ((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1) :=
  seen_bis false ((((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1).sub 3 1) 1 2 (by decide +kernel) ct010yxyxlrrlllProof ct010yxyxlrrllrProof

private theorem ct010yxyxlrrlProof : Seen false (((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1) :=
  seen_bis false (((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4).sub 2 1) 1 3 (by decide +kernel) ct010yxyxlrrllProof ct010yxyxlrrlrProof

private theorem ct010yxyxlrrProof : Seen false ((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4) :=
  seen_bis false ((((rootSlice false true false .yxyx).lower).sub 0 2).sub 0 4) 1 2 (by decide +kernel) ct010yxyxlrrlProof ct010yxyxlrrrProof

private theorem ct010yxyxlrProof : Seen false (((rootSlice false true false .yxyx).lower).sub 0 2) :=
  seen_bis false (((rootSlice false true false .yxyx).lower).sub 0 2) 0 4 (by decide +kernel) ct010yxyxlrlProof ct010yxyxlrrProof

private theorem ct010yxyxlProof : Seen false ((rootSlice false true false .yxyx).lower) :=
  seen_bis false ((rootSlice false true false .yxyx).lower) 0 2 (by decide +kernel) ct010yxyxllProof ct010yxyxlrProof

private theorem ct010yxyxrrlllrllrProof : Seen false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1).lower).sub 1 3) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1).lower).sub 1 3) 2 3 (by decide +kernel) ct010yxyxrrlllrllrlProof ct010yxyxrrlllrllrrProof

private theorem ct010yxyxrrlllrllProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1).lower) 1 3 (by decide +kernel) ct010yxyxrrlllrlllProof ct010yxyxrrlllrllrProof

private theorem ct010yxyxrrlllrlProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 3 1) (by decide +kernel) ct010yxyxrrlllrllProof ct010yxyxrrlllrlrProof

private theorem ct010yxyxrrlllrrlllProof : Seen false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 2 1) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 2 1) 1 2 (by decide +kernel) ct010yxyxrrlllrrllllProof ct010yxyxrrlllrrlllrProof

private theorem ct010yxyxrrlllrrllrrProof : Seen false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 1 2).sub 2 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 1 2).sub 2 3) 1 3 (by decide +kernel) ct010yxyxrrlllrrllrrlProof ct010yxyxrrlllrrllrrrProof

private theorem ct010yxyxrrlllrrllrProof : Seen false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 1 2) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2).sub 1 2) 2 3 (by decide +kernel) ct010yxyxrrlllrrllrlProof ct010yxyxrrlllrrllrrProof

private theorem ct010yxyxrrlllrrllProof : Seen false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower).sub 3 2) 1 2 (by decide +kernel) ct010yxyxrrlllrrlllProof ct010yxyxrrlllrrllrProof

private theorem ct010yxyxrrlllrrlProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3).lower) 2 3 (by decide +kernel) ct010yxyxrrlllrrllProof ct010yxyxrrlllrrlrProof

private theorem ct010yxyxrrlllrrProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3).sub 1 3) (by decide +kernel) ct010yxyxrrlllrrlProof ct010yxyxrrlllrrrProof

private theorem ct010yxyxrrlllrProof : Seen false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3) :=
  seen_bis false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1).sub 1 3) 1 3 (by decide +kernel) ct010yxyxrrlllrlProof ct010yxyxrrlllrrProof

private theorem ct010yxyxrrlllProof : Seen false ((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1) :=
  seen_bis false ((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 2 1) 1 3 (by decide +kernel) ct010yxyxrrllllProof ct010yxyxrrlllrProof

private theorem ct010yxyxrrllrllllProof : Seen false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1).lower).sub 2 1) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1).lower).sub 2 1) 1 3 (by decide +kernel) ct010yxyxrrllrlllllProof ct010yxyxrrllrllllrProof

private theorem ct010yxyxrrllrlllProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1).lower) 1 2 (by decide +kernel) ct010yxyxrrllrllllProof ct010yxyxrrllrlllrProof

private theorem ct010yxyxrrllrllProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 3 1) (by decide +kernel) ct010yxyxrrllrlllProof ct010yxyxrrllrllrProof

private theorem ct010yxyxrrllrlrrrrrlProof : Seen false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3).sub 1 3).sub 3 2) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3).sub 1 3).sub 3 2) 1 2 (by decide +kernel) ct010yxyxrrllrlrrrrrllProof ct010yxyxrrllrlrrrrrlrProof

private theorem ct010yxyxrrllrlrrrrrProof : Seen false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3).sub 1 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3).sub 1 3) 2 3 (by decide +kernel) ct010yxyxrrllrlrrrrrlProof ct010yxyxrrllrlrrrrrrProof

private theorem ct010yxyxrrllrlrrrrProof : Seen false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3).sub 2 3) 1 3 (by decide +kernel) ct010yxyxrrllrlrrrrlProof ct010yxyxrrllrlrrrrrProof

private theorem ct010yxyxrrllrlrrrProof : Seen false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper).sub 1 3) 2 3 (by decide +kernel) ct010yxyxrrllrlrrrlProof ct010yxyxrrllrlrrrrProof

private theorem ct010yxyxrrllrlrrProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3).upper) 1 3 (by decide +kernel) ct010yxyxrrllrlrrlProof ct010yxyxrrllrlrrrProof

private theorem ct010yxyxrrllrlrProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1).sub 1 3) (by decide +kernel) ct010yxyxrrllrlrlProof ct010yxyxrrllrlrrProof

private theorem ct010yxyxrrllrlProof : Seen false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1) :=
  seen_bis false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 2 1) 1 3 (by decide +kernel) ct010yxyxrrllrllProof ct010yxyxrrllrlrProof

private theorem ct010yxyxrrllrrlrrlrlrProof : Seen false ((((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3).sub 3 2).sub 1 2) :=
  seen_bis false ((((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3).sub 3 2).sub 1 2) 1 2 (by decide +kernel) ct010yxyxrrllrrlrrlrlrlProof ct010yxyxrrllrrlrrlrlrrProof

private theorem ct010yxyxrrllrrlrrlrlProof : Seen false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3).sub 3 2) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3).sub 3 2) 1 2 (by decide +kernel) ct010yxyxrrllrrlrrlrllProof ct010yxyxrrllrrlrrlrlrProof

private theorem ct010yxyxrrllrrlrrlrProof : Seen false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1).sub 1 3) 2 3 (by decide +kernel) ct010yxyxrrllrrlrrlrlProof ct010yxyxrrllrrlrrlrrProof

private theorem ct010yxyxrrllrrlrrlProof : Seen false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 3 1) 1 3 (by decide +kernel) ct010yxyxrrllrrlrrllProof ct010yxyxrrllrrlrrlrProof

private theorem ct010yxyxrrllrrlrrrlrProof : Seen false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3).sub 3 2).sub 1 2) :=
  seen_bis false (((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3).sub 3 2).sub 1 2) 2 3 (by decide +kernel) ct010yxyxrrllrrlrrrlrlProof ct010yxyxrrllrrlrrrlrrProof

private theorem ct010yxyxrrllrrlrrrlProof : Seen false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3).sub 3 2) :=
  seen_bis false ((((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3).sub 3 2) 1 2 (by decide +kernel) ct010yxyxrrllrrlrrrllProof ct010yxyxrrllrrlrrrlrProof

private theorem ct010yxyxrrllrrlrrrProof : Seen false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3) :=
  seen_bis false (((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3).sub 1 3) 2 3 (by decide +kernel) ct010yxyxrrllrrlrrrlProof ct010yxyxrrllrrlrrrrProof

private theorem ct010yxyxrrllrrlrrProof : Seen false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3) :=
  seen_bis false ((((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper).sub 1 3) 1 3 (by decide +kernel) ct010yxyxrrllrrlrrlProof ct010yxyxrrllrrlrrrProof

private theorem ct010yxyxrrllrrlrProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1).upper) 1 3 (by decide +kernel) ct010yxyxrrllrrlrlProof ct010yxyxrrllrrlrrProof

private theorem ct010yxyxrrllrrlProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 2 1) (by decide +kernel) ct010yxyxrrllrrllProof ct010yxyxrrllrrlrProof

private theorem ct010yxyxrrllrrrlProof : Seen false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 1 2).lower) :=
  seen_bis false (((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 1 2).lower) 0 2 (by decide +kernel) ct010yxyxrrllrrrllProof ct010yxyxrrllrrrlrProof

private theorem ct010yxyxrrllrrrProof : Seen false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 1 2) :=
  seen_half false ((((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2).sub 1 2) (by decide +kernel) ct010yxyxrrllrrrlProof ct010yxyxrrllrrrrProof

private theorem ct010yxyxrrllrrProof : Seen false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2) :=
  seen_bis false (((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2).sub 1 2) 1 2 (by decide +kernel) ct010yxyxrrllrrlProof ct010yxyxrrllrrrProof

private theorem ct010yxyxrrllrProof : Seen false ((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2) :=
  seen_bis false ((((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1).sub 1 2) 1 2 (by decide +kernel) ct010yxyxrrllrlProof ct010yxyxrrllrrProof

private theorem ct010yxyxrrllProof : Seen false (((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1) :=
  seen_bis false (((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1).sub 3 1) 1 2 (by decide +kernel) ct010yxyxrrlllProof ct010yxyxrrllrProof

private theorem ct010yxyxrrlProof : Seen false ((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1) :=
  seen_bis false ((((rootSlice false true false .yxyx).upper).sub 0 4).sub 2 1) 1 3 (by decide +kernel) ct010yxyxrrllProof ct010yxyxrrlrProof

private theorem ct010yxyxrrrProof : Seen false ((((rootSlice false true false .yxyx).upper).sub 0 4).sub 1 2) :=
  seen_bis false ((((rootSlice false true false .yxyx).upper).sub 0 4).sub 1 2) 0 2 (by decide +kernel) ct010yxyxrrrlProof ct010yxyxrrrrProof

private theorem ct010yxyxrrProof : Seen false (((rootSlice false true false .yxyx).upper).sub 0 4) :=
  seen_bis false (((rootSlice false true false .yxyx).upper).sub 0 4) 1 2 (by decide +kernel) ct010yxyxrrlProof ct010yxyxrrrProof

private theorem ct010yxyxrProof : Seen false ((rootSlice false true false .yxyx).upper) :=
  seen_bis false ((rootSlice false true false .yxyx).upper) 0 4 (by decide +kernel) ct010yxyxrlProof ct010yxyxrrProof

theorem ct010yxyxProof : Seen false (rootSlice false true false .yxyx) :=
  seen_half false (rootSlice false true false .yxyx) (by decide +kernel) ct010yxyxlProof ct010yxyxrProof

private theorem ct010yyxxrrlrrrlllProof : Seen false ((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 2 1) :=
  seen_bis false ((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 2 1) 1 2 (by decide +kernel) ct010yyxxrrlrrrllllProof ct010yyxxrrlrrrlllrProof

private theorem ct010yyxxrrlrrrllrProof : Seen false ((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 1 2) :=
  seen_bis false ((((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower).sub 1 2) 2 3 (by decide +kernel) ct010yyxxrrlrrrllrlProof ct010yyxxrrlrrrllrrProof

private theorem ct010yyxxrrlrrrllProof : Seen false (((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower) :=
  seen_bis false (((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2).lower) 1 2 (by decide +kernel) ct010yyxxrrlrrrlllProof ct010yyxxrrlrrrllrProof

private theorem ct010yyxxrrlrrrlProof : Seen false ((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2) :=
  seen_half false ((((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3).sub 3 2) (by decide +kernel) ct010yyxxrrlrrrllProof ct010yyxxrrlrrrlrProof

private theorem ct010yyxxrrlrrrProof : Seen false (((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3) :=
  seen_bis false (((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3).sub 1 3) 2 3 (by decide +kernel) ct010yyxxrrlrrrlProof ct010yyxxrrlrrrrProof

private theorem ct010yyxxrrlrrProof : Seen false ((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3) :=
  seen_bis false ((((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3).sub 2 3) 1 3 (by decide +kernel) ct010yyxxrrlrrlProof ct010yyxxrrlrrrProof

private theorem ct010yyxxrrlrProof : Seen false (((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3) :=
  seen_bis false (((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1).sub 1 3) 2 3 (by decide +kernel) ct010yyxxrrlrlProof ct010yyxxrrlrrProof

private theorem ct010yyxxrrlProof : Seen false ((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1) :=
  seen_bis false ((((rootSlice false true false .yyxx).upper).sub 0 4).sub 3 1) 1 3 (by decide +kernel) ct010yyxxrrllProof ct010yyxxrrlrProof

private theorem ct010yyxxrrProof : Seen false (((rootSlice false true false .yyxx).upper).sub 0 4) :=
  seen_bis false (((rootSlice false true false .yyxx).upper).sub 0 4) 1 3 (by decide +kernel) ct010yyxxrrlProof ct010yyxxrrrProof

private theorem ct010yyxxrProof : Seen false ((rootSlice false true false .yyxx).upper) :=
  seen_bis false ((rootSlice false true false .yyxx).upper) 0 4 (by decide +kernel) ct010yyxxrlProof ct010yyxxrrProof

theorem ct010yyxxProof : Seen false (rootSlice false true false .yyxx) :=
  seen_half false (rootSlice false true false .yyxx) (by decide +kernel) ct010yyxxlProof ct010yyxxrProof

private theorem ct011xxyyllProof : Seen false (((rootSlice false true true .xxyy).lower).sub 3 0) :=
  seen_bis false (((rootSlice false true true .xxyy).lower).sub 3 0) 0 2 (by decide +kernel) ct011xxyylllProof ct011xxyyllrProof

private theorem ct011xxyylProof : Seen false ((rootSlice false true true .xxyy).lower) :=
  seen_bis false ((rootSlice false true true .xxyy).lower) 0 3 (by decide +kernel) ct011xxyyllProof ct011xxyylrProof

private theorem ct011xxyyrlProof : Seen false (((rootSlice false true true .xxyy).upper).sub 3 0) :=
  seen_bis false (((rootSlice false true true .xxyy).upper).sub 3 0) 0 2 (by decide +kernel) ct011xxyyrllProof ct011xxyyrlrProof

private theorem ct011xxyyrProof : Seen false ((rootSlice false true true .xxyy).upper) :=
  seen_bis false ((rootSlice false true true .xxyy).upper) 0 3 (by decide +kernel) ct011xxyyrlProof ct011xxyyrrProof

theorem ct011xxyyProof : Seen false (rootSlice false true true .xxyy) :=
  seen_half false (rootSlice false true true .xxyy) (by decide +kernel) ct011xxyylProof ct011xxyyrProof

private theorem ct011xyxylrProof : Seen false (((rootSlice false true true .xyxy).lower).sub 2 4) :=
  seen_bis false (((rootSlice false true true .xyxy).lower).sub 2 4) 3 4 (by decide +kernel) ct011xyxylrlProof ct011xyxylrrProof

private theorem ct011xyxylProof : Seen false ((rootSlice false true true .xyxy).lower) :=
  seen_bis false ((rootSlice false true true .xyxy).lower) 2 4 (by decide +kernel) ct011xyxyllProof ct011xyxylrProof

private theorem ct011xyxyrProof : Seen false ((rootSlice false true true .xyxy).upper) :=
  seen_bis false ((rootSlice false true true .xyxy).upper) 2 4 (by decide +kernel) ct011xyxyrlProof ct011xyxyrrProof

theorem ct011xyxyProof : Seen false (rootSlice false true true .xyxy) :=
  seen_half false (rootSlice false true true .xyxy) (by decide +kernel) ct011xyxylProof ct011xyxyrProof

theorem ct011xyyxProof : Seen false (rootSlice false true true .xyyx) :=
  seen_half false (rootSlice false true true .xyyx) (by decide +kernel) ct011xyyxlProof ct011xyyxrProof

private theorem ct011yxxylProof : Seen false ((rootSlice false true true .yxxy).lower) :=
  seen_bis false ((rootSlice false true true .yxxy).lower) 0 3 (by decide +kernel) ct011yxxyllProof ct011yxxylrProof

private theorem ct011yxxyrProof : Seen false ((rootSlice false true true .yxxy).upper) :=
  seen_bis false ((rootSlice false true true .yxxy).upper) 0 3 (by decide +kernel) ct011yxxyrlProof ct011yxxyrrProof

theorem ct011yxxyProof : Seen false (rootSlice false true true .yxxy) :=
  seen_half false (rootSlice false true true .yxxy) (by decide +kernel) ct011yxxylProof ct011yxxyrProof

private theorem ct011yxyxrrrProof : Seen false ((((rootSlice false true true .yxyx).upper).sub 1 4).sub 2 4) :=
  seen_bis false ((((rootSlice false true true .yxyx).upper).sub 1 4).sub 2 4) 0 4 (by decide +kernel) ct011yxyxrrrlProof ct011yxyxrrrrProof

private theorem ct011yxyxrrProof : Seen false (((rootSlice false true true .yxyx).upper).sub 1 4) :=
  seen_bis false (((rootSlice false true true .yxyx).upper).sub 1 4) 2 4 (by decide +kernel) ct011yxyxrrlProof ct011yxyxrrrProof

private theorem ct011yxyxrProof : Seen false ((rootSlice false true true .yxyx).upper) :=
  seen_bis false ((rootSlice false true true .yxyx).upper) 1 4 (by decide +kernel) ct011yxyxrlProof ct011yxyxrrProof

theorem ct011yxyxProof : Seen false (rootSlice false true true .yxyx) :=
  seen_half false (rootSlice false true true .yxyx) (by decide +kernel) ct011yxyxlProof ct011yxyxrProof

private theorem ct011yyxxlProof : Seen false ((rootSlice false true true .yyxx).lower) :=
  seen_bis false ((rootSlice false true true .yyxx).lower) 1 4 (by decide +kernel) ct011yyxxllProof ct011yyxxlrProof

private theorem ct011yyxxrrrProof : Seen false ((((rootSlice false true true .yyxx).upper).sub 1 4).sub 0 4) :=
  seen_bis false ((((rootSlice false true true .yyxx).upper).sub 1 4).sub 0 4) 2 4 (by decide +kernel) ct011yyxxrrrlProof ct011yyxxrrrrProof

private theorem ct011yyxxrrProof : Seen false (((rootSlice false true true .yyxx).upper).sub 1 4) :=
  seen_bis false (((rootSlice false true true .yyxx).upper).sub 1 4) 0 4 (by decide +kernel) ct011yyxxrrlProof ct011yyxxrrrProof

private theorem ct011yyxxrProof : Seen false ((rootSlice false true true .yyxx).upper) :=
  seen_bis false ((rootSlice false true true .yyxx).upper) 1 4 (by decide +kernel) ct011yyxxrlProof ct011yyxxrrProof

theorem ct011yyxxProof : Seen false (rootSlice false true true .yyxx) :=
  seen_half false (rootSlice false true true .yyxx) (by decide +kernel) ct011yyxxlProof ct011yyxxrProof

private theorem ct100xxyyllProof : Seen true (((rootSlice true false false .xxyy).sub 3 0).sub 4 0) :=
  seen_bis true (((rootSlice true false false .xxyy).sub 3 0).sub 4 0) 2 3 (by decide +kernel) ct100xxyylllProof ct100xxyyllrProof

private theorem ct100xxyylrlProof : Seen true ((((rootSlice true false false .xxyy).sub 3 0).sub 0 4).sub 3 2) :=
  seen_bis true ((((rootSlice true false false .xxyy).sub 3 0).sub 0 4).sub 3 2) 0 2 (by decide +kernel) ct100xxyylrllProof ct100xxyylrlrProof

private theorem ct100xxyylrProof : Seen true (((rootSlice true false false .xxyy).sub 3 0).sub 0 4) :=
  seen_bis true (((rootSlice true false false .xxyy).sub 3 0).sub 0 4) 2 3 (by decide +kernel) ct100xxyylrlProof ct100xxyylrrProof

private theorem ct100xxyylProof : Seen true ((rootSlice true false false .xxyy).sub 3 0) :=
  seen_bis true ((rootSlice true false false .xxyy).sub 3 0) 0 4 (by decide +kernel) ct100xxyyllProof ct100xxyylrProof

private theorem ct100xxyyrrllllProof : Seen true (((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1).sub 4 2) :=
  seen_bis true (((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1).sub 4 2) 1 3 (by decide +kernel) ct100xxyyrrlllllProof ct100xxyyrrllllrProof

private theorem ct100xxyyrrlllProof : Seen true ((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1) :=
  seen_bis true ((((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2).sub 4 1) 2 4 (by decide +kernel) ct100xxyyrrllllProof ct100xxyyrrlllrProof

private theorem ct100xxyyrrllProof : Seen true (((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2) :=
  seen_bis true (((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1).sub 3 2) 1 4 (by decide +kernel) ct100xxyyrrlllProof ct100xxyyrrllrProof

private theorem ct100xxyyrrlProof : Seen true ((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1) :=
  seen_bis true ((((rootSlice true false false .xxyy).sub 0 3).sub 0 2).sub 3 1) 2 3 (by decide +kernel) ct100xxyyrrllProof ct100xxyyrrlrProof

private theorem ct100xxyyrrProof : Seen true (((rootSlice true false false .xxyy).sub 0 3).sub 0 2) :=
  seen_bis true (((rootSlice true false false .xxyy).sub 0 3).sub 0 2) 1 3 (by decide +kernel) ct100xxyyrrlProof ct100xxyyrrrProof

private theorem ct100xxyyrProof : Seen true ((rootSlice true false false .xxyy).sub 0 3) :=
  seen_bis true ((rootSlice true false false .xxyy).sub 0 3) 0 2 (by decide +kernel) ct100xxyyrlProof ct100xxyyrrProof

theorem ct100xxyyProof : Seen true (rootSlice true false false .xxyy) :=
  seen_bis true (rootSlice true false false .xxyy) 0 3 (by decide +kernel) ct100xxyylProof ct100xxyyrProof

theorem ct110xxyyProof : Seen true (rootSlice true true false .xxyy) :=
  seen_bis true (rootSlice true true false .xxyy) 0 3 (by decide +kernel) ct110xxyylProof ct110xxyyrProof

private theorem ct110xyxyllllllProof : Seen true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 2 0) :=
  seen_bis true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 2 0) 1 4 (by decide +kernel) ct110xyxylllllllProof ct110xyxyllllllrProof

private theorem ct110xyxylllllrlllProof : Seen true ((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1).sub 1 0) :=
  seen_bis true ((((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1).sub 1 0) 0 3 (by decide +kernel) ct110xyxylllllrllllProof ct110xyxylllllrlllrProof

private theorem ct110xyxylllllrllProof : Seen true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1) :=
  seen_bis true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 4 1) 0 1 (by decide +kernel) ct110xyxylllllrlllProof ct110xyxylllllrllrProof

private theorem ct110xyxylllllrlrProof : Seen true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 1 4) :=
  seen_bis true (((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2).sub 1 4) 0 3 (by decide +kernel) ct110xyxylllllrlrlProof ct110xyxylllllrlrrProof

private theorem ct110xyxylllllrlProof : Seen true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2) :=
  seen_bis true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 4 2) 1 4 (by decide +kernel) ct110xyxylllllrllProof ct110xyxylllllrlrProof

private theorem ct110xyxylllllrrProof : Seen true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 2 4) :=
  seen_bis true ((((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2).sub 2 4) 1 4 (by decide +kernel) ct110xyxylllllrrlProof ct110xyxylllllrrrProof

private theorem ct110xyxylllllrProof : Seen true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2) :=
  seen_bis true (((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1).sub 0 2) 2 4 (by decide +kernel) ct110xyxylllllrlProof ct110xyxylllllrrProof

private theorem ct110xyxylllllProof : Seen true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1) :=
  seen_bis true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 2 1) 0 2 (by decide +kernel) ct110xyxyllllllProof ct110xyxylllllrProof

private theorem ct110xyxyllllrProof : Seen true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 1 2) :=
  seen_bis true ((((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1).sub 1 2) 0 1 (by decide +kernel) ct110xyxyllllrlProof ct110xyxyllllrrProof

private theorem ct110xyxyllllProof : Seen true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1) :=
  seen_bis true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0).sub 3 1) 1 2 (by decide +kernel) ct110xyxylllllProof ct110xyxyllllrProof

private theorem ct110xyxylllProof : Seen true ((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0) :=
  seen_bis true ((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 4 0) 1 3 (by decide +kernel) ct110xyxyllllProof ct110xyxylllrProof

private theorem ct110xyxyllrlProof : Seen true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4).sub 3 1) :=
  seen_bis true (((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4).sub 3 1) 1 2 (by decide +kernel) ct110xyxyllrllProof ct110xyxyllrlrProof

private theorem ct110xyxyllrProof : Seen true ((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4) :=
  seen_bis true ((((rootSlice true true false .xyxy).sub 3 0).sub 2 0).sub 0 4) 1 3 (by decide +kernel) ct110xyxyllrlProof ct110xyxyllrrProof

private theorem ct110xyxyllProof : Seen true (((rootSlice true true false .xyxy).sub 3 0).sub 2 0) :=
  seen_bis true (((rootSlice true true false .xyxy).sub 3 0).sub 2 0) 0 4 (by decide +kernel) ct110xyxylllProof ct110xyxyllrProof

private theorem ct110xyxylrrProof : Seen true ((((rootSlice true true false .xyxy).sub 3 0).sub 0 2).sub 2 4) :=
  seen_bis true ((((rootSlice true true false .xyxy).sub 3 0).sub 0 2).sub 2 4) 1 3 (by decide +kernel) ct110xyxylrrlProof ct110xyxylrrrProof

private theorem ct110xyxylrProof : Seen true (((rootSlice true true false .xyxy).sub 3 0).sub 0 2) :=
  seen_bis true (((rootSlice true true false .xyxy).sub 3 0).sub 0 2) 2 4 (by decide +kernel) ct110xyxylrlProof ct110xyxylrrProof

private theorem ct110xyxylProof : Seen true ((rootSlice true true false .xyxy).sub 3 0) :=
  seen_bis true ((rootSlice true true false .xyxy).sub 3 0) 0 2 (by decide +kernel) ct110xyxyllProof ct110xyxylrProof

theorem ct110xyxyProof : Seen true (rootSlice true true false .xyxy) :=
  seen_bis true (rootSlice true true false .xyxy) 0 3 (by decide +kernel) ct110xyxylProof ct110xyxyrProof

private theorem ct110xyyxlllllrProof : Seen true (((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1).sub 3 1).sub 0 2) :=
  seen_bis true (((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1).sub 3 1).sub 0 2) 2 4 (by decide +kernel) ct110xyyxlllllrlProof ct110xyyxlllllrrProof

private theorem ct110xyyxlllllProof : Seen true ((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1).sub 3 1) :=
  seen_bis true ((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1).sub 3 1) 0 2 (by decide +kernel) ct110xyyxllllllProof ct110xyyxlllllrProof

private theorem ct110xyyxllllProof : Seen true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1) :=
  seen_bis true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0).sub 2 1) 1 3 (by decide +kernel) ct110xyyxlllllProof ct110xyyxllllrProof

private theorem ct110xyyxlllProof : Seen true ((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0) :=
  seen_bis true ((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 4 0) 1 2 (by decide +kernel) ct110xyyxllllProof ct110xyyxlllrProof

private theorem ct110xyyxllrlllProof : Seen true (((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1).sub 4 3).sub 3 1) :=
  seen_bis true (((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1).sub 4 3).sub 3 1) 1 4 (by decide +kernel) ct110xyyxllrllllProof ct110xyyxllrlllrProof

private theorem ct110xyyxllrllProof : Seen true ((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1).sub 4 3) :=
  seen_bis true ((((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1).sub 4 3) 1 3 (by decide +kernel) ct110xyyxllrlllProof ct110xyyxllrllrProof

private theorem ct110xyyxllrlProof : Seen true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1) :=
  seen_bis true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 2 1) 3 4 (by decide +kernel) ct110xyyxllrllProof ct110xyyxllrlrProof

private theorem ct110xyyxllrrProof : Seen true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 1 2) :=
  seen_bis true (((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4).sub 1 2) 3 4 (by decide +kernel) ct110xyyxllrrlProof ct110xyyxllrrrProof

private theorem ct110xyyxllrProof : Seen true ((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4) :=
  seen_bis true ((((rootSlice true true false .xyyx).sub 2 0).sub 3 0).sub 0 4) 1 2 (by decide +kernel) ct110xyyxllrlProof ct110xyyxllrrProof

private theorem ct110xyyxllProof : Seen true (((rootSlice true true false .xyyx).sub 2 0).sub 3 0) :=
  seen_bis true (((rootSlice true true false .xyyx).sub 2 0).sub 3 0) 0 4 (by decide +kernel) ct110xyyxlllProof ct110xyyxllrProof

private theorem ct110xyyxlrllProof : Seen true (((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 4 0) :=
  seen_bis true (((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 4 0) 0 1 (by decide +kernel) ct110xyyxlrlllProof ct110xyyxlrllrProof

private theorem ct110xyyxlrlrProof : Seen true (((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 0 4) :=
  seen_bis true (((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1).sub 0 4) 2 4 (by decide +kernel) ct110xyyxlrlrlProof ct110xyyxlrlrrProof

private theorem ct110xyyxlrlProof : Seen true ((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1) :=
  seen_bis true ((((rootSlice true true false .xyyx).sub 2 0).sub 0 3).sub 2 1) 0 4 (by decide +kernel) ct110xyyxlrllProof ct110xyyxlrlrProof

private theorem ct110xyyxlrProof : Seen true (((rootSlice true true false .xyyx).sub 2 0).sub 0 3) :=
  seen_bis true (((rootSlice true true false .xyyx).sub 2 0).sub 0 3) 1 2 (by decide +kernel) ct110xyyxlrlProof ct110xyyxlrrProof

private theorem ct110xyyxlProof : Seen true ((rootSlice true true false .xyyx).sub 2 0) :=
  seen_bis true ((rootSlice true true false .xyyx).sub 2 0) 0 3 (by decide +kernel) ct110xyyxllProof ct110xyyxlrProof

private theorem ct110xyyxrrProof : Seen true (((rootSlice true true false .xyyx).sub 0 2).sub 2 4) :=
  seen_bis true (((rootSlice true true false .xyyx).sub 0 2).sub 2 4) 0 1 (by decide +kernel) ct110xyyxrrlProof ct110xyyxrrrProof

private theorem ct110xyyxrProof : Seen true ((rootSlice true true false .xyyx).sub 0 2) :=
  seen_bis true ((rootSlice true true false .xyyx).sub 0 2) 2 4 (by decide +kernel) ct110xyyxrlProof ct110xyyxrrProof

theorem ct110xyyxProof : Seen true (rootSlice true true false .xyyx) :=
  seen_bis true (rootSlice true true false .xyyx) 0 2 (by decide +kernel) ct110xyyxlProof ct110xyyxrProof

theorem ct110yxyxProof : Seen true (rootSlice true true false .yxyx) :=
  seen_bis true (rootSlice true true false .yxyx) 0 2 (by decide +kernel) ct110yxyxlProof ct110yxyxrProof

theorem all_seen : AllSeen := by
  intro small side diag h p
  cases small <;> cases side <;> cases diag <;> cases p
  · exact ct000xxyyProof
  · exact ct000xyxyProof
  · exact ct000xyyxProof
  · exact ct000yxxyProof
  · exact ct000yxyxProof
  · exact ct000yyxxProof
  · exact ct001xxyyProof
  · exact ct001xyxyProof
  · exact ct001xyyxProof
  · exact ct001yxxyProof
  · exact ct001yxyxProof
  · exact ct001yyxxProof
  · exact ct010xxyyProof
  · exact ct010xyxyProof
  · exact ct010xyyxProof
  · exact ct010yxxyProof
  · exact ct010yxyxProof
  · exact ct010yyxxProof
  · exact ct011xxyyProof
  · exact ct011xyxyProof
  · exact ct011xyyxProof
  · exact ct011yxxyProof
  · exact ct011yxyxProof
  · exact ct011yyxxProof
  · exact ct100xxyyProof
  · exact ct100xyxyProof
  · exact ct100xyyxProof
  · exact ct100yxxyProof
  · exact ct100yxyxProof
  · exact ct100yyxxProof
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ct110xxyyProof
  · exact ct110xyxyProof
  · exact ct110xyyxProof
  · exact ct110yxxyProof
  · exact ct110yxyxProof
  · exact ct110yyxxProof
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h

end Affine013.Cert
