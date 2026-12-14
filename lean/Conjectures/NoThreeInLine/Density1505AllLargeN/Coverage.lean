import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells00
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells01
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells02
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells03
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells04
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells05
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells06
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells07
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells08
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells09
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells10
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells11
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells12
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells13
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells14
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells15
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells16
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells17
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells18
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells19
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells20
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells21
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells22
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells23
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells24
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells25
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells26
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells27
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells28
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells29
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells30
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells31
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells32
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells33
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells34
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells35
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells36
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells37
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells38
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells39
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells40
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells41
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells42
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells43
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells44
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells45
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells46
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells47
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells48
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells49
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells50
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells51
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells52
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells53
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells54
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells55
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells56
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells57
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells58
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells59
import Conjectures.NoThreeInLine.Density1505AllLargeN.Cells60

namespace Radial1505.Wavefront.Quick
open BoxCover
private theorem b0x0y1 : check tested 5 ⟨0,0,1⟩ = true := split_box _ 4 b1x0y2 b1x0y3 b1x1y2 b1x1y3
private theorem b1x1y5 : check tested 4 ⟨1,1,5⟩ = true := split_box _ 3 b2x2y10 b2x2y11 b2x3y10 b2x3y11
private theorem b0x0y2 : check tested 5 ⟨0,0,2⟩ = true := split_box _ 4 b1x0y4 b1x0y5 b1x1y4 b1x1y5
private theorem b2x3y13 : check tested 3 ⟨2,3,13⟩ = true := split_box _ 2 b3x6y26 b3x6y27 b3x7y26 b3x7y27
private theorem b1x1y6 : check tested 4 ⟨1,1,6⟩ = true := split_box _ 3 b2x2y12 b2x2y13 b2x3y12 b2x3y13
private theorem b2x2y15 : check tested 3 ⟨2,2,15⟩ = true := split_box _ 2 b3x4y30 b3x4y31 b3x5y30 b3x5y31
private theorem b3x7y29 : check tested 2 ⟨3,7,29⟩ = true := split_box _ 1 b4x14y58 b4x14y59 b4x15y58 b4x15y59
private theorem b2x3y14 : check tested 3 ⟨2,3,14⟩ = true := split_box _ 2 b3x6y28 b3x6y29 b3x7y28 b3x7y29
private theorem b3x7y30 : check tested 2 ⟨3,7,30⟩ = true := split_box _ 1 b4x14y60 b4x14y61 b4x15y60 b4x15y61
private theorem b3x7y31 : check tested 2 ⟨3,7,31⟩ = true := split_box _ 1 b4x14y62 b4x14y63 b4x15y62 b4x15y63
private theorem b2x3y15 : check tested 3 ⟨2,3,15⟩ = true := split_box _ 2 b3x6y30 b3x6y31 b3x7y30 b3x7y31
private theorem b1x1y7 : check tested 4 ⟨1,1,7⟩ = true := split_box _ 3 b2x2y14 b2x2y15 b2x3y14 b2x3y15
private theorem b0x0y3 : check tested 5 ⟨0,0,3⟩ = true := split_box _ 4 b1x0y6 b1x0y7 b1x1y6 b1x1y7
private theorem b1x0y8 : check tested 4 ⟨1,0,8⟩ = true := split_box _ 3 b2x0y16 b2x0y17 b2x1y16 b2x1y17
private theorem b2x2y16 : check tested 3 ⟨2,2,16⟩ = true := split_box _ 2 b3x4y32 b3x4y33 b3x5y32 b3x5y33
private theorem b3x7y32 : check tested 2 ⟨3,7,32⟩ = true := split_box _ 1 b4x14y64 b4x14y65 b4x15y64 b4x15y65
private theorem b3x7y33 : check tested 2 ⟨3,7,33⟩ = true := split_box _ 1 b4x14y66 b4x14y67 b4x15y66 b4x15y67
private theorem b2x3y16 : check tested 3 ⟨2,3,16⟩ = true := split_box _ 2 b3x6y32 b3x6y33 b3x7y32 b3x7y33
private theorem b3x7y34 : check tested 2 ⟨3,7,34⟩ = true := split_box _ 1 b4x14y68 b4x14y69 b4x15y68 b4x15y69
private theorem b3x7y35 : check tested 2 ⟨3,7,35⟩ = true := split_box _ 1 b4x14y70 b4x14y71 b4x15y70 b4x15y71
private theorem b2x3y17 : check tested 3 ⟨2,3,17⟩ = true := split_box _ 2 b3x6y34 b3x6y35 b3x7y34 b3x7y35
private theorem b1x1y8 : check tested 4 ⟨1,1,8⟩ = true := split_box _ 3 b2x2y16 b2x2y17 b2x3y16 b2x3y17
private theorem b2x3y18 : check tested 3 ⟨2,3,18⟩ = true := split_box _ 2 b3x6y36 b3x6y37 b3x7y36 b3x7y37
private theorem b2x3y19 : check tested 3 ⟨2,3,19⟩ = true := split_box _ 2 b3x6y38 b3x6y39 b3x7y38 b3x7y39
private theorem b1x1y9 : check tested 4 ⟨1,1,9⟩ = true := split_box _ 3 b2x2y18 b2x2y19 b2x3y18 b2x3y19
private theorem b0x0y4 : check tested 5 ⟨0,0,4⟩ = true := split_box _ 4 b1x0y8 b1x0y9 b1x1y8 b1x1y9
private theorem b1x1y10 : check tested 4 ⟨1,1,10⟩ = true := split_box _ 3 b2x2y20 b2x2y21 b2x3y20 b2x3y21
private theorem b1x1y11 : check tested 4 ⟨1,1,11⟩ = true := split_box _ 3 b2x2y22 b2x2y23 b2x3y22 b2x3y23
private theorem b0x0y5 : check tested 5 ⟨0,0,5⟩ = true := split_box _ 4 b1x0y10 b1x0y11 b1x1y10 b1x1y11
private theorem b0x1y0 : check tested 5 ⟨0,1,0⟩ = true := check_of_pruning (by decide) _
private theorem b1x2y3 : check tested 4 ⟨1,2,3⟩ = true := split_box _ 3 b2x4y6 b2x4y7 b2x5y6 b2x5y7
private theorem b1x3y2 : check tested 4 ⟨1,3,2⟩ = true := check_of_pruning (by decide) _
private theorem b2x6y7 : check tested 3 ⟨2,6,7⟩ = true := split_box _ 2 b3x12y14 b3x12y15 b3x13y14 b3x13y15
private theorem b2x7y6 : check tested 3 ⟨2,7,6⟩ = true := check_of_pruning (by decide) _
private theorem b3x15y14 : check tested 2 ⟨3,15,14⟩ = true := check_of_pruning (by decide) _
private theorem b4x31y30 : check tested 1 ⟨4,31,30⟩ = true := check_of_pruning (by decide) _
private theorem b3x15y15 : check tested 2 ⟨3,15,15⟩ = true := split_box _ 1 b4x30y30 b4x30y31 b4x31y30 b4x31y31
private theorem b2x7y7 : check tested 3 ⟨2,7,7⟩ = true := split_box _ 2 b3x14y14 b3x14y15 b3x15y14 b3x15y15
private theorem b1x3y3 : check tested 4 ⟨1,3,3⟩ = true := split_box _ 3 b2x6y6 b2x6y7 b2x7y6 b2x7y7
private theorem b0x1y1 : check tested 5 ⟨0,1,1⟩ = true := split_box _ 4 b1x2y2 b1x2y3 b1x3y2 b1x3y3
private theorem b1x2y4 : check tested 4 ⟨1,2,4⟩ = true := split_box _ 3 b2x4y8 b2x4y9 b2x5y8 b2x5y9
private theorem b2x5y11 : check tested 3 ⟨2,5,11⟩ = true := split_box _ 2 b3x10y22 b3x10y23 b3x11y22 b3x11y23
private theorem b1x2y5 : check tested 4 ⟨1,2,5⟩ = true := split_box _ 3 b2x4y10 b2x4y11 b2x5y10 b2x5y11
private theorem b2x7y8 : check tested 3 ⟨2,7,8⟩ = true := split_box _ 2 b3x14y16 b3x14y17 b3x15y16 b3x15y17
private theorem b2x7y9 : check tested 3 ⟨2,7,9⟩ = true := split_box _ 2 b3x14y18 b3x14y19 b3x15y18 b3x15y19
private theorem b1x3y4 : check tested 4 ⟨1,3,4⟩ = true := split_box _ 3 b2x6y8 b2x6y9 b2x7y8 b2x7y9
private theorem b2x6y10 : check tested 3 ⟨2,6,10⟩ = true := split_box _ 2 b3x12y20 b3x12y21 b3x13y20 b3x13y21
private theorem b2x6y11 : check tested 3 ⟨2,6,11⟩ = true := split_box _ 2 b3x12y22 b3x12y23 b3x13y22 b3x13y23
private theorem b3x15y21 : check tested 2 ⟨3,15,21⟩ = true := split_box _ 1 b4x30y42 b4x30y43 b4x31y42 b4x31y43
private theorem b2x7y10 : check tested 3 ⟨2,7,10⟩ = true := split_box _ 2 b3x14y20 b3x14y21 b3x15y20 b3x15y21
private theorem b3x14y22 : check tested 2 ⟨3,14,22⟩ = true := split_box _ 1 b4x28y44 b4x28y45 b4x29y44 b4x29y45
private theorem b3x14y23 : check tested 2 ⟨3,14,23⟩ = true := split_box _ 1 b4x28y46 b4x28y47 b4x29y46 b4x29y47
private theorem b3x15y22 : check tested 2 ⟨3,15,22⟩ = true := split_box _ 1 b4x30y44 b4x30y45 b4x31y44 b4x31y45
private theorem b3x15y23 : check tested 2 ⟨3,15,23⟩ = true := split_box _ 1 b4x30y46 b4x30y47 b4x31y46 b4x31y47
private theorem b2x7y11 : check tested 3 ⟨2,7,11⟩ = true := split_box _ 2 b3x14y22 b3x14y23 b3x15y22 b3x15y23
private theorem b1x3y5 : check tested 4 ⟨1,3,5⟩ = true := split_box _ 3 b2x6y10 b2x6y11 b2x7y10 b2x7y11
private theorem b0x1y2 : check tested 5 ⟨0,1,2⟩ = true := split_box _ 4 b1x2y4 b1x2y5 b1x3y4 b1x3y5
private theorem b2x4y13 : check tested 3 ⟨2,4,13⟩ = true := split_box _ 2 b3x8y26 b3x8y27 b3x9y26 b3x9y27
private theorem b2x5y12 : check tested 3 ⟨2,5,12⟩ = true := split_box _ 2 b3x10y24 b3x10y25 b3x11y24 b3x11y25
private theorem b2x5y13 : check tested 3 ⟨2,5,13⟩ = true := split_box _ 2 b3x10y26 b3x10y27 b3x11y26 b3x11y27
private theorem b1x2y6 : check tested 4 ⟨1,2,6⟩ = true := split_box _ 3 b2x4y12 b2x4y13 b2x5y12 b2x5y13
private theorem b3x8y29 : check tested 2 ⟨3,8,29⟩ = true := split_box _ 1 b4x16y58 b4x16y59 b4x17y58 b4x17y59
private theorem b2x4y14 : check tested 3 ⟨2,4,14⟩ = true := split_box _ 2 b3x8y28 b3x8y29 b3x9y28 b3x9y29
private theorem b3x8y30 : check tested 2 ⟨3,8,30⟩ = true := split_box _ 1 b4x16y60 b4x16y61 b4x17y60 b4x17y61
private theorem b3x8y31 : check tested 2 ⟨3,8,31⟩ = true := split_box _ 1 b4x16y62 b4x16y63 b4x17y62 b4x17y63
private theorem b2x4y15 : check tested 3 ⟨2,4,15⟩ = true := split_box _ 2 b3x8y30 b3x8y31 b3x9y30 b3x9y31
private theorem b2x5y14 : check tested 3 ⟨2,5,14⟩ = true := split_box _ 2 b3x10y28 b3x10y29 b3x11y28 b3x11y29
private theorem b1x2y7 : check tested 4 ⟨1,2,7⟩ = true := split_box _ 3 b2x4y14 b2x4y15 b2x5y14 b2x5y15
private theorem b2x6y12 : check tested 3 ⟨2,6,12⟩ = true := split_box _ 2 b3x12y24 b3x12y25 b3x13y24 b3x13y25
private theorem b2x6y13 : check tested 3 ⟨2,6,13⟩ = true := split_box _ 2 b3x12y26 b3x12y27 b3x13y26 b3x13y27
private theorem b3x14y24 : check tested 2 ⟨3,14,24⟩ = true := split_box _ 1 b4x28y48 b4x28y49 b4x29y48 b4x29y49
private theorem b3x15y24 : check tested 2 ⟨3,15,24⟩ = true := split_box _ 1 b4x30y48 b4x30y49 b4x31y48 b4x31y49
private theorem b3x15y25 : check tested 2 ⟨3,15,25⟩ = true := split_box _ 1 b4x30y50 b4x30y51 b4x31y50 b4x31y51
private theorem b2x7y12 : check tested 3 ⟨2,7,12⟩ = true := split_box _ 2 b3x14y24 b3x14y25 b3x15y24 b3x15y25
private theorem b3x15y26 : check tested 2 ⟨3,15,26⟩ = true := split_box _ 1 b4x30y52 b4x30y53 b4x31y52 b4x31y53
private theorem b3x15y27 : check tested 2 ⟨3,15,27⟩ = true := split_box _ 1 b4x30y54 b4x30y55 b4x31y54 b4x31y55
private theorem b2x7y13 : check tested 3 ⟨2,7,13⟩ = true := split_box _ 2 b3x14y26 b3x14y27 b3x15y26 b3x15y27
private theorem b1x3y6 : check tested 4 ⟨1,3,6⟩ = true := split_box _ 3 b2x6y12 b2x6y13 b2x7y12 b2x7y13
private theorem b2x6y14 : check tested 3 ⟨2,6,14⟩ = true := split_box _ 2 b3x12y28 b3x12y29 b3x13y28 b3x13y29
private theorem b2x6y15 : check tested 3 ⟨2,6,15⟩ = true := split_box _ 2 b3x12y30 b3x12y31 b3x13y30 b3x13y31
private theorem b3x15y28 : check tested 2 ⟨3,15,28⟩ = true := split_box _ 1 b4x30y56 b4x30y57 b4x31y56 b4x31y57
private theorem b3x15y29 : check tested 2 ⟨3,15,29⟩ = true := split_box _ 1 b4x30y58 b4x30y59 b4x31y58 b4x31y59
private theorem b2x7y14 : check tested 3 ⟨2,7,14⟩ = true := split_box _ 2 b3x14y28 b3x14y29 b3x15y28 b3x15y29
private theorem b3x15y30 : check tested 2 ⟨3,15,30⟩ = true := split_box _ 1 b4x30y60 b4x30y61 b4x31y60 b4x31y61
private theorem b3x15y31 : check tested 2 ⟨3,15,31⟩ = true := split_box _ 1 b4x30y62 b4x30y63 b4x31y62 b4x31y63
private theorem b2x7y15 : check tested 3 ⟨2,7,15⟩ = true := split_box _ 2 b3x14y30 b3x14y31 b3x15y30 b3x15y31
private theorem b1x3y7 : check tested 4 ⟨1,3,7⟩ = true := split_box _ 3 b2x6y14 b2x6y15 b2x7y14 b2x7y15
private theorem b0x1y3 : check tested 5 ⟨0,1,3⟩ = true := split_box _ 4 b1x2y6 b1x2y7 b1x3y6 b1x3y7
private theorem b3x8y32 : check tested 2 ⟨3,8,32⟩ = true := split_box _ 1 b4x16y64 b4x16y65 b4x17y64 b4x17y65
private theorem b3x8y33 : check tested 2 ⟨3,8,33⟩ = true := split_box _ 1 b4x16y66 b4x16y67 b4x17y66 b4x17y67
private theorem b2x4y16 : check tested 3 ⟨2,4,16⟩ = true := split_box _ 2 b3x8y32 b3x8y33 b3x9y32 b3x9y33
private theorem b3x8y34 : check tested 2 ⟨3,8,34⟩ = true := split_box _ 1 b4x16y68 b4x16y69 b4x17y68 b4x17y69
private theorem b3x8y35 : check tested 2 ⟨3,8,35⟩ = true := split_box _ 1 b4x16y70 b4x16y71 b4x17y70 b4x17y71
private theorem b2x4y17 : check tested 3 ⟨2,4,17⟩ = true := split_box _ 2 b3x8y34 b3x8y35 b3x9y34 b3x9y35
private theorem b1x2y8 : check tested 4 ⟨1,2,8⟩ = true := split_box _ 3 b2x4y16 b2x4y17 b2x5y16 b2x5y17
private theorem b2x4y18 : check tested 3 ⟨2,4,18⟩ = true := split_box _ 2 b3x8y36 b3x8y37 b3x9y36 b3x9y37
private theorem b2x4y19 : check tested 3 ⟨2,4,19⟩ = true := split_box _ 2 b3x8y38 b3x8y39 b3x9y38 b3x9y39
private theorem b1x2y9 : check tested 4 ⟨1,2,9⟩ = true := split_box _ 3 b2x4y18 b2x4y19 b2x5y18 b2x5y19
private theorem b2x6y16 : check tested 3 ⟨2,6,16⟩ = true := split_box _ 2 b3x12y32 b3x12y33 b3x13y32 b3x13y33
private theorem b2x6y17 : check tested 3 ⟨2,6,17⟩ = true := split_box _ 2 b3x12y34 b3x12y35 b3x13y34 b3x13y35
private theorem b3x15y32 : check tested 2 ⟨3,15,32⟩ = true := split_box _ 1 b4x30y64 b4x30y65 b4x31y64 b4x31y65
private theorem b3x15y33 : check tested 2 ⟨3,15,33⟩ = true := split_box _ 1 b4x30y66 b4x30y67 b4x31y66 b4x31y67
private theorem b2x7y16 : check tested 3 ⟨2,7,16⟩ = true := split_box _ 2 b3x14y32 b3x14y33 b3x15y32 b3x15y33
private theorem b3x15y34 : check tested 2 ⟨3,15,34⟩ = true := split_box _ 1 b4x30y68 b4x30y69 b4x31y68 b4x31y69
private theorem b3x15y35 : check tested 2 ⟨3,15,35⟩ = true := split_box _ 1 b4x30y70 b4x30y71 b4x31y70 b4x31y71
private theorem b2x7y17 : check tested 3 ⟨2,7,17⟩ = true := split_box _ 2 b3x14y34 b3x14y35 b3x15y34 b3x15y35
private theorem b1x3y8 : check tested 4 ⟨1,3,8⟩ = true := split_box _ 3 b2x6y16 b2x6y17 b2x7y16 b2x7y17
private theorem b3x15y36 : check tested 2 ⟨3,15,36⟩ = true := split_box _ 1 b4x30y72 b4x30y73 b4x31y72 b4x31y73
private theorem b2x7y18 : check tested 3 ⟨2,7,18⟩ = true := split_box _ 2 b3x14y36 b3x14y37 b3x15y36 b3x15y37
private theorem b2x7y19 : check tested 3 ⟨2,7,19⟩ = true := split_box _ 2 b3x14y38 b3x14y39 b3x15y38 b3x15y39
private theorem b1x3y9 : check tested 4 ⟨1,3,9⟩ = true := split_box _ 3 b2x6y18 b2x6y19 b2x7y18 b2x7y19
private theorem b0x1y4 : check tested 5 ⟨0,1,4⟩ = true := split_box _ 4 b1x2y8 b1x2y9 b1x3y8 b1x3y9
private theorem b1x2y10 : check tested 4 ⟨1,2,10⟩ = true := split_box _ 3 b2x4y20 b2x4y21 b2x5y20 b2x5y21
private theorem b1x2y11 : check tested 4 ⟨1,2,11⟩ = true := split_box _ 3 b2x4y22 b2x4y23 b2x5y22 b2x5y23
private theorem b2x6y20 : check tested 3 ⟨2,6,20⟩ = true := split_box _ 2 b3x12y40 b3x12y41 b3x13y40 b3x13y41
private theorem b2x6y21 : check tested 3 ⟨2,6,21⟩ = true := split_box _ 2 b3x12y42 b3x12y43 b3x13y42 b3x13y43
private theorem b3x15y40 : check tested 2 ⟨3,15,40⟩ = true := split_box _ 1 b4x30y80 b4x30y81 b4x31y80 b4x31y81
private theorem b4x31y82 : check tested 1 ⟨4,31,82⟩ = true := split_box _ 0 b5x62y164 b5x62y165 b5x63y164 b5x63y165
private theorem b3x15y41 : check tested 2 ⟨3,15,41⟩ = true := split_box _ 1 b4x30y82 b4x30y83 b4x31y82 b4x31y83
private theorem b2x7y20 : check tested 3 ⟨2,7,20⟩ = true := split_box _ 2 b3x14y40 b3x14y41 b3x15y40 b3x15y41
private theorem b3x15y42 : check tested 2 ⟨3,15,42⟩ = true := split_box _ 1 b4x30y84 b4x30y85 b4x31y84 b4x31y85
private theorem b3x15y43 : check tested 2 ⟨3,15,43⟩ = true := split_box _ 1 b4x30y86 b4x30y87 b4x31y86 b4x31y87
private theorem b2x7y21 : check tested 3 ⟨2,7,21⟩ = true := split_box _ 2 b3x14y42 b3x14y43 b3x15y42 b3x15y43
private theorem b1x3y10 : check tested 4 ⟨1,3,10⟩ = true := split_box _ 3 b2x6y20 b2x6y21 b2x7y20 b2x7y21
private theorem b2x6y22 : check tested 3 ⟨2,6,22⟩ = true := split_box _ 2 b3x12y44 b3x12y45 b3x13y44 b3x13y45
private theorem b3x15y44 : check tested 2 ⟨3,15,44⟩ = true := split_box _ 1 b4x30y88 b4x30y89 b4x31y88 b4x31y89
private theorem b2x7y22 : check tested 3 ⟨2,7,22⟩ = true := split_box _ 2 b3x14y44 b3x14y45 b3x15y44 b3x15y45
private theorem b2x7y23 : check tested 3 ⟨2,7,23⟩ = true := split_box _ 2 b3x14y46 b3x14y47 b3x15y46 b3x15y47
private theorem b1x3y11 : check tested 4 ⟨1,3,11⟩ = true := split_box _ 3 b2x6y22 b2x6y23 b2x7y22 b2x7y23
private theorem b0x1y5 : check tested 5 ⟨0,1,5⟩ = true := split_box _ 4 b1x2y10 b1x2y11 b1x3y10 b1x3y11
private theorem b0x2y0 : check tested 5 ⟨0,2,0⟩ = true := check_of_pruning (by decide) _
private theorem b0x2y1 : check tested 5 ⟨0,2,1⟩ = true := check_of_pruning (by decide) _
private theorem b3x17y16 : check tested 2 ⟨3,17,16⟩ = true := check_of_pruning (by decide) _
private theorem b2x8y8 : check tested 3 ⟨2,8,8⟩ = true := split_box _ 2 b3x16y16 b3x16y17 b3x17y16 b3x17y17
private theorem b2x8y9 : check tested 3 ⟨2,8,9⟩ = true := split_box _ 2 b3x16y18 b3x16y19 b3x17y18 b3x17y19
private theorem b2x9y8 : check tested 3 ⟨2,9,8⟩ = true := check_of_pruning (by decide) _
private theorem b1x4y4 : check tested 4 ⟨1,4,4⟩ = true := split_box _ 3 b2x8y8 b2x8y9 b2x9y8 b2x9y9
private theorem b3x16y21 : check tested 2 ⟨3,16,21⟩ = true := split_box _ 1 b4x32y42 b4x32y43 b4x33y42 b4x33y43
private theorem b2x8y10 : check tested 3 ⟨2,8,10⟩ = true := split_box _ 2 b3x16y20 b3x16y21 b3x17y20 b3x17y21
private theorem b3x16y22 : check tested 2 ⟨3,16,22⟩ = true := split_box _ 1 b4x32y44 b4x32y45 b4x33y44 b4x33y45
private theorem b3x16y23 : check tested 2 ⟨3,16,23⟩ = true := split_box _ 1 b4x32y46 b4x32y47 b4x33y46 b4x33y47
private theorem b2x8y11 : check tested 3 ⟨2,8,11⟩ = true := split_box _ 2 b3x16y22 b3x16y23 b3x17y22 b3x17y23
private theorem b1x4y5 : check tested 4 ⟨1,4,5⟩ = true := split_box _ 3 b2x8y10 b2x8y11 b2x9y10 b2x9y11
private theorem b1x5y4 : check tested 4 ⟨1,5,4⟩ = true := check_of_pruning (by decide) _
private theorem b2x11y10 : check tested 3 ⟨2,11,10⟩ = true := check_of_pruning (by decide) _
private theorem b1x5y5 : check tested 4 ⟨1,5,5⟩ = true := split_box _ 3 b2x10y10 b2x10y11 b2x11y10 b2x11y11
private theorem b0x2y2 : check tested 5 ⟨0,2,2⟩ = true := split_box _ 4 b1x4y4 b1x4y5 b1x5y4 b1x5y5
private theorem b2x8y12 : check tested 3 ⟨2,8,12⟩ = true := split_box _ 2 b3x16y24 b3x16y25 b3x17y24 b3x17y25
private theorem b2x8y13 : check tested 3 ⟨2,8,13⟩ = true := split_box _ 2 b3x16y26 b3x16y27 b3x17y26 b3x17y27
private theorem b1x4y6 : check tested 4 ⟨1,4,6⟩ = true := split_box _ 3 b2x8y12 b2x8y13 b2x9y12 b2x9y13
private theorem b2x8y14 : check tested 3 ⟨2,8,14⟩ = true := split_box _ 2 b3x16y28 b3x16y29 b3x17y28 b3x17y29
private theorem b2x8y15 : check tested 3 ⟨2,8,15⟩ = true := split_box _ 2 b3x16y30 b3x16y31 b3x17y30 b3x17y31
private theorem b2x9y14 : check tested 3 ⟨2,9,14⟩ = true := split_box _ 2 b3x18y28 b3x18y29 b3x19y28 b3x19y29
private theorem b2x9y15 : check tested 3 ⟨2,9,15⟩ = true := split_box _ 2 b3x18y30 b3x18y31 b3x19y30 b3x19y31
private theorem b1x4y7 : check tested 4 ⟨1,4,7⟩ = true := split_box _ 3 b2x8y14 b2x8y15 b2x9y14 b2x9y15
private theorem b2x10y13 : check tested 3 ⟨2,10,13⟩ = true := split_box _ 2 b3x20y26 b3x20y27 b3x21y26 b3x21y27
private theorem b2x11y12 : check tested 3 ⟨2,11,12⟩ = true := split_box _ 2 b3x22y24 b3x22y25 b3x23y24 b3x23y25
private theorem b2x11y13 : check tested 3 ⟨2,11,13⟩ = true := split_box _ 2 b3x22y26 b3x22y27 b3x23y26 b3x23y27
private theorem b1x5y6 : check tested 4 ⟨1,5,6⟩ = true := split_box _ 3 b2x10y12 b2x10y13 b2x11y12 b2x11y13
private theorem b2x10y14 : check tested 3 ⟨2,10,14⟩ = true := split_box _ 2 b3x20y28 b3x20y29 b3x21y28 b3x21y29
private theorem b2x10y15 : check tested 3 ⟨2,10,15⟩ = true := split_box _ 2 b3x20y30 b3x20y31 b3x21y30 b3x21y31
private theorem b2x11y14 : check tested 3 ⟨2,11,14⟩ = true := split_box _ 2 b3x22y28 b3x22y29 b3x23y28 b3x23y29
private theorem b2x11y15 : check tested 3 ⟨2,11,15⟩ = true := split_box _ 2 b3x22y30 b3x22y31 b3x23y30 b3x23y31
private theorem b1x5y7 : check tested 4 ⟨1,5,7⟩ = true := split_box _ 3 b2x10y14 b2x10y15 b2x11y14 b2x11y15
private theorem b0x2y3 : check tested 5 ⟨0,2,3⟩ = true := split_box _ 4 b1x4y6 b1x4y7 b1x5y6 b1x5y7
private theorem b3x16y32 : check tested 2 ⟨3,16,32⟩ = true := split_box _ 1 b4x32y64 b4x32y65 b4x33y64 b4x33y65
private theorem b3x16y33 : check tested 2 ⟨3,16,33⟩ = true := split_box _ 1 b4x32y66 b4x32y67 b4x33y66 b4x33y67
private theorem b2x8y16 : check tested 3 ⟨2,8,16⟩ = true := split_box _ 2 b3x16y32 b3x16y33 b3x17y32 b3x17y33
private theorem b3x16y34 : check tested 2 ⟨3,16,34⟩ = true := split_box _ 1 b4x32y68 b4x32y69 b4x33y68 b4x33y69
private theorem b3x16y35 : check tested 2 ⟨3,16,35⟩ = true := split_box _ 1 b4x32y70 b4x32y71 b4x33y70 b4x33y71
private theorem b2x8y17 : check tested 3 ⟨2,8,17⟩ = true := split_box _ 2 b3x16y34 b3x16y35 b3x17y34 b3x17y35
private theorem b2x9y16 : check tested 3 ⟨2,9,16⟩ = true := split_box _ 2 b3x18y32 b3x18y33 b3x19y32 b3x19y33
private theorem b2x9y17 : check tested 3 ⟨2,9,17⟩ = true := split_box _ 2 b3x18y34 b3x18y35 b3x19y34 b3x19y35
private theorem b1x4y8 : check tested 4 ⟨1,4,8⟩ = true := split_box _ 3 b2x8y16 b2x8y17 b2x9y16 b2x9y17
private theorem b3x16y36 : check tested 2 ⟨3,16,36⟩ = true := split_box _ 1 b4x32y72 b4x32y73 b4x33y72 b4x33y73
private theorem b3x16y37 : check tested 2 ⟨3,16,37⟩ = true := split_box _ 1 b4x32y74 b4x32y75 b4x33y74 b4x33y75
private theorem b2x8y18 : check tested 3 ⟨2,8,18⟩ = true := split_box _ 2 b3x16y36 b3x16y37 b3x17y36 b3x17y37
private theorem b2x8y19 : check tested 3 ⟨2,8,19⟩ = true := split_box _ 2 b3x16y38 b3x16y39 b3x17y38 b3x17y39
private theorem b2x9y18 : check tested 3 ⟨2,9,18⟩ = true := split_box _ 2 b3x18y36 b3x18y37 b3x19y36 b3x19y37
private theorem b2x9y19 : check tested 3 ⟨2,9,19⟩ = true := split_box _ 2 b3x18y38 b3x18y39 b3x19y38 b3x19y39
private theorem b1x4y9 : check tested 4 ⟨1,4,9⟩ = true := split_box _ 3 b2x8y18 b2x8y19 b2x9y18 b2x9y19
private theorem b2x10y16 : check tested 3 ⟨2,10,16⟩ = true := split_box _ 2 b3x20y32 b3x20y33 b3x21y32 b3x21y33
private theorem b2x10y17 : check tested 3 ⟨2,10,17⟩ = true := split_box _ 2 b3x20y34 b3x20y35 b3x21y34 b3x21y35
private theorem b3x23y33 : check tested 2 ⟨3,23,33⟩ = true := split_box _ 1 b4x46y66 b4x46y67 b4x47y66 b4x47y67
private theorem b2x11y16 : check tested 3 ⟨2,11,16⟩ = true := split_box _ 2 b3x22y32 b3x22y33 b3x23y32 b3x23y33
private theorem b2x11y17 : check tested 3 ⟨2,11,17⟩ = true := split_box _ 2 b3x22y34 b3x22y35 b3x23y34 b3x23y35
private theorem b1x5y8 : check tested 4 ⟨1,5,8⟩ = true := split_box _ 3 b2x10y16 b2x10y17 b2x11y16 b2x11y17
private theorem b2x10y18 : check tested 3 ⟨2,10,18⟩ = true := split_box _ 2 b3x20y36 b3x20y37 b3x21y36 b3x21y37
private theorem b2x10y19 : check tested 3 ⟨2,10,19⟩ = true := split_box _ 2 b3x20y38 b3x20y39 b3x21y38 b3x21y39
private theorem b2x11y18 : check tested 3 ⟨2,11,18⟩ = true := split_box _ 2 b3x22y36 b3x22y37 b3x23y36 b3x23y37
private theorem b2x11y19 : check tested 3 ⟨2,11,19⟩ = true := split_box _ 2 b3x22y38 b3x22y39 b3x23y38 b3x23y39
private theorem b1x5y9 : check tested 4 ⟨1,5,9⟩ = true := split_box _ 3 b2x10y18 b2x10y19 b2x11y18 b2x11y19
private theorem b0x2y4 : check tested 5 ⟨0,2,4⟩ = true := split_box _ 4 b1x4y8 b1x4y9 b1x5y8 b1x5y9
private theorem b3x16y40 : check tested 2 ⟨3,16,40⟩ = true := split_box _ 1 b4x32y80 b4x32y81 b4x33y80 b4x33y81
private theorem b2x8y20 : check tested 3 ⟨2,8,20⟩ = true := split_box _ 2 b3x16y40 b3x16y41 b3x17y40 b3x17y41
private theorem b2x8y21 : check tested 3 ⟨2,8,21⟩ = true := split_box _ 2 b3x16y42 b3x16y43 b3x17y42 b3x17y43
private theorem b2x9y20 : check tested 3 ⟨2,9,20⟩ = true := split_box _ 2 b3x18y40 b3x18y41 b3x19y40 b3x19y41
private theorem b2x9y21 : check tested 3 ⟨2,9,21⟩ = true := split_box _ 2 b3x18y42 b3x18y43 b3x19y42 b3x19y43
private theorem b1x4y10 : check tested 4 ⟨1,4,10⟩ = true := split_box _ 3 b2x8y20 b2x8y21 b2x9y20 b2x9y21
private theorem b2x8y22 : check tested 3 ⟨2,8,22⟩ = true := split_box _ 2 b3x16y44 b3x16y45 b3x17y44 b3x17y45
private theorem b2x9y22 : check tested 3 ⟨2,9,22⟩ = true := split_box _ 2 b3x18y44 b3x18y45 b3x19y44 b3x19y45
private theorem b1x4y11 : check tested 4 ⟨1,4,11⟩ = true := split_box _ 3 b2x8y22 b2x8y23 b2x9y22 b2x9y23
private theorem b2x10y20 : check tested 3 ⟨2,10,20⟩ = true := split_box _ 2 b3x20y40 b3x20y41 b3x21y40 b3x21y41
private theorem b2x10y21 : check tested 3 ⟨2,10,21⟩ = true := split_box _ 2 b3x20y42 b3x20y43 b3x21y42 b3x21y43
private theorem b3x23y40 : check tested 2 ⟨3,23,40⟩ = true := split_box _ 1 b4x46y80 b4x46y81 b4x47y80 b4x47y81
private theorem b3x23y41 : check tested 2 ⟨3,23,41⟩ = true := split_box _ 1 b4x46y82 b4x46y83 b4x47y82 b4x47y83
private theorem b2x11y20 : check tested 3 ⟨2,11,20⟩ = true := split_box _ 2 b3x22y40 b3x22y41 b3x23y40 b3x23y41
private theorem b3x23y42 : check tested 2 ⟨3,23,42⟩ = true := split_box _ 1 b4x46y84 b4x46y85 b4x47y84 b4x47y85
private theorem b3x23y43 : check tested 2 ⟨3,23,43⟩ = true := split_box _ 1 b4x46y86 b4x46y87 b4x47y86 b4x47y87
private theorem b2x11y21 : check tested 3 ⟨2,11,21⟩ = true := split_box _ 2 b3x22y42 b3x22y43 b3x23y42 b3x23y43
private theorem b1x5y10 : check tested 4 ⟨1,5,10⟩ = true := split_box _ 3 b2x10y20 b2x10y21 b2x11y20 b2x11y21
private theorem b2x10y22 : check tested 3 ⟨2,10,22⟩ = true := split_box _ 2 b3x20y44 b3x20y45 b3x21y44 b3x21y45
private theorem b2x10y23 : check tested 3 ⟨2,10,23⟩ = true := split_box _ 2 b3x20y46 b3x20y47 b3x21y46 b3x21y47
private theorem b2x11y22 : check tested 3 ⟨2,11,22⟩ = true := split_box _ 2 b3x22y44 b3x22y45 b3x23y44 b3x23y45
private theorem b2x11y23 : check tested 3 ⟨2,11,23⟩ = true := split_box _ 2 b3x22y46 b3x22y47 b3x23y46 b3x23y47
private theorem b1x5y11 : check tested 4 ⟨1,5,11⟩ = true := split_box _ 3 b2x10y22 b2x10y23 b2x11y22 b2x11y23
private theorem b0x2y5 : check tested 5 ⟨0,2,5⟩ = true := split_box _ 4 b1x4y10 b1x4y11 b1x5y10 b1x5y11
private theorem b0x3y0 : check tested 5 ⟨0,3,0⟩ = true := check_of_pruning (by decide) _
private theorem b0x3y1 : check tested 5 ⟨0,3,1⟩ = true := check_of_pruning (by decide) _
private theorem b0x3y2 : check tested 5 ⟨0,3,2⟩ = true := check_of_pruning (by decide) _
private theorem b3x25y24 : check tested 2 ⟨3,25,24⟩ = true := check_of_pruning (by decide) _
private theorem b2x12y12 : check tested 3 ⟨2,12,12⟩ = true := split_box _ 2 b3x24y24 b3x24y25 b3x25y24 b3x25y25
private theorem b2x12y13 : check tested 3 ⟨2,12,13⟩ = true := split_box _ 2 b3x24y26 b3x24y27 b3x25y26 b3x25y27
private theorem b2x13y12 : check tested 3 ⟨2,13,12⟩ = true := check_of_pruning (by decide) _
private theorem b3x27y26 : check tested 2 ⟨3,27,26⟩ = true := check_of_pruning (by decide) _
private theorem b2x13y13 : check tested 3 ⟨2,13,13⟩ = true := split_box _ 2 b3x26y26 b3x26y27 b3x27y26 b3x27y27
private theorem b1x6y6 : check tested 4 ⟨1,6,6⟩ = true := split_box _ 3 b2x12y12 b2x12y13 b2x13y12 b2x13y13
private theorem b2x12y14 : check tested 3 ⟨2,12,14⟩ = true := split_box _ 2 b3x24y28 b3x24y29 b3x25y28 b3x25y29
private theorem b2x12y15 : check tested 3 ⟨2,12,15⟩ = true := split_box _ 2 b3x24y30 b3x24y31 b3x25y30 b3x25y31
private theorem b2x13y14 : check tested 3 ⟨2,13,14⟩ = true := split_box _ 2 b3x26y28 b3x26y29 b3x27y28 b3x27y29
private theorem b2x13y15 : check tested 3 ⟨2,13,15⟩ = true := split_box _ 2 b3x26y30 b3x26y31 b3x27y30 b3x27y31
private theorem b1x6y7 : check tested 4 ⟨1,6,7⟩ = true := split_box _ 3 b2x12y14 b2x12y15 b2x13y14 b2x13y15
private theorem b1x7y6 : check tested 4 ⟨1,7,6⟩ = true := check_of_pruning (by decide) _
private theorem b3x29y28 : check tested 2 ⟨3,29,28⟩ = true := check_of_pruning (by decide) _
private theorem b2x14y14 : check tested 3 ⟨2,14,14⟩ = true := split_box _ 2 b3x28y28 b3x28y29 b3x29y28 b3x29y29
private theorem b2x15y14 : check tested 3 ⟨2,15,14⟩ = true := check_of_pruning (by decide) _
private theorem b1x7y7 : check tested 4 ⟨1,7,7⟩ = true := split_box _ 3 b2x14y14 b2x14y15 b2x15y14 b2x15y15
private theorem b0x3y3 : check tested 5 ⟨0,3,3⟩ = true := split_box _ 4 b1x6y6 b1x6y7 b1x7y6 b1x7y7
private theorem b2x12y16 : check tested 3 ⟨2,12,16⟩ = true := split_box _ 2 b3x24y32 b3x24y33 b3x25y32 b3x25y33
private theorem b2x12y17 : check tested 3 ⟨2,12,17⟩ = true := split_box _ 2 b3x24y34 b3x24y35 b3x25y34 b3x25y35
private theorem b2x13y16 : check tested 3 ⟨2,13,16⟩ = true := split_box _ 2 b3x26y32 b3x26y33 b3x27y32 b3x27y33
private theorem b1x6y8 : check tested 4 ⟨1,6,8⟩ = true := split_box _ 3 b2x12y16 b2x12y17 b2x13y16 b2x13y17
private theorem b2x12y18 : check tested 3 ⟨2,12,18⟩ = true := split_box _ 2 b3x24y36 b3x24y37 b3x25y36 b3x25y37
private theorem b2x12y19 : check tested 3 ⟨2,12,19⟩ = true := split_box _ 2 b3x24y38 b3x24y39 b3x25y38 b3x25y39
private theorem b2x13y19 : check tested 3 ⟨2,13,19⟩ = true := split_box _ 2 b3x26y38 b3x26y39 b3x27y38 b3x27y39
private theorem b1x6y9 : check tested 4 ⟨1,6,9⟩ = true := split_box _ 3 b2x12y18 b2x12y19 b2x13y18 b2x13y19
private theorem b1x7y8 : check tested 4 ⟨1,7,8⟩ = true := split_box _ 3 b2x14y16 b2x14y17 b2x15y16 b2x15y17
private theorem b1x7y9 : check tested 4 ⟨1,7,9⟩ = true := split_box _ 3 b2x14y18 b2x14y19 b2x15y18 b2x15y19
private theorem b0x3y4 : check tested 5 ⟨0,3,4⟩ = true := split_box _ 4 b1x6y8 b1x6y9 b1x7y8 b1x7y9
private theorem b3x24y40 : check tested 2 ⟨3,24,40⟩ = true := split_box _ 1 b4x48y80 b4x48y81 b4x49y80 b4x49y81
private theorem b3x24y41 : check tested 2 ⟨3,24,41⟩ = true := split_box _ 1 b4x48y82 b4x48y83 b4x49y82 b4x49y83
private theorem b2x12y20 : check tested 3 ⟨2,12,20⟩ = true := split_box _ 2 b3x24y40 b3x24y41 b3x25y40 b3x25y41
private theorem b3x24y42 : check tested 2 ⟨3,24,42⟩ = true := split_box _ 1 b4x48y84 b4x48y85 b4x49y84 b4x49y85
private theorem b2x12y21 : check tested 3 ⟨2,12,21⟩ = true := split_box _ 2 b3x24y42 b3x24y43 b3x25y42 b3x25y43
private theorem b2x13y20 : check tested 3 ⟨2,13,20⟩ = true := split_box _ 2 b3x26y40 b3x26y41 b3x27y40 b3x27y41
private theorem b2x13y21 : check tested 3 ⟨2,13,21⟩ = true := split_box _ 2 b3x26y42 b3x26y43 b3x27y42 b3x27y43
private theorem b1x6y10 : check tested 4 ⟨1,6,10⟩ = true := split_box _ 3 b2x12y20 b2x12y21 b2x13y20 b2x13y21
private theorem b2x12y22 : check tested 3 ⟨2,12,22⟩ = true := split_box _ 2 b3x24y44 b3x24y45 b3x25y44 b3x25y45
private theorem b2x13y22 : check tested 3 ⟨2,13,22⟩ = true := split_box _ 2 b3x26y44 b3x26y45 b3x27y44 b3x27y45
private theorem b2x13y23 : check tested 3 ⟨2,13,23⟩ = true := split_box _ 2 b3x26y46 b3x26y47 b3x27y46 b3x27y47
private theorem b1x6y11 : check tested 4 ⟨1,6,11⟩ = true := split_box _ 3 b2x12y22 b2x12y23 b2x13y22 b2x13y23
private theorem b2x14y20 : check tested 3 ⟨2,14,20⟩ = true := split_box _ 2 b3x28y40 b3x28y41 b3x29y40 b3x29y41
private theorem b2x14y21 : check tested 3 ⟨2,14,21⟩ = true := split_box _ 2 b3x28y42 b3x28y43 b3x29y42 b3x29y43
private theorem b2x15y20 : check tested 3 ⟨2,15,20⟩ = true := split_box _ 2 b3x30y40 b3x30y41 b3x31y40 b3x31y41
private theorem b3x31y43 : check tested 2 ⟨3,31,43⟩ = true := split_box _ 1 b4x62y86 b4x62y87 b4x63y86 b4x63y87
private theorem b2x15y21 : check tested 3 ⟨2,15,21⟩ = true := split_box _ 2 b3x30y42 b3x30y43 b3x31y42 b3x31y43
private theorem b1x7y10 : check tested 4 ⟨1,7,10⟩ = true := split_box _ 3 b2x14y20 b2x14y21 b2x15y20 b2x15y21
private theorem b2x14y22 : check tested 3 ⟨2,14,22⟩ = true := split_box _ 2 b3x28y44 b3x28y45 b3x29y44 b3x29y45
private theorem b2x14y23 : check tested 3 ⟨2,14,23⟩ = true := split_box _ 2 b3x28y46 b3x28y47 b3x29y46 b3x29y47
private theorem b3x31y44 : check tested 2 ⟨3,31,44⟩ = true := split_box _ 1 b4x62y88 b4x62y89 b4x63y88 b4x63y89
private theorem b2x15y22 : check tested 3 ⟨2,15,22⟩ = true := split_box _ 2 b3x30y44 b3x30y45 b3x31y44 b3x31y45
private theorem b2x15y23 : check tested 3 ⟨2,15,23⟩ = true := split_box _ 2 b3x30y46 b3x30y47 b3x31y46 b3x31y47
private theorem b1x7y11 : check tested 4 ⟨1,7,11⟩ = true := split_box _ 3 b2x14y22 b2x14y23 b2x15y22 b2x15y23
private theorem b0x3y5 : check tested 5 ⟨0,3,5⟩ = true := split_box _ 4 b1x6y10 b1x6y11 b1x7y10 b1x7y11
private theorem b0x4y0 : check tested 5 ⟨0,4,0⟩ = true := check_of_pruning (by decide) _
private theorem b0x4y1 : check tested 5 ⟨0,4,1⟩ = true := check_of_pruning (by decide) _
private theorem b0x4y2 : check tested 5 ⟨0,4,2⟩ = true := check_of_pruning (by decide) _
private theorem b0x4y3 : check tested 5 ⟨0,4,3⟩ = true := check_of_pruning (by decide) _
private theorem b2x17y16 : check tested 3 ⟨2,17,16⟩ = true := check_of_pruning (by decide) _
private theorem b1x8y8 : check tested 4 ⟨1,8,8⟩ = true := split_box _ 3 b2x16y16 b2x16y17 b2x17y16 b2x17y17
private theorem b1x8y9 : check tested 4 ⟨1,8,9⟩ = true := split_box _ 3 b2x16y18 b2x16y19 b2x17y18 b2x17y19
private theorem b1x9y8 : check tested 4 ⟨1,9,8⟩ = true := check_of_pruning (by decide) _
private theorem b2x19y18 : check tested 3 ⟨2,19,18⟩ = true := check_of_pruning (by decide) _
private theorem b1x9y9 : check tested 4 ⟨1,9,9⟩ = true := split_box _ 3 b2x18y18 b2x18y19 b2x19y18 b2x19y19
private theorem b0x4y4 : check tested 5 ⟨0,4,4⟩ = true := split_box _ 4 b1x8y8 b1x8y9 b1x9y8 b1x9y9
private theorem b2x16y20 : check tested 3 ⟨2,16,20⟩ = true := split_box _ 2 b3x32y40 b3x32y41 b3x33y40 b3x33y41
private theorem b3x32y42 : check tested 2 ⟨3,32,42⟩ = true := split_box _ 1 b4x64y84 b4x64y85 b4x65y84 b4x65y85
private theorem b3x32y43 : check tested 2 ⟨3,32,43⟩ = true := split_box _ 1 b4x64y86 b4x64y87 b4x65y86 b4x65y87
private theorem b2x16y21 : check tested 3 ⟨2,16,21⟩ = true := split_box _ 2 b3x32y42 b3x32y43 b3x33y42 b3x33y43
private theorem b2x17y20 : check tested 3 ⟨2,17,20⟩ = true := split_box _ 2 b3x34y40 b3x34y41 b3x35y40 b3x35y41
private theorem b2x17y21 : check tested 3 ⟨2,17,21⟩ = true := split_box _ 2 b3x34y42 b3x34y43 b3x35y42 b3x35y43
private theorem b1x8y10 : check tested 4 ⟨1,8,10⟩ = true := split_box _ 3 b2x16y20 b2x16y21 b2x17y20 b2x17y21
private theorem b2x16y22 : check tested 3 ⟨2,16,22⟩ = true := split_box _ 2 b3x32y44 b3x32y45 b3x33y44 b3x33y45
private theorem b2x16y23 : check tested 3 ⟨2,16,23⟩ = true := split_box _ 2 b3x32y46 b3x32y47 b3x33y46 b3x33y47
private theorem b2x17y22 : check tested 3 ⟨2,17,22⟩ = true := split_box _ 2 b3x34y44 b3x34y45 b3x35y44 b3x35y45
private theorem b2x17y23 : check tested 3 ⟨2,17,23⟩ = true := split_box _ 2 b3x34y46 b3x34y47 b3x35y46 b3x35y47
private theorem b1x8y11 : check tested 4 ⟨1,8,11⟩ = true := split_box _ 3 b2x16y22 b2x16y23 b2x17y22 b2x17y23
private theorem b2x18y20 : check tested 3 ⟨2,18,20⟩ = true := split_box _ 2 b3x36y40 b3x36y41 b3x37y40 b3x37y41
private theorem b2x18y21 : check tested 3 ⟨2,18,21⟩ = true := split_box _ 2 b3x36y42 b3x36y43 b3x37y42 b3x37y43
private theorem b2x19y20 : check tested 3 ⟨2,19,20⟩ = true := split_box _ 2 b3x38y40 b3x38y41 b3x39y40 b3x39y41
private theorem b3x39y43 : check tested 2 ⟨3,39,43⟩ = true := split_box _ 1 b4x78y86 b4x78y87 b4x79y86 b4x79y87
private theorem b2x19y21 : check tested 3 ⟨2,19,21⟩ = true := split_box _ 2 b3x38y42 b3x38y43 b3x39y42 b3x39y43
private theorem b1x9y10 : check tested 4 ⟨1,9,10⟩ = true := split_box _ 3 b2x18y20 b2x18y21 b2x19y20 b2x19y21
private theorem b2x18y22 : check tested 3 ⟨2,18,22⟩ = true := split_box _ 2 b3x36y44 b3x36y45 b3x37y44 b3x37y45
private theorem b2x18y23 : check tested 3 ⟨2,18,23⟩ = true := split_box _ 2 b3x36y46 b3x36y47 b3x37y46 b3x37y47
private theorem b3x38y44 : check tested 2 ⟨3,38,44⟩ = true := split_box _ 1 b4x76y88 b4x76y89 b4x77y88 b4x77y89
private theorem b3x38y45 : check tested 2 ⟨3,38,45⟩ = true := split_box _ 1 b4x76y90 b4x76y91 b4x77y90 b4x77y91
private theorem b3x39y44 : check tested 2 ⟨3,39,44⟩ = true := split_box _ 1 b4x78y88 b4x78y89 b4x79y88 b4x79y89
private theorem b3x39y45 : check tested 2 ⟨3,39,45⟩ = true := split_box _ 1 b4x78y90 b4x78y91 b4x79y90 b4x79y91
private theorem b2x19y22 : check tested 3 ⟨2,19,22⟩ = true := split_box _ 2 b3x38y44 b3x38y45 b3x39y44 b3x39y45
private theorem b3x38y46 : check tested 2 ⟨3,38,46⟩ = true := split_box _ 1 b4x76y92 b4x76y93 b4x77y92 b4x77y93
private theorem b3x38y47 : check tested 2 ⟨3,38,47⟩ = true := split_box _ 1 b4x76y94 b4x76y95 b4x77y94 b4x77y95
private theorem b4x79y93 : check tested 1 ⟨4,79,93⟩ = true := split_box _ 0 b5x158y186 b5x158y187 b5x159y186 b5x159y187
private theorem b3x39y46 : check tested 2 ⟨3,39,46⟩ = true := split_box _ 1 b4x78y92 b4x78y93 b4x79y92 b4x79y93
private theorem b3x39y47 : check tested 2 ⟨3,39,47⟩ = true := split_box _ 1 b4x78y94 b4x78y95 b4x79y94 b4x79y95
private theorem b2x19y23 : check tested 3 ⟨2,19,23⟩ = true := split_box _ 2 b3x38y46 b3x38y47 b3x39y46 b3x39y47
private theorem b1x9y11 : check tested 4 ⟨1,9,11⟩ = true := split_box _ 3 b2x18y22 b2x18y23 b2x19y22 b2x19y23
private theorem b0x4y5 : check tested 5 ⟨0,4,5⟩ = true := split_box _ 4 b1x8y10 b1x8y11 b1x9y10 b1x9y11
private theorem b0x5y0 : check tested 5 ⟨0,5,0⟩ = true := check_of_pruning (by decide) _
private theorem b0x5y1 : check tested 5 ⟨0,5,1⟩ = true := check_of_pruning (by decide) _
private theorem b0x5y2 : check tested 5 ⟨0,5,2⟩ = true := check_of_pruning (by decide) _
private theorem b0x5y3 : check tested 5 ⟨0,5,3⟩ = true := check_of_pruning (by decide) _
private theorem b0x5y4 : check tested 5 ⟨0,5,4⟩ = true := check_of_pruning (by decide) _
private theorem b3x41y40 : check tested 2 ⟨3,41,40⟩ = true := check_of_pruning (by decide) _
private theorem b2x20y20 : check tested 3 ⟨2,20,20⟩ = true := split_box _ 2 b3x40y40 b3x40y41 b3x41y40 b3x41y41
private theorem b3x40y43 : check tested 2 ⟨3,40,43⟩ = true := split_box _ 1 b4x80y86 b4x80y87 b4x81y86 b4x81y87
private theorem b2x20y21 : check tested 3 ⟨2,20,21⟩ = true := split_box _ 2 b3x40y42 b3x40y43 b3x41y42 b3x41y43
private theorem b2x21y20 : check tested 3 ⟨2,21,20⟩ = true := check_of_pruning (by decide) _
private theorem b3x43y42 : check tested 2 ⟨3,43,42⟩ = true := check_of_pruning (by decide) _
private theorem b2x21y21 : check tested 3 ⟨2,21,21⟩ = true := split_box _ 2 b3x42y42 b3x42y43 b3x43y42 b3x43y43
private theorem b1x10y10 : check tested 4 ⟨1,10,10⟩ = true := split_box _ 3 b2x20y20 b2x20y21 b2x21y20 b2x21y21
private theorem b3x40y44 : check tested 2 ⟨3,40,44⟩ = true := split_box _ 1 b4x80y88 b4x80y89 b4x81y88 b4x81y89
private theorem b3x40y45 : check tested 2 ⟨3,40,45⟩ = true := split_box _ 1 b4x80y90 b4x80y91 b4x81y90 b4x81y91
private theorem b3x41y45 : check tested 2 ⟨3,41,45⟩ = true := split_box _ 1 b4x82y90 b4x82y91 b4x83y90 b4x83y91
private theorem b2x20y22 : check tested 3 ⟨2,20,22⟩ = true := split_box _ 2 b3x40y44 b3x40y45 b3x41y44 b3x41y45
private theorem b3x40y46 : check tested 2 ⟨3,40,46⟩ = true := split_box _ 1 b4x80y92 b4x80y93 b4x81y92 b4x81y93
private theorem b3x40y47 : check tested 2 ⟨3,40,47⟩ = true := split_box _ 1 b4x80y94 b4x80y95 b4x81y94 b4x81y95
private theorem b3x41y46 : check tested 2 ⟨3,41,46⟩ = true := split_box _ 1 b4x82y92 b4x82y93 b4x83y92 b4x83y93
private theorem b3x41y47 : check tested 2 ⟨3,41,47⟩ = true := split_box _ 1 b4x82y94 b4x82y95 b4x83y94 b4x83y95
private theorem b2x20y23 : check tested 3 ⟨2,20,23⟩ = true := split_box _ 2 b3x40y46 b3x40y47 b3x41y46 b3x41y47
private theorem b2x21y22 : check tested 3 ⟨2,21,22⟩ = true := split_box _ 2 b3x42y44 b3x42y45 b3x43y44 b3x43y45
private theorem b3x42y46 : check tested 2 ⟨3,42,46⟩ = true := split_box _ 1 b4x84y92 b4x84y93 b4x85y92 b4x85y93
private theorem b3x42y47 : check tested 2 ⟨3,42,47⟩ = true := split_box _ 1 b4x84y94 b4x84y95 b4x85y94 b4x85y95
private theorem b3x43y46 : check tested 2 ⟨3,43,46⟩ = true := split_box _ 1 b4x86y92 b4x86y93 b4x87y92 b4x87y93
private theorem b3x43y47 : check tested 2 ⟨3,43,47⟩ = true := split_box _ 1 b4x86y94 b4x86y95 b4x87y94 b4x87y95
private theorem b2x21y23 : check tested 3 ⟨2,21,23⟩ = true := split_box _ 2 b3x42y46 b3x42y47 b3x43y46 b3x43y47
private theorem b1x10y11 : check tested 4 ⟨1,10,11⟩ = true := split_box _ 3 b2x20y22 b2x20y23 b2x21y22 b2x21y23
private theorem b1x11y10 : check tested 4 ⟨1,11,10⟩ = true := check_of_pruning (by decide) _
private theorem b3x45y44 : check tested 2 ⟨3,45,44⟩ = true := check_of_pruning (by decide) _
private theorem b4x91y90 : check tested 1 ⟨4,91,90⟩ = true := check_of_pruning (by decide) _
private theorem b3x45y45 : check tested 2 ⟨3,45,45⟩ = true := split_box _ 1 b4x90y90 b4x90y91 b4x91y90 b4x91y91
private theorem b2x22y22 : check tested 3 ⟨2,22,22⟩ = true := split_box _ 2 b3x44y44 b3x44y45 b3x45y44 b3x45y45
private theorem b3x44y46 : check tested 2 ⟨3,44,46⟩ = true := split_box _ 1 b4x88y92 b4x88y93 b4x89y92 b4x89y93
private theorem b3x44y47 : check tested 2 ⟨3,44,47⟩ = true := split_box _ 1 b4x88y94 b4x88y95 b4x89y94 b4x89y95
private theorem b3x45y46 : check tested 2 ⟨3,45,46⟩ = true := split_box _ 1 b4x90y92 b4x90y93 b4x91y92 b4x91y93
private theorem b3x45y47 : check tested 2 ⟨3,45,47⟩ = true := split_box _ 1 b4x90y94 b4x90y95 b4x91y94 b4x91y95
private theorem b2x22y23 : check tested 3 ⟨2,22,23⟩ = true := split_box _ 2 b3x44y46 b3x44y47 b3x45y46 b3x45y47
private theorem b2x23y22 : check tested 3 ⟨2,23,22⟩ = true := check_of_pruning (by decide) _
private theorem b4x93y92 : check tested 1 ⟨4,93,92⟩ = true := check_of_pruning (by decide) _
private theorem b3x46y46 : check tested 2 ⟨3,46,46⟩ = true := split_box _ 1 b4x92y92 b4x92y93 b4x93y92 b4x93y93
private theorem b3x46y47 : check tested 2 ⟨3,46,47⟩ = true := split_box _ 1 b4x92y94 b4x92y95 b4x93y94 b4x93y95
private theorem b3x47y46 : check tested 2 ⟨3,47,46⟩ = true := check_of_pruning (by decide) _
private theorem b4x95y94 : check tested 1 ⟨4,95,94⟩ = true := check_of_pruning (by decide) _
private theorem b5x191y190 : check tested 0 ⟨5,191,190⟩ = true := check_of_pruning (by decide) _
private theorem b4x95y95 : check tested 1 ⟨4,95,95⟩ = true := split_box _ 0 b5x190y190 b5x190y191 b5x191y190 b5x191y191
private theorem b3x47y47 : check tested 2 ⟨3,47,47⟩ = true := split_box _ 1 b4x94y94 b4x94y95 b4x95y94 b4x95y95
private theorem b2x23y23 : check tested 3 ⟨2,23,23⟩ = true := split_box _ 2 b3x46y46 b3x46y47 b3x47y46 b3x47y47
private theorem b1x11y11 : check tested 4 ⟨1,11,11⟩ = true := split_box _ 3 b2x22y22 b2x22y23 b2x23y22 b2x23y23
private theorem b0x5y5 : check tested 5 ⟨0,5,5⟩ = true := split_box _ 4 b1x10y10 b1x10y11 b1x11y10 b1x11y11

set_option maxRecDepth 8192 in
theorem every_root (i j : Fin 6) : check tested 5 (root i j) = true := by
  fin_cases i <;> fin_cases j
  · exact b0x0y0
  · exact b0x0y1
  · exact b0x0y2
  · exact b0x0y3
  · exact b0x0y4
  · exact b0x0y5
  · exact b0x1y0
  · exact b0x1y1
  · exact b0x1y2
  · exact b0x1y3
  · exact b0x1y4
  · exact b0x1y5
  · exact b0x2y0
  · exact b0x2y1
  · exact b0x2y2
  · exact b0x2y3
  · exact b0x2y4
  · exact b0x2y5
  · exact b0x3y0
  · exact b0x3y1
  · exact b0x3y2
  · exact b0x3y3
  · exact b0x3y4
  · exact b0x3y5
  · exact b0x4y0
  · exact b0x4y1
  · exact b0x4y2
  · exact b0x4y3
  · exact b0x4y4
  · exact b0x4y5
  · exact b0x5y0
  · exact b0x5y1
  · exact b0x5y2
  · exact b0x5y3
  · exact b0x5y4
  · exact b0x5y5

end Radial1505.Wavefront.Quick
