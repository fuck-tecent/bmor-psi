import Conjectures.Goldbach.R20RingRelationLatticeRank.Part032
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part033
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part034
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part035
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part036
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part037
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part040
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part041
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part043
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part044
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part045
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part046
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part048
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part051
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part059
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part061
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part064
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part065
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part066
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part092
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part102
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part108
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part111

section
namespace PrimeRelations.SignedBridge.Moment.Middle
open PrimeRelations.SignedBridge.Moment.ShortTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem complete : Covered 0 2516582400 :=
  (join (join (join (join (join (join (join (join (checked_row (low:=low.val) (i:=0) (inv:=bezout0) (ss:=shifts0) (by decide) lowSound row0) (checked_row (low:=low.val) (i:=1) (inv:=bezout1) (ss:=shifts1) (by decide) lowSound row1)) (join (checked_row (low:=low.val) (i:=2) (inv:=bezout2) (ss:=shifts2) (by decide) lowSound row2) (checked_row (low:=low.val) (i:=3) (inv:=bezout3) (ss:=shifts3) (by decide) lowSound row3))) (join (join (checked_row (low:=low.val) (i:=4) (inv:=bezout4) (ss:=shifts4) (by decide) lowSound row4) (checked_row (low:=low.val) (i:=5) (inv:=bezout5) (ss:=shifts5) (by decide) lowSound row5)) (join (checked_row (low:=low.val) (i:=6) (inv:=bezout6) (ss:=shifts6) (by decide) lowSound row6) (join (checked_row (low:=low.val) (i:=7) (inv:=bezout7) (ss:=shifts7) (by decide) lowSound row7) (checked_row (low:=low.val) (i:=8) (inv:=bezout8) (ss:=shifts8) (by decide) lowSound row8))))) (join (join (join (checked_row (low:=low.val) (i:=9) (inv:=bezout9) (ss:=shifts9) (by decide) lowSound row9) (checked_row (low:=low.val) (i:=10) (inv:=bezout10) (ss:=shifts10) (by decide) lowSound row10)) (join (checked_row (low:=low.val) (i:=11) (inv:=bezout11) (ss:=shifts11) (by decide) lowSound row11) (checked_row (low:=low.val) (i:=12) (inv:=bezout12) (ss:=shifts12) (by decide) lowSound row12))) (join (join (checked_row (low:=low.val) (i:=13) (inv:=bezout13) (ss:=shifts13) (by decide) lowSound row13) (checked_row (low:=low.val) (i:=14) (inv:=bezout14) (ss:=shifts14) (by decide) lowSound row14)) (join (checked_row (low:=low.val) (i:=15) (inv:=bezout15) (ss:=shifts15) (by decide) lowSound row15) (join (checked_row (low:=low.val) (i:=16) (inv:=bezout16) (ss:=shifts16) (by decide) lowSound row16) (checked_row (low:=low.val) (i:=17) (inv:=bezout17) (ss:=shifts17) (by decide) lowSound row17)))))) (join (join (join (join (checked_row (low:=low.val) (i:=18) (inv:=bezout18) (ss:=shifts18) (by decide) lowSound row18) (checked_row (low:=low.val) (i:=19) (inv:=bezout19) (ss:=shifts19) (by decide) lowSound row19)) (join (checked_row (low:=low.val) (i:=20) (inv:=bezout20) (ss:=shifts20) (by decide) lowSound row20) (checked_row (low:=low.val) (i:=21) (inv:=bezout21) (ss:=shifts21) (by decide) lowSound row21))) (join (join (checked_row (low:=low.val) (i:=22) (inv:=bezout22) (ss:=shifts22) (by decide) lowSound row22) (checked_row (low:=low.val) (i:=23) (inv:=bezout23) (ss:=shifts23) (by decide) lowSound row23)) (join (checked_row (low:=low.val) (i:=24) (inv:=bezout24) (ss:=shifts24) (by decide) lowSound row24) (join (checked_row (low:=low.val) (i:=25) (inv:=bezout25) (ss:=shifts25) (by decide) lowSound row25) (checked_row (low:=low.val) (i:=26) (inv:=bezout26) (ss:=shifts26) (by decide) lowSound row26))))) (join (join (join (checked_row (low:=low.val) (i:=27) (inv:=bezout27) (ss:=shifts27) (by decide) lowSound row27) (checked_row (low:=low.val) (i:=28) (inv:=bezout28) (ss:=shifts28) (by decide) lowSound row28)) (join (checked_row (low:=low.val) (i:=29) (inv:=bezout29) (ss:=shifts29) (by decide) lowSound row29) (join (checked_row (low:=low.val) (i:=30) (inv:=bezout30) (ss:=shifts30) (by decide) lowSound row30) (checked_row (low:=low.val) (i:=31) (inv:=bezout31) (ss:=shifts31) (by decide) lowSound row31)))) (join (join (checked_row (low:=low.val) (i:=32) (inv:=bezout32) (ss:=shifts32) (by decide) lowSound row32) (checked_row (low:=low.val) (i:=33) (inv:=bezout33) (ss:=shifts33) (by decide) lowSound row33)) (join (checked_row (low:=low.val) (i:=34) (inv:=bezout34) (ss:=shifts34) (by decide) lowSound row34) (join (checked_row (low:=low.val) (i:=35) (inv:=bezout35) (ss:=shifts35) (by decide) lowSound row35) (checked_row (low:=low.val) (i:=36) (inv:=bezout36) (ss:=shifts36) (by decide) lowSound row36))))))) (join (join (join (join (join (checked_row (low:=low.val) (i:=37) (inv:=bezout37) (ss:=shifts37) (by decide) lowSound row37) (checked_row (low:=low.val) (i:=38) (inv:=bezout38) (ss:=shifts38) (by decide) lowSound row38)) (join (checked_row (low:=low.val) (i:=39) (inv:=bezout39) (ss:=shifts39) (by decide) lowSound row39) (checked_row (low:=low.val) (i:=40) (inv:=bezout40) (ss:=shifts40) (by decide) lowSound row40))) (join (join (checked_row (low:=low.val) (i:=41) (inv:=bezout41) (ss:=shifts41) (by decide) lowSound row41) (checked_row (low:=low.val) (i:=42) (inv:=bezout42) (ss:=shifts42) (by decide) lowSound row42)) (join (checked_row (low:=low.val) (i:=43) (inv:=bezout43) (ss:=shifts43) (by decide) lowSound row43) (join (checked_row (low:=low.val) (i:=44) (inv:=bezout44) (ss:=shifts44) (by decide) lowSound row44) (checked_row (low:=low.val) (i:=45) (inv:=bezout45) (ss:=shifts45) (by decide) lowSound row45))))) (join (join (join (checked_row (low:=low.val) (i:=46) (inv:=bezout46) (ss:=shifts46) (by decide) lowSound row46) (checked_row (low:=low.val) (i:=47) (inv:=bezout47) (ss:=shifts47) (by decide) lowSound row47)) (join (checked_row (low:=low.val) (i:=48) (inv:=bezout48) (ss:=shifts48) (by decide) lowSound row48) (join (checked_row (low:=low.val) (i:=49) (inv:=bezout49) (ss:=shifts49) (by decide) lowSound row49) (checked_row (low:=low.val) (i:=50) (inv:=bezout50) (ss:=shifts50) (by decide) lowSound row50)))) (join (join (checked_row (low:=low.val) (i:=51) (inv:=bezout51) (ss:=shifts51) (by decide) lowSound row51) (checked_row (low:=low.val) (i:=52) (inv:=bezout52) (ss:=shifts52) (by decide) lowSound row52)) (join (checked_row (low:=low.val) (i:=53) (inv:=bezout53) (ss:=shifts53) (by decide) lowSound row53) (join (checked_row (low:=low.val) (i:=54) (inv:=bezout54) (ss:=shifts54) (by decide) lowSound row54) (checked_row (low:=low.val) (i:=55) (inv:=bezout55) (ss:=shifts55) (by decide) lowSound row55)))))) (join (join (join (join (checked_row (low:=low.val) (i:=56) (inv:=bezout56) (ss:=shifts56) (by decide) lowSound row56) (checked_row (low:=low.val) (i:=57) (inv:=bezout57) (ss:=shifts57) (by decide) lowSound row57)) (join (checked_row (low:=low.val) (i:=58) (inv:=bezout58) (ss:=shifts58) (by decide) lowSound row58) (checked_row (low:=low.val) (i:=59) (inv:=bezout59) (ss:=shifts59) (by decide) lowSound row59))) (join (join (checked_row (low:=low.val) (i:=60) (inv:=bezout60) (ss:=shifts60) (by decide) lowSound row60) (checked_row (low:=low.val) (i:=61) (inv:=bezout61) (ss:=shifts61) (by decide) lowSound row61)) (join (checked_row (low:=low.val) (i:=62) (inv:=bezout62) (ss:=shifts62) (by decide) lowSound row62) (join (checked_row (low:=low.val) (i:=63) (inv:=bezout63) (ss:=shifts63) (by decide) lowSound row63) (checked_row (low:=low.val) (i:=64) (inv:=bezout64) (ss:=shifts64) (by decide) lowSound row64))))) (join (join (join (checked_row (low:=low.val) (i:=65) (inv:=bezout65) (ss:=shifts65) (by decide) lowSound row65) (checked_row (low:=low.val) (i:=66) (inv:=bezout66) (ss:=shifts66) (by decide) lowSound row66)) (join (checked_row (low:=low.val) (i:=67) (inv:=bezout67) (ss:=shifts67) (by decide) lowSound row67) (join (checked_row (low:=low.val) (i:=68) (inv:=bezout68) (ss:=shifts68) (by decide) lowSound row68) (checked_row (low:=low.val) (i:=69) (inv:=bezout69) (ss:=shifts69) (by decide) lowSound row69)))) (join (join (checked_row (low:=low.val) (i:=70) (inv:=bezout70) (ss:=shifts70) (by decide) lowSound row70) (checked_row (low:=low.val) (i:=71) (inv:=bezout71) (ss:=shifts71) (by decide) lowSound row71)) (join (checked_row (low:=low.val) (i:=72) (inv:=bezout72) (ss:=shifts72) (by decide) lowSound row72) (join (checked_row (low:=low.val) (i:=73) (inv:=bezout73) (ss:=shifts73) (by decide) lowSound row73) (checked_row (low:=low.val) (i:=74) (inv:=bezout74) (ss:=shifts74) (by decide) lowSound row74)))))))) (join (join (join (join (join (join (checked_row (low:=low.val) (i:=75) (inv:=bezout75) (ss:=shifts75) (by decide) lowSound row75) (checked_row (low:=low.val) (i:=76) (inv:=bezout76) (ss:=shifts76) (by decide) lowSound row76)) (join (checked_row (low:=low.val) (i:=77) (inv:=bezout77) (ss:=shifts77) (by decide) lowSound row77) (checked_row (low:=low.val) (i:=78) (inv:=bezout78) (ss:=shifts78) (by decide) lowSound row78))) (join (join (checked_row (low:=low.val) (i:=79) (inv:=bezout79) (ss:=shifts79) (by decide) lowSound row79) (checked_row (low:=low.val) (i:=80) (inv:=bezout80) (ss:=shifts80) (by decide) lowSound row80)) (join (checked_row (low:=low.val) (i:=81) (inv:=bezout81) (ss:=shifts81) (by decide) lowSound row81) (join (checked_row (low:=low.val) (i:=82) (inv:=bezout82) (ss:=shifts82) (by decide) lowSound row82) (checked_row (low:=low.val) (i:=83) (inv:=bezout83) (ss:=shifts83) (by decide) lowSound row83))))) (join (join (join (checked_row (low:=low.val) (i:=84) (inv:=bezout84) (ss:=shifts84) (by decide) lowSound row84) (checked_row (low:=low.val) (i:=85) (inv:=bezout85) (ss:=shifts85) (by decide) lowSound row85)) (join (checked_row (low:=low.val) (i:=86) (inv:=bezout86) (ss:=shifts86) (by decide) lowSound row86) (checked_row (low:=low.val) (i:=87) (inv:=bezout87) (ss:=shifts87) (by decide) lowSound row87))) (join (join (checked_row (low:=low.val) (i:=88) (inv:=bezout88) (ss:=shifts88) (by decide) lowSound row88) (checked_row (low:=low.val) (i:=89) (inv:=bezout89) (ss:=shifts89) (by decide) lowSound row89)) (join (checked_row (low:=low.val) (i:=90) (inv:=bezout90) (ss:=shifts90) (by decide) lowSound row90) (join (checked_row (low:=low.val) (i:=91) (inv:=bezout91) (ss:=shifts91) (by decide) lowSound row91) (checked_row (low:=low.val) (i:=92) (inv:=bezout92) (ss:=shifts92) (by decide) lowSound row92)))))) (join (join (join (join (checked_row (low:=low.val) (i:=93) (inv:=bezout93) (ss:=shifts93) (by decide) lowSound row93) (checked_row (low:=low.val) (i:=94) (inv:=bezout94) (ss:=shifts94) (by decide) lowSound row94)) (join (checked_row (low:=low.val) (i:=95) (inv:=bezout95) (ss:=shifts95) (by decide) lowSound row95) (checked_row (low:=low.val) (i:=96) (inv:=bezout96) (ss:=shifts96) (by decide) lowSound row96))) (join (join (checked_row (low:=low.val) (i:=97) (inv:=bezout97) (ss:=shifts97) (by decide) lowSound row97) (checked_row (low:=low.val) (i:=98) (inv:=bezout98) (ss:=shifts98) (by decide) lowSound row98)) (join (checked_row (low:=low.val) (i:=99) (inv:=bezout99) (ss:=shifts99) (by decide) lowSound row99) (join (checked_row (low:=low.val) (i:=100) (inv:=bezout100) (ss:=shifts100) (by decide) lowSound row100) (checked_row (low:=low.val) (i:=101) (inv:=bezout101) (ss:=shifts101) (by decide) lowSound row101))))) (join (join (join (checked_row (low:=low.val) (i:=102) (inv:=bezout102) (ss:=shifts102) (by decide) lowSound row102) (checked_row (low:=low.val) (i:=103) (inv:=bezout103) (ss:=shifts103) (by decide) lowSound row103)) (join (checked_row (low:=low.val) (i:=104) (inv:=bezout104) (ss:=shifts104) (by decide) lowSound row104) (join (checked_row (low:=low.val) (i:=105) (inv:=bezout105) (ss:=shifts105) (by decide) lowSound row105) (checked_row (low:=low.val) (i:=106) (inv:=bezout106) (ss:=shifts106) (by decide) lowSound row106)))) (join (join (checked_row (low:=low.val) (i:=107) (inv:=bezout107) (ss:=shifts107) (by decide) lowSound row107) (checked_row (low:=low.val) (i:=108) (inv:=bezout108) (ss:=shifts108) (by decide) lowSound row108)) (join (checked_row (low:=low.val) (i:=109) (inv:=bezout109) (ss:=shifts109) (by decide) lowSound row109) (join (checked_row (low:=low.val) (i:=110) (inv:=bezout110) (ss:=shifts110) (by decide) lowSound row110) (checked_row (low:=low.val) (i:=111) (inv:=bezout111) (ss:=shifts111) (by decide) lowSound row111))))))) (join (join (join (join (join (checked_row (low:=low.val) (i:=112) (inv:=bezout112) (ss:=shifts112) (by decide) lowSound row112) (checked_row (low:=low.val) (i:=113) (inv:=bezout113) (ss:=shifts113) (by decide) lowSound row113)) (join (checked_row (low:=low.val) (i:=114) (inv:=bezout114) (ss:=shifts114) (by decide) lowSound row114) (checked_row (low:=low.val) (i:=115) (inv:=bezout115) (ss:=shifts115) (by decide) lowSound row115))) (join (join (checked_row (low:=low.val) (i:=116) (inv:=bezout116) (ss:=shifts116) (by decide) lowSound row116) (checked_row (low:=low.val) (i:=117) (inv:=bezout117) (ss:=shifts117) (by decide) lowSound row117)) (join (checked_row (low:=low.val) (i:=118) (inv:=bezout118) (ss:=shifts118) (by decide) lowSound row118) (join (checked_row (low:=low.val) (i:=119) (inv:=bezout119) (ss:=shifts119) (by decide) lowSound row119) (checked_row (low:=low.val) (i:=120) (inv:=bezout120) (ss:=shifts120) (by decide) lowSound row120))))) (join (join (join (checked_row (low:=low.val) (i:=121) (inv:=bezout121) (ss:=shifts121) (by decide) lowSound row121) (checked_row (low:=low.val) (i:=122) (inv:=bezout122) (ss:=shifts122) (by decide) lowSound row122)) (join (checked_row (low:=low.val) (i:=123) (inv:=bezout123) (ss:=shifts123) (by decide) lowSound row123) (join (checked_row (low:=low.val) (i:=124) (inv:=bezout124) (ss:=shifts124) (by decide) lowSound row124) (checked_row (low:=low.val) (i:=125) (inv:=bezout125) (ss:=shifts125) (by decide) lowSound row125)))) (join (join (checked_row (low:=low.val) (i:=126) (inv:=bezout126) (ss:=shifts126) (by decide) lowSound row126) (checked_row (low:=low.val) (i:=127) (inv:=bezout127) (ss:=shifts127) (by decide) lowSound row127)) (join (checked_row (low:=low.val) (i:=128) (inv:=bezout128) (ss:=shifts128) (by decide) lowSound row128) (join (checked_row (low:=low.val) (i:=129) (inv:=bezout129) (ss:=shifts129) (by decide) lowSound row129) (checked_row (low:=low.val) (i:=130) (inv:=bezout130) (ss:=shifts130) (by decide) lowSound row130)))))) (join (join (join (join (checked_row (low:=low.val) (i:=131) (inv:=bezout131) (ss:=shifts131) (by decide) lowSound row131) (checked_row (low:=low.val) (i:=132) (inv:=bezout132) (ss:=shifts132) (by decide) lowSound row132)) (join (checked_row (low:=low.val) (i:=133) (inv:=bezout133) (ss:=shifts133) (by decide) lowSound row133) (checked_row (low:=low.val) (i:=134) (inv:=bezout134) (ss:=shifts134) (by decide) lowSound row134))) (join (join (checked_row (low:=low.val) (i:=135) (inv:=bezout135) (ss:=shifts135) (by decide) lowSound row135) (checked_row (low:=low.val) (i:=136) (inv:=bezout136) (ss:=shifts136) (by decide) lowSound row136)) (join (checked_row (low:=low.val) (i:=137) (inv:=bezout137) (ss:=shifts137) (by decide) lowSound row137) (join (checked_row (low:=low.val) (i:=138) (inv:=bezout138) (ss:=shifts138) (by decide) lowSound row138) (checked_row (low:=low.val) (i:=139) (inv:=bezout139) (ss:=shifts139) (by decide) lowSound row139))))) (join (join (join (checked_row (low:=low.val) (i:=140) (inv:=bezout140) (ss:=shifts140) (by decide) lowSound row140) (checked_row (low:=low.val) (i:=141) (inv:=bezout141) (ss:=shifts141) (by decide) lowSound row141)) (join (checked_row (low:=low.val) (i:=142) (inv:=bezout142) (ss:=shifts142) (by decide) lowSound row142) (join (checked_row (low:=low.val) (i:=143) (inv:=bezout143) (ss:=shifts143) (by decide) lowSound row143) (checked_row (low:=low.val) (i:=144) (inv:=bezout144) (ss:=shifts144) (by decide) lowSound row144)))) (join (join (checked_row (low:=low.val) (i:=145) (inv:=bezout145) (ss:=shifts145) (by decide) lowSound row145) (checked_row (low:=low.val) (i:=146) (inv:=bezout146) (ss:=shifts146) (by decide) lowSound row146)) (join (checked_row (low:=low.val) (i:=147) (inv:=bezout147) (ss:=shifts147) (by decide) lowSound row147) (join (checked_row (low:=low.val) (i:=148) (inv:=bezout148) (ss:=shifts148) (by decide) lowSound row148) (checked_row (low:=low.val) (i:=149) (inv:=bezout149) (ss:=shifts149) (by decide) lowSound row149))))))))) (join (join (join (join (join (join (join (checked_row (low:=low.val) (i:=150) (inv:=bezout150) (ss:=shifts150) (by decide) lowSound row150) (checked_row (low:=low.val) (i:=151) (inv:=bezout151) (ss:=shifts151) (by decide) lowSound row151)) (join (checked_row (low:=low.val) (i:=152) (inv:=bezout152) (ss:=shifts152) (by decide) lowSound row152) (checked_row (low:=low.val) (i:=153) (inv:=bezout153) (ss:=shifts153) (by decide) lowSound row153))) (join (join (checked_row (low:=low.val) (i:=154) (inv:=bezout154) (ss:=shifts154) (by decide) lowSound row154) (checked_row (low:=low.val) (i:=155) (inv:=bezout155) (ss:=shifts155) (by decide) lowSound row155)) (join (checked_row (low:=low.val) (i:=156) (inv:=bezout156) (ss:=shifts156) (by decide) lowSound row156) (join (checked_row (low:=low.val) (i:=157) (inv:=bezout157) (ss:=shifts157) (by decide) lowSound row157) (checked_row (low:=low.val) (i:=158) (inv:=bezout158) (ss:=shifts158) (by decide) lowSound row158))))) (join (join (join (checked_row (low:=low.val) (i:=159) (inv:=bezout159) (ss:=shifts159) (by decide) lowSound row159) (checked_row (low:=low.val) (i:=160) (inv:=bezout160) (ss:=shifts160) (by decide) lowSound row160)) (join (checked_row (low:=low.val) (i:=161) (inv:=bezout161) (ss:=shifts161) (by decide) lowSound row161) (checked_row (low:=low.val) (i:=162) (inv:=bezout162) (ss:=shifts162) (by decide) lowSound row162))) (join (join (checked_row (low:=low.val) (i:=163) (inv:=bezout163) (ss:=shifts163) (by decide) lowSound row163) (checked_row (low:=low.val) (i:=164) (inv:=bezout164) (ss:=shifts164) (by decide) lowSound row164)) (join (checked_row (low:=low.val) (i:=165) (inv:=bezout165) (ss:=shifts165) (by decide) lowSound row165) (join (checked_row (low:=low.val) (i:=166) (inv:=bezout166) (ss:=shifts166) (by decide) lowSound row166) (checked_row (low:=low.val) (i:=167) (inv:=bezout167) (ss:=shifts167) (by decide) lowSound row167)))))) (join (join (join (join (checked_row (low:=low.val) (i:=168) (inv:=bezout168) (ss:=shifts168) (by decide) lowSound row168) (checked_row (low:=low.val) (i:=169) (inv:=bezout169) (ss:=shifts169) (by decide) lowSound row169)) (join (checked_row (low:=low.val) (i:=170) (inv:=bezout170) (ss:=shifts170) (by decide) lowSound row170) (checked_row (low:=low.val) (i:=171) (inv:=bezout171) (ss:=shifts171) (by decide) lowSound row171))) (join (join (checked_row (low:=low.val) (i:=172) (inv:=bezout172) (ss:=shifts172) (by decide) lowSound row172) (checked_row (low:=low.val) (i:=173) (inv:=bezout173) (ss:=shifts173) (by decide) lowSound row173)) (join (checked_row (low:=low.val) (i:=174) (inv:=bezout174) (ss:=shifts174) (by decide) lowSound row174) (join (checked_row (low:=low.val) (i:=175) (inv:=bezout175) (ss:=shifts175) (by decide) lowSound row175) (checked_row (low:=low.val) (i:=176) (inv:=bezout176) (ss:=shifts176) (by decide) lowSound row176))))) (join (join (join (checked_row (low:=low.val) (i:=177) (inv:=bezout177) (ss:=shifts177) (by decide) lowSound row177) (checked_row (low:=low.val) (i:=178) (inv:=bezout178) (ss:=shifts178) (by decide) lowSound row178)) (join (checked_row (low:=low.val) (i:=179) (inv:=bezout179) (ss:=shifts179) (by decide) lowSound row179) (join (checked_row (low:=low.val) (i:=180) (inv:=bezout180) (ss:=shifts180) (by decide) lowSound row180) (checked_row (low:=low.val) (i:=181) (inv:=bezout181) (ss:=shifts181) (by decide) lowSound row181)))) (join (join (checked_row (low:=low.val) (i:=182) (inv:=bezout182) (ss:=shifts182) (by decide) lowSound row182) (checked_row (low:=low.val) (i:=183) (inv:=bezout183) (ss:=shifts183) (by decide) lowSound row183)) (join (checked_row (low:=low.val) (i:=184) (inv:=bezout184) (ss:=shifts184) (by decide) lowSound row184) (join (checked_row (low:=low.val) (i:=185) (inv:=bezout185) (ss:=shifts185) (by decide) lowSound row185) (checked_row (low:=low.val) (i:=186) (inv:=bezout186) (ss:=shifts186) (by decide) lowSound row186))))))) (join (join (join (join (join (checked_row (low:=low.val) (i:=187) (inv:=bezout187) (ss:=shifts187) (by decide) lowSound row187) (checked_row (low:=low.val) (i:=188) (inv:=bezout188) (ss:=shifts188) (by decide) lowSound row188)) (join (checked_row (low:=low.val) (i:=189) (inv:=bezout189) (ss:=shifts189) (by decide) lowSound row189) (checked_row (low:=low.val) (i:=190) (inv:=bezout190) (ss:=shifts190) (by decide) lowSound row190))) (join (join (checked_row (low:=low.val) (i:=191) (inv:=bezout191) (ss:=shifts191) (by decide) lowSound row191) (checked_row (low:=low.val) (i:=192) (inv:=bezout192) (ss:=shifts192) (by decide) lowSound row192)) (join (checked_row (low:=low.val) (i:=193) (inv:=bezout193) (ss:=shifts193) (by decide) lowSound row193) (join (checked_row (low:=low.val) (i:=194) (inv:=bezout194) (ss:=shifts194) (by decide) lowSound row194) (checked_row (low:=low.val) (i:=195) (inv:=bezout195) (ss:=shifts195) (by decide) lowSound row195))))) (join (join (join (checked_row (low:=low.val) (i:=196) (inv:=bezout196) (ss:=shifts196) (by decide) lowSound row196) (checked_row (low:=low.val) (i:=197) (inv:=bezout197) (ss:=shifts197) (by decide) lowSound row197)) (join (checked_row (low:=low.val) (i:=198) (inv:=bezout198) (ss:=shifts198) (by decide) lowSound row198) (join (checked_row (low:=low.val) (i:=199) (inv:=bezout199) (ss:=shifts199) (by decide) lowSound row199) (checked_row (low:=low.val) (i:=200) (inv:=bezout200) (ss:=shifts200) (by decide) lowSound row200)))) (join (join (checked_row (low:=low.val) (i:=201) (inv:=bezout201) (ss:=shifts201) (by decide) lowSound row201) (checked_row (low:=low.val) (i:=202) (inv:=bezout202) (ss:=shifts202) (by decide) lowSound row202)) (join (checked_row (low:=low.val) (i:=203) (inv:=bezout203) (ss:=shifts203) (by decide) lowSound row203) (join (checked_row (low:=low.val) (i:=204) (inv:=bezout204) (ss:=shifts204) (by decide) lowSound row204) (checked_row (low:=low.val) (i:=205) (inv:=bezout205) (ss:=shifts205) (by decide) lowSound row205)))))) (join (join (join (join (checked_row (low:=low.val) (i:=206) (inv:=bezout206) (ss:=shifts206) (by decide) lowSound row206) (checked_row (low:=low.val) (i:=207) (inv:=bezout207) (ss:=shifts207) (by decide) lowSound row207)) (join (checked_row (low:=low.val) (i:=208) (inv:=bezout208) (ss:=shifts208) (by decide) lowSound row208) (checked_row (low:=low.val) (i:=209) (inv:=bezout209) (ss:=shifts209) (by decide) lowSound row209))) (join (join (checked_row (low:=low.val) (i:=210) (inv:=bezout210) (ss:=shifts210) (by decide) lowSound row210) (checked_row (low:=low.val) (i:=211) (inv:=bezout211) (ss:=shifts211) (by decide) lowSound row211)) (join (checked_row (low:=low.val) (i:=212) (inv:=bezout212) (ss:=shifts212) (by decide) lowSound row212) (join (checked_row (low:=low.val) (i:=213) (inv:=bezout213) (ss:=shifts213) (by decide) lowSound row213) (checked_row (low:=low.val) (i:=214) (inv:=bezout214) (ss:=shifts214) (by decide) lowSound row214))))) (join (join (join (checked_row (low:=low.val) (i:=215) (inv:=bezout215) (ss:=shifts215) (by decide) lowSound row215) (checked_row (low:=low.val) (i:=216) (inv:=bezout216) (ss:=shifts216) (by decide) lowSound row216)) (join (checked_row (low:=low.val) (i:=217) (inv:=bezout217) (ss:=shifts217) (by decide) lowSound row217) (join (checked_row (low:=low.val) (i:=218) (inv:=bezout218) (ss:=shifts218) (by decide) lowSound row218) (checked_row (low:=low.val) (i:=219) (inv:=bezout219) (ss:=shifts219) (by decide) lowSound row219)))) (join (join (checked_row (low:=low.val) (i:=220) (inv:=bezout220) (ss:=shifts220) (by decide) lowSound row220) (checked_row (low:=low.val) (i:=221) (inv:=bezout221) (ss:=shifts221) (by decide) lowSound row221)) (join (checked_row (low:=low.val) (i:=222) (inv:=bezout222) (ss:=shifts222) (by decide) lowSound row222) (join (checked_row (low:=low.val) (i:=223) (inv:=bezout223) (ss:=shifts223) (by decide) lowSound row223) (checked_row (low:=low.val) (i:=224) (inv:=bezout224) (ss:=shifts224) (by decide) lowSound row224)))))))) (join (join (join (join (join (join (checked_row (low:=low.val) (i:=225) (inv:=bezout225) (ss:=shifts225) (by decide) lowSound row225) (checked_row (low:=low.val) (i:=226) (inv:=bezout226) (ss:=shifts226) (by decide) lowSound row226)) (join (checked_row (low:=low.val) (i:=227) (inv:=bezout227) (ss:=shifts227) (by decide) lowSound row227) (checked_row (low:=low.val) (i:=228) (inv:=bezout228) (ss:=shifts228) (by decide) lowSound row228))) (join (join (checked_row (low:=low.val) (i:=229) (inv:=bezout229) (ss:=shifts229) (by decide) lowSound row229) (checked_row (low:=low.val) (i:=230) (inv:=bezout230) (ss:=shifts230) (by decide) lowSound row230)) (join (checked_row (low:=low.val) (i:=231) (inv:=bezout231) (ss:=shifts231) (by decide) lowSound row231) (join (checked_row (low:=low.val) (i:=232) (inv:=bezout232) (ss:=shifts232) (by decide) lowSound row232) (checked_row (low:=low.val) (i:=233) (inv:=bezout233) (ss:=shifts233) (by decide) lowSound row233))))) (join (join (join (checked_row (low:=low.val) (i:=234) (inv:=bezout234) (ss:=shifts234) (by decide) lowSound row234) (checked_row (low:=low.val) (i:=235) (inv:=bezout235) (ss:=shifts235) (by decide) lowSound row235)) (join (checked_row (low:=low.val) (i:=236) (inv:=bezout236) (ss:=shifts236) (by decide) lowSound row236) (checked_row (low:=low.val) (i:=237) (inv:=bezout237) (ss:=shifts237) (by decide) lowSound row237))) (join (join (checked_row (low:=low.val) (i:=238) (inv:=bezout238) (ss:=shifts238) (by decide) lowSound row238) (checked_row (low:=low.val) (i:=239) (inv:=bezout239) (ss:=shifts239) (by decide) lowSound row239)) (join (checked_row (low:=low.val) (i:=240) (inv:=bezout240) (ss:=shifts240) (by decide) lowSound row240) (join (checked_row (low:=low.val) (i:=241) (inv:=bezout241) (ss:=shifts241) (by decide) lowSound row241) (checked_row (low:=low.val) (i:=242) (inv:=bezout242) (ss:=shifts242) (by decide) lowSound row242)))))) (join (join (join (join (checked_row (low:=low.val) (i:=243) (inv:=bezout243) (ss:=shifts243) (by decide) lowSound row243) (checked_row (low:=low.val) (i:=244) (inv:=bezout244) (ss:=shifts244) (by decide) lowSound row244)) (join (checked_row (low:=low.val) (i:=245) (inv:=bezout245) (ss:=shifts245) (by decide) lowSound row245) (checked_row (low:=low.val) (i:=246) (inv:=bezout246) (ss:=shifts246) (by decide) lowSound row246))) (join (join (checked_row (low:=low.val) (i:=247) (inv:=bezout247) (ss:=shifts247) (by decide) lowSound row247) (checked_row (low:=low.val) (i:=248) (inv:=bezout248) (ss:=shifts248) (by decide) lowSound row248)) (join (checked_row (low:=low.val) (i:=249) (inv:=bezout249) (ss:=shifts249) (by decide) lowSound row249) (join (checked_row (low:=low.val) (i:=250) (inv:=bezout250) (ss:=shifts250) (by decide) lowSound row250) (checked_row (low:=low.val) (i:=251) (inv:=bezout251) (ss:=shifts251) (by decide) lowSound row251))))) (join (join (join (checked_row (low:=low.val) (i:=252) (inv:=bezout252) (ss:=shifts252) (by decide) lowSound row252) (checked_row (low:=low.val) (i:=253) (inv:=bezout253) (ss:=shifts253) (by decide) lowSound row253)) (join (checked_row (low:=low.val) (i:=254) (inv:=bezout254) (ss:=shifts254) (by decide) lowSound row254) (join (checked_row (low:=low.val) (i:=255) (inv:=bezout255) (ss:=shifts255) (by decide) lowSound row255) (checked_row (low:=low.val) (i:=256) (inv:=bezout256) (ss:=shifts256) (by decide) lowSound row256)))) (join (join (checked_row (low:=low.val) (i:=257) (inv:=bezout257) (ss:=shifts257) (by decide) lowSound row257) (checked_row (low:=low.val) (i:=258) (inv:=bezout258) (ss:=shifts258) (by decide) lowSound row258)) (join (checked_row (low:=low.val) (i:=259) (inv:=bezout259) (ss:=shifts259) (by decide) lowSound row259) (join (checked_row (low:=low.val) (i:=260) (inv:=bezout260) (ss:=shifts260) (by decide) lowSound row260) (checked_row (low:=low.val) (i:=261) (inv:=bezout261) (ss:=shifts261) (by decide) lowSound row261))))))) (join (join (join (join (join (checked_row (low:=low.val) (i:=262) (inv:=bezout262) (ss:=shifts262) (by decide) lowSound row262) (checked_row (low:=low.val) (i:=263) (inv:=bezout263) (ss:=shifts263) (by decide) lowSound row263)) (join (checked_row (low:=low.val) (i:=264) (inv:=bezout264) (ss:=shifts264) (by decide) lowSound row264) (checked_row (low:=low.val) (i:=265) (inv:=bezout265) (ss:=shifts265) (by decide) lowSound row265))) (join (join (checked_row (low:=low.val) (i:=266) (inv:=bezout266) (ss:=shifts266) (by decide) lowSound row266) (checked_row (low:=low.val) (i:=267) (inv:=bezout267) (ss:=shifts267) (by decide) lowSound row267)) (join (checked_row (low:=low.val) (i:=268) (inv:=bezout268) (ss:=shifts268) (by decide) lowSound row268) (join (checked_row (low:=low.val) (i:=269) (inv:=bezout269) (ss:=shifts269) (by decide) lowSound row269) (checked_row (low:=low.val) (i:=270) (inv:=bezout270) (ss:=shifts270) (by decide) lowSound row270))))) (join (join (join (checked_row (low:=low.val) (i:=271) (inv:=bezout271) (ss:=shifts271) (by decide) lowSound row271) (checked_row (low:=low.val) (i:=272) (inv:=bezout272) (ss:=shifts272) (by decide) lowSound row272)) (join (checked_row (low:=low.val) (i:=273) (inv:=bezout273) (ss:=shifts273) (by decide) lowSound row273) (join (checked_row (low:=low.val) (i:=274) (inv:=bezout274) (ss:=shifts274) (by decide) lowSound row274) (checked_row (low:=low.val) (i:=275) (inv:=bezout275) (ss:=shifts275) (by decide) lowSound row275)))) (join (join (checked_row (low:=low.val) (i:=276) (inv:=bezout276) (ss:=shifts276) (by decide) lowSound row276) (checked_row (low:=low.val) (i:=277) (inv:=bezout277) (ss:=shifts277) (by decide) lowSound row277)) (join (checked_row (low:=low.val) (i:=278) (inv:=bezout278) (ss:=shifts278) (by decide) lowSound row278) (join (checked_row (low:=low.val) (i:=279) (inv:=bezout279) (ss:=shifts279) (by decide) lowSound row279) (checked_row (low:=low.val) (i:=280) (inv:=bezout280) (ss:=shifts280) (by decide) lowSound row280)))))) (join (join (join (join (checked_row (low:=low.val) (i:=281) (inv:=bezout281) (ss:=shifts281) (by decide) lowSound row281) (checked_row (low:=low.val) (i:=282) (inv:=bezout282) (ss:=shifts282) (by decide) lowSound row282)) (join (checked_row (low:=low.val) (i:=283) (inv:=bezout283) (ss:=shifts283) (by decide) lowSound row283) (checked_row (low:=low.val) (i:=284) (inv:=bezout284) (ss:=shifts284) (by decide) lowSound row284))) (join (join (checked_row (low:=low.val) (i:=285) (inv:=bezout285) (ss:=shifts285) (by decide) lowSound row285) (checked_row (low:=low.val) (i:=286) (inv:=bezout286) (ss:=shifts286) (by decide) lowSound row286)) (join (checked_row (low:=low.val) (i:=287) (inv:=bezout287) (ss:=shifts287) (by decide) lowSound row287) (join (checked_row (low:=low.val) (i:=288) (inv:=bezout288) (ss:=shifts288) (by decide) lowSound row288) (checked_row (low:=low.val) (i:=289) (inv:=bezout289) (ss:=shifts289) (by decide) lowSound row289))))) (join (join (join (checked_row (low:=low.val) (i:=290) (inv:=bezout290) (ss:=shifts290) (by decide) lowSound row290) (checked_row (low:=low.val) (i:=291) (inv:=bezout291) (ss:=shifts291) (by decide) lowSound row291)) (join (checked_row (low:=low.val) (i:=292) (inv:=bezout292) (ss:=shifts292) (by decide) lowSound row292) (join (checked_row (low:=low.val) (i:=293) (inv:=bezout293) (ss:=shifts293) (by decide) lowSound row293) (checked_row (low:=low.val) (i:=294) (inv:=bezout294) (ss:=shifts294) (by decide) lowSound row294)))) (join (join (checked_row (low:=low.val) (i:=295) (inv:=bezout295) (ss:=shifts295) (by decide) lowSound row295) (checked_row (low:=low.val) (i:=296) (inv:=bezout296) (ss:=shifts296) (by decide) lowSound row296)) (join (checked_row (low:=low.val) (i:=297) (inv:=bezout297) (ss:=shifts297) (by decide) lowSound row297) (join (checked_row (low:=low.val) (i:=298) (inv:=bezout298) (ss:=shifts298) (by decide) lowSound row298) (checked_row (low:=low.val) (i:=299) (inv:=bezout299) (ss:=shifts299) (by decide) lowSound row299))))))))))

end PrimeRelations.SignedBridge.Moment.Middle
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13440 : ReportFamily HighOK highMeasure 13440 32 (upperReportField c13440.val) :=
  certified_upper_group c13440 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13472 : ReportFamily HighOK highMeasure 13472 32 (upperReportField c13472.val) :=
  certified_upper_group c13472 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13504 : ReportFamily HighOK highMeasure 13504 32 (upperReportField c13504.val) :=
  certified_upper_group c13504 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13536 : ReportFamily HighOK highMeasure 13536 32 (upperReportField c13536.val) :=
  certified_upper_group c13536 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13568 : ReportFamily HighOK highMeasure 13568 32 (upperReportField c13568.val) :=
  certified_upper_group c13568 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13600 : ReportFamily HighOK highMeasure 13600 32 (upperReportField c13600.val) :=
  certified_upper_group c13600 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13632 : ReportFamily HighOK highMeasure 13632 32 (upperReportField c13632.val) :=
  certified_upper_group c13632 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13664 : ReportFamily HighOK highMeasure 13664 32 (upperReportField c13664.val) :=
  certified_upper_group c13664 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13696 : ReportFamily HighOK highMeasure 13696 32 (upperReportField c13696.val) :=
  certified_upper_group c13696 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13728 : ReportFamily HighOK highMeasure 13728 32 (upperReportField c13728.val) :=
  certified_upper_group c13728 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13760 : ReportFamily HighOK highMeasure 13760 32 (upperReportField c13760.val) :=
  certified_upper_group c13760 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13792 : ReportFamily HighOK highMeasure 13792 32 (upperReportField c13792.val) :=
  certified_upper_group c13792 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13824 : ReportFamily HighOK highMeasure 13824 32 (upperReportField c13824.val) :=
  certified_upper_group c13824 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13856 : ReportFamily HighOK highMeasure 13856 32 (upperReportField c13856.val) :=
  certified_upper_group c13856 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13888 : ReportFamily HighOK highMeasure 13888 32 (upperReportField c13888.val) :=
  certified_upper_group c13888 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13920 : ReportFamily HighOK highMeasure 13920 32 (upperReportField c13920.val) :=
  certified_upper_group c13920 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13952 : ReportFamily HighOK highMeasure 13952 32 (upperReportField c13952.val) :=
  certified_upper_group c13952 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s13984 : ReportFamily HighOK highMeasure 13984 32 (upperReportField c13984.val) :=
  certified_upper_group c13984 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14016 : ReportFamily HighOK highMeasure 14016 32 (upperReportField c14016.val) :=
  certified_upper_group c14016 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14048 : ReportFamily HighOK highMeasure 14048 32 (upperReportField c14048.val) :=
  certified_upper_group c14048 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14080 : ReportFamily HighOK highMeasure 14080 32 (upperReportField c14080.val) :=
  certified_upper_group c14080 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14112 : ReportFamily HighOK highMeasure 14112 32 (upperReportField c14112.val) :=
  certified_upper_group c14112 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14144 : ReportFamily HighOK highMeasure 14144 32 (upperReportField c14144.val) :=
  certified_upper_group c14144 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14176 : ReportFamily HighOK highMeasure 14176 32 (upperReportField c14176.val) :=
  certified_upper_group c14176 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14208 : ReportFamily HighOK highMeasure 14208 32 (upperReportField c14208.val) :=
  certified_upper_group c14208 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14240 : ReportFamily HighOK highMeasure 14240 32 (upperReportField c14240.val) :=
  certified_upper_group c14240 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14272 : ReportFamily HighOK highMeasure 14272 32 (upperReportField c14272.val) :=
  certified_upper_group c14272 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14304 : ReportFamily HighOK highMeasure 14304 32 (upperReportField c14304.val) :=
  certified_upper_group c14304 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14336 : ReportFamily HighOK highMeasure 14336 32 (upperReportField c14336.val) :=
  certified_upper_group c14336 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14368 : ReportFamily HighOK highMeasure 14368 32 (upperReportField c14368.val) :=
  certified_upper_group c14368 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14400 : ReportFamily HighOK highMeasure 14400 32 (upperReportField c14400.val) :=
  certified_upper_group c14400 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14432 : ReportFamily HighOK highMeasure 14432 32 (upperReportField c14432.val) :=
  certified_upper_group c14432 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14464 : ReportFamily HighOK highMeasure 14464 32 (upperReportField c14464.val) :=
  certified_upper_group c14464 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14496 : ReportFamily HighOK highMeasure 14496 32 (upperReportField c14496.val) :=
  certified_upper_group c14496 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14528 : ReportFamily HighOK highMeasure 14528 32 (upperReportField c14528.val) :=
  certified_upper_group c14528 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14560 : ReportFamily HighOK highMeasure 14560 32 (upperReportField c14560.val) :=
  certified_upper_group c14560 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14592 : ReportFamily HighOK highMeasure 14592 32 (upperReportField c14592.val) :=
  certified_upper_group c14592 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14624 : ReportFamily HighOK highMeasure 14624 32 (upperReportField c14624.val) :=
  certified_upper_group c14624 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14656 : ReportFamily HighOK highMeasure 14656 32 (upperReportField c14656.val) :=
  certified_upper_group c14656 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14688 : ReportFamily HighOK highMeasure 14688 32 (upperReportField c14688.val) :=
  certified_upper_group c14688 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14720 : ReportFamily HighOK highMeasure 14720 32 (upperReportField c14720.val) :=
  certified_upper_group c14720 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14752 : ReportFamily HighOK highMeasure 14752 32 (upperReportField c14752.val) :=
  certified_upper_group c14752 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14784 : ReportFamily HighOK highMeasure 14784 32 (upperReportField c14784.val) :=
  certified_upper_group c14784 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14816 : ReportFamily HighOK highMeasure 14816 32 (upperReportField c14816.val) :=
  certified_upper_group c14816 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14848 : ReportFamily HighOK highMeasure 14848 32 (upperReportField c14848.val) :=
  certified_upper_group c14848 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14880 : ReportFamily HighOK highMeasure 14880 32 (upperReportField c14880.val) :=
  certified_upper_group c14880 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14912 : ReportFamily HighOK highMeasure 14912 32 (upperReportField c14912.val) :=
  certified_upper_group c14912 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14944 : ReportFamily HighOK highMeasure 14944 32 (upperReportField c14944.val) :=
  certified_upper_group c14944 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s14976 : ReportFamily HighOK highMeasure 14976 32 (upperReportField c14976.val) :=
  certified_upper_group c14976 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15008 : ReportFamily HighOK highMeasure 15008 32 (upperReportField c15008.val) :=
  certified_upper_group c15008 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15040 : ReportFamily HighOK highMeasure 15040 32 (upperReportField c15040.val) :=
  certified_upper_group c15040 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15072 : ReportFamily HighOK highMeasure 15072 32 (upperReportField c15072.val) :=
  certified_upper_group c15072 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15104 : ReportFamily HighOK highMeasure 15104 32 (upperReportField c15104.val) :=
  certified_upper_group c15104 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15136 : ReportFamily HighOK highMeasure 15136 32 (upperReportField c15136.val) :=
  certified_upper_group c15136 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15168 : ReportFamily HighOK highMeasure 15168 32 (upperReportField c15168.val) :=
  certified_upper_group c15168 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15200 : ReportFamily HighOK highMeasure 15200 32 (upperReportField c15200.val) :=
  certified_upper_group c15200 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15232 : ReportFamily HighOK highMeasure 15232 32 (upperReportField c15232.val) :=
  certified_upper_group c15232 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15264 : ReportFamily HighOK highMeasure 15264 32 (upperReportField c15264.val) :=
  certified_upper_group c15264 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15296 : ReportFamily HighOK highMeasure 15296 32 (upperReportField c15296.val) :=
  certified_upper_group c15296 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15328 : ReportFamily HighOK highMeasure 15328 32 (upperReportField c15328.val) :=
  certified_upper_group c15328 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15360 : ReportFamily HighOK highMeasure 15360 32 (upperReportField c15360.val) :=
  certified_upper_group c15360 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15392 : ReportFamily HighOK highMeasure 15392 32 (upperReportField c15392.val) :=
  certified_upper_group c15392 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15424 : ReportFamily HighOK highMeasure 15424 32 (upperReportField c15424.val) :=
  certified_upper_group c15424 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15456 : ReportFamily HighOK highMeasure 15456 32 (upperReportField c15456.val) :=
  certified_upper_group c15456 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15488 : ReportFamily HighOK highMeasure 15488 32 (upperReportField c15488.val) :=
  certified_upper_group c15488 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15520 : ReportFamily HighOK highMeasure 15520 32 (upperReportField c15520.val) :=
  certified_upper_group c15520 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15552 : ReportFamily HighOK highMeasure 15552 32 (upperReportField c15552.val) :=
  certified_upper_group c15552 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15584 : ReportFamily HighOK highMeasure 15584 32 (upperReportField c15584.val) :=
  certified_upper_group c15584 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15616 : ReportFamily HighOK highMeasure 15616 32 (upperReportField c15616.val) :=
  certified_upper_group c15616 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15648 : ReportFamily HighOK highMeasure 15648 32 (upperReportField c15648.val) :=
  certified_upper_group c15648 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15680 : ReportFamily HighOK highMeasure 15680 32 (upperReportField c15680.val) :=
  certified_upper_group c15680 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15712 : ReportFamily HighOK highMeasure 15712 32 (upperReportField c15712.val) :=
  certified_upper_group c15712 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15744 : ReportFamily HighOK highMeasure 15744 32 (upperReportField c15744.val) :=
  certified_upper_group c15744 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15776 : ReportFamily HighOK highMeasure 15776 32 (upperReportField c15776.val) :=
  certified_upper_group c15776 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15808 : ReportFamily HighOK highMeasure 15808 32 (upperReportField c15808.val) :=
  certified_upper_group c15808 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15840 : ReportFamily HighOK highMeasure 15840 32 (upperReportField c15840.val) :=
  certified_upper_group c15840 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15872 : ReportFamily HighOK highMeasure 15872 32 (upperReportField c15872.val) :=
  certified_upper_group c15872 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15904 : ReportFamily HighOK highMeasure 15904 32 (upperReportField c15904.val) :=
  certified_upper_group c15904 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15936 : ReportFamily HighOK highMeasure 15936 32 (upperReportField c15936.val) :=
  certified_upper_group c15936 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s15968 : ReportFamily HighOK highMeasure 15968 32 (upperReportField c15968.val) :=
  certified_upper_group c15968 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16000 : ReportFamily HighOK highMeasure 16000 32 (upperReportField c16000.val) :=
  certified_upper_group c16000 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16032 : ReportFamily HighOK highMeasure 16032 32 (upperReportField c16032.val) :=
  certified_upper_group c16032 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16064 : ReportFamily HighOK highMeasure 16064 32 (upperReportField c16064.val) :=
  certified_upper_group c16064 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16096 : ReportFamily HighOK highMeasure 16096 32 (upperReportField c16096.val) :=
  certified_upper_group c16096 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16128 : ReportFamily HighOK highMeasure 16128 32 (upperReportField c16128.val) :=
  certified_upper_group c16128 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16160 : ReportFamily HighOK highMeasure 16160 32 (upperReportField c16160.val) :=
  certified_upper_group c16160 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16192 : ReportFamily HighOK highMeasure 16192 32 (upperReportField c16192.val) :=
  certified_upper_group c16192 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16224 : ReportFamily HighOK highMeasure 16224 32 (upperReportField c16224.val) :=
  certified_upper_group c16224 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16256 : ReportFamily HighOK highMeasure 16256 32 (upperReportField c16256.val) :=
  certified_upper_group c16256 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16288 : ReportFamily HighOK highMeasure 16288 32 (upperReportField c16288.val) :=
  certified_upper_group c16288 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16320 : ReportFamily HighOK highMeasure 16320 32 (upperReportField c16320.val) :=
  certified_upper_group c16320 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16352 : ReportFamily HighOK highMeasure 16352 32 (upperReportField c16352.val) :=
  certified_upper_group c16352 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16384 : ReportFamily HighOK highMeasure 16384 32 (upperReportField c16384.val) :=
  certified_upper_group c16384 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16416 : ReportFamily HighOK highMeasure 16416 32 (upperReportField c16416.val) :=
  certified_upper_group c16416 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16448 : ReportFamily HighOK highMeasure 16448 32 (upperReportField c16448.val) :=
  certified_upper_group c16448 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16480 : ReportFamily HighOK highMeasure 16480 32 (upperReportField c16480.val) :=
  certified_upper_group c16480 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16512 : ReportFamily HighOK highMeasure 16512 32 (upperReportField c16512.val) :=
  certified_upper_group c16512 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16544 : ReportFamily HighOK highMeasure 16544 32 (upperReportField c16544.val) :=
  certified_upper_group c16544 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16576 : ReportFamily HighOK highMeasure 16576 32 (upperReportField c16576.val) :=
  certified_upper_group c16576 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16608 : ReportFamily HighOK highMeasure 16608 32 (upperReportField c16608.val) :=
  certified_upper_group c16608 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16640 : ReportFamily HighOK highMeasure 16640 32 (upperReportField c16640.val) :=
  certified_upper_group c16640 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16672 : ReportFamily HighOK highMeasure 16672 32 (upperReportField c16672.val) :=
  certified_upper_group c16672 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16704 : ReportFamily HighOK highMeasure 16704 32 (upperReportField c16704.val) :=
  certified_upper_group c16704 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16736 : ReportFamily HighOK highMeasure 16736 32 (upperReportField c16736.val) :=
  certified_upper_group c16736 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16768 : ReportFamily HighOK highMeasure 16768 32 (upperReportField c16768.val) :=
  certified_upper_group c16768 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16800 : ReportFamily HighOK highMeasure 16800 32 (upperReportField c16800.val) :=
  certified_upper_group c16800 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16832 : ReportFamily HighOK highMeasure 16832 32 (upperReportField c16832.val) :=
  certified_upper_group c16832 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16864 : ReportFamily HighOK highMeasure 16864 32 (upperReportField c16864.val) :=
  certified_upper_group c16864 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16896 : ReportFamily HighOK highMeasure 16896 32 (upperReportField c16896.val) :=
  certified_upper_group c16896 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16928 : ReportFamily HighOK highMeasure 16928 32 (upperReportField c16928.val) :=
  certified_upper_group c16928 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16960 : ReportFamily HighOK highMeasure 16960 32 (upperReportField c16960.val) :=
  certified_upper_group c16960 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s16992 : ReportFamily HighOK highMeasure 16992 32 (upperReportField c16992.val) :=
  certified_upper_group c16992 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17024 : ReportFamily HighOK highMeasure 17024 32 (upperReportField c17024.val) :=
  certified_upper_group c17024 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17056 : ReportFamily HighOK highMeasure 17056 32 (upperReportField c17056.val) :=
  certified_upper_group c17056 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17088 : ReportFamily HighOK highMeasure 17088 32 (upperReportField c17088.val) :=
  certified_upper_group c17088 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17120 : ReportFamily HighOK highMeasure 17120 32 (upperReportField c17120.val) :=
  certified_upper_group c17120 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17152 : ReportFamily HighOK highMeasure 17152 32 (upperReportField c17152.val) :=
  certified_upper_group c17152 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17184 : ReportFamily HighOK highMeasure 17184 32 (upperReportField c17184.val) :=
  certified_upper_group c17184 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17216 : ReportFamily HighOK highMeasure 17216 32 (upperReportField c17216.val) :=
  certified_upper_group c17216 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17248 : ReportFamily HighOK highMeasure 17248 32 (upperReportField c17248.val) :=
  certified_upper_group c17248 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17280 : ReportFamily HighOK highMeasure 17280 32 (upperReportField c17280.val) :=
  certified_upper_group c17280 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17312 : ReportFamily HighOK highMeasure 17312 32 (upperReportField c17312.val) :=
  certified_upper_group c17312 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17344 : ReportFamily HighOK highMeasure 17344 32 (upperReportField c17344.val) :=
  certified_upper_group c17344 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17376 : ReportFamily HighOK highMeasure 17376 32 (upperReportField c17376.val) :=
  certified_upper_group c17376 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17408 : ReportFamily HighOK highMeasure 17408 32 (upperReportField c17408.val) :=
  certified_upper_group c17408 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17440 : ReportFamily HighOK highMeasure 17440 32 (upperReportField c17440.val) :=
  certified_upper_group c17440 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17472 : ReportFamily HighOK highMeasure 17472 32 (upperReportField c17472.val) :=
  certified_upper_group c17472 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17504 : ReportFamily HighOK highMeasure 17504 32 (upperReportField c17504.val) :=
  certified_upper_group c17504 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17536 : ReportFamily HighOK highMeasure 17536 32 (upperReportField c17536.val) :=
  certified_upper_group c17536 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17568 : ReportFamily HighOK highMeasure 17568 32 (upperReportField c17568.val) :=
  certified_upper_group c17568 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17600 : ReportFamily HighOK highMeasure 17600 32 (upperReportField c17600.val) :=
  certified_upper_group c17600 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17632 : ReportFamily HighOK highMeasure 17632 32 (upperReportField c17632.val) :=
  certified_upper_group c17632 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17664 : ReportFamily HighOK highMeasure 17664 32 (upperReportField c17664.val) :=
  certified_upper_group c17664 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17696 : ReportFamily HighOK highMeasure 17696 32 (upperReportField c17696.val) :=
  certified_upper_group c17696 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17728 : ReportFamily HighOK highMeasure 17728 32 (upperReportField c17728.val) :=
  certified_upper_group c17728 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17760 : ReportFamily HighOK highMeasure 17760 32 (upperReportField c17760.val) :=
  certified_upper_group c17760 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17792 : ReportFamily HighOK highMeasure 17792 32 (upperReportField c17792.val) :=
  certified_upper_group c17792 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17824 : ReportFamily HighOK highMeasure 17824 32 (upperReportField c17824.val) :=
  certified_upper_group c17824 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17856 : ReportFamily HighOK highMeasure 17856 32 (upperReportField c17856.val) :=
  certified_upper_group c17856 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17888 : ReportFamily HighOK highMeasure 17888 32 (upperReportField c17888.val) :=
  certified_upper_group c17888 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17920 : ReportFamily HighOK highMeasure 17920 32 (upperReportField c17920.val) :=
  certified_upper_group c17920 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17952 : ReportFamily HighOK highMeasure 17952 32 (upperReportField c17952.val) :=
  certified_upper_group c17952 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s17984 : ReportFamily HighOK highMeasure 17984 32 (upperReportField c17984.val) :=
  certified_upper_group c17984 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18016 : ReportFamily HighOK highMeasure 18016 32 (upperReportField c18016.val) :=
  certified_upper_group c18016 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18048 : ReportFamily HighOK highMeasure 18048 32 (upperReportField c18048.val) :=
  certified_upper_group c18048 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18080 : ReportFamily HighOK highMeasure 18080 32 (upperReportField c18080.val) :=
  certified_upper_group c18080 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18112 : ReportFamily HighOK highMeasure 18112 32 (upperReportField c18112.val) :=
  certified_upper_group c18112 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18144 : ReportFamily HighOK highMeasure 18144 32 (upperReportField c18144.val) :=
  certified_upper_group c18144 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18176 : ReportFamily HighOK highMeasure 18176 32 (upperReportField c18176.val) :=
  certified_upper_group c18176 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18208 : ReportFamily HighOK highMeasure 18208 32 (upperReportField c18208.val) :=
  certified_upper_group c18208 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18240 : ReportFamily HighOK highMeasure 18240 32 (upperReportField c18240.val) :=
  certified_upper_group c18240 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18272 : ReportFamily HighOK highMeasure 18272 32 (upperReportField c18272.val) :=
  certified_upper_group c18272 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18304 : ReportFamily HighOK highMeasure 18304 32 (upperReportField c18304.val) :=
  certified_upper_group c18304 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18336 : ReportFamily HighOK highMeasure 18336 32 (upperReportField c18336.val) :=
  certified_upper_group c18336 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18368 : ReportFamily HighOK highMeasure 18368 32 (upperReportField c18368.val) :=
  certified_upper_group c18368 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18400 : ReportFamily HighOK highMeasure 18400 32 (upperReportField c18400.val) :=
  certified_upper_group c18400 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18432 : ReportFamily HighOK highMeasure 18432 32 (upperReportField c18432.val) :=
  certified_upper_group c18432 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18464 : ReportFamily HighOK highMeasure 18464 32 (upperReportField c18464.val) :=
  certified_upper_group c18464 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18496 : ReportFamily HighOK highMeasure 18496 32 (upperReportField c18496.val) :=
  certified_upper_group c18496 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18528 : ReportFamily HighOK highMeasure 18528 32 (upperReportField c18528.val) :=
  certified_upper_group c18528 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18560 : ReportFamily HighOK highMeasure 18560 32 (upperReportField c18560.val) :=
  certified_upper_group c18560 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18592 : ReportFamily HighOK highMeasure 18592 32 (upperReportField c18592.val) :=
  certified_upper_group c18592 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18624 : ReportFamily HighOK highMeasure 18624 32 (upperReportField c18624.val) :=
  certified_upper_group c18624 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18656 : ReportFamily HighOK highMeasure 18656 32 (upperReportField c18656.val) :=
  certified_upper_group c18656 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18688 : ReportFamily HighOK highMeasure 18688 32 (upperReportField c18688.val) :=
  certified_upper_group c18688 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18720 : ReportFamily HighOK highMeasure 18720 32 (upperReportField c18720.val) :=
  certified_upper_group c18720 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18752 : ReportFamily HighOK highMeasure 18752 32 (upperReportField c18752.val) :=
  certified_upper_group c18752 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18784 : ReportFamily HighOK highMeasure 18784 32 (upperReportField c18784.val) :=
  certified_upper_group c18784 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18816 : ReportFamily HighOK highMeasure 18816 32 (upperReportField c18816.val) :=
  certified_upper_group c18816 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18848 : ReportFamily HighOK highMeasure 18848 32 (upperReportField c18848.val) :=
  certified_upper_group c18848 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18880 : ReportFamily HighOK highMeasure 18880 32 (upperReportField c18880.val) :=
  certified_upper_group c18880 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18912 : ReportFamily HighOK highMeasure 18912 32 (upperReportField c18912.val) :=
  certified_upper_group c18912 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18944 : ReportFamily HighOK highMeasure 18944 32 (upperReportField c18944.val) :=
  certified_upper_group c18944 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s18976 : ReportFamily HighOK highMeasure 18976 32 (upperReportField c18976.val) :=
  certified_upper_group c18976 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19008 : ReportFamily HighOK highMeasure 19008 32 (upperReportField c19008.val) :=
  certified_upper_group c19008 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19040 : ReportFamily HighOK highMeasure 19040 32 (upperReportField c19040.val) :=
  certified_upper_group c19040 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19072 : ReportFamily HighOK highMeasure 19072 32 (upperReportField c19072.val) :=
  certified_upper_group c19072 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19104 : ReportFamily HighOK highMeasure 19104 32 (upperReportField c19104.val) :=
  certified_upper_group c19104 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19136 : ReportFamily HighOK highMeasure 19136 32 (upperReportField c19136.val) :=
  certified_upper_group c19136 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19168 : ReportFamily HighOK highMeasure 19168 32 (upperReportField c19168.val) :=
  certified_upper_group c19168 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19200 : ReportFamily HighOK highMeasure 19200 32 (upperReportField c19200.val) :=
  certified_upper_group c19200 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19232 : ReportFamily HighOK highMeasure 19232 32 (upperReportField c19232.val) :=
  certified_upper_group c19232 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19264 : ReportFamily HighOK highMeasure 19264 32 (upperReportField c19264.val) :=
  certified_upper_group c19264 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19296 : ReportFamily HighOK highMeasure 19296 32 (upperReportField c19296.val) :=
  certified_upper_group c19296 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19328 : ReportFamily HighOK highMeasure 19328 32 (upperReportField c19328.val) :=
  certified_upper_group c19328 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19360 : ReportFamily HighOK highMeasure 19360 32 (upperReportField c19360.val) :=
  certified_upper_group c19360 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19392 : ReportFamily HighOK highMeasure 19392 32 (upperReportField c19392.val) :=
  certified_upper_group c19392 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19424 : ReportFamily HighOK highMeasure 19424 32 (upperReportField c19424.val) :=
  certified_upper_group c19424 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19456 : ReportFamily HighOK highMeasure 19456 32 (upperReportField c19456.val) :=
  certified_upper_group c19456 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19488 : ReportFamily HighOK highMeasure 19488 32 (upperReportField c19488.val) :=
  certified_upper_group c19488 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19520 : ReportFamily HighOK highMeasure 19520 32 (upperReportField c19520.val) :=
  certified_upper_group c19520 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19552 : ReportFamily HighOK highMeasure 19552 32 (upperReportField c19552.val) :=
  certified_upper_group c19552 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19584 : ReportFamily HighOK highMeasure 19584 32 (upperReportField c19584.val) :=
  certified_upper_group c19584 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19616 : ReportFamily HighOK highMeasure 19616 32 (upperReportField c19616.val) :=
  certified_upper_group c19616 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19648 : ReportFamily HighOK highMeasure 19648 32 (upperReportField c19648.val) :=
  certified_upper_group c19648 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19680 : ReportFamily HighOK highMeasure 19680 32 (upperReportField c19680.val) :=
  certified_upper_group c19680 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19712 : ReportFamily HighOK highMeasure 19712 32 (upperReportField c19712.val) :=
  certified_upper_group c19712 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19744 : ReportFamily HighOK highMeasure 19744 32 (upperReportField c19744.val) :=
  certified_upper_group c19744 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19776 : ReportFamily HighOK highMeasure 19776 32 (upperReportField c19776.val) :=
  certified_upper_group c19776 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19808 : ReportFamily HighOK highMeasure 19808 32 (upperReportField c19808.val) :=
  certified_upper_group c19808 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19840 : ReportFamily HighOK highMeasure 19840 32 (upperReportField c19840.val) :=
  certified_upper_group c19840 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19872 : ReportFamily HighOK highMeasure 19872 32 (upperReportField c19872.val) :=
  certified_upper_group c19872 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19904 : ReportFamily HighOK highMeasure 19904 32 (upperReportField c19904.val) :=
  certified_upper_group c19904 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19936 : ReportFamily HighOK highMeasure 19936 32 (upperReportField c19936.val) :=
  certified_upper_group c19936 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s19968 : ReportFamily HighOK highMeasure 19968 32 (upperReportField c19968.val) :=
  certified_upper_group c19968 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20000 : ReportFamily HighOK highMeasure 20000 32 (upperReportField c20000.val) :=
  certified_upper_group c20000 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20032 : ReportFamily HighOK highMeasure 20032 32 (upperReportField c20032.val) :=
  certified_upper_group c20032 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20064 : ReportFamily HighOK highMeasure 20064 32 (upperReportField c20064.val) :=
  certified_upper_group c20064 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20096 : ReportFamily HighOK highMeasure 20096 32 (upperReportField c20096.val) :=
  certified_upper_group c20096 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20128 : ReportFamily HighOK highMeasure 20128 32 (upperReportField c20128.val) :=
  certified_upper_group c20128 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20160 : ReportFamily HighOK highMeasure 20160 32 (upperReportField c20160.val) :=
  certified_upper_group c20160 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20192 : ReportFamily HighOK highMeasure 20192 32 (upperReportField c20192.val) :=
  certified_upper_group c20192 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20224 : ReportFamily HighOK highMeasure 20224 32 (upperReportField c20224.val) :=
  certified_upper_group c20224 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20256 : ReportFamily HighOK highMeasure 20256 32 (upperReportField c20256.val) :=
  certified_upper_group c20256 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20288 : ReportFamily HighOK highMeasure 20288 32 (upperReportField c20288.val) :=
  certified_upper_group c20288 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20320 : ReportFamily HighOK highMeasure 20320 32 (upperReportField c20320.val) :=
  certified_upper_group c20320 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20352 : ReportFamily HighOK highMeasure 20352 32 (upperReportField c20352.val) :=
  certified_upper_group c20352 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20384 : ReportFamily HighOK highMeasure 20384 32 (upperReportField c20384.val) :=
  certified_upper_group c20384 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20416 : ReportFamily HighOK highMeasure 20416 32 (upperReportField c20416.val) :=
  certified_upper_group c20416 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20448 : ReportFamily HighOK highMeasure 20448 32 (upperReportField c20448.val) :=
  certified_upper_group c20448 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20480 : ReportFamily HighOK highMeasure 20480 32 (upperReportField c20480.val) :=
  certified_upper_group c20480 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20512 : ReportFamily HighOK highMeasure 20512 32 (upperReportField c20512.val) :=
  certified_upper_group c20512 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20544 : ReportFamily HighOK highMeasure 20544 32 (upperReportField c20544.val) :=
  certified_upper_group c20544 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20576 : ReportFamily HighOK highMeasure 20576 32 (upperReportField c20576.val) :=
  certified_upper_group c20576 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20608 : ReportFamily HighOK highMeasure 20608 32 (upperReportField c20608.val) :=
  certified_upper_group c20608 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20640 : ReportFamily HighOK highMeasure 20640 32 (upperReportField c20640.val) :=
  certified_upper_group c20640 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20672 : ReportFamily HighOK highMeasure 20672 32 (upperReportField c20672.val) :=
  certified_upper_group c20672 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20704 : ReportFamily HighOK highMeasure 20704 32 (upperReportField c20704.val) :=
  certified_upper_group c20704 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20736 : ReportFamily HighOK highMeasure 20736 32 (upperReportField c20736.val) :=
  certified_upper_group c20736 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20768 : ReportFamily HighOK highMeasure 20768 32 (upperReportField c20768.val) :=
  certified_upper_group c20768 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20800 : ReportFamily HighOK highMeasure 20800 32 (upperReportField c20800.val) :=
  certified_upper_group c20800 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20832 : ReportFamily HighOK highMeasure 20832 32 (upperReportField c20832.val) :=
  certified_upper_group c20832 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20864 : ReportFamily HighOK highMeasure 20864 32 (upperReportField c20864.val) :=
  certified_upper_group c20864 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20896 : ReportFamily HighOK highMeasure 20896 32 (upperReportField c20896.val) :=
  certified_upper_group c20896 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20928 : ReportFamily HighOK highMeasure 20928 32 (upperReportField c20928.val) :=
  certified_upper_group c20928 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20960 : ReportFamily HighOK highMeasure 20960 32 (upperReportField c20960.val) :=
  certified_upper_group c20960 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s20992 : ReportFamily HighOK highMeasure 20992 32 (upperReportField c20992.val) :=
  certified_upper_group c20992 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21024 : ReportFamily HighOK highMeasure 21024 32 (upperReportField c21024.val) :=
  certified_upper_group c21024 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21056 : ReportFamily HighOK highMeasure 21056 32 (upperReportField c21056.val) :=
  certified_upper_group c21056 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21088 : ReportFamily HighOK highMeasure 21088 32 (upperReportField c21088.val) :=
  certified_upper_group c21088 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21120 : ReportFamily HighOK highMeasure 21120 32 (upperReportField c21120.val) :=
  certified_upper_group c21120 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21152 : ReportFamily HighOK highMeasure 21152 32 (upperReportField c21152.val) :=
  certified_upper_group c21152 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21184 : ReportFamily HighOK highMeasure 21184 32 (upperReportField c21184.val) :=
  certified_upper_group c21184 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21216 : ReportFamily HighOK highMeasure 21216 32 (upperReportField c21216.val) :=
  certified_upper_group c21216 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21248 : ReportFamily HighOK highMeasure 21248 32 (upperReportField c21248.val) :=
  certified_upper_group c21248 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21280 : ReportFamily HighOK highMeasure 21280 32 (upperReportField c21280.val) :=
  certified_upper_group c21280 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21312 : ReportFamily HighOK highMeasure 21312 32 (upperReportField c21312.val) :=
  certified_upper_group c21312 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21344 : ReportFamily HighOK highMeasure 21344 32 (upperReportField c21344.val) :=
  certified_upper_group c21344 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21376 : ReportFamily HighOK highMeasure 21376 32 (upperReportField c21376.val) :=
  certified_upper_group c21376 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21408 : ReportFamily HighOK highMeasure 21408 32 (upperReportField c21408.val) :=
  certified_upper_group c21408 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21440 : ReportFamily HighOK highMeasure 21440 32 (upperReportField c21440.val) :=
  certified_upper_group c21440 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21472 : ReportFamily HighOK highMeasure 21472 32 (upperReportField c21472.val) :=
  certified_upper_group c21472 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21504 : ReportFamily HighOK highMeasure 21504 32 (upperReportField c21504.val) :=
  certified_upper_group c21504 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21536 : ReportFamily HighOK highMeasure 21536 32 (upperReportField c21536.val) :=
  certified_upper_group c21536 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21568 : ReportFamily HighOK highMeasure 21568 32 (upperReportField c21568.val) :=
  certified_upper_group c21568 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21600 : ReportFamily HighOK highMeasure 21600 32 (upperReportField c21600.val) :=
  certified_upper_group c21600 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21632 : ReportFamily HighOK highMeasure 21632 32 (upperReportField c21632.val) :=
  certified_upper_group c21632 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21664 : ReportFamily HighOK highMeasure 21664 32 (upperReportField c21664.val) :=
  certified_upper_group c21664 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21696 : ReportFamily HighOK highMeasure 21696 32 (upperReportField c21696.val) :=
  certified_upper_group c21696 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21728 : ReportFamily HighOK highMeasure 21728 32 (upperReportField c21728.val) :=
  certified_upper_group c21728 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21760 : ReportFamily HighOK highMeasure 21760 32 (upperReportField c21760.val) :=
  certified_upper_group c21760 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21792 : ReportFamily HighOK highMeasure 21792 32 (upperReportField c21792.val) :=
  certified_upper_group c21792 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21824 : ReportFamily HighOK highMeasure 21824 32 (upperReportField c21824.val) :=
  certified_upper_group c21824 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21856 : ReportFamily HighOK highMeasure 21856 32 (upperReportField c21856.val) :=
  certified_upper_group c21856 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21888 : ReportFamily HighOK highMeasure 21888 32 (upperReportField c21888.val) :=
  certified_upper_group c21888 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21920 : ReportFamily HighOK highMeasure 21920 32 (upperReportField c21920.val) :=
  certified_upper_group c21920 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21952 : ReportFamily HighOK highMeasure 21952 32 (upperReportField c21952.val) :=
  certified_upper_group c21952 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s21984 : ReportFamily HighOK highMeasure 21984 32 (upperReportField c21984.val) :=
  certified_upper_group c21984 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22016 : ReportFamily HighOK highMeasure 22016 32 (upperReportField c22016.val) :=
  certified_upper_group c22016 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22048 : ReportFamily HighOK highMeasure 22048 32 (upperReportField c22048.val) :=
  certified_upper_group c22048 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22080 : ReportFamily HighOK highMeasure 22080 32 (upperReportField c22080.val) :=
  certified_upper_group c22080 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22112 : ReportFamily HighOK highMeasure 22112 32 (upperReportField c22112.val) :=
  certified_upper_group c22112 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22144 : ReportFamily HighOK highMeasure 22144 32 (upperReportField c22144.val) :=
  certified_upper_group c22144 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22176 : ReportFamily HighOK highMeasure 22176 32 (upperReportField c22176.val) :=
  certified_upper_group c22176 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22208 : ReportFamily HighOK highMeasure 22208 32 (upperReportField c22208.val) :=
  certified_upper_group c22208 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22240 : ReportFamily HighOK highMeasure 22240 32 (upperReportField c22240.val) :=
  certified_upper_group c22240 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22272 : ReportFamily HighOK highMeasure 22272 32 (upperReportField c22272.val) :=
  certified_upper_group c22272 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22304 : ReportFamily HighOK highMeasure 22304 32 (upperReportField c22304.val) :=
  certified_upper_group c22304 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22336 : ReportFamily HighOK highMeasure 22336 32 (upperReportField c22336.val) :=
  certified_upper_group c22336 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22368 : ReportFamily HighOK highMeasure 22368 32 (upperReportField c22368.val) :=
  certified_upper_group c22368 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22400 : ReportFamily HighOK highMeasure 22400 32 (upperReportField c22400.val) :=
  certified_upper_group c22400 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22432 : ReportFamily HighOK highMeasure 22432 32 (upperReportField c22432.val) :=
  certified_upper_group c22432 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22464 : ReportFamily HighOK highMeasure 22464 32 (upperReportField c22464.val) :=
  certified_upper_group c22464 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22496 : ReportFamily HighOK highMeasure 22496 32 (upperReportField c22496.val) :=
  certified_upper_group c22496 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22528 : ReportFamily HighOK highMeasure 22528 32 (upperReportField c22528.val) :=
  certified_upper_group c22528 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22560 : ReportFamily HighOK highMeasure 22560 32 (upperReportField c22560.val) :=
  certified_upper_group c22560 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22592 : ReportFamily HighOK highMeasure 22592 32 (upperReportField c22592.val) :=
  certified_upper_group c22592 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22624 : ReportFamily HighOK highMeasure 22624 32 (upperReportField c22624.val) :=
  certified_upper_group c22624 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22656 : ReportFamily HighOK highMeasure 22656 32 (upperReportField c22656.val) :=
  certified_upper_group c22656 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22688 : ReportFamily HighOK highMeasure 22688 32 (upperReportField c22688.val) :=
  certified_upper_group c22688 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22720 : ReportFamily HighOK highMeasure 22720 32 (upperReportField c22720.val) :=
  certified_upper_group c22720 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22752 : ReportFamily HighOK highMeasure 22752 32 (upperReportField c22752.val) :=
  certified_upper_group c22752 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22784 : ReportFamily HighOK highMeasure 22784 32 (upperReportField c22784.val) :=
  certified_upper_group c22784 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22816 : ReportFamily HighOK highMeasure 22816 32 (upperReportField c22816.val) :=
  certified_upper_group c22816 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22848 : ReportFamily HighOK highMeasure 22848 32 (upperReportField c22848.val) :=
  certified_upper_group c22848 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22880 : ReportFamily HighOK highMeasure 22880 32 (upperReportField c22880.val) :=
  certified_upper_group c22880 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22912 : ReportFamily HighOK highMeasure 22912 32 (upperReportField c22912.val) :=
  certified_upper_group c22912 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22944 : ReportFamily HighOK highMeasure 22944 32 (upperReportField c22944.val) :=
  certified_upper_group c22944 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s22976 : ReportFamily HighOK highMeasure 22976 32 (upperReportField c22976.val) :=
  certified_upper_group c22976 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23008 : ReportFamily HighOK highMeasure 23008 32 (upperReportField c23008.val) :=
  certified_upper_group c23008 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23040 : ReportFamily HighOK highMeasure 23040 32 (upperReportField c23040.val) :=
  certified_upper_group c23040 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23072 : ReportFamily HighOK highMeasure 23072 32 (upperReportField c23072.val) :=
  certified_upper_group c23072 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23104 : ReportFamily HighOK highMeasure 23104 32 (upperReportField c23104.val) :=
  certified_upper_group c23104 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23136 : ReportFamily HighOK highMeasure 23136 32 (upperReportField c23136.val) :=
  certified_upper_group c23136 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23168 : ReportFamily HighOK highMeasure 23168 32 (upperReportField c23168.val) :=
  certified_upper_group c23168 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23200 : ReportFamily HighOK highMeasure 23200 32 (upperReportField c23200.val) :=
  certified_upper_group c23200 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23232 : ReportFamily HighOK highMeasure 23232 32 (upperReportField c23232.val) :=
  certified_upper_group c23232 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23264 : ReportFamily HighOK highMeasure 23264 32 (upperReportField c23264.val) :=
  certified_upper_group c23264 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23296 : ReportFamily HighOK highMeasure 23296 32 (upperReportField c23296.val) :=
  certified_upper_group c23296 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23328 : ReportFamily HighOK highMeasure 23328 32 (upperReportField c23328.val) :=
  certified_upper_group c23328 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23360 : ReportFamily HighOK highMeasure 23360 32 (upperReportField c23360.val) :=
  certified_upper_group c23360 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23392 : ReportFamily HighOK highMeasure 23392 32 (upperReportField c23392.val) :=
  certified_upper_group c23392 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23424 : ReportFamily HighOK highMeasure 23424 32 (upperReportField c23424.val) :=
  certified_upper_group c23424 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23456 : ReportFamily HighOK highMeasure 23456 32 (upperReportField c23456.val) :=
  certified_upper_group c23456 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23488 : ReportFamily HighOK highMeasure 23488 32 (upperReportField c23488.val) :=
  certified_upper_group c23488 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23520 : ReportFamily HighOK highMeasure 23520 32 (upperReportField c23520.val) :=
  certified_upper_group c23520 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23552 : ReportFamily HighOK highMeasure 23552 32 (upperReportField c23552.val) :=
  certified_upper_group c23552 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23584 : ReportFamily HighOK highMeasure 23584 32 (upperReportField c23584.val) :=
  certified_upper_group c23584 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23616 : ReportFamily HighOK highMeasure 23616 32 (upperReportField c23616.val) :=
  certified_upper_group c23616 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23648 : ReportFamily HighOK highMeasure 23648 32 (upperReportField c23648.val) :=
  certified_upper_group c23648 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23680 : ReportFamily HighOK highMeasure 23680 32 (upperReportField c23680.val) :=
  certified_upper_group c23680 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23712 : ReportFamily HighOK highMeasure 23712 32 (upperReportField c23712.val) :=
  certified_upper_group c23712 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23744 : ReportFamily HighOK highMeasure 23744 32 (upperReportField c23744.val) :=
  certified_upper_group c23744 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23776 : ReportFamily HighOK highMeasure 23776 32 (upperReportField c23776.val) :=
  certified_upper_group c23776 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23808 : ReportFamily HighOK highMeasure 23808 32 (upperReportField c23808.val) :=
  certified_upper_group c23808 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23840 : ReportFamily HighOK highMeasure 23840 32 (upperReportField c23840.val) :=
  certified_upper_group c23840 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23872 : ReportFamily HighOK highMeasure 23872 32 (upperReportField c23872.val) :=
  certified_upper_group c23872 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23904 : ReportFamily HighOK highMeasure 23904 32 (upperReportField c23904.val) :=
  certified_upper_group c23904 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23936 : ReportFamily HighOK highMeasure 23936 32 (upperReportField c23936.val) :=
  certified_upper_group c23936 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s23968 : ReportFamily HighOK highMeasure 23968 32 (upperReportField c23968.val) :=
  certified_upper_group c23968 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24000 : ReportFamily HighOK highMeasure 24000 32 (upperReportField c24000.val) :=
  certified_upper_group c24000 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24032 : ReportFamily HighOK highMeasure 24032 32 (upperReportField c24032.val) :=
  certified_upper_group c24032 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24064 : ReportFamily HighOK highMeasure 24064 32 (upperReportField c24064.val) :=
  certified_upper_group c24064 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24096 : ReportFamily HighOK highMeasure 24096 32 (upperReportField c24096.val) :=
  certified_upper_group c24096 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24128 : ReportFamily HighOK highMeasure 24128 32 (upperReportField c24128.val) :=
  certified_upper_group c24128 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24160 : ReportFamily HighOK highMeasure 24160 32 (upperReportField c24160.val) :=
  certified_upper_group c24160 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24192 : ReportFamily HighOK highMeasure 24192 32 (upperReportField c24192.val) :=
  certified_upper_group c24192 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24224 : ReportFamily HighOK highMeasure 24224 32 (upperReportField c24224.val) :=
  certified_upper_group c24224 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24256 : ReportFamily HighOK highMeasure 24256 32 (upperReportField c24256.val) :=
  certified_upper_group c24256 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24288 : ReportFamily HighOK highMeasure 24288 32 (upperReportField c24288.val) :=
  certified_upper_group c24288 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24320 : ReportFamily HighOK highMeasure 24320 32 (upperReportField c24320.val) :=
  certified_upper_group c24320 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24352 : ReportFamily HighOK highMeasure 24352 32 (upperReportField c24352.val) :=
  certified_upper_group c24352 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24384 : ReportFamily HighOK highMeasure 24384 32 (upperReportField c24384.val) :=
  certified_upper_group c24384 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24416 : ReportFamily HighOK highMeasure 24416 32 (upperReportField c24416.val) :=
  certified_upper_group c24416 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24448 : ReportFamily HighOK highMeasure 24448 32 (upperReportField c24448.val) :=
  certified_upper_group c24448 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24480 : ReportFamily HighOK highMeasure 24480 32 (upperReportField c24480.val) :=
  certified_upper_group c24480 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24512 : ReportFamily HighOK highMeasure 24512 32 (upperReportField c24512.val) :=
  certified_upper_group c24512 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24544 : ReportFamily HighOK highMeasure 24544 32 (upperReportField c24544.val) :=
  certified_upper_group c24544 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24576 : ReportFamily HighOK highMeasure 24576 32 (upperReportField c24576.val) :=
  certified_upper_group c24576 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24608 : ReportFamily HighOK highMeasure 24608 32 (upperReportField c24608.val) :=
  certified_upper_group c24608 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24640 : ReportFamily HighOK highMeasure 24640 32 (upperReportField c24640.val) :=
  certified_upper_group c24640 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24672 : ReportFamily HighOK highMeasure 24672 32 (upperReportField c24672.val) :=
  certified_upper_group c24672 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24704 : ReportFamily HighOK highMeasure 24704 32 (upperReportField c24704.val) :=
  certified_upper_group c24704 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24736 : ReportFamily HighOK highMeasure 24736 32 (upperReportField c24736.val) :=
  certified_upper_group c24736 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24768 : ReportFamily HighOK highMeasure 24768 32 (upperReportField c24768.val) :=
  certified_upper_group c24768 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24800 : ReportFamily HighOK highMeasure 24800 32 (upperReportField c24800.val) :=
  certified_upper_group c24800 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24832 : ReportFamily HighOK highMeasure 24832 32 (upperReportField c24832.val) :=
  certified_upper_group c24832 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24864 : ReportFamily HighOK highMeasure 24864 32 (upperReportField c24864.val) :=
  certified_upper_group c24864 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24896 : ReportFamily HighOK highMeasure 24896 32 (upperReportField c24896.val) :=
  certified_upper_group c24896 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24928 : ReportFamily HighOK highMeasure 24928 32 (upperReportField c24928.val) :=
  certified_upper_group c24928 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24960 : ReportFamily HighOK highMeasure 24960 32 (upperReportField c24960.val) :=
  certified_upper_group c24960 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s24992 : ReportFamily HighOK highMeasure 24992 32 (upperReportField c24992.val) :=
  certified_upper_group c24992 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25024 : ReportFamily HighOK highMeasure 25024 32 (upperReportField c25024.val) :=
  certified_upper_group c25024 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25056 : ReportFamily HighOK highMeasure 25056 32 (upperReportField c25056.val) :=
  certified_upper_group c25056 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25088 : ReportFamily HighOK highMeasure 25088 32 (upperReportField c25088.val) :=
  certified_upper_group c25088 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25120 : ReportFamily HighOK highMeasure 25120 32 (upperReportField c25120.val) :=
  certified_upper_group c25120 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25152 : ReportFamily HighOK highMeasure 25152 32 (upperReportField c25152.val) :=
  certified_upper_group c25152 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25184 : ReportFamily HighOK highMeasure 25184 32 (upperReportField c25184.val) :=
  certified_upper_group c25184 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25216 : ReportFamily HighOK highMeasure 25216 32 (upperReportField c25216.val) :=
  certified_upper_group c25216 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25248 : ReportFamily HighOK highMeasure 25248 32 (upperReportField c25248.val) :=
  certified_upper_group c25248 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25280 : ReportFamily HighOK highMeasure 25280 32 (upperReportField c25280.val) :=
  certified_upper_group c25280 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25312 : ReportFamily HighOK highMeasure 25312 32 (upperReportField c25312.val) :=
  certified_upper_group c25312 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25344 : ReportFamily HighOK highMeasure 25344 32 (upperReportField c25344.val) :=
  certified_upper_group c25344 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25376 : ReportFamily HighOK highMeasure 25376 32 (upperReportField c25376.val) :=
  certified_upper_group c25376 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25408 : ReportFamily HighOK highMeasure 25408 32 (upperReportField c25408.val) :=
  certified_upper_group c25408 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25440 : ReportFamily HighOK highMeasure 25440 32 (upperReportField c25440.val) :=
  certified_upper_group c25440 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25472 : ReportFamily HighOK highMeasure 25472 32 (upperReportField c25472.val) :=
  certified_upper_group c25472 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25504 : ReportFamily HighOK highMeasure 25504 32 (upperReportField c25504.val) :=
  certified_upper_group c25504 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25536 : ReportFamily HighOK highMeasure 25536 32 (upperReportField c25536.val) :=
  certified_upper_group c25536 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25568 : ReportFamily HighOK highMeasure 25568 32 (upperReportField c25568.val) :=
  certified_upper_group c25568 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25600 : ReportFamily HighOK highMeasure 25600 32 (upperReportField c25600.val) :=
  certified_upper_group c25600 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25632 : ReportFamily HighOK highMeasure 25632 32 (upperReportField c25632.val) :=
  certified_upper_group c25632 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25664 : ReportFamily HighOK highMeasure 25664 32 (upperReportField c25664.val) :=
  certified_upper_group c25664 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25696 : ReportFamily HighOK highMeasure 25696 32 (upperReportField c25696.val) :=
  certified_upper_group c25696 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25728 : ReportFamily HighOK highMeasure 25728 32 (upperReportField c25728.val) :=
  certified_upper_group c25728 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25760 : ReportFamily HighOK highMeasure 25760 32 (upperReportField c25760.val) :=
  certified_upper_group c25760 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25792 : ReportFamily HighOK highMeasure 25792 32 (upperReportField c25792.val) :=
  certified_upper_group c25792 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25824 : ReportFamily HighOK highMeasure 25824 32 (upperReportField c25824.val) :=
  certified_upper_group c25824 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25856 : ReportFamily HighOK highMeasure 25856 32 (upperReportField c25856.val) :=
  certified_upper_group c25856 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s25888 : ReportFamily HighOK highMeasure 25888 32 (upperReportField c25888.val) :=
  certified_upper_group c25888 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.UpperRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29760 : ReportFamily HighOK highMeasure 29760 32 (upperReportField c29760.val) :=
  certified_upper_group c29760 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29792 : ReportFamily HighOK highMeasure 29792 32 (upperReportField c29792.val) :=
  certified_upper_group c29792 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29824 : ReportFamily HighOK highMeasure 29824 32 (upperReportField c29824.val) :=
  certified_upper_group c29824 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29856 : ReportFamily HighOK highMeasure 29856 32 (upperReportField c29856.val) :=
  certified_upper_group c29856 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29888 : ReportFamily HighOK highMeasure 29888 32 (upperReportField c29888.val) :=
  certified_upper_group c29888 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29920 : ReportFamily HighOK highMeasure 29920 32 (upperReportField c29920.val) :=
  certified_upper_group c29920 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29952 : ReportFamily HighOK highMeasure 29952 32 (upperReportField c29952.val) :=
  certified_upper_group c29952 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem s29984 : ReportFamily HighOK highMeasure 29984 16 (upperReportField c29984.val) :=
  certified_upper_group c29984 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeRelations.SignedBridge.Moment.Terminal.UpperRows
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal.LowRows

set_option maxRecDepth 65536 in
theorem family : ReportFamily LowOK lowMeasure 0 512 lowTotals.val := by
  rw [lowTotals.property]
  exact sumProof_510

end PrimeRelations.SignedBridge.Moment.Terminal.LowRows
end
