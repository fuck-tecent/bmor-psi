import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords00
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords01
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords02
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords03
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords04
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords05
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords06
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords07
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords08
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords09
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords10
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords11
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords12
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords13
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords14
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords15
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords16
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords17
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords18
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords19
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords20
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords21
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords22
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords23
import Conjectures.Legendre.RedAExactDivisorModel.CertHighWords24

namespace LegendreFloor.RedA.Cert

-- Each signed plane has ten consecutive rows of width 280-y.
def packedHigh : HighTable := fun pos h y =>
  if h = 0 then (if pos then highWord10000 else highWord00000)
  else if h = 1 then
    (if y < 203 then
      (if y < 164 then
        (if y < 145 then
          (if y < 135 then
            (if y < 130 then
              (if y < 128 then
                (if y < 127 then
                  (if pos then highWord11126 else highWord01126)
                else
                  (if pos then highWord11127 else highWord01127))
              else
                (if y < 129 then
                  (if pos then highWord11128 else highWord01128)
                else
                  (if pos then highWord11129 else highWord01129)))
            else
              (if y < 132 then
                (if y < 131 then
                  (if pos then highWord11130 else highWord01130)
                else
                  (if pos then highWord11131 else highWord01131))
              else
                (if y < 133 then
                  (if pos then highWord11132 else highWord01132)
                else
                  (if y < 134 then
                    (if pos then highWord11133 else highWord01133)
                  else
                    (if pos then highWord11134 else highWord01134)))))
          else
            (if y < 140 then
              (if y < 137 then
                (if y < 136 then
                  (if pos then highWord11135 else highWord01135)
                else
                  (if pos then highWord11136 else highWord01136))
              else
                (if y < 138 then
                  (if pos then highWord11137 else highWord01137)
                else
                  (if y < 139 then
                    (if pos then highWord11138 else highWord01138)
                  else
                    (if pos then highWord11139 else highWord01139))))
            else
              (if y < 142 then
                (if y < 141 then
                  (if pos then highWord11140 else highWord01140)
                else
                  (if pos then highWord11141 else highWord01141))
              else
                (if y < 143 then
                  (if pos then highWord11142 else highWord01142)
                else
                  (if y < 144 then
                    (if pos then highWord11143 else highWord01143)
                  else
                    (if pos then highWord11144 else highWord01144))))))
        else
          (if y < 154 then
            (if y < 149 then
              (if y < 147 then
                (if y < 146 then
                  (if pos then highWord11145 else highWord01145)
                else
                  (if pos then highWord11146 else highWord01146))
              else
                (if y < 148 then
                  (if pos then highWord11147 else highWord01147)
                else
                  (if pos then highWord11148 else highWord01148)))
            else
              (if y < 151 then
                (if y < 150 then
                  (if pos then highWord11149 else highWord01149)
                else
                  (if pos then highWord11150 else highWord01150))
              else
                (if y < 152 then
                  (if pos then highWord11151 else highWord01151)
                else
                  (if y < 153 then
                    (if pos then highWord11152 else highWord01152)
                  else
                    (if pos then highWord11153 else highWord01153)))))
          else
            (if y < 159 then
              (if y < 156 then
                (if y < 155 then
                  (if pos then highWord11154 else highWord01154)
                else
                  (if pos then highWord11155 else highWord01155))
              else
                (if y < 157 then
                  (if pos then highWord11156 else highWord01156)
                else
                  (if y < 158 then
                    (if pos then highWord11157 else highWord01157)
                  else
                    (if pos then highWord11158 else highWord01158))))
            else
              (if y < 161 then
                (if y < 160 then
                  (if pos then highWord11159 else highWord01159)
                else
                  (if pos then highWord11160 else highWord01160))
              else
                (if y < 162 then
                  (if pos then highWord11161 else highWord01161)
                else
                  (if y < 163 then
                    (if pos then highWord11162 else highWord01162)
                  else
                    (if pos then highWord11163 else highWord01163)))))))
      else
        (if y < 183 then
          (if y < 173 then
            (if y < 168 then
              (if y < 166 then
                (if y < 165 then
                  (if pos then highWord11164 else highWord01164)
                else
                  (if pos then highWord11165 else highWord01165))
              else
                (if y < 167 then
                  (if pos then highWord11166 else highWord01166)
                else
                  (if pos then highWord11167 else highWord01167)))
            else
              (if y < 170 then
                (if y < 169 then
                  (if pos then highWord11168 else highWord01168)
                else
                  (if pos then highWord11169 else highWord01169))
              else
                (if y < 171 then
                  (if pos then highWord11170 else highWord01170)
                else
                  (if y < 172 then
                    (if pos then highWord11171 else highWord01171)
                  else
                    (if pos then highWord11172 else highWord01172)))))
          else
            (if y < 178 then
              (if y < 175 then
                (if y < 174 then
                  (if pos then highWord11173 else highWord01173)
                else
                  (if pos then highWord11174 else highWord01174))
              else
                (if y < 176 then
                  (if pos then highWord11175 else highWord01175)
                else
                  (if y < 177 then
                    (if pos then highWord11176 else highWord01176)
                  else
                    (if pos then highWord11177 else highWord01177))))
            else
              (if y < 180 then
                (if y < 179 then
                  (if pos then highWord11178 else highWord01178)
                else
                  (if pos then highWord11179 else highWord01179))
              else
                (if y < 181 then
                  (if pos then highWord11180 else highWord01180)
                else
                  (if y < 182 then
                    (if pos then highWord11181 else highWord01181)
                  else
                    (if pos then highWord11182 else highWord01182))))))
        else
          (if y < 193 then
            (if y < 188 then
              (if y < 185 then
                (if y < 184 then
                  (if pos then highWord11183 else highWord01183)
                else
                  (if pos then highWord11184 else highWord01184))
              else
                (if y < 186 then
                  (if pos then highWord11185 else highWord01185)
                else
                  (if y < 187 then
                    (if pos then highWord11186 else highWord01186)
                  else
                    (if pos then highWord11187 else highWord01187))))
            else
              (if y < 190 then
                (if y < 189 then
                  (if pos then highWord11188 else highWord01188)
                else
                  (if pos then highWord11189 else highWord01189))
              else
                (if y < 191 then
                  (if pos then highWord11190 else highWord01190)
                else
                  (if y < 192 then
                    (if pos then highWord11191 else highWord01191)
                  else
                    (if pos then highWord11192 else highWord01192)))))
          else
            (if y < 198 then
              (if y < 195 then
                (if y < 194 then
                  (if pos then highWord11193 else highWord01193)
                else
                  (if pos then highWord11194 else highWord01194))
              else
                (if y < 196 then
                  (if pos then highWord11195 else highWord01195)
                else
                  (if y < 197 then
                    (if pos then highWord11196 else highWord01196)
                  else
                    (if pos then highWord11197 else highWord01197))))
            else
              (if y < 200 then
                (if y < 199 then
                  (if pos then highWord11198 else highWord01198)
                else
                  (if pos then highWord11199 else highWord01199))
              else
                (if y < 201 then
                  (if pos then highWord11200 else highWord01200)
                else
                  (if y < 202 then
                    (if pos then highWord11201 else highWord01201)
                  else
                    (if pos then highWord11202 else highWord01202))))))))
    else
      (if y < 241 then
        (if y < 222 then
          (if y < 212 then
            (if y < 207 then
              (if y < 205 then
                (if y < 204 then
                  (if pos then highWord11203 else highWord01203)
                else
                  (if pos then highWord11204 else highWord01204))
              else
                (if y < 206 then
                  (if pos then highWord11205 else highWord01205)
                else
                  (if pos then highWord11206 else highWord01206)))
            else
              (if y < 209 then
                (if y < 208 then
                  (if pos then highWord11207 else highWord01207)
                else
                  (if pos then highWord11208 else highWord01208))
              else
                (if y < 210 then
                  (if pos then highWord11209 else highWord01209)
                else
                  (if y < 211 then
                    (if pos then highWord11210 else highWord01210)
                  else
                    (if pos then highWord11211 else highWord01211)))))
          else
            (if y < 217 then
              (if y < 214 then
                (if y < 213 then
                  (if pos then highWord11212 else highWord01212)
                else
                  (if pos then highWord11213 else highWord01213))
              else
                (if y < 215 then
                  (if pos then highWord11214 else highWord01214)
                else
                  (if y < 216 then
                    (if pos then highWord11215 else highWord01215)
                  else
                    (if pos then highWord11216 else highWord01216))))
            else
              (if y < 219 then
                (if y < 218 then
                  (if pos then highWord11217 else highWord01217)
                else
                  (if pos then highWord11218 else highWord01218))
              else
                (if y < 220 then
                  (if pos then highWord11219 else highWord01219)
                else
                  (if y < 221 then
                    (if pos then highWord11220 else highWord01220)
                  else
                    (if pos then highWord11221 else highWord01221))))))
        else
          (if y < 231 then
            (if y < 226 then
              (if y < 224 then
                (if y < 223 then
                  (if pos then highWord11222 else highWord01222)
                else
                  (if pos then highWord11223 else highWord01223))
              else
                (if y < 225 then
                  (if pos then highWord11224 else highWord01224)
                else
                  (if pos then highWord11225 else highWord01225)))
            else
              (if y < 228 then
                (if y < 227 then
                  (if pos then highWord11226 else highWord01226)
                else
                  (if pos then highWord11227 else highWord01227))
              else
                (if y < 229 then
                  (if pos then highWord11228 else highWord01228)
                else
                  (if y < 230 then
                    (if pos then highWord11229 else highWord01229)
                  else
                    (if pos then highWord11230 else highWord01230)))))
          else
            (if y < 236 then
              (if y < 233 then
                (if y < 232 then
                  (if pos then highWord11231 else highWord01231)
                else
                  (if pos then highWord11232 else highWord01232))
              else
                (if y < 234 then
                  (if pos then highWord11233 else highWord01233)
                else
                  (if y < 235 then
                    (if pos then highWord11234 else highWord01234)
                  else
                    (if pos then highWord11235 else highWord01235))))
            else
              (if y < 238 then
                (if y < 237 then
                  (if pos then highWord11236 else highWord01236)
                else
                  (if pos then highWord11237 else highWord01237))
              else
                (if y < 239 then
                  (if pos then highWord11238 else highWord01238)
                else
                  (if y < 240 then
                    (if pos then highWord11239 else highWord01239)
                  else
                    (if pos then highWord11240 else highWord01240)))))))
      else
        (if y < 260 then
          (if y < 250 then
            (if y < 245 then
              (if y < 243 then
                (if y < 242 then
                  (if pos then highWord11241 else highWord01241)
                else
                  (if pos then highWord11242 else highWord01242))
              else
                (if y < 244 then
                  (if pos then highWord11243 else highWord01243)
                else
                  (if pos then highWord11244 else highWord01244)))
            else
              (if y < 247 then
                (if y < 246 then
                  (if pos then highWord11245 else highWord01245)
                else
                  (if pos then highWord11246 else highWord01246))
              else
                (if y < 248 then
                  (if pos then highWord11247 else highWord01247)
                else
                  (if y < 249 then
                    (if pos then highWord11248 else highWord01248)
                  else
                    (if pos then highWord11249 else highWord01249)))))
          else
            (if y < 255 then
              (if y < 252 then
                (if y < 251 then
                  (if pos then highWord11250 else highWord01250)
                else
                  (if pos then highWord11251 else highWord01251))
              else
                (if y < 253 then
                  (if pos then highWord11252 else highWord01252)
                else
                  (if y < 254 then
                    (if pos then highWord11253 else highWord01253)
                  else
                    (if pos then highWord11254 else highWord01254))))
            else
              (if y < 257 then
                (if y < 256 then
                  (if pos then highWord11255 else highWord01255)
                else
                  (if pos then highWord11256 else highWord01256))
              else
                (if y < 258 then
                  (if pos then highWord11257 else highWord01257)
                else
                  (if y < 259 then
                    (if pos then highWord11258 else highWord01258)
                  else
                    (if pos then highWord11259 else highWord01259))))))
        else
          (if y < 270 then
            (if y < 265 then
              (if y < 262 then
                (if y < 261 then
                  (if pos then highWord11260 else highWord01260)
                else
                  (if pos then highWord11261 else highWord01261))
              else
                (if y < 263 then
                  (if pos then highWord11262 else highWord01262)
                else
                  (if y < 264 then
                    (if pos then highWord11263 else highWord01263)
                  else
                    (if pos then highWord11264 else highWord01264))))
            else
              (if y < 267 then
                (if y < 266 then
                  (if pos then highWord11265 else highWord01265)
                else
                  (if pos then highWord11266 else highWord01266))
              else
                (if y < 268 then
                  (if pos then highWord11267 else highWord01267)
                else
                  (if y < 269 then
                    (if pos then highWord11268 else highWord01268)
                  else
                    (if pos then highWord11269 else highWord01269)))))
          else
            (if y < 275 then
              (if y < 272 then
                (if y < 271 then
                  (if pos then highWord11270 else highWord01270)
                else
                  (if pos then highWord11271 else highWord01271))
              else
                (if y < 273 then
                  (if pos then highWord11272 else highWord01272)
                else
                  (if y < 274 then
                    (if pos then highWord11273 else highWord01273)
                  else
                    (if pos then highWord11274 else highWord01274))))
            else
              (if y < 277 then
                (if y < 276 then
                  (if pos then highWord11275 else highWord01275)
                else
                  (if pos then highWord11276 else highWord01276))
              else
                (if y < 278 then
                  (if pos then highWord11277 else highWord01277)
                else
                  (if y < 279 then
                    (if pos then highWord11278 else highWord01278)
                  else
                    (if pos then highWord11279 else highWord01279)))))))))
  else
    (if y < 266 then
      (if y < 259 then
        (if y < 255 then
          (if y < 253 then
            (if pos then highWord12252 else highWord02252)
          else
            (if y < 254 then
              (if pos then highWord12253 else highWord02253)
            else
              (if pos then highWord12254 else highWord02254)))
        else
          (if y < 257 then
            (if y < 256 then
              (if pos then highWord12255 else highWord02255)
            else
              (if pos then highWord12256 else highWord02256))
          else
            (if y < 258 then
              (if pos then highWord12257 else highWord02257)
            else
              (if pos then highWord12258 else highWord02258))))
      else
        (if y < 262 then
          (if y < 260 then
            (if pos then highWord12259 else highWord02259)
          else
            (if y < 261 then
              (if pos then highWord12260 else highWord02260)
            else
              (if pos then highWord12261 else highWord02261)))
        else
          (if y < 264 then
            (if y < 263 then
              (if pos then highWord12262 else highWord02262)
            else
              (if pos then highWord12263 else highWord02263))
          else
            (if y < 265 then
              (if pos then highWord12264 else highWord02264)
            else
              (if pos then highWord12265 else highWord02265)))))
    else
      (if y < 273 then
        (if y < 269 then
          (if y < 267 then
            (if pos then highWord12266 else highWord02266)
          else
            (if y < 268 then
              (if pos then highWord12267 else highWord02267)
            else
              (if pos then highWord12268 else highWord02268)))
        else
          (if y < 271 then
            (if y < 270 then
              (if pos then highWord12269 else highWord02269)
            else
              (if pos then highWord12270 else highWord02270))
          else
            (if y < 272 then
              (if pos then highWord12271 else highWord02271)
            else
              (if pos then highWord12272 else highWord02272))))
      else
        (if y < 276 then
          (if y < 274 then
            (if pos then highWord12273 else highWord02273)
          else
            (if y < 275 then
              (if pos then highWord12274 else highWord02274)
            else
              (if pos then highWord12275 else highWord02275)))
        else
          (if y < 278 then
            (if y < 277 then
              (if pos then highWord12276 else highWord02276)
            else
              (if pos then highWord12277 else highWord02277))
          else
            (if y < 279 then
              (if pos then highWord12278 else highWord02278)
            else
              (if pos then highWord12279 else highWord02279))))))

end LegendreFloor.RedA.Cert
