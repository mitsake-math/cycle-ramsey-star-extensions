import A5Cert00
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c203 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 3 → False :=
  (h 0 2 6 4 1 3 (by decide)).2
theorem c204 : p 0 3 → p 0 2 → p 2 6 → p 4 6 → p 1 4 → p 1 3 → False :=
  (h 0 2 6 4 1 3 (by decide)).1
theorem c205 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 3 1 2 4 6 (by decide)).2
theorem c206 : p 0 6 → p 0 3 → p 1 3 → p 1 2 → p 2 4 → p 4 6 → False :=
  (h 0 3 1 2 4 6 (by decide)).1
theorem c207 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 3 1 2 6 4 (by decide)).2
theorem c208 : p 0 4 → p 0 3 → p 1 3 → p 1 2 → p 2 6 → p 4 6 → False :=
  (h 0 3 1 2 6 4 (by decide)).1
theorem c209 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 3 1 4 2 6 (by decide)).2
theorem c210 : p 0 6 → p 0 3 → p 1 3 → p 1 4 → p 2 4 → p 2 6 → False :=
  (h 0 3 1 4 2 6 (by decide)).1
theorem c211 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → False :=
  (h 0 3 1 6 2 4 (by decide)).2
theorem c212 : p 0 4 → p 0 3 → p 1 3 → p 1 6 → p 2 6 → p 2 4 → False :=
  (h 0 3 1 6 2 4 (by decide)).1
theorem c213 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 3 2 1 4 6 (by decide)).2
theorem c214 : p 0 6 → p 0 3 → p 2 3 → p 1 2 → p 1 4 → p 4 6 → False :=
  (h 0 3 2 1 4 6 (by decide)).1
theorem c215 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 3 2 1 6 4 (by decide)).2
theorem c216 : p 0 4 → p 0 3 → p 2 3 → p 1 2 → p 1 6 → p 4 6 → False :=
  (h 0 3 2 1 6 4 (by decide)).1
theorem c217 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 3 2 4 1 6 (by decide)).2
theorem c218 : p 0 6 → p 0 3 → p 2 3 → p 2 4 → p 1 4 → p 1 6 → False :=
  (h 0 3 2 4 1 6 (by decide)).1
theorem c219 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 4 → False :=
  (h 0 3 2 6 1 4 (by decide)).2
theorem c220 : p 0 4 → p 0 3 → p 2 3 → p 2 6 → p 1 6 → p 1 4 → False :=
  (h 0 3 2 6 1 4 (by decide)).1
theorem c221 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 3 4 1 2 6 (by decide)).2
theorem c222 : p 0 6 → p 0 3 → p 3 4 → p 1 4 → p 1 2 → p 2 6 → False :=
  (h 0 3 4 1 2 6 (by decide)).1
theorem c223 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 3 4 2 1 6 (by decide)).2
theorem c224 : p 0 6 → p 0 3 → p 3 4 → p 2 4 → p 1 2 → p 1 6 → False :=
  (h 0 3 4 2 1 6 (by decide)).1
theorem c225 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → False :=
  (h 0 3 6 1 2 4 (by decide)).2
theorem c226 : p 0 4 → p 0 3 → p 3 6 → p 1 6 → p 1 2 → p 2 4 → False :=
  (h 0 3 6 1 2 4 (by decide)).1
theorem c227 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 4 → False :=
  (h 0 3 6 2 1 4 (by decide)).2
theorem c228 : p 0 4 → p 0 3 → p 3 6 → p 2 6 → p 1 2 → p 1 4 → False :=
  (h 0 3 6 2 1 4 (by decide)).1
theorem c229 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 4 1 2 3 6 (by decide)).2
theorem c230 : p 0 6 → p 0 4 → p 1 4 → p 1 2 → p 2 3 → p 3 6 → False :=
  (h 0 4 1 2 3 6 (by decide)).1
theorem c231 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 4 1 3 2 6 (by decide)).2
theorem c232 : p 0 6 → p 0 4 → p 1 4 → p 1 3 → p 2 3 → p 2 6 → False :=
  (h 0 4 1 3 2 6 (by decide)).1
theorem c233 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 4 2 1 3 6 (by decide)).2
theorem c234 : p 0 6 → p 0 4 → p 2 4 → p 1 2 → p 1 3 → p 3 6 → False :=
  (h 0 4 2 1 3 6 (by decide)).1
theorem c235 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 4 2 3 1 6 (by decide)).2
theorem c236 : p 0 6 → p 0 4 → p 2 4 → p 2 3 → p 1 3 → p 1 6 → False :=
  (h 0 4 2 3 1 6 (by decide)).1
theorem c237 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 4 3 1 2 6 (by decide)).2
theorem c238 : p 0 6 → p 0 4 → p 3 4 → p 1 3 → p 1 2 → p 2 6 → False :=
  (h 0 4 3 1 2 6 (by decide)).1
theorem c239 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 4 3 2 1 6 (by decide)).2
theorem c240 : p 0 6 → p 0 4 → p 3 4 → p 2 3 → p 1 2 → p 1 6 → False :=
  (h 0 4 3 2 1 6 (by decide)).1
theorem c241 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 1 2 3 4 7 (by decide)).2
theorem c242 : p 0 7 → p 0 1 → p 1 2 → p 2 3 → p 3 4 → p 4 7 → False :=
  (h 0 1 2 3 4 7 (by decide)).1
theorem c243 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 1 2 3 7 4 (by decide)).2
theorem c244 : p 0 4 → p 0 1 → p 1 2 → p 2 3 → p 3 7 → p 4 7 → False :=
  (h 0 1 2 3 7 4 (by decide)).1
theorem c245 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 1 2 4 3 7 (by decide)).2
theorem c246 : p 0 7 → p 0 1 → p 1 2 → p 2 4 → p 3 4 → p 3 7 → False :=
  (h 0 1 2 4 3 7 (by decide)).1
theorem c247 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 1 2 4 7 3 (by decide)).2
theorem c248 : p 0 3 → p 0 1 → p 1 2 → p 2 4 → p 4 7 → p 3 7 → False :=
  (h 0 1 2 4 7 3 (by decide)).1
theorem c249 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 4 → False :=
  (h 0 1 2 7 3 4 (by decide)).2
theorem c250 : p 0 4 → p 0 1 → p 1 2 → p 2 7 → p 3 7 → p 3 4 → False :=
  (h 0 1 2 7 3 4 (by decide)).1
theorem c251 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 3 4 → False :=
  (h 0 1 2 7 4 3 (by decide)).2
theorem c252 : p 0 3 → p 0 1 → p 1 2 → p 2 7 → p 4 7 → p 3 4 → False :=
  (h 0 1 2 7 4 3 (by decide)).1
theorem c253 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 1 3 2 4 7 (by decide)).2
theorem c254 : p 0 7 → p 0 1 → p 1 3 → p 2 3 → p 2 4 → p 4 7 → False :=
  (h 0 1 3 2 4 7 (by decide)).1
theorem c255 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 1 3 2 7 4 (by decide)).2
theorem c256 : p 0 4 → p 0 1 → p 1 3 → p 2 3 → p 2 7 → p 4 7 → False :=
  (h 0 1 3 2 7 4 (by decide)).1
theorem c257 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 1 3 4 2 7 (by decide)).2
theorem c258 : p 0 7 → p 0 1 → p 1 3 → p 3 4 → p 2 4 → p 2 7 → False :=
  (h 0 1 3 4 2 7 (by decide)).1
theorem c259 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 2 7 → False :=
  (h 0 1 3 4 7 2 (by decide)).2
theorem c260 : p 0 2 → p 0 1 → p 1 3 → p 3 4 → p 4 7 → p 2 7 → False :=
  (h 0 1 3 4 7 2 (by decide)).1
theorem c261 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 4 → False :=
  (h 0 1 3 7 2 4 (by decide)).2
theorem c262 : p 0 4 → p 0 1 → p 1 3 → p 3 7 → p 2 7 → p 2 4 → False :=
  (h 0 1 3 7 2 4 (by decide)).1
theorem c263 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 2 4 → False :=
  (h 0 1 3 7 4 2 (by decide)).2
theorem c264 : p 0 2 → p 0 1 → p 1 3 → p 3 7 → p 4 7 → p 2 4 → False :=
  (h 0 1 3 7 4 2 (by decide)).1
theorem c265 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 1 4 2 3 7 (by decide)).2
theorem c266 : p 0 7 → p 0 1 → p 1 4 → p 2 4 → p 2 3 → p 3 7 → False :=
  (h 0 1 4 2 3 7 (by decide)).1
theorem c267 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 3 7 → False :=
  (h 0 1 4 2 7 3 (by decide)).2
theorem c268 : p 0 3 → p 0 1 → p 1 4 → p 2 4 → p 2 7 → p 3 7 → False :=
  (h 0 1 4 2 7 3 (by decide)).1
theorem c269 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 1 4 3 2 7 (by decide)).2
theorem c270 : p 0 7 → p 0 1 → p 1 4 → p 3 4 → p 2 3 → p 2 7 → False :=
  (h 0 1 4 3 2 7 (by decide)).1
theorem c271 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 2 7 → False :=
  (h 0 1 4 3 7 2 (by decide)).2
theorem c272 : p 0 2 → p 0 1 → p 1 4 → p 3 4 → p 3 7 → p 2 7 → False :=
  (h 0 1 4 3 7 2 (by decide)).1
theorem c273 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 3 → False :=
  (h 0 1 4 7 2 3 (by decide)).2
theorem c274 : p 0 3 → p 0 1 → p 1 4 → p 4 7 → p 2 7 → p 2 3 → False :=
  (h 0 1 4 7 2 3 (by decide)).1
theorem c275 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 2 3 → False :=
  (h 0 1 4 7 3 2 (by decide)).2
theorem c276 : p 0 2 → p 0 1 → p 1 4 → p 4 7 → p 3 7 → p 2 3 → False :=
  (h 0 1 4 7 3 2 (by decide)).1
theorem c277 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 4 → False :=
  (h 0 1 7 2 3 4 (by decide)).2
theorem c278 : p 0 4 → p 0 1 → p 1 7 → p 2 7 → p 2 3 → p 3 4 → False :=
  (h 0 1 7 2 3 4 (by decide)).1
theorem c279 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 3 4 → False :=
  (h 0 1 7 2 4 3 (by decide)).2
theorem c280 : p 0 3 → p 0 1 → p 1 7 → p 2 7 → p 2 4 → p 3 4 → False :=
  (h 0 1 7 2 4 3 (by decide)).1
theorem c281 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 4 → False :=
  (h 0 1 7 3 2 4 (by decide)).2
theorem c282 : p 0 4 → p 0 1 → p 1 7 → p 3 7 → p 2 3 → p 2 4 → False :=
  (h 0 1 7 3 2 4 (by decide)).1
theorem c283 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 2 4 → False :=
  (h 0 1 7 3 4 2 (by decide)).2
theorem c284 : p 0 2 → p 0 1 → p 1 7 → p 3 7 → p 3 4 → p 2 4 → False :=
  (h 0 1 7 3 4 2 (by decide)).1
theorem c285 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 3 → False :=
  (h 0 1 7 4 2 3 (by decide)).2
theorem c286 : p 0 3 → p 0 1 → p 1 7 → p 4 7 → p 2 4 → p 2 3 → False :=
  (h 0 1 7 4 2 3 (by decide)).1
theorem c287 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 2 3 → False :=
  (h 0 1 7 4 3 2 (by decide)).2
theorem c288 : p 0 2 → p 0 1 → p 1 7 → p 4 7 → p 3 4 → p 2 3 → False :=
  (h 0 1 7 4 3 2 (by decide)).1
theorem c289 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 2 1 3 4 7 (by decide)).2
theorem c290 : p 0 7 → p 0 2 → p 1 2 → p 1 3 → p 3 4 → p 4 7 → False :=
  (h 0 2 1 3 4 7 (by decide)).1
theorem c291 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 2 1 3 7 4 (by decide)).2
theorem c292 : p 0 4 → p 0 2 → p 1 2 → p 1 3 → p 3 7 → p 4 7 → False :=
  (h 0 2 1 3 7 4 (by decide)).1
theorem c293 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 2 1 4 3 7 (by decide)).2
theorem c294 : p 0 7 → p 0 2 → p 1 2 → p 1 4 → p 3 4 → p 3 7 → False :=
  (h 0 2 1 4 3 7 (by decide)).1
theorem c295 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 2 1 4 7 3 (by decide)).2
theorem c296 : p 0 3 → p 0 2 → p 1 2 → p 1 4 → p 4 7 → p 3 7 → False :=
  (h 0 2 1 4 7 3 (by decide)).1
theorem c297 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 4 → False :=
  (h 0 2 1 7 3 4 (by decide)).2
theorem c298 : p 0 4 → p 0 2 → p 1 2 → p 1 7 → p 3 7 → p 3 4 → False :=
  (h 0 2 1 7 3 4 (by decide)).1
theorem c299 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 3 4 → False :=
  (h 0 2 1 7 4 3 (by decide)).2
theorem c300 : p 0 3 → p 0 2 → p 1 2 → p 1 7 → p 4 7 → p 3 4 → False :=
  (h 0 2 1 7 4 3 (by decide)).1
theorem c301 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 2 3 1 4 7 (by decide)).2
theorem c302 : p 0 7 → p 0 2 → p 2 3 → p 1 3 → p 1 4 → p 4 7 → False :=
  (h 0 2 3 1 4 7 (by decide)).1
theorem c303 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 2 3 1 7 4 (by decide)).2
theorem c304 : p 0 4 → p 0 2 → p 2 3 → p 1 3 → p 1 7 → p 4 7 → False :=
  (h 0 2 3 1 7 4 (by decide)).1
theorem c305 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 2 3 4 1 7 (by decide)).2
theorem c306 : p 0 7 → p 0 2 → p 2 3 → p 3 4 → p 1 4 → p 1 7 → False :=
  (h 0 2 3 4 1 7 (by decide)).1
theorem c307 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 4 → False :=
  (h 0 2 3 7 1 4 (by decide)).2
theorem c308 : p 0 4 → p 0 2 → p 2 3 → p 3 7 → p 1 7 → p 1 4 → False :=
  (h 0 2 3 7 1 4 (by decide)).1
theorem c309 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 2 4 1 3 7 (by decide)).2
theorem c310 : p 0 7 → p 0 2 → p 2 4 → p 1 4 → p 1 3 → p 3 7 → False :=
  (h 0 2 4 1 3 7 (by decide)).1
theorem c311 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 3 7 → False :=
  (h 0 2 4 1 7 3 (by decide)).2
theorem c312 : p 0 3 → p 0 2 → p 2 4 → p 1 4 → p 1 7 → p 3 7 → False :=
  (h 0 2 4 1 7 3 (by decide)).1
theorem c313 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 2 4 3 1 7 (by decide)).2
theorem c314 : p 0 7 → p 0 2 → p 2 4 → p 3 4 → p 1 3 → p 1 7 → False :=
  (h 0 2 4 3 1 7 (by decide)).1
theorem c315 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 3 → False :=
  (h 0 2 4 7 1 3 (by decide)).2
theorem c316 : p 0 3 → p 0 2 → p 2 4 → p 4 7 → p 1 7 → p 1 3 → False :=
  (h 0 2 4 7 1 3 (by decide)).1
theorem c317 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 4 → False :=
  (h 0 2 7 1 3 4 (by decide)).2
theorem c318 : p 0 4 → p 0 2 → p 2 7 → p 1 7 → p 1 3 → p 3 4 → False :=
  (h 0 2 7 1 3 4 (by decide)).1
theorem c319 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 3 4 → False :=
  (h 0 2 7 1 4 3 (by decide)).2
theorem c320 : p 0 3 → p 0 2 → p 2 7 → p 1 7 → p 1 4 → p 3 4 → False :=
  (h 0 2 7 1 4 3 (by decide)).1
theorem c321 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 4 → False :=
  (h 0 2 7 3 1 4 (by decide)).2
theorem c322 : p 0 4 → p 0 2 → p 2 7 → p 3 7 → p 1 3 → p 1 4 → False :=
  (h 0 2 7 3 1 4 (by decide)).1
theorem c323 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 3 → False :=
  (h 0 2 7 4 1 3 (by decide)).2
theorem c324 : p 0 3 → p 0 2 → p 2 7 → p 4 7 → p 1 4 → p 1 3 → False :=
  (h 0 2 7 4 1 3 (by decide)).1
theorem c325 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 0 3 1 2 4 7 (by decide)).2
theorem c326 : p 0 7 → p 0 3 → p 1 3 → p 1 2 → p 2 4 → p 4 7 → False :=
  (h 0 3 1 2 4 7 (by decide)).1
theorem c327 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 0 3 1 2 7 4 (by decide)).2
theorem c328 : p 0 4 → p 0 3 → p 1 3 → p 1 2 → p 2 7 → p 4 7 → False :=
  (h 0 3 1 2 7 4 (by decide)).1
theorem c329 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 0 3 1 4 2 7 (by decide)).2
theorem c330 : p 0 7 → p 0 3 → p 1 3 → p 1 4 → p 2 4 → p 2 7 → False :=
  (h 0 3 1 4 2 7 (by decide)).1
theorem c331 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 4 → False :=
  (h 0 3 1 7 2 4 (by decide)).2
theorem c332 : p 0 4 → p 0 3 → p 1 3 → p 1 7 → p 2 7 → p 2 4 → False :=
  (h 0 3 1 7 2 4 (by decide)).1
theorem c333 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 3 2 1 4 7 (by decide)).2
theorem c334 : p 0 7 → p 0 3 → p 2 3 → p 1 2 → p 1 4 → p 4 7 → False :=
  (h 0 3 2 1 4 7 (by decide)).1
theorem c335 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 3 2 1 7 4 (by decide)).2
theorem c336 : p 0 4 → p 0 3 → p 2 3 → p 1 2 → p 1 7 → p 4 7 → False :=
  (h 0 3 2 1 7 4 (by decide)).1
theorem c337 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 3 2 4 1 7 (by decide)).2
theorem c338 : p 0 7 → p 0 3 → p 2 3 → p 2 4 → p 1 4 → p 1 7 → False :=
  (h 0 3 2 4 1 7 (by decide)).1
theorem c339 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 4 → False :=
  (h 0 3 2 7 1 4 (by decide)).2
theorem c340 : p 0 4 → p 0 3 → p 2 3 → p 2 7 → p 1 7 → p 1 4 → False :=
  (h 0 3 2 7 1 4 (by decide)).1
theorem c341 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 3 4 1 2 7 (by decide)).2
theorem c342 : p 0 7 → p 0 3 → p 3 4 → p 1 4 → p 1 2 → p 2 7 → False :=
  (h 0 3 4 1 2 7 (by decide)).1
theorem c343 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 3 4 2 1 7 (by decide)).2
theorem c344 : p 0 7 → p 0 3 → p 3 4 → p 2 4 → p 1 2 → p 1 7 → False :=
  (h 0 3 4 2 1 7 (by decide)).1
theorem c345 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 4 → False :=
  (h 0 3 7 1 2 4 (by decide)).2
theorem c346 : p 0 4 → p 0 3 → p 3 7 → p 1 7 → p 1 2 → p 2 4 → False :=
  (h 0 3 7 1 2 4 (by decide)).1
theorem c347 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 4 → False :=
  (h 0 3 7 2 1 4 (by decide)).2
theorem c348 : p 0 4 → p 0 3 → p 3 7 → p 2 7 → p 1 2 → p 1 4 → False :=
  (h 0 3 7 2 1 4 (by decide)).1
theorem c349 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 4 1 2 3 7 (by decide)).2
theorem c350 : p 0 7 → p 0 4 → p 1 4 → p 1 2 → p 2 3 → p 3 7 → False :=
  (h 0 4 1 2 3 7 (by decide)).1
theorem c351 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 4 1 3 2 7 (by decide)).2
theorem c352 : p 0 7 → p 0 4 → p 1 4 → p 1 3 → p 2 3 → p 2 7 → False :=
  (h 0 4 1 3 2 7 (by decide)).1
theorem c353 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 4 2 1 3 7 (by decide)).2
theorem c354 : p 0 7 → p 0 4 → p 2 4 → p 1 2 → p 1 3 → p 3 7 → False :=
  (h 0 4 2 1 3 7 (by decide)).1
theorem c355 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 4 2 3 1 7 (by decide)).2
theorem c356 : p 0 7 → p 0 4 → p 2 4 → p 2 3 → p 1 3 → p 1 7 → False :=
  (h 0 4 2 3 1 7 (by decide)).1
theorem c357 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 4 3 1 2 7 (by decide)).2
theorem c358 : p 0 7 → p 0 4 → p 3 4 → p 1 3 → p 1 2 → p 2 7 → False :=
  (h 0 4 3 1 2 7 (by decide)).1
theorem c359 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 4 3 2 1 7 (by decide)).2
theorem c360 : p 0 7 → p 0 4 → p 3 4 → p 2 3 → p 1 2 → p 1 7 → False :=
  (h 0 4 3 2 1 7 (by decide)).1
theorem c361 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 1 2 3 5 6 (by decide)).2
theorem c363 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 1 2 3 6 5 (by decide)).2
theorem c364 : p 0 5 → p 0 1 → p 1 2 → p 2 3 → p 3 6 → p 5 6 → False :=
  (h 0 1 2 3 6 5 (by decide)).1
theorem c365 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 1 2 5 3 6 (by decide)).2
theorem c366 : p 0 6 → p 0 1 → p 1 2 → p 2 5 → p 3 5 → p 3 6 → False :=
  (h 0 1 2 5 3 6 (by decide)).1
theorem c367 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 1 2 5 6 3 (by decide)).2
theorem c368 : p 0 3 → p 0 1 → p 1 2 → p 2 5 → p 5 6 → p 3 6 → False :=
  (h 0 1 2 5 6 3 (by decide)).1
theorem c369 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 1 2 6 3 5 (by decide)).2
theorem c370 : p 0 5 → p 0 1 → p 1 2 → p 2 6 → p 3 6 → p 3 5 → False :=
  (h 0 1 2 6 3 5 (by decide)).1
theorem c371 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → False :=
  (h 0 1 2 6 5 3 (by decide)).2
theorem c372 : p 0 3 → p 0 1 → p 1 2 → p 2 6 → p 5 6 → p 3 5 → False :=
  (h 0 1 2 6 5 3 (by decide)).1
theorem c373 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 1 3 2 5 6 (by decide)).2
theorem c374 : p 0 6 → p 0 1 → p 1 3 → p 2 3 → p 2 5 → p 5 6 → False :=
  (h 0 1 3 2 5 6 (by decide)).1
theorem c375 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 1 3 2 6 5 (by decide)).2
theorem c376 : p 0 5 → p 0 1 → p 1 3 → p 2 3 → p 2 6 → p 5 6 → False :=
  (h 0 1 3 2 6 5 (by decide)).1
theorem c377 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 1 3 5 2 6 (by decide)).2
theorem c378 : p 0 6 → p 0 1 → p 1 3 → p 3 5 → p 2 5 → p 2 6 → False :=
  (h 0 1 3 5 2 6 (by decide)).1
theorem c379 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 2 6 → False :=
  (h 0 1 3 5 6 2 (by decide)).2
theorem c380 : p 0 2 → p 0 1 → p 1 3 → p 3 5 → p 5 6 → p 2 6 → False :=
  (h 0 1 3 5 6 2 (by decide)).1
theorem c381 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 1 3 6 2 5 (by decide)).2
theorem c382 : p 0 5 → p 0 1 → p 1 3 → p 3 6 → p 2 6 → p 2 5 → False :=
  (h 0 1 3 6 2 5 (by decide)).1
theorem c383 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 2 5 → False :=
  (h 0 1 3 6 5 2 (by decide)).2
theorem c384 : p 0 2 → p 0 1 → p 1 3 → p 3 6 → p 5 6 → p 2 5 → False :=
  (h 0 1 3 6 5 2 (by decide)).1
theorem c385 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 0 1 5 2 3 6 (by decide)).2
theorem c386 : p 0 6 → p 0 1 → p 1 5 → p 2 5 → p 2 3 → p 3 6 → False :=
  (h 0 1 5 2 3 6 (by decide)).1
theorem c387 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 3 6 → False :=
  (h 0 1 5 2 6 3 (by decide)).2
theorem c388 : p 0 3 → p 0 1 → p 1 5 → p 2 5 → p 2 6 → p 3 6 → False :=
  (h 0 1 5 2 6 3 (by decide)).1
theorem c389 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 1 5 3 2 6 (by decide)).2
theorem c390 : p 0 6 → p 0 1 → p 1 5 → p 3 5 → p 2 3 → p 2 6 → False :=
  (h 0 1 5 3 2 6 (by decide)).1
theorem c391 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 2 6 → False :=
  (h 0 1 5 3 6 2 (by decide)).2
theorem c392 : p 0 2 → p 0 1 → p 1 5 → p 3 5 → p 3 6 → p 2 6 → False :=
  (h 0 1 5 3 6 2 (by decide)).1
theorem c393 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 3 → False :=
  (h 0 1 5 6 2 3 (by decide)).2
theorem c394 : p 0 3 → p 0 1 → p 1 5 → p 5 6 → p 2 6 → p 2 3 → False :=
  (h 0 1 5 6 2 3 (by decide)).1
theorem c395 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 2 3 → False :=
  (h 0 1 5 6 3 2 (by decide)).2
theorem c396 : p 0 2 → p 0 1 → p 1 5 → p 5 6 → p 3 6 → p 2 3 → False :=
  (h 0 1 5 6 3 2 (by decide)).1
theorem c397 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 1 6 2 3 5 (by decide)).2
theorem c398 : p 0 5 → p 0 1 → p 1 6 → p 2 6 → p 2 3 → p 3 5 → False :=
  (h 0 1 6 2 3 5 (by decide)).1
theorem c399 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 3 5 → False :=
  (h 0 1 6 2 5 3 (by decide)).2
theorem c400 : p 0 3 → p 0 1 → p 1 6 → p 2 6 → p 2 5 → p 3 5 → False :=
  (h 0 1 6 2 5 3 (by decide)).1
theorem c401 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 1 6 3 2 5 (by decide)).2
theorem c402 : p 0 5 → p 0 1 → p 1 6 → p 3 6 → p 2 3 → p 2 5 → False :=
  (h 0 1 6 3 2 5 (by decide)).1
theorem c403 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 2 5 → False :=
  (h 0 1 6 3 5 2 (by decide)).2
end A5.SixCert
