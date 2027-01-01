import A5Cert10
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c2206 : p 1 4 → p 1 2 → p 2 7 → p 5 7 → p 3 5 → p 3 4 → False :=
  (h 1 2 7 5 3 4 (by decide)).1
theorem c2207 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 1 2 7 5 4 3 (by decide)).2
theorem c2208 : p 1 3 → p 1 2 → p 2 7 → p 5 7 → p 4 5 → p 3 4 → False :=
  (h 1 2 7 5 4 3 (by decide)).1
theorem c2209 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 3 2 4 5 7 (by decide)).2
theorem c2210 : p 1 7 → p 1 3 → p 2 3 → p 2 4 → p 4 5 → p 5 7 → False :=
  (h 1 3 2 4 5 7 (by decide)).1
theorem c2211 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 1 3 2 4 7 5 (by decide)).2
theorem c2212 : p 1 5 → p 1 3 → p 2 3 → p 2 4 → p 4 7 → p 5 7 → False :=
  (h 1 3 2 4 7 5 (by decide)).1
theorem c2213 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 3 2 5 4 7 (by decide)).2
theorem c2214 : p 1 7 → p 1 3 → p 2 3 → p 2 5 → p 4 5 → p 4 7 → False :=
  (h 1 3 2 5 4 7 (by decide)).1
theorem c2215 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 1 3 2 5 7 4 (by decide)).2
theorem c2216 : p 1 4 → p 1 3 → p 2 3 → p 2 5 → p 5 7 → p 4 7 → False :=
  (h 1 3 2 5 7 4 (by decide)).1
theorem c2217 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 1 3 2 7 4 5 (by decide)).2
theorem c2218 : p 1 5 → p 1 3 → p 2 3 → p 2 7 → p 4 7 → p 4 5 → False :=
  (h 1 3 2 7 4 5 (by decide)).1
theorem c2219 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 1 3 2 7 5 4 (by decide)).2
theorem c2220 : p 1 4 → p 1 3 → p 2 3 → p 2 7 → p 5 7 → p 4 5 → False :=
  (h 1 3 2 7 5 4 (by decide)).1
theorem c2221 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 3 4 2 5 7 (by decide)).2
theorem c2222 : p 1 7 → p 1 3 → p 3 4 → p 2 4 → p 2 5 → p 5 7 → False :=
  (h 1 3 4 2 5 7 (by decide)).1
theorem c2223 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 1 3 4 2 7 5 (by decide)).2
theorem c2224 : p 1 5 → p 1 3 → p 3 4 → p 2 4 → p 2 7 → p 5 7 → False :=
  (h 1 3 4 2 7 5 (by decide)).1
theorem c2225 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 3 4 5 2 7 (by decide)).2
theorem c2226 : p 1 7 → p 1 3 → p 3 4 → p 4 5 → p 2 5 → p 2 7 → False :=
  (h 1 3 4 5 2 7 (by decide)).1
theorem c2227 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 1 3 4 7 2 5 (by decide)).2
theorem c2228 : p 1 5 → p 1 3 → p 3 4 → p 4 7 → p 2 7 → p 2 5 → False :=
  (h 1 3 4 7 2 5 (by decide)).1
theorem c2229 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 3 5 2 4 7 (by decide)).2
theorem c2230 : p 1 7 → p 1 3 → p 3 5 → p 2 5 → p 2 4 → p 4 7 → False :=
  (h 1 3 5 2 4 7 (by decide)).1
theorem c2231 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 1 3 5 2 7 4 (by decide)).2
theorem c2232 : p 1 4 → p 1 3 → p 3 5 → p 2 5 → p 2 7 → p 4 7 → False :=
  (h 1 3 5 2 7 4 (by decide)).1
theorem c2233 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 3 5 4 2 7 (by decide)).2
theorem c2234 : p 1 7 → p 1 3 → p 3 5 → p 4 5 → p 2 4 → p 2 7 → False :=
  (h 1 3 5 4 2 7 (by decide)).1
theorem c2235 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 4 → False :=
  (h 1 3 5 7 2 4 (by decide)).2
theorem c2236 : p 1 4 → p 1 3 → p 3 5 → p 5 7 → p 2 7 → p 2 4 → False :=
  (h 1 3 5 7 2 4 (by decide)).1
theorem c2237 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 1 3 7 2 4 5 (by decide)).2
theorem c2238 : p 1 5 → p 1 3 → p 3 7 → p 2 7 → p 2 4 → p 4 5 → False :=
  (h 1 3 7 2 4 5 (by decide)).1
theorem c2239 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 1 3 7 2 5 4 (by decide)).2
theorem c2240 : p 1 4 → p 1 3 → p 3 7 → p 2 7 → p 2 5 → p 4 5 → False :=
  (h 1 3 7 2 5 4 (by decide)).1
theorem c2241 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 1 3 7 4 2 5 (by decide)).2
theorem c2242 : p 1 5 → p 1 3 → p 3 7 → p 4 7 → p 2 4 → p 2 5 → False :=
  (h 1 3 7 4 2 5 (by decide)).1
theorem c2243 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 1 3 7 5 2 4 (by decide)).2
theorem c2244 : p 1 4 → p 1 3 → p 3 7 → p 5 7 → p 2 5 → p 2 4 → False :=
  (h 1 3 7 5 2 4 (by decide)).1
theorem c2245 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 4 2 3 5 7 (by decide)).2
theorem c2246 : p 1 7 → p 1 4 → p 2 4 → p 2 3 → p 3 5 → p 5 7 → False :=
  (h 1 4 2 3 5 7 (by decide)).1
theorem c2247 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 1 4 2 3 7 5 (by decide)).2
theorem c2248 : p 1 5 → p 1 4 → p 2 4 → p 2 3 → p 3 7 → p 5 7 → False :=
  (h 1 4 2 3 7 5 (by decide)).1
theorem c2249 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 4 2 5 3 7 (by decide)).2
theorem c2250 : p 1 7 → p 1 4 → p 2 4 → p 2 5 → p 3 5 → p 3 7 → False :=
  (h 1 4 2 5 3 7 (by decide)).1
theorem c2251 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 1 4 2 7 3 5 (by decide)).2
theorem c2252 : p 1 5 → p 1 4 → p 2 4 → p 2 7 → p 3 7 → p 3 5 → False :=
  (h 1 4 2 7 3 5 (by decide)).1
theorem c2253 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 4 3 2 5 7 (by decide)).2
theorem c2254 : p 1 7 → p 1 4 → p 3 4 → p 2 3 → p 2 5 → p 5 7 → False :=
  (h 1 4 3 2 5 7 (by decide)).1
theorem c2255 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 1 4 3 2 7 5 (by decide)).2
theorem c2256 : p 1 5 → p 1 4 → p 3 4 → p 2 3 → p 2 7 → p 5 7 → False :=
  (h 1 4 3 2 7 5 (by decide)).1
theorem c2257 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 4 3 5 2 7 (by decide)).2
theorem c2258 : p 1 7 → p 1 4 → p 3 4 → p 3 5 → p 2 5 → p 2 7 → False :=
  (h 1 4 3 5 2 7 (by decide)).1
theorem c2259 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 1 4 3 7 2 5 (by decide)).2
theorem c2260 : p 1 5 → p 1 4 → p 3 4 → p 3 7 → p 2 7 → p 2 5 → False :=
  (h 1 4 3 7 2 5 (by decide)).1
theorem c2261 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 4 5 2 3 7 (by decide)).2
theorem c2262 : p 1 7 → p 1 4 → p 4 5 → p 2 5 → p 2 3 → p 3 7 → False :=
  (h 1 4 5 2 3 7 (by decide)).1
theorem c2263 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 4 5 3 2 7 (by decide)).2
theorem c2264 : p 1 7 → p 1 4 → p 4 5 → p 3 5 → p 2 3 → p 2 7 → False :=
  (h 1 4 5 3 2 7 (by decide)).1
theorem c2265 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 1 4 7 2 3 5 (by decide)).2
theorem c2266 : p 1 5 → p 1 4 → p 4 7 → p 2 7 → p 2 3 → p 3 5 → False :=
  (h 1 4 7 2 3 5 (by decide)).1
theorem c2267 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 1 4 7 3 2 5 (by decide)).2
theorem c2268 : p 1 5 → p 1 4 → p 4 7 → p 3 7 → p 2 3 → p 2 5 → False :=
  (h 1 4 7 3 2 5 (by decide)).1
theorem c2269 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 5 2 3 4 7 (by decide)).2
theorem c2270 : p 1 7 → p 1 5 → p 2 5 → p 2 3 → p 3 4 → p 4 7 → False :=
  (h 1 5 2 3 4 7 (by decide)).1
theorem c2271 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 5 2 4 3 7 (by decide)).2
theorem c2272 : p 1 7 → p 1 5 → p 2 5 → p 2 4 → p 3 4 → p 3 7 → False :=
  (h 1 5 2 4 3 7 (by decide)).1
theorem c2273 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 5 3 2 4 7 (by decide)).2
theorem c2274 : p 1 7 → p 1 5 → p 3 5 → p 2 3 → p 2 4 → p 4 7 → False :=
  (h 1 5 3 2 4 7 (by decide)).1
theorem c2275 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 5 3 4 2 7 (by decide)).2
theorem c2276 : p 1 7 → p 1 5 → p 3 5 → p 3 4 → p 2 4 → p 2 7 → False :=
  (h 1 5 3 4 2 7 (by decide)).1
theorem c2277 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 5 4 2 3 7 (by decide)).2
theorem c2278 : p 1 7 → p 1 5 → p 4 5 → p 2 4 → p 2 3 → p 3 7 → False :=
  (h 1 5 4 2 3 7 (by decide)).1
theorem c2279 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 5 4 3 2 7 (by decide)).2
theorem c2280 : p 1 7 → p 1 5 → p 4 5 → p 3 4 → p 2 3 → p 2 7 → False :=
  (h 1 5 4 3 2 7 (by decide)).1
theorem c2281 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 2 3 6 4 7 (by decide)).2
theorem c2282 : p 1 7 → p 1 2 → p 2 3 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 1 2 3 6 4 7 (by decide)).1
theorem c2283 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 2 3 7 4 6 (by decide)).2
theorem c2284 : p 1 6 → p 1 2 → p 2 3 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 1 2 3 7 4 6 (by decide)).1
theorem c2285 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 2 4 6 3 7 (by decide)).2
theorem c2286 : p 1 7 → p 1 2 → p 2 4 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 1 2 4 6 3 7 (by decide)).1
theorem c2287 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 2 4 7 3 6 (by decide)).2
theorem c2288 : p 1 6 → p 1 2 → p 2 4 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 1 2 4 7 3 6 (by decide)).1
theorem c2289 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 2 6 3 4 7 (by decide)).2
theorem c2290 : p 1 7 → p 1 2 → p 2 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 1 2 6 3 4 7 (by decide)).1
theorem c2291 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 1 2 6 3 7 4 (by decide)).2
theorem c2292 : p 1 4 → p 1 2 → p 2 6 → p 3 6 → p 3 7 → p 4 7 → False :=
  (h 1 2 6 3 7 4 (by decide)).1
theorem c2293 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 2 6 4 3 7 (by decide)).2
theorem c2294 : p 1 7 → p 1 2 → p 2 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 1 2 6 4 3 7 (by decide)).1
theorem c2295 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 1 2 6 4 7 3 (by decide)).2
theorem c2296 : p 1 3 → p 1 2 → p 2 6 → p 4 6 → p 4 7 → p 3 7 → False :=
  (h 1 2 6 4 7 3 (by decide)).1
theorem c2297 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 1 2 7 3 4 6 (by decide)).2
theorem c2298 : p 1 6 → p 1 2 → p 2 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 1 2 7 3 4 6 (by decide)).1
theorem c2299 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 1 2 7 3 6 4 (by decide)).2
theorem c2300 : p 1 4 → p 1 2 → p 2 7 → p 3 7 → p 3 6 → p 4 6 → False :=
  (h 1 2 7 3 6 4 (by decide)).1
theorem c2301 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 1 2 7 4 3 6 (by decide)).2
theorem c2302 : p 1 6 → p 1 2 → p 2 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 1 2 7 4 3 6 (by decide)).1
theorem c2303 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 1 2 7 4 6 3 (by decide)).2
theorem c2304 : p 1 3 → p 1 2 → p 2 7 → p 4 7 → p 4 6 → p 3 6 → False :=
  (h 1 2 7 4 6 3 (by decide)).1
theorem c2305 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 3 2 6 4 7 (by decide)).2
theorem c2306 : p 1 7 → p 1 3 → p 2 3 → p 2 6 → p 4 6 → p 4 7 → False :=
  (h 1 3 2 6 4 7 (by decide)).1
theorem c2307 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 3 2 7 4 6 (by decide)).2
theorem c2308 : p 1 6 → p 1 3 → p 2 3 → p 2 7 → p 4 7 → p 4 6 → False :=
  (h 1 3 2 7 4 6 (by decide)).1
theorem c2309 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 3 4 6 2 7 (by decide)).2
theorem c2310 : p 1 7 → p 1 3 → p 3 4 → p 4 6 → p 2 6 → p 2 7 → False :=
  (h 1 3 4 6 2 7 (by decide)).1
theorem c2311 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 3 4 7 2 6 (by decide)).2
theorem c2312 : p 1 6 → p 1 3 → p 3 4 → p 4 7 → p 2 7 → p 2 6 → False :=
  (h 1 3 4 7 2 6 (by decide)).1
theorem c2313 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 3 6 2 4 7 (by decide)).2
theorem c2314 : p 1 7 → p 1 3 → p 3 6 → p 2 6 → p 2 4 → p 4 7 → False :=
  (h 1 3 6 2 4 7 (by decide)).1
theorem c2315 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 4 7 → False :=
  (h 1 3 6 2 7 4 (by decide)).2
theorem c2316 : p 1 4 → p 1 3 → p 3 6 → p 2 6 → p 2 7 → p 4 7 → False :=
  (h 1 3 6 2 7 4 (by decide)).1
theorem c2317 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 3 6 4 2 7 (by decide)).2
theorem c2318 : p 1 7 → p 1 3 → p 3 6 → p 4 6 → p 2 4 → p 2 7 → False :=
  (h 1 3 6 4 2 7 (by decide)).1
theorem c2319 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 1 3 7 2 4 6 (by decide)).2
theorem c2320 : p 1 6 → p 1 3 → p 3 7 → p 2 7 → p 2 4 → p 4 6 → False :=
  (h 1 3 7 2 4 6 (by decide)).1
theorem c2321 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 1 3 7 2 6 4 (by decide)).2
theorem c2322 : p 1 4 → p 1 3 → p 3 7 → p 2 7 → p 2 6 → p 4 6 → False :=
  (h 1 3 7 2 6 4 (by decide)).1
theorem c2323 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 1 3 7 4 2 6 (by decide)).2
theorem c2324 : p 1 6 → p 1 3 → p 3 7 → p 4 7 → p 2 4 → p 2 6 → False :=
  (h 1 3 7 4 2 6 (by decide)).1
theorem c2325 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 4 2 6 3 7 (by decide)).2
theorem c2326 : p 1 7 → p 1 4 → p 2 4 → p 2 6 → p 3 6 → p 3 7 → False :=
  (h 1 4 2 6 3 7 (by decide)).1
theorem c2327 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 4 2 7 3 6 (by decide)).2
theorem c2328 : p 1 6 → p 1 4 → p 2 4 → p 2 7 → p 3 7 → p 3 6 → False :=
  (h 1 4 2 7 3 6 (by decide)).1
theorem c2329 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 4 3 6 2 7 (by decide)).2
theorem c2330 : p 1 7 → p 1 4 → p 3 4 → p 3 6 → p 2 6 → p 2 7 → False :=
  (h 1 4 3 6 2 7 (by decide)).1
theorem c2331 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 4 3 7 2 6 (by decide)).2
theorem c2332 : p 1 6 → p 1 4 → p 3 4 → p 3 7 → p 2 7 → p 2 6 → False :=
  (h 1 4 3 7 2 6 (by decide)).1
theorem c2333 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 4 6 2 3 7 (by decide)).2
theorem c2334 : p 1 7 → p 1 4 → p 4 6 → p 2 6 → p 2 3 → p 3 7 → False :=
  (h 1 4 6 2 3 7 (by decide)).1
theorem c2335 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 4 6 3 2 7 (by decide)).2
theorem c2336 : p 1 7 → p 1 4 → p 4 6 → p 3 6 → p 2 3 → p 2 7 → False :=
  (h 1 4 6 3 2 7 (by decide)).1
theorem c2337 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 1 4 7 2 3 6 (by decide)).2
theorem c2338 : p 1 6 → p 1 4 → p 4 7 → p 2 7 → p 2 3 → p 3 6 → False :=
  (h 1 4 7 2 3 6 (by decide)).1
theorem c2339 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 1 4 7 3 2 6 (by decide)).2
theorem c2340 : p 1 6 → p 1 4 → p 4 7 → p 3 7 → p 2 3 → p 2 6 → False :=
  (h 1 4 7 3 2 6 (by decide)).1
theorem c2341 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 6 2 3 4 7 (by decide)).2
theorem c2342 : p 1 7 → p 1 6 → p 2 6 → p 2 3 → p 3 4 → p 4 7 → False :=
  (h 1 6 2 3 4 7 (by decide)).1
theorem c2343 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 6 2 4 3 7 (by decide)).2
theorem c2344 : p 1 7 → p 1 6 → p 2 6 → p 2 4 → p 3 4 → p 3 7 → False :=
  (h 1 6 2 4 3 7 (by decide)).1
theorem c2345 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 6 3 2 4 7 (by decide)).2
theorem c2346 : p 1 7 → p 1 6 → p 3 6 → p 2 3 → p 2 4 → p 4 7 → False :=
  (h 1 6 3 2 4 7 (by decide)).1
theorem c2347 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 6 3 4 2 7 (by decide)).2
theorem c2348 : p 1 7 → p 1 6 → p 3 6 → p 3 4 → p 2 4 → p 2 7 → False :=
  (h 1 6 3 4 2 7 (by decide)).1
theorem c2349 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 6 4 2 3 7 (by decide)).2
theorem c2350 : p 1 7 → p 1 6 → p 4 6 → p 2 4 → p 2 3 → p 3 7 → False :=
  (h 1 6 4 2 3 7 (by decide)).1
theorem c2351 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 6 4 3 2 7 (by decide)).2
theorem c2352 : p 1 7 → p 1 6 → p 4 6 → p 3 4 → p 2 3 → p 2 7 → False :=
  (h 1 6 4 3 2 7 (by decide)).1
theorem c2353 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 2 3 6 5 7 (by decide)).2
theorem c2354 : p 1 7 → p 1 2 → p 2 3 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 1 2 3 6 5 7 (by decide)).1
theorem c2355 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 2 3 7 5 6 (by decide)).2
theorem c2356 : p 1 6 → p 1 2 → p 2 3 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 1 2 3 7 5 6 (by decide)).1
theorem c2357 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 2 5 6 3 7 (by decide)).2
theorem c2358 : p 1 7 → p 1 2 → p 2 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 1 2 5 6 3 7 (by decide)).1
theorem c2359 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 2 5 7 3 6 (by decide)).2
theorem c2360 : p 1 6 → p 1 2 → p 2 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 1 2 5 7 3 6 (by decide)).1
theorem c2361 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 2 6 3 5 7 (by decide)).2
theorem c2362 : p 1 7 → p 1 2 → p 2 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 1 2 6 3 5 7 (by decide)).1
theorem c2363 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 1 2 6 3 7 5 (by decide)).2
theorem c2364 : p 1 5 → p 1 2 → p 2 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 1 2 6 3 7 5 (by decide)).1
theorem c2365 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 2 6 5 3 7 (by decide)).2
theorem c2366 : p 1 7 → p 1 2 → p 2 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 1 2 6 5 3 7 (by decide)).1
theorem c2367 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 1 2 6 5 7 3 (by decide)).2
theorem c2368 : p 1 3 → p 1 2 → p 2 6 → p 5 6 → p 5 7 → p 3 7 → False :=
  (h 1 2 6 5 7 3 (by decide)).1
theorem c2369 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 1 2 7 3 5 6 (by decide)).2
theorem c2370 : p 1 6 → p 1 2 → p 2 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 1 2 7 3 5 6 (by decide)).1
theorem c2371 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 1 2 7 3 6 5 (by decide)).2
theorem c2372 : p 1 5 → p 1 2 → p 2 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 1 2 7 3 6 5 (by decide)).1
theorem c2373 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 1 2 7 5 3 6 (by decide)).2
theorem c2374 : p 1 6 → p 1 2 → p 2 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 1 2 7 5 3 6 (by decide)).1
theorem c2375 : ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 1 2 7 5 6 3 (by decide)).2
theorem c2376 : p 1 3 → p 1 2 → p 2 7 → p 5 7 → p 5 6 → p 3 6 → False :=
  (h 1 2 7 5 6 3 (by decide)).1
theorem c2377 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 3 2 6 5 7 (by decide)).2
theorem c2378 : p 1 7 → p 1 3 → p 2 3 → p 2 6 → p 5 6 → p 5 7 → False :=
  (h 1 3 2 6 5 7 (by decide)).1
theorem c2379 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 3 2 7 5 6 (by decide)).2
theorem c2380 : p 1 6 → p 1 3 → p 2 3 → p 2 7 → p 5 7 → p 5 6 → False :=
  (h 1 3 2 7 5 6 (by decide)).1
theorem c2381 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 3 5 6 2 7 (by decide)).2
theorem c2382 : p 1 7 → p 1 3 → p 3 5 → p 5 6 → p 2 6 → p 2 7 → False :=
  (h 1 3 5 6 2 7 (by decide)).1
theorem c2383 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 3 5 7 2 6 (by decide)).2
theorem c2384 : p 1 6 → p 1 3 → p 3 5 → p 5 7 → p 2 7 → p 2 6 → False :=
  (h 1 3 5 7 2 6 (by decide)).1
theorem c2385 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 3 6 2 5 7 (by decide)).2
theorem c2386 : p 1 7 → p 1 3 → p 3 6 → p 2 6 → p 2 5 → p 5 7 → False :=
  (h 1 3 6 2 5 7 (by decide)).1
theorem c2387 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 1 3 6 2 7 5 (by decide)).2
theorem c2388 : p 1 5 → p 1 3 → p 3 6 → p 2 6 → p 2 7 → p 5 7 → False :=
  (h 1 3 6 2 7 5 (by decide)).1
theorem c2389 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 3 6 5 2 7 (by decide)).2
theorem c2390 : p 1 7 → p 1 3 → p 3 6 → p 5 6 → p 2 5 → p 2 7 → False :=
  (h 1 3 6 5 2 7 (by decide)).1
theorem c2391 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 1 3 7 2 5 6 (by decide)).2
theorem c2392 : p 1 6 → p 1 3 → p 3 7 → p 2 7 → p 2 5 → p 5 6 → False :=
  (h 1 3 7 2 5 6 (by decide)).1
theorem c2393 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 1 3 7 2 6 5 (by decide)).2
theorem c2394 : p 1 5 → p 1 3 → p 3 7 → p 2 7 → p 2 6 → p 5 6 → False :=
  (h 1 3 7 2 6 5 (by decide)).1
theorem c2395 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 1 3 7 5 2 6 (by decide)).2
theorem c2396 : p 1 6 → p 1 3 → p 3 7 → p 5 7 → p 2 5 → p 2 6 → False :=
  (h 1 3 7 5 2 6 (by decide)).1
theorem c2397 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 5 2 6 3 7 (by decide)).2
theorem c2398 : p 1 7 → p 1 5 → p 2 5 → p 2 6 → p 3 6 → p 3 7 → False :=
  (h 1 5 2 6 3 7 (by decide)).1
theorem c2399 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 5 2 7 3 6 (by decide)).2
theorem c2400 : p 1 6 → p 1 5 → p 2 5 → p 2 7 → p 3 7 → p 3 6 → False :=
  (h 1 5 2 7 3 6 (by decide)).1
theorem c2401 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 5 3 6 2 7 (by decide)).2
theorem c2402 : p 1 7 → p 1 5 → p 3 5 → p 3 6 → p 2 6 → p 2 7 → False :=
  (h 1 5 3 6 2 7 (by decide)).1
theorem c2403 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 5 3 7 2 6 (by decide)).2
theorem c2404 : p 1 6 → p 1 5 → p 3 5 → p 3 7 → p 2 7 → p 2 6 → False :=
  (h 1 5 3 7 2 6 (by decide)).1
theorem c2405 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 5 6 2 3 7 (by decide)).2
end A5.SixCert
