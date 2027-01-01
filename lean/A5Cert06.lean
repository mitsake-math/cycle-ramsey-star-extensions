import A5Cert05
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1206 : p 0 7 → p 0 1 → p 1 5 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 0 1 5 4 3 7 (by decide)).1
theorem c1207 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 1 5 4 7 3 (by decide)).2
theorem c1208 : p 0 3 → p 0 1 → p 1 5 → p 4 5 → p 4 7 → p 3 7 → False :=
  (h 0 1 5 4 7 3 (by decide)).1
theorem c1209 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → False :=
  (h 0 1 5 7 3 4 (by decide)).2
theorem c1210 : p 0 4 → p 0 1 → p 1 5 → p 5 7 → p 3 7 → p 3 4 → False :=
  (h 0 1 5 7 3 4 (by decide)).1
theorem c1211 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → False :=
  (h 0 1 5 7 4 3 (by decide)).2
theorem c1212 : p 0 3 → p 0 1 → p 1 5 → p 5 7 → p 4 7 → p 3 4 → False :=
  (h 0 1 5 7 4 3 (by decide)).1
theorem c1213 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 1 7 3 4 5 (by decide)).2
theorem c1214 : p 0 5 → p 0 1 → p 1 7 → p 3 7 → p 3 4 → p 4 5 → False :=
  (h 0 1 7 3 4 5 (by decide)).1
theorem c1215 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 1 7 3 5 4 (by decide)).2
theorem c1216 : p 0 4 → p 0 1 → p 1 7 → p 3 7 → p 3 5 → p 4 5 → False :=
  (h 0 1 7 3 5 4 (by decide)).1
theorem c1217 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 1 7 4 3 5 (by decide)).2
theorem c1218 : p 0 5 → p 0 1 → p 1 7 → p 4 7 → p 3 4 → p 3 5 → False :=
  (h 0 1 7 4 3 5 (by decide)).1
theorem c1219 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 1 7 4 5 3 (by decide)).2
theorem c1220 : p 0 3 → p 0 1 → p 1 7 → p 4 7 → p 4 5 → p 3 5 → False :=
  (h 0 1 7 4 5 3 (by decide)).1
theorem c1221 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 1 7 5 3 4 (by decide)).2
theorem c1222 : p 0 4 → p 0 1 → p 1 7 → p 5 7 → p 3 5 → p 3 4 → False :=
  (h 0 1 7 5 3 4 (by decide)).1
theorem c1223 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 1 7 5 4 3 (by decide)).2
theorem c1224 : p 0 3 → p 0 1 → p 1 7 → p 5 7 → p 4 5 → p 3 4 → False :=
  (h 0 1 7 5 4 3 (by decide)).1
theorem c1225 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 3 1 4 5 7 (by decide)).2
theorem c1226 : p 0 7 → p 0 3 → p 1 3 → p 1 4 → p 4 5 → p 5 7 → False :=
  (h 0 3 1 4 5 7 (by decide)).1
theorem c1227 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 3 1 4 7 5 (by decide)).2
theorem c1228 : p 0 5 → p 0 3 → p 1 3 → p 1 4 → p 4 7 → p 5 7 → False :=
  (h 0 3 1 4 7 5 (by decide)).1
theorem c1229 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 3 1 5 4 7 (by decide)).2
theorem c1230 : p 0 7 → p 0 3 → p 1 3 → p 1 5 → p 4 5 → p 4 7 → False :=
  (h 0 3 1 5 4 7 (by decide)).1
theorem c1231 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 3 1 5 7 4 (by decide)).2
theorem c1232 : p 0 4 → p 0 3 → p 1 3 → p 1 5 → p 5 7 → p 4 7 → False :=
  (h 0 3 1 5 7 4 (by decide)).1
theorem c1233 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 5 → False :=
  (h 0 3 1 7 4 5 (by decide)).2
theorem c1234 : p 0 5 → p 0 3 → p 1 3 → p 1 7 → p 4 7 → p 4 5 → False :=
  (h 0 3 1 7 4 5 (by decide)).1
theorem c1235 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 4 5 → False :=
  (h 0 3 1 7 5 4 (by decide)).2
theorem c1236 : p 0 4 → p 0 3 → p 1 3 → p 1 7 → p 5 7 → p 4 5 → False :=
  (h 0 3 1 7 5 4 (by decide)).1
theorem c1237 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 3 4 1 5 7 (by decide)).2
theorem c1238 : p 0 7 → p 0 3 → p 3 4 → p 1 4 → p 1 5 → p 5 7 → False :=
  (h 0 3 4 1 5 7 (by decide)).1
theorem c1239 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 3 4 1 7 5 (by decide)).2
theorem c1240 : p 0 5 → p 0 3 → p 3 4 → p 1 4 → p 1 7 → p 5 7 → False :=
  (h 0 3 4 1 7 5 (by decide)).1
theorem c1241 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 3 4 5 1 7 (by decide)).2
theorem c1242 : p 0 7 → p 0 3 → p 3 4 → p 4 5 → p 1 5 → p 1 7 → False :=
  (h 0 3 4 5 1 7 (by decide)).1
theorem c1243 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 3 4 7 1 5 (by decide)).2
theorem c1244 : p 0 5 → p 0 3 → p 3 4 → p 4 7 → p 1 7 → p 1 5 → False :=
  (h 0 3 4 7 1 5 (by decide)).1
theorem c1245 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 3 5 1 4 7 (by decide)).2
theorem c1246 : p 0 7 → p 0 3 → p 3 5 → p 1 5 → p 1 4 → p 4 7 → False :=
  (h 0 3 5 1 4 7 (by decide)).1
theorem c1247 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 3 5 1 7 4 (by decide)).2
theorem c1248 : p 0 4 → p 0 3 → p 3 5 → p 1 5 → p 1 7 → p 4 7 → False :=
  (h 0 3 5 1 7 4 (by decide)).1
theorem c1249 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 3 5 4 1 7 (by decide)).2
theorem c1250 : p 0 7 → p 0 3 → p 3 5 → p 4 5 → p 1 4 → p 1 7 → False :=
  (h 0 3 5 4 1 7 (by decide)).1
theorem c1251 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 4 → False :=
  (h 0 3 5 7 1 4 (by decide)).2
theorem c1252 : p 0 4 → p 0 3 → p 3 5 → p 5 7 → p 1 7 → p 1 4 → False :=
  (h 0 3 5 7 1 4 (by decide)).1
theorem c1253 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → False :=
  (h 0 3 7 1 4 5 (by decide)).2
theorem c1254 : p 0 5 → p 0 3 → p 3 7 → p 1 7 → p 1 4 → p 4 5 → False :=
  (h 0 3 7 1 4 5 (by decide)).1
theorem c1255 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → False :=
  (h 0 3 7 1 5 4 (by decide)).2
theorem c1256 : p 0 4 → p 0 3 → p 3 7 → p 1 7 → p 1 5 → p 4 5 → False :=
  (h 0 3 7 1 5 4 (by decide)).1
theorem c1257 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 5 → False :=
  (h 0 3 7 4 1 5 (by decide)).2
theorem c1258 : p 0 5 → p 0 3 → p 3 7 → p 4 7 → p 1 4 → p 1 5 → False :=
  (h 0 3 7 4 1 5 (by decide)).1
theorem c1259 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 4 → False :=
  (h 0 3 7 5 1 4 (by decide)).2
theorem c1260 : p 0 4 → p 0 3 → p 3 7 → p 5 7 → p 1 5 → p 1 4 → False :=
  (h 0 3 7 5 1 4 (by decide)).1
theorem c1261 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 4 1 3 5 7 (by decide)).2
theorem c1262 : p 0 7 → p 0 4 → p 1 4 → p 1 3 → p 3 5 → p 5 7 → False :=
  (h 0 4 1 3 5 7 (by decide)).1
theorem c1263 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 4 1 3 7 5 (by decide)).2
theorem c1264 : p 0 5 → p 0 4 → p 1 4 → p 1 3 → p 3 7 → p 5 7 → False :=
  (h 0 4 1 3 7 5 (by decide)).1
theorem c1265 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 4 1 5 3 7 (by decide)).2
theorem c1266 : p 0 7 → p 0 4 → p 1 4 → p 1 5 → p 3 5 → p 3 7 → False :=
  (h 0 4 1 5 3 7 (by decide)).1
theorem c1267 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 4 1 7 3 5 (by decide)).2
theorem c1268 : p 0 5 → p 0 4 → p 1 4 → p 1 7 → p 3 7 → p 3 5 → False :=
  (h 0 4 1 7 3 5 (by decide)).1
theorem c1269 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 4 3 1 5 7 (by decide)).2
theorem c1270 : p 0 7 → p 0 4 → p 3 4 → p 1 3 → p 1 5 → p 5 7 → False :=
  (h 0 4 3 1 5 7 (by decide)).1
theorem c1271 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 4 3 1 7 5 (by decide)).2
theorem c1272 : p 0 5 → p 0 4 → p 3 4 → p 1 3 → p 1 7 → p 5 7 → False :=
  (h 0 4 3 1 7 5 (by decide)).1
theorem c1273 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 4 3 5 1 7 (by decide)).2
theorem c1274 : p 0 7 → p 0 4 → p 3 4 → p 3 5 → p 1 5 → p 1 7 → False :=
  (h 0 4 3 5 1 7 (by decide)).1
theorem c1275 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 4 3 7 1 5 (by decide)).2
theorem c1276 : p 0 5 → p 0 4 → p 3 4 → p 3 7 → p 1 7 → p 1 5 → False :=
  (h 0 4 3 7 1 5 (by decide)).1
theorem c1277 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 4 5 1 3 7 (by decide)).2
theorem c1278 : p 0 7 → p 0 4 → p 4 5 → p 1 5 → p 1 3 → p 3 7 → False :=
  (h 0 4 5 1 3 7 (by decide)).1
theorem c1279 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 4 5 3 1 7 (by decide)).2
theorem c1280 : p 0 7 → p 0 4 → p 4 5 → p 3 5 → p 1 3 → p 1 7 → False :=
  (h 0 4 5 3 1 7 (by decide)).1
theorem c1281 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 4 7 1 3 5 (by decide)).2
theorem c1282 : p 0 5 → p 0 4 → p 4 7 → p 1 7 → p 1 3 → p 3 5 → False :=
  (h 0 4 7 1 3 5 (by decide)).1
theorem c1283 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 4 7 3 1 5 (by decide)).2
theorem c1284 : p 0 5 → p 0 4 → p 4 7 → p 3 7 → p 1 3 → p 1 5 → False :=
  (h 0 4 7 3 1 5 (by decide)).1
theorem c1285 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 5 1 3 4 7 (by decide)).2
theorem c1286 : p 0 7 → p 0 5 → p 1 5 → p 1 3 → p 3 4 → p 4 7 → False :=
  (h 0 5 1 3 4 7 (by decide)).1
theorem c1287 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 5 1 4 3 7 (by decide)).2
theorem c1288 : p 0 7 → p 0 5 → p 1 5 → p 1 4 → p 3 4 → p 3 7 → False :=
  (h 0 5 1 4 3 7 (by decide)).1
theorem c1289 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 5 3 1 4 7 (by decide)).2
theorem c1290 : p 0 7 → p 0 5 → p 3 5 → p 1 3 → p 1 4 → p 4 7 → False :=
  (h 0 5 3 1 4 7 (by decide)).1
theorem c1291 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 5 3 4 1 7 (by decide)).2
theorem c1292 : p 0 7 → p 0 5 → p 3 5 → p 3 4 → p 1 4 → p 1 7 → False :=
  (h 0 5 3 4 1 7 (by decide)).1
theorem c1293 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 5 4 1 3 7 (by decide)).2
theorem c1294 : p 0 7 → p 0 5 → p 4 5 → p 1 4 → p 1 3 → p 3 7 → False :=
  (h 0 5 4 1 3 7 (by decide)).1
theorem c1295 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 5 4 3 1 7 (by decide)).2
theorem c1296 : p 0 7 → p 0 5 → p 4 5 → p 3 4 → p 1 3 → p 1 7 → False :=
  (h 0 5 4 3 1 7 (by decide)).1
theorem c1297 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 1 3 6 4 7 (by decide)).2
theorem c1298 : p 0 7 → p 0 1 → p 1 3 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 0 1 3 6 4 7 (by decide)).1
theorem c1299 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 1 3 7 4 6 (by decide)).2
theorem c1300 : p 0 6 → p 0 1 → p 1 3 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 0 1 3 7 4 6 (by decide)).1
theorem c1301 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 1 4 6 3 7 (by decide)).2
theorem c1302 : p 0 7 → p 0 1 → p 1 4 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 0 1 4 6 3 7 (by decide)).1
theorem c1303 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 1 4 7 3 6 (by decide)).2
theorem c1304 : p 0 6 → p 0 1 → p 1 4 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 0 1 4 7 3 6 (by decide)).1
theorem c1305 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 1 6 3 4 7 (by decide)).2
theorem c1306 : p 0 7 → p 0 1 → p 1 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 0 1 6 3 4 7 (by decide)).1
theorem c1307 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 4 7 → False :=
  (h 0 1 6 3 7 4 (by decide)).2
theorem c1308 : p 0 4 → p 0 1 → p 1 6 → p 3 6 → p 3 7 → p 4 7 → False :=
  (h 0 1 6 3 7 4 (by decide)).1
theorem c1309 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 1 6 4 3 7 (by decide)).2
theorem c1310 : p 0 7 → p 0 1 → p 1 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 0 1 6 4 3 7 (by decide)).1
theorem c1311 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 3 7 → False :=
  (h 0 1 6 4 7 3 (by decide)).2
theorem c1312 : p 0 3 → p 0 1 → p 1 6 → p 4 6 → p 4 7 → p 3 7 → False :=
  (h 0 1 6 4 7 3 (by decide)).1
theorem c1313 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 1 7 3 4 6 (by decide)).2
theorem c1314 : p 0 6 → p 0 1 → p 1 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 0 1 7 3 4 6 (by decide)).1
theorem c1315 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 1 7 3 6 4 (by decide)).2
theorem c1316 : p 0 4 → p 0 1 → p 1 7 → p 3 7 → p 3 6 → p 4 6 → False :=
  (h 0 1 7 3 6 4 (by decide)).1
theorem c1317 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 1 7 4 3 6 (by decide)).2
theorem c1318 : p 0 6 → p 0 1 → p 1 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 0 1 7 4 3 6 (by decide)).1
theorem c1319 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 1 7 4 6 3 (by decide)).2
theorem c1320 : p 0 3 → p 0 1 → p 1 7 → p 4 7 → p 4 6 → p 3 6 → False :=
  (h 0 1 7 4 6 3 (by decide)).1
theorem c1321 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 3 1 6 4 7 (by decide)).2
theorem c1322 : p 0 7 → p 0 3 → p 1 3 → p 1 6 → p 4 6 → p 4 7 → False :=
  (h 0 3 1 6 4 7 (by decide)).1
theorem c1323 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 3 1 7 4 6 (by decide)).2
theorem c1324 : p 0 6 → p 0 3 → p 1 3 → p 1 7 → p 4 7 → p 4 6 → False :=
  (h 0 3 1 7 4 6 (by decide)).1
theorem c1325 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 3 4 6 1 7 (by decide)).2
theorem c1326 : p 0 7 → p 0 3 → p 3 4 → p 4 6 → p 1 6 → p 1 7 → False :=
  (h 0 3 4 6 1 7 (by decide)).1
theorem c1327 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 3 4 7 1 6 (by decide)).2
theorem c1328 : p 0 6 → p 0 3 → p 3 4 → p 4 7 → p 1 7 → p 1 6 → False :=
  (h 0 3 4 7 1 6 (by decide)).1
theorem c1329 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 3 6 1 4 7 (by decide)).2
theorem c1330 : p 0 7 → p 0 3 → p 3 6 → p 1 6 → p 1 4 → p 4 7 → False :=
  (h 0 3 6 1 4 7 (by decide)).1
theorem c1331 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 4 7 → False :=
  (h 0 3 6 1 7 4 (by decide)).2
theorem c1332 : p 0 4 → p 0 3 → p 3 6 → p 1 6 → p 1 7 → p 4 7 → False :=
  (h 0 3 6 1 7 4 (by decide)).1
theorem c1333 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 3 6 4 1 7 (by decide)).2
theorem c1334 : p 0 7 → p 0 3 → p 3 6 → p 4 6 → p 1 4 → p 1 7 → False :=
  (h 0 3 6 4 1 7 (by decide)).1
theorem c1335 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 3 7 1 4 6 (by decide)).2
theorem c1336 : p 0 6 → p 0 3 → p 3 7 → p 1 7 → p 1 4 → p 4 6 → False :=
  (h 0 3 7 1 4 6 (by decide)).1
theorem c1337 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → False :=
  (h 0 3 7 1 6 4 (by decide)).2
theorem c1338 : p 0 4 → p 0 3 → p 3 7 → p 1 7 → p 1 6 → p 4 6 → False :=
  (h 0 3 7 1 6 4 (by decide)).1
theorem c1339 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 3 7 4 1 6 (by decide)).2
theorem c1340 : p 0 6 → p 0 3 → p 3 7 → p 4 7 → p 1 4 → p 1 6 → False :=
  (h 0 3 7 4 1 6 (by decide)).1
theorem c1341 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 4 1 6 3 7 (by decide)).2
theorem c1342 : p 0 7 → p 0 4 → p 1 4 → p 1 6 → p 3 6 → p 3 7 → False :=
  (h 0 4 1 6 3 7 (by decide)).1
theorem c1343 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 4 1 7 3 6 (by decide)).2
theorem c1344 : p 0 6 → p 0 4 → p 1 4 → p 1 7 → p 3 7 → p 3 6 → False :=
  (h 0 4 1 7 3 6 (by decide)).1
theorem c1345 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 4 3 6 1 7 (by decide)).2
theorem c1346 : p 0 7 → p 0 4 → p 3 4 → p 3 6 → p 1 6 → p 1 7 → False :=
  (h 0 4 3 6 1 7 (by decide)).1
theorem c1347 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 4 3 7 1 6 (by decide)).2
theorem c1348 : p 0 6 → p 0 4 → p 3 4 → p 3 7 → p 1 7 → p 1 6 → False :=
  (h 0 4 3 7 1 6 (by decide)).1
theorem c1349 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 4 6 1 3 7 (by decide)).2
theorem c1350 : p 0 7 → p 0 4 → p 4 6 → p 1 6 → p 1 3 → p 3 7 → False :=
  (h 0 4 6 1 3 7 (by decide)).1
theorem c1351 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 4 6 3 1 7 (by decide)).2
theorem c1352 : p 0 7 → p 0 4 → p 4 6 → p 3 6 → p 1 3 → p 1 7 → False :=
  (h 0 4 6 3 1 7 (by decide)).1
theorem c1353 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 4 7 1 3 6 (by decide)).2
theorem c1354 : p 0 6 → p 0 4 → p 4 7 → p 1 7 → p 1 3 → p 3 6 → False :=
  (h 0 4 7 1 3 6 (by decide)).1
theorem c1355 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 4 7 3 1 6 (by decide)).2
theorem c1356 : p 0 6 → p 0 4 → p 4 7 → p 3 7 → p 1 3 → p 1 6 → False :=
  (h 0 4 7 3 1 6 (by decide)).1
theorem c1357 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 0 6 1 3 4 7 (by decide)).2
theorem c1358 : p 0 7 → p 0 6 → p 1 6 → p 1 3 → p 3 4 → p 4 7 → False :=
  (h 0 6 1 3 4 7 (by decide)).1
theorem c1359 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 0 6 1 4 3 7 (by decide)).2
theorem c1360 : p 0 7 → p 0 6 → p 1 6 → p 1 4 → p 3 4 → p 3 7 → False :=
  (h 0 6 1 4 3 7 (by decide)).1
theorem c1361 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 6 3 1 4 7 (by decide)).2
theorem c1362 : p 0 7 → p 0 6 → p 3 6 → p 1 3 → p 1 4 → p 4 7 → False :=
  (h 0 6 3 1 4 7 (by decide)).1
theorem c1363 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 6 3 4 1 7 (by decide)).2
theorem c1364 : p 0 7 → p 0 6 → p 3 6 → p 3 4 → p 1 4 → p 1 7 → False :=
  (h 0 6 3 4 1 7 (by decide)).1
theorem c1365 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 6 4 1 3 7 (by decide)).2
theorem c1366 : p 0 7 → p 0 6 → p 4 6 → p 1 4 → p 1 3 → p 3 7 → False :=
  (h 0 6 4 1 3 7 (by decide)).1
theorem c1367 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 6 4 3 1 7 (by decide)).2
theorem c1368 : p 0 7 → p 0 6 → p 4 6 → p 3 4 → p 1 3 → p 1 7 → False :=
  (h 0 6 4 3 1 7 (by decide)).1
theorem c1369 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 1 3 6 5 7 (by decide)).2
theorem c1370 : p 0 7 → p 0 1 → p 1 3 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 0 1 3 6 5 7 (by decide)).1
theorem c1371 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 1 3 7 5 6 (by decide)).2
theorem c1372 : p 0 6 → p 0 1 → p 1 3 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 0 1 3 7 5 6 (by decide)).1
theorem c1373 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 1 5 6 3 7 (by decide)).2
theorem c1374 : p 0 7 → p 0 1 → p 1 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 0 1 5 6 3 7 (by decide)).1
theorem c1375 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 1 5 7 3 6 (by decide)).2
theorem c1376 : p 0 6 → p 0 1 → p 1 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 0 1 5 7 3 6 (by decide)).1
theorem c1377 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 1 6 3 5 7 (by decide)).2
theorem c1378 : p 0 7 → p 0 1 → p 1 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 0 1 6 3 5 7 (by decide)).1
theorem c1379 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 1 6 3 7 5 (by decide)).2
theorem c1380 : p 0 5 → p 0 1 → p 1 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 0 1 6 3 7 5 (by decide)).1
theorem c1381 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 1 6 5 3 7 (by decide)).2
theorem c1382 : p 0 7 → p 0 1 → p 1 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 0 1 6 5 3 7 (by decide)).1
theorem c1383 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 1 6 5 7 3 (by decide)).2
theorem c1384 : p 0 3 → p 0 1 → p 1 6 → p 5 6 → p 5 7 → p 3 7 → False :=
  (h 0 1 6 5 7 3 (by decide)).1
theorem c1385 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 1 7 3 5 6 (by decide)).2
theorem c1386 : p 0 6 → p 0 1 → p 1 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 0 1 7 3 5 6 (by decide)).1
theorem c1387 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 1 7 3 6 5 (by decide)).2
theorem c1388 : p 0 5 → p 0 1 → p 1 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 0 1 7 3 6 5 (by decide)).1
theorem c1389 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 1 7 5 3 6 (by decide)).2
theorem c1390 : p 0 6 → p 0 1 → p 1 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 0 1 7 5 3 6 (by decide)).1
theorem c1391 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 1 7 5 6 3 (by decide)).2
theorem c1392 : p 0 3 → p 0 1 → p 1 7 → p 5 7 → p 5 6 → p 3 6 → False :=
  (h 0 1 7 5 6 3 (by decide)).1
theorem c1393 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 3 1 6 5 7 (by decide)).2
theorem c1394 : p 0 7 → p 0 3 → p 1 3 → p 1 6 → p 5 6 → p 5 7 → False :=
  (h 0 3 1 6 5 7 (by decide)).1
theorem c1395 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 3 1 7 5 6 (by decide)).2
theorem c1396 : p 0 6 → p 0 3 → p 1 3 → p 1 7 → p 5 7 → p 5 6 → False :=
  (h 0 3 1 7 5 6 (by decide)).1
theorem c1397 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 3 5 6 1 7 (by decide)).2
theorem c1398 : p 0 7 → p 0 3 → p 3 5 → p 5 6 → p 1 6 → p 1 7 → False :=
  (h 0 3 5 6 1 7 (by decide)).1
theorem c1399 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 3 5 7 1 6 (by decide)).2
theorem c1400 : p 0 6 → p 0 3 → p 3 5 → p 5 7 → p 1 7 → p 1 6 → False :=
  (h 0 3 5 7 1 6 (by decide)).1
theorem c1401 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 3 6 1 5 7 (by decide)).2
theorem c1402 : p 0 7 → p 0 3 → p 3 6 → p 1 6 → p 1 5 → p 5 7 → False :=
  (h 0 3 6 1 5 7 (by decide)).1
theorem c1403 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 3 6 1 7 5 (by decide)).2
theorem c1404 : p 0 5 → p 0 3 → p 3 6 → p 1 6 → p 1 7 → p 5 7 → False :=
  (h 0 3 6 1 7 5 (by decide)).1
theorem c1405 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 3 6 5 1 7 (by decide)).2
end A5.SixCert
