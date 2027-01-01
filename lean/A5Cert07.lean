import A5Cert06
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c1406 : p 0 7 → p 0 3 → p 3 6 → p 5 6 → p 1 5 → p 1 7 → False :=
  (h 0 3 6 5 1 7 (by decide)).1
theorem c1407 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 3 7 1 5 6 (by decide)).2
theorem c1408 : p 0 6 → p 0 3 → p 3 7 → p 1 7 → p 1 5 → p 5 6 → False :=
  (h 0 3 7 1 5 6 (by decide)).1
theorem c1409 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 3 7 1 6 5 (by decide)).2
theorem c1410 : p 0 5 → p 0 3 → p 3 7 → p 1 7 → p 1 6 → p 5 6 → False :=
  (h 0 3 7 1 6 5 (by decide)).1
theorem c1411 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 3 7 5 1 6 (by decide)).2
theorem c1412 : p 0 6 → p 0 3 → p 3 7 → p 5 7 → p 1 5 → p 1 6 → False :=
  (h 0 3 7 5 1 6 (by decide)).1
theorem c1413 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 5 1 6 3 7 (by decide)).2
theorem c1414 : p 0 7 → p 0 5 → p 1 5 → p 1 6 → p 3 6 → p 3 7 → False :=
  (h 0 5 1 6 3 7 (by decide)).1
theorem c1415 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 5 1 7 3 6 (by decide)).2
theorem c1416 : p 0 6 → p 0 5 → p 1 5 → p 1 7 → p 3 7 → p 3 6 → False :=
  (h 0 5 1 7 3 6 (by decide)).1
theorem c1417 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 5 3 6 1 7 (by decide)).2
theorem c1418 : p 0 7 → p 0 5 → p 3 5 → p 3 6 → p 1 6 → p 1 7 → False :=
  (h 0 5 3 6 1 7 (by decide)).1
theorem c1419 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 5 3 7 1 6 (by decide)).2
theorem c1420 : p 0 6 → p 0 5 → p 3 5 → p 3 7 → p 1 7 → p 1 6 → False :=
  (h 0 5 3 7 1 6 (by decide)).1
theorem c1421 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 5 6 1 3 7 (by decide)).2
theorem c1422 : p 0 7 → p 0 5 → p 5 6 → p 1 6 → p 1 3 → p 3 7 → False :=
  (h 0 5 6 1 3 7 (by decide)).1
theorem c1423 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 5 6 3 1 7 (by decide)).2
theorem c1424 : p 0 7 → p 0 5 → p 5 6 → p 3 6 → p 1 3 → p 1 7 → False :=
  (h 0 5 6 3 1 7 (by decide)).1
theorem c1425 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 5 7 1 3 6 (by decide)).2
theorem c1426 : p 0 6 → p 0 5 → p 5 7 → p 1 7 → p 1 3 → p 3 6 → False :=
  (h 0 5 7 1 3 6 (by decide)).1
theorem c1427 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 5 7 3 1 6 (by decide)).2
theorem c1428 : p 0 6 → p 0 5 → p 5 7 → p 3 7 → p 1 3 → p 1 6 → False :=
  (h 0 5 7 3 1 6 (by decide)).1
theorem c1429 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 6 1 3 5 7 (by decide)).2
theorem c1430 : p 0 7 → p 0 6 → p 1 6 → p 1 3 → p 3 5 → p 5 7 → False :=
  (h 0 6 1 3 5 7 (by decide)).1
theorem c1431 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 6 1 5 3 7 (by decide)).2
theorem c1432 : p 0 7 → p 0 6 → p 1 6 → p 1 5 → p 3 5 → p 3 7 → False :=
  (h 0 6 1 5 3 7 (by decide)).1
theorem c1433 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 6 3 1 5 7 (by decide)).2
theorem c1434 : p 0 7 → p 0 6 → p 3 6 → p 1 3 → p 1 5 → p 5 7 → False :=
  (h 0 6 3 1 5 7 (by decide)).1
theorem c1435 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 6 3 5 1 7 (by decide)).2
theorem c1436 : p 0 7 → p 0 6 → p 3 6 → p 3 5 → p 1 5 → p 1 7 → False :=
  (h 0 6 3 5 1 7 (by decide)).1
theorem c1437 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 6 5 1 3 7 (by decide)).2
theorem c1438 : p 0 7 → p 0 6 → p 5 6 → p 1 5 → p 1 3 → p 3 7 → False :=
  (h 0 6 5 1 3 7 (by decide)).1
theorem c1439 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 6 5 3 1 7 (by decide)).2
theorem c1440 : p 0 7 → p 0 6 → p 5 6 → p 3 5 → p 1 3 → p 1 7 → False :=
  (h 0 6 5 3 1 7 (by decide)).1
theorem c1441 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 1 4 6 5 7 (by decide)).2
theorem c1442 : p 0 7 → p 0 1 → p 1 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 0 1 4 6 5 7 (by decide)).1
theorem c1443 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 1 4 7 5 6 (by decide)).2
theorem c1444 : p 0 6 → p 0 1 → p 1 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 0 1 4 7 5 6 (by decide)).1
theorem c1445 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 1 5 6 4 7 (by decide)).2
theorem c1446 : p 0 7 → p 0 1 → p 1 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 0 1 5 6 4 7 (by decide)).1
theorem c1447 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 1 5 7 4 6 (by decide)).2
theorem c1448 : p 0 6 → p 0 1 → p 1 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 0 1 5 7 4 6 (by decide)).1
theorem c1449 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 1 6 4 5 7 (by decide)).2
theorem c1450 : p 0 7 → p 0 1 → p 1 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 0 1 6 4 5 7 (by decide)).1
theorem c1451 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 0 1 6 4 7 5 (by decide)).2
theorem c1452 : p 0 5 → p 0 1 → p 1 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 0 1 6 4 7 5 (by decide)).1
theorem c1453 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 1 6 5 4 7 (by decide)).2
theorem c1454 : p 0 7 → p 0 1 → p 1 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 0 1 6 5 4 7 (by decide)).1
theorem c1455 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 0 1 6 5 7 4 (by decide)).2
theorem c1456 : p 0 4 → p 0 1 → p 1 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 0 1 6 5 7 4 (by decide)).1
theorem c1457 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 1 7 4 5 6 (by decide)).2
theorem c1458 : p 0 6 → p 0 1 → p 1 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 0 1 7 4 5 6 (by decide)).1
theorem c1459 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 1 7 4 6 5 (by decide)).2
theorem c1460 : p 0 5 → p 0 1 → p 1 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 0 1 7 4 6 5 (by decide)).1
theorem c1461 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 1 7 5 4 6 (by decide)).2
theorem c1462 : p 0 6 → p 0 1 → p 1 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 0 1 7 5 4 6 (by decide)).1
theorem c1463 : ¬ p 0 4 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 1 7 5 6 4 (by decide)).2
theorem c1464 : p 0 4 → p 0 1 → p 1 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 0 1 7 5 6 4 (by decide)).1
theorem c1465 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 0 4 1 6 5 7 (by decide)).2
theorem c1466 : p 0 7 → p 0 4 → p 1 4 → p 1 6 → p 5 6 → p 5 7 → False :=
  (h 0 4 1 6 5 7 (by decide)).1
theorem c1467 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 1 4 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 0 4 1 7 5 6 (by decide)).2
theorem c1468 : p 0 6 → p 0 4 → p 1 4 → p 1 7 → p 5 7 → p 5 6 → False :=
  (h 0 4 1 7 5 6 (by decide)).1
theorem c1469 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 4 5 6 1 7 (by decide)).2
theorem c1470 : p 0 7 → p 0 4 → p 4 5 → p 5 6 → p 1 6 → p 1 7 → False :=
  (h 0 4 5 6 1 7 (by decide)).1
theorem c1471 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 4 5 7 1 6 (by decide)).2
theorem c1472 : p 0 6 → p 0 4 → p 4 5 → p 5 7 → p 1 7 → p 1 6 → False :=
  (h 0 4 5 7 1 6 (by decide)).1
theorem c1473 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 4 6 1 5 7 (by decide)).2
theorem c1474 : p 0 7 → p 0 4 → p 4 6 → p 1 6 → p 1 5 → p 5 7 → False :=
  (h 0 4 6 1 5 7 (by decide)).1
theorem c1475 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 4 6 1 7 5 (by decide)).2
theorem c1476 : p 0 5 → p 0 4 → p 4 6 → p 1 6 → p 1 7 → p 5 7 → False :=
  (h 0 4 6 1 7 5 (by decide)).1
theorem c1477 : ¬ p 0 7 → ¬ p 0 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 4 6 5 1 7 (by decide)).2
theorem c1478 : p 0 7 → p 0 4 → p 4 6 → p 5 6 → p 1 5 → p 1 7 → False :=
  (h 0 4 6 5 1 7 (by decide)).1
theorem c1479 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 4 7 1 5 6 (by decide)).2
theorem c1480 : p 0 6 → p 0 4 → p 4 7 → p 1 7 → p 1 5 → p 5 6 → False :=
  (h 0 4 7 1 5 6 (by decide)).1
theorem c1481 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 4 7 1 6 5 (by decide)).2
theorem c1482 : p 0 5 → p 0 4 → p 4 7 → p 1 7 → p 1 6 → p 5 6 → False :=
  (h 0 4 7 1 6 5 (by decide)).1
theorem c1483 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 4 7 5 1 6 (by decide)).2
theorem c1484 : p 0 6 → p 0 4 → p 4 7 → p 5 7 → p 1 5 → p 1 6 → False :=
  (h 0 4 7 5 1 6 (by decide)).1
theorem c1485 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 0 5 1 6 4 7 (by decide)).2
theorem c1486 : p 0 7 → p 0 5 → p 1 5 → p 1 6 → p 4 6 → p 4 7 → False :=
  (h 0 5 1 6 4 7 (by decide)).1
theorem c1487 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 0 5 1 7 4 6 (by decide)).2
theorem c1488 : p 0 6 → p 0 5 → p 1 5 → p 1 7 → p 4 7 → p 4 6 → False :=
  (h 0 5 1 7 4 6 (by decide)).1
theorem c1489 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 1 6 → ¬ p 1 7 → False :=
  (h 0 5 4 6 1 7 (by decide)).2
theorem c1490 : p 0 7 → p 0 5 → p 4 5 → p 4 6 → p 1 6 → p 1 7 → False :=
  (h 0 5 4 6 1 7 (by decide)).1
theorem c1491 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 1 7 → ¬ p 1 6 → False :=
  (h 0 5 4 7 1 6 (by decide)).2
theorem c1492 : p 0 6 → p 0 5 → p 4 5 → p 4 7 → p 1 7 → p 1 6 → False :=
  (h 0 5 4 7 1 6 (by decide)).1
theorem c1493 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 5 6 1 4 7 (by decide)).2
theorem c1494 : p 0 7 → p 0 5 → p 5 6 → p 1 6 → p 1 4 → p 4 7 → False :=
  (h 0 5 6 1 4 7 (by decide)).1
theorem c1495 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 5 6 4 1 7 (by decide)).2
theorem c1496 : p 0 7 → p 0 5 → p 5 6 → p 4 6 → p 1 4 → p 1 7 → False :=
  (h 0 5 6 4 1 7 (by decide)).1
theorem c1497 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → False :=
  (h 0 5 7 1 4 6 (by decide)).2
theorem c1498 : p 0 6 → p 0 5 → p 5 7 → p 1 7 → p 1 4 → p 4 6 → False :=
  (h 0 5 7 1 4 6 (by decide)).1
theorem c1499 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 1 4 → ¬ p 1 6 → False :=
  (h 0 5 7 4 1 6 (by decide)).2
theorem c1500 : p 0 6 → p 0 5 → p 5 7 → p 4 7 → p 1 4 → p 1 6 → False :=
  (h 0 5 7 4 1 6 (by decide)).1
theorem c1501 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 0 6 1 4 5 7 (by decide)).2
theorem c1502 : p 0 7 → p 0 6 → p 1 6 → p 1 4 → p 4 5 → p 5 7 → False :=
  (h 0 6 1 4 5 7 (by decide)).1
theorem c1503 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 0 6 1 5 4 7 (by decide)).2
theorem c1504 : p 0 7 → p 0 6 → p 1 6 → p 1 5 → p 4 5 → p 4 7 → False :=
  (h 0 6 1 5 4 7 (by decide)).1
theorem c1505 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 1 4 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 6 4 1 5 7 (by decide)).2
theorem c1506 : p 0 7 → p 0 6 → p 4 6 → p 1 4 → p 1 5 → p 5 7 → False :=
  (h 0 6 4 1 5 7 (by decide)).1
theorem c1507 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 6 4 5 1 7 (by decide)).2
theorem c1508 : p 0 7 → p 0 6 → p 4 6 → p 4 5 → p 1 5 → p 1 7 → False :=
  (h 0 6 4 5 1 7 (by decide)).1
theorem c1509 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → False :=
  (h 0 6 5 1 4 7 (by decide)).2
theorem c1510 : p 0 7 → p 0 6 → p 5 6 → p 1 5 → p 1 4 → p 4 7 → False :=
  (h 0 6 5 1 4 7 (by decide)).1
theorem c1511 : ¬ p 0 7 → ¬ p 0 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 1 4 → ¬ p 1 7 → False :=
  (h 0 6 5 4 1 7 (by decide)).2
theorem c1512 : p 0 7 → p 0 6 → p 5 6 → p 4 5 → p 1 4 → p 1 7 → False :=
  (h 0 6 5 4 1 7 (by decide)).1
theorem c1513 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 2 3 4 5 6 (by decide)).2
theorem c1514 : p 0 6 → p 0 2 → p 2 3 → p 3 4 → p 4 5 → p 5 6 → False :=
  (h 0 2 3 4 5 6 (by decide)).1
theorem c1515 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 2 3 4 6 5 (by decide)).2
theorem c1516 : p 0 5 → p 0 2 → p 2 3 → p 3 4 → p 4 6 → p 5 6 → False :=
  (h 0 2 3 4 6 5 (by decide)).1
theorem c1517 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 2 3 5 4 6 (by decide)).2
theorem c1518 : p 0 6 → p 0 2 → p 2 3 → p 3 5 → p 4 5 → p 4 6 → False :=
  (h 0 2 3 5 4 6 (by decide)).1
theorem c1519 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 2 3 5 6 4 (by decide)).2
theorem c1520 : p 0 4 → p 0 2 → p 2 3 → p 3 5 → p 5 6 → p 4 6 → False :=
  (h 0 2 3 5 6 4 (by decide)).1
theorem c1521 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 2 3 6 4 5 (by decide)).2
theorem c1522 : p 0 5 → p 0 2 → p 2 3 → p 3 6 → p 4 6 → p 4 5 → False :=
  (h 0 2 3 6 4 5 (by decide)).1
theorem c1523 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 2 3 6 5 4 (by decide)).2
theorem c1524 : p 0 4 → p 0 2 → p 2 3 → p 3 6 → p 5 6 → p 4 5 → False :=
  (h 0 2 3 6 5 4 (by decide)).1
theorem c1525 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 2 4 3 5 6 (by decide)).2
theorem c1526 : p 0 6 → p 0 2 → p 2 4 → p 3 4 → p 3 5 → p 5 6 → False :=
  (h 0 2 4 3 5 6 (by decide)).1
theorem c1527 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 2 4 3 6 5 (by decide)).2
theorem c1528 : p 0 5 → p 0 2 → p 2 4 → p 3 4 → p 3 6 → p 5 6 → False :=
  (h 0 2 4 3 6 5 (by decide)).1
theorem c1529 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 2 4 5 3 6 (by decide)).2
theorem c1530 : p 0 6 → p 0 2 → p 2 4 → p 4 5 → p 3 5 → p 3 6 → False :=
  (h 0 2 4 5 3 6 (by decide)).1
theorem c1531 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 2 4 5 6 3 (by decide)).2
theorem c1532 : p 0 3 → p 0 2 → p 2 4 → p 4 5 → p 5 6 → p 3 6 → False :=
  (h 0 2 4 5 6 3 (by decide)).1
theorem c1533 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 2 4 6 3 5 (by decide)).2
theorem c1534 : p 0 5 → p 0 2 → p 2 4 → p 4 6 → p 3 6 → p 3 5 → False :=
  (h 0 2 4 6 3 5 (by decide)).1
theorem c1535 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → False :=
  (h 0 2 4 6 5 3 (by decide)).2
theorem c1536 : p 0 3 → p 0 2 → p 2 4 → p 4 6 → p 5 6 → p 3 5 → False :=
  (h 0 2 4 6 5 3 (by decide)).1
theorem c1537 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 0 2 5 3 4 6 (by decide)).2
theorem c1538 : p 0 6 → p 0 2 → p 2 5 → p 3 5 → p 3 4 → p 4 6 → False :=
  (h 0 2 5 3 4 6 (by decide)).1
theorem c1539 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → False :=
  (h 0 2 5 3 6 4 (by decide)).2
theorem c1540 : p 0 4 → p 0 2 → p 2 5 → p 3 5 → p 3 6 → p 4 6 → False :=
  (h 0 2 5 3 6 4 (by decide)).1
theorem c1541 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 0 2 5 4 3 6 (by decide)).2
theorem c1542 : p 0 6 → p 0 2 → p 2 5 → p 4 5 → p 3 4 → p 3 6 → False :=
  (h 0 2 5 4 3 6 (by decide)).1
theorem c1543 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → False :=
  (h 0 2 5 4 6 3 (by decide)).2
theorem c1544 : p 0 3 → p 0 2 → p 2 5 → p 4 5 → p 4 6 → p 3 6 → False :=
  (h 0 2 5 4 6 3 (by decide)).1
theorem c1545 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → False :=
  (h 0 2 5 6 3 4 (by decide)).2
theorem c1546 : p 0 4 → p 0 2 → p 2 5 → p 5 6 → p 3 6 → p 3 4 → False :=
  (h 0 2 5 6 3 4 (by decide)).1
theorem c1547 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → False :=
  (h 0 2 5 6 4 3 (by decide)).2
theorem c1548 : p 0 3 → p 0 2 → p 2 5 → p 5 6 → p 4 6 → p 3 4 → False :=
  (h 0 2 5 6 4 3 (by decide)).1
theorem c1549 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → False :=
  (h 0 2 6 3 4 5 (by decide)).2
theorem c1550 : p 0 5 → p 0 2 → p 2 6 → p 3 6 → p 3 4 → p 4 5 → False :=
  (h 0 2 6 3 4 5 (by decide)).1
theorem c1551 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → False :=
  (h 0 2 6 3 5 4 (by decide)).2
theorem c1552 : p 0 4 → p 0 2 → p 2 6 → p 3 6 → p 3 5 → p 4 5 → False :=
  (h 0 2 6 3 5 4 (by decide)).1
theorem c1553 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → False :=
  (h 0 2 6 4 3 5 (by decide)).2
theorem c1554 : p 0 5 → p 0 2 → p 2 6 → p 4 6 → p 3 4 → p 3 5 → False :=
  (h 0 2 6 4 3 5 (by decide)).1
theorem c1555 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → False :=
  (h 0 2 6 4 5 3 (by decide)).2
theorem c1556 : p 0 3 → p 0 2 → p 2 6 → p 4 6 → p 4 5 → p 3 5 → False :=
  (h 0 2 6 4 5 3 (by decide)).1
theorem c1557 : ¬ p 0 4 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → False :=
  (h 0 2 6 5 3 4 (by decide)).2
theorem c1558 : p 0 4 → p 0 2 → p 2 6 → p 5 6 → p 3 5 → p 3 4 → False :=
  (h 0 2 6 5 3 4 (by decide)).1
theorem c1559 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → False :=
  (h 0 2 6 5 4 3 (by decide)).2
theorem c1560 : p 0 3 → p 0 2 → p 2 6 → p 5 6 → p 4 5 → p 3 4 → False :=
  (h 0 2 6 5 4 3 (by decide)).1
theorem c1561 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 0 3 2 4 5 6 (by decide)).2
theorem c1562 : p 0 6 → p 0 3 → p 2 3 → p 2 4 → p 4 5 → p 5 6 → False :=
  (h 0 3 2 4 5 6 (by decide)).1
theorem c1563 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 0 3 2 4 6 5 (by decide)).2
theorem c1564 : p 0 5 → p 0 3 → p 2 3 → p 2 4 → p 4 6 → p 5 6 → False :=
  (h 0 3 2 4 6 5 (by decide)).1
theorem c1565 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 0 3 2 5 4 6 (by decide)).2
theorem c1566 : p 0 6 → p 0 3 → p 2 3 → p 2 5 → p 4 5 → p 4 6 → False :=
  (h 0 3 2 5 4 6 (by decide)).1
theorem c1567 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 0 3 2 5 6 4 (by decide)).2
theorem c1568 : p 0 4 → p 0 3 → p 2 3 → p 2 5 → p 5 6 → p 4 6 → False :=
  (h 0 3 2 5 6 4 (by decide)).1
theorem c1569 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → False :=
  (h 0 3 2 6 4 5 (by decide)).2
theorem c1570 : p 0 5 → p 0 3 → p 2 3 → p 2 6 → p 4 6 → p 4 5 → False :=
  (h 0 3 2 6 4 5 (by decide)).1
theorem c1571 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → False :=
  (h 0 3 2 6 5 4 (by decide)).2
theorem c1572 : p 0 4 → p 0 3 → p 2 3 → p 2 6 → p 5 6 → p 4 5 → False :=
  (h 0 3 2 6 5 4 (by decide)).1
theorem c1573 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 3 4 2 5 6 (by decide)).2
theorem c1574 : p 0 6 → p 0 3 → p 3 4 → p 2 4 → p 2 5 → p 5 6 → False :=
  (h 0 3 4 2 5 6 (by decide)).1
theorem c1575 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 3 4 2 6 5 (by decide)).2
theorem c1576 : p 0 5 → p 0 3 → p 3 4 → p 2 4 → p 2 6 → p 5 6 → False :=
  (h 0 3 4 2 6 5 (by decide)).1
theorem c1577 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 3 4 5 2 6 (by decide)).2
theorem c1578 : p 0 6 → p 0 3 → p 3 4 → p 4 5 → p 2 5 → p 2 6 → False :=
  (h 0 3 4 5 2 6 (by decide)).1
theorem c1579 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 3 4 6 2 5 (by decide)).2
theorem c1580 : p 0 5 → p 0 3 → p 3 4 → p 4 6 → p 2 6 → p 2 5 → False :=
  (h 0 3 4 6 2 5 (by decide)).1
theorem c1581 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 0 3 5 2 4 6 (by decide)).2
theorem c1582 : p 0 6 → p 0 3 → p 3 5 → p 2 5 → p 2 4 → p 4 6 → False :=
  (h 0 3 5 2 4 6 (by decide)).1
theorem c1583 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 4 6 → False :=
  (h 0 3 5 2 6 4 (by decide)).2
theorem c1584 : p 0 4 → p 0 3 → p 3 5 → p 2 5 → p 2 6 → p 4 6 → False :=
  (h 0 3 5 2 6 4 (by decide)).1
theorem c1585 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 0 3 5 4 2 6 (by decide)).2
theorem c1586 : p 0 6 → p 0 3 → p 3 5 → p 4 5 → p 2 4 → p 2 6 → False :=
  (h 0 3 5 4 2 6 (by decide)).1
theorem c1587 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 4 → False :=
  (h 0 3 5 6 2 4 (by decide)).2
theorem c1588 : p 0 4 → p 0 3 → p 3 5 → p 5 6 → p 2 6 → p 2 4 → False :=
  (h 0 3 5 6 2 4 (by decide)).1
theorem c1589 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → False :=
  (h 0 3 6 2 4 5 (by decide)).2
theorem c1590 : p 0 5 → p 0 3 → p 3 6 → p 2 6 → p 2 4 → p 4 5 → False :=
  (h 0 3 6 2 4 5 (by decide)).1
theorem c1591 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → False :=
  (h 0 3 6 2 5 4 (by decide)).2
theorem c1592 : p 0 4 → p 0 3 → p 3 6 → p 2 6 → p 2 5 → p 4 5 → False :=
  (h 0 3 6 2 5 4 (by decide)).1
theorem c1593 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 5 → False :=
  (h 0 3 6 4 2 5 (by decide)).2
theorem c1594 : p 0 5 → p 0 3 → p 3 6 → p 4 6 → p 2 4 → p 2 5 → False :=
  (h 0 3 6 4 2 5 (by decide)).1
theorem c1595 : ¬ p 0 4 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 4 → False :=
  (h 0 3 6 5 2 4 (by decide)).2
theorem c1596 : p 0 4 → p 0 3 → p 3 6 → p 5 6 → p 2 5 → p 2 4 → False :=
  (h 0 3 6 5 2 4 (by decide)).1
theorem c1597 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 4 2 3 5 6 (by decide)).2
theorem c1598 : p 0 6 → p 0 4 → p 2 4 → p 2 3 → p 3 5 → p 5 6 → False :=
  (h 0 4 2 3 5 6 (by decide)).1
theorem c1599 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 4 2 3 6 5 (by decide)).2
theorem c1600 : p 0 5 → p 0 4 → p 2 4 → p 2 3 → p 3 6 → p 5 6 → False :=
  (h 0 4 2 3 6 5 (by decide)).1
theorem c1601 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 4 2 5 3 6 (by decide)).2
theorem c1602 : p 0 6 → p 0 4 → p 2 4 → p 2 5 → p 3 5 → p 3 6 → False :=
  (h 0 4 2 5 3 6 (by decide)).1
theorem c1603 : ¬ p 0 5 → ¬ p 0 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 4 2 6 3 5 (by decide)).2
theorem c1604 : p 0 5 → p 0 4 → p 2 4 → p 2 6 → p 3 6 → p 3 5 → False :=
  (h 0 4 2 6 3 5 (by decide)).1
theorem c1605 : ¬ p 0 6 → ¬ p 0 4 → ¬ p 3 4 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 4 3 2 5 6 (by decide)).2
end A5.SixCert
