import A5Cert11
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c2406 : p 1 7 → p 1 5 → p 5 6 → p 2 6 → p 2 3 → p 3 7 → False :=
  (h 1 5 6 2 3 7 (by decide)).1
theorem c2407 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 5 6 3 2 7 (by decide)).2
theorem c2408 : p 1 7 → p 1 5 → p 5 6 → p 3 6 → p 2 3 → p 2 7 → False :=
  (h 1 5 6 3 2 7 (by decide)).1
theorem c2409 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → False :=
  (h 1 5 7 2 3 6 (by decide)).2
theorem c2410 : p 1 6 → p 1 5 → p 5 7 → p 2 7 → p 2 3 → p 3 6 → False :=
  (h 1 5 7 2 3 6 (by decide)).1
theorem c2411 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 1 5 7 3 2 6 (by decide)).2
theorem c2412 : p 1 6 → p 1 5 → p 5 7 → p 3 7 → p 2 3 → p 2 6 → False :=
  (h 1 5 7 3 2 6 (by decide)).1
theorem c2413 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 6 2 3 5 7 (by decide)).2
theorem c2414 : p 1 7 → p 1 6 → p 2 6 → p 2 3 → p 3 5 → p 5 7 → False :=
  (h 1 6 2 3 5 7 (by decide)).1
theorem c2415 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 6 2 5 3 7 (by decide)).2
theorem c2416 : p 1 7 → p 1 6 → p 2 6 → p 2 5 → p 3 5 → p 3 7 → False :=
  (h 1 6 2 5 3 7 (by decide)).1
theorem c2417 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 6 3 2 5 7 (by decide)).2
theorem c2418 : p 1 7 → p 1 6 → p 3 6 → p 2 3 → p 2 5 → p 5 7 → False :=
  (h 1 6 3 2 5 7 (by decide)).1
theorem c2419 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 6 3 5 2 7 (by decide)).2
theorem c2420 : p 1 7 → p 1 6 → p 3 6 → p 3 5 → p 2 5 → p 2 7 → False :=
  (h 1 6 3 5 2 7 (by decide)).1
theorem c2421 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 1 6 5 2 3 7 (by decide)).2
theorem c2422 : p 1 7 → p 1 6 → p 5 6 → p 2 5 → p 2 3 → p 3 7 → False :=
  (h 1 6 5 2 3 7 (by decide)).1
theorem c2423 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 1 6 5 3 2 7 (by decide)).2
theorem c2424 : p 1 7 → p 1 6 → p 5 6 → p 3 5 → p 2 3 → p 2 7 → False :=
  (h 1 6 5 3 2 7 (by decide)).1
theorem c2425 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 2 4 6 5 7 (by decide)).2
theorem c2426 : p 1 7 → p 1 2 → p 2 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 1 2 4 6 5 7 (by decide)).1
theorem c2427 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 2 4 7 5 6 (by decide)).2
theorem c2428 : p 1 6 → p 1 2 → p 2 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 1 2 4 7 5 6 (by decide)).1
theorem c2429 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 2 5 6 4 7 (by decide)).2
theorem c2430 : p 1 7 → p 1 2 → p 2 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 1 2 5 6 4 7 (by decide)).1
theorem c2431 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 2 5 7 4 6 (by decide)).2
theorem c2432 : p 1 6 → p 1 2 → p 2 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 1 2 5 7 4 6 (by decide)).1
theorem c2433 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 2 6 4 5 7 (by decide)).2
theorem c2434 : p 1 7 → p 1 2 → p 2 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 1 2 6 4 5 7 (by decide)).1
theorem c2435 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 1 2 6 4 7 5 (by decide)).2
theorem c2436 : p 1 5 → p 1 2 → p 2 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 1 2 6 4 7 5 (by decide)).1
theorem c2437 : ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 2 6 5 4 7 (by decide)).2
theorem c2438 : p 1 7 → p 1 2 → p 2 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 1 2 6 5 4 7 (by decide)).1
theorem c2439 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 1 2 6 5 7 4 (by decide)).2
theorem c2440 : p 1 4 → p 1 2 → p 2 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 1 2 6 5 7 4 (by decide)).1
theorem c2441 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 1 2 7 4 5 6 (by decide)).2
theorem c2442 : p 1 6 → p 1 2 → p 2 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 1 2 7 4 5 6 (by decide)).1
theorem c2443 : ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 1 2 7 4 6 5 (by decide)).2
theorem c2444 : p 1 5 → p 1 2 → p 2 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 1 2 7 4 6 5 (by decide)).1
theorem c2445 : ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 1 2 7 5 4 6 (by decide)).2
theorem c2446 : p 1 6 → p 1 2 → p 2 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 1 2 7 5 4 6 (by decide)).1
theorem c2447 : ¬ p 1 4 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 1 2 7 5 6 4 (by decide)).2
theorem c2448 : p 1 4 → p 1 2 → p 2 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 1 2 7 5 6 4 (by decide)).1
theorem c2449 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 4 2 6 5 7 (by decide)).2
theorem c2450 : p 1 7 → p 1 4 → p 2 4 → p 2 6 → p 5 6 → p 5 7 → False :=
  (h 1 4 2 6 5 7 (by decide)).1
theorem c2451 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 2 4 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 4 2 7 5 6 (by decide)).2
theorem c2452 : p 1 6 → p 1 4 → p 2 4 → p 2 7 → p 5 7 → p 5 6 → False :=
  (h 1 4 2 7 5 6 (by decide)).1
theorem c2453 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 4 5 6 2 7 (by decide)).2
theorem c2454 : p 1 7 → p 1 4 → p 4 5 → p 5 6 → p 2 6 → p 2 7 → False :=
  (h 1 4 5 6 2 7 (by decide)).1
theorem c2455 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 4 5 7 2 6 (by decide)).2
theorem c2456 : p 1 6 → p 1 4 → p 4 5 → p 5 7 → p 2 7 → p 2 6 → False :=
  (h 1 4 5 7 2 6 (by decide)).1
theorem c2457 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 4 6 2 5 7 (by decide)).2
theorem c2458 : p 1 7 → p 1 4 → p 4 6 → p 2 6 → p 2 5 → p 5 7 → False :=
  (h 1 4 6 2 5 7 (by decide)).1
theorem c2459 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 1 4 6 2 7 5 (by decide)).2
theorem c2460 : p 1 5 → p 1 4 → p 4 6 → p 2 6 → p 2 7 → p 5 7 → False :=
  (h 1 4 6 2 7 5 (by decide)).1
theorem c2461 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 4 6 5 2 7 (by decide)).2
theorem c2462 : p 1 7 → p 1 4 → p 4 6 → p 5 6 → p 2 5 → p 2 7 → False :=
  (h 1 4 6 5 2 7 (by decide)).1
theorem c2463 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 1 4 7 2 5 6 (by decide)).2
theorem c2464 : p 1 6 → p 1 4 → p 4 7 → p 2 7 → p 2 5 → p 5 6 → False :=
  (h 1 4 7 2 5 6 (by decide)).1
theorem c2465 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 1 4 7 2 6 5 (by decide)).2
theorem c2466 : p 1 5 → p 1 4 → p 4 7 → p 2 7 → p 2 6 → p 5 6 → False :=
  (h 1 4 7 2 6 5 (by decide)).1
theorem c2467 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 1 4 7 5 2 6 (by decide)).2
theorem c2468 : p 1 6 → p 1 4 → p 4 7 → p 5 7 → p 2 5 → p 2 6 → False :=
  (h 1 4 7 5 2 6 (by decide)).1
theorem c2469 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 5 2 6 4 7 (by decide)).2
theorem c2470 : p 1 7 → p 1 5 → p 2 5 → p 2 6 → p 4 6 → p 4 7 → False :=
  (h 1 5 2 6 4 7 (by decide)).1
theorem c2471 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 5 2 7 4 6 (by decide)).2
theorem c2472 : p 1 6 → p 1 5 → p 2 5 → p 2 7 → p 4 7 → p 4 6 → False :=
  (h 1 5 2 7 4 6 (by decide)).1
theorem c2473 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 2 6 → ¬ p 2 7 → False :=
  (h 1 5 4 6 2 7 (by decide)).2
theorem c2474 : p 1 7 → p 1 5 → p 4 5 → p 4 6 → p 2 6 → p 2 7 → False :=
  (h 1 5 4 6 2 7 (by decide)).1
theorem c2475 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 2 7 → ¬ p 2 6 → False :=
  (h 1 5 4 7 2 6 (by decide)).2
theorem c2476 : p 1 6 → p 1 5 → p 4 5 → p 4 7 → p 2 7 → p 2 6 → False :=
  (h 1 5 4 7 2 6 (by decide)).1
theorem c2477 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 5 6 2 4 7 (by decide)).2
theorem c2478 : p 1 7 → p 1 5 → p 5 6 → p 2 6 → p 2 4 → p 4 7 → False :=
  (h 1 5 6 2 4 7 (by decide)).1
theorem c2479 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 5 6 4 2 7 (by decide)).2
theorem c2480 : p 1 7 → p 1 5 → p 5 6 → p 4 6 → p 2 4 → p 2 7 → False :=
  (h 1 5 6 4 2 7 (by decide)).1
theorem c2481 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → False :=
  (h 1 5 7 2 4 6 (by decide)).2
theorem c2482 : p 1 6 → p 1 5 → p 5 7 → p 2 7 → p 2 4 → p 4 6 → False :=
  (h 1 5 7 2 4 6 (by decide)).1
theorem c2483 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 2 4 → ¬ p 2 6 → False :=
  (h 1 5 7 4 2 6 (by decide)).2
theorem c2484 : p 1 6 → p 1 5 → p 5 7 → p 4 7 → p 2 4 → p 2 6 → False :=
  (h 1 5 7 4 2 6 (by decide)).1
theorem c2485 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 6 2 4 5 7 (by decide)).2
theorem c2486 : p 1 7 → p 1 6 → p 2 6 → p 2 4 → p 4 5 → p 5 7 → False :=
  (h 1 6 2 4 5 7 (by decide)).1
theorem c2487 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 6 2 5 4 7 (by decide)).2
theorem c2488 : p 1 7 → p 1 6 → p 2 6 → p 2 5 → p 4 5 → p 4 7 → False :=
  (h 1 6 2 5 4 7 (by decide)).1
theorem c2489 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 2 4 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 1 6 4 2 5 7 (by decide)).2
theorem c2490 : p 1 7 → p 1 6 → p 4 6 → p 2 4 → p 2 5 → p 5 7 → False :=
  (h 1 6 4 2 5 7 (by decide)).1
theorem c2491 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 1 6 4 5 2 7 (by decide)).2
theorem c2492 : p 1 7 → p 1 6 → p 4 6 → p 4 5 → p 2 5 → p 2 7 → False :=
  (h 1 6 4 5 2 7 (by decide)).1
theorem c2493 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 7 → False :=
  (h 1 6 5 2 4 7 (by decide)).2
theorem c2494 : p 1 7 → p 1 6 → p 5 6 → p 2 5 → p 2 4 → p 4 7 → False :=
  (h 1 6 5 2 4 7 (by decide)).1
theorem c2495 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 2 4 → ¬ p 2 7 → False :=
  (h 1 6 5 4 2 7 (by decide)).2
theorem c2496 : p 1 7 → p 1 6 → p 5 6 → p 4 5 → p 2 4 → p 2 7 → False :=
  (h 1 6 5 4 2 7 (by decide)).1
theorem c2497 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 3 4 6 5 7 (by decide)).2
theorem c2498 : p 1 7 → p 1 3 → p 3 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 1 3 4 6 5 7 (by decide)).1
theorem c2499 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 3 4 7 5 6 (by decide)).2
theorem c2500 : p 1 6 → p 1 3 → p 3 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 1 3 4 7 5 6 (by decide)).1
theorem c2501 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 3 5 6 4 7 (by decide)).2
theorem c2502 : p 1 7 → p 1 3 → p 3 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 1 3 5 6 4 7 (by decide)).1
theorem c2503 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 3 5 7 4 6 (by decide)).2
theorem c2504 : p 1 6 → p 1 3 → p 3 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 1 3 5 7 4 6 (by decide)).1
theorem c2505 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 3 6 4 5 7 (by decide)).2
theorem c2506 : p 1 7 → p 1 3 → p 3 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 1 3 6 4 5 7 (by decide)).1
theorem c2507 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 1 3 6 4 7 5 (by decide)).2
theorem c2508 : p 1 5 → p 1 3 → p 3 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 1 3 6 4 7 5 (by decide)).1
theorem c2509 : ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 3 6 5 4 7 (by decide)).2
theorem c2510 : p 1 7 → p 1 3 → p 3 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 1 3 6 5 4 7 (by decide)).1
theorem c2511 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 1 3 6 5 7 4 (by decide)).2
theorem c2512 : p 1 4 → p 1 3 → p 3 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 1 3 6 5 7 4 (by decide)).1
theorem c2513 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 1 3 7 4 5 6 (by decide)).2
theorem c2514 : p 1 6 → p 1 3 → p 3 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 1 3 7 4 5 6 (by decide)).1
theorem c2515 : ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 1 3 7 4 6 5 (by decide)).2
theorem c2516 : p 1 5 → p 1 3 → p 3 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 1 3 7 4 6 5 (by decide)).1
theorem c2517 : ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 1 3 7 5 4 6 (by decide)).2
theorem c2518 : p 1 6 → p 1 3 → p 3 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 1 3 7 5 4 6 (by decide)).1
theorem c2519 : ¬ p 1 4 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 1 3 7 5 6 4 (by decide)).2
theorem c2520 : p 1 4 → p 1 3 → p 3 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 1 3 7 5 6 4 (by decide)).1
theorem c2521 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 1 4 3 6 5 7 (by decide)).2
theorem c2522 : p 1 7 → p 1 4 → p 3 4 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 1 4 3 6 5 7 (by decide)).1
theorem c2523 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 1 4 3 7 5 6 (by decide)).2
theorem c2524 : p 1 6 → p 1 4 → p 3 4 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 1 4 3 7 5 6 (by decide)).1
theorem c2525 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 4 5 6 3 7 (by decide)).2
theorem c2526 : p 1 7 → p 1 4 → p 4 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 1 4 5 6 3 7 (by decide)).1
theorem c2527 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 4 5 7 3 6 (by decide)).2
theorem c2528 : p 1 6 → p 1 4 → p 4 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 1 4 5 7 3 6 (by decide)).1
theorem c2529 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 4 6 3 5 7 (by decide)).2
theorem c2530 : p 1 7 → p 1 4 → p 4 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 1 4 6 3 5 7 (by decide)).1
theorem c2531 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 1 4 6 3 7 5 (by decide)).2
theorem c2532 : p 1 5 → p 1 4 → p 4 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 1 4 6 3 7 5 (by decide)).1
theorem c2533 : ¬ p 1 7 → ¬ p 1 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 4 6 5 3 7 (by decide)).2
theorem c2534 : p 1 7 → p 1 4 → p 4 6 → p 5 6 → p 3 5 → p 3 7 → False :=
  (h 1 4 6 5 3 7 (by decide)).1
theorem c2535 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 1 4 7 3 5 6 (by decide)).2
theorem c2536 : p 1 6 → p 1 4 → p 4 7 → p 3 7 → p 3 5 → p 5 6 → False :=
  (h 1 4 7 3 5 6 (by decide)).1
theorem c2537 : ¬ p 1 5 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 1 4 7 3 6 5 (by decide)).2
theorem c2538 : p 1 5 → p 1 4 → p 4 7 → p 3 7 → p 3 6 → p 5 6 → False :=
  (h 1 4 7 3 6 5 (by decide)).1
theorem c2539 : ¬ p 1 6 → ¬ p 1 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 1 4 7 5 3 6 (by decide)).2
theorem c2540 : p 1 6 → p 1 4 → p 4 7 → p 5 7 → p 3 5 → p 3 6 → False :=
  (h 1 4 7 5 3 6 (by decide)).1
theorem c2541 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 1 5 3 6 4 7 (by decide)).2
theorem c2542 : p 1 7 → p 1 5 → p 3 5 → p 3 6 → p 4 6 → p 4 7 → False :=
  (h 1 5 3 6 4 7 (by decide)).1
theorem c2543 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 1 5 3 7 4 6 (by decide)).2
theorem c2544 : p 1 6 → p 1 5 → p 3 5 → p 3 7 → p 4 7 → p 4 6 → False :=
  (h 1 5 3 7 4 6 (by decide)).1
theorem c2545 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 1 5 4 6 3 7 (by decide)).2
theorem c2546 : p 1 7 → p 1 5 → p 4 5 → p 4 6 → p 3 6 → p 3 7 → False :=
  (h 1 5 4 6 3 7 (by decide)).1
theorem c2547 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 4 5 → ¬ p 4 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 1 5 4 7 3 6 (by decide)).2
theorem c2548 : p 1 6 → p 1 5 → p 4 5 → p 4 7 → p 3 7 → p 3 6 → False :=
  (h 1 5 4 7 3 6 (by decide)).1
theorem c2549 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 5 6 3 4 7 (by decide)).2
theorem c2550 : p 1 7 → p 1 5 → p 5 6 → p 3 6 → p 3 4 → p 4 7 → False :=
  (h 1 5 6 3 4 7 (by decide)).1
theorem c2551 : ¬ p 1 7 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 5 6 4 3 7 (by decide)).2
theorem c2552 : p 1 7 → p 1 5 → p 5 6 → p 4 6 → p 3 4 → p 3 7 → False :=
  (h 1 5 6 4 3 7 (by decide)).1
theorem c2553 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 4 → ¬ p 4 6 → False :=
  (h 1 5 7 3 4 6 (by decide)).2
theorem c2554 : p 1 6 → p 1 5 → p 5 7 → p 3 7 → p 3 4 → p 4 6 → False :=
  (h 1 5 7 3 4 6 (by decide)).1
theorem c2555 : ¬ p 1 6 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 3 4 → ¬ p 3 6 → False :=
  (h 1 5 7 4 3 6 (by decide)).2
theorem c2556 : p 1 6 → p 1 5 → p 5 7 → p 4 7 → p 3 4 → p 3 6 → False :=
  (h 1 5 7 4 3 6 (by decide)).1
theorem c2557 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 4 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 1 6 3 4 5 7 (by decide)).2
theorem c2558 : p 1 7 → p 1 6 → p 3 6 → p 3 4 → p 4 5 → p 5 7 → False :=
  (h 1 6 3 4 5 7 (by decide)).1
theorem c2559 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 1 6 3 5 4 7 (by decide)).2
theorem c2560 : p 1 7 → p 1 6 → p 3 6 → p 3 5 → p 4 5 → p 4 7 → False :=
  (h 1 6 3 5 4 7 (by decide)).1
theorem c2561 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 3 4 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 1 6 4 3 5 7 (by decide)).2
theorem c2562 : p 1 7 → p 1 6 → p 4 6 → p 3 4 → p 3 5 → p 5 7 → False :=
  (h 1 6 4 3 5 7 (by decide)).1
theorem c2563 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 1 6 4 5 3 7 (by decide)).2
theorem c2564 : p 1 7 → p 1 6 → p 4 6 → p 4 5 → p 3 5 → p 3 7 → False :=
  (h 1 6 4 5 3 7 (by decide)).1
theorem c2565 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 4 → ¬ p 4 7 → False :=
  (h 1 6 5 3 4 7 (by decide)).2
theorem c2566 : p 1 7 → p 1 6 → p 5 6 → p 3 5 → p 3 4 → p 4 7 → False :=
  (h 1 6 5 3 4 7 (by decide)).1
theorem c2567 : ¬ p 1 7 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 3 4 → ¬ p 3 7 → False :=
  (h 1 6 5 4 3 7 (by decide)).2
theorem c2568 : p 1 7 → p 1 6 → p 5 6 → p 4 5 → p 3 4 → p 3 7 → False :=
  (h 1 6 5 4 3 7 (by decide)).1
theorem c2569 : ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 2 3 4 6 5 7 (by decide)).2
theorem c2570 : p 2 7 → p 2 3 → p 3 4 → p 4 6 → p 5 6 → p 5 7 → False :=
  (h 2 3 4 6 5 7 (by decide)).1
theorem c2571 : ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 4 → ¬ p 4 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 2 3 4 7 5 6 (by decide)).2
theorem c2572 : p 2 6 → p 2 3 → p 3 4 → p 4 7 → p 5 7 → p 5 6 → False :=
  (h 2 3 4 7 5 6 (by decide)).1
theorem c2573 : ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 6 → ¬ p 4 6 → ¬ p 4 7 → False :=
  (h 2 3 5 6 4 7 (by decide)).2
theorem c2574 : p 2 7 → p 2 3 → p 3 5 → p 5 6 → p 4 6 → p 4 7 → False :=
  (h 2 3 5 6 4 7 (by decide)).1
theorem c2575 : ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 4 7 → ¬ p 4 6 → False :=
  (h 2 3 5 7 4 6 (by decide)).2
theorem c2576 : p 2 6 → p 2 3 → p 3 5 → p 5 7 → p 4 7 → p 4 6 → False :=
  (h 2 3 5 7 4 6 (by decide)).1
theorem c2577 : ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 5 → ¬ p 5 7 → False :=
  (h 2 3 6 4 5 7 (by decide)).2
theorem c2578 : p 2 7 → p 2 3 → p 3 6 → p 4 6 → p 4 5 → p 5 7 → False :=
  (h 2 3 6 4 5 7 (by decide)).1
theorem c2579 : ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 4 6 → ¬ p 4 7 → ¬ p 5 7 → False :=
  (h 2 3 6 4 7 5 (by decide)).2
theorem c2580 : p 2 5 → p 2 3 → p 3 6 → p 4 6 → p 4 7 → p 5 7 → False :=
  (h 2 3 6 4 7 5 (by decide)).1
theorem c2581 : ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 4 5 → ¬ p 4 7 → False :=
  (h 2 3 6 5 4 7 (by decide)).2
theorem c2582 : p 2 7 → p 2 3 → p 3 6 → p 5 6 → p 4 5 → p 4 7 → False :=
  (h 2 3 6 5 4 7 (by decide)).1
theorem c2583 : ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → ¬ p 4 7 → False :=
  (h 2 3 6 5 7 4 (by decide)).2
theorem c2584 : p 2 4 → p 2 3 → p 3 6 → p 5 6 → p 5 7 → p 4 7 → False :=
  (h 2 3 6 5 7 4 (by decide)).1
theorem c2585 : ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 5 → ¬ p 5 6 → False :=
  (h 2 3 7 4 5 6 (by decide)).2
theorem c2586 : p 2 6 → p 2 3 → p 3 7 → p 4 7 → p 4 5 → p 5 6 → False :=
  (h 2 3 7 4 5 6 (by decide)).1
theorem c2587 : ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 4 7 → ¬ p 4 6 → ¬ p 5 6 → False :=
  (h 2 3 7 4 6 5 (by decide)).2
theorem c2588 : p 2 5 → p 2 3 → p 3 7 → p 4 7 → p 4 6 → p 5 6 → False :=
  (h 2 3 7 4 6 5 (by decide)).1
theorem c2589 : ¬ p 2 6 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 4 5 → ¬ p 4 6 → False :=
  (h 2 3 7 5 4 6 (by decide)).2
theorem c2590 : p 2 6 → p 2 3 → p 3 7 → p 5 7 → p 4 5 → p 4 6 → False :=
  (h 2 3 7 5 4 6 (by decide)).1
theorem c2591 : ¬ p 2 4 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → ¬ p 4 6 → False :=
  (h 2 3 7 5 6 4 (by decide)).2
theorem c2592 : p 2 4 → p 2 3 → p 3 7 → p 5 7 → p 5 6 → p 4 6 → False :=
  (h 2 3 7 5 6 4 (by decide)).1
theorem c2593 : ¬ p 2 7 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 6 → ¬ p 5 6 → ¬ p 5 7 → False :=
  (h 2 4 3 6 5 7 (by decide)).2
theorem c2594 : p 2 7 → p 2 4 → p 3 4 → p 3 6 → p 5 6 → p 5 7 → False :=
  (h 2 4 3 6 5 7 (by decide)).1
theorem c2595 : ¬ p 2 6 → ¬ p 2 4 → ¬ p 3 4 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 5 6 → False :=
  (h 2 4 3 7 5 6 (by decide)).2
theorem c2596 : p 2 6 → p 2 4 → p 3 4 → p 3 7 → p 5 7 → p 5 6 → False :=
  (h 2 4 3 7 5 6 (by decide)).1
theorem c2597 : ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 2 4 5 6 3 7 (by decide)).2
theorem c2598 : p 2 7 → p 2 4 → p 4 5 → p 5 6 → p 3 6 → p 3 7 → False :=
  (h 2 4 5 6 3 7 (by decide)).1
theorem c2599 : ¬ p 2 6 → ¬ p 2 4 → ¬ p 4 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 2 4 5 7 3 6 (by decide)).2
theorem c2600 : p 2 6 → p 2 4 → p 4 5 → p 5 7 → p 3 7 → p 3 6 → False :=
  (h 2 4 5 7 3 6 (by decide)).1
theorem c2601 : ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 2 4 6 3 5 7 (by decide)).2
theorem c2602 : p 2 7 → p 2 4 → p 4 6 → p 3 6 → p 3 5 → p 5 7 → False :=
  (h 2 4 6 3 5 7 (by decide)).1
theorem c2603 : ¬ p 2 5 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 3 6 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 2 4 6 3 7 5 (by decide)).2
theorem c2604 : p 2 5 → p 2 4 → p 4 6 → p 3 6 → p 3 7 → p 5 7 → False :=
  (h 2 4 6 3 7 5 (by decide)).1
theorem c2605 : ¬ p 2 7 → ¬ p 2 4 → ¬ p 4 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 2 4 6 5 3 7 (by decide)).2
end A5.SixCert
