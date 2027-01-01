import A5Cert01
namespace A5.SixCert
variable {p : I → I → Prop} (h : NoHex p)
include h
theorem c404 : p 0 2 → p 0 1 → p 1 6 → p 3 6 → p 3 5 → p 2 5 → False :=
  (h 0 1 6 3 5 2 (by decide)).1
theorem c405 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 2 5 → ¬ p 2 3 → False :=
  (h 0 1 6 5 2 3 (by decide)).2
theorem c406 : p 0 3 → p 0 1 → p 1 6 → p 5 6 → p 2 5 → p 2 3 → False :=
  (h 0 1 6 5 2 3 (by decide)).1
theorem c407 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → ¬ p 2 3 → False :=
  (h 0 1 6 5 3 2 (by decide)).2
theorem c408 : p 0 2 → p 0 1 → p 1 6 → p 5 6 → p 3 5 → p 2 3 → False :=
  (h 0 1 6 5 3 2 (by decide)).1
theorem c409 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 6 → False :=
  (h 0 2 1 3 5 6 (by decide)).2
theorem c410 : p 0 6 → p 0 2 → p 1 2 → p 1 3 → p 3 5 → p 5 6 → False :=
  (h 0 2 1 3 5 6 (by decide)).1
theorem c411 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 6 → ¬ p 5 6 → False :=
  (h 0 2 1 3 6 5 (by decide)).2
theorem c412 : p 0 5 → p 0 2 → p 1 2 → p 1 3 → p 3 6 → p 5 6 → False :=
  (h 0 2 1 3 6 5 (by decide)).1
theorem c413 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 6 → False :=
  (h 0 2 1 5 3 6 (by decide)).2
theorem c414 : p 0 6 → p 0 2 → p 1 2 → p 1 5 → p 3 5 → p 3 6 → False :=
  (h 0 2 1 5 3 6 (by decide)).1
theorem c415 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 6 → ¬ p 3 6 → False :=
  (h 0 2 1 5 6 3 (by decide)).2
theorem c416 : p 0 3 → p 0 2 → p 1 2 → p 1 5 → p 5 6 → p 3 6 → False :=
  (h 0 2 1 5 6 3 (by decide)).1
theorem c417 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 3 6 → ¬ p 3 5 → False :=
  (h 0 2 1 6 3 5 (by decide)).2
theorem c418 : p 0 5 → p 0 2 → p 1 2 → p 1 6 → p 3 6 → p 3 5 → False :=
  (h 0 2 1 6 3 5 (by decide)).1
theorem c419 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 5 6 → ¬ p 3 5 → False :=
  (h 0 2 1 6 5 3 (by decide)).2
theorem c420 : p 0 3 → p 0 2 → p 1 2 → p 1 6 → p 5 6 → p 3 5 → False :=
  (h 0 2 1 6 5 3 (by decide)).1
theorem c421 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 2 3 1 5 6 (by decide)).2
theorem c422 : p 0 6 → p 0 2 → p 2 3 → p 1 3 → p 1 5 → p 5 6 → False :=
  (h 0 2 3 1 5 6 (by decide)).1
theorem c423 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 2 3 1 6 5 (by decide)).2
theorem c424 : p 0 5 → p 0 2 → p 2 3 → p 1 3 → p 1 6 → p 5 6 → False :=
  (h 0 2 3 1 6 5 (by decide)).1
theorem c425 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 2 3 5 1 6 (by decide)).2
theorem c426 : p 0 6 → p 0 2 → p 2 3 → p 3 5 → p 1 5 → p 1 6 → False :=
  (h 0 2 3 5 1 6 (by decide)).1
theorem c427 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 2 3 6 1 5 (by decide)).2
theorem c428 : p 0 5 → p 0 2 → p 2 3 → p 3 6 → p 1 6 → p 1 5 → False :=
  (h 0 2 3 6 1 5 (by decide)).1
theorem c429 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 2 5 1 3 6 (by decide)).2
theorem c430 : p 0 6 → p 0 2 → p 2 5 → p 1 5 → p 1 3 → p 3 6 → False :=
  (h 0 2 5 1 3 6 (by decide)).1
theorem c431 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 6 → ¬ p 3 6 → False :=
  (h 0 2 5 1 6 3 (by decide)).2
theorem c432 : p 0 3 → p 0 2 → p 2 5 → p 1 5 → p 1 6 → p 3 6 → False :=
  (h 0 2 5 1 6 3 (by decide)).1
theorem c433 : ¬ p 0 6 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 2 5 3 1 6 (by decide)).2
theorem c434 : p 0 6 → p 0 2 → p 2 5 → p 3 5 → p 1 3 → p 1 6 → False :=
  (h 0 2 5 3 1 6 (by decide)).1
theorem c435 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 6 → ¬ p 1 6 → ¬ p 1 3 → False :=
  (h 0 2 5 6 1 3 (by decide)).2
theorem c436 : p 0 3 → p 0 2 → p 2 5 → p 5 6 → p 1 6 → p 1 3 → False :=
  (h 0 2 5 6 1 3 (by decide)).1
theorem c437 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 2 6 1 3 5 (by decide)).2
theorem c438 : p 0 5 → p 0 2 → p 2 6 → p 1 6 → p 1 3 → p 3 5 → False :=
  (h 0 2 6 1 3 5 (by decide)).1
theorem c439 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 5 → ¬ p 3 5 → False :=
  (h 0 2 6 1 5 3 (by decide)).2
theorem c440 : p 0 3 → p 0 2 → p 2 6 → p 1 6 → p 1 5 → p 3 5 → False :=
  (h 0 2 6 1 5 3 (by decide)).1
theorem c441 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 2 6 3 1 5 (by decide)).2
theorem c442 : p 0 5 → p 0 2 → p 2 6 → p 3 6 → p 1 3 → p 1 5 → False :=
  (h 0 2 6 3 1 5 (by decide)).1
theorem c443 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 6 → ¬ p 5 6 → ¬ p 1 5 → ¬ p 1 3 → False :=
  (h 0 2 6 5 1 3 (by decide)).2
theorem c444 : p 0 3 → p 0 2 → p 2 6 → p 5 6 → p 1 5 → p 1 3 → False :=
  (h 0 2 6 5 1 3 (by decide)).1
theorem c445 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 6 → False :=
  (h 0 3 1 2 5 6 (by decide)).2
theorem c446 : p 0 6 → p 0 3 → p 1 3 → p 1 2 → p 2 5 → p 5 6 → False :=
  (h 0 3 1 2 5 6 (by decide)).1
theorem c447 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 5 6 → False :=
  (h 0 3 1 2 6 5 (by decide)).2
theorem c448 : p 0 5 → p 0 3 → p 1 3 → p 1 2 → p 2 6 → p 5 6 → False :=
  (h 0 3 1 2 6 5 (by decide)).1
theorem c449 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 6 → False :=
  (h 0 3 1 5 2 6 (by decide)).2
theorem c450 : p 0 6 → p 0 3 → p 1 3 → p 1 5 → p 2 5 → p 2 6 → False :=
  (h 0 3 1 5 2 6 (by decide)).1
theorem c451 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 6 → ¬ p 2 6 → ¬ p 2 5 → False :=
  (h 0 3 1 6 2 5 (by decide)).2
theorem c452 : p 0 5 → p 0 3 → p 1 3 → p 1 6 → p 2 6 → p 2 5 → False :=
  (h 0 3 1 6 2 5 (by decide)).1
theorem c453 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 6 → False :=
  (h 0 3 2 1 5 6 (by decide)).2
theorem c454 : p 0 6 → p 0 3 → p 2 3 → p 1 2 → p 1 5 → p 5 6 → False :=
  (h 0 3 2 1 5 6 (by decide)).1
theorem c455 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 6 → ¬ p 5 6 → False :=
  (h 0 3 2 1 6 5 (by decide)).2
theorem c456 : p 0 5 → p 0 3 → p 2 3 → p 1 2 → p 1 6 → p 5 6 → False :=
  (h 0 3 2 1 6 5 (by decide)).1
theorem c457 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 6 → False :=
  (h 0 3 2 5 1 6 (by decide)).2
theorem c458 : p 0 6 → p 0 3 → p 2 3 → p 2 5 → p 1 5 → p 1 6 → False :=
  (h 0 3 2 5 1 6 (by decide)).1
theorem c459 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 6 → ¬ p 1 6 → ¬ p 1 5 → False :=
  (h 0 3 2 6 1 5 (by decide)).2
theorem c460 : p 0 5 → p 0 3 → p 2 3 → p 2 6 → p 1 6 → p 1 5 → False :=
  (h 0 3 2 6 1 5 (by decide)).1
theorem c461 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 3 5 1 2 6 (by decide)).2
theorem c462 : p 0 6 → p 0 3 → p 3 5 → p 1 5 → p 1 2 → p 2 6 → False :=
  (h 0 3 5 1 2 6 (by decide)).1
theorem c463 : ¬ p 0 6 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 3 5 2 1 6 (by decide)).2
theorem c464 : p 0 6 → p 0 3 → p 3 5 → p 2 5 → p 1 2 → p 1 6 → False :=
  (h 0 3 5 2 1 6 (by decide)).1
theorem c465 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 1 6 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 3 6 1 2 5 (by decide)).2
theorem c466 : p 0 5 → p 0 3 → p 3 6 → p 1 6 → p 1 2 → p 2 5 → False :=
  (h 0 3 6 1 2 5 (by decide)).1
theorem c467 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 6 → ¬ p 2 6 → ¬ p 1 2 → ¬ p 1 5 → False :=
  (h 0 3 6 2 1 5 (by decide)).2
theorem c468 : p 0 5 → p 0 3 → p 3 6 → p 2 6 → p 1 2 → p 1 5 → False :=
  (h 0 3 6 2 1 5 (by decide)).1
theorem c470 : p 0 6 → p 0 5 → p 1 5 → p 1 2 → p 2 3 → p 3 6 → False :=
  (h 0 5 1 2 3 6 (by decide)).1
theorem c471 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 6 → False :=
  (h 0 5 1 3 2 6 (by decide)).2
theorem c472 : p 0 6 → p 0 5 → p 1 5 → p 1 3 → p 2 3 → p 2 6 → False :=
  (h 0 5 1 3 2 6 (by decide)).1
theorem c473 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 6 → False :=
  (h 0 5 2 1 3 6 (by decide)).2
theorem c474 : p 0 6 → p 0 5 → p 2 5 → p 1 2 → p 1 3 → p 3 6 → False :=
  (h 0 5 2 1 3 6 (by decide)).1
theorem c475 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 6 → False :=
  (h 0 5 2 3 1 6 (by decide)).2
theorem c476 : p 0 6 → p 0 5 → p 2 5 → p 2 3 → p 1 3 → p 1 6 → False :=
  (h 0 5 2 3 1 6 (by decide)).1
theorem c477 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 6 → False :=
  (h 0 5 3 1 2 6 (by decide)).2
theorem c478 : p 0 6 → p 0 5 → p 3 5 → p 1 3 → p 1 2 → p 2 6 → False :=
  (h 0 5 3 1 2 6 (by decide)).1
theorem c479 : ¬ p 0 6 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 6 → False :=
  (h 0 5 3 2 1 6 (by decide)).2
theorem c480 : p 0 6 → p 0 5 → p 3 5 → p 2 3 → p 1 2 → p 1 6 → False :=
  (h 0 5 3 2 1 6 (by decide)).1
theorem c481 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 1 2 3 5 7 (by decide)).2
theorem c482 : p 0 7 → p 0 1 → p 1 2 → p 2 3 → p 3 5 → p 5 7 → False :=
  (h 0 1 2 3 5 7 (by decide)).1
theorem c483 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 1 2 3 7 5 (by decide)).2
theorem c484 : p 0 5 → p 0 1 → p 1 2 → p 2 3 → p 3 7 → p 5 7 → False :=
  (h 0 1 2 3 7 5 (by decide)).1
theorem c485 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 1 2 5 3 7 (by decide)).2
theorem c486 : p 0 7 → p 0 1 → p 1 2 → p 2 5 → p 3 5 → p 3 7 → False :=
  (h 0 1 2 5 3 7 (by decide)).1
theorem c487 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 1 2 5 7 3 (by decide)).2
theorem c488 : p 0 3 → p 0 1 → p 1 2 → p 2 5 → p 5 7 → p 3 7 → False :=
  (h 0 1 2 5 7 3 (by decide)).1
theorem c489 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 1 2 7 3 5 (by decide)).2
theorem c490 : p 0 5 → p 0 1 → p 1 2 → p 2 7 → p 3 7 → p 3 5 → False :=
  (h 0 1 2 7 3 5 (by decide)).1
theorem c491 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 3 5 → False :=
  (h 0 1 2 7 5 3 (by decide)).2
theorem c492 : p 0 3 → p 0 1 → p 1 2 → p 2 7 → p 5 7 → p 3 5 → False :=
  (h 0 1 2 7 5 3 (by decide)).1
theorem c493 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 1 3 2 5 7 (by decide)).2
theorem c494 : p 0 7 → p 0 1 → p 1 3 → p 2 3 → p 2 5 → p 5 7 → False :=
  (h 0 1 3 2 5 7 (by decide)).1
theorem c495 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 1 3 2 7 5 (by decide)).2
theorem c496 : p 0 5 → p 0 1 → p 1 3 → p 2 3 → p 2 7 → p 5 7 → False :=
  (h 0 1 3 2 7 5 (by decide)).1
theorem c497 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 1 3 5 2 7 (by decide)).2
theorem c498 : p 0 7 → p 0 1 → p 1 3 → p 3 5 → p 2 5 → p 2 7 → False :=
  (h 0 1 3 5 2 7 (by decide)).1
theorem c499 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → ¬ p 2 7 → False :=
  (h 0 1 3 5 7 2 (by decide)).2
theorem c500 : p 0 2 → p 0 1 → p 1 3 → p 3 5 → p 5 7 → p 2 7 → False :=
  (h 0 1 3 5 7 2 (by decide)).1
theorem c501 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 1 3 7 2 5 (by decide)).2
theorem c502 : p 0 5 → p 0 1 → p 1 3 → p 3 7 → p 2 7 → p 2 5 → False :=
  (h 0 1 3 7 2 5 (by decide)).1
theorem c503 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → ¬ p 2 5 → False :=
  (h 0 1 3 7 5 2 (by decide)).2
theorem c504 : p 0 2 → p 0 1 → p 1 3 → p 3 7 → p 5 7 → p 2 5 → False :=
  (h 0 1 3 7 5 2 (by decide)).1
theorem c505 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 1 5 2 3 7 (by decide)).2
theorem c506 : p 0 7 → p 0 1 → p 1 5 → p 2 5 → p 2 3 → p 3 7 → False :=
  (h 0 1 5 2 3 7 (by decide)).1
theorem c507 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → ¬ p 3 7 → False :=
  (h 0 1 5 2 7 3 (by decide)).2
theorem c508 : p 0 3 → p 0 1 → p 1 5 → p 2 5 → p 2 7 → p 3 7 → False :=
  (h 0 1 5 2 7 3 (by decide)).1
theorem c509 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 1 5 3 2 7 (by decide)).2
theorem c510 : p 0 7 → p 0 1 → p 1 5 → p 3 5 → p 2 3 → p 2 7 → False :=
  (h 0 1 5 3 2 7 (by decide)).1
theorem c511 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → ¬ p 2 7 → False :=
  (h 0 1 5 3 7 2 (by decide)).2
theorem c512 : p 0 2 → p 0 1 → p 1 5 → p 3 5 → p 3 7 → p 2 7 → False :=
  (h 0 1 5 3 7 2 (by decide)).1
theorem c513 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 2 7 → ¬ p 2 3 → False :=
  (h 0 1 5 7 2 3 (by decide)).2
theorem c514 : p 0 3 → p 0 1 → p 1 5 → p 5 7 → p 2 7 → p 2 3 → False :=
  (h 0 1 5 7 2 3 (by decide)).1
theorem c515 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → ¬ p 2 3 → False :=
  (h 0 1 5 7 3 2 (by decide)).2
theorem c516 : p 0 2 → p 0 1 → p 1 5 → p 5 7 → p 3 7 → p 2 3 → False :=
  (h 0 1 5 7 3 2 (by decide)).1
theorem c517 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 3 → ¬ p 3 5 → False :=
  (h 0 1 7 2 3 5 (by decide)).2
theorem c518 : p 0 5 → p 0 1 → p 1 7 → p 2 7 → p 2 3 → p 3 5 → False :=
  (h 0 1 7 2 3 5 (by decide)).1
theorem c519 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 5 → ¬ p 3 5 → False :=
  (h 0 1 7 2 5 3 (by decide)).2
theorem c520 : p 0 3 → p 0 1 → p 1 7 → p 2 7 → p 2 5 → p 3 5 → False :=
  (h 0 1 7 2 5 3 (by decide)).1
theorem c521 : ¬ p 0 5 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 2 3 → ¬ p 2 5 → False :=
  (h 0 1 7 3 2 5 (by decide)).2
theorem c522 : p 0 5 → p 0 1 → p 1 7 → p 3 7 → p 2 3 → p 2 5 → False :=
  (h 0 1 7 3 2 5 (by decide)).1
theorem c523 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 5 → ¬ p 2 5 → False :=
  (h 0 1 7 3 5 2 (by decide)).2
theorem c524 : p 0 2 → p 0 1 → p 1 7 → p 3 7 → p 3 5 → p 2 5 → False :=
  (h 0 1 7 3 5 2 (by decide)).1
theorem c525 : ¬ p 0 3 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 2 5 → ¬ p 2 3 → False :=
  (h 0 1 7 5 2 3 (by decide)).2
theorem c526 : p 0 3 → p 0 1 → p 1 7 → p 5 7 → p 2 5 → p 2 3 → False :=
  (h 0 1 7 5 2 3 (by decide)).1
theorem c527 : ¬ p 0 2 → ¬ p 0 1 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 3 5 → ¬ p 2 3 → False :=
  (h 0 1 7 5 3 2 (by decide)).2
theorem c528 : p 0 2 → p 0 1 → p 1 7 → p 5 7 → p 3 5 → p 2 3 → False :=
  (h 0 1 7 5 3 2 (by decide)).1
theorem c529 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 5 → ¬ p 5 7 → False :=
  (h 0 2 1 3 5 7 (by decide)).2
theorem c530 : p 0 7 → p 0 2 → p 1 2 → p 1 3 → p 3 5 → p 5 7 → False :=
  (h 0 2 1 3 5 7 (by decide)).1
theorem c531 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 7 → ¬ p 5 7 → False :=
  (h 0 2 1 3 7 5 (by decide)).2
theorem c532 : p 0 5 → p 0 2 → p 1 2 → p 1 3 → p 3 7 → p 5 7 → False :=
  (h 0 2 1 3 7 5 (by decide)).1
theorem c533 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 3 5 → ¬ p 3 7 → False :=
  (h 0 2 1 5 3 7 (by decide)).2
theorem c534 : p 0 7 → p 0 2 → p 1 2 → p 1 5 → p 3 5 → p 3 7 → False :=
  (h 0 2 1 5 3 7 (by decide)).1
theorem c535 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 7 → ¬ p 3 7 → False :=
  (h 0 2 1 5 7 3 (by decide)).2
theorem c536 : p 0 3 → p 0 2 → p 1 2 → p 1 5 → p 5 7 → p 3 7 → False :=
  (h 0 2 1 5 7 3 (by decide)).1
theorem c537 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 3 7 → ¬ p 3 5 → False :=
  (h 0 2 1 7 3 5 (by decide)).2
theorem c538 : p 0 5 → p 0 2 → p 1 2 → p 1 7 → p 3 7 → p 3 5 → False :=
  (h 0 2 1 7 3 5 (by decide)).1
theorem c539 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 5 7 → ¬ p 3 5 → False :=
  (h 0 2 1 7 5 3 (by decide)).2
theorem c540 : p 0 3 → p 0 2 → p 1 2 → p 1 7 → p 5 7 → p 3 5 → False :=
  (h 0 2 1 7 5 3 (by decide)).1
theorem c541 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 2 3 1 5 7 (by decide)).2
theorem c542 : p 0 7 → p 0 2 → p 2 3 → p 1 3 → p 1 5 → p 5 7 → False :=
  (h 0 2 3 1 5 7 (by decide)).1
theorem c543 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 2 3 1 7 5 (by decide)).2
theorem c544 : p 0 5 → p 0 2 → p 2 3 → p 1 3 → p 1 7 → p 5 7 → False :=
  (h 0 2 3 1 7 5 (by decide)).1
theorem c545 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 2 3 5 1 7 (by decide)).2
theorem c546 : p 0 7 → p 0 2 → p 2 3 → p 3 5 → p 1 5 → p 1 7 → False :=
  (h 0 2 3 5 1 7 (by decide)).1
theorem c547 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 2 3 7 1 5 (by decide)).2
theorem c548 : p 0 5 → p 0 2 → p 2 3 → p 3 7 → p 1 7 → p 1 5 → False :=
  (h 0 2 3 7 1 5 (by decide)).1
theorem c549 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 2 5 1 3 7 (by decide)).2
theorem c550 : p 0 7 → p 0 2 → p 2 5 → p 1 5 → p 1 3 → p 3 7 → False :=
  (h 0 2 5 1 3 7 (by decide)).1
theorem c551 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 7 → ¬ p 3 7 → False :=
  (h 0 2 5 1 7 3 (by decide)).2
theorem c552 : p 0 3 → p 0 2 → p 2 5 → p 1 5 → p 1 7 → p 3 7 → False :=
  (h 0 2 5 1 7 3 (by decide)).1
theorem c553 : ¬ p 0 7 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 2 5 3 1 7 (by decide)).2
theorem c554 : p 0 7 → p 0 2 → p 2 5 → p 3 5 → p 1 3 → p 1 7 → False :=
  (h 0 2 5 3 1 7 (by decide)).1
theorem c555 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 5 → ¬ p 5 7 → ¬ p 1 7 → ¬ p 1 3 → False :=
  (h 0 2 5 7 1 3 (by decide)).2
theorem c556 : p 0 3 → p 0 2 → p 2 5 → p 5 7 → p 1 7 → p 1 3 → False :=
  (h 0 2 5 7 1 3 (by decide)).1
theorem c557 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 3 → ¬ p 3 5 → False :=
  (h 0 2 7 1 3 5 (by decide)).2
theorem c558 : p 0 5 → p 0 2 → p 2 7 → p 1 7 → p 1 3 → p 3 5 → False :=
  (h 0 2 7 1 3 5 (by decide)).1
theorem c559 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 5 → ¬ p 3 5 → False :=
  (h 0 2 7 1 5 3 (by decide)).2
theorem c560 : p 0 3 → p 0 2 → p 2 7 → p 1 7 → p 1 5 → p 3 5 → False :=
  (h 0 2 7 1 5 3 (by decide)).1
theorem c561 : ¬ p 0 5 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 1 3 → ¬ p 1 5 → False :=
  (h 0 2 7 3 1 5 (by decide)).2
theorem c562 : p 0 5 → p 0 2 → p 2 7 → p 3 7 → p 1 3 → p 1 5 → False :=
  (h 0 2 7 3 1 5 (by decide)).1
theorem c563 : ¬ p 0 3 → ¬ p 0 2 → ¬ p 2 7 → ¬ p 5 7 → ¬ p 1 5 → ¬ p 1 3 → False :=
  (h 0 2 7 5 1 3 (by decide)).2
theorem c564 : p 0 3 → p 0 2 → p 2 7 → p 5 7 → p 1 5 → p 1 3 → False :=
  (h 0 2 7 5 1 3 (by decide)).1
theorem c565 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 5 → ¬ p 5 7 → False :=
  (h 0 3 1 2 5 7 (by decide)).2
theorem c566 : p 0 7 → p 0 3 → p 1 3 → p 1 2 → p 2 5 → p 5 7 → False :=
  (h 0 3 1 2 5 7 (by decide)).1
theorem c567 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 5 7 → False :=
  (h 0 3 1 2 7 5 (by decide)).2
theorem c568 : p 0 5 → p 0 3 → p 1 3 → p 1 2 → p 2 7 → p 5 7 → False :=
  (h 0 3 1 2 7 5 (by decide)).1
theorem c569 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 5 → ¬ p 2 5 → ¬ p 2 7 → False :=
  (h 0 3 1 5 2 7 (by decide)).2
theorem c570 : p 0 7 → p 0 3 → p 1 3 → p 1 5 → p 2 5 → p 2 7 → False :=
  (h 0 3 1 5 2 7 (by decide)).1
theorem c571 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 1 3 → ¬ p 1 7 → ¬ p 2 7 → ¬ p 2 5 → False :=
  (h 0 3 1 7 2 5 (by decide)).2
theorem c572 : p 0 5 → p 0 3 → p 1 3 → p 1 7 → p 2 7 → p 2 5 → False :=
  (h 0 3 1 7 2 5 (by decide)).1
theorem c573 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 5 → ¬ p 5 7 → False :=
  (h 0 3 2 1 5 7 (by decide)).2
theorem c574 : p 0 7 → p 0 3 → p 2 3 → p 1 2 → p 1 5 → p 5 7 → False :=
  (h 0 3 2 1 5 7 (by decide)).1
theorem c575 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 7 → ¬ p 5 7 → False :=
  (h 0 3 2 1 7 5 (by decide)).2
theorem c576 : p 0 5 → p 0 3 → p 2 3 → p 1 2 → p 1 7 → p 5 7 → False :=
  (h 0 3 2 1 7 5 (by decide)).1
theorem c577 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 5 → ¬ p 1 5 → ¬ p 1 7 → False :=
  (h 0 3 2 5 1 7 (by decide)).2
theorem c578 : p 0 7 → p 0 3 → p 2 3 → p 2 5 → p 1 5 → p 1 7 → False :=
  (h 0 3 2 5 1 7 (by decide)).1
theorem c579 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 2 3 → ¬ p 2 7 → ¬ p 1 7 → ¬ p 1 5 → False :=
  (h 0 3 2 7 1 5 (by decide)).2
theorem c580 : p 0 5 → p 0 3 → p 2 3 → p 2 7 → p 1 7 → p 1 5 → False :=
  (h 0 3 2 7 1 5 (by decide)).1
theorem c581 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 3 5 1 2 7 (by decide)).2
theorem c582 : p 0 7 → p 0 3 → p 3 5 → p 1 5 → p 1 2 → p 2 7 → False :=
  (h 0 3 5 1 2 7 (by decide)).1
theorem c583 : ¬ p 0 7 → ¬ p 0 3 → ¬ p 3 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 3 5 2 1 7 (by decide)).2
theorem c584 : p 0 7 → p 0 3 → p 3 5 → p 2 5 → p 1 2 → p 1 7 → False :=
  (h 0 3 5 2 1 7 (by decide)).1
theorem c585 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 1 7 → ¬ p 1 2 → ¬ p 2 5 → False :=
  (h 0 3 7 1 2 5 (by decide)).2
theorem c586 : p 0 5 → p 0 3 → p 3 7 → p 1 7 → p 1 2 → p 2 5 → False :=
  (h 0 3 7 1 2 5 (by decide)).1
theorem c587 : ¬ p 0 5 → ¬ p 0 3 → ¬ p 3 7 → ¬ p 2 7 → ¬ p 1 2 → ¬ p 1 5 → False :=
  (h 0 3 7 2 1 5 (by decide)).2
theorem c588 : p 0 5 → p 0 3 → p 3 7 → p 2 7 → p 1 2 → p 1 5 → False :=
  (h 0 3 7 2 1 5 (by decide)).1
theorem c589 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 2 → ¬ p 2 3 → ¬ p 3 7 → False :=
  (h 0 5 1 2 3 7 (by decide)).2
theorem c590 : p 0 7 → p 0 5 → p 1 5 → p 1 2 → p 2 3 → p 3 7 → False :=
  (h 0 5 1 2 3 7 (by decide)).1
theorem c591 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 1 5 → ¬ p 1 3 → ¬ p 2 3 → ¬ p 2 7 → False :=
  (h 0 5 1 3 2 7 (by decide)).2
theorem c592 : p 0 7 → p 0 5 → p 1 5 → p 1 3 → p 2 3 → p 2 7 → False :=
  (h 0 5 1 3 2 7 (by decide)).1
theorem c593 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 1 2 → ¬ p 1 3 → ¬ p 3 7 → False :=
  (h 0 5 2 1 3 7 (by decide)).2
theorem c594 : p 0 7 → p 0 5 → p 2 5 → p 1 2 → p 1 3 → p 3 7 → False :=
  (h 0 5 2 1 3 7 (by decide)).1
theorem c595 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 2 5 → ¬ p 2 3 → ¬ p 1 3 → ¬ p 1 7 → False :=
  (h 0 5 2 3 1 7 (by decide)).2
theorem c596 : p 0 7 → p 0 5 → p 2 5 → p 2 3 → p 1 3 → p 1 7 → False :=
  (h 0 5 2 3 1 7 (by decide)).1
theorem c597 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 1 3 → ¬ p 1 2 → ¬ p 2 7 → False :=
  (h 0 5 3 1 2 7 (by decide)).2
theorem c598 : p 0 7 → p 0 5 → p 3 5 → p 1 3 → p 1 2 → p 2 7 → False :=
  (h 0 5 3 1 2 7 (by decide)).1
theorem c599 : ¬ p 0 7 → ¬ p 0 5 → ¬ p 3 5 → ¬ p 2 3 → ¬ p 1 2 → ¬ p 1 7 → False :=
  (h 0 5 3 2 1 7 (by decide)).2
theorem c600 : p 0 7 → p 0 5 → p 3 5 → p 2 3 → p 1 2 → p 1 7 → False :=
  (h 0 5 3 2 1 7 (by decide)).1
theorem c601 : ¬ p 0 7 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 6 → ¬ p 3 6 → ¬ p 3 7 → False :=
  (h 0 1 2 6 3 7 (by decide)).2
theorem c602 : p 0 7 → p 0 1 → p 1 2 → p 2 6 → p 3 6 → p 3 7 → False :=
  (h 0 1 2 6 3 7 (by decide)).1
theorem c603 : ¬ p 0 6 → ¬ p 0 1 → ¬ p 1 2 → ¬ p 2 7 → ¬ p 3 7 → ¬ p 3 6 → False :=
  (h 0 1 2 7 3 6 (by decide)).2
theorem c604 : p 0 6 → p 0 1 → p 1 2 → p 2 7 → p 3 7 → p 3 6 → False :=
  (h 0 1 2 7 3 6 (by decide)).1
end A5.SixCert
