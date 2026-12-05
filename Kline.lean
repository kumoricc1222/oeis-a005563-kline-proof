import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases

/-!
# OEIS A005563 的 Kline 篩法猜想

`Ioc n (endpoint n)` 是兩端包含的整數區間 `[n+1, n(n+2)]`。
`sieved` 只用 2 到 n 的除數，按標準篩法保留質數。
-/

namespace KlineA005563

open Finset
open scoped Nat.Prime

def endpoint (n : ℕ) : ℕ := n * n + 2 * n

private theorem endpoint_mono : Monotone endpoint := by
  intro a b hab
  unfold endpoint
  gcongr

private theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ m.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m + 1 by omega)
    calc
      (m + 1) * 2 ^ (m + 1) = 2 * (m + 1) * 2 ^ m := by rw [pow_succ]; ring
      _ ≤ 2 * (2 * m + 1) * m.centralBinom := by gcongr; omega
      _ = (m + 1) * (m + 1).centralBinom := (Nat.succ_mul_centralBinom_succ m).symm

private theorem binomial_bound (m : ℕ) (hm : 0 < m) :
    2 ^ m ≤ (2 * m) ^ π (2 * m) := by
  apply (two_pow_le_centralBinom m).trans
  calc
    m.centralBinom = ∏ p ∈ range (2 * m + 1), p ^ m.centralBinom.factorization p :=
      (Nat.prod_pow_factorization_centralBinom m).symm
    _ = ∏ p ∈ (2 * m).primesLE, p ^ m.centralBinom.factorization p := by
      rw [Nat.primesLE_eq_filter_range, Finset.prod_filter_of_ne]
      intro p _ h
      by_contra hp
      exact h (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
    _ ≤ ∏ _p ∈ (2 * m).primesLE, (2 * m) := by
      apply Finset.prod_le_prod'
      intro p _
      exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * m) ^ π (2 * m) := by rw [prod_const, Nat.primesLE_card_eq_primeCounting]

private theorem endpoint_le_pow (n : ℕ) (hn : 64 ≤ n) : endpoint n ≤ 2 ^ (n / 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 67
    · calc
        endpoint n ≤ endpoint 67 := endpoint_mono h
        _ ≤ 2 ^ 16 := by decide
        _ ≤ 2 ^ (n / 4) := pow_le_pow_right₀ (by decide) (by omega)
    · let k := n - 4
      have hk : 64 ≤ k := by dsimp [k]; omega
      have hkn : n = k + 4 := by dsimp [k]; omega
      have hdiv : n / 4 = k / 4 + 1 := by omega
      have hmul := Nat.mul_le_mul_left k (show 8 ≤ k by omega)
      calc
        endpoint n = endpoint (k + 4) := by rw [← hkn]
        _ ≤ 2 * endpoint k := by unfold endpoint; nlinarith
        _ ≤ 2 * 2 ^ (k / 4) := Nat.mul_le_mul_left _ (ih k (by omega) hk)
        _ = 2 ^ (n / 4) := by rw [hdiv, pow_succ']

private theorem primeCounting_le_sub_one (n : ℕ) : π n ≤ n - 1 := by
  have hs : n.primesLE ⊆ Icc 2 n := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
  simpa [Nat.primesLE_card_eq_primeCounting] using card_le_card hs

private theorem large_prime_gap (n : ℕ) (hn : 64 ≤ n) :
    n + 1 ≤ π (endpoint n) - π n := by
  let x := endpoint n
  let m := x / 2
  have hx : 1 < x := by
    have hm := endpoint_mono (show 1 ≤ n by omega)
    exact lt_of_lt_of_le (show 1 < endpoint 1 by decide) hm
  have hm : 0 < m := by dsimp [m]; omega
  have hsize : 2 * m ≤ x := by dsimp [m]; omega
  have hbudget : (n / 4) * (2 * n) ≤ m := by
    have hmul := Nat.mul_le_mul_right n (show 4 * (n / 4) ≤ n by omega)
    have heq : 2 * ((n / 4) * (2 * n)) = (4 * (n / 4)) * n := by ring
    change (n / 4) * (2 * n) ≤ (n * n + 2 * n) / 2
    omega
  have hpowers : x ^ (2 * n) ≤ x ^ π x := calc
    x ^ (2 * n) ≤ (2 ^ (n / 4)) ^ (2 * n) :=
      pow_le_pow_left₀ (Nat.zero_le x) (endpoint_le_pow n hn) _
    _ = 2 ^ ((n / 4) * (2 * n)) := (pow_mul 2 (n / 4) (2 * n)).symm
    _ ≤ 2 ^ m := pow_le_pow_right₀ (by decide) hbudget
    _ ≤ (2 * m) ^ π (2 * m) := binomial_bound m hm
    _ ≤ x ^ π (2 * m) := pow_le_pow_left₀ (Nat.zero_le _) hsize _
    _ ≤ x ^ π x := pow_le_pow_right₀ (by omega) (Nat.monotone_primeCounting hsize)
  have hlarge : 2 * n ≤ π x := (pow_le_pow_iff_right₀ hx).mp hpowers
  have hsmall := primeCounting_le_sub_one n
  change n + 1 ≤ π x - π n
  omega

private theorem within_band {n a b cutoff : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    (hc : cutoff ≤ endpoint a) (hcount : b + 1 + π b ≤ π cutoff) :
    n + 1 ≤ π (endpoint n) - π n := by
  have hlow := Nat.monotone_primeCounting (hc.trans (endpoint_mono ha))
  have hhigh := Nat.monotone_primeCounting hb
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem prime_gap (n : ℕ) (hn : 1 ≤ n) : n + 1 ≤ π (endpoint n) - π n := by
  by_cases hlarge : 64 ≤ n
  · exact large_prime_gap n hlarge
  by_cases hsmall : n < 8
  · interval_cases n <;> decide +kernel
  by_cases hmid : n < 16
  · exact within_band (a := 8) (b := 15) (cutoff := 80)
      (by omega) (by omega) (by decide) (by decide +kernel)
  by_cases hmid : n < 32
  · exact within_band (a := 16) (b := 31) (cutoff := 288)
      (by omega) (by omega) (by decide) (by decide +kernel)
  · exact within_band (a := 32) (b := 63) (cutoff := 512)
      (by omega) (by omega) (by decide) (by decide +kernel)

def sieved (n : ℕ) : Finset ℕ :=
  letI (m : ℕ) : Decidable (∃ d ∈ Icc 2 n, d ∣ m) :=
    Finset.decidableExistsAndFinset (s := Icc 2 n) (p := fun d => d ∣ m)
  (Ioc n (endpoint n)).filter fun m => ∃ d ∈ Icc 2 n, d ∣ m

private theorem sieved_eq_nonprimes (n : ℕ) (hn : 1 ≤ n) :
    sieved n = (Ioc n (endpoint n)).filter (fun m => ¬ m.Prime) := by
  ext m
  simp only [sieved, mem_filter, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hnm, hmx⟩, d, ⟨hd2, hdn⟩, hdvd⟩
    refine ⟨⟨hnm, hmx⟩, ?_⟩
    intro hm
    have hd := (Nat.dvd_prime hm).mp hdvd
    omega
  · rintro ⟨⟨hnm, hmx⟩, hnp⟩
    have hpos : 0 < m := by omega
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self hpos hnp
    have hlt : endpoint n < (n + 1) ^ 2 := by unfold endpoint; nlinarith
    have hpn : m.minFac ≤ n := by
      by_contra! h
      have hlarge := pow_le_pow_left₀ (Nat.zero_le (n + 1)) (show n + 1 ≤ m.minFac by omega) 2
      omega
    exact ⟨⟨hnm, hmx⟩, m.minFac, ⟨hp.two_le, hpn⟩, Nat.minFac_dvd m⟩

private theorem prime_interval_card (n x : ℕ) (h : n ≤ x) :
    ((Ioc n x).filter Nat.Prime).card = π x - π n := by
  have hset : (Ioc n x).filter Nat.Prime = x.primesLE \ n.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime <;> simp [hp]; omega
  rw [hset, card_sdiff_of_subset (Nat.primesLE_mono h)]
  simp only [Nat.primesLE_card_eq_primeCounting]

theorem sieve_equiv (n : ℕ) (hn : 1 ≤ n) :
    (sieved n).card ≤ endpoint (n - 1) ↔ n + 1 ≤ π (endpoint n) - π n := by
  have hnx : n ≤ endpoint n := by
    unfold endpoint
    omega
  have hpart := card_filter_add_card_filter_not (s := Ioc n (endpoint n)) Nat.Prime
  rw [← sieved_eq_nonprimes n hn, prime_interval_card n (endpoint n) hnx, Nat.card_Ioc] at hpart
  have hsize : endpoint n - n = endpoint (n - 1) + (n + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := Nat.sub_add_cancel hnx
    rw [Nat.add_sub_cancel]
    have heq : endpoint (k + 1) = (endpoint k + (k + 1 + 1)) + (k + 1) := by
      unfold endpoint
      ring
    omega
  omega

theorem sieve_conjecture (n : ℕ) (hn : 1 ≤ n) :
    (sieved n).card ≤ endpoint (n - 1) :=
  (sieve_equiv n hn).mpr (prime_gap n hn)

end KlineA005563
