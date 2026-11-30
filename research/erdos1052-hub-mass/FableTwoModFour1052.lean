import FablePrefixGap1052

/-!
# Erdős 1052: the path estimate for `a ≡ 2 (mod 4)`

Scratch study of the public hypothesis `H2` of the reduction `Erdos1052.erdos_1052.R2.H1.R3`.
The hypothesis stays open. The note `FableTwoModFour1052-result.md` gives the mathematics.
This file continues `FablePrefixGap1052.lean`. It uses the definitions `simples`, `repeats`,
`lop` and `hubEnds` of that file.

Notation. `n` is unitary perfect and `a` is the exponent of 2. `P` is the set of simple odd
primes. `Π_E` is the product of `(q + 1) / (q - 1)` over the hub ends.

* Section 0. Bounds for the parent of a prime on a path.
* Section H (`chain_refine`). Weights at 7, 13, 103, 823, 31, 61 and 127. They apply to each
  unitary perfect number. The weights at 7, 13, 103 and 127 are the weights of Graham.
* Section I (`simple_product_le_of_five_root`, `simple_product_le_of_five_simple`). 5 is simple
  and has no simple supplier. For `a ≡ 2 (mod 4)` the number `2 ^ a + 1` is the supplier of 5,
  and 5 is the supplier of 3.
* Section J (`simple_product_le_of_five_not_simple`). 5 is not simple. No condition on `a`.
* Section K (`simple_product_le_of_two_mod_four`). Each `a ≡ 2 (mod 4)`, with no exception:
  `∏_P (1 + 1/q) ≤ 1.99175 · Π_E`. The explicit gap `prefix_gap_explicit_of_two_mod_four`,
  the counts `exists_repeated_lt_card_of_two_mod_four` and
  `exists_repeated_lt_exponents_of_two_mod_four`, the dichotomy
  `low_hub_dichotomy_of_two_mod_four` and the second supplier of a repeated 5
  (`exists_second_supplier_of_five`) follow.
* Section L. The same weights for an odd `a` and for `4 ∣ a`. The estimate holds for each `a`
  with one exception (`simple_product_le_or_chain`): 3 and 5 are simple and 5 has a simple
  supplier.
* Section M (`H2_iff_H2hub2`). `H2` is equivalent to its restriction outside the settled
  families.

The lemmas `child_cases` and `step_ge` are copies from @adammcarter's accepted proof
`proofs/Erdos1052.erdos_1052.R1.H1.lean`. The parent bounds follow the lemmas `R7`, `R13`,
`R103` and `R127` of that proof.
-/

namespace FableTwoModFour1052

open FablePrefixGap1052
open FablePrefixGap1052.Graham
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3 (balance_weight small_factor_product)

/- ## Section 0. Parents on a path -/

theorem child_cases {N c : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N) (hc : c.Prime) (hc2 : c ≠ 2)
    (hcN : c ∣ N) (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ N → c ≤ c') :
    (∃ i, N = c * 2 ^ i) ∨ 2 * c * c ≤ N := by
  obtain ⟨k, rfl⟩ := hcN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo
      rw [h] at h'
      exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hcq : c ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left c)
    have hco : c ≤ k / 2 ^ k.factorization 2 := hcq.trans (Nat.minFac_le hopos)
    have hcop2c : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2c).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * c * c = c * (2 * c) := by ring
      _ ≤ c * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hco)
      _ ≤ c * k := Nat.mul_le_mul_left _ h2o

theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

theorem two_dvd_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

/-- A parent of 7 on a path is 13, or it is at least 181. -/
theorem parent_seven {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

/-- A parent of 13 on a path is 103, or it is at least 883. -/
theorem parent_thirteen {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) (h169 : ¬ 13 * 13 ∣ p + 1)
    (hne : p ≠ 103) : 883 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj34 : j < 34 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

/-- A parent of 11 on a path is 43, or it is at least 373. -/
theorem parent_eleven {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h121 : ¬ 11 * 11 ∣ p + 1) (hne : p ≠ 43) :
    373 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  have h22 : 22 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h22
  have hj17 : j < 17 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 22 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

/-- A parent of 103 on a path is 823, or it is at least 13183. -/
theorem parent_103 {p : ℕ} (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 103 ≤ c') (hne : p ≠ 823) :
    13183 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hcon
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | omega | (norm_num at hp)
  · omega

/-- A parent of 823 on a path is at least 1354657. -/
theorem parent_823 {p : ℕ} (hp : p.Prime) (hd : 823 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 823 ≤ c') : 1354657 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi11 : i < 11 := by
      by_contra hcon
      have : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hp' : p = 823 * 2 ^ i - 1 := by
      clear hd h2 hmin
      omega
    subst hp'
    interval_cases i <;> norm_num at hp
  · omega

/-- A parent of 31 on a path is 61, or it is at least 991. -/
theorem parent_31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 31 ≤ c') (hne : p ≠ 61) : 991 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hcon
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | omega | (norm_num at hp)
  · omega

/-- A parent of 61 on a path is at least 487. -/
theorem parent_61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 61 ≤ c') : 487 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hcon
      have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | omega | (norm_num at hp)
  · omega

/-- A parent of 127 on a path is at least 32257. -/
theorem parent_127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 127 ≤ c') : 32257 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hcon
      have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | omega | (norm_num at hp)
  · omega

/-- A parent of 43 on a path is at least 3697. -/
theorem parent_43 {p : ℕ} (hp : p.Prime) (hd : 43 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 43 ≤ c') : 3697 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 := two_dvd_succ hp hp2
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi7 : i < 7 := by
      by_contra hcon
      have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;>
      first | omega | (norm_num at hp)
  · omega

/-- A simple prime does not divide `p + 1` two times, for a simple prime `p`. -/
theorem simple_sq_not_dvd {n c p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c ∈ simples n)
    (hp : p ∈ simples n) : ¬ c * c ∣ p + 1 := by
  intro h
  obtain ⟨hcp, hc2⟩ := simple_prime hc
  have h2 : c ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact h.trans (simple_succ_dvd hn hp)
  have hcop : Nat.Coprime (c ^ 2) 2 := ((Nat.coprime_primes hcp Nat.prime_two).mpr hc2).pow_left 2
  have h3 : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  have h4 : 2 ≤ n.factorization c := (hcp.pow_dvd_iff_le_factorization hn.2.ne').mp h3
  have h5 := (mem_simples.mp hc).2.2
  omega

/-- A simple prime `c` divides `p + 1` for at most one simple prime `p`. -/
theorem simple_parent_unique {n c p p' : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c ∈ simples n) (hp : p ∈ simples n) (hp' : p' ∈ simples n) (hd : c ∣ p + 1)
    (hd' : c ∣ p' + 1) : p = p' := by
  have h1 : c ∣ 1 + p ^ n.factorization p := by
    rw [(mem_simples.mp hp).2.2, pow_one, add_comm]
    exact hd
  have h2 : c ∣ 1 + p' ^ n.factorization p' := by
    rw [(mem_simples.mp hp').2.2, pow_one, add_comm]
    exact hd'
  exact unique_supplier hn hc (mem_simples.mp hp).1 (mem_simples.mp hp').1 h1 h2

/-- The product of `1 + 1 / p` over a set of simple primes is at most 2. -/
theorem simples_prod_le_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {A : Finset ℕ}
    (hA : A ⊆ simples n) : ∏ p ∈ A, (1 + 1 / (p : ℚ)) ≤ 2 := by
  have h1 : ∏ p ∈ A, (1 + 1 / (p : ℚ)) = ∏ p ∈ A, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_congr rfl fun p hp => by rw [(mem_simples.mp (hA hp)).2.2, pow_one]
  rw [h1, ← balance_weight hn]
  exact Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (mem_simples.mp (hA hp)).1)
    (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ n.factorization p := by positivity
      linarith)

/- ## Section H. Weights at 7, 13, 103, 823, 31, 61 and 127

The weights depend on the number `n` through the question "is this prime simple". -/

/-- The weight of 823. A parent of 823 on a path is at least 1354657. -/
def w823 : ℚ := 824 / 823 * (1354658 / 1354656)

/-- The weight of 103. The parent of 103 on a path is 823, or it is at least 13183. -/
def w103 (n : ℕ) : ℚ :=
  if 823 ∈ simples n then 104 / 103 * w823 else 104 / 103 * (13184 / 13182)

/-- The weight of 13. The parent of 13 on a path is 103, or it is at least 883. -/
def w13 (n : ℕ) : ℚ := if 103 ∈ simples n then 14 / 13 * w103 n else 14 / 13 * (884 / 882)

/-- The weight of 7. The parent of 7 on a path is 13, or it is at least 181. -/
def w7 (n : ℕ) : ℚ :=
  if 7 ∈ simples n then (if 13 ∈ simples n then 8 / 7 * w13 n else 8 / 7 * (182 / 180)) else 1

/-- The weight of 61. A parent of 61 on a path is at least 487. -/
def w61 : ℚ := 62 / 61 * (488 / 486)

/-- The weight of 31. The parent of 31 on a path is 61, or it is at least 991. -/
def w31 (n : ℕ) : ℚ :=
  if 31 ∈ simples n then (if 61 ∈ simples n then 32 / 31 * w61 else 32 / 31 * (992 / 990)) else 1

/-- The weight of 127. A parent of 127 on a path is at least 32257. -/
def w127 (n : ℕ) : ℚ := if 127 ∈ simples n then 128 / 127 * (32258 / 32256) else 1

/-- The largest value of the weight of 7. -/
def W7 : ℚ := 8 / 7 * (14 / 13 * (104 / 103 * (824 / 823 * (1354658 / 1354656))))

/-- The largest value of the weight of 31. -/
def W31 : ℚ := 32 / 31 * (62 / 61 * (488 / 486))

/-- The largest value of the weight of 127. -/
def W127 : ℚ := 128 / 127 * (32258 / 32256)

theorem w823_bounds : 824 / 823 ≤ w823 ∧ w823 ≤ 824 / 822 := by
  unfold w823
  constructor <;> norm_num

theorem w103_bounds (n : ℕ) : 104 / 103 ≤ w103 n ∧ w103 n ≤ 104 / 103 * w823 ∧
    w103 n ≤ 104 / 102 := by
  unfold w103 w823
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem w13_bounds (n : ℕ) : 14 / 13 ≤ w13 n ∧ w13 n ≤ 14 / 13 * (104 / 103 * w823) ∧
    w13 n ≤ 14 / 12 := by
  obtain ⟨h1, h2, h3⟩ := w103_bounds n
  unfold w13
  split_ifs
  · refine ⟨by linarith, by linarith, by linarith⟩
  · unfold w823
    refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem w7_of_simple {n : ℕ} (h7 : 7 ∈ simples n) (h13 : 13 ∈ simples n) :
    w7 n = 8 / 7 * w13 n := by
  unfold w7
  rw [if_pos h7, if_pos h13]

theorem w7_of_not_simple {n : ℕ} (h7 : 7 ∈ simples n) (h13 : 13 ∉ simples n) :
    w7 n = 8 / 7 * (182 / 180) := by
  unfold w7
  rw [if_pos h7, if_neg h13]

theorem w7_bounds {n : ℕ} (h7 : 7 ∈ simples n) : 8 / 7 ≤ w7 n ∧ w7 n ≤ 8 / 6 := by
  obtain ⟨h1, _, h3⟩ := w13_bounds n
  by_cases h13 : 13 ∈ simples n
  · rw [w7_of_simple h7 h13]
    constructor <;> linarith
  · rw [w7_of_not_simple h7 h13]
    constructor <;> norm_num

theorem one_le_w7 (n : ℕ) : 1 ≤ w7 n := by
  by_cases h7 : 7 ∈ simples n
  · linarith [(w7_bounds h7).1]
  · unfold w7
    rw [if_neg h7]

theorem w7_le (n : ℕ) : w7 n ≤ W7 := by
  obtain ⟨_, h2, _⟩ := w13_bounds n
  unfold W7
  by_cases h7 : 7 ∈ simples n
  · by_cases h13 : 13 ∈ simples n
    · rw [w7_of_simple h7 h13]
      unfold w823 at h2
      linarith
    · rw [w7_of_not_simple h7 h13]
      norm_num
  · unfold w7
    rw [if_neg h7]
    norm_num

theorem w61_bounds : 62 / 61 ≤ w61 ∧ w61 ≤ 62 / 60 := by
  unfold w61
  constructor <;> norm_num

theorem w31_of_simple {n : ℕ} (h31 : 31 ∈ simples n) (h61 : 61 ∈ simples n) :
    w31 n = 32 / 31 * w61 := by
  unfold w31
  rw [if_pos h31, if_pos h61]

theorem w31_of_not_simple {n : ℕ} (h31 : 31 ∈ simples n) (h61 : 61 ∉ simples n) :
    w31 n = 32 / 31 * (992 / 990) := by
  unfold w31
  rw [if_pos h31, if_neg h61]

theorem w31_bounds {n : ℕ} (h31 : 31 ∈ simples n) : 32 / 31 ≤ w31 n ∧ w31 n ≤ 32 / 30 := by
  by_cases h61 : 61 ∈ simples n
  · rw [w31_of_simple h31 h61]
    unfold w61
    constructor <;> norm_num
  · rw [w31_of_not_simple h31 h61]
    constructor <;> norm_num

theorem one_le_w31 (n : ℕ) : 1 ≤ w31 n := by
  by_cases h31 : 31 ∈ simples n
  · linarith [(w31_bounds h31).1]
  · unfold w31
    rw [if_neg h31]

theorem w31_le (n : ℕ) : w31 n ≤ W31 := by
  unfold W31 w31 w61
  split_ifs <;> norm_num

theorem w31_of_not_mem {n : ℕ} (h31 : 31 ∉ simples n) : w31 n = 1 := by
  unfold w31
  rw [if_neg h31]

theorem w127_of_simple {n : ℕ} (h : 127 ∈ simples n) : w127 n = 128 / 127 * (32258 / 32256) := by
  unfold w127
  rw [if_pos h]

theorem w127_of_not_mem {n : ℕ} (h : 127 ∉ simples n) : w127 n = 1 := by
  unfold w127
  rw [if_neg h]

theorem one_le_w127 (n : ℕ) : 1 ≤ w127 n := by
  unfold w127
  split_ifs <;> norm_num

theorem w127_le (n : ℕ) : w127 n ≤ W127 := by
  unfold W127 w127
  split_ifs <;> norm_num

/-- **The general weight lemma.** The weight `β₀` is correct on the paths and has the standard
value at 7, 13, 103, 823, 31, 61 and 127. Then the weights of Section H can replace the standard
values at these primes. -/
theorem chain_refine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (β₀ : ℕ → ℚ)
    (hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ simples n, lop p ∈ simples n →
      β₀ (lop p) ≠ (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1) →
      (1 + 1 / ((lop p : ℕ) : ℚ)) * β₀ p ≤ β₀ (lop p))
    (hstd : ∀ c : ℕ, c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 127 →
      β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1))
    (h3 : 1 ≤ β₀ 3) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (β₀ 3 * w7 n * w31 n * w127 n) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 7 then w7 n else if p = 13 then w13 n else
      if p = 103 then w103 n else if p = 823 then w823 else if p = 31 then w31 n else
      if p = 61 then w61 else if p = 127 then w127 n else β₀ p := ⟨_, fun _ => rfl⟩
  have b7 : β 7 = w7 n := by rw [hβ]; norm_num
  have b13 : β 13 = w13 n := by rw [hβ]; norm_num
  have b103 : β 103 = w103 n := by rw [hβ]; norm_num
  have b823 : β 823 = w823 := by rw [hβ]; norm_num
  have b31 : β 31 = w31 n := by rw [hβ]; norm_num
  have b61 : β 61 = w61 := by rw [hβ]; norm_num
  have b127 : β 127 = w127 n := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 7 → c ≠ 13 → c ≠ 103 → c ≠ 823 → c ≠ 31 → c ≠ 61 → c ≠ 127 →
      β c = β₀ c := fun c e1 e2 e3 e4 e5 e6 e7 => by
    rw [hβ, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7]
  have b3 : β 3 = β₀ 3 := bd 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hB' : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e7 : p = 7
    · subst e7
      obtain ⟨h1, h2⟩ := w7_bounds hp
      rw [b7]
      constructor <;> norm_num <;> linarith
    by_cases e13 : p = 13
    · subst e13
      obtain ⟨h1, _, h2⟩ := w13_bounds n
      rw [b13]
      constructor <;> norm_num <;> linarith
    by_cases e103 : p = 103
    · subst e103
      obtain ⟨h1, _, h2⟩ := w103_bounds n
      rw [b103]
      constructor <;> norm_num <;> linarith
    by_cases e823 : p = 823
    · subst e823
      obtain ⟨h1, h2⟩ := w823_bounds
      rw [b823]
      constructor <;> norm_num <;> linarith
    by_cases e31 : p = 31
    · subst e31
      obtain ⟨h1, h2⟩ := w31_bounds hp
      rw [b31]
      constructor <;> norm_num <;> linarith
    by_cases e61 : p = 61
    · subst e61
      obtain ⟨h1, h2⟩ := w61_bounds
      rw [b61]
      constructor <;> norm_num <;> linarith
    by_cases e127 : p = 127
    · subst e127
      rw [b127, w127_of_simple hp]
      constructor <;> norm_num
    rw [bd p e7 e13 e103 e823 e31 e61 e127]
    exact hB p hp
  have h4' : ∀ p ∈ simples n, lop p ∈ simples n →
      β (lop p) ≠ (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1) →
      (1 + 1 / ((lop p : ℕ) : ℚ)) * β p ≤ β (lop p) := by
    intro p hp hl hne
    obtain ⟨hpp, hp2⟩ := simple_prime hp
    have hd := (lop_spec p).1
    have hmin := (lop_spec p).2.2.2
    have hpstd := (hB' p hp).2
    by_cases e7 : lop p = 7
    · rw [e7] at hl hd hmin ⊢
      by_cases h13 : 13 ∈ simples n
      · have hp13 : p = 13 := simple_parent_unique hn hl hp h13 hd (by norm_num)
        rw [hp13, b13, b7, w7_of_simple hl h13]
        norm_num
      · have hge : 181 ≤ p := parent_seven hpp hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (simple_sq_not_dvd hn hl hp) (fun h => h13 (h ▸ hp))
        rw [b7, w7_of_not_simple hl h13]
        exact step_ge (t := 181) (by norm_num) hge hpstd (by norm_num)
    by_cases e13 : lop p = 13
    · rw [e13] at hl hd hmin ⊢
      rw [b13]
      by_cases h103 : 103 ∈ simples n
      · have hp103 : p = 103 := simple_parent_unique hn hl hp h103 hd (by norm_num)
        have e : w13 n = 14 / 13 * w103 n := by unfold w13; rw [if_pos h103]
        rw [hp103, b103, e]
        norm_num
      · have hge : 883 ≤ p := parent_thirteen hpp hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 11 (by norm_num) (by norm_num) h; omega)
          (simple_sq_not_dvd hn hl hp) (fun h => h103 (h ▸ hp))
        have e : w13 n = 14 / 13 * (884 / 882) := by unfold w13; rw [if_neg h103]
        rw [e]
        exact step_ge (t := 883) (by norm_num) hge hpstd (by norm_num)
    by_cases e103 : lop p = 103
    · rw [e103] at hl hd hmin ⊢
      rw [b103]
      by_cases h823 : 823 ∈ simples n
      · have hp823 : p = 823 := simple_parent_unique hn hl hp h823 hd (by norm_num)
        have e : w103 n = 104 / 103 * w823 := by unfold w103; rw [if_pos h823]
        rw [hp823, b823, e]
        norm_num
      · have hge : 13183 ≤ p := parent_103 hpp hd hmin (fun h => h823 (h ▸ hp))
        have e : w103 n = 104 / 103 * (13184 / 13182) := by unfold w103; rw [if_neg h823]
        rw [e]
        exact step_ge (t := 13183) (by norm_num) hge hpstd (by norm_num)
    by_cases e823 : lop p = 823
    · rw [e823] at hl hd hmin ⊢
      have hge : 1354657 ≤ p := parent_823 hpp hd hmin
      rw [b823]
      unfold w823
      exact step_ge (t := 1354657) (by norm_num) hge hpstd (by norm_num)
    by_cases e31 : lop p = 31
    · rw [e31] at hl hd hmin ⊢
      rw [b31]
      by_cases h61 : 61 ∈ simples n
      · have hp61 : p = 61 := simple_parent_unique hn hl hp h61 hd (by norm_num)
        rw [hp61, b61, w31_of_simple hl h61]
        norm_num
      · have hge : 991 ≤ p := parent_31 hpp hd hmin (fun h => h61 (h ▸ hp))
        rw [w31_of_not_simple hl h61]
        exact step_ge (t := 991) (by norm_num) hge hpstd (by norm_num)
    by_cases e61 : lop p = 61
    · rw [e61] at hl hd hmin ⊢
      have hge : 487 ≤ p := parent_61 hpp hd hmin
      rw [b61]
      unfold w61
      exact step_ge (t := 487) (by norm_num) hge hpstd (by norm_num)
    by_cases e127 : lop p = 127
    · rw [e127] at hl hd hmin ⊢
      have hge : 32257 ≤ p := parent_127 hpp hd hmin
      rw [b127, w127_of_simple hl]
      exact step_ge (t := 32257) (by norm_num) hge hpstd (by norm_num)
    -- the weight of `lop p` is the weight of `β₀`
    have e : β (lop p) = β₀ (lop p) := bd _ e7 e13 e103 e823 e31 e61 e127
    rw [e] at hne ⊢
    have hle : β p ≤ β₀ p := by
      by_cases hs : p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 127
      · rw [hstd p hs]
        exact hpstd
      · simp only [not_or] at hs
        rw [bd p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (h4 p hp hl hne)
  have key := simple_product_le hn β hB' h4'
    ⟨by rw [b3]; exact h3, by rw [b7]; exact one_le_w7 n, by rw [b31]; exact one_le_w31 n,
      by rw [b127]; exact one_le_w127 n⟩
  rw [b3, b7, b31, b127] at key
  have h7 := one_le_w7 n
  have h31 := one_le_w31 n
  have h127 := one_le_w127 n
  have hpre : (0 : ℚ) ≤ (β₀ 3 * w7 n * w31 n * w127 n) * (2048 / 2047) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (by linarith)) (by norm_num)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hpre)
  refine Finset.prod_le_prod (fun r hr => ?_) (fun r hr => (hB' r (Finset.mem_filter.mp hr).1).2)
  have h0 : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
  linarith [(hB' r (Finset.mem_filter.mp hr).1).1]

/-- The general weight lemma with the largest values of the weights. -/
theorem chain_refine_max {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (β₀ : ℕ → ℚ)
    (hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ simples n, lop p ∈ simples n →
      β₀ (lop p) ≠ (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1) →
      (1 + 1 / ((lop p : ℕ) : ℚ)) * β₀ p ≤ β₀ (lop p))
    (hstd : ∀ c : ℕ, c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 127 →
      β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1))
    (W3 : ℚ) (h3 : 1 ≤ β₀ 3) (h3' : β₀ 3 ≤ W3) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (W3 * W7 * W31 * W127) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  refine (chain_refine hn β₀ hB h4 hstd h3).trans
    (mul_le_mul_of_nonneg_right ?_ (hub_nonneg n))
  have h7 := one_le_w7 n
  have h31 := one_le_w31 n
  have h127 := one_le_w127 n
  have h7' := w7_le n
  have h31' := w31_le n
  have h127' := w127_le n
  have e1 : β₀ 3 * w7 n ≤ W3 * W7 := mul_le_mul h3' h7' (by linarith) (by linarith)
  have e2 : β₀ 3 * w7 n * w31 n ≤ W3 * W7 * W31 :=
    mul_le_mul e1 h31' (by linarith) (mul_nonneg (by linarith) (by linarith))
  have e3 : β₀ 3 * w7 n * w31 n * w127 n ≤ W3 * W7 * W31 * W127 :=
    mul_le_mul e2 h127' (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  exact mul_le_mul_of_nonneg_right e3 (by norm_num)

/- ## Section I. `a ≡ 2 (mod 4)` and 5 is simple

The number `2 ^ a + 1` is the supplier of 5, and 5 is the supplier of 3. -/

/-- The constant of the case `a ≡ 2 (mod 4)`. Its value is about `1.991741`. -/
def kTwo : ℚ := 8 / 5 * W7 * (2048 / 2047)

theorem kTwo_eq : kTwo = 862978048 / 433278255 := by
  unfold kTwo W7
  norm_num

theorem five_dvd_of_two_mod_four {a : ℕ} (h : a % 4 = 2) : 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- The primes 3, 5, 7, 13 and 31 are not all simple. -/
theorem not_simple_31 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ simples n)
    (h5 : 5 ∈ simples n) (h7 : 7 ∈ simples n) (h13 : 13 ∈ simples n) : 31 ∉ simples n := by
  intro h31
  have hsub : ({3, 5, 7, 13, 31} : Finset ℕ) ⊆ simples n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := simples_prod_le_two hn hsub
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at h
  norm_num at h

/-- The primes 3, 5, 7, 13, 103 and 127 are not all simple. -/
theorem not_simple_127 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ simples n)
    (h5 : 5 ∈ simples n) (h7 : 7 ∈ simples n) (h13 : 13 ∈ simples n) (h103 : 103 ∈ simples n) :
    127 ∉ simples n := by
  intro h127
  have hsub : ({3, 5, 7, 13, 103, 127} : Finset ℕ) ⊆ simples n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := simples_prod_le_two hn hsub
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at h
  norm_num at h

/-- The weights of the Mersenne ends when 3 and 5 are simple and 5 is the supplier of 3. -/
theorem two_mod_four_numeric {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ simples n)
    (h5 : 5 ∈ simples n) : 8 / 5 * w7 n * w31 n * w127 n * (2048 / 2047) ≤ kTwo := by
  have h31' := w31_le n
  have h127' := w127_le n
  have o31 := one_le_w31 n
  have o127 := one_le_w127 n
  have e1 : w31 n * w127 n ≤ W31 * W127 :=
    mul_le_mul h31' h127' (by linarith) (by unfold W31; norm_num)
  by_cases h7 : 7 ∈ simples n
  · by_cases h13 : 13 ∈ simples n
    · have e31 : w31 n = 1 := w31_of_not_mem (not_simple_31 hn h3 h5 h7 h13)
      rw [w7_of_simple h7 h13, e31]
      by_cases h103 : 103 ∈ simples n
      · have e127 : w127 n = 1 := w127_of_not_mem (not_simple_127 hn h3 h5 h7 h13 h103)
        have e13 : w13 n = 14 / 13 * w103 n := by unfold w13; rw [if_pos h103]
        obtain ⟨_, hw, _⟩ := w103_bounds n
        rw [e127, e13]
        unfold kTwo W7
        unfold w823 at hw
        linarith
      · have e13 : w13 n = 14 / 13 * (884 / 882) := by unfold w13; rw [if_neg h103]
        rw [e13]
        unfold kTwo W7
        unfold W127 at h127'
        linarith
    · rw [w7_of_not_simple h7 h13]
      have e : 8 / 5 * (8 / 7 * (182 / 180)) * w31 n * w127 n * (2048 / 2047) =
          8 / 5 * (8 / 7 * (182 / 180)) * (2048 / 2047) * (w31 n * w127 n) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left e1 (by norm_num)).trans ?_
      unfold kTwo W7 W31 W127
      norm_num
  · have e7 : w7 n = 1 := by unfold w7; rw [if_neg h7]
    have e : 8 / 5 * w7 n * w31 n * w127 n * (2048 / 2047) =
        8 / 5 * (2048 / 2047) * (w31 n * w127 n) := by rw [e7]; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left e1 (by norm_num)).trans ?_
    unfold kTwo W7 W31 W127
    norm_num

/-- For `a ≡ 2 (mod 4)` the number `2 ^ a + 1` is the supplier of a simple 5. Thus no simple
prime `p` has `5 ∣ p + 1`. -/
theorem no_five_child_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) (h5 : 5 ∈ simples n) : ∀ p ∈ simples n, ¬ 5 ∣ p + 1 := by
  intro p hp hd
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h5B : 5 ∣ 1 + 2 ^ n.factorization 2 := five_dvd_of_two_mod_four ha4
  have hd' : 5 ∣ 1 + p ^ n.factorization p := by
    rw [(mem_simples.mp hp).2.2, pow_one, add_comm]
    exact hd
  exact (mem_simples.mp hp).2.1 (unique_supplier hn h5 (mem_simples.mp hp).1 h2m hd' h5B)

/-- **A simple 5 with no simple supplier.** The supplier of 5 is `2 ^ a + 1` or a repeated
component. The weights of Graham at 7, 13, 103 and 127 give the constant `1.99175`. The primes
3, 7, 13 and 103 can be simple or not simple. No condition on `a` is necessary. -/
theorem simple_product_le_of_five_root {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ simples n) (T5 : ∀ p ∈ simples n, ¬ 5 ∣ p + 1) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  have hY0 := hub_nonneg n
  by_cases h3 : 3 ∈ simples n
  swap
  · refine (simple_product_le_of_three_not_simple hn h3).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    unfold kTwo W7
    norm_num
  have T3 : ∀ p ∈ simples n, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    simple_parent_unique hn h3 hp h5 hd (by norm_num)
  obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p = if p = 3 then 8 / 5 else
      if p = 5 then 6 / 5 else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β₀ 3 = 8 / 5 := by rw [hβ]; norm_num
  have b5 : β₀ 5 = 6 / 5 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e5 => by
    rw [hβ, if_neg e3, if_neg e5]
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    rw [bd p e3 e5]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have key := chain_refine hn β₀ hB
    (fun p hp hl hne => by
      by_cases e3 : lop p = 3
      · have hp5 : p = 5 := T3 p hp (e3 ▸ (lop_spec p).1)
        rw [e3, b3, hp5, b5]
        norm_num
      by_cases e5 : lop p = 5
      · exact absurd (e5 ▸ (lop_spec p).1) (T5 p hp)
      exact absurd (bd _ e3 e5) hne)
    (fun c hc => bd c (by omega) (by omega))
    (by rw [b3]; norm_num)
  rw [b3] at key
  exact key.trans (mul_le_mul_of_nonneg_right (two_mod_four_numeric hn h3 h5) hY0)

/-- **The case `a ≡ 2 (mod 4)` with a simple 5.** -/
theorem simple_product_le_of_five_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) (h5 : 5 ∈ simples n) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
  simple_product_le_of_five_root hn h5 (no_five_child_of_two_mod_four hn ha4 h5)

/- ## Section J. 5 is not simple

No condition on the exponent of 2 is necessary. If 3 has a simple supplier `q`, then `q ≥ 11`.
For `q = 11` the weights at 11 and 43 are necessary. -/

/-- The largest weight of 3 when 5 is not simple. -/
def W3five : ℚ := 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696)))

/-- The constant of the case "5 is not simple". Its value is about `1.968467`. -/
def kFive : ℚ := W3five * W7 * W31 * W127 * (2048 / 2047)

theorem kFive_eq : kFive = 603228559376384 / 306447224427729 := by
  unfold kFive W3five W7 W31 W127
  norm_num

/-- **The case "5 is not simple".** The prime 5 is repeated or 5 does not divide `n`. -/
theorem simple_product_le_of_five_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∉ simples n) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kFive * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  have hY0 := hub_nonneg n
  by_cases h3 : 3 ∈ simples n
  swap
  · refine (simple_product_le_of_three_not_simple hn h3).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    unfold kFive W3five W7 W31 W127
    norm_num
  by_cases hch : ∀ q ∈ simples n, ¬ 3 ∣ q + 1
  · refine (simple_product_le_of_no_three_child hn hch).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    unfold kFive W3five W7 W31 W127
    norm_num
  push Not at hch
  obtain ⟨q, hq, hq3⟩ := hch
  obtain ⟨hqp, hq2⟩ := simple_prime hq
  have T3 : ∀ p ∈ simples n, 3 ∣ p + 1 → p = q := fun p hp hd =>
    simple_parent_unique hn h3 hp hq hd hq3
  have hq5 : q ≠ 5 := fun h => h5 (h ▸ hq)
  have hq9 : ¬ 3 * 3 ∣ q + 1 := simple_sq_not_dvd hn h3 hq
  have hq11 : 11 ≤ q := by
    by_contra hlt
    have := hqp.two_le
    interval_cases q <;> omega
  suffices hmain : ∃ β₀ : ℕ → ℚ,
      (∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) ∧
      (∀ p ∈ simples n, lop p ∈ simples n →
        β₀ (lop p) ≠ (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1) →
        (1 + 1 / ((lop p : ℕ) : ℚ)) * β₀ p ≤ β₀ (lop p)) ∧
      (∀ c : ℕ, c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 127 →
        β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1)) ∧ 1 ≤ β₀ 3 ∧ β₀ 3 ≤ W3five by
    obtain ⟨β₀, hB, h4, hstd, h31, h32⟩ := hmain
    have h := chain_refine_max hn β₀ hB h4 hstd W3five h31 h32
    unfold kFive
    exact h
  by_cases hq11' : q = 11
  · subst hq11'
    by_cases h43 : 43 ∈ simples n
    · -- the path 43, 11, 3
      obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p =
          if p = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696))) else
          if p = 11 then 12 / 11 * (44 / 43 * (3698 / 3696)) else
          if p = 43 then 44 / 43 * (3698 / 3696) else
          ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
      have b3 : β₀ 3 = 4 / 3 * (12 / 11 * (44 / 43 * (3698 / 3696))) := by rw [hβ]; norm_num
      have b11 : β₀ 11 = 12 / 11 * (44 / 43 * (3698 / 3696)) := by rw [hβ]; norm_num
      have b43 : β₀ 43 = 44 / 43 * (3698 / 3696) := by rw [hβ]; norm_num
      have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 11 → c ≠ 43 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
        fun c e1 e2 e3 => by rw [hβ, if_neg e1, if_neg e2, if_neg e3]
      have hB : ∀ p ∈ simples n,
          1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3
        · subst e3; rw [b3]; norm_num
        by_cases e11 : p = 11
        · subst e11; rw [b11]; norm_num
        by_cases e43 : p = 43
        · subst e43; rw [b43]; norm_num
        rw [bd p e3 e11 e43]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
      refine ⟨β₀, hB, ?_, fun c hc => bd c (by omega) (by omega) (by omega),
        by rw [b3]; norm_num, by rw [b3]; unfold W3five; norm_num⟩
      intro p hp hl hne
      have hd := (lop_spec p).1
      have hmin := (lop_spec p).2.2.2
      by_cases e3 : lop p = 3
      · have hp11 : p = 11 := T3 p hp (e3 ▸ hd)
        rw [e3, b3, hp11, b11]
        norm_num
      by_cases e11 : lop p = 11
      · rw [e11] at hl hd hmin ⊢
        have hp43 : p = 43 := simple_parent_unique hn hl hp h43 hd (by norm_num)
        rw [hp43, b43, b11]
        norm_num
      by_cases e43 : lop p = 43
      · rw [e43] at hl hd hmin ⊢
        have hge : 3697 ≤ p := parent_43 (simple_prime hp).1 hd hmin
        rw [b43]
        exact step_ge (t := 3697) (by norm_num) hge (hB p hp).2 (by norm_num)
      exact absurd (bd _ e3 e11 e43) hne
    · -- the path 11, 3 and a parent of 11 that is at least 373
      obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p =
          if p = 3 then 4 / 3 * (12 / 11 * (374 / 372)) else
          if p = 11 then 12 / 11 * (374 / 372) else
          ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
      have b3 : β₀ 3 = 4 / 3 * (12 / 11 * (374 / 372)) := by rw [hβ]; norm_num
      have b11 : β₀ 11 = 12 / 11 * (374 / 372) := by rw [hβ]; norm_num
      have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 11 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
        fun c e1 e2 => by rw [hβ, if_neg e1, if_neg e2]
      have hB : ∀ p ∈ simples n,
          1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        intro p hp
        by_cases e3 : p = 3
        · subst e3; rw [b3]; norm_num
        by_cases e11 : p = 11
        · subst e11; rw [b11]; norm_num
        rw [bd p e3 e11]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
      refine ⟨β₀, hB, ?_, fun c hc => bd c (by omega) (by omega),
        by rw [b3]; norm_num, by rw [b3]; unfold W3five; norm_num⟩
      intro p hp hl hne
      have hd := (lop_spec p).1
      have hmin := (lop_spec p).2.2.2
      by_cases e3 : lop p = 3
      · have hp11 : p = 11 := T3 p hp (e3 ▸ hd)
        rw [e3, b3, hp11, b11]
        norm_num
      by_cases e11 : lop p = 11
      · rw [e11] at hl hd hmin ⊢
        have hge : 373 ≤ p := parent_eleven (simple_prime hp).1 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) h; omega)
          (fun h => by have := hmin 7 (by norm_num) (by norm_num) h; omega)
          (simple_sq_not_dvd hn hl hp) (fun h => h43 (h ▸ hp))
        rw [b11]
        exact step_ge (t := 373) (by norm_num) hge (hB p hp).2 (by norm_num)
      exact absurd (bd _ e3 e11) hne
  · -- the supplier of 3 is at least 23
    have hq23 : 23 ≤ q := by
      by_contra hlt
      interval_cases q <;> first | omega | (norm_num at hqp)
    obtain ⟨s, hs⟩ : ∃ s : ℚ, s = ((q : ℚ) + 1) / ((q : ℚ) - 1) := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by
      have h := one_add_le_B hqp.two_le
      have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      rw [hs]
      linarith
    have hs2 : s ≤ 12 / 11 := by
      have h := B_anti (a := 23) (b := q) (by norm_num) hq23
      have e : (((23 : ℕ) : ℚ) + 1) / (((23 : ℕ) : ℚ) - 1) = 12 / 11 := by norm_num
      rw [e] at h
      rw [hs]
      exact h
    obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p =
        if p = 3 then 4 / 3 * s else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
    have b3 : β₀ 3 = 4 / 3 * s := by rw [hβ, if_pos rfl]
    have bd : ∀ c : ℕ, c ≠ 3 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
      fun c e1 => by rw [hβ, if_neg e1]
    have hq3' : q ≠ 3 := by omega
    have hW : (4 : ℚ) / 3 * (12 / 11) ≤ W3five := by unfold W3five; norm_num
    refine ⟨β₀, ?_, ?_, fun c hc => bd c (by omega), by rw [b3]; linarith,
      by rw [b3]; linarith⟩
    · intro p hp
      by_cases e3 : p = 3
      · subst e3
        rw [b3]
        have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
        have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
        rw [e1, e2]
        constructor <;> linarith
      rw [bd p e3]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
    · intro p hp hl hne
      by_cases e3 : lop p = 3
      · have hpq : p = q := T3 p hp (e3 ▸ (lop_spec p).1)
        have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
        rw [e3, b3, hpq, bd q hq3', ← hs, e1]
      exact absurd (bd _ e3) hne

/- ## Section K. Each `a ≡ 2 (mod 4)` -/

theorem kFive_le_kTwo : kFive ≤ kTwo := by
  unfold kFive kTwo W3five W7 W31 W127
  norm_num

/-- **The path estimate for `a ≡ 2 (mod 4)`.** No exception occurs. The primes 3 and 5 can be
simple, repeated or absent. -/
theorem simple_product_le_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  by_cases h5 : 5 ∈ simples n
  · exact simple_product_le_of_five_simple hn ha4 h5
  · exact (simple_product_le_of_five_not_simple hn h5).trans
      (mul_le_mul_of_nonneg_right kFive_le_kTwo (hub_nonneg n))

theorem binary_le {a m : ℕ} (h : m ≤ a) : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ m := by
  have h2 : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) h
  have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ m) h2
  linarith

/-- For `a ≡ 10 (mod 20)` the number `2 ^ a + 1` supplies 5 two times. -/
theorem five_sq_dvd_of_ten_mod_twenty {a : ℕ} (h : a % 20 = 10) : 5 ^ 2 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 20 * k + 10 := ⟨a / 20, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- For `a ≡ 2 (mod 4)` the prime 5 divides `n`. -/
theorem five_mem_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) : 5 ∈ n.primeFactors := by
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact odd_prime_mem hn Nat.prime_five (by norm_num)
    ((five_dvd_of_two_mod_four ha4).trans (succ_dvd hn h2m))

/-- **The exact supply of 5.** If 5 is simple, then `a ≢ 10 (mod 20)`. -/
theorem not_ten_mod_twenty_of_five_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∈ simples n) : n.factorization 2 % 20 ≠ 10 := by
  intro h20
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have h25 : 5 ^ 2 ∣ 2 * n := (five_sq_dvd_of_ten_mod_twenty h20).trans (succ_dvd hn h2m)
  have hcop : Nat.Coprime (5 ^ 2) 2 := by norm_num
  have h25n : 5 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h25
  have h6 := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp h25n
  have h7 := (mem_simples.mp h5).2.2
  omega

/-- For `a ≡ 2 (mod 4)` and `a ≢ 10 (mod 20)` the number `2 ^ a + 1` supplies 5 one time only. -/
theorem five_sq_not_dvd {a : ℕ} (h4 : a % 4 = 2) (h20 : a % 20 ≠ 10) : ¬ 25 ∣ 1 + 2 ^ a := by
  intro h
  have h0 : (1 + 2 ^ a) % 25 = 0 := Nat.mod_eq_zero_of_dvd h
  have hr : a % 20 = 2 ∨ a % 20 = 6 ∨ a % 20 = 14 ∨ a % 20 = 18 := by omega
  rcases hr with hr | hr | hr | hr
  · obtain ⟨k, rfl⟩ : ∃ k, a = 20 * k + 2 := ⟨a / 20, by omega⟩
    rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h0
    norm_num at h0
  · obtain ⟨k, rfl⟩ : ∃ k, a = 20 * k + 6 := ⟨a / 20, by omega⟩
    rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h0
    norm_num at h0
  · obtain ⟨k, rfl⟩ : ∃ k, a = 20 * k + 14 := ⟨a / 20, by omega⟩
    rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h0
    norm_num at h0
  · obtain ⟨k, rfl⟩ : ∃ k, a = 20 * k + 18 := ⟨a / 20, by omega⟩
    rw [add_comm, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at h0
    norm_num at h0

/-- **A second supplier of a repeated 5.** Let `a ≡ 2 (mod 4)` and `a ≢ 10 (mod 20)`. If 5 is
repeated, then some odd prime `p` of `n` has `5 ∣ 1 + p ^ e`. The number `2 ^ a + 1` supplies 5
one time, and a repeated 5 needs two suppliers or more. -/
theorem exists_second_supplier_of_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) (h20 : n.factorization 2 % 20 ≠ 10) (h5 : 5 ∈ repeats n) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ 5 ∣ 1 + p ^ n.factorization p := by
  classical
  by_contra! hno
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨h5m, _, h51⟩ := mem_repeats.mp h5
  have he := Nat.prime_five.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h5m)
  have h25n : 5 ^ 2 ∣ n := (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
  have hprod := prod_succ hn
  rw [← Finset.mul_prod_erase _ _ h2m] at hprod
  have h25 : 5 ^ 2 ∣ (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact h25n.mul_left 2
  have hcop : Nat.Coprime (5 ^ 2)
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) :=
    Nat.Coprime.prod_right fun p hp =>
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr
        (hno p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))).pow_left 2
  have hB : 5 ^ 2 ∣ 1 + 2 ^ n.factorization 2 := hcop.dvd_of_dvd_mul_right h25
  exact five_sq_not_dvd ha4 h20 (by norm_num at hB; exact hB)

/-- The second supplier of a repeated 5 is a simple prime `q` with `5 ∣ q + 1`, or it is a
repeated component of a prime different from 5. -/
theorem five_child_or_repeated_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 = 2) (h20 : n.factorization 2 % 20 ≠ 10) (h5 : 5 ∈ repeats n) :
    (∃ q ∈ simples n, 5 ∣ q + 1) ∨
      ∃ r ∈ repeats n, r ≠ 5 ∧ 5 ∣ 1 + r ^ n.factorization r := by
  obtain ⟨p, hp, hp2, hd⟩ := exists_second_supplier_of_five hn ha4 h20 h5
  by_cases h1 : n.factorization p = 1
  · left
    refine ⟨p, mem_simples.mpr ⟨hp, hp2, h1⟩, ?_⟩
    rw [h1, pow_one, add_comm] at hd
    exact hd
  · right
    refine ⟨p, mem_repeats.mpr ⟨hp, hp2, h1⟩, ?_, hd⟩
    rintro rfl
    have he := Nat.prime_five.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have h5d : 5 ∣ 5 ^ n.factorization 5 := dvd_pow_self 5 (by omega)
    have h1' : 5 ∣ 1 := (Nat.dvd_add_left h5d).mp hd
    omega

/-- A simple 5 and `a ≡ 2 (mod 4)`, `a ≥ 10` give `a ≥ 14`. -/
theorem fourteen_le_of_five_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) (h5 : 5 ∈ simples n) :
    14 ≤ n.factorization 2 := by
  have h := not_ten_mod_twenty_of_five_simple hn h5
  omega

/-- The constant of the case `a ≡ 2 (mod 4)`, `a ≥ 10`, with the binary factor.
Its value is about `1.991863`. -/
def cTwo : ℚ := 16385 / 16384 * kTwo

theorem cTwo_nonneg : 0 ≤ cTwo := by
  unfold cTwo kTwo W7
  norm_num

/-- The binary factor and the simple primes together, for `a ≡ 2 (mod 4)` and `a ≥ 10`. -/
theorem binary_simple_product_le_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      cTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hY0 := hub_nonneg n
  have hZ0 : (0 : ℚ) ≤ ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  by_cases h5 : 5 ∈ simples n
  · have hT := binary_le (fourteen_le_of_five_simple hn ha ha4 h5)
    have e : (1 : ℚ) + 1 / 2 ^ 14 = 16385 / 16384 := by norm_num
    rw [e] at hT
    have hS := simple_product_le_of_five_simple hn ha4 h5
    calc (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ))
        ≤ 16385 / 16384 * (kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
          mul_le_mul hT hS hZ0 (by norm_num)
      _ = cTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
          unfold cTwo
          ring
  · have hT := binary_le ha
    have e : (1 : ℚ) + 1 / 2 ^ 10 = 1025 / 1024 := by norm_num
    rw [e] at hT
    have hS := simple_product_le_of_five_not_simple hn h5
    have hk : 1025 / 1024 * kFive ≤ cTwo := by
      unfold cTwo kFive kTwo W3five W7 W31 W127
      norm_num
    calc (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ))
        ≤ 1025 / 1024 * (kFive * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
          mul_le_mul hT hS hZ0 (by norm_num)
      _ = 1025 / 1024 * kFive * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by ring
      _ ≤ cTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right hk hY0

/-- **A gap from a path estimate.** The binary factor and the simple primes have the bound
`C · Π_E`. The retained core and the hub ends have joint weight at most `M`. -/
theorem prefix_gap_of_combined {n : ℕ} (U : Finset ℕ) (hU : U ⊆ repeats n) (C M : ℚ) (D : ℕ)
    (hC : 0 ≤ C)
    (hS : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      C * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ M)
    (hnum : C * M * (1 + 1 / ((D : ℚ) + 1)) ≤ 2) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  have hw := prefix_le U hU
  have hX0 : (0 : ℚ) ≤ ∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤ C * M := by
    calc (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
          (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ p ∈ simples n, (1 + 1 / (p : ℚ))
        = (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ((1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ))) := by
          ring
      _ ≤ (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (C * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
          mul_le_mul_of_nonneg_left hS hX0
      _ = C * ((∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_left hmass hC
  have hD0 : (0 : ℚ) ≤ 1 + 1 / ((D : ℚ) + 1) := by positivity
  exact (mul_le_mul_of_nonneg_right (hw.trans h1) hD0).trans hnum

/-- **The explicit gap for `a ≡ 2 (mod 4)`.** The exponent of 2 is at least 10. The retained
core and the hub ends have joint weight at most `501/500`. Then the retained weight has the
relative deficit `1/500`. No bound on the exponent of 2, on the simple primes or on the omitted
components occurs. -/
theorem prefix_gap_explicit_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 501 / 500) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((499 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_of_combined U hU cTwo (501 / 500) 499 cTwo_nonneg
    (binary_simple_product_le_of_two_mod_four hn ha ha4) hmass
    (by unfold cTwo kTwo W7; norm_num)

/-- In the family of `prefix_gap_explicit_of_two_mod_four`, some omitted repeated component is
at most `1003 ^ 2`. -/
theorem next_component_le_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 501 / 500) :
    ∃ p ∈ repeats n \ U, p ^ n.factorization p ≤ 1003 ^ 2 := by
  classical
  have h := prefix_gap_explicit_of_two_mod_four hn ha ha4 U hU hmass
  have hT : repeats n \ U ⊆ n.primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have split : (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ p ∈ repeats n \ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
    rw [Finset.prod_sdiff hT]
    exact balance_weight hn
  have wpos : (0 : ℚ) < ∏ p ∈ n.primeFactors \ (repeats n \ U),
      (1 + 1 / (p : ℚ) ^ n.factorization p) := Finset.prod_pos fun p _ => by positivity
  have htail : 1 + 1 / (((499 : ℕ) : ℚ) + 1) ≤
      ∏ p ∈ repeats n \ U, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    le_of_mul_le_mul_left (h.trans_eq split.symm) wpos
  obtain ⟨p, hp, hle⟩ := OMA.R_Erdos1052_erdos_1052_R2_H1_R3.next_power
    (T := repeats n \ U) (e := n.factorization) (D := 499)
    (fun p hp => by
      obtain ⟨hm, h2, h1⟩ := mem_repeats.mp (Finset.mem_sdiff.mp hp).1
      have hpp := Nat.prime_of_mem_primeFactors hm
      have := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
      exact ⟨hpp, h2, by omega⟩) htail
  exact ⟨p, hp, hle⟩

/-- **A small repeated prime from a path estimate, with a count.** Let `k` be the number of
the repeated odd primes and of the hub ends together. If `(K / (K - 1)) C < 2`, then some
repeated odd prime is below `K (k + 1)`. -/
theorem exists_repeated_lt_card_of_combined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (K : ℕ) (hK : 2 ≤ K) (C : ℚ) (hC : 0 ≤ C)
    (hS : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      C * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hnum : (K : ℚ) / ((K : ℚ) - 1) * C < 2) :
    ∃ r ∈ repeats n, r < K * ((repeats n).card + (hubEnds n).card + 1) := by
  classical
  by_contra! hbig
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (repeats n).card + (hubEnds n).card := ⟨_, rfl⟩
  rw [← hk] at hbig
  set N : ℚ := (K : ℚ) * ((k : ℚ) + 1) - 1 with hN
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hKq : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have hKk : (2 : ℚ) ≤ (K : ℚ) * ((k : ℚ) + 1) := by nlinarith
  have hNpos : (0 : ℚ) < N := by rw [hN]; linarith
  have hbase : (1 : ℚ) ≤ 1 + 1 / N := by
    have : (0 : ℚ) ≤ 1 / N := by positivity
    linarith
  -- the repeated components
  have hR : ∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      (1 + 1 / N) ^ (repeats n).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
    obtain ⟨hm, _, _⟩ := mem_repeats.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hm
    have he := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    have h1 : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
    have h2 : K * (k + 1) ≤ p ^ n.factorization p := (hbig p hp).trans h1
    have h3 : ((K : ℚ) * ((k : ℚ) + 1)) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast h2
    have h4 : N ≤ (p : ℚ) ^ n.factorization p := by rw [hN]; linarith
    have := one_div_le_one_div_of_le hNpos h4
    linarith
  -- the hub ends
  have hE : ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (1 + 1 / N) ^ (hubEnds n).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
    · have hq3 : 3 ≤ q := by
        obtain ⟨hpr, h2⟩ := simple_prime (Finset.mem_filter.mp hq).1
        have := hpr.two_le
        omega
      have : (3 : ℚ) ≤ q := by exact_mod_cast hq3
      exact div_nonneg (by linarith) (by linarith)
    · obtain ⟨hqs, hrep⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqp, hq2⟩ := simple_prime hqs
      obtain ⟨hm, hl2, _⟩ := mem_repeats.mp hrep
      have hlp := Nat.prime_of_mem_primeFactors hm
      have h1 := two_mul_le hlp hl2 hqp hq2 (lop_spec q).1
      have h2 := hbig (lop q) hrep
      have h3 : 2 * (K * (k + 1)) ≤ q + 1 := by omega
      have h4 : 2 * ((K : ℚ) * ((k : ℚ) + 1)) ≤ (q : ℚ) + 1 := by exact_mod_cast h3
      have h5 : 2 * N ≤ (q : ℚ) - 1 := by rw [hN]; linarith
      have hqm : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have h6 : (2 : ℚ) ≤ ((q : ℚ) - 1) / N := by
        rw [le_div_iff₀ hNpos]; linarith
      rw [div_le_iff₀ hqm]
      have e : (1 + 1 / N) * ((q : ℚ) - 1) = ((q : ℚ) - 1) + ((q : ℚ) - 1) / N := by ring
      rw [e]; linarith
  have hK1 : (0 : ℚ) < (K : ℚ) - 1 := by linarith
  have hpow : (1 + 1 / N) ^ (repeats n).card * (1 + 1 / N) ^ (hubEnds n).card ≤
      (K : ℚ) / ((K : ℚ) - 1) := by
    rw [← pow_add, ← hk]
    have hden : N - (k : ℚ) = ((K : ℚ) - 1) * ((k : ℚ) + 1) := by
      rw [hN]; ring
    have hdpos : (0 : ℚ) < N - (k : ℚ) := by
      rw [hden]; exact mul_pos hK1 (by linarith)
    have hklt : (k : ℚ) < N := by linarith
    refine (small_factor_product hNpos k hklt).trans ?_
    rw [div_le_div_iff₀ hdpos hK1, hden, hN]
    nlinarith
  -- the path estimate and the balance
  have hfull := prefix_le (n := n) (repeats n) (Finset.Subset.refl _)
  rw [Finset.sdiff_self, Finset.sdiff_empty, balance_weight hn] at hfull
  have hX0 : (0 : ℚ) ≤ ∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hY0 := hub_nonneg n
  have hXY : (∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ (K : ℚ) / ((K : ℚ) - 1) :=
    (mul_le_mul hR hE hY0 (pow_nonneg (by linarith) _)).trans hpow
  have h2 := mul_le_mul_of_nonneg_left hS hX0
  have h4 := mul_le_mul_of_nonneg_right hXY hC
  nlinarith [hfull, h2, h4]

/-- The same with the bound `K (a + 2)`. -/
theorem exists_repeated_lt_of_combined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (K : ℕ) (hK : 2 ≤ K) (C : ℚ) (hC : 0 ≤ C)
    (hS : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      C * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hnum : (K : ℚ) / ((K : ℚ) - 1) * C < 2) :
    ∃ r ∈ repeats n, r < K * (n.factorization 2 + 2) := by
  obtain ⟨r, hr, hlt⟩ := exists_repeated_lt_card_of_combined hn K hK C hC hS hnum
  have hcard := card_repeats_add_card_hubEnds_le hn
  exact ⟨r, hr, hlt.trans_le (Nat.mul_le_mul_left K (by omega))⟩

/-- **The count of the low repeated hubs for `a ≡ 2 (mod 4)`.** Let `a ≥ 10`. Let `k` be the
number of the repeated odd primes and of the hub ends together. Then some repeated odd prime is
below `246 (k + 1)`. -/
theorem exists_repeated_lt_card_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    ∃ r ∈ repeats n, r < 246 * ((repeats n).card + (hubEnds n).card + 1) :=
  exists_repeated_lt_card_of_combined hn 246 (by norm_num) cTwo cTwo_nonneg
    (binary_simple_product_le_of_two_mod_four hn ha ha4) (by unfold cTwo kTwo W7; norm_num)

/-- For `a ≡ 2 (mod 4)` and `a ≥ 10`, some repeated odd prime is below `246 (a + 2)`. -/
theorem exists_repeated_lt_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    ∃ r ∈ repeats n, r < 246 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_combined hn 246 (by norm_num) cTwo cTwo_nonneg
    (binary_simple_product_le_of_two_mod_four hn ha ha4) (by unfold cTwo kTwo W7; norm_num)

/-- A repeated prime `r` with exponent `e` is the hub of at most `e` hub ends. -/
theorem card_hub_fiber_le {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ∈ repeats n) :
    ((hubEnds n).filter (fun q => lop q = r)).card ≤ n.factorization r := by
  classical
  obtain ⟨hm, hr2, _⟩ := mem_repeats.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hm
  have hFs : (hubEnds n).filter (fun q => lop q = r) ⊆ n.primeFactors := fun q hq =>
    (mem_simples.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
  have h1 : r ^ ((hubEnds n).filter (fun q => lop q = r)).card ∣
      ∏ q ∈ (hubEnds n).filter (fun q => lop q = r), (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    obtain ⟨hqE, hql⟩ := Finset.mem_filter.mp hq
    have hqs := (Finset.mem_filter.mp hqE).1
    rw [(mem_simples.mp hqs).2.2, pow_one, add_comm]
    exact hql ▸ (lop_spec q).1
  have h2 : ∏ q ∈ (hubEnds n).filter (fun q => lop q = r), (1 + q ^ n.factorization q) ∣
      2 * n := by
    rw [← prod_succ hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hFs
  have hcop : Nat.Coprime (r ^ ((hubEnds n).filter (fun q => lop q = r)).card) 2 :=
    ((Nat.coprime_primes hrp Nat.prime_two).mpr hr2).pow_left _
  have h3 := hcop.dvd_of_dvd_mul_left (h1.trans h2)
  exact (hrp.pow_dvd_iff_le_factorization hn.2.ne').mp h3

/-- The number of the hub ends is at most the sum of the exponents of the repeated primes. -/
theorem card_hubEnds_le_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (hubEnds n).card ≤ ∑ r ∈ repeats n, n.factorization r := by
  classical
  have hmaps : ∀ q ∈ hubEnds n, lop q ∈ repeats n := fun q hq => (Finset.mem_filter.mp hq).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_le_sum fun r hr => card_hub_fiber_le hn hr

/-- **The count in terms of the repeated part only.** For `a ≡ 2 (mod 4)` and `a ≥ 10`, some
repeated odd prime is below `246 (1 + Σ (e + 1))`. The sum is over the repeated odd primes, and
`e` is the exponent. -/
theorem exists_repeated_lt_exponents_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    ∃ r ∈ repeats n, r < 246 * (∑ p ∈ repeats n, (n.factorization p + 1) + 1) := by
  obtain ⟨r, hr, hlt⟩ := exists_repeated_lt_card_of_two_mod_four hn ha ha4
  have h1 := card_hubEnds_le_sum hn
  have h2 : ∑ p ∈ repeats n, (n.factorization p + 1) =
      ∑ p ∈ repeats n, n.factorization p + (repeats n).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨r, hr, hlt.trans_le (Nat.mul_le_mul_left 246 (by omega))⟩

/-- **The dichotomy of the low repeated hubs for `a ≡ 2 (mod 4)`, `a ≥ 10`.** The prime 5 is
repeated, or 5 is simple, `a ≢ 10 (mod 20)` and a repeated odd prime different from 5 is below
`246 (k + 1)`. -/
theorem low_hub_dichotomy_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    5 ∈ repeats n ∨ (5 ∈ simples n ∧ n.factorization 2 % 20 ≠ 10 ∧
      ∃ r ∈ repeats n, r ≠ 5 ∧ r < 246 * ((repeats n).card + (hubEnds n).card + 1)) := by
  have h5m := five_mem_of_two_mod_four hn ha4
  by_cases h1 : n.factorization 5 = 1
  · right
    have h5 : 5 ∈ simples n := mem_simples.mpr ⟨h5m, by norm_num, h1⟩
    obtain ⟨r, hr, hlt⟩ := exists_repeated_lt_card_of_two_mod_four hn ha ha4
    refine ⟨h5, not_ten_mod_twenty_of_five_simple hn h5, r, hr, ?_, hlt⟩
    rintro rfl
    exact (mem_repeats.mp hr).2.2 h1
  · exact Or.inl (mem_repeats.mpr ⟨h5m, by norm_num, h1⟩)

/-- The hub mass of the full number for `a ≡ 2 (mod 4)` and `a ≥ 10`. The repeated components
and the hub ends have joint weight above `251/250`. -/
theorem hub_mass_gt_of_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (ha4 : n.factorization 2 % 4 = 2) :
    251 / 250 < (∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hfull := prefix_le (n := n) (repeats n) (Finset.Subset.refl _)
  rw [Finset.sdiff_self, Finset.sdiff_empty, balance_weight hn] at hfull
  have hS := binary_simple_product_le_of_two_mod_four hn ha ha4
  have hX0 : (0 : ℚ) ≤ ∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h2 := mul_le_mul_of_nonneg_left hS hX0
  have hc : cTwo * (251 / 250) < 2 := by
    unfold cTwo kTwo W7
    norm_num
  have hc0 : 0 < cTwo := by
    unfold cTwo kTwo W7
    norm_num
  by_contra hle
  rw [not_lt] at hle
  have h3 := mul_le_mul_of_nonneg_left hle hc0.le
  nlinarith [hfull, h2, h3]

/- ## Section L. The same weights for an odd `a` and for `4 ∣ a` -/

/-- The constant when no simple prime `q` has `3 ∣ q + 1`. Its value is about `1.762456`. -/
def kOdd : ℚ := 4 / 3 * W7 * W31 * W127 * (2048 / 2047)

/-- The constant when 3 is not simple. Its value is about `1.321842`. -/
def kThree : ℚ := W7 * W31 * W127 * (2048 / 2047)

/-- If no simple prime `q` has `3 ∣ q + 1`, the path estimate holds with the constant
`1.76246`. This is a better constant than `1.92734`. -/
theorem simple_product_le_of_no_three_child_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kOdd * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β₀ 3 = 4 / 3 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have h := chain_refine_max hn β₀ hB
    (fun p hp _ hne => by
      have e3 : lop p = 3 := by
        by_contra h
        exact hne (bd _ h)
      exact absurd (e3 ▸ (lop_spec p).1) (h3 p hp))
    (fun c hc => bd c (by omega)) (4 / 3) (by rw [b3]; norm_num) (by rw [b3])
  unfold kOdd
  exact h

/-- If 3 is not a simple prime of `n`, the path estimate holds with the constant `1.32185`.
This is a better constant than `1.44551`. -/
theorem simple_product_le_of_three_not_simple_refined {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∉ simples n) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kThree * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  obtain ⟨β₀, hβ⟩ : ∃ β₀ : ℕ → ℚ, ∀ p : ℕ, β₀ p = if p = 3 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β₀ 3 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β₀ c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β₀ p ∧ β₀ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have e3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    rw [bd p e3]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have h := chain_refine_max hn β₀ hB
    (fun p _ hl hne => by
      have e3 : lop p = 3 := by
        by_contra h
        exact hne (bd _ h)
      exact absurd (e3 ▸ hl) h3)
    (fun c hc => bd c (by omega)) 1 (by rw [b3]) (by rw [b3])
  rw [one_mul] at h
  unfold kThree
  exact h

/-- For an odd exponent of 2 the path estimate holds with the constant `1.76246`. -/
theorem simple_product_le_of_odd_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hodd : Odd (n.factorization 2)) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kOdd * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  by_cases h : 3 ∈ simples n
  · exact simple_product_le_of_no_three_child_refined hn
      (no_three_child_of_odd hn hodd (mem_simples.mp h).2.2)
  · refine (simple_product_le_of_three_not_simple_refined hn h).trans
      (mul_le_mul_of_nonneg_right ?_ (hub_nonneg n))
    unfold kThree kOdd W7 W31 W127
    norm_num

/-- The path estimate for each exponent of 2 that is not a multiple of 4. -/
theorem simple_product_le_of_not_four_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : n.factorization 2 % 4 ≠ 0) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  by_cases h2 : n.factorization 2 % 4 = 2
  · exact simple_product_le_of_two_mod_four hn h2
  · refine (simple_product_le_of_odd_refined hn (Nat.odd_iff.mpr (by omega))).trans
      (mul_le_mul_of_nonneg_right ?_ (hub_nonneg n))
    unfold kOdd kTwo W7 W31 W127
    norm_num

/-- The binary factor and the simple primes together, for a path estimate with the constant
`kap` and `a ≥ 10`. -/
theorem binary_simple_product_le {n : ℕ} (ha : 10 ≤ n.factorization 2) (kap : ℚ)
    (hS : ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kap * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      1025 / 1024 * kap * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hZ0 : (0 : ℚ) ≤ ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hT := binary_le ha
  have e : (1 : ℚ) + 1 / 2 ^ 10 = 1025 / 1024 := by norm_num
  rw [e] at hT
  calc (1 + 1 / (2 : ℚ) ^ n.factorization 2) * ∏ p ∈ simples n, (1 + 1 / (p : ℚ))
      ≤ 1025 / 1024 * (kap * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
        mul_le_mul hT hS hZ0 (by norm_num)
    _ = 1025 / 1024 * kap * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by ring

theorem kOdd_nonneg : 0 ≤ kOdd := by
  unfold kOdd W7 W31 W127
  norm_num

theorem kThree_nonneg : 0 ≤ kThree := by
  unfold kThree W7 W31 W127
  norm_num

/-- The explicit gap for an odd `a ≥ 10`, with the better constant. The retained core and the
hub ends have joint weight at most `11/10`. Then the retained weight has the relative deficit
`1/33`. The earlier statement has the weight `103/100` and the deficit `1/155`. -/
theorem prefix_gap_explicit_of_odd_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hodd : Odd (n.factorization 2))
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 11 / 10) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((32 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_of_combined U hU (1025 / 1024 * kOdd) (11 / 10) 32
    (mul_nonneg (by norm_num) kOdd_nonneg)
    (binary_simple_product_le ha kOdd (simple_product_le_of_odd_refined hn hodd))
    hmass (by unfold kOdd W7 W31 W127; norm_num)

/-- For an odd `a ≥ 10`, some repeated odd prime is below `9 (k + 1)`. The number `k` counts
the repeated odd primes and the hub ends. -/
theorem exists_repeated_lt_card_of_odd_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hodd : Odd (n.factorization 2)) :
    ∃ r ∈ repeats n, r < 9 * ((repeats n).card + (hubEnds n).card + 1) :=
  exists_repeated_lt_card_of_combined hn 9 (by norm_num) (1025 / 1024 * kOdd)
    (mul_nonneg (by norm_num) kOdd_nonneg)
    (binary_simple_product_le ha kOdd (simple_product_le_of_odd_refined hn hodd))
    (by unfold kOdd W7 W31 W127; norm_num)

/-- For an odd `a ≥ 10`, some repeated odd prime is below `9 (a + 2)`. The earlier bound is
`29 (a + 2)`. -/
theorem exists_repeated_lt_of_odd_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hodd : Odd (n.factorization 2)) :
    ∃ r ∈ repeats n, r < 9 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_combined hn 9 (by norm_num) (1025 / 1024 * kOdd)
    (mul_nonneg (by norm_num) kOdd_nonneg)
    (binary_simple_product_le ha kOdd (simple_product_le_of_odd_refined hn hodd))
    (by unfold kOdd W7 W31 W127; norm_num)

/-- If 3 is not a simple prime of `n` and `a ≥ 10`, some repeated odd prime is below
`3 (a + 2)`. The earlier bound is `4 (a + 2)`. -/
theorem exists_repeated_lt_of_three_not_simple_refined {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 10 ≤ n.factorization 2) (h3 : 3 ∉ simples n) :
    ∃ r ∈ repeats n, r < 3 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_combined hn 3 (by norm_num) (1025 / 1024 * kThree)
    (mul_nonneg (by norm_num) kThree_nonneg)
    (binary_simple_product_le ha kThree (simple_product_le_of_three_not_simple_refined hn h3))
    (by unfold kThree W7 W31 W127; norm_num)

/-- If 5 is not a simple prime of `n` and `a ≥ 10`, some repeated odd prime is below
`68 (a + 2)`. No condition on the residue of `a` is necessary. -/
theorem exists_repeated_lt_of_five_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h5 : 5 ∉ simples n) :
    ∃ r ∈ repeats n, r < 68 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_combined hn 68 (by norm_num) (1025 / 1024 * kFive)
    (mul_nonneg (by norm_num) (by unfold kFive W3five W7 W31 W127; norm_num))
    (binary_simple_product_le ha kFive (simple_product_le_of_five_not_simple hn h5))
    (by unfold kFive W3five W7 W31 W127; norm_num)

theorem kFive_nonneg : 0 ≤ kFive := by
  unfold kFive W3five W7 W31 W127
  norm_num

/-- If 5 is not a simple prime of `n` and `a ≥ 10`, some repeated odd prime is below
`68 (k + 1)`. The number `k` counts the repeated odd primes and the hub ends. -/
theorem exists_repeated_lt_card_of_five_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h5 : 5 ∉ simples n) :
    ∃ r ∈ repeats n, r < 68 * ((repeats n).card + (hubEnds n).card + 1) :=
  exists_repeated_lt_card_of_combined hn 68 (by norm_num) (1025 / 1024 * kFive)
    (mul_nonneg (by norm_num) kFive_nonneg)
    (binary_simple_product_le ha kFive (simple_product_le_of_five_not_simple hn h5))
    (by unfold kFive W3five W7 W31 W127; norm_num)

/-- **The explicit gap when 5 is not simple.** Let `a ≥ 10`. The prime 5 is repeated or 5 does
not divide `n`. The retained core and the hub ends have joint weight at most `101/100`. Then
the retained weight has the relative deficit `1/201`. No condition on the residue of `a` is
necessary. -/
theorem prefix_gap_explicit_of_five_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h5 : 5 ∉ simples n)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 101 / 100) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((200 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_of_combined U hU (1025 / 1024 * kFive) (101 / 100) 200
    (mul_nonneg (by norm_num) kFive_nonneg)
    (binary_simple_product_le ha kFive (simple_product_le_of_five_not_simple hn h5))
    hmass (by unfold kFive W3five W7 W31 W127; norm_num)

/-- **The path estimate for each `a`, with one exception.** The estimate holds with the
constant `1.99175`, unless 3 and 5 are simple and 5 has a simple supplier. -/
theorem simple_product_le_or_chain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (3 ∈ simples n ∧ 5 ∈ simples n ∧ ∃ s ∈ simples n, 5 ∣ s + 1) ∨
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hY0 := hub_nonneg n
  by_cases h5 : 5 ∈ simples n
  swap
  · exact Or.inr ((simple_product_le_of_five_not_simple hn h5).trans
      (mul_le_mul_of_nonneg_right kFive_le_kTwo hY0))
  by_cases hs : ∀ p ∈ simples n, ¬ 5 ∣ p + 1
  · exact Or.inr (simple_product_le_of_five_root hn h5 hs)
  by_cases h3 : 3 ∈ simples n
  · push Not at hs
    exact Or.inl ⟨h3, h5, hs⟩
  · right
    refine (simple_product_le_of_three_not_simple hn h3).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    unfold kTwo W7
    norm_num

/-- The exception of `simple_product_le_or_chain` occurs for `4 ∣ a` only. -/
theorem four_dvd_of_chain {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∈ simples n)
    (h5 : 5 ∈ simples n) (hs : s ∈ simples n) (hd : 5 ∣ s + 1) : 4 ∣ n.factorization 2 := by
  by_contra h4
  by_cases h2 : n.factorization 2 % 4 = 2
  · exact no_five_child_of_two_mod_four hn h2 h5 s hs hd
  · have hodd : Odd (n.factorization 2) := Nat.odd_iff.mpr (by omega)
    exact no_three_child_of_odd hn hodd (mem_simples.mp h3).2.2 5 h5 (by norm_num)

/-- **The case `4 ∣ a`, sharper form.** The path estimate holds with the constant `1.99175`,
unless 3 and 5 are simple and 5 has a simple supplier. In that case a repeated prime `r` with
`r % 3 = 2` divides `2 ^ a + 1`. -/
theorem simple_product_le_of_four_dvd_refined {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha0 : 1 ≤ n.factorization 2) (ha4 : 4 ∣ n.factorization 2) :
    (3 ∈ simples n ∧ 5 ∈ simples n ∧ (∃ s ∈ simples n, 5 ∣ s + 1) ∧
      ∃ r ∈ repeats n, r % 3 = 2 ∧ r ∣ 1 + 2 ^ n.factorization 2) ∨
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kTwo * ∏ r ∈ hubEnds n, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  classical
  rcases simple_product_le_or_chain hn with ⟨h3, h5, hs⟩ | h
  swap
  · exact Or.inr h
  left
  refine ⟨h3, h5, hs, ?_⟩
  obtain ⟨k, hk⟩ := ha4
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hBdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := succ_dvd hn h2m
  have hx : 1 + 2 ^ n.factorization 2 = (2 ^ k) ^ 4 + 1 := by
    rw [hk, mul_comm 4 k, pow_mul, add_comm]
  have hmod : (1 + 2 ^ n.factorization 2) % 3 = 2 := by
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p0, hp0, hp0d, hp03⟩ := exists_prime_mod3 _ hmod
  have hp02 : p0 ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ 1 := by
      have h2 : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      exact (Nat.dvd_add_left h2).mp hp0d
    omega
  have hp0m : p0 ∈ n.primeFactors := odd_prime_mem hn hp0 hp02 (hp0d.trans hBdvd)
  by_cases hp01 : n.factorization p0 = 1
  swap
  · exact ⟨p0, mem_repeats.mpr ⟨hp0m, hp02, hp01⟩, hp03, hp0d⟩
  exfalso
  have hp0s : p0 ∈ simples n := mem_simples.mpr ⟨hp0m, hp02, hp01⟩
  have hpq : p0 = 5 := simple_parent_unique hn h3 hp0s h5 (by omega) (by norm_num)
  rw [hpq, hx] at hp0d
  exact not_dvd_fourth_5 _ hp0d

theorem kTwo_nonneg : 0 ≤ kTwo := by
  unfold kTwo W7
  norm_num

/-- **The explicit gap outside the exception.** Let `a ≥ 10`. The number `n` is outside the
exception of `simple_product_le_or_chain`. The retained core and the hub ends have joint weight
at most `1001/1000`. Then the retained weight has the relative deficit `1/500`. -/
theorem prefix_gap_explicit_of_no_chain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2)
    (hno : ¬ (3 ∈ simples n ∧ 5 ∈ simples n ∧ ∃ s ∈ simples n, 5 ∣ s + 1))
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 1001 / 1000) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((499 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_of_combined U hU (1025 / 1024 * kTwo) (1001 / 1000) 499
    (mul_nonneg (by norm_num) kTwo_nonneg)
    (binary_simple_product_le ha kTwo ((simple_product_le_or_chain hn).resolve_left hno))
    hmass (by unfold kTwo W7; norm_num)

/-- Outside the exception and for `a ≥ 10`, some repeated odd prime is below `317 (k + 1)`.
The number `k` counts the repeated odd primes and the hub ends. -/
theorem exists_repeated_lt_card_of_no_chain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2)
    (hno : ¬ (3 ∈ simples n ∧ 5 ∈ simples n ∧ ∃ s ∈ simples n, 5 ∣ s + 1)) :
    ∃ r ∈ repeats n, r < 317 * ((repeats n).card + (hubEnds n).card + 1) :=
  exists_repeated_lt_card_of_combined hn 317 (by norm_num) (1025 / 1024 * kTwo)
    (mul_nonneg (by norm_num) kTwo_nonneg)
    (binary_simple_product_le ha kTwo ((simple_product_le_or_chain hn).resolve_left hno))
    (by unfold kTwo W7; norm_num)

/- ## Section M. The public hypothesis without the settled families -/

/-- The public hypothesis with three more hypotheses on `n`. Let `a ≥ 10`. For an odd `a` the
retained core and the hub ends have joint weight above `11/10`. For `a ≡ 2 (mod 4)` they have
joint weight above `501/500`. For `4 ∣ a` they have joint weight above `1001/1000`, or 3 and 5
are simple and 5 has a simple supplier. -/
def H2hub2 : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (10 ≤ n.factorization 2 → Odd (n.factorization 2) →
        11 / 10 < (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) →
      (10 ≤ n.factorization 2 → n.factorization 2 % 4 = 2 →
        501 / 500 < (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) →
      (10 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
        (3 ∈ simples n ∧ 5 ∈ simples n ∧ ∃ s ∈ simples n, 5 ∣ s + 1) ∨
        1001 / 1000 < (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

/-- **The settled families can be removed.** The public hypothesis is equivalent to its
restriction to the numbers outside the families of `prefix_gap_explicit_of_odd_refined`,
`prefix_gap_explicit_of_two_mod_four` and `prefix_gap_explicit_of_no_chain`. -/
theorem H2_iff_H2hub2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 ↔ H2hub2 := by
  classical
  constructor
  · intro h c
    obtain ⟨D, hD⟩ := h c
    exact ⟨D, fun n hn hs U hU hprod hpre _ _ _ => hD n hn hs U hU hprod hpre⟩
  · intro h c
    obtain ⟨D, hD⟩ := h c
    refine ⟨max D 499, ?_⟩
    intro n hn hs
    dsimp only
    intro U hU hprod hpre below
    have wpos : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors \
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U),
        (1 + 1 / (p : ℚ) ^ n.factorization p) := Finset.prod_nonneg fun p _ => by positivity
    by_cases hodd : 10 ≤ n.factorization 2 ∧ Odd (n.factorization 2) ∧
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 11 / 10
    · exact gap_mono wpos (le_trans (by norm_num : 32 ≤ 499) (le_max_right D 499))
        (prefix_gap_explicit_of_odd_refined hn hodd.1 hodd.2.1 U hU hodd.2.2)
    by_cases htwo : 10 ≤ n.factorization 2 ∧ n.factorization 2 % 4 = 2 ∧
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 501 / 500
    · exact gap_mono wpos (le_max_right D 499)
        (prefix_gap_explicit_of_two_mod_four hn htwo.1 htwo.2.1 U hU htwo.2.2)
    by_cases hfour : 10 ≤ n.factorization 2 ∧
        ¬ (3 ∈ simples n ∧ 5 ∈ simples n ∧ ∃ s ∈ simples n, 5 ∣ s + 1) ∧
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 1001 / 1000
    · exact gap_mono wpos (le_max_right D 499)
        (prefix_gap_explicit_of_no_chain hn hfour.1 hfour.2.1 U hU hfour.2.2)
    refine gap_mono wpos (le_max_left D 499) ?_
    exact hD n hn hs U hU hprod hpre
      (fun h10 ho => by
        by_contra hle
        exact hodd ⟨h10, ho, not_lt.mp hle⟩)
      (fun h10 h2 => by
        by_contra hle
        exact htwo ⟨h10, h2, not_lt.mp hle⟩)
      (fun h10 _ => by
        by_contra hcon
        rw [not_or] at hcon
        exact hfour ⟨h10, hcon.1, not_lt.mp hcon.2⟩) below

#print axioms chain_refine
#print axioms simple_product_le_of_five_simple
#print axioms simple_product_le_of_five_not_simple
#print axioms simple_product_le_of_two_mod_four
#print axioms prefix_gap_explicit_of_two_mod_four
#print axioms next_component_le_of_two_mod_four
#print axioms exists_repeated_lt_card_of_two_mod_four
#print axioms exists_repeated_lt_of_two_mod_four
#print axioms hub_mass_gt_of_two_mod_four
#print axioms low_hub_dichotomy_of_two_mod_four
#print axioms not_ten_mod_twenty_of_five_simple
#print axioms card_hubEnds_le_sum
#print axioms exists_repeated_lt_exponents_of_two_mod_four
#print axioms exists_second_supplier_of_five
#print axioms five_child_or_repeated_supplier
#print axioms exists_repeated_lt_card_of_five_not_simple
#print axioms prefix_gap_explicit_of_five_not_simple
#print axioms simple_product_le_of_odd_refined
#print axioms simple_product_le_of_not_four_dvd
#print axioms prefix_gap_explicit_of_odd_refined
#print axioms exists_repeated_lt_of_odd_refined
#print axioms exists_repeated_lt_of_three_not_simple_refined
#print axioms exists_repeated_lt_of_five_not_simple
#print axioms simple_product_le_of_five_root
#print axioms simple_product_le_or_chain
#print axioms four_dvd_of_chain
#print axioms simple_product_le_of_four_dvd_refined
#print axioms prefix_gap_explicit_of_no_chain
#print axioms exists_repeated_lt_card_of_no_chain
#print axioms H2_iff_H2hub2

end FableTwoModFour1052
