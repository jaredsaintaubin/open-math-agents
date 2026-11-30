import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Erdős 1052: the deficient prefix product for a fixed retained core

Scratch study of the public hypothesis `H2` of the reduction
`Erdos1052.erdos_1052.R2.H1.R3`. The hypothesis stays open. The note
`FablePrefixGap1052-result.md` gives the mathematics.

Notation. `n` is unitary perfect and `a` is the exponent of 2. A simple prime is an odd prime
of exponent one. A repeated prime is an odd prime of a larger exponent. `U` is the retained set
of repeated primes, `T` is the omitted set, and `w` is the retained weight.

* Section A (`supply_gap`). `w = 2 d / m` in lowest terms. The number `d` is the supply of the
  omitted block from outside. Thus `w (1 + 1 / d) ≤ 2`, and some omitted component is at most
  `(2 d + 3) ^ 2`.
* Section B (`H2_iff_H2pos`). `H2` holds if and only if the next omitted component has a
  bound that depends on the number of retained repeated components only.
* Section C (`simple_product_le`). The path estimate of Graham, with repeated primes present.
  The ends of the paths are Mersenne primes or hub ends. A hub end is a simple prime `q`
  such that the least odd prime factor of `q + 1` is a repeated prime.
* Section D (`prefix_gap_of_small_hub_mass`, `prefix_gap_explicit`). If no simple prime `q`
  has `3 ∣ q + 1`, then `w` is at most the binary factor, the factor of the retained core,
  the constant `1.92734` and the weights of the hub ends.
* Section E (`simple_product_le_of_odd`, `exists_repeated_lt_of_odd`). For an odd `a` the
  estimate needs no hypothesis on 3. For an odd `a ≥ 10` some repeated odd prime is below
  `29 (a + 2)`. If 3 is not a simple prime, some repeated odd prime is below `4 (a + 2)`.
* Section F (`simple_product_le_of_four_dvd`). For `4 ∣ a` the estimate holds with the
  constant `1.9938`, unless a repeated prime `r` with `r % 3 = 2` divides `2 ^ a + 1`.
* Section G (`H2_iff_H2hub`). `H2` is equivalent to its restriction to the numbers outside
  the family of Section E: for an odd `a ≥ 10` the retained core and the hub ends have joint
  weight above `103/100`.

The lemmas of the namespace `Graham` are copies from @adammcarter's accepted proof
`proofs/Erdos1052.erdos_1052.R1.H1.lean`. The script `FablePrefixGap1052_build.sh` makes this
file from its fragments and compiles it.
-/

namespace FablePrefixGap1052

namespace Graham

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem not_dvd_fourth_11 (x : ℕ) : ¬ 11 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 11).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 11, y ^ 4 + 1 ≠ 0) _ h'

theorem not_dvd_fourth_23 (x : ℕ) : ¬ 23 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 23).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 23, y ^ 4 + 1 ≠ 0) _ h'

theorem not_dvd_fourth_5 (x : ℕ) : ¬ 5 ∣ x ^ 4 + 1 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (x ^ 4 + 1) 5).mpr h
  push_cast at h'
  exact (by decide : ∀ y : ZMod 5, y ^ 4 + 1 ≠ 0) _ h'

end Graham

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect
  prod_primeFactors_pow_self primeFactors_ppart)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3 (balance_weight next_power)

/- ## Section 0. Basic facts -/

/-- The simple odd primes of `n`. -/
def simples (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

/-- The repeated odd primes of `n`. -/
def repeats (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)

theorem mem_simples {n p : ℕ} :
    p ∈ simples n ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  unfold simples
  rw [Finset.mem_filter]

theorem mem_repeats {n p : ℕ} :
    p ∈ repeats n ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1 := by
  unfold repeats
  rw [Finset.mem_filter]

theorem simple_prime {n p : ℕ} (hp : p ∈ simples n) : p.Prime ∧ p ≠ 2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_simples.mp hp).1, (mem_simples.mp hp).2.1⟩

/-- The unitary divisor sum of a unitary perfect number, as a product. -/
theorem prod_succ {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  exact hs

theorem succ_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_succ hn]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp

theorem simple_succ_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ simples n) :
    p + 1 ∣ 2 * n := by
  have h := succ_dvd hn (mem_simples.mp hp).1
  rwa [(mem_simples.mp hp).2.2, pow_one, add_comm] at h

theorem odd_prime_mem {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : c.Prime)
    (hc2 : c ≠ 2) (h : c ∣ 2 * n) : c ∈ n.primeFactors := by
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact Nat.mem_primeFactors.mpr ⟨hc, hcop.dvd_of_dvd_mul_left h, hn.2.ne'⟩

/-- A simple odd prime divides exactly one of the numbers `1 + p ^ e`. -/
theorem unique_supplier {n c p p' : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c ∈ simples n) (hp : p ∈ n.primeFactors) (hp' : p' ∈ n.primeFactors)
    (hd : c ∣ 1 + p ^ n.factorization p) (hd' : c ∣ 1 + p' ^ n.factorization p') :
    p = p' := by
  classical
  by_contra hne
  obtain ⟨hcp, hc2⟩ := simple_prime hc
  have hsub : ({p, p'} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have h1 : (1 + p ^ n.factorization p) * (1 + p' ^ n.factorization p') ∣ 2 * n := by
    rw [← prod_succ hn]
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
    rwa [Finset.prod_pair hne] at this
  have h2 : c ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hd hd').trans h1
  have hcop : Nat.Coprime (c ^ 2) 2 := ((Nat.coprime_primes hcp Nat.prime_two).mpr hc2).pow_left 2
  have h3 : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2
  have h4 : 2 ≤ n.factorization c := (hcp.pow_dvd_iff_le_factorization hn.2.ne').mp h3
  have h5 := (mem_simples.mp hc).2.2
  omega

/- ## Section A. The supply of the omitted block and the gap it forces

`T` is a nonempty set of primes of `n`. The numbers are
`t = ∏_T p^e`, `N = ∏_{outside T} (1 + p^e)` and `M = ∏_{outside T} p^e`.
The supply of `T` from outside is `d = gcd t N`. -/

theorem supply_cross {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) (hne : T.Nonempty) :
    (∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)) *
      (Nat.gcd (∏ p ∈ T, p ^ n.factorization p)
        (∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)) + 1) ≤
    2 * (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) *
      Nat.gcd (∏ p ∈ T, p ^ n.factorization p)
        (∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)) := by
  classical
  set t := ∏ p ∈ T, p ^ n.factorization p with ht
  set N := ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p) with hN
  set M := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p with hM
  set S := ∏ p ∈ T, (1 + p ^ n.factorization p) with hS
  set d := Nat.gcd t N with hd
  have hbal : N * S = 2 * (M * t) := by
    have h1 : N * S = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_sdiff hT
    have h2 : M * t = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_sdiff hT
    rw [h1, h2, prod_succ hn, prod_primeFactors_pow_self hn.2.ne']
  have ppos : ∀ p ∈ T, 0 < p ^ n.factorization p := fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have tpos : 0 < t := Finset.prod_pos ppos
  have hlt : t < S :=
    Finset.prod_lt_prod_of_nonempty ppos (fun p _ => by omega) hne
  have hdvd : t ∣ d * S := by
    have h1 : t ∣ t * S := dvd_mul_right _ _
    have h2 : t ∣ N * S := by
      rw [hbal]
      exact ⟨2 * M, by ring⟩
    have h3 := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_right] at h3
  have hdvd2 : t ∣ d * S - d * t := Nat.dvd_sub hdvd (dvd_mul_left _ _)
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ tpos
  have hlt2 : d * t < d * S := Nat.mul_lt_mul_of_pos_left hlt dpos
  have hle : t ≤ d * S - d * t := Nat.le_of_dvd (by omega) hdvd2
  have key : (d + 1) * t ≤ d * S := by
    have : (d + 1) * t = d * t + t := by ring
    omega
  have fin : N * (d + 1) * t ≤ 2 * M * d * t := by
    calc N * (d + 1) * t = N * ((d + 1) * t) := by ring
      _ ≤ N * (d * S) := Nat.mul_le_mul_left _ key
      _ = (N * S) * d := by ring
      _ = 2 * M * d * t := by rw [hbal]; ring
  exact Nat.le_of_mul_le_mul_right fin tpos

/-- The product of `1 + 1 / p ^ e` over a set of primes of `n`, as a quotient. -/
theorem weight_eq_div {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    (∏ p ∈ A, (1 + 1 / (p : ℚ) ^ n.factorization p)) =
      ((∏ p ∈ A, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
        ((∏ p ∈ A, p ^ n.factorization p : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hA hp)).pos
  have hq' : (0 : ℚ) < (p : ℚ) ^ n.factorization p := pow_pos hq _
  field_simp
  ring

/-- **Supply gap.** The retained weight `w` satisfies `w * (1 + 1 / d) ≤ 2`, where `d` is the
supply of the omitted set `T` from outside. No condition on the exponents of `T` is necessary. -/
theorem supply_gap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) (hne : T.Nonempty) :
    (∏ p ∈ n.primeFactors \ T, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / ((Nat.gcd (∏ p ∈ T, p ^ n.factorization p)
        (∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p)) : ℕ) : ℚ)) ≤ 2 := by
  classical
  have h := supply_cross hn hT hne
  rw [weight_eq_div Finset.sdiff_subset]
  set t := ∏ p ∈ T, p ^ n.factorization p with ht
  set N := ∏ p ∈ n.primeFactors \ T, (1 + p ^ n.factorization p) with hN
  set M := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p with hM
  set d := Nat.gcd t N with hd
  have tpos : 0 < t := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have Mpos : 0 < M := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos _
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ tpos
  have hM' : (0 : ℚ) < M := by exact_mod_cast Mpos
  have hd' : (0 : ℚ) < d := by exact_mod_cast dpos
  have hq : (N : ℚ) * ((d : ℚ) + 1) ≤ 2 * (M : ℚ) * (d : ℚ) := by exact_mod_cast h
  have e : (N : ℚ) / M * (1 + 1 / (d : ℚ)) = (N : ℚ) * ((d : ℚ) + 1) / ((M : ℚ) * d) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos hM' hd')]
  linarith

/-- The supply gap in the exact shape of the public hypothesis: a bound `D + 1` on the supply
of the omitted repeated components gives the relative deficit `1 / (D + 1)`. -/
theorem prefix_gap_of_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (U : Finset ℕ) (D : ℕ)
    (hne : (repeats n \ U).Nonempty)
    (hsup : Nat.gcd (∏ p ∈ repeats n \ U, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + p ^ n.factorization p)) ≤ D + 1) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  classical
  have hT : repeats n \ U ⊆ n.primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have h := supply_gap hn hT hne
  set w := ∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p) with hw
  set d := Nat.gcd (∏ p ∈ repeats n \ U, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + p ^ n.factorization p)) with hd
  have wpos : 0 ≤ w := Finset.prod_nonneg fun p _ => by positivity
  have tpos : 0 < ∏ p ∈ repeats n \ U, p ^ n.factorization p := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ tpos
  have hd' : (0 : ℚ) < d := by exact_mod_cast dpos
  have hle : (d : ℚ) ≤ (D : ℚ) + 1 := by exact_mod_cast hsup
  refine le_trans (mul_le_mul_of_nonneg_left ?_ wpos) h
  have := one_div_le_one_div_of_le hd' hle
  linarith

/-- With supply `d`, some omitted repeated component is at most `(2 d + 3) ^ 2`. -/
theorem next_component_le_of_supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (U : Finset ℕ)
    (hne : (repeats n \ U).Nonempty) :
    ∃ p ∈ repeats n \ U, p ^ n.factorization p ≤
      (2 * Nat.gcd (∏ p ∈ repeats n \ U, p ^ n.factorization p)
        (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + p ^ n.factorization p)) + 3) ^ 2 := by
  classical
  have hT : repeats n \ U ⊆ n.primeFactors :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  set d := Nat.gcd (∏ p ∈ repeats n \ U, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + p ^ n.factorization p)) with hd
  have tpos : 0 < ∏ p ∈ repeats n \ U, p ^ n.factorization p := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ tpos
  have h := prefix_gap_of_supply hn U (d - 1) hne (by omega)
  set w := ∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p) with hw
  have split : w * (∏ p ∈ repeats n \ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
    rw [hw, Finset.prod_sdiff hT]
    exact balance_weight hn
  have wpos : 0 < w := Finset.prod_pos fun p _ => by positivity
  have htail : 1 + 1 / (((d - 1 : ℕ) : ℚ) + 1) ≤
      ∏ p ∈ repeats n \ U, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    le_of_mul_le_mul_left (h.trans_eq split.symm) wpos
  obtain ⟨p, hp, hle⟩ := next_power (T := repeats n \ U) (e := n.factorization) (D := d - 1)
    (fun p hp => by
      obtain ⟨hm, h2, h1⟩ := mem_repeats.mp (Finset.mem_sdiff.mp hp).1
      have hpp := Nat.prime_of_mem_primeFactors hm
      have := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
      exact ⟨hpp, h2, by omega⟩) htail
  refine ⟨p, hp, hle.trans ?_⟩
  have : 2 * (d - 1) + 5 = 2 * d + 3 := by omega
  rw [this]

/- ## Section B. Bounds by position

`H2` gives, for each retained product `c`, a bound on the next repeated component. The bound
can depend on the number of retained repeated components only. -/

/-- The public hypothesis gives a bound on the next omitted component. -/
theorem next_of_H2 (D : ℕ → ℕ)
    (hD : ∀ c n : ℕ, Erdos1052.IsUnitaryPerfect n →
      4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
        (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
        let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
        w < 2 → w * (1 + 1 / ((D c : ℚ) + 1)) ≤ 2)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hpre : ∀ i ∈ U, ∀ j ∈ repeats n \ U, i ^ n.factorization i ≤ j ^ n.factorization j)
    (hne : (repeats n \ U).Nonempty) :
    ∃ p ∈ repeats n \ U,
      p ^ n.factorization p ≤ (2 * D (∏ p ∈ U, p ^ n.factorization p) + 5) ^ 2 := by
  classical
  let T := repeats n \ U
  let w (p : ℕ) := 1 + 1 / (p : ℚ) ^ n.factorization p
  have hsub : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have split : (∏ p ∈ n.primeFactors \ T, w p) * (∏ p ∈ T, w p) = 2 := by
    rw [Finset.prod_sdiff hsub]
    exact balance_weight hn
  have pos : 0 < ∏ p ∈ n.primeFactors \ T, w p :=
    Finset.prod_pos fun p _ => by dsimp [w]; positivity
  have hR (p : ℕ) (hp : p ∈ repeats n) : p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p := by
    obtain ⟨hh, h2, he⟩ := mem_repeats.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hh
    have := hpp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hh)
    exact ⟨hpp, h2, by omega⟩
  obtain ⟨t, ht⟩ := hne
  have tail : 1 < ∏ p ∈ T, w p := by
    have htp := (hR t (Finset.mem_sdiff.mp ht).1).1
    have hq : (0 : ℚ) < t := by exact_mod_cast htp.pos
    have h1 : 1 < w t := by
      dsimp [w]; linarith [one_div_pos.mpr (pow_pos hq (n.factorization t))]
    have hrest : 1 ≤ ∏ p ∈ T.erase t, w p := Finset.one_le_prod fun p _ => by
      dsimp [w]
      have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ n.factorization p := by positivity
      linarith
    rw [← Finset.mul_prod_erase T w ht]
    exact h1.trans_le (le_mul_of_one_le_right (by linarith) hrest)
  have below : (∏ p ∈ n.primeFactors \ T, w p) < 2 := by
    rw [← split]
    exact lt_mul_of_one_lt_right pos tail
  have gap := hD (∏ p ∈ U, p ^ n.factorization p) n hn hs U hU rfl hpre below
  have htail : 1 + 1 / ((D (∏ p ∈ U, p ^ n.factorization p) : ℚ) + 1) ≤ ∏ p ∈ T, w p :=
    le_of_mul_le_mul_left (gap.trans_eq split.symm) pos
  exact next_power (fun p hp => hR p (Finset.mem_sdiff.mp hp).1) htail

/-- A size bound for a prefix with `k` components, from a bound `F` on the next component. -/
def prefBound (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prefBound F k * (Finset.range (prefBound F k + 1)).sup F

theorem prefix_product_le (F : ℕ → ℕ) (f : ℕ → ℕ) (R : Finset ℕ)
    (next : ∀ U : Finset ℕ, U ⊆ R → (∀ i ∈ U, ∀ j ∈ R \ U, f i ≤ f j) → (R \ U).Nonempty →
      ∃ p ∈ R \ U, f p ≤ F (∏ p ∈ U, f p)) :
    ∀ k : ℕ, ∀ U : Finset ℕ, U ⊆ R → (∀ i ∈ U, ∀ j ∈ R \ U, f i ≤ f j) → U.card = k →
      ∏ p ∈ U, f p ≤ prefBound F k := by
  classical
  intro k
  induction k with
  | zero =>
    intro U _ _ hc
    rw [Finset.card_eq_zero.mp hc]
    simp [prefBound]
  | succ k ih =>
    intro U hU hpre hc
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image f hne
    have hsub' : U.erase m ⊆ R := (Finset.erase_subset _ _).trans hU
    have hpre' : ∀ i ∈ U.erase m, ∀ j ∈ R \ U.erase m, f i ≤ f j := by
      intro i hi j hj
      have hiU := Finset.mem_of_mem_erase hi
      obtain ⟨hjR, hjn⟩ := Finset.mem_sdiff.mp hj
      by_cases hjU : j ∈ U
      · have hjm : j = m := by
          by_contra hne'
          exact hjn (Finset.mem_erase.mpr ⟨hne', hjU⟩)
        rw [hjm]
        exact hmax i hiU
      · exact hpre i hiU j (Finset.mem_sdiff.mpr ⟨hjR, hjU⟩)
    have hmR : m ∈ R \ U.erase m :=
      Finset.mem_sdiff.mpr ⟨hU hm, fun h => (Finset.mem_erase.mp h).1 rfl⟩
    have hcard : (U.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have hprev := ih (U.erase m) hsub' hpre' hcard
    obtain ⟨p, hp, hpF⟩ := next (U.erase m) hsub' hpre' ⟨m, hmR⟩
    have hmp : f m ≤ f p := by
      obtain ⟨hpR, hpn⟩ := Finset.mem_sdiff.mp hp
      by_cases hpU : p ∈ U
      · have hpm : p = m := by
          by_contra hne'
          exact hpn (Finset.mem_erase.mpr ⟨hne', hpU⟩)
        rw [hpm]
      · exact hpre m hm p (Finset.mem_sdiff.mpr ⟨hpR, hpU⟩)
    have hsup : F (∏ p ∈ U.erase m, f p) ≤ (Finset.range (prefBound F k + 1)).sup F :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    rw [← Finset.mul_prod_erase U f hm]
    change f m * ∏ p ∈ U.erase m, f p ≤
      prefBound F k * (Finset.range (prefBound F k + 1)).sup F
    rw [mul_comm]
    exact Nat.mul_le_mul hprev (hmp.trans (hpF.trans hsup))

/-- The positional form of the public hypothesis. The bound on the next omitted component
depends on the number of retained repeated components only. -/
def H2pos : Prop :=
  ∃ G : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → ∃ p ∈ R \ U, p ^ n.factorization p ≤ G U.card

theorem H2pos_of_H2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 → H2pos := by
  classical
  intro h2
  choose D hD using h2
  let F (c : ℕ) := (2 * D c + 5) ^ 2
  refine ⟨fun k => (Finset.range (prefBound F k + 1)).sup F, ?_⟩
  intro n hn hs
  dsimp only
  intro U hU hpre hne
  have next : ∀ V : Finset ℕ, V ⊆ repeats n →
      (∀ i ∈ V, ∀ j ∈ repeats n \ V, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (repeats n \ V).Nonempty →
      ∃ p ∈ repeats n \ V, p ^ n.factorization p ≤ F (∏ p ∈ V, p ^ n.factorization p) :=
    fun V hV hpV hnV => next_of_H2 D hD hn hs V hV hpV hnV
  have hb := prefix_product_le F (fun p => p ^ n.factorization p) (repeats n) next
    U.card U hU hpre rfl
  obtain ⟨p, hp, hpF⟩ := next U hU hpre hne
  exact ⟨p, hp, hpF.trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))⟩

theorem H2_of_H2pos : H2pos → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 := by
  classical
  rintro ⟨G, hG⟩ c
  refine ⟨G c.primeFactors.card, ?_⟩
  intro n hn hs
  dsimp only
  intro U hU hprod hpre below
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R \ U
  let f (p : ℕ) := p ^ n.factorization p
  let g (p : ℕ) := 1 + 1 / ((f p : ℕ) : ℚ)
  let w := ∏ p ∈ n.primeFactors \ T, g p
  have hsub : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < f p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have one (p : ℕ) : 1 ≤ g p := by
    dsimp [g]; linarith [show (0 : ℚ) ≤ 1 / (f p : ℚ) by positivity]
  have wpos : 0 ≤ w := Finset.prod_nonneg fun p _ => (zero_le_one.trans (one p))
  have split : w * (∏ p ∈ T, g p) = 2 := by
    dsimp only [w]
    rw [Finset.prod_sdiff hsub]
    simpa [g, f] using balance_weight hn
  have hw : w < 2 := by simpa [w, T, R, g, f] using below
  suffices goal : w * (1 + 1 / ((G c.primeFactors.card : ℕ) + 1 : ℚ)) ≤ 2 by
    simpa [w, T, R, g, f] using goal
  have nonempty : T.Nonempty := by
    by_contra! he
    rw [he, Finset.prod_empty, mul_one] at split
    linarith
  have hcard : U.card = c.primeFactors.card := by
    rw [← hprod, primeFactors_ppart (hU.trans (Finset.filter_subset _ _))]
  obtain ⟨p, hp, hle⟩ := hG n hn hs U hU hpre nonempty
  rw [hcard] at hle
  have hp0 : 0 < (f p : ℚ) := by exact_mod_cast pos p (hsub hp)
  have hle' : (f p : ℚ) ≤ ((G c.primeFactors.card : ℕ) : ℚ) + 1 := by
    have h : f p ≤ G c.primeFactors.card := hle
    exact_mod_cast Nat.le_succ_of_le h
  have hrest : 1 ≤ ∏ q ∈ T.erase p, g q := Finset.one_le_prod fun q _ => one q
  rw [← split, ← Finset.mul_prod_erase T g hp]
  apply mul_le_mul_of_nonneg_left _ wpos
  exact (add_le_add_right (one_div_le_one_div_of_le hp0 hle') 1).trans
    (le_mul_of_one_le_right (zero_le_one.trans (one p)) hrest)

/-- **Positional equivalence.** The public hypothesis holds if and only if the next omitted
component has a bound that depends on the number of retained components only. -/
theorem H2_iff_H2pos : OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 ↔ H2pos :=
  ⟨H2pos_of_H2, H2_of_H2pos⟩

/- ## Section C. The path estimate with repeated primes present -/

open Graham

/-- The least odd prime factor of `p + 1`. The value is `1` when `p + 1` is a power of 2. -/
def lop (p : ℕ) : ℕ := Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2)

theorem lop_spec (p : ℕ) : lop p ∣ p + 1 ∧ (lop p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
    (lop p ≠ 1 → (lop p).Prime ∧ lop p ≠ 2) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → lop p ≤ c) := by
  unfold lop
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

/-- A hub end is a simple odd prime `q` such that the least odd prime factor of `q + 1` is a
repeated prime of `n`. -/
def hubEnds (n : ℕ) : Finset ℕ := (simples n).filter (fun q => lop q ∈ repeats n)

/-- **Path estimate with repeated primes.** The weight `β` lies between `1 + 1 / p` and
`(p + 1) / (p - 1)` on the simple primes and is consistent along the kept edges. Then the
product over the simple primes is at most the weights of the Mersenne ends and the hub ends. -/
theorem simple_product_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (β : ℕ → ℚ)
    (hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ simples n, lop p ∈ simples n →
      β (lop p) ≠ (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1) →
      (1 + 1 / ((lop p : ℕ) : ℚ)) * β p ≤ β (lop p))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * ∏ q ∈ hubEnds n, β q := by
  classical
  set P := simples n with hPdef
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => simple_prime hp
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hchild : ∀ p ∈ P, lop p ∈ P → (lop p).Prime ∧ lop p ≠ 2 ∧ lop p ∣ p + 1 :=
    fun p _ h => ⟨(hP _ h).1, (hP _ h).2, (lop_spec p).1⟩
  have hsucc : ∀ p ∈ P, 1 + p ^ n.factorization p = p + 1 := fun p hp => by
    rw [(mem_simples.mp hp).2.2, pow_one, add_comm]
  have hpath := path_bound lop β P.card P rfl hpos
    (fun p hp h => by
      obtain ⟨hc, hc2, hd⟩ := hchild p hp h
      have := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd
      have := hc.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hd : lop p ∣ 1 + p ^ n.factorization p := by
        rw [hsucc p hp]; exact (lop_spec p).1
      have hd' : lop p ∣ 1 + p' ^ n.factorization p' := by
        rw [hsucc p' hp', he]; exact (lop_spec p').1
      exact unique_supplier hn h (mem_simples.mp hp).1 (mem_simples.mp hp').1 hd hd')
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      obtain ⟨hc, hc2, hd⟩ := hchild p hp h
      by_cases hsp : β (lop p) = (((lop p : ℕ) : ℚ) + 1) / (((lop p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((lop p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.two_le (two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd))
      · exact h4 p hp h hsp)
  set L := P.filter (fun q => lop q ∉ P) with hL
  have hLP : ∀ q ∈ L, q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  -- The ends with an odd prime factor are the hub ends.
  have hhub : L.filter (fun q => ¬ lop q = 1) = hubEnds n := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqL, hne1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hqL
      obtain ⟨hc, hc2⟩ := (lop_spec q).2.2.1 hne1
      have hmem : lop q ∈ n.primeFactors :=
        odd_prime_mem hn hc hc2 ((lop_spec q).1.trans (simple_succ_dvd hn hqP))
      exact Finset.mem_filter.mpr ⟨hqP, mem_repeats.mpr
        ⟨hmem, hc2, fun h => hgq (mem_simples.mpr ⟨hmem, hc2, h⟩)⟩⟩
    · intro hq
      obtain ⟨hqP, hrep⟩ := Finset.mem_filter.mp hq
      obtain ⟨hm, _, hf⟩ := mem_repeats.mp hrep
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hqP, fun h => hf (mem_simples.mp h).2.2⟩, fun h => ?_⟩
      rw [h] at hm
      exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors hm)
  set Mer := L.filter (fun q => lop q = 1) with hMer
  have hMerL : ∀ q ∈ Mer, q ∈ L := fun q hq => (Finset.mem_filter.mp hq).1
  have hleaf : ∀ q ∈ Mer, ∃ k, q + 1 = 2 ^ k := fun q hq =>
    (lop_spec q).2.1 (Finset.mem_filter.mp hq).2
  have hsplit := Finset.prod_filter_mul_prod_filter_not Mer (fun q => q < 8191) β
  have hsmall : ∏ q ∈ Mer.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : Mer.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqM, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hleaf q hqM
      have := mersenne_small (hP q (hLP q (hMerL q hqM))).1 hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hβpos i (hLP i (hMerL i (Finset.mem_filter.mp hi).1))).le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ Mer.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ Mer.filter (fun q => ¬ q < 8191), q ∈ Mer ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ Mer.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ Mer.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβpos q (hLP q (hMerL q (hmemT q hq).1))).le)
        (fun q hq => (hB q (hLP q (hMerL q (hmemT q hq).1))).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hleaf q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hleaf q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
  have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
  have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
  have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
  have hprodM : ∏ q ∈ Mer, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    rw [← hsplit]
    refine mul_le_mul hsmall htail ?_ (by positivity)
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (hMerL q (Finset.mem_filter.mp hq).1))).le
  have hhubpos : (0 : ℚ) ≤ ∏ q ∈ hubEnds n, β q := Finset.prod_nonneg fun q hq =>
    (hβpos q (Finset.mem_filter.mp hq).1).le
  have hLsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => lop q = 1) β
  rw [hhub] at hLsplit
  calc ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, β q := hpath
    _ = (∏ q ∈ Mer, β q) * ∏ q ∈ hubEnds n, β q := hLsplit.symm
    _ ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * ∏ q ∈ hubEnds n, β q :=
        mul_le_mul_of_nonneg_right hprodM hhubpos

/-- `3` is not a hub end, because `3 + 1` is a power of 2. -/
theorem three_notMem_hubEnds (n : ℕ) : 3 ∉ hubEnds n := by
  intro h
  obtain ⟨_, hrep⟩ := Finset.mem_filter.mp h
  obtain ⟨hm, h2, _⟩ := mem_repeats.mp hrep
  have hpr := Nat.prime_of_mem_primeFactors hm
  have hd : lop 3 ∣ 2 ^ 2 := (lop_spec 3).1
  exact h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow hd))

/-- If no simple prime `q` has `3 ∣ q + 1`, then the product over the simple primes is at most
`(4/3)(4/3)(16/15)(64/63)(2048/2047)`, about `1.92734`, times the weights of the hub ends. -/
theorem simple_product_le_of_no_three_child {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    rw [bd p e3]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have key := simple_product_le hn β hB
    (fun p hp _ hne => by
      have e3 : lop p = 3 := by
        by_contra h
        exact hne (bd _ h)
      exact absurd (e3 ▸ (lop_spec p).1) (h3 p hp))
    (by rw [b3, b7, b31, b127]; norm_num)
  rw [b3, b7, b31, b127] at key
  have e : ∏ q ∈ hubEnds n, β q = ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_congr rfl fun q hq => bd q (fun h => three_notMem_hubEnds n (h ▸ hq))
  rwa [e] at key

/-- If `3` is not a simple prime of `n`, then the product over the simple primes is at most
`(4/3)(16/15)(64/63)(2048/2047)`, about `1.44550`, times the weights of the hub ends. -/
theorem simple_product_le_of_three_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∉ simples n) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 1 := by rw [hβ]; norm_num
  have b7 : β 7 = 4 / 3 := by rw [hβ]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [hβ]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 => by
    rw [hβ, if_neg e3]
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have e3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    rw [bd p e3]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have key := simple_product_le hn β hB
    (fun p _ hl hne => by
      have e3 : lop p = 3 := by
        by_contra h
        exact hne (bd _ h)
      exact absurd (e3 ▸ hl) h3)
    (by rw [b3, b7, b31, b127]; norm_num)
  rw [b3, b7, b31, b127, one_mul] at key
  have e : ∏ q ∈ hubEnds n, β q = ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_congr rfl fun q hq => bd q (fun h => three_notMem_hubEnds n (h ▸ hq))
  rwa [e] at key

/- ## Section D. The deficient prefix product -/

/-- The retained weight is at most the binary factor, the factor of the retained core and the
product over the simple primes. -/
theorem prefix_le {n : ℕ} (U : Finset ℕ) (hU : U ⊆ repeats n) :
    ∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) := by
  classical
  have f1 : ∀ p : ℕ, (1 : ℚ) ≤ 1 + 1 / (p : ℚ) ^ n.factorization p := fun p => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ n.factorization p := by positivity
    linarith
  have hsub : n.primeFactors \ (repeats n \ U) ⊆ insert 2 (U ∪ simples n) := by
    intro p hp
    obtain ⟨hm, hnot⟩ := Finset.mem_sdiff.mp hp
    by_cases h2 : p = 2
    · subst h2; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    by_cases h1 : n.factorization p = 1
    · exact Or.inr (mem_simples.mpr ⟨hm, h2, h1⟩)
    · left
      by_contra hu
      exact hnot (Finset.mem_sdiff.mpr ⟨mem_repeats.mpr ⟨hm, h2, h1⟩, hu⟩)
  have h2U : 2 ∉ U ∪ simples n := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (mem_repeats.mp (hU h)).2.1 rfl
    · exact (mem_simples.mp h).2.1 rfl
  have hdisj : Disjoint U (simples n) := by
    rw [Finset.disjoint_left]
    intro p hp hs
    exact (mem_repeats.mp (hU hp)).2.2 (mem_simples.mp hs).2.2
  have e : ∏ p ∈ simples n, (1 + 1 / (p : ℚ) ^ n.factorization p) =
      ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) :=
    Finset.prod_congr rfl fun p hp => by rw [(mem_simples.mp hp).2.2, pow_one]
  calc ∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      ≤ ∏ p ∈ insert 2 (U ∪ simples n), (1 + 1 / (p : ℚ) ^ n.factorization p) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun p _ => le_trans zero_le_one (f1 p)) (fun p _ _ => f1 p)
    _ = (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
          (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) := by
        rw [Finset.prod_insert h2U, Finset.prod_union hdisj, e]
        push_cast
        ring

/-- If no simple prime `q` has `3 ∣ q + 1`, the retained weight is at most the binary factor,
the factor of the retained core, the constant `1.92734` and the weights of the hub ends. -/
theorem prefix_le_of_no_three_child {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) (U : Finset ℕ) (hU : U ⊆ repeats n) :
    ∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) := by
  refine (prefix_le U hU).trans (mul_le_mul_of_nonneg_left
    (simple_product_le_of_no_three_child hn h3) ?_)
  have : (0 : ℚ) ≤ ∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun p _ => by positivity
  positivity

/-- **A gap from a small hub mass.** The statement has the shape of the public hypothesis.
No bound on the exponent of 2, on the simple primes or on the omitted components occurs. -/
theorem prefix_gap_of_small_hub_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) (U : Finset ℕ) (hU : U ⊆ repeats n) (D : ℕ)
    (hsmall : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        (1 + 1 / ((D : ℚ) + 1)) ≤ 2) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_right (prefix_le_of_no_three_child hn h3 U hU) ?_) hsmall
  positivity

/-- The weights of the hub ends are nonnegative. -/
theorem hub_nonneg (n : ℕ) :
    (0 : ℚ) ≤ ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
  Finset.prod_nonneg fun q hq => by
    have hq3 : 3 ≤ q := by
      obtain ⟨hpr, h2⟩ := simple_prime (Finset.mem_filter.mp hq).1
      have := hpr.two_le
      omega
    have : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    exact div_nonneg (by linarith) (by linarith)

/-- An explicit instance. The exponent of 2 is at least 10. The product over the simple
primes satisfies the path estimate with the constant `1.92734`. The retained core and the hub
ends have joint weight at most `103/100`. Then the retained weight has the relative deficit
`1/155`. -/
theorem prefix_gap_explicit_of_bound {n : ℕ} (ha : 10 ≤ n.factorization 2)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hS : ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 103 / 100) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((154 : ℕ) : ℚ) + 1)) ≤ 2 := by
  have hpre0 : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) := by
    have : (0 : ℚ) ≤ ∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
      Finset.prod_nonneg fun p _ => by positivity
    positivity
  have hw := (prefix_le U hU).trans (mul_le_mul_of_nonneg_left hS hpre0)
  refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) ?_
  have hT : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
    have : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hT0 : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ n.factorization 2 := by positivity
  set X := ∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p) with hX
  set Y := ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) with hY
  have hX0 : 0 ≤ X := Finset.prod_nonneg fun p _ => by positivity
  have hY0 : 0 ≤ Y := hub_nonneg n
  have hXY0 : 0 ≤ X * Y := mul_nonneg hX0 hY0
  have step : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * (X * Y) ≤ 1025 / 1024 * (103 / 100) :=
    mul_le_mul hT hmass hXY0 (by norm_num)
  have e : (1 + 1 / (2 : ℚ) ^ n.factorization 2) * X *
      ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) * Y) *
      (1 + 1 / (((154 : ℕ) : ℚ) + 1)) =
      ((1 + 1 / (2 : ℚ) ^ n.factorization 2) * (X * Y)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) * (156 / 155)) := by
    push_cast
    ring
  rw [e]
  calc ((1 + 1 / (2 : ℚ) ^ n.factorization 2) * (X * Y)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) * (156 / 155))
      ≤ (1025 / 1024 * (103 / 100)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) * (156 / 155)) :=
        mul_le_mul_of_nonneg_right step (by norm_num)
    _ ≤ 2 := by norm_num

/-- The explicit instance when no simple prime `q` has `3 ∣ q + 1`. -/
theorem prefix_gap_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1)
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 103 / 100) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((154 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_explicit_of_bound ha U hU (simple_product_le_of_no_three_child hn h3) hmass

/-- The hub mass of the full number. If no simple prime `q` has `3 ∣ q + 1`, then the binary
factor, the repeated components and the hub ends carry at least the factor `2 / 1.92734`. -/
theorem hub_mass_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) := by
  have h := prefix_le_of_no_three_child hn h3 (repeats n) (Finset.Subset.refl _)
  rwa [Finset.sdiff_self, Finset.sdiff_empty, balance_weight hn] at h

/-- The same with the constant `1.44550` when `3` is not a simple prime of `n`. This case
contains every unitary perfect number that is prime to 3. -/
theorem hub_mass_lower_of_three_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∉ simples n) :
    2 ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
        ((4 / 3 * (16 / 15) * (64 / 63)) * (2048 / 2047) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) := by
  have h := prefix_le (n := n) (repeats n) (Finset.Subset.refl _)
  rw [Finset.sdiff_self, Finset.sdiff_empty, balance_weight hn] at h
  refine h.trans (mul_le_mul_of_nonneg_left (simple_product_le_of_three_not_simple hn h3) ?_)
  have : (0 : ℚ) ≤ ∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun p _ => by positivity
  positivity

/-- The hypothesis on 3 holds when the exponent of 2 is odd and 3 is a simple prime. -/
theorem no_three_child_of_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hodd : Odd (n.factorization 2)) (h31 : n.factorization 3 = 1) :
    ∀ q ∈ simples n, ¬ 3 ∣ q + 1 := by
  intro q hq hd
  have hsupp : ∀ p : ℕ, n.factorization p ≠ 0 → p ∈ n.primeFactors := fun p hp => by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hp
  have h2m : 2 ∈ n.primeFactors := hsupp 2 (by
    obtain ⟨k, hk⟩ := hodd
    omega)
  have h3m : 3 ∈ simples n := mem_simples.mpr ⟨hsupp 3 (by omega), by norm_num, h31⟩
  have hd2 : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    have h : 2 + 1 ∣ 2 ^ n.factorization 2 + 1 ^ n.factorization 2 :=
      Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    rw [one_pow] at h
    rw [add_comm]
    exact h
  have hdq : 3 ∣ 1 + q ^ n.factorization q := by
    rw [(mem_simples.mp hq).2.2, pow_one, add_comm]
    exact hd
  have heq := unique_supplier hn h3m h2m (mem_simples.mp hq).1 hd2 hdq
  exact (mem_simples.mp hq).2.1 heq.symm

/-- The hypothesis on 3 holds when 3 does not divide `n`. -/
theorem no_three_child_of_not_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : ¬ 3 ∣ n) :
    ∀ q ∈ simples n, ¬ 3 ∣ q + 1 := by
  intro q hq hd
  have := odd_prime_mem hn Nat.prime_three (by norm_num) (hd.trans (simple_succ_dvd hn hq))
  exact h (Nat.dvd_of_mem_primeFactors this)


/- ## Section E. Odd exponents of 2 -/

/-- For an odd exponent of 2 the path estimate needs no hypothesis on 3. If 3 is simple, then
the binary component supplies it. If 3 is not simple, the better constant applies. -/
theorem simple_product_le_of_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hodd : Odd (n.factorization 2)) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  by_cases h : 3 ∈ simples n
  · exact simple_product_le_of_no_three_child hn
      (no_three_child_of_odd hn hodd (mem_simples.mp h).2.2)
  · refine (simple_product_le_of_three_not_simple hn h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hub_nonneg n)
    norm_num

/-- The explicit gap for an odd exponent of 2, with no hypothesis on 3. -/
theorem prefix_gap_explicit_of_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hodd : Odd (n.factorization 2))
    (U : Finset ℕ) (hU : U ⊆ repeats n)
    (hmass : (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 103 / 100) :
    (∏ p ∈ n.primeFactors \ (repeats n \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (1 + 1 / (((154 : ℕ) : ℚ) + 1)) ≤ 2 :=
  prefix_gap_explicit_of_bound ha U hU (simple_product_le_of_odd hn hodd) hmass

/-- The repeated primes and the hub ends are at most `a + 1` in number. -/
theorem card_repeats_add_card_hubEnds_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (repeats n).card + (hubEnds n).card ≤ n.factorization 2 + 1 := by
  classical
  have hcount := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [← Nat.factorization_def n Nat.prime_two] at hcount
  have hdisj : Disjoint (repeats n) (simples n) := by
    rw [Finset.disjoint_left]
    intro p hp hs
    exact (mem_repeats.mp hp).2.2 (mem_simples.mp hs).2.2
  have hsub : repeats n ∪ simples n ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_filter.mpr ⟨(mem_repeats.mp h).1, (mem_repeats.mp h).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(mem_simples.mp h).1, (mem_simples.mp h).2.1⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 : (hubEnds n).card ≤ (simples n).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- **A small repeated prime, general form.** The product over the simple primes satisfies a
path estimate with the constant `kap`. If `(1025/1024) (K/(K-1)) kap < 2`, then some repeated
odd prime is below `K (a + 2)`. -/
theorem exists_repeated_lt_of_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (K : ℕ) (hK : 2 ≤ K) (kap : ℚ) (hkap : 0 ≤ kap)
    (hS : ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      kap * ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hnum : 1025 / 1024 * ((K : ℚ) / ((K : ℚ) - 1)) * kap < 2) :
    ∃ r ∈ repeats n, r < K * (n.factorization 2 + 2) := by
  classical
  by_contra! hbig
  set a := n.factorization 2 with ha'
  set N : ℚ := (K : ℚ) * ((a : ℚ) + 2) - 1 with hN
  have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg _
  have hKq : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have hKa : (4 : ℚ) ≤ (K : ℚ) * ((a : ℚ) + 2) := by nlinarith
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
    have h2 : K * (a + 2) ≤ p ^ n.factorization p := (hbig p hp).trans h1
    have h3 : ((K : ℚ) * ((a : ℚ) + 2)) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast h2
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
      have h3 : 2 * (K * (a + 2)) ≤ q + 1 := by omega
      have h4 : 2 * ((K : ℚ) * ((a : ℚ) + 2)) ≤ (q : ℚ) + 1 := by exact_mod_cast h3
      have h5 : 2 * N ≤ (q : ℚ) - 1 := by rw [hN]; linarith
      have hqm : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have h6 : (2 : ℚ) ≤ ((q : ℚ) - 1) / N := by
        rw [le_div_iff₀ hNpos]; linarith
      rw [div_le_iff₀ hqm]
      have e : (1 + 1 / N) * ((q : ℚ) - 1) = ((q : ℚ) - 1) + ((q : ℚ) - 1) / N := by ring
      rw [e]; linarith
  have hcard := card_repeats_add_card_hubEnds_le hn
  have hK1 : (0 : ℚ) < (K : ℚ) - 1 := by linarith
  have hpow : (1 + 1 / N) ^ (repeats n).card * (1 + 1 / N) ^ (hubEnds n).card ≤
      (K : ℚ) / ((K : ℚ) - 1) := by
    rw [← pow_add]
    refine (pow_le_pow_right₀ hbase hcard).trans ?_
    have hden : N - ((a + 1 : ℕ) : ℚ) = ((K : ℚ) - 1) * ((a : ℚ) + 2) := by
      rw [hN]; push_cast; ring
    have hdpos : (0 : ℚ) < N - ((a + 1 : ℕ) : ℚ) := by
      rw [hden]; exact mul_pos hK1 (by linarith)
    have hk : (((a + 1 : ℕ) : ℚ)) < N := by linarith
    refine (OMA.R_Erdos1052_erdos_1052_R2_H1_R3.small_factor_product hNpos (a + 1) hk).trans ?_
    rw [div_le_div_iff₀ hdpos hK1, hden, hN]
    nlinarith
  -- the path estimate and the balance
  have hfull := prefix_le (n := n) (repeats n) (Finset.Subset.refl _)
  rw [Finset.sdiff_self, Finset.sdiff_empty, balance_weight hn] at hfull
  have hT : 1 + 1 / (2 : ℚ) ^ a ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    have : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  set X := ∏ p ∈ repeats n, (1 + 1 / (p : ℚ) ^ n.factorization p) with hX
  set Y := ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1)) with hY
  set Z := ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) with hZ
  have hX0 : 0 ≤ X := Finset.prod_nonneg fun p _ => by positivity
  have hY0 : 0 ≤ Y := hub_nonneg n
  have hXY : X * Y ≤ (K : ℚ) / ((K : ℚ) - 1) :=
    (mul_le_mul hR hE hY0 (pow_nonneg (by linarith) _)).trans hpow
  have hT0 : (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ a := by positivity
  have h1 : (1 + 1 / (2 : ℚ) ^ a) * X * Z ≤ (1 + 1 / (2 : ℚ) ^ a) * X * (kap * Y) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hT0 hX0)
  have h2 : (1 + 1 / (2 : ℚ) ^ a) * X * (kap * Y) =
      ((1 + 1 / (2 : ℚ) ^ a) * (X * Y)) * kap := by ring
  have h3 : (1 + 1 / (2 : ℚ) ^ a) * (X * Y) ≤ 1025 / 1024 * ((K : ℚ) / ((K : ℚ) - 1)) :=
    mul_le_mul hT hXY (mul_nonneg hX0 hY0) (by norm_num)
  have h4 : ((1 + 1 / (2 : ℚ) ^ a) * (X * Y)) * kap ≤
      (1025 / 1024 * ((K : ℚ) / ((K : ℚ) - 1))) * kap :=
    mul_le_mul_of_nonneg_right h3 hkap
  linarith [hfull.trans (h1.trans_eq h2)]

/-- For an odd exponent `a ≥ 10` of 2, a unitary perfect number has a repeated odd prime below
`29 (a + 2)`. -/
theorem exists_repeated_lt_of_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (hodd : Odd (n.factorization 2)) :
    ∃ r ∈ repeats n, r < 29 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_bound hn ha 29 (by norm_num) _ (by norm_num)
    (simple_product_le_of_odd hn hodd) (by norm_num)

/-- If no simple prime `q` has `3 ∣ q + 1` and `a ≥ 10`, then some repeated odd prime is below
`29 (a + 2)`. -/
theorem exists_repeated_lt_of_no_three_child {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h3 : ∀ q ∈ simples n, ¬ 3 ∣ q + 1) :
    ∃ r ∈ repeats n, r < 29 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_bound hn ha 29 (by norm_num) _ (by norm_num)
    (simple_product_le_of_no_three_child hn h3) (by norm_num)

/-- If 3 is not a simple prime of `n` and `a ≥ 10`, then some repeated odd prime is below
`4 (a + 2)`. This case contains every unitary perfect number that is prime to 3. -/
theorem exists_repeated_lt_of_three_not_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ n.factorization 2) (h3 : 3 ∉ simples n) :
    ∃ r ∈ repeats n, r < 4 * (n.factorization 2 + 2) :=
  exists_repeated_lt_of_bound hn ha 4 (by norm_num) _ (by norm_num)
    (simple_product_le_of_three_not_simple hn h3) (by norm_num)

/- ## Section F. The exponents of 2 that are multiples of 4 -/

/-- The simple prime 3 has a simple supplier `q` that divides `2 ^ a + 1`. Then the weight of 3
is `(4/3)(1 + 1/q)`, because `q` has no simple supplier. -/
theorem simple_product_le_of_root_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2m : 2 ∈ n.primeFactors) (h3s : 3 ∈ simples n) (hq : q ∈ simples n) (hq3 : 3 ∣ q + 1)
    (hqB : q ∣ 1 + 2 ^ n.factorization 2) :
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (1 + 1 / (q : ℚ)) * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ r ∈ hubEnds n, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  classical
  obtain ⟨hqp, hq2⟩ := simple_prime hq
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hqp.pos
  have hinv : (0 : ℚ) < 1 / (q : ℚ) := by positivity
  have hqmod : q % 3 = 2 := by omega
  have hqne3 : q ≠ 3 := by omega
  have hq5 : (5 : ℚ) ≤ q := by
    have : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      interval_cases q <;> omega
    exact_mod_cast this
  have hinv5 : 1 / (q : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hq5
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 4 / 3 * (1 + 1 / (q : ℚ)) else
      if p = q then 1 + 1 / (q : ℚ) else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (1 + 1 / (q : ℚ)) := by rw [hβ, if_pos rfl]
  have bq : β q = 1 + 1 / (q : ℚ) := by rw [hβ, if_neg hqne3, if_pos rfl]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ q → β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e0 => by
    rw [hβ, if_neg e3, if_neg e0]
  have b7 : β 7 = 4 / 3 := by rw [bd 7 (by norm_num) (by omega)]; norm_num
  have b31 : β 31 = 16 / 15 := by rw [bd 31 (by norm_num) (by omega)]; norm_num
  have b127 : β 127 = 64 / 63 := by rw [bd 127 (by norm_num) (by omega)]; norm_num
  have hB : ∀ p ∈ simples n, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3
      rw [b3]
      have e1 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor <;> linarith
    by_cases e0 : p = q
    · subst e0; rw [bq]; exact ⟨le_refl _, one_add_le_B hqp.two_le⟩
    rw [bd p e3 e0]; exact ⟨one_add_le_B (simple_prime hp).1.two_le, le_refl _⟩
  have hle : ∀ p ∈ simples n, β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p hp => (hB p hp).2
  have key := simple_product_le hn β hB
    (fun p hp hl hne => by
      by_cases e3 : lop p = 3
      · have hd : 3 ∣ 1 + p ^ n.factorization p := by
          rw [(mem_simples.mp hp).2.2, pow_one, add_comm]
          exact e3 ▸ (lop_spec p).1
        have hd' : 3 ∣ 1 + q ^ n.factorization q := by
          rw [(mem_simples.mp hq).2.2, pow_one, add_comm]
          exact hq3
        have hpq : p = q :=
          unique_supplier hn h3s (mem_simples.mp hp).1 (mem_simples.mp hq).1 hd hd'
        rw [e3, b3, hpq, bq]
        norm_num
      · have e0 : lop p = q := by
          by_contra h
          exact hne (bd _ e3 h)
        have hd : q ∣ 1 + p ^ n.factorization p := by
          rw [(mem_simples.mp hp).2.2, pow_one, add_comm]
          exact e0 ▸ (lop_spec p).1
        have hp2 : p = 2 := unique_supplier hn hq (mem_simples.mp hp).1 h2m hd hqB
        exact absurd hp2 (mem_simples.mp hp).2.1)
    (by rw [b3, b7, b31, b127]; refine ⟨by linarith, by norm_num, by norm_num, by norm_num⟩)
  rw [b3, b7, b31, b127] at key
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.prod_le_prod (fun r hr => ?_) (fun r hr => hle r (Finset.mem_filter.mp hr).1)
  have h0 : (0 : ℚ) ≤ 1 / (r : ℚ) := by positivity
  linarith [(hB r (Finset.mem_filter.mp hr).1).1]

/-- **The case `4 ∣ a`.** Either a repeated prime `r` with `r % 3 = 2` divides `2 ^ a + 1`, or
the path estimate holds with the constant `(30/29) * 1.92734 < 1.9938`. -/
theorem simple_product_le_of_four_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha0 : 1 ≤ n.factorization 2) (ha4 : 4 ∣ n.factorization 2) :
    (∃ r ∈ repeats n, r % 3 = 2 ∧ r ∣ 1 + 2 ^ n.factorization 2) ∨
    ∏ p ∈ simples n, (1 + 1 / (p : ℚ)) ≤
      (4 / 3 * (30 / 29) * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) *
        ∏ r ∈ hubEnds n, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  classical
  have hY0 := hub_nonneg n
  by_cases h3s : 3 ∈ simples n
  swap
  · right
    refine (simple_product_le_of_three_not_simple hn h3s).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    norm_num
  by_cases hch : ∀ q ∈ simples n, ¬ 3 ∣ q + 1
  · right
    refine (simple_product_le_of_no_three_child hn hch).trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    norm_num
  push Not at hch
  obtain ⟨q, hq, hq3⟩ := hch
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
  · exact Or.inl ⟨p0, mem_repeats.mpr ⟨hp0m, hp02, hp01⟩, hp03, hp0d⟩
  right
  have hp0s : p0 ∈ simples n := mem_simples.mpr ⟨hp0m, hp02, hp01⟩
  have hd0 : 3 ∣ 1 + p0 ^ n.factorization p0 := by
    rw [hp01, pow_one]
    omega
  have hdq : 3 ∣ 1 + q ^ n.factorization q := by
    rw [(mem_simples.mp hq).2.2, pow_one, add_comm]
    exact hq3
  have hpq : p0 = q := unique_supplier hn h3s hp0m (mem_simples.mp hq).1 hd0 hdq
  subst hpq
  -- the supplier of 3 is at least 29
  have hp029 : 29 ≤ p0 := by
    by_contra hlt
    have hlt' : p0 < 29 := by omega
    have h2le := hp0.two_le
    rw [hx] at hp0d
    have h17 : p0 ≠ 17 := by
      rintro rfl
      have h9 : 3 ^ 2 ∣ 2 * n := by
        have : 3 ^ 2 ∣ 17 + 1 := by norm_num
        exact this.trans (simple_succ_dvd hn hp0s)
      have hcop : Nat.Coprime (3 ^ 2) 2 := by norm_num
      have h9n : 3 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h9
      have := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp h9n
      have := (mem_simples.mp h3s).2.2
      omega
    interval_cases p0 <;> first
      | omega
      | (norm_num at hp0; done)
      | exact not_dvd_fourth_5 _ hp0d
      | exact not_dvd_fourth_11 _ hp0d
      | exact not_dvd_fourth_23 _ hp0d
  have hp0q : (29 : ℚ) ≤ p0 := by exact_mod_cast hp029
  have hinv : 1 / (p0 : ℚ) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) hp0q
  refine (simple_product_le_of_root_supplier hn h2m h3s hp0s hq3 hp0d).trans ?_
  apply mul_le_mul_of_nonneg_right _ hY0
  have e : (4 / 3 * (1 + 1 / (p0 : ℚ)) * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) =
      (1 + 1 / (p0 : ℚ)) * ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047)) := by ring
  have e' : (4 / 3 * (30 / 29) * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047) =
      (30 / 29 : ℚ) * ((4 / 3 * (4 / 3) * (16 / 15) * (64 / 63)) * (2048 / 2047)) := by ring
  rw [e, e']
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  linarith

/- ## Section G. The public hypothesis without the settled family -/

theorem gap_mono {w : ℚ} (hw : 0 ≤ w) {D₀ D₁ : ℕ} (h : D₀ ≤ D₁)
    (hg : w * (1 + 1 / ((D₀ : ℚ) + 1)) ≤ 2) : w * (1 + 1 / ((D₁ : ℚ) + 1)) ≤ 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw) hg
  have h0 : (0 : ℚ) < (D₀ : ℚ) + 1 := by positivity
  have h1 : (D₀ : ℚ) + 1 ≤ (D₁ : ℚ) + 1 := by exact_mod_cast Nat.succ_le_succ h
  have := one_div_le_one_div_of_le h0 h1
  linarith

/-- The public hypothesis with one more hypothesis on `n`. When the exponent `a` of 2 is odd and
at least 10, the retained core and the hub ends have joint weight above `103/100`. -/
def H2hub : Prop :=
  ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (Odd (n.factorization 2) → 10 ≤ n.factorization 2 →
        103 / 100 < (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          ∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

/-- **The settled family can be removed.** The public hypothesis is equivalent to its
restriction to the numbers outside the family of `prefix_gap_explicit_of_odd`. -/
theorem H2_iff_H2hub : OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 ↔ H2hub := by
  classical
  constructor
  · intro h c
    obtain ⟨D, hD⟩ := h c
    exact ⟨D, fun n hn hs U hU hprod hpre _ => hD n hn hs U hU hprod hpre⟩
  · intro h c
    obtain ⟨D, hD⟩ := h c
    refine ⟨max D 154, ?_⟩
    intro n hn hs
    dsimp only
    intro U hU hprod hpre below
    have wpos : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors \
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) \ U),
        (1 + 1 / (p : ℚ) ^ n.factorization p) := Finset.prod_nonneg fun p _ => by positivity
    by_cases hc : Odd (n.factorization 2) ∧ 10 ≤ n.factorization 2 ∧
        (∏ p ∈ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (∏ q ∈ hubEnds n, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 103 / 100
    · exact gap_mono wpos (le_max_right D 154)
        (prefix_gap_explicit_of_odd hn hc.2.1 hc.1 U hU hc.2.2)
    · refine gap_mono wpos (le_max_left D 154) ?_
      exact hD n hn hs U hU hprod hpre
        (fun ho h10 => by
          by_contra hle
          exact hc ⟨ho, h10, not_lt.mp hle⟩) below

#print axioms supply_gap
#print axioms next_component_le_of_supply
#print axioms H2_iff_H2pos
#print axioms simple_product_le
#print axioms prefix_gap_of_small_hub_mass
#print axioms prefix_gap_explicit
#print axioms prefix_gap_explicit_of_odd
#print axioms hub_mass_lower
#print axioms hub_mass_lower_of_three_not_simple
#print axioms exists_repeated_lt_of_odd
#print axioms exists_repeated_lt_of_no_three_child
#print axioms exists_repeated_lt_of_three_not_simple
#print axioms no_three_child_of_not_dvd
#print axioms simple_product_le_of_four_dvd
#print axioms H2_iff_H2hub

end FablePrefixGap1052
