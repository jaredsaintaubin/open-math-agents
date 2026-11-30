import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-! Private simple recipients for Erdős problem 1052. This is a scratch study of H2a.
It does not prove H2a. The original finiteness question stays open.

H2a asks for a uniform bound on the number of repeated odd bases `p` of a
unitary perfect `n` that have a full-order recipient `q` of exponent one.

Part 1. Supplied systems. `Supplied D C n` means `D * usigma n = 2 ^ C * n`.
A unitary perfect number is the case `D = 1`, `C = 1`. For odd `m` the number
`2 ^ a * m` is unitary perfect exactly when the supplier `D` of `m` satisfies
`(2 ^ a + 1) * 2 ^ C = 2 ^ (a + 1) * D` (supplier_iff). For odd `D` this is
`D = 2 ^ a + 1` and `C = a + 1` (supplier_iff_odd). The lemmas on private
recipients and on their descending chains hold for every supplied system:
balance, simple_unique, simple_feeder, open_private, open_le_terminals,
terminal_repeated.

Part 2. An explicit supplied system (the number `ex`) has three open bases
(relaxed_three_open). Its supplier is `227 * 739`. Both primes are 3 modulo 8.
The script FablePrivate1052_verify.py checks a system of the same type with 29
open bases (FablePrivate1052_system_B100_s1.json). Thus a proof of H2a cannot
follow from the lemmas of Part 1 alone. It must use the value of the supplier.

Part 3. Bounds for a unitary perfect number: `2 * A.card ≤ v₂(n) + 1` for a
set `A` of open bases (open_two_adic), and `A.card ≤ (terminals n).card`.

Part 4. `NearTwo j K` bounds the open bases of the supplied odd systems whose
supplier is at most `(1 + 2 ^ (-j)) * 2 ^ (C - 1)`. It gives H2a
(H2a_of_nearTwo). `NearTwo 0 2` is false (not_nearTwo_zero_two). -/

namespace FablePrivate1052
open Finset
open scoped Classical

/-- The unitary divisor sum of `n`, as a product over the prime powers of `n`. -/
def usigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)

/-- An external supplier `D` balances `n` at each odd prime. -/
def Supplied (D C n : ℕ) : Prop := 0 < n ∧ D * usigma n = 2 ^ C * n

/-- A full-order edge from the base `p` to the recipient `r`, as in R5.H2. -/
def Edge (n p r : ℕ) : Prop :=
  r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ∣ p ^ n.factorization p + 1 ∧
    orderOf (p : ZMod r) = 2 * n.factorization p

/-- A repeated odd base of `n`. -/
def Rep (n p : ℕ) : Prop := p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p ≠ 1

/-- An open base has a full-order recipient of exponent one. -/
def Open (n p : ℕ) : Prop := ∃ r, Edge n p r ∧ n.factorization r = 1

/-- The odd primes of exponent one. -/
def simples (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

/-- A terminal prime has exponent one and feeds no odd prime of exponent one. -/
def terminals (n : ℕ) : Finset ℕ := (simples n).filter (fun t => ∀ q ∈ simples n, ¬ q ∣ t + 1)

/-- A uniform bound on the number of open repeated odd bases. -/
def H2a : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ A : Finset ℕ, (∀ p ∈ A, Rep n p ∧ Open n p) → A.card ≤ K

/- ### Part 1. Supplied systems -/

theorem usigma_ne_zero (n : ℕ) : usigma n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)

theorem usigma_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    usigma n = 2 * n := by
  obtain ⟨nz, prod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod nz.ne'] at prod
  simpa only [usigma, Nat.add_comm 1] using prod

/-- A unitary perfect number is a supplied system with the trivial supplier. -/
theorem supplied_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    Supplied 1 1 n :=
  ⟨hn.2, by rw [one_mul, usigma_of_isUnitaryPerfect hn, pow_one]⟩

/-- The converse of the product formula. -/
theorem isUnitaryPerfect_of_usigma {n : ℕ} (npos : 0 < n) (h : usigma n = 2 * n) :
    Erdos1052.IsUnitaryPerfect n := by
  refine ⟨?_, npos⟩
  have a := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add npos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at a
  have b : usigma n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    simp only [usigma, Nat.add_comm 1]
  rw [← b, h] at a
  omega

theorem supplier_ne_zero {D C n : ℕ} (h : Supplied D C n) : D ≠ 0 := by
  rintro rfl
  have eq := h.2
  rw [zero_mul] at eq
  exact (Nat.mul_pos (pow_pos (by norm_num) C) h.1).ne' eq.symm

/-- At an odd prime `r` the demand and the external supply sum to the exponent of `r`. -/
theorem balance {D C n r : ℕ} (h : Supplied D C n) (rp : r.Prime) (r2 : r ≠ 2) :
    (∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r) + D.factorization r =
      n.factorization r := by
  have dz := supplier_ne_zero h
  obtain ⟨npos, eq⟩ := h
  have f : (D * usigma n).factorization r = (2 ^ C * n).factorization r := by rw [eq]
  rw [Nat.factorization_mul dz (usigma_ne_zero n),
    Nat.factorization_mul (pow_ne_zero C two_ne_zero) npos.ne', Finsupp.add_apply,
    Finsupp.add_apply] at f
  have two : (2 ^ C).factorization r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have su : (usigma n).factorization r =
      ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r :=
    Nat.factorization_prod_apply (fun p (_ : p ∈ n.primeFactors) => Nat.succ_ne_zero _)
  rw [two, zero_add, su] at f
  omega

theorem capacity_le {D C n r : ℕ} (h : Supplied D C n) (rp : r.Prime) (r2 : r ≠ 2) :
    (∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r) ≤ n.factorization r := by
  have := balance h rp r2
  omega

/-- An odd prime of exponent one divides the successor of one component only. -/
theorem simple_unique {D C n r p q : ℕ} (h : Supplied D C n) (rp : r.Prime)
    (r2 : r ≠ 2) (simple : n.factorization r = 1) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (dp : r ∣ p ^ n.factorization p + 1)
    (dq : r ∣ q ^ n.factorization q + 1) : p = q := by
  by_contra ne
  have sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h'
    · exact hp
    · rw [Finset.mem_singleton.mp h']; exact hq
  have le : ∑ x ∈ ({p, q} : Finset ℕ), (x ^ n.factorization x + 1).factorization r ≤
      ∑ x ∈ n.primeFactors, (x ^ n.factorization x + 1).factorization r :=
    Finset.sum_le_sum_of_subset sub
  have cap := capacity_le h rp r2
  rw [Finset.sum_pair ne] at le
  have a := rp.factorization_pos_of_dvd
    (show p ^ n.factorization p + 1 ≠ 0 from Nat.succ_ne_zero _) dp
  have b := rp.factorization_pos_of_dvd
    (show q ^ n.factorization q + 1 ≠ 0 from Nat.succ_ne_zero _) dq
  omega

/-- An odd prime of exponent one that does not divide the supplier has exactly one feeder.
Every other component `x` has `x + 1` not divisible by that prime. -/
theorem simple_feeder {D C n r : ℕ} (h : Supplied D C n) (rp : r.Prime) (r2 : r ≠ 2)
    (simple : n.factorization r = 1) (out : ¬ r ∣ D) :
    ∃ p ∈ n.primeFactors, r ∣ p ^ n.factorization p + 1 ∧
      ∀ q ∈ n.primeFactors, r ∣ q ^ n.factorization q + 1 → q = p := by
  have b := balance h rp r2
  rw [Nat.factorization_eq_zero_of_not_dvd out, add_zero, simple] at b
  have ne : (∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r) ≠ 0 := by omega
  obtain ⟨p, pm, pv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have dv : r ∣ p ^ n.factorization p + 1 := Nat.dvd_of_factorization_pos pv
  exact ⟨p, pm, dv, fun q qm dq => simple_unique h rp r2 simple qm pm dq dv⟩

/-- The open bases carry an injective full-order matching into primes of exponent one. -/
theorem open_private {D C n : ℕ} (h : Supplied D C n) :
    ∃ g : ℕ → ℕ, (∀ p, Open n p → Edge n p (g p) ∧ n.factorization (g p) = 1) ∧
      ∀ p q, Rep n p → Rep n q → Open n p → Open n q → g p = g q → p = q := by
  have ex : ∀ p, ∃ r, Open n p → (Edge n p r ∧ n.factorization r = 1) := fun p => by
    by_cases o : Open n p
    · obtain ⟨r, hr⟩ := o
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun o' => absurd o' o⟩
  choose g hg using ex
  refine ⟨g, hg, ?_⟩
  intro p q hp hq op oq eq
  obtain ⟨ep, sp⟩ := hg p op
  obtain ⟨eq', _⟩ := hg q oq
  rw [← eq] at eq'
  exact simple_unique h (Nat.prime_of_mem_primeFactors ep.1) ep.2.1 sp hp.1 hq.1 ep.2.2.1 eq'.2.2.1

theorem simples_mem {n t : ℕ} (ht : t ∈ simples n) :
    t ∈ n.primeFactors ∧ t ≠ 2 ∧ n.factorization t = 1 := by
  obtain ⟨a, b, c⟩ := Finset.mem_filter.mp ht
  exact ⟨a, b, c⟩

/-- The descending chains below the private recipients end at distinct terminal primes.
Thus the open bases are at most as many as the terminal primes. -/
theorem open_le_terminals {D C n : ℕ} (h : Supplied D C n) (A : Finset ℕ)
    (hA : ∀ p ∈ A, Rep n p ∧ Open n p) : A.card ≤ (terminals n).card := by
  obtain ⟨g, hg, inj⟩ := open_private h
  have ts : terminals n ⊆ simples n := Finset.filter_subset _ _
  have child : ∀ t, ∃ q, t ∈ simples n \ terminals n → q ∈ simples n ∧ q ∣ t + 1 := by
    intro t
    by_cases ht : t ∈ simples n \ terminals n
    · obtain ⟨tS, tT⟩ := Finset.mem_sdiff.mp ht
      by_contra! no
      exact tT (Finset.mem_filter.mpr ⟨tS, fun q qS d => (no q).2 qS d⟩)
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose c hc using child
  have feed : ∀ t ∈ simples n \ terminals n, c t ∣ t ^ n.factorization t + 1 := by
    intro t ht
    have tS := (Finset.mem_sdiff.mp ht).1
    rw [(simples_mem tS).2.2, pow_one]
    exact (hc t ht).2
  have cinj : Set.InjOn c ((simples n \ terminals n : Finset ℕ) : Set ℕ) := by
    intro t ht t' ht' eq
    have ht := Finset.mem_coe.mp ht
    have ht' := Finset.mem_coe.mp ht'
    obtain ⟨cm, c2, c1⟩ := simples_mem (hc t ht).1
    have f' := feed t' ht'
    rw [← eq] at f'
    exact simple_unique h (Nat.prime_of_mem_primeFactors cm) c2 c1
      (simples_mem (Finset.mem_sdiff.mp ht).1).1 (simples_mem (Finset.mem_sdiff.mp ht').1).1
      (feed t ht) f'
  have ginj : Set.InjOn g (A : Set ℕ) := fun p hp q hq eq =>
    inj p q (hA p hp).1 (hA q hq).1 (hA p hp).2 (hA q hq).2 eq
  have qs : A.image g ⊆ simples n := by
    intro r hr
    obtain ⟨p, pA, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨e, one⟩ := hg p (hA p pA).2
    exact Finset.mem_filter.mpr ⟨e.1, e.2.1, one⟩
  have img : (simples n \ terminals n).image c ⊆ simples n \ A.image g := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_sdiff.mpr ⟨(hc t ht).1, fun hq => ?_⟩
    obtain ⟨p, pA, eq⟩ := Finset.mem_image.mp hq
    obtain ⟨e, one⟩ := hg p (hA p pA).2
    have tS := simples_mem (Finset.mem_sdiff.mp ht).1
    have f' := feed t ht
    rw [← eq] at f'
    have same := simple_unique h (Nat.prime_of_mem_primeFactors e.1) e.2.1 one (hA p pA).1.1
      tS.1 e.2.2.1 f'
    exact (hA p pA).1.2.2 (same ▸ tS.2.2)
  have c1 := Finset.card_le_card img
  rw [Finset.card_image_of_injOn cinj] at c1
  have c2 := Finset.card_sdiff_add_card_eq_card ts
  have c3 := Finset.card_sdiff_add_card_eq_card qs
  rw [Finset.card_image_of_injOn ginj] at c3
  omega

/-- Each odd prime factor of the successor of a terminal prime is a repeated odd base. -/
theorem terminal_repeated {D C n t r : ℕ} (h : Supplied D C n) (ht : t ∈ terminals n)
    (rp : r.Prime) (r2 : r ≠ 2) (d : r ∣ t + 1) : Rep n r := by
  obtain ⟨tS, term⟩ := Finset.mem_filter.mp ht
  obtain ⟨tm, _, t1⟩ := simples_mem tS
  have d1 : t + 1 ∣ usigma n := by
    have key := Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p + 1) tm
    simp only [t1, pow_one] at key
    exact key
  have d2 : r ∣ 2 ^ C * n := h.2 ▸ (d.trans d1).trans (dvd_mul_left _ D)
  have rn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul rp).mp d2 with x | x
    · exact absurd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow x)) r2
    · exact x
  have mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨rp, rn, h.1.ne'⟩
  exact ⟨mem, r2, fun one => term r (Finset.mem_filter.mpr ⟨mem, r2, one⟩) d⟩

theorem usigma_eq_prod (n : ℕ) : usigma n = n.factorization.prod (fun p k => p ^ k + 1) := by
  rw [usigma, Finsupp.prod, Nat.support_factorization]

/-- The unitary divisor sum is multiplicative. -/
theorem usigma_mul {x y : ℕ} (c : x.Coprime y) : usigma (x * y) = usigma x * usigma y := by
  rw [usigma_eq_prod, usigma_eq_prod, usigma_eq_prod, Nat.factorization_mul_of_coprime c]
  apply Finsupp.prod_add_index_of_disjoint
  rw [Nat.support_factorization, Nat.support_factorization]
  exact c.disjoint_primeFactors

theorem usigma_two_pow {a : ℕ} (ha : a ≠ 0) : usigma (2 ^ a) = 2 ^ a + 1 := by
  rw [usigma, Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_two]

/-- For odd `m` with supplier `D`, the number `2 ^ a * m` is unitary perfect exactly
when `(2 ^ a + 1) * 2 ^ C = 2 ^ (a + 1) * D`. -/
theorem supplier_iff {D C m a : ℕ} (h : Supplied D C m) (odd : Odd m) (ha : a ≠ 0) :
    Erdos1052.IsUnitaryPerfect (2 ^ a * m) ↔ (2 ^ a + 1) * 2 ^ C = 2 ^ (a + 1) * D := by
  have cop : (2 ^ a).Coprime m := Nat.Coprime.pow_left a ((Nat.coprime_two_left).mpr odd)
  have us : usigma (2 ^ a * m) = (2 ^ a + 1) * usigma m := by
    rw [usigma_mul cop, usigma_two_pow ha]
  have pos : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) h.1
  have key : (usigma (2 ^ a * m) = 2 * (2 ^ a * m)) ↔ (2 ^ a + 1) * 2 ^ C = 2 ^ (a + 1) * D := by
    rw [us]
    have eq := h.2
    have dpos : 0 < D := Nat.pos_of_ne_zero (supplier_ne_zero h)
    have upos : 0 < usigma m := Nat.pos_of_ne_zero (usigma_ne_zero m)
    constructor
    · intro e
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos upos h.1)
      calc (2 ^ a + 1) * 2 ^ C * (usigma m * m)
          = (2 ^ C * m) * ((2 ^ a + 1) * usigma m) := by ring
        _ = (D * usigma m) * (2 * (2 ^ a * m)) := by rw [← eq, e]
        _ = 2 ^ (a + 1) * D * (usigma m * m) := by ring
    · intro e
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos dpos (pow_pos (by norm_num : 0 < 2) C))
      calc D * 2 ^ C * ((2 ^ a + 1) * usigma m)
          = ((2 ^ a + 1) * 2 ^ C) * (D * usigma m) := by ring
        _ = (2 ^ (a + 1) * D) * (2 ^ C * m) := by rw [e, eq]
        _ = D * 2 ^ C * (2 * (2 ^ a * m)) := by ring
  constructor
  · intro up
    exact key.mp (usigma_of_isUnitaryPerfect up)
  · intro e
    exact isUnitaryPerfect_of_usigma pos (key.mpr e)

/-- With an odd supplier the condition is `D = 2 ^ a + 1` and `C = a + 1`. -/
theorem supplier_iff_odd {D C m a : ℕ} (h : Supplied D C m) (odd : Odd m) (oddD : Odd D)
    (ha : a ≠ 0) :
    Erdos1052.IsUnitaryPerfect (2 ^ a * m) ↔ D = 2 ^ a + 1 ∧ C = a + 1 := by
  rw [supplier_iff h odd ha]
  constructor
  · intro e
    have o1 : Odd (2 ^ a + 1) := Even.add_one ((Nat.even_pow.mpr ⟨even_two, ha⟩))
    have v : ((2 ^ a + 1) * 2 ^ C).factorization 2 = (2 ^ (a + 1) * D).factorization 2 := by rw [e]
    have z1 : (2 ^ a + 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun d => (Nat.not_even_iff_odd.mpr o1) (even_iff_two_dvd.mpr d))
    have z2 : D.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun d => (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr d))
    rw [Nat.factorization_mul (Nat.succ_ne_zero _) (pow_ne_zero C two_ne_zero),
      Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (Nat.pos_of_ne_zero (supplier_ne_zero h)).ne',
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_pow_self Nat.prime_two, z1, z2] at v
    have ce : C = a + 1 := by omega
    subst ce
    refine ⟨?_, rfl⟩
    have := Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) (a + 1))
      (show (2 ^ a + 1) * 2 ^ (a + 1) = D * 2 ^ (a + 1) by rw [e]; ring)
    exact this.symm
  · rintro ⟨rfl, rfl⟩
    ring

/- ### Part 3. Bounds for a unitary perfect number -/

/-- The valuations at 2 of the successors sum to the exponent of 2 plus one. -/
theorem two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization 2) =
      n.factorization 2 + 1 := by
  have eq := usigma_of_isUnitaryPerfect hn
  have f : (usigma n).factorization 2 = (2 * n).factorization 2 := by rw [eq]
  have su : (usigma n).factorization 2 =
      ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization 2 :=
    Nat.factorization_prod_apply (fun p (_ : p ∈ n.primeFactors) => Nat.succ_ne_zero _)
  rw [su, Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at f
  omega

/-- The odd prime factors are at most `v₂(n) + 1` in number. -/
theorem odd_card_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have each : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (p ^ n.factorization p + 1).factorization 2 := by
    intro p hp
    obtain ⟨p2, pm⟩ := Finset.mem_erase.mp hp
    have pp := Nat.prime_of_mem_primeFactors pm
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (pp.odd_of_ne_two p2).pow
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) ⟨k + 1, by omega⟩
  have s := Finset.sum_le_sum each
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at s
  exact s.trans ((Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans (two_adic hn).le)

/-- Each open base and its private recipient use two units of the valuation at 2. -/
theorem open_two_adic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (A : Finset ℕ)
    (hA : ∀ p ∈ A, Rep n p ∧ Open n p) : 2 * A.card ≤ n.factorization 2 + 1 := by
  obtain ⟨g, hg, inj⟩ := open_private (supplied_of_isUnitaryPerfect hn)
  have ginj : Set.InjOn g (A : Set ℕ) := fun p hp q hq eq =>
    inj p q (hA p hp).1 (hA q hq).1 (hA p hp).2 (hA q hq).2 eq
  have disj : Disjoint A (A.image g) := by
    rw [Finset.disjoint_left]
    intro p pA hp
    obtain ⟨q, qA, eq⟩ := Finset.mem_image.mp hp
    exact (hA p pA).1.2.2 (eq ▸ (hg q (hA q qA).2).2)
  have sub : A ∪ A.image g ⊆ n.primeFactors.erase 2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with xa | xi
    · exact Finset.mem_erase.mpr ⟨(hA x xa).1.2.1, (hA x xa).1.1⟩
    · obtain ⟨q, qA, rfl⟩ := Finset.mem_image.mp xi
      obtain ⟨e, _⟩ := hg q (hA q qA).2
      exact Finset.mem_erase.mpr ⟨e.2.1, e.1⟩
  have c := (Finset.card_le_card sub).trans (odd_card_le hn)
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn ginj] at c
  omega

/-- A bound on the exponent of 2 gives H2a. -/
theorem H2a_of_two_adic (h : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.factorization 2 ≤ B) : H2a := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B + 1, fun n hn four A hA => ?_⟩
  have a := open_two_adic hn A hA
  have b := hB n hn four
  omega

/-- A bound on the number of terminal primes gives H2a. -/
theorem H2a_of_terminals (h : ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    (terminals n).card ≤ K) : H2a := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun n hn four A hA =>
    (open_le_terminals (supplied_of_isUnitaryPerfect hn) A hA).trans (hK n hn four)⟩

/- ### Part 2. An explicit supplied system with three open bases -/

/-- The exponents of the example. -/
noncomputable def exF : ℕ →₀ ℕ :=
  Finsupp.single 3 4 + Finsupp.single 5 1 + Finsupp.single 7 3 + Finsupp.single 11 1 +
  Finsupp.single 13 1 + Finsupp.single 19 2 + Finsupp.single 37 1 + Finsupp.single 41 1 +
  Finsupp.single 43 1 + Finsupp.single 181 1 + Finsupp.single 227 1 + Finsupp.single 739 1

/-- The example. Its supplier is `227 * 739`. -/
def ex : ℕ := 3 ^ 4 * 5 * 7 ^ 3 * 11 * 13 * 19 ^ 2 * 37 * 41 * 43 * 181 * 227 * 739

theorem exF_apply (p : ℕ) : exF p =
    (if p = 3 then 4 else 0) + (if p = 5 then 1 else 0) + (if p = 7 then 3 else 0) +
    (if p = 11 then 1 else 0) + (if p = 13 then 1 else 0) + (if p = 19 then 2 else 0) +
    (if p = 37 then 1 else 0) + (if p = 41 then 1 else 0) + (if p = 43 then 1 else 0) +
    (if p = 181 then 1 else 0) + (if p = 227 then 1 else 0) + (if p = 739 then 1 else 0) := by
  simp only [exF, Finsupp.add_apply, Finsupp.single_apply, eq_comm]

theorem exF_support : exF.support = {3, 5, 7, 11, 13, 19, 37, 41, 43, 181, 227, 739} := by
  ext p
  rw [Finsupp.mem_support_iff, exF_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_contra no
    push Not at no
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := no
    simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] at h
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem ex_eq : ex = exF.prod (· ^ ·) := by
  rw [Finsupp.prod, exF_support]
  simp only [exF_apply]
  decide

theorem ex_factorization : ex.factorization = exF := by
  rw [ex_eq]
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [exF_support] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem ex_primeFactors : ex.primeFactors = {3, 5, 7, 11, 13, 19, 37, 41, 43, 181, 227, 739} := by
  rw [← Nat.support_factorization, ex_factorization, exF_support]

theorem ex_pos : 0 < ex := by decide

theorem ex_usigma : usigma ex =
    (3 ^ 4 + 1) * (5 + 1) * (7 ^ 3 + 1) * (11 + 1) * (13 + 1) * (19 ^ 2 + 1) * (37 + 1) *
      (41 + 1) * (43 + 1) * (181 + 1) * (227 + 1) * (739 + 1) := by
  rw [usigma, ex_primeFactors, ex_factorization]
  simp only [exF_apply]
  decide

/-- The supply is exact. The supplier `227 * 739` is squarefree and its primes are 3 modulo 8. -/
theorem ex_supplied : Supplied (227 * 739) 18 ex := by
  refine ⟨ex_pos, ?_⟩
  rw [ex_usigma]
  decide

theorem ex_fact (p : ℕ) : ex.factorization p = exF p := by rw [ex_factorization]

theorem order_3_41 : orderOf ((3 : ℕ) : ZMod 41) = 2 * 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide)
  intro p hp hd
  have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd))
  subst p2
  decide

theorem order_7_43 : orderOf ((7 : ℕ) : ZMod 43) = 2 * 3 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide)
  intro p hp hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p2
    decide
  · have p3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    subst p3
    decide

theorem order_19_181 : orderOf ((19 : ℕ) : ZMod 181) = 2 * 2 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num) (by decide)
  intro p hp hd
  have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))
  subst p2
  decide

theorem ex_mem (p : ℕ) (h : p ∈ ({3, 5, 7, 11, 13, 19, 37, 41, 43, 181, 227, 739} : Finset ℕ)) :
    p ∈ ex.primeFactors := by rw [ex_primeFactors]; exact h

theorem ex_open_3 : Rep ex 3 ∧ Open ex 3 := by
  have f3 : ex.factorization 3 = 4 := by rw [ex_fact, exF_apply]; decide
  have f41 : ex.factorization 41 = 1 := by rw [ex_fact, exF_apply]; decide
  refine ⟨⟨ex_mem 3 (by decide), by decide, by rw [f3]; decide⟩, 41, ⟨ex_mem 41 (by decide), by decide, ?_, ?_⟩, f41⟩
  · rw [f3]; decide
  · rw [f3]; exact order_3_41

theorem ex_open_7 : Rep ex 7 ∧ Open ex 7 := by
  have f7 : ex.factorization 7 = 3 := by rw [ex_fact, exF_apply]; decide
  have f43 : ex.factorization 43 = 1 := by rw [ex_fact, exF_apply]; decide
  refine ⟨⟨ex_mem 7 (by decide), by decide, by rw [f7]; decide⟩, 43, ⟨ex_mem 43 (by decide), by decide, ?_, ?_⟩, f43⟩
  · rw [f7]; decide
  · rw [f7]; exact order_7_43

theorem ex_open_19 : Rep ex 19 ∧ Open ex 19 := by
  have f19 : ex.factorization 19 = 2 := by rw [ex_fact, exF_apply]; decide
  have f181 : ex.factorization 181 = 1 := by rw [ex_fact, exF_apply]; decide
  refine ⟨⟨ex_mem 19 (by decide), by decide, by rw [f19]; decide⟩, 181, ⟨ex_mem 181 (by decide), by decide, ?_, ?_⟩, f181⟩
  · rw [f19]; decide
  · rw [f19]; exact order_19_181

/-- The example has nine odd primes of exponent one. -/
theorem ex_simples : 4 ≤ (ex.primeFactors.filter (fun p => p ≠ 2 ∧ ex.factorization p = 1)).card := by
  have sub : ({5, 11, 13, 37} : Finset ℕ) ⊆
      ex.primeFactors.filter (fun p => p ≠ 2 ∧ ex.factorization p = 1) := by
    intro p hp
    have mem : p ∈ ({3, 5, 7, 11, 13, 19, 37, 41, 43, 181, 227, 739} : Finset ℕ) := by
      revert p; decide
    refine Finset.mem_filter.mpr ⟨ex_mem p mem, ?_, ?_⟩
    · revert p; decide
    · rw [ex_fact, exF_apply]
      revert p; decide
  exact (by decide : 4 ≤ ({5, 11, 13, 37} : Finset ℕ).card).trans (Finset.card_le_card sub)

/-- The supplied system `ex` has three open bases. It is odd, and its supplier `227 * 739`
has two prime factors, both 3 modulo 8. The number `2 ^ a * ex` is unitary perfect for no `a`. -/
theorem relaxed_three_open :
    Supplied (227 * 739) 18 ex ∧ Odd ex ∧ Nat.Prime 227 ∧ Nat.Prime 739 ∧ 227 % 8 = 3 ∧
      739 % 8 = 3 ∧ 4 ≤ (ex.primeFactors.filter (fun p => p ≠ 2 ∧ ex.factorization p = 1)).card ∧
      ∃ A : Finset ℕ, A.card = 3 ∧ ∀ p ∈ A, Rep ex p ∧ Open ex p := by
  refine ⟨ex_supplied, by decide, by norm_num, by norm_num, by decide, by decide, ex_simples,
    {3, 7, 19}, by decide, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ex_open_3
  · exact ex_open_7
  · exact ex_open_19

/-- The example is not the odd part of a unitary perfect number. -/
theorem ex_not_perfect (a : ℕ) (ha : a ≠ 0) : ¬ Erdos1052.IsUnitaryPerfect (2 ^ a * ex) := by
  rw [supplier_iff_odd ex_supplied (by decide) (by decide) ha]
  rintro ⟨d, c⟩
  have a17 : a = 17 := by omega
  subst a17
  revert d
  decide

/- ### Part 4. A reduction of H2a to supplied systems with a nearly minimal supplier -/

/-- The supplied odd systems with supplier `D` in the interval
`(2 ^ (C - 1), (1 + 2 ^ (-j)) * 2 ^ (C - 1)]` have at most `K` open bases.
The abundancy of such a system lies in `[2 / (1 + 2 ^ (-j)), 2)`. -/
def NearTwo (j K : ℕ) : Prop :=
  ∀ D C m : ℕ, Supplied D C m → Odd m → Odd D → 2 ^ (C - 1) < D →
    2 ^ j * D ≤ (2 ^ j + 1) * 2 ^ (C - 1) →
    4 ≤ (m.primeFactors.filter (fun p => p ≠ 2 ∧ m.factorization p = 1)).card →
    ∀ A : Finset ℕ, (∀ p ∈ A, Rep m p ∧ Open m p) → A.card ≤ K

theorem oddPart_factorization (n : ℕ) {p : ℕ} (hp : p ≠ 2) :
    (ordCompl[2] n).factorization p = n.factorization p := by
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp]

theorem oddPart_mem {n p : ℕ} (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) :
    p ∈ (ordCompl[2] n).primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
  rwa [oddPart_factorization n p2]

/-- The odd part of a unitary perfect number with `v₂(n) = a ≥ 1` has the supplier `2 ^ a + 1`. -/
theorem oddPart_supplied {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (a0 : n.factorization 2 ≠ 0) :
    Supplied (2 ^ n.factorization 2 + 1) (n.factorization 2 + 1) (ordCompl[2] n) ∧
      Odd (ordCompl[2] n) := by
  have nz := hn.2.ne'
  have split := Nat.ordProj_mul_ordCompl_eq_self n 2
  have nd := Nat.not_dvd_ordCompl Nat.prime_two nz
  have odd : Odd (ordCompl[2] n) :=
    Nat.not_even_iff_odd.mp (fun e => nd (even_iff_two_dvd.mp e))
  have cop : (2 ^ n.factorization 2).Coprime (ordCompl[2] n) :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr odd)
  have us := usigma_mul cop
  rw [split, usigma_two_pow a0, usigma_of_isUnitaryPerfect hn] at us
  refine ⟨⟨Nat.ordCompl_pos 2 nz, ?_⟩, odd⟩
  rw [← us]
  conv_lhs => rw [← split]
  ring

/-- H2a follows from a bound for the supplied systems with a nearly minimal supplier. -/
theorem H2a_of_nearTwo {j K : ℕ} (h : NearTwo j K) : H2a := by
  refine ⟨max K j, fun n hn four A hA => ?_⟩
  have two := open_two_adic hn A hA
  by_cases a0 : n.factorization 2 = 0
  · exact le_max_of_le_left (by omega)
  by_cases small : n.factorization 2 < j
  · exact le_max_of_le_right (by omega)
  obtain ⟨sup, odd⟩ := oddPart_supplied hn a0
  have oddD : Odd (2 ^ n.factorization 2 + 1) :=
    Even.add_one (Nat.even_pow.mpr ⟨even_two, a0⟩)
  refine le_max_of_le_left (h _ _ _ sup odd oddD ?_ ?_ ?_ A ?_)
  · rw [Nat.add_sub_cancel]
    exact Nat.lt_succ_self _
  · rw [Nat.add_sub_cancel]
    have le : 2 ^ j ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith only [le]
  · refine four.trans (Finset.card_le_card ?_)
    intro p hp
    obtain ⟨pm, p2, one⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨oddPart_mem pm p2, p2, by rw [oddPart_factorization n p2]; exact one⟩
  · intro p hp
    obtain ⟨⟨pm, p2, pe⟩, r, ⟨rm, r2, dv, ord⟩, one⟩ := hA p hp
    refine ⟨⟨oddPart_mem pm p2, p2, by rw [oddPart_factorization n p2]; exact pe⟩, r,
      ⟨oddPart_mem rm r2, r2, ?_, ?_⟩, by rw [oddPart_factorization n r2]; exact one⟩
    · rw [oddPart_factorization n p2]; exact dv
    · rw [oddPart_factorization n p2]; exact ord

/-- Without a condition on the supplier the bound fails for `K = 2`. The script
FablePrivate1052_verify.py checks systems that refute `NearTwo 0 28`. -/
theorem not_nearTwo_zero_two : ¬ NearTwo 0 2 := by
  intro h
  obtain ⟨sup, odd, _, _, _, _, four, A, card, open'⟩ := relaxed_three_open
  have := h _ _ _ sup odd (by decide) (by decide) (by decide) four A open'
  omega

end FablePrivate1052

#print axioms FablePrivate1052.balance
#print axioms FablePrivate1052.simple_unique
#print axioms FablePrivate1052.simple_feeder
#print axioms FablePrivate1052.open_private
#print axioms FablePrivate1052.open_le_terminals
#print axioms FablePrivate1052.terminal_repeated
#print axioms FablePrivate1052.supplier_iff
#print axioms FablePrivate1052.supplier_iff_odd
#print axioms FablePrivate1052.open_two_adic
#print axioms FablePrivate1052.H2a_of_two_adic
#print axioms FablePrivate1052.H2a_of_terminals
#print axioms FablePrivate1052.relaxed_three_open
#print axioms FablePrivate1052.ex_not_perfect
#print axioms FablePrivate1052.H2a_of_nearTwo
#print axioms FablePrivate1052.not_nearTwo_zero_two
