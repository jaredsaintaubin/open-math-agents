import FiveSupplierBound1052

/-! The bounded simple supplier of 5 has only three possible values when
all repeated odd primes exceed 600. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem candidates : (range 600).filter (fun i : ℕ=>i.Prime ∧ 5∣i+1 ∧ ¬3∣i+1 ∧
    ¬25∣i+1 ∧ ¬11∣i+1 ∧ ¬23∣i+1 ∧ ¬41∣i+1 ∧ ¬19∣i+1) = {19,79,139} := by decide

theorem supplierList {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3∈simples n)
    (h5 : 5∈simples n) (hs : s∈simples n) (lt : s<600) (dv : 5∣s+1)
    (hi : ∀r∈repeats n,600<r) : s=19 ∨ s=79 ∨ s=139 := by
  have pp := (simple_prime hs).1
  have sd := simple_succ_dvd hn hs
  have simpleOfDvd (r : ℕ) (rp : r.Prime) (odd : r≠2) (sm : r≤600) (rr : r∣s+1) : r∈simples n := by
    have rm := odd_prime_mem hn rp odd (rr.trans sd)
    refine mem_simples.mpr ⟨rm,odd,?_⟩
    by_contra ne
    exact (not_lt_of_ge sm) (hi r (mem_repeats.mpr ⟨rm,odd,ne⟩))
  have avoid (r : ℕ) (prime : r.Prime) (gt : 5<r) (rb : r≤600) (r3 : 3∣r+1) : ¬r∣s+1 := by
    intro rd
    have simple := simpleOfDvd r prime (by omega) rb rd
    have := simple_parent_unique hn h3 simple h5 r3 (by decide)
    omega
  have no3 : ¬3∣s+1 := by
    intro q
    have := simple_parent_unique hn h3 hs h5 q (by decide)
    omega
  have no25 : ¬25∣s+1 := by
    intro h
    have c : Nat.Coprime 25 2 := by decide
    have eq := c.dvd_of_dvd_mul_left (h.trans sd)
    have val := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hn.2.ne').mp
      (show 5^2∣n from eq)
    rw [(mem_simples.mp h5).2.2] at val
    omega
  have no19 : ¬19∣s+1 := by
    intro h
    have s19 := simpleOfDvd 19 (by decide) (by decide) (by decide) h
    have eq := simple_parent_unique hn h5 hs s19 dv (by decide)
    omega
  have ok : s∈(range 600).filter (fun i : ℕ=>i.Prime ∧ 5∣i+1 ∧ ¬3∣i+1 ∧
      ¬25∣i+1 ∧ ¬11∣i+1 ∧ ¬23∣i+1 ∧ ¬41∣i+1 ∧ ¬19∣i+1) := mem_filter.mpr
    ⟨mem_range.mpr lt,pp,dv,no3,no25,avoid 11 (by decide) (by decide) (by decide) (by decide),
      avoid 23 (by decide) (by decide) (by decide) (by decide),
      avoid 41 (by decide) (by decide) (by decide) (by decide),no19⟩
  simpa only [candidates,mem_insert,mem_singleton] using ok

theorem smallRepeated_or_threeSuppliers (H : ℝ) (D : ℕ) : ∃B : ℕ,∀n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∑p∈repeats n,(p:ℝ)⁻¹)≤H →
    (∃r∈repeats n,r≤B) ∨ (2^D∣n.factorization 2 ∧ 4∣n.factorization 2 ∧
      3∈simples n ∧ 5∈simples n ∧ (19∈simples n ∨ 79∈simples n ∨ 139∈simples n)) := by
  obtain ⟨B₁,chain⟩ := smallRepeated_or_smallSupplier H
  obtain ⟨B₂,ord⟩ := smallRepeated_of_binary_order H D
  let B := max 600 (max B₁ B₂)
  refine ⟨B,?_⟩
  intro n hn ha mass
  by_cases small : ∃r∈repeats n,r≤B
  · exact Or.inl small
  right
  have hi (r : ℕ) (hr : r∈repeats n) : B<r := lt_of_not_ge (fun le=>small ⟨r,hr,le⟩)
  have b1 : B₁≤B := (le_max_left ..).trans (le_max_right ..)
  have b2 : B₂≤B := (le_max_right ..).trans (le_max_right ..)
  have b6 : 600≤B := le_max_left .. 
  have dv : 2^D∣n.factorization 2 := by
    by_contra no
    obtain ⟨r,hr,h⟩ := ord n hn ha mass no
    exact small ⟨r,hr,h.trans b2⟩
  obtain ⟨four,h3,h5,s,hs,lt,sd⟩ := (chain n hn ha mass).resolve_left (by
    rintro ⟨r,hr,h⟩
    exact small ⟨r,hr,h.trans b1⟩)
  refine ⟨dv,four,h3,h5,?_⟩
  rcases supplierList hn h3 h5 hs lt sd (fun r hr=>b6.trans_lt (hi r hr)) with eq|eq|eq
  · exact Or.inl (eq ▸ hs)
  · exact Or.inr (Or.inl (eq ▸ hs))
  · exact Or.inr (Or.inr (eq ▸ hs))

#print axioms supplierList
#print axioms smallRepeated_or_threeSuppliers
end Erdos1052.RepeatedMassSieve
