import SinglePowerWindow1052

/-! The mandatory small simple primes for the cubic and fourth powers of 3. -/
namespace Erdos1052.SinglePowerWindow
open Finset FablePrefixGap1052 RepeatedMassSieve

theorem seedSimple {n r e q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : OnlyPower n r e)
    (qp : q.Prime) (odd : q≠2) (nr : q≠r) (dv : q∣1+r^e) : q∈simples n := by
  have seed := succ_dvd hn (primeData core).2.2
  rw [core.2] at seed
  have mem := odd_prime_mem hn qp odd (dv.trans seed)
  refine mem_simples.mpr ⟨mem,odd,?_⟩
  by_contra ne
  have rep := mem_repeats.mpr ⟨mem,odd,ne⟩
  exact nr (mem_singleton.mp (core.1 ▸ rep))

theorem threeStart {n e : ℕ} (core : OnlyPower n 3 e) : windowHead n 4=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨sp,le⟩ := mem_filter.mp hp
  obtain ⟨pp,odd⟩ := simple_prime sp
  have cert : ∀v : Fin 5,v.val.Prime → v.val≠2 → v.val=3 := by decide
  have eq := cert ⟨p,by omega⟩ pp odd
  have rep : 3∈repeats n := core.1 ▸ mem_singleton_self _
  exact (mem_repeats.mp rep).2.2 (eq ▸ (mem_simples.mp sp).2.2)

theorem binaryAtLeastFive {n e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : OnlyPower n 3 e)
    (ge : 3≤e) : 5≤n.factorization 2 := by
  by_contra! lt
  have dv : 27∣n := (Nat.Prime.pow_dvd_iff_le_factorization
    (by decide : Nat.Prime 3) hn.2.ne').mpr (ge.trans core.2.ge)
  rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn lt with rfl|rfl|rfl
  · exact (by decide : ¬27∣6) dv
  · exact (by decide : ¬27∣60) dv
  · exact (by decide : ¬27∣90) dv

#print axioms seedSimple
end Erdos1052.SinglePowerWindow

