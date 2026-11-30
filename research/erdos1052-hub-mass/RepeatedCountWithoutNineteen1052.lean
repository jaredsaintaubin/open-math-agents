import OnlyNineteenSupplier1052

/-! A uniform bound on the number of repeated odd primes away from 19
whenever their least prime grows at least linearly in their number. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052

theorem harmonic_of_card {S : Finset ℕ} (G : ℕ) (h : ∀r∈S,S.card≤G*r) :
    (∑r∈S,(r:ℝ)⁻¹)≤G := by
  by_cases empty : S=∅
  · simp [empty]
  have cp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have one (r : ℕ) (hr : r∈S) : (r:ℝ)⁻¹≤G/S.card := by
    have le := h r hr
    have rp : 0<r := by
      by_contra! zero
      have eq : r=0 := by omega
      rw [eq,Nat.mul_zero] at le
      omega
    rw [le_div_iff₀ (by exact_mod_cast cp)]
    rw [inv_mul_eq_div,div_le_iff₀ (by exact_mod_cast rp)]
    exact_mod_cast le
  calc
    _ ≤ ∑_∈S,(G:ℝ)/S.card := sum_le_sum one
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

theorem cardBoundWithoutNineteen (G : ℕ) : ∃C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    19∉simples n → (∀r∈repeats n,(repeats n).card≤G*r) → (repeats n).card≤C := by
  obtain ⟨B,alts⟩ := smallRepeated_or_nineteen G 0
  refine ⟨max 10 (G*B),?_⟩
  intro n hn no19 h
  by_cases ten : 10≤n.factorization 2
  · rcases alts n hn ten (harmonic_of_card G h) with ⟨r,hr,le⟩|other
    · exact ((h r hr).trans (Nat.mul_le_mul_left G le)).trans (le_max_right ..)
    · exact (no19 other.2.2.2.2).elim
  · have bound := card_repeats_add_card_hubEnds_le hn
    have : (repeats n).card≤10 := by omega
    exact this.trans (le_max_left ..)

theorem repeats_eq_set {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) : repeats n=S := by
  ext p
  rw [hs,mem_repeats]
  constructor
  · rintro ⟨mem,odd,ne⟩
    obtain ⟨pp,dv,nz⟩ := Nat.mem_primeFactors.mp mem
    have pos := Nat.Prime.factorization_pos_of_dvd pp nz dv
    exact ⟨pp,odd,(pp.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩
  · rintro ⟨pp,odd,dv⟩
    have le := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp dv
    have pd := (dvd_pow_self p (by decide : (2:ℕ)≠0)).trans dv
    exact ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩,odd,by omega⟩

theorem publicCardWithoutNineteen : ∃C : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    ∀S : Finset ℕ,(∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S,S.card≤z) → ¬19∣n → S.card≤C := by
  obtain ⟨C,cap⟩ := cardBoundWithoutNineteen 1
  refine ⟨C,?_⟩
  intro n hn S hs min no19
  have eq := repeats_eq_set hn S hs
  simpa only [eq] using cap n hn (fun h=>no19 (Nat.mem_primeFactors.mp (mem_simples.mp h).1).2.1)
    (by simpa only [eq,one_mul] using min)

#print axioms publicCardWithoutNineteen
#print axioms cardBoundWithoutNineteen
end Erdos1052.RepeatedMassSieve

