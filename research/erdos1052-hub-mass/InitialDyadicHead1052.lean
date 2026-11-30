import DyadicHeadLimit1052

/-! The eight forced simple primes already determine the entire first window. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FableTwoModFour1052

theorem firstWindow {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : matchedCore⊆simples n) :
    windowHead n 4096=matchedCore := by
  classical
  have belong : ∀q∈matchedCore,q≤4096 := by decide
  apply Subset.antisymm _ (fun q hq=>mem_filter.mpr ⟨core hq,belong q hq⟩)
  intro p hp
  obtain ⟨sp,le⟩ := mem_filter.mp hp
  by_contra miss
  have pars : insert p matchedCore⊆simples n := insert_subset_iff.mpr ⟨sp,core⟩
  have w := simples_prod_le_two hn pars
  rw [prod_insert miss] at w
  have base : (∏q∈matchedCore,(1+1/(q:ℚ)))=1073741824/536977087 := by decide +kernel
  rw [base] at w
  have realp : (0:ℚ)<p := by exact_mod_cast (simple_prime sp).1.pos
  have bound : (p:ℚ)≤4096 := by exact_mod_cast le
  have inv : (1:ℚ)/4096≤1/p := one_div_le_one_div_of_le realp bound
  linarith only [w,inv]

#print axioms firstWindow
end Erdos1052.RepeatedMassSieve

