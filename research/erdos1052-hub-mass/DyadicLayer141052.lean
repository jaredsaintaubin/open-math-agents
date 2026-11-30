import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{14}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows14g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967], [19423], [(28543, 17), (31735, 5), (32767, 7)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933], [19423], [(28543, 17), (31731, 3), (32767, 7)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191], [19423], [(28543, 17), (31735, 5), (32763, 3), (32767, 7)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381], [19423], [(28543, 17), (31735, 5), (32761, 181), (32767, 7)]⟩]

private theorem rows14g0_checked : rows14g0.all (verifies 16384 heads15)=true := by decide +kernel

private def rowData14 := rows14g0

private theorem heads14_eq : rowData14.map RowData.head=heads14 := by decide +kernel

private theorem checked14 : rowData14.all (verifies 16384 heads15)=true := by
  simp only [rowData14, rows14g0_checked]

theorem layer14 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,16384<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 32768 (windowHead n 32768)
      (freeHead (windowHead n 32768))) (old : hit n 16384 heads14) :
    hit n 32768 heads15 :=
  step hn hi near rowData14 heads15 checked14 (heads14_eq ▸ old)

#print axioms layer14
end Erdos1052.RepeatedMassSieve.Dyadic
