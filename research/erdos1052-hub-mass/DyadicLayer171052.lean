import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{17}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows17g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423], [155383], [(228351, 3), (253855, 5), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 63463], [155383], [(228351, 3), (253851, 3), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423, 131071], [155383], [(228351, 3), (253855, 5), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463], [], [(155391, 3), (228351, 3), (253851, 3), (262143, 3)]⟩]

private theorem rows17g0_checked : rows17g0.all (verifies 131072 heads18)=true := by decide +kernel

private def rows17g1 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071], [], [(155391, 3), (228351, 3), (253851, 3), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 7933, 131071], [], [(155391, 3), (228351, 3), (253855, 5), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191], [262111], [(155391, 3), (228351, 3), (253887, 3), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381], [], [(155391, 3), (228351, 3), (253887, 3), (262095, 3), (262143, 3)]⟩]

private theorem rows17g1_checked : rows17g1.all (verifies 131072 heads18)=true := by decide +kernel

private def rows17g2 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943], [], [(155391, 3), (228351, 3), (253885, 5), (262095, 3), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071], [], [(155391, 3), (228351, 3), (253887, 3), (262095, 3), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423], [155383, 262111], [(228351, 3), (253887, 3), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943], [155383, 262111], [(228351, 3), (253885, 5), (262143, 3)]⟩]

private theorem rows17g2_checked : rows17g2.all (verifies 131072 heads18)=true := by decide +kernel

private def rows17g3 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071], [155383, 262111], [(228351, 3), (253885, 5), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 131071], [155383, 262111], [(228351, 3), (253887, 3), (262141, 11), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 126943], [262111], [(155391, 3), (228351, 3), (253885, 5), (262143, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 126943, 131071], [262111], [(155391, 3), (228351, 3), (253885, 5), (262141, 11), (262143, 3)]⟩]

private theorem rows17g3_checked : rows17g3.all (verifies 131072 heads18)=true := by decide +kernel

private def rows17g4 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 131071], [262111], [(155391, 3), (228351, 3), (253887, 3), (262141, 11), (262143, 3)]⟩]

private theorem rows17g4_checked : rows17g4.all (verifies 131072 heads18)=true := by decide +kernel

private def rowData17 := rows17g0 ++ rows17g1 ++ rows17g2 ++ rows17g3 ++ rows17g4

private theorem heads17_eq : rowData17.map RowData.head=heads17 := by decide +kernel

private theorem checked17 : rowData17.all (verifies 131072 heads18)=true := by
  simp only [rowData17, List.all_append, rows17g0_checked, rows17g1_checked, rows17g2_checked, rows17g3_checked, rows17g4_checked, Bool.and_self]

theorem layer17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,131072<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 262144 (windowHead n 262144)
      (freeHead (windowHead n 262144))) (old : hit n 131072 heads17) :
    hit n 262144 heads18 :=
  step hn hi near rowData17 heads18 checked17 (heads17_eq ▸ old)

#print axioms layer17
end Erdos1052.RepeatedMassSieve.Dyadic
