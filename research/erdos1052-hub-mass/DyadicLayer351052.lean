import DyadicHeads1052

/-! Check all transitions from the cutoff $2^{35}$. -/
namespace Erdos1052.RepeatedMassSieve.Dyadic

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private def rows35g0 : List RowData := [
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 1073733343], [], [(40732721151, 3), (59853799167, 3), (66554687487, 3), (68718933951, 3), (68719345663, 20897), (68719476735, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 2147483647], [], [(40732721151, 3), (59853799167, 3), (66554687455, 5), (68718934015, 5), (68719345663, 20897), (68719476703, 17), (68719476735, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2079833983, 5091590143], [], [(40732721143, 281), (59853799167, 3), (66554687455, 5), (68718934015, 5), (68719345663, 20897), (68719476735, 3)]⟩,
  ⟨[3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423, 126943, 131071, 155383, 524287, 4194271, 16248703, 33554167, 233803903, 2147483647, 5091590143], [], [(40732721143, 281), (59853799167, 3), (66554687487, 3), (68718934015, 5), (68719345663, 20897), (68719476703, 17), (68719476735, 3)]⟩]

private theorem rows35g0_checked : rows35g0.all (verifies 34359738368 heads36)=true := by decide +kernel

private def rowData35 := rows35g0

private theorem heads35_eq : rowData35.map RowData.head=heads35 := by decide +kernel

private theorem checked35 : rowData35.all (verifies 34359738368 heads36)=true := by
  simp only [rowData35, rows35g0_checked]

theorem layer35 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hi : ∀r∈FablePrefixGap1052.repeats n,34359738368<r)
    (near : (2*(marginScale:ℚ)-1)/marginScale < bareUpper 68719476736 (windowHead n 68719476736)
      (freeHead (windowHead n 68719476736))) (old : hit n 34359738368 heads35) :
    hit n 68719476736 heads36 :=
  step hn hi near rowData35 heads36 checked35 (heads35_eq ▸ old)

#print axioms layer35
end Erdos1052.RepeatedMassSieve.Dyadic
