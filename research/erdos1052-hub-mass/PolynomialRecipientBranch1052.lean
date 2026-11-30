import TopExponentRank1052
import SmallPrimitiveMatching1052

/-! A uniform branch of the public rough-exponent count. Source prime sizes are unrestricted. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

private theorem orderDvdPred {n p r : ℕ} (edge : fullEdge n p r) :
    2*n.factorization p ∣ r-1 := by
  have rp := Nat.prime_of_mem_primeFactors edge.1
  let : Fact r.Prime := ⟨rp⟩
  have ep : n.factorization p≠0 := by
    intro z
    have dv := edge.2.2.1
    rw [z,pow_zero] at dv
    exact edge.2.1 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have nr : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p ep))).mp edge.2.2.1)
  rw [←edge.2.2.2]
  exact ZMod.orderOf_dvd_card_sub_one (fun z=>nr ((ZMod.natCast_eq_zero_iff ..).mp z))

/-- Only h large distinct prime divisors can each have h-th power at least r. -/
private theorem fewLabels {r h : ℕ} (rp : r.Prime) :
    (((r-1).primeFactors.filter (fun l=>r≤l^h)).card)≤h := by
  let F := (r-1).primeFactors.filter (fun l=>r≤l^h)
  change F.card≤h
  by_cases non : F.Nonempty
  · let a := F.min' non
    have m := F.min'_mem non
    have ap := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp m).1
    have low : a^F.card ≤ ∏x∈F,x := by
      simpa using Finset.prod_le_prod' (s:=F) (f:=fun _=>a) (g:=id) (fun x hx=>F.min'_le x hx)
    have dv := (Finset.prod_dvd_prod_of_subset F (r-1).primeFactors id (Finset.filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd (r-1))
    have lim := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) dv
    have upper : r≤a^h := (Finset.mem_filter.mp m).2
    exact (Nat.pow_lt_pow_iff_right ap.one_lt).mp (low.trans_lt (lim.trans_lt (by have := rp.pos; omega : r-1<a^h))) |>.le
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

/-- If each source exponent has a large prime factor l, one full-order recipient is
at most l^h, and every full-order recipient has exponent at most l^h, then the total
number of sources is bounded uniformly, even when the witnesses l differ. -/
theorem polynomialRecipientCount {n J h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 0<h)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (witness : ∀p∈P,∃l∈(n.factorization p).primeFactors,
      4^(max 64 (h*J)) ≤ l ∧ (∃r,fullEdge n p r ∧ r≤l^h) ∧
      ∀s,fullEdge n p s → n.factorization s≤l^h) :
    P.card≤2*h^2*J^2 := by
  classical
  choose! label data using witness
  let U := P.image label
  let F := fun r : ℕ=>(r-1).primeFactors.filter (fun l=>r≤l^h)
  let T := E∩n.primeFactors
  have cover : U⊆T.biUnion F := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨ml,_,⟨r,edge,small⟩,_⟩ := data p hp
    have dr := ((Nat.dvd_of_mem_primeFactors ml).trans (dvd_mul_left _ 2)).trans (orderDvdPred edge)
    have rp := Nat.prime_of_mem_primeFactors edge.1
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_inter.mpr ⟨closed p hp r edge,edge.1⟩,Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ml,dr,by have:=rp.two_le; omega⟩,small⟩⟩
  have cu : U.card ≤ J*h := calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑r∈T,(F r).card := Finset.card_biUnion_le
    _ ≤ ∑_r∈T,h := Finset.sum_le_sum (fun r hr=>fewLabels (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).2))
    _ ≤ _ := by simp only [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_left).trans cap)
  have fiber (l : ℕ) (hl : l∈U) : (P.filter (fun p=>label p=l)).card ≤ (2*h)*J := by
    obtain ⟨p₀,h₀,eq₀⟩ := Finset.mem_image.mp hl
    let Q := P.filter (fun p=>label p=l)
    let R := E.filter (fun r=>n.factorization r≤l^h)
    have sub : Q⊆P := Finset.filter_subset _ _
    have cr : R.card≤J := (Finset.card_filter_le ..).trans cap
    have seen (p : ℕ) (hp : p∈Q) : l∈(n.factorization p).primeFactors ∧
        (∃r,fullEdge n p r ∧ r≤l^h) ∧ ∀s,fullEdge n p s → n.factorization s≤l^h := by
      obtain ⟨ml,_,sm,sh⟩ := data p (sub hp)
      rw [←(Finset.mem_filter.mp hp).2]
      exact ⟨ml,sm,sh⟩
    apply (polynomialDepthRank (h:=h) (d:=l) hn hh Q R (sub.trans mem) cr ?_ ?_ ?_ ?_ ?_).trans
      (Nat.mul_le_mul_left _ cr)
    · intro p hp r ed
      exact Finset.mem_filter.mpr ⟨closed p (sub hp) r ed,(seen p hp).2.2 r ed⟩
    · intro p hp
      obtain ⟨r,ed,sm⟩ := (seen p hp).2.1
      have rp := Nat.prime_of_mem_primeFactors ed.1
      have le := Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le; omega) (orderDvdPred ed)
      omega
    · intro r hr
      exact (Finset.mem_filter.mp hr).2
    · intro p hp q hq _
      have de := Nat.dvd_of_mem_primeFactors (seen p hp).1
      have df := Nat.dvd_of_mem_primeFactors (seen q hq).1
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (seen p hp).1).2.2))
        (Nat.dvd_gcd de df)
    · exact eq₀ ▸ (data p₀ h₀).2.1
  have counted := Finset.sum_le_sum fiber
  have partition := Finset.sum_fiberwise_of_maps_to (s:=P) (t:=U) (g:=label)
    (fun p hp=>Finset.mem_image_of_mem label hp) (fun _ : ℕ=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at partition counted
  rw [partition] at counted
  apply counted.trans ((Nat.mul_le_mul_right _ cu).trans_eq ?_)
  ring

#print axioms polynomialRecipientCount
end Erdos1052.MixedBox