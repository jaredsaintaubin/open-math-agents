import LargeBaseReciprocal1052

/-! A bound on the reciprocal tail for any fixed exponent ratio above one. -/
namespace Erdos1052.LargeBaseTail
open PrimitiveSmooth1052 Erdos1052.MixedBox

theorem nearLinearTail {n J k Y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P, ∀r,fullEdge n p r → r∈E) (yp : 0<Y)
    (source : ∀p∈P, 4^(max 64 J)≤n.factorization p ∧
      (n.factorization p)^(k+1)≤p^k ∧ Y^(k+1)≤p) :
    (∑p∈P,(p:ℝ)⁻¹) ≤ 4*(2:ℝ)^k*E.card/Y := by
  classical
  let B (i : ℕ) := 2^i * Y
  have pos (i : ℕ) : 0 < B i := Nat.mul_pos (pow_pos (by decide) _) yp
  have step (i : ℕ) : B (i+1)=2*B i := by dsimp [B]; rw [pow_succ',Nat.mul_assoc]
  have ex (p : ℕ) : ∃ i : ℕ, p < (B (i+1))^(k+1) := by
    refine ⟨p,?_⟩
    have big : p < 2^(p+1) := by have := Nat.lt_two_pow_self (n:=p+1); omega
    have m : 2^(p+1) ≤ B (p+1) := Nat.le_mul_of_pos_right _ yp
    exact big.trans_le (m.trans (Nat.le_self_pow (by omega) _))
  let tag (p : ℕ) := Nat.find (ex p)
  have bounded (p : ℕ) (hp : p∈P) : (B (tag p))^(k+1) ≤ p ∧ p < (B (tag p+1))^(k+1) := by
    refine ⟨?_,Nat.find_spec (ex p)⟩
    cases eq : tag p with
    | zero => simpa [B] using (source p hp).2.2
    | succ j =>
      apply Nat.le_of_not_gt
      exact Nat.find_min (ex p) (show j<tag p by omega)
  let bands := P.image tag
  have band (i : ℕ) (_ : i ∈ bands) : (∑p∈P.filter (fun p=>tag p=i),(p:ℝ)⁻¹) ≤
      ((2*(2:ℝ)^k*E.card)/Y)*(1/2:ℝ)^i := by
    let Q := P.filter (fun p=>tag p=i)
    have sub : Q⊆P := Finset.filter_subset ..
    have inside (p : ℕ) (hp : p∈Q) : (B i)^(k+1) ≤ p ∧ p < (2*B i)^(k+1) := by
      have b := bounded p (sub hp)
      rwa [(Finset.mem_filter.mp hp).2,step] at b
    let f (p : ℕ) := n.factorization p
    let V := Q.image f
    have indices : V ⊆ Finset.range ((2*B i)^k) := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      apply Finset.mem_range.mpr
      apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero k)).mp
      rw [←pow_mul, Nat.mul_comm k (k+1),pow_mul]
      rcases Nat.eq_zero_or_pos k with z | kp
      · have h := (source p (sub hp)).2.1
        have big := (source p (sub hp)).1
        have two : 2 ≤ 4^(max 64 J) := by
          apply (show 2≤4 by decide).trans
          simpa using Nat.pow_le_pow_right (by decide : 0<4) (show 1 ≤ max 64 J by omega)
        simp [z] at h
        omega
      · exact (source p (sub hp)).2.1.trans_lt (Nat.pow_lt_pow_left (inside p hp).2 kp.ne')
    have ev : V.card≤(2*B i)^k := by simpa using Finset.card_le_card indices
    have fiber (e : ℕ) (he : e∈V) : (∑p∈Q.filter (fun p=>f p=e),(p:ℝ)⁻¹) ≤
        2*(E.card:ℝ)/((B i:ℕ):ℝ)^(k+1) := by
      let R := Q.filter (fun p=>f p=e)
      have sr : R⊆Q := Finset.filter_subset ..
      have eq (p : ℕ) (hp : p∈R) : n.factorization p=e := (Finset.mem_filter.mp hp).2
      obtain ⟨p₀,hp₀,eq₀⟩ := Finset.mem_image.mp he
      have big : 4^(max 64 J)≤e := eq₀ ▸ (source p₀ (sub hp₀)).1
      have res := sharedDivisorTail (J:=J) (U:=e) (R:=1) hn (by decide) R E ((sr.trans sub).trans mem) cap
        (fun p hp=>closed p (sub (sr hp))) (fun p hp=>(eq p hp).le)
        (fun p hp q hq=>by rw [eq p hp,eq q hq,one_mul])
        (fun p hp q hq _=>by rw [eq p hp,eq q hq,Nat.gcd_self]; exact largeIndex big)
        (pow_pos (pos i) (k+1)) (fun p hp=>(inside p (sr hp)).1)
      exact_mod_cast res
    have total := Finset.sum_le_sum fiber
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp)] at total
    rw [Finset.sum_const,nsmul_eq_mul] at total
    have ev' : (V.card:ℝ)≤(2*(B i:ℝ))^k := by exact_mod_cast ev
    apply total.trans ((mul_le_mul_of_nonneg_right ev' (by positivity)).trans_eq ?_)
    have y : (0:ℝ)<Y := by exact_mod_cast yp
    have bi : (0:ℝ)<B i := by exact_mod_cast pos i
    rw [mul_pow,pow_succ (B i:ℝ),div_eq_mul_inv]
    dsimp only [B]
    push_cast
    rw [one_div,inv_pow]
    field_simp
  have all := Finset.sum_le_sum band
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem tag hp),←Finset.mul_sum] at all
  have geo := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).summable.sum_le_tsum bands (fun i _=>by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at geo
  norm_num at geo
  exact all.trans ((mul_le_mul_of_nonneg_left geo (by positivity : 0≤2*(2:ℝ)^k*E.card/Y)).trans_eq (by ring))

#print axioms nearLinearTail
end Erdos1052.LargeBaseTail