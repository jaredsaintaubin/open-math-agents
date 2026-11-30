import TwoFiveSuppliers1052

/-! Bound every simple-prime path above a finite cutoff using the simple
primes below it, the Mersenne ends and the ends at repeated primes. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052

def windowHead (n X : ℕ) := (simples n).filter (fun p=>p≤X)
def pathWeight (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

def freeHead (S : Finset ℕ) := S.filter (fun r=>∀p∈S,¬r∣p+1)

def highHubEnds (n X : ℕ) := (hubEnds n).filter (fun q=>X<q)

theorem simpleWindowProductHighHubs {n X Y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xp : 4≤X)
    (yp : 4≤Y) (mers : ∀p∈simples n,X<p → lop p=1 → Y≤p) :
    let S := windowHead n X
    (∏p∈simples n,(1+1/(p:ℚ))) ≤
      (∏p∈S,(1+1/(p:ℚ)))*pathWeight X^(freeHead S).card*
      (((Y:ℚ)+1)/((Y:ℚ)-3))*(∏q∈highHubEnds n X,pathWeight q) := by
  classical
  let S := windowHead n X
  let U := simples n\S
  let L := U.filter (fun q=>lop q∉U)
  let A := L.filter (fun q=>lop q∈S)
  let O := L\A
  let M := O.filter (fun q=>lop q=1)
  let E := O\M
  have ss : S⊆simples n := filter_subset ..
  have us : U⊆simples n := sdiff_subset
  have ls : L⊆U := filter_subset ..
  have al : A⊆L := filter_subset ..
  have ol : O⊆L := sdiff_subset
  have mo : M⊆O := filter_subset ..
  have eo : E⊆O := sdiff_subset
  have gt (q : ℕ) (hq : q∈U) : X<q := lt_of_not_ge (fun le=>(mem_sdiff.mp hq).2 (mem_filter.mpr ⟨us hq,le⟩))
  have weight1 {p : ℕ} (ge : 2≤p) : 1≤pathWeight p := by
    apply (show (1:ℚ)≤1+1/(p:ℚ) by linarith [show (0:ℚ)≤1/(p:ℚ) by positivity]).trans
    exact one_add_le_B ge
  have paths := path_bound lop pathWeight U.card U rfl
    (fun q hq=>(simple_prime (us hq)).1.pos) (fun q hq h=>
      let c := simple_prime (us h)
      let p := simple_prime (us hq)
      (by have := two_mul_le c.1 c.2 p.1 p.2 (lop_spec q).1; have := c.1.two_le; omega))
    (fun p hp q hq h eq=>simple_parent_unique hn (us h) (us hp) (us hq)
      (lop_spec p).1 (eq ▸ (lop_spec q).1))
    (fun p hp=>one_add_le_B (simple_prime (us hp)).1.two_le)
    (fun p hp h=>B_step (simple_prime (us h)).1.two_le
      (two_mul_le (simple_prime (us h)).1 (simple_prime (us h)).2
        (simple_prime (us hp)).1 (simple_prime (us hp)).2 (lop_spec p).1))
  have card : A.card≤(freeHead S).card := card_le_card_of_injOn lop
    (fun p hp=>mem_filter.mpr ⟨(mem_filter.mp hp).2,by
      intro t ht dvd
      have eq := simple_parent_unique hn (ss (mem_filter.mp hp).2) (us (ls (al hp)))
        (ss ht) (lop_spec p).1 dvd
      exact (mem_sdiff.mp (ls (al hp))).2 (eq ▸ ht)⟩) (fun p hp q hq eq=>
      simple_parent_unique hn (ss (mem_filter.mp hp).2) (us (ls (al hp))) (us (ls (al hq)))
        (lop_spec p).1 (eq ▸ (lop_spec q).1))
  have ca : (∏p∈A,pathWeight p) ≤ pathWeight X^(freeHead S).card := by
    calc
      _ ≤ ∏_∈A,pathWeight X := prod_le_prod
        (fun p hp=>zero_le_one.trans (weight1 (simple_prime (us (ls (al hp)))).1.two_le))
        (fun p hp=>B_anti (by omega) (gt _ (ls (al hp))).le)
      _ = _ := prod_const ..
      _ ≤ _ := pow_le_pow_right₀ (weight1 (by omega)) card
  have mb := tail_bound M.card M Y rfl yp (fun q hq=>mers q (us (ls (ol (mo hq))))
    (gt _ (ls (ol (mo hq)))) (mem_filter.mp hq).2)
    (fun q hq r hr le=>by
      obtain ⟨k,hk⟩ := (lop_spec q).2.1 (mem_filter.mp hq).2
      obtain ⟨i,hi⟩ := (lop_spec r).2.1 (mem_filter.mp hr).2
      have ki : k < i := by
        by_contra! ge
        have := Nat.pow_le_pow_right (by decide : 0<2) ge
        omega
      have ge := Nat.pow_le_pow_right (by decide : 0<2) ki
      rw [pow_succ] at ge
      omega)
  have hub : E⊆hubEnds n := by
    intro q he
    have ql := ol (eo he)
    have qp := us (ls ql)
    have not1 : lop q≠1 := fun eq=>(mem_sdiff.mp he).2 (mem_filter.mpr ⟨eo he,eq⟩)
    obtain ⟨pr,odd⟩ := (lop_spec q).2.2.1 not1
    have pm := odd_prime_mem hn pr odd ((lop_spec q).1.trans (simple_succ_dvd hn qp))
    refine mem_filter.mpr ⟨qp,mem_repeats.mpr ⟨pm,odd,?_⟩⟩
    intro simple
    have qs := mem_simples.mpr ⟨pm,odd,simple⟩
    have outside := (mem_filter.mp ql).2
    have inside : lop q∈S := by_contra (fun h=>outside (mem_sdiff.mpr ⟨qs,h⟩))
    exact (mem_sdiff.mp (eo he)).2 (mem_filter.mpr ⟨ql,inside⟩)
  have high : E⊆highHubEnds n X := fun q hq=>mem_filter.mpr ⟨hub hq,gt q (ls (ol (eo hq)))⟩
  have hweight (q : ℕ) (hq : q∈highHubEnds n X) : 1≤pathWeight q :=
    weight1 (simple_prime (mem_filter.mp (mem_filter.mp hq).1).1).1.two_le
  have ce := prod_le_prod_of_subset_of_one_le high (fun q hq=>zero_le_one.trans (hweight q (high hq)))
    (fun q hq _=>hweight q hq)
  have sn : (0:ℚ)≤∏q∈S,(1+1/(q:ℚ)) := prod_nonneg (fun _ _=>by positivity)
  have en : (0:ℚ)≤∏q∈E,pathWeight q := prod_nonneg (fun q hq=>zero_le_one.trans (hweight q (high hq)))
  have an : (0:ℚ)≤∏q∈A,pathWeight q := prod_nonneg (fun q hq=>zero_le_one.trans (weight1 (simple_prime (us (ls (al hq)))).1.two_le))
  have mer : (0:ℚ)≤((Y:ℚ)+1)/((Y:ℚ)-3) := div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(Y:ℤ)-3))
  have pr := prod_sdiff ss (f:=fun q : ℕ=>1+1/(q:ℚ))
  change (∏q∈U,(1+1/(q:ℚ)))*(∏q∈S,(1+1/(q:ℚ)))=_ at pr
  rw [←pr]
  apply (mul_le_mul_of_nonneg_right paths sn).trans
  change (∏q∈L,pathWeight q)*_≤_
  rw [←prod_sdiff al,←prod_sdiff mo]
  change ((∏q∈E,pathWeight q)*(∏q∈M,pathWeight q)*(∏q∈A,pathWeight q))*(∏q∈S,(1+1/(q:ℚ)))≤_
  have hb := mul_le_mul_of_nonneg_left mb en
  have hec := mul_le_mul_of_nonneg_right ce mer
  have cmb := mul_le_mul (hb.trans hec) ca an
    (mul_nonneg (prod_nonneg (fun q hq=>zero_le_one.trans (hweight q hq))) mer)
  exact (mul_le_mul_of_nonneg_right cmb sn).trans_eq (by ring)

theorem simpleWindowProductFree {n X Y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xp : 4≤X)
    (yp : 4≤Y) (mers : ∀p∈simples n,X<p → lop p=1 → Y≤p) :
    let S := windowHead n X
    (∏p∈simples n,(1+1/(p:ℚ))) ≤
      (∏p∈S,(1+1/(p:ℚ)))*pathWeight X^(freeHead S).card*
      (((Y:ℚ)+1)/((Y:ℚ)-3))*(∏q∈hubEnds n,pathWeight q) := by
  have step := simpleWindowProductHighHubs hn xp yp mers
  have wt (p : ℕ) (hp : p∈hubEnds n) : 1≤pathWeight p := by
    apply (show (1:ℚ)≤1+1/(p:ℚ) by linarith [show (0:ℚ)≤1/(p:ℚ) by positivity]).trans
    exact one_add_le_B (simple_prime (mem_filter.mp hp).1).1.two_le
  have sub : highHubEnds n X⊆hubEnds n := filter_subset ..
  have inc := prod_le_prod_of_subset_of_one_le sub (fun q hq=>zero_le_one.trans (wt q (sub hq)))
    (fun q hq _=>wt q hq)
  have dy : (0:ℚ)≤(Y:ℚ)-3 := by exact_mod_cast (by omega : 0≤(Y:ℤ)-3)
  have dx : (0:ℚ)≤(X:ℚ)-1 := by exact_mod_cast (by omega : 0≤(X:ℤ)-1)
  have non : 0≤pathWeight X := div_nonneg (by positivity) dx
  exact step.trans (mul_le_mul_of_nonneg_left inc (by positivity))

theorem simpleWindowProduct {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (xp : 4≤X) :
    let S := windowHead n X
    (∏p∈simples n,(1+1/(p:ℚ))) ≤
      (∏p∈S,(1+1/(p:ℚ)))*pathWeight X^S.card*
      (((X:ℚ)+1)/((X:ℚ)-3))*(∏q∈hubEnds n,pathWeight q) := by
  let S := windowHead n X
  have st := simpleWindowProductFree hn xp xp (fun _ _ lt _=>lt.le)
  have le : (freeHead S).card≤S.card := card_le_card (filter_subset ..)
  have den : (0:ℚ)<(X:ℚ)-1 := by exact_mod_cast (by omega : 0<(X:ℤ)-1)
  have path : 1≤pathWeight X := (le_div_iff₀ den).mpr (by linarith)
  have mer : (0:ℚ)≤((X:ℚ)+1)/((X:ℚ)-3) := div_nonneg (by positivity) (by exact_mod_cast (by omega : 0≤(X:ℤ)-3))
  exact st.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ path le)
      (prod_nonneg (fun _ _=>by positivity))) mer) (hub_nonneg n))

#print axioms simpleWindowProductFree
#print axioms simpleWindowProduct
end Erdos1052.RepeatedMassSieve
