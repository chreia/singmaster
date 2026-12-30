module

public import Pascal.Fractions.Escape

/-!
# Exact ratios at primes above the cutoff

A rational approximation forces equality at every matching large
prime. The resulting multiples, or the lower half of the interval
when the ratio is integral, cannot carry that much prime mass.
-/

@[expose] public section

namespace Singmaster.Fractions

variable {d U n r s p v w a b m : ℕ}

theorem reduced_multiple (hs : 0 < s) (r : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ s ∧ (q = 1 → s ∣ r) ∧ ∀ v, s ∣ r*v → q ∣ v := by
  let g := s.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hs
  have h₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left s r)
  have h₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right s r)
  refine ⟨s/g, Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left _ _)) hg,
    Nat.div_le_self _ _, ?_, ?_⟩
  · intro h
    rw [show s/s.gcd r = 1 from h, mul_one] at h₁
    exact h₁ ▸ Nat.gcd_dvd_right s r
  · intro v hd
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    unfold g
    rwa [← mul_assoc _ _ v, h₁, h₂]

theorem same_multiple {x y : ℕ} (hx : p ∣ x) (hy : p ∣ y)
    (hxy : x < y+p) (hyx : y < x+p) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

def Aligned (d U n : ℕ) : Prop :=
  ∃ r s : ℕ, r ≤ 896 ∧ 0 < s ∧ s ≤ 128 ∧
    r*U ≤ s*n + 896*d ∧ s*n ≤ r*U + 896*d

theorem exact_ratio (hr : r ≤ 896) (hs : s ≤ 128)
    (h1 : r*U ≤ s*n + 896*d) (h2 : s*n ≤ r*U + 896*d)
    (hp : 2048*d < p) (hpv : p ∣ v) (hpw : p ∣ w)
    (hv : U ≤ v) (hv' : v ≤ U+d) (hw : n ≤ w+d) (hw' : w ≤ n+d) :
    r*v = s*w := by
  have ha := Nat.mul_le_mul_left r hv
  have hb := Nat.mul_le_mul_left r hv'
  have hc := Nat.mul_le_mul_left s hw
  have hd := Nat.mul_le_mul_left s hw'
  have he := Nat.mul_le_mul_right d hr
  have hf := Nat.mul_le_mul_right d hs
  rw [mul_add] at hb hc hd
  exact same_multiple (dvd_mul_of_dvd_right hpv r) (dvd_mul_of_dvd_right hpw s)
    (by omega) (by omega)

/-- Both right factors give a multiple in the same interval
after adding the left factor to a factor from the shorter row. -/
theorem matching (hn : n = U+m) (hm : d ≤ m) (ha : a ≤ d) (hb : b ≤ d)
    (hp : p.Prime) (hpv : p ∣ v) (hv : U < v) (hv' : v ≤ U+d)
    (hw : p ∣ (n+a).descFactorial a * m.descFactorial b) :
    ∃ w : ℕ, p ∣ w ∧ v < w ∧ n ≤ w+d ∧ w ≤ n+d := by
  rcases hp.dvd_mul.mp hw with h|h
  · obtain ⟨i,_,h1,h2⟩ := in_product hp (by omega) h
    exact ⟨i*p,dvd_mul_left _ _,by omega,by omega,by omega⟩
  · obtain ⟨i,hi,h1,h2⟩ := in_product hp (by omega) h
    have := Nat.mul_pos hi hp.pos
    exact ⟨v+i*p,Nat.dvd_add hpv (dvd_mul_left _ _),by omega,by omega,by omega⟩

theorem integer_case (hr : s ∣ r) (hs : 0 < s) (he : r*v = s*w) (hw : v < w) :
    2*v ≤ w := by
  obtain ⟨t,rfl⟩ := hr
  rw [mul_assoc] at he
  have h := Nat.eq_of_mul_eq_mul_left hs he
  have ht : 2 ≤ t := by
    by_contra! hl
    have := Nat.mul_le_mul_right v (show t ≤ 1 by omega)
    omega
  exact (Nat.mul_le_mul_right v ht).trans_eq h

theorem not_aligned (hn : n = U+m) (hm : d ≤ m) (hU : m ≤ U)
    (ha : a ≤ d) (hb : b ≤ d) (hd : 0 < d)
    (hmin : 2^100000*d ≤ U+d) (hmax : U+d ≤ d^2)
    (hw : (U+d).choose d ∣ (n+a).descFactorial a * m.descFactorial b) :
    ¬Aligned d U n := by
  rintro ⟨r,s,hr,hs,hs',h1,h2⟩
  obtain ⟨q,hq,hq',hone,hqv⟩ := reduced_multiple hs r
  apply no_capture hd hmin hmax hq (hq'.trans hs')
  intro p hp hbig hpc
  obtain ⟨i,_,hi,hi'⟩ := in_choose hp (by omega) hpc
  have hpv : p ∣ i*p := dvd_mul_left _ _
  obtain ⟨w,hpw,hv,hw1,hw2⟩ := matching hn hm ha hb hp hpv (by omega) hi (hpc.trans hw)
  have he := exact_ratio hr hs' h1 h2 hbig hpv hpw (by omega) hi hw1 hw2
  refine ⟨i*p,hi,hi',hpv,hqv _ (by rw [he]; exact dvd_mul_right _ _),?_⟩
  intro h
  have := integer_case (hone h) hs he hv
  omega

theorem aligned_of_near (hn : n = U+m) (ha : a ≤ d)
    (h : Near 128 d (U+d) (n+a) ∨ Near 128 d (U+d) m) : Aligned d U n := by
  rcases h with ⟨r,s,_,hr,hs,hs',h1,h2⟩|⟨r,s,_,hr,hs,hs',h1,h2⟩
  · have h₁ := Nat.mul_le_mul_right d (show r ≤ 768 by omega)
    have h₂ := Nat.mul_le_mul_right d (show s ≤ 128 by omega)
    have h₃ := Nat.mul_le_mul_left s ha
    rw [mul_add,mul_add,mul_assoc] at h1
    rw [mul_add,mul_add] at h2
    exact ⟨r,s,by omega,hs,by omega,by omega,by omega⟩
  · have h₁ := Nat.mul_le_mul_right d (show r ≤ 768 by omega)
    have h₂ := Nat.mul_le_mul_right d (show s ≤ 128 by omega)
    rw [mul_add,mul_assoc] at h1
    rw [mul_add] at h2
    refine ⟨r+s,s,by omega,hs,by omega,?_,?_⟩ <;>
      rw [hn,add_mul,mul_add] <;> omega

/-- A small displacement must be strictly below the square-root scale.
Only the divisibility from cancelling the three overlapping factorials
is needed. -/
theorem below_sqrt (hn : n = U+m) (hm : d ≤ m) (hU : m ≤ U)
    (ha : a ≤ d) (hb : b ≤ d) (hd : 0 < d)
    (hmin : 2^100000*d ≤ U+d)
    (hw : (U+d).choose d ∣ (n+a).descFactorial a * m.descFactorial b) :
    d^2 < U+d := by
  by_contra! hmax
  apply not_aligned hn hm hU ha hb hd hmin hmax hw
  apply aligned_of_near hn ha
  have h8 := scale_down (by decide : 3 ≤ 100000) hmin
  change 8*d ≤ U+d at h8
  have hh := scale_down (by decide : 8192 ≤ 100000) hmin
  have ht : 2^(8192*d) ≤ (U+d).choose d := by
    rw [pow_mul]
    exact lower_choose (by positivity) hh
  have hscale := hmax.trans ((sq d).le.trans
    (Nat.mul_le_mul_right d (show d ≤ 128*d by omega)))
  exact near_either hd h8 le_rfl hscale ht (by omega) (by omega) ha
    (by omega) (by omega) hb hw

end Singmaster.Fractions

#print axioms Singmaster.Fractions.below_sqrt
