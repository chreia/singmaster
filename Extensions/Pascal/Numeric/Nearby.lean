module

public import Pascal.Counts
public import Pascal.Numeric.CarryIdentity

/-!
# Three-point spacing for equal binomial coefficients

Compare two displacements from the middle point. The exact ratios of
descending products give strict inequalities in opposite directions.
After raising both sides to the same total degree, distinct monomials
have ratio at least two since the row is at least twice its lower index.
An integer form of Bernoulli's inequality excludes that ratio when the
outer points are too close.
-/

@[expose] public section

namespace Singmaster.Numeric.Nearby

open Nat

variable {n m t N M a b c d s r x y u : ℕ}

/-- Clear the factorials of two equal binomial coefficients. -/
theorem exact_ratio (h : Left t n m) (h' : Left t N M)
    (hn : n+a=N) (hm : M+b=m) :
    (N-M).descFactorial (a+b) = N.descFactorial a * m.descFactorial b := by
  have hm' := h.1.2.1
  have hN := h'.1.2.1
  have ht' : 0 < t := by rw [← h.1.2.2]; exact Nat.choose_pos hm'.le
  have e : n.factorial * N.descFactorial a = N.factorial := by
    rw [show n = N-a by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  have e' : M.factorial * m.descFactorial b = m.factorial := by
    rw [show M = m-b by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  have f : (n-m).factorial * (N-M).descFactorial (a+b) = (N-M).factorial := by
    rw [show n-m = (N-M)-(a+b) by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < t * M.factorial * (n-m).factorial from
      Nat.mul_pos (Nat.mul_pos ht' (Nat.factorial_pos _)) (Nat.factorial_pos _))
  calc
    _ = t * M.factorial * (N-M).factorial := by rw [mul_assoc, f]
    _ = N.factorial := by rw [← h'.1.2.2, Nat.choose_mul_factorial_mul_factorial hN.le]
    _ = n.factorial * N.descFactorial a := e.symm
    _ = t * m.factorial * (n-m).factorial * N.descFactorial a := by
      rw [← h.1.2.2, Nat.choose_mul_factorial_mul_factorial hm'.le]
    _ = _ := by rw [← e']; ring

private theorem upper_shift (hu : u ≤ n) (a : ℕ) :
    u^a*(n+a).descFactorial a ≤ n^a*(u+a).descFactorial a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hi : u * (n + a + 1) ≤ n * (u + a + 1) := by nlinarith
    rw [pow_succ, pow_succ, ← Nat.add_assoc n a 1, ← Nat.add_assoc u a 1,
      Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    convert Nat.mul_le_mul ih hi using 1 <;> ring

private theorem lower_shift (hu : u ≤ n) (a : ℕ) :
    n^a*u.descFactorial a ≤ u^a*n.descFactorial a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hi : n * (u-a) ≤ u * (n-a) := by
      by_cases h : u ≤ a
      · simp [Nat.sub_eq_zero_of_le h]
      · have he : u-a+a = u := by omega
        have he' : n-a+a = n := by omega
        nlinarith [congrArg (fun z => n*z) he, congrArg (fun z => u*z) he']
    rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
    convert Nat.mul_le_mul ih hi using 1 <;> ring

private theorem shift_lt (hb : 0 < b) (hx : x + b ≤ y) : x^b < y.descFactorial b :=
  (Nat.pow_lt_pow_left (show x < y+1-b by omega) hb.ne').trans_le (Nat.pow_sub_le_descFactorial _ _)

theorem upper_strict (hm : 0 < m) (hu : u ≤ n) (hn : 0 < n)
    (hb : 0 < b)
    (h : (u+a+b).descFactorial (a+b) = (n+a).descFactorial a * m.descFactorial b) :
    u^(a+b) < n^a*m^b := by
  have hv : u^b*m.descFactorial b < m^b*(u+a+b).descFactorial b := by
    rw [mul_comm (u^b)]
    exact (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow m b)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (shift_lt hb (by omega)) (Nat.pow_pos hm))
  have hp : 0 < n^a*(u+a).descFactorial a :=
    Nat.mul_pos (Nat.pow_pos hn) (Nat.descFactorial_pos.mpr (by omega))
  have e := Nat.mul_lt_mul_of_le_of_lt (upper_shift hu a) hv hp
  apply Nat.lt_of_mul_lt_mul_right (a := (u+a+b).descFactorial (a+b))
  have h' : (u+a).descFactorial a * (u+a+b).descFactorial b =
      (u+a+b).descFactorial (a+b) := by
    simpa using Nat.descFactorial_mul_descFactorial (n := u+a+b) (k := b) (m := a+b) (by omega)
  calc
    _ = (u^a*(n+a).descFactorial a)*(u^b*m.descFactorial b) := by
      rw [h, pow_add]; ring
    _ < _ := e
    _ = _ := by rw [← h']; ring

theorem lower_strict (hu : u ≤ n) (hx : 0 < u)
    (hb : 0 < b) (ha : a ≤ n)
    (h : u.descFactorial (a+b) = n.descFactorial a * (m+b).descFactorial b) :
    n^a*m^b < u^(a+b) := by
  have hv : m^b*(u-a).descFactorial b < u^b*(m+b).descFactorial b := by
    rw [mul_comm (m^b)]
    exact (Nat.mul_le_mul_right _
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le u a) b))).trans_lt
      (Nat.mul_lt_mul_of_pos_left (shift_lt hb le_rfl) (Nat.pow_pos hx))
  have hp : 0 < u^a*n.descFactorial a :=
    Nat.mul_pos (Nat.pow_pos hx) (Nat.descFactorial_pos.mpr ha)
  have e := Nat.mul_lt_mul_of_le_of_lt (lower_shift hu a) hv hp
  apply Nat.lt_of_mul_lt_mul_right (a := u.descFactorial (a+b))
  have h' : (u-a).descFactorial b * u.descFactorial a = u.descFactorial (a+b) := by
    simpa using Nat.descFactorial_mul_descFactorial (n := u) (k := a) (m := a+b) (by omega)
  calc
    _ = (n^a*u.descFactorial a)*(m^b*(u-a).descFactorial b) := by rw [← h']; ring
    _ < _ := e
    _ = _ := by rw [h, pow_add]; ring

private theorem proximity (hy : m ≤ y) (hr : r ≤ m)
    (hx : x + r ≥ y + b) :
    (m-r)^b * y^b ≤ m^b * x.descFactorial b := by
  rw [← mul_pow]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  have e : m-r+r=m := by omega
  have e' : y-r+r=y := by omega
  have e'' : (m-r)*y ≤ m*(y-r) := by
    nlinarith [congrArg (fun z => z*y) e, congrArg (fun z => m*z) e']
  exact e''.trans (Nat.mul_le_mul_left m (by omega))

private theorem proximity' (hy : m ≤ y) (hr : r ≤ m) (hx : x ≤ y + r) :
    (m-r)^b * x.descFactorial b ≤ m^b * y^b := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
  rw [← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  have e : m-r+r=m := by omega
  nlinarith [congrArg (fun z => z*y) e]

/-- Control both ratios by moving each factor through at most the radius. -/
private theorem pair_bound (hu : m ≤ u) (hn : m ≤ n) (hr : r ≤ m)
    (hf : u+a+b ≤ x+r) (hg : x ≤ u+r)
    {Y Z : ℕ} (hy : n+a ≤ Y+r) (hy' : Y ≤ n+r) (hz : m+b ≤ Z+r) (hz' : Z ≤ m+r)
    (h : x.descFactorial (a+b) = Y.descFactorial a * Z.descFactorial b) :
    (m-r)^(2*(a+b))*(n^a*m^b) ≤ m^(2*(a+b))*u^(a+b) ∧
    (m-r)^(2*(a+b))*u^(a+b) ≤ m^(2*(a+b))*(n^a*m^b) := by
  have h₁ : (m-r)^(a+b)*(n^a*m^b) ≤ m^(a+b)*x.descFactorial (a+b) := by
    rw [h, pow_add, pow_add]
    convert Nat.mul_le_mul (proximity (b := a) hn hr hy)
        (proximity (b := b) le_rfl hr hz) using 1 <;> ring
  have h₂ : (m-r)^(a+b)*x.descFactorial (a+b) ≤ m^(a+b)*(n^a*m^b) := by
    rw [h, pow_add, pow_add]
    convert Nat.mul_le_mul (proximity' (b := a) hn hr hy')
        (proximity' (b := b) le_rfl hr hz') using 1 <;> ring
  have h₃ := proximity (b := a+b) hu hr (show x+r ≥ u+(a+b) by omega)
  have h₄ := proximity' (b := a+b) hu hr hg
  rw [two_mul, pow_add, pow_add]
  constructor
  · exact (show _ ≤ _ from by
      calc
        _ = (m-r)^(a+b) * ((m-r)^(a+b)*(n^a*m^b)) := by ring
        _ ≤ (m-r)^(a+b) * (m^(a+b)*x.descFactorial (a+b)) := Nat.mul_le_mul_left _ h₁
        _ = m^(a+b)*((m-r)^(a+b)*x.descFactorial (a+b)) := by ring
        _ ≤ m^(a+b)*(m^(a+b)*u^(a+b)) := Nat.mul_le_mul_left _ h₄
        _ = _ := by ring)
  · calc
      _ = (m-r)^(a+b)*((m-r)^(a+b)*u^(a+b)) := by ring
      _ ≤ (m-r)^(a+b)*(m^(a+b)*x.descFactorial (a+b)) := Nat.mul_le_mul_left _ h₃
      _ = m^(a+b)*((m-r)^(a+b)*x.descFactorial (a+b)) := by ring
      _ ≤ m^(a+b)*(m^(a+b)*(n^a*m^b)) := Nat.mul_le_mul_left _ h₂
      _ = _ := by ring

/-- Monomials of the same total degree separate by a factor of at least two. -/
private theorem spread (hm : 2*m ≤ n) {i j k l : ℕ} (hs : i+j=k+l)
    (hlt : n^i*m^j < n^k*m^l) : 2*(n^i*m^j) ≤ n^k*m^l := by
  by_cases hi : k ≤ i
  · exfalso
    apply hlt.not_ge
    calc
      _ = n^k*m^l*m^(0:ℕ) := by simp
      _ = n^k*m^j*m^(i-k) := by
        rw [show l = j+(i-k) by omega, pow_add]; ring
      _ ≤ n^k*m^j*n^(i-k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = n^i*m^j := by
        rw [mul_right_comm, ← pow_add, show k+(i-k) = i by omega]
  · have h : 2*m^(k-i) ≤ n^(k-i) := by
      calc
        _ ≤ 2^(k-i)*m^(k-i) := Nat.mul_le_mul_right _
            (Nat.le_self_pow (by omega) _)
        _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hm _
    calc
      _ = n^i*m^l*(2*m^(k-i)) := by rw [show j = l+(k-i) by omega, pow_add]; ring
      _ ≤ n^i*m^l*n^(k-i) := Nat.mul_le_mul_left _ h
      _ = _ := by
        rw [mul_right_comm, ← pow_add, show i+(k-i) = k by omega]

private theorem half (hr : r ≤ m) (hk : 2*s*r < m) :
    m^s < 2*(m-r)^s := by
  have h (k : ℕ) : m^k*m ≤ (m-r)^k*m + k*r*m^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have fx : m-r+r = m := by omega
      have hh := congrArg (fun z => (m-r)^k*m*z) fx
      have ht := Nat.mul_le_mul_right (m*r) (Nat.pow_le_pow_left (Nat.sub_le m r) k)
      rw [pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_right m ih]
  have h' := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (by omega : 0<m) (n := s))
  apply Nat.lt_of_mul_lt_mul_right (a := m)
  nlinarith [h s]

private theorem obstruction (hm : 2*m ≤ n) (hr : r ≤ m)
    (hgap : 8*r^3 < m) (hs : a+b ≤ r) (hs' : c+d ≤ r)
    (hb : 0 < b) (hd : 0 < d)
    (h₁ : u^(a+b) < n^a*m^b) (h₂ : n^c*m^d < u^(c+d))
    (h₃ : (m-r)^(2*(a+b))*(n^a*m^b) ≤ m^(2*(a+b))*u^(a+b))
    (h₄ : (m-r)^(2*(c+d))*u^(c+d) ≤ m^(2*(c+d))*(n^c*m^d)) :
    False := by
  let A := (n^a*m^b)^(c+d)
  let B := (n^c*m^d)^(a+b)
  let q := (a+b)*(c+d)
  have hA : u^q < A := by
    unfold q A; rw [pow_mul]; exact Nat.pow_lt_pow_left h₁ (by omega)
  have hB : B < u^q := by
    unfold q B; rw [mul_comm (a+b), pow_mul]; exact Nat.pow_lt_pow_left h₂ (by omega)
  have hw : 2*B ≤ A := by
    have hj := hB.trans hA
    unfold A B at *
    simp only [mul_pow, ← pow_mul] at hj ⊢
    exact spread hm (by ring) hj
  have hU : (m-r)^(2*q)*A ≤ m^(2*q)*u^q := by
    have f := Nat.pow_le_pow_left h₃ (c+d)
    rw [mul_pow, mul_pow _ (u^(a+b)), ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc 2] at f
    exact f
  have hV : (m-r)^(2*q)*u^q ≤ m^(2*q)*B := by
    have f := Nat.pow_le_pow_left h₄ (a+b)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc 2, mul_comm (c+d)] at f
    exact f
  have eq : (m-r)^(4*q)*A ≤ m^(4*q)*B := by
    rw [show 4*q = 2*q+2*q by ring, pow_add, pow_add]
    calc
      _ = (m-r)^(2*q)*((m-r)^(2*q)*A) := by ring
      _ ≤ (m-r)^(2*q)*(m^(2*q)*u^q) := Nat.mul_le_mul_left _ hU
      _ = m^(2*q)*((m-r)^(2*q)*u^q) := by ring
      _ ≤ m^(2*q)*(m^(2*q)*B) := Nat.mul_le_mul_left _ hV
      _ = _ := by ring
  have hk : 2*(4*q)*r < m := by
    have hqr : q ≤ r*r := Nat.mul_le_mul hs hs'
    nlinarith [Nat.mul_le_mul_right r hqr]
  have hbp : 0 < B := by
    have : 0 < m := by omega
    have : 0 < n := by omega
    unfold B; positivity
  exact eq.not_gt <| calc
    _ < 2*(m-r)^(4*q)*B := Nat.mul_lt_mul_of_pos_right (half hr hk) hbp
    _ = (m-r)^(4*q)*(2*B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

/-- The outer points of any triple must span a large enough interval. -/
theorem no_three {l L : ℕ} (hA : Left t N M) (hB : Left t n m) (hC : Left t l L)
    (h₁ : M < m) (h₂ : m < L) (h₃ : n ≤ N) (h₄ : l ≤ n)
    (hgap : 8*(N-l+(L-M))^3 < M) : False := by
  let a := N-n
  let b := m-M
  let c := n-l
  let d := L-m
  let r := N-l+(L-M)
  let u := n-m
  have he := hB.2
  have hm := hB.1.1
  have h₅ : n+a=N := by unfold a; omega
  have h₆ : M+b=m := by unfold b; omega
  have h₇ : l+c=n := by unfold c; omega
  have h₈ : m+d=L := by unfold d; omega
  have hu : m ≤ u := by unfold u; omega
  have hv : u+a+b=N-M := by unfold u; omega
  have hr : r ≤ m := by
    have hq : r ≤ r^3 := Nat.le_self_pow (by decide) _
    change 8*r^3 < M at hgap
    omega
  have hs : a+b ≤ r := by unfold r; omega
  have hs' : c+d ≤ r := by unfold r; omega
  have f := exact_ratio hB hA h₅ h₆
  rw [← hv, ← h₅] at f
  have g := exact_ratio hC hB h₇ h₈
  rw [← h₈] at g
  have e := upper_strict hm (Nat.sub_le n m) (by omega) (by omega : 0 < b) f
  have e' := lower_strict (Nat.sub_le n m) (by omega) (by omega : 0 < d)
    (by omega : c ≤ n) g
  have df := (pair_bound hu (show m ≤ n by omega) hr (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) f).1
  have dg := (pair_bound hu (show m ≤ n by omega) hr (by unfold u; omega) (by unfold u; omega)
    (by omega) (by omega) (by omega) (by omega) g).2
  exact obstruction he hr (hgap.trans h₁) hs hs' (by omega) (by omega) e e' df dg

open Finset

variable {s₀ : Finset (ℕ × ℕ)} {C X : ℕ}

def PairGap (t C X : ℕ) : Prop :=
  ∀ {n m N M : ℕ}, Left t N M → Left t n m →
    X ≤ M → M < m → N ≤ M^C → n ≤ m^C → 8*(N-n+(m-M))^3 < M

/-- Selecting the two extreme lower indices excludes any distinct third point. -/
theorem count_two (h : PairGap t C X)
    (hs : ∀ {n m : ℕ}, (n,m) ∈ s₀ → Left t n m ∧ X ≤ m ∧ n ≤ m^C) :
    s₀.card ≤ 2 := by
  classical
  rcases s₀.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨⟨N,M⟩,hA,hmin⟩ := exists_min_image s₀ Prod.snd he
  obtain ⟨⟨l,L⟩,hC,hmax⟩ := exists_max_image s₀ Prod.snd he
  obtain ⟨ha,hx,hy⟩ := hs hA
  obtain ⟨hc,_,hz⟩ := hs hC
  apply le_trans _ (Finset.card_le_two (a := (N,M)) (b := (l,L)))
  apply Finset.card_le_card
  rintro ⟨n,m⟩ hm
  obtain ⟨hb,_,_⟩ := hs hm
  have hmm : M ≤ m := hmin _ hm
  have hmL : m ≤ L := hmax _ hm
  simp only [mem_insert,mem_singleton]
  rcases hmm.eq_or_lt with rfl | h₁
  · exact Or.inl (Prod.ext (hb.unique_row ha) rfl)
  rcases hmL.eq_or_lt with rfl | h₂
  · exact Or.inr (Prod.ext (hb.unique_row hc) rfl)
  exact (no_three ha hb hc h₁ h₂ (Carry.row_le ha hb h₁) (Carry.row_le hb hc h₂)
    (h ha hc hx (h₁.trans h₂) hy hz)).elim

/-- Charge the remaining lower indices once each. -/
theorem interior (h : PairGap t C X) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^C).card ≤ X + 2 := by
  let s := (leftPairs t).filter fun p => X ≤ p.2 ∧ p.1 ≤ p.2^C
  let r := (leftPairs t).filter fun p => p.2 < X
  have htwo : s.card ≤ 2 := count_two h (by simp [s])
  have hcov : ((leftPairs t).filter fun p => p.1 ≤ p.2^C) ⊆ r ∪ s := by
    intro p hp
    simp only [s,r,mem_union,mem_filter] at hp ⊢
    rcases hp with ⟨hp,hq⟩
    exact (lt_or_ge p.2 X).imp (fun hl => ⟨hp,hl⟩) (fun hg => ⟨hp,hg,hq⟩)
  exact (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small_card_le t X) htwo))

end Singmaster.Numeric.Nearby
