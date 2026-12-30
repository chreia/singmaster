module

public import Pascal.Graph.Ambient

/-!
# Degree accounting in one output coordinate

A pair of cost a has base degree at most a and positive degree at most
p a + h. Multiplying two pairs adds the base costs and retains a single
allowance h for the positive coordinate.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n a b h : ℕ} {i : Increment} {K : Type*} [CommRing K]

def Bdd (i : Increment) (d : ℕ) (f : Jet K) : Prop := degreeOf i f ≤ d

namespace Bdd

variable {f g : Jet K}

theorem mono (hf : Bdd i a f) (hle : a ≤ b) : Bdd i b f := le_trans hf hle

theorem const (i : Increment) (r : K) : Bdd i 0 (C r) :=
  (degreeOf_C r i).le

theorem times (hf : Bdd i a f) (hg : Bdd i b g) : Bdd i (a+b) (f*g) :=
  (degreeOf_mul_le i f g).trans (Nat.add_le_add hf hg)

theorem plus (hf : Bdd i a f) (hg : Bdd i a g) : Bdd i a (f+g) :=
  (degreeOf_add_le i f g).trans (max_le hf hg)

theorem minus (hf : Bdd i a f) (hg : Bdd i a g) : Bdd i a (f-g) :=
  (degreeOf_sub_le i f g).trans (max_le hf hg)

theorem neg (hf : Bdd i a f) : Bdd i a (-f) := by
  unfold Bdd
  rw [degreeOf_neg]
  exact hf

theorem power (hf : Bdd i a f) (d : ℕ) : Bdd i (d*a) (f^d) :=
  (degreeOf_pow_le i f d).trans (Nat.mul_le_mul_left _ hf)

theorem sum {I : Type*} {s : Finset I} {F : I → Jet K} (hF : ∀ j ∈ s, Bdd i a (F j)) :
    Bdd i a (∑ j ∈ s, F j) :=
  (degreeOf_sum_le i s F).trans (Finset.sup_le hF)

theorem carry_cost (p : ℕ) (hf : Bdd i a f) (hg : Bdd i a g) :
    Bdd i (p*a) (carry p f g) := by
  unfold carry
  apply Bdd.neg
  apply Bdd.sum
  intro k hk
  have hk' : k ≤ p := (Finset.mem_range.mp (Finset.mem_erase.mp hk).2).le
  have hq := ((hf.power k).times (hg.power (p-k))).times
    (const i ((p.choose k / p : ℕ) : K))
  rw [map_natCast, Nat.add_zero, ← Nat.add_mul, Nat.add_sub_of_le hk'] at hq
  exact hq

end Bdd

def PairBound (i : Increment) (a h : ℕ) (u : W p (Jet K)) : Prop :=
  Bdd i a u.lo ∧ Bdd i (p*a+h) u.hi

namespace PairBound

variable {u v : W p (Jet K)}

theorem mono (hu : PairBound i a h u) (hab : a ≤ b) : PairBound i b h u :=
  ⟨hu.1.mono hab, hu.2.mono (Nat.add_le_add (Nat.mul_le_mul_left p hab) le_rfl)⟩

theorem times (hu : PairBound i a h u) (hv : PairBound i b h v) :
    PairBound i (a+b) h (u*v) := by
  refine ⟨hu.1.times hv.1, ?_⟩
  rw [W.mul_hi]
  exact (((hu.1.power p).times hv.2).mono (by rw [Nat.mul_add]; omega)).plus
    (((hv.1.power p).times hu.2).mono (by rw [Nat.mul_add]; omega))

theorem plus (hu : PairBound i a h u) (hv : PairBound i a h v) :
    PairBound i a h (u+v) := by
  refine ⟨hu.1.plus hv.1, ?_⟩
  rw [W.add_hi]
  exact (hu.2.plus hv.2).plus ((Bdd.carry_cost p hu.1 hv.1).mono (Nat.le_add_right _ _))

theorem adj (hu : PairBound i a h u) : PairBound i a h u.adj :=
  ⟨hu.1, hu.2.neg⟩

theorem neg (hu : PairBound i a h u) : PairBound i a h (-u) := by
  refine ⟨hu.1.neg, ?_⟩
  rw [W.neg_hi]
  exact hu.2.neg.minus ((Bdd.carry_cost p hu.1.neg hu.1).mono (Nat.le_add_right _ _))

variable [Fact p.Prime] [CharP K p]

theorem const (p : ℕ) [Fact p.Prime] [CharP K p] (i : Increment) (h : ℕ) (u : W p K) :
    PairBound i 0 h (W.map C u) :=
  ⟨Bdd.const i _, (Bdd.const i _).mono (Nat.zero_le _)⟩

theorem nat (i : Increment) (h j : ℕ) : PairBound i 0 h (j : W p (Jet K)) := by
  simpa only [map_natCast] using const p i h (j : W p K)

theorem minus_nat (hu : PairBound i a h u) (j : ℕ) :
    PairBound i a h (u - (j : W p (Jet K))) := by
  rw [sub_eq_add_neg]
  exact hu.plus (((nat i h j).mono (Nat.zero_le a)).neg)

theorem prod {I : Type*} {s : Finset I} {f : I → W p (Jet K)}
    (hF : ∀ j ∈ s, PairBound i a h (f j)) : PairBound i (s.card*a) h (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nat (K := K) (p := p) i h 1
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm, Finset.prod_insert hj]
    exact (hF j (Finset.mem_insert_self _ _)).times
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

theorem Q_bound (hu : PairBound i a h u) (m j : ℕ) :
    PairBound i (m*a) h (Q m j u) := by
  unfold Q
  apply PairBound.mono (PairBound.prod (fun k _ => hu.minus_nat k))
  exact Nat.mul_le_mul_right a ((Finset.card_erase_le).trans_eq (Finset.card_range m))

end PairBound

theorem rect_atRows {a b d t : ℕ} {G Y : W p (Jet K)} {H : Poly K}
    (hG : PairBound i d h G) (hY : PairBound i t h Y) (hH : Rect p a b H) :
    Bdd i (a*d+b*t+152*h) (atRows C G Y H) := by
  rw [← support_sum_monomial_coeff H, map_sum]
  apply Bdd.sum
  intro k hk
  rw [atRows, monomial_eval]
  have hx := hH.1 k hk
  have hy := hH.2.1 k hk
  have hz := hH.2.2 k hk
  rw [wt₁_cost] at hx
  rw [wt₂_cost] at hy
  rw [wtPos_cost] at hz
  apply Bdd.mono ((Bdd.const i (H.coeff k)).times ((hG.1.power (k x)).times
    ((hY.1.power (k y)).times ((hG.2.power (k z)).times (hY.2.power (k w))))))
  apply le_trans _ (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right d hx) (Nat.mul_le_mul_right t hy))
    (Nat.mul_le_mul_right h hz))
  exact le_of_eq (by ring)

theorem deficit_bound {G U A B : W p (Jet K)}
    (hG : PairBound i a h G) (hU : PairBound i a h U)
    (hA : PairBound i a h A) (hB : PairBound i a h B) :
    Bdd i (3*a) (deficit G U A B) :=
  (((hB.1.power 2).times hU.1).mono (by omega)).minus
    ((hG.1.times (hA.1.times hB.1)).mono (by omega))

structure LocalBounds (m n : ℕ) (i : Increment) (G U A B : W p (Jet K)) : Prop where
  first : PairBound i (dx i) (pos i) G
  second : PairBound i (dy i) (pos i) U
  left : PairBound i (size m n i) (pos i) A
  right : PairBound i (size m n i) (pos i) B

theorem mul_dx_le (m n : ℕ) (i : Increment) : m * dx i ≤ size m n i := by
  unfold size
  omega

theorem mul_dy_le (m n : ℕ) (i : Increment) : n * dy i ≤ size m n i := by
  unfold size
  omega

theorem dx_le (hm : 0 < m) (n : ℕ) (i : Increment) : dx i ≤ size m n i :=
  (Nat.le_mul_of_pos_left _ hm).trans (mul_dx_le m n i)

theorem dy_le (m : ℕ) (hn : 0 < n) (i : Increment) : dy i ≤ size m n i :=
  (Nat.le_mul_of_pos_left _ hn).trans (mul_dy_le m n i)

variable {G U A B : W p (Jet K)} {e : ℕ}

theorem low_bound (hm : 0 < m) (hn : 0 < n)
    (hb : LocalBounds m n i G U A B) (he : e ≤ 315*p)
    {L : ℕ → Poly K} (hL : ∀ d < p, Rect p (228*p*m+e) e (L d)) :
    Bdd i (1176*width p m n i) (lowLift C G U A B e L) := by
  have hD := deficit_bound (hb.first.mono (dx_le hm n i))
    (hb.second.mono (dy_le m hn i)) hb.left hb.right
  have hsum : Bdd i (546*p*size m n i + e*(size m n i+size m n i) + 152*pos i)
      (∑ d ∈ Finset.range p, atRows C G (A*B.adj) (L d) * deficit G U A B^d) := by
    apply Bdd.sum
    intro d hd
    have hdp := Finset.mem_range.mp hd
    apply ((rect_atRows hb.first (hb.left.times hb.right.adj) (hL d hdp)).times
      (hD.power d)).mono
    have h1 := Nat.mul_le_mul_left (228*p) (mul_dx_le m n i)
    have h2 := Nat.mul_le_mul he (dx_le hm n i)
    have h4 := Nat.mul_le_mul_right (3*size m n i) hdp.le
    apply le_trans _ (le_of_eq (show
      228*p*size m n i + 315*p*size m n i + e*(size m n i+size m n i) +
        152*pos i + p*(3*size m n i) = 546*p*size m n i + e*(size m n i+size m n i) + 152*pos i by ring))
    rw [Nat.add_mul, Nat.mul_assoc (228*p) m]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) le_rfl)
      le_rfl) h4
  apply ((hb.right.1.power (630*p-2*e)).times hsum).mono
  have h5 := congrArg (· * size m n i) (Nat.sub_add_cancel (show 2*e ≤ 630*p by omega))
  rw [Nat.add_mul, Nat.mul_assoc 630 p, Nat.mul_assoc 2 e] at h5
  unfold width
  rw [Nat.mul_assoc 546 p, Nat.mul_add e]
  omega

theorem high_bound (hb : LocalBounds m n i G U A B)
    {q : Poly K} (hq : Rect p (228*p*m) (228*p*n) q) :
    Bdd i (1176*width p m n i) (highLift C G U A B q) := by
  apply (((hb.right.1.power (392*p)).times (hb.left.1.power (238*p))).times
    (rect_atRows hb.first hb.second hq)).mono
  have h₁ := Nat.mul_le_mul_left (228*p) (mul_dx_le m n i)
  have h₂ := Nat.mul_le_mul_left (228*p) (mul_dy_le m n i)
  unfold width
  rw [Nat.mul_assoc (228*p) m, Nat.mul_assoc (228*p) n,
    Nat.mul_assoc 392 p, Nat.mul_assoc 238 p]
  simp only [Nat.mul_assoc 228 p] at h₁ h₂ ⊢
  omega

end Singmaster.Graph

