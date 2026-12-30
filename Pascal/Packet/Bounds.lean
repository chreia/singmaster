module

public import Pascal.Packet.Coordinates

/-!
# Polynomial bounds for translation

Left translation preserves the ordinary slot filtration. It acts by
the identity on each graded piece for the auxiliary order filtration.
-/

@[expose] public section

namespace Singmaster.Packet

open Coord Singmaster.Graph MvPolynomial
open Singmaster.Contact (carry)

variable {K : Type*} [CommRing K] {p : ℕ} {θ : Coord → ℕ}
  {a b d : ℕ} {F G H J : Poly K}

def Bound (θ : Coord → ℕ) (d : ℕ) (F : Poly K) : Prop :=
  ∀ i ∈ F.support, weight θ i ≤ d

def Strict (θ : Coord → ℕ) (d : ℕ) (F : Poly K) : Prop :=
  ∀ i ∈ F.support, weight θ i < d

namespace Bound

theorem const (θ : Coord → ℕ) (r : K) : Bound θ 0 (C r) := by
  intro i hi
  have he : i = 0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := r) hi)
  simp [he]

theorem var (θ : Coord → ℕ) (s : Coord) : Bound θ (θ s) (X s : Poly K) := by
  intro i hi
  have he : i = Finsupp.single s 1 :=
    Finset.mem_singleton.mp (support_monomial_subset (s := Finsupp.single s 1) (a := (1 : K)) hi)
  simp [he]

theorem weaken (h : Bound θ a F) (hle : a ≤ b) : Bound θ b F :=
  fun i hi => (h i hi).trans hle

theorem strict (h : Bound θ a F) (hlt : a < b) : Strict θ b F :=
  fun i hi => lt_of_le_of_lt (h i hi) hlt

theorem plus (hf : Bound θ a F) (hg : Bound θ a G) : Bound θ a (F+G) := by
  classical
  intro i hi
  exact (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)

theorem neg (hf : Bound θ a F) : Bound θ a (-F) := by
  intro i hi
  exact hf i (by rwa [support_neg] at hi)

theorem sum {I : Type*} {s : Finset I} {g : I → Poly K}
    (h : ∀ i ∈ s, Bound θ a (g i)) : Bound θ a (∑ i ∈ s, g i) := by
  classical
  intro j hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp (support_sum hj)
  exact h i hi j hij

theorem times (hf : Bound θ a F) (hg : Bound θ b G) : Bound θ (a+b) (F*G) := by
  classical
  intro i hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
  rw [weight_add]
  exact Nat.add_le_add (hf j hj) (hg k hk)

theorem power (hf : Bound θ a F) (r : ℕ) : Bound θ (a*r) (F^r) := by
  induction r with
  | zero => simpa using const θ (1 : K)
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.times hf

theorem carry_le (hf : Bound θ a F) (hg : Bound θ a G) (p : ℕ) :
    Bound θ (a*p) (carry p F G) := by
  unfold carry
  apply Bound.neg
  apply Bound.sum
  intro i hi
  have hip := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have h := ((hf.power i).times (hg.power (p-i))).times (const θ ((p.choose i / p : ℕ) : K))
  simpa only [Nat.add_zero, ← Nat.mul_add, Nat.add_sub_of_le hip, map_natCast] using h

theorem mono {u : Coord → Poly K} (h : ∀ s, Bound θ (θ s) (u s))
    (i : Exp) (r : K) :
    Bound θ (weight θ i) (eval₂Hom C u (monomial i r)) := by
  rw [monomial_eval]
  have hh := (const θ r).times (((h x).power (i x)).times
    (((h y).power (i y)).times (((h z).power (i z)).times
      (((h Coord.u).power (i Coord.u)).times (((h v).power (i v)).times ((h w).power (i w)))))))
  rwa [Nat.zero_add] at hh

end Bound

namespace Strict

theorem zero (θ : Coord → ℕ) (a : ℕ) : Strict θ a (0 : Poly K) := by
  intro i hi
  simp at hi

theorem le (hf : Strict θ a F) : Bound θ a F := fun i hi => (hf i hi).le

theorem plus (hf : Strict θ a F) (hg : Strict θ a G) : Strict θ a (F+G) := by
  classical
  intro i hi
  exact (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)

theorem times (hf : Strict θ a F) (hg : Bound θ b G) : Strict θ (a+b) (F*G) := by
  classical
  intro i hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
  rw [weight_add]
  exact Nat.add_lt_add_of_lt_of_le (hf j hj) (hg k hk)

theorem carry_lt (hf : Strict θ a F) (hg : Bound θ a G) (p : ℕ) :
    Strict θ (a*p) (carry p F G) := by
  classical
  intro j hj
  rw [carry, support_neg] at hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp (support_sum hj)
  have hip := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have hi0 := (Finset.mem_erase.mp hi).1
  have hp : Strict θ (a*i) (F^i) := by
    cases i with
    | zero => contradiction
    | succ i =>
      rw [pow_succ', Nat.mul_succ, Nat.add_comm]
      exact hf.times (hf.le.power i)
  have h := (hp.times (hg.power (p-i))).times (Bound.const θ ((p.choose i / p : ℕ) : K))
  simp only [Nat.add_zero, ← Nat.mul_add, Nat.add_sub_of_le hip, map_natCast] at h
  exact h j hij

end Strict

structure Leading (θ : Coord → ℕ) (a : ℕ) (F G : Poly K) : Prop where
  le : Bound θ a G
  error : Strict θ a (F-G)

namespace Leading

theorem same (hf : Bound θ a F) : Leading θ a F F :=
  ⟨hf, by rw [sub_self]; exact Strict.zero _ _⟩

theorem bound (h : Leading θ a F G) : Bound θ a F := by
  simpa only [sub_add_cancel] using h.error.le.plus h.le

theorem times (hf : Leading θ a F G) (hh : Leading θ b H J) :
    Leading θ (a+b) (F*H) (G*J) := by
  refine ⟨hf.le.times hh.le, ?_⟩
  have h₁ := hf.error.times hh.bound
  have h₂ := hh.error.times hf.le
  rw [Nat.add_comm] at h₂
  rw [show F*H - G*J = (F-G)*H + (H-J)*G by ring]
  exact h₁.plus h₂

theorem power (hf : Leading θ a F G) (r : ℕ) : Leading θ (a*r) (F^r) (G^r) := by
  induction r with
  | zero => simpa using same (Bound.const θ (1 : K))
  | succ r ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ih.times hf

theorem mono {t : Coord → Poly K} (h : ∀ s, Leading θ (θ s) (t s) (X s))
    (i : Exp) (r : K) :
    Leading θ (weight θ i) (eval₂Hom C t (monomial i r)) (monomial i r) := by
  have he : (eval₂Hom C X : Poly K →+* Poly K) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro s; simp
  have hr : eval₂Hom C X (monomial i r) = monomial i r := DFunLike.congr_fun he _
  conv_rhs => rw [← hr, monomial_eval]
  rw [monomial_eval]
  have hh := (same (Bound.const θ r)).times (((h x).power (i x)).times
    (((h y).power (i y)).times (((h z).power (i z)).times
      (((h u).power (i u)).times (((h v).power (i v)).times ((h w).power (i w)))))))
  rwa [Nat.zero_add] at hh

end Leading

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
private theorem plus_const (a : W p K) {s t : Coord} (hs : θ s = d) (ht : θ t = d*p)
    (hd : 0 < d) :
    Leading θ d (C a.lo + X s) (X s) ∧
      Leading θ (d*p) (C a.hi + X t + carry p (C a.lo) (X s)) (X t) := by
  have bs := Bound.var (K := K) θ s
  have bt := Bound.var (K := K) θ t
  rw [hs] at bs
  rw [ht] at bt
  have ba := (Bound.const θ a.lo).strict hd
  have ba' := (Bound.const θ a.hi).strict (Nat.mul_pos hd (Fact.out : p.Prime).pos)
  refine ⟨⟨bs, by rw [add_sub_cancel_right]; exact ba⟩, bt, ?_⟩
  rw [add_right_comm, add_sub_cancel_right]
  exact ba'.plus (ba.carry_lt bs p)

omit [Fact p.Prime] [CharP K p] in
private theorem cross_term (a : W p K) {s t : Coord} (hs : θ s = 1) (ht : θ t = p) :
    Bound θ 1 (C a.lo * X s) ∧
      Bound θ p ((C a.lo)^p * X t + (X s)^p * C a.hi) := by
  have bs := Bound.var (K := K) θ s
  have bt := Bound.var (K := K) θ t
  rw [hs] at bs
  rw [ht] at bt
  constructor
  · simpa using (Bound.const θ a.lo).times bs
  · apply Bound.plus
    · simpa only [Nat.zero_mul, Nat.zero_add] using ((Bound.const θ a.lo).power p).times bt
    · simpa only [Nat.one_mul, Nat.add_zero] using (bs.power p).times (Bound.const θ a.hi)

/-- Ordinary slot bounds on the left translate. -/
theorem left_total (g : Upper p K) (s : Coord) : Bound (total p) (total p s) (left g s) := by
  have hx := plus_const (d := 1) (θ := total p) (s := x) (t := u) g.x rfl (Nat.one_mul p).symm
    (Nat.zero_lt_one)
  have hy := plus_const (d := 1) (θ := total p) (s := y) (t := v) g.y rfl (Nat.one_mul p).symm
    (Nat.zero_lt_one)
  have hz := plus_const (d := 1) (θ := total p) (s := z) (t := w) g.z rfl (Nat.one_mul p).symm
    (Nat.zero_lt_one)
  have hm := cross_term (θ := total p) (s := y) (t := v) g.x rfl rfl
  simp only [Nat.one_mul] at hx hy hz
  cases s with
  | x => exact hx.1.bound
  | y => exact hy.1.bound
  | z => exact hz.1.bound.plus hm.1
  | u => exact hx.2.bound
  | v => exact hy.2.bound
  | w =>
    have h := hz.1.bound.carry_le hm.1 p
    change Bound _ (1*p) _ at h
    rw [Nat.one_mul] at h
    exact (hz.2.bound.plus hm.2).plus h

/-- In the order filtration, translation leaves the leading monomial intact. -/
theorem left_leading (g : Upper p K) (s : Coord) :
    Leading (order p) (order p s) (left g s) (X s) := by
  have hx := plus_const (d := 1) (θ := order p) (s := x) (t := u) g.x rfl
    (Nat.one_mul p).symm Nat.zero_lt_one
  have hy := plus_const (d := 1) (θ := order p) (s := y) (t := v) g.y rfl
    (Nat.one_mul p).symm Nat.zero_lt_one
  have hz := plus_const (d := 2) (θ := order p) (s := z) (t := w) g.z rfl rfl (by decide)
  have hm := cross_term (θ := order p) (s := y) (t := v) g.x rfl rfl
  simp only [Nat.one_mul] at hx hy
  cases s with
  | x => exact hx.1
  | y => exact hy.1
  | u => exact hx.2
  | v => exact hy.2
  | z =>
    refine ⟨hz.1.le, ?_⟩
    have h := hz.1.error.plus (hm.1.strict (show 1 < 2 by decide))
    rw [sub_add_eq_add_sub] at h
    exact h
  | w =>
    refine ⟨hz.2.le, ?_⟩
    have hlt := hm.1.strict (show 1 < 2 by decide)
    have ht := hlt.carry_lt hz.1.bound p
    rw [carry_comm (Fact.out : p.Prime)] at ht
    have hp := (Fact.out : p.Prime).pos
    have h := (hz.2.error.plus (hm.2.strict (show p < 2*p by omega))).plus ht
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at h
    exact h

theorem pull_total (g : Upper p K) (i : Exp) (r : K) :
    Bound (total p) (weight (total p) i) (pull g (monomial i r)) :=
  Bound.mono (left_total g) i r

theorem pull_bound (g : Upper p K) (hf : Bound (total p) d F) :
    Bound (total p) d (pull g F) := by
  rw [← support_sum_monomial_coeff F, map_sum]
  exact Bound.sum fun i hi => (pull_total g i _).weaken (hf i hi)

theorem pull_order (g : Upper p K) (i : Exp) (r : K) :
    Leading (order p) (weight (order p) i) (pull g (monomial i r)) (monomial i r) :=
  Leading.mono (left_leading g) i r

theorem pull_top (g : Upper p K) (i j : Exp) (hij : weight (order p) i ≤ weight (order p) j) :
    (pull g (monomial i 1)).coeff j = if i = j then 1 else 0 := by
  have h : (pull g (monomial i 1) - monomial i 1).coeff j = 0 := by
    by_contra hn
    exact (pull_order g i 1).error j (mem_support_iff.mpr hn) |>.not_ge hij
  simpa only [coeff_sub, sub_eq_zero, coeff_monomial] using h

end Singmaster.Packet

