module

public import Pascal.Collapse.Vectors
public import Pascal.Contact.Degree

/-!
# Support bounds for the two families of columns

The base weights bound both first coordinates. To count either upper
coordinate separately, set both base weights to zero and allow one
unit of additional weight in each upper slot.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Products Singmaster.Graph Slot MvPolynomial

variable {K : Type*} [CommRing K] {p M A B c l h : ℕ}

structure RowCap (θ : Point ℕ) (q d : ℕ) (U : W p (Poly K)) : Prop where
  lo : Cap θ d U.lo
  hi : Cap θ (d*p+q) U.hi

namespace RowCap

variable {θ : Point ℕ} {q d e : ℕ} {U V : W p (Poly K)}

private theorem carry_cap {f g : Poly K} (hf : Cap θ d f) (hg : Cap θ d g) :
    Cap θ (d*p+q) (carry p f g) := by
  unfold carry
  apply Cap.neg
  apply Cap.sum
  intro i hi
  have hip := (Finset.mem_range.mp (Finset.mem_erase.mp hi).2).le
  have hn := Cap.const θ ((p.choose i / p : ℕ) : K)
  rw [map_natCast] at hn
  apply (((hf.power i).times (hg.power (p-i))).times hn).mono
  rw [Nat.add_zero, ← Nat.mul_add, Nat.add_sub_of_le hip]
  exact Nat.le_add_right _ _

theorem add (hu : RowCap θ q d U) (hv : RowCap θ q d V) : RowCap θ q d (U+V) :=
  ⟨hu.lo.plus hv.lo, (hu.hi.plus hv.hi).plus (carry_cap hu.lo hv.lo)⟩

theorem neg (hu : RowCap θ q d U) : RowCap θ q d (-U) :=
  ⟨hu.lo.neg, hu.hi.neg.minus (carry_cap hu.lo.neg hu.lo)⟩

theorem mul (hu : RowCap θ q d U) (hv : RowCap θ q e V) : RowCap θ q (d+e) (U*V) := by
  refine ⟨hu.lo.times hv.lo, ?_⟩
  rw [W.mul_hi]
  apply Cap.plus
  · exact ((hu.lo.power p).times hv.hi).mono (by rw [Nat.add_mul, Nat.add_assoc])
  · exact ((hv.lo.power p).times hu.hi).mono (by rw [Nat.add_mul]; omega)

theorem delta (hu : RowCap θ q d U) (hv : RowCap θ q d V) :
    Cap θ (2*d*p+q) (det U V) := by
  have hw : d*p+(d*p+q) = 2*d*p+q := by ring
  exact (((hu.lo.power p).times hv.hi).mono hw.le).minus
    (((hv.lo.power p).times hu.hi).mono hw.le)

variable [Fact p.Prime] [CharP K p]

theorem sub (hu : RowCap θ q d U) (hv : RowCap θ q d V) : RowCap θ q d (U-V) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem nat (θ : Point ℕ) (q d p j : ℕ) [Fact p.Prime] [CharP K p] :
    RowCap θ q d (j : W p (Poly K)) := by
  rw [← map_natCast (W.map (p := p) (C : K →+* Poly K)) j]
  exact ⟨(Cap.const θ _).mono (by omega), (Cap.const θ _).mono (by omega)⟩

theorem falling (hu : RowCap θ q d U) (m : ℕ) : RowCap θ q (d*m) (P m U) := by
  induction m with
  | zero => simpa [P] using (nat (K := K) θ q 0 p 1)
  | succ m ih =>
    rw [P, Finset.prod_range_succ, ← P, Nat.mul_succ]
    exact ih.mul (hu.sub (nat θ q d p m))

theorem rows (hM : A+B=M) (p c l : ℕ) [Fact p.Prime] [CharP K p]
    (hx : θ x ≤ d) (hy : θ y ≤ d) (hz : θ z ≤ q) (hw : θ w ≤ q) :
    RowCap θ q (d*(M+3*l)) (bigP (K := K) p M l) ∧
    RowCap θ q (d*(M+3*l)) (bigQ (K := K) p A B c l) := by
  have hr : RowCap θ q d (rowX (K := K) p) :=
    ⟨(Cap.var_bound θ x).mono hx, (Cap.var_bound θ z).mono (by omega)⟩
  have hs : RowCap θ q d (rowY (K := K) p) :=
    ⟨(Cap.var_bound θ y).mono hy, (Cap.var_bound θ w).mono (by omega)⟩
  refine ⟨(hr.add (nat θ q d p (3*l))).falling _, ?_⟩
  have h₁ := ((hs.sub (nat θ q d p c)).add (nat θ q d p l)).falling (A+l)
  have h₂ := ((hs.sub hr).add (nat θ q d p l)).falling (B+2*l)
  rw [show d*(M+3*l) = d*(A+l)+d*(B+2*l) by rw [← Nat.mul_add]; congr 1; omega]
  exact h₁.mul h₂

end RowCap

private theorem column_cap [Fact p.Prime] [CharP K p] (hM : A+B=M) (c : ℕ)
    (s : Label p (M+3*l)) (v : K) (θ : Point ℕ) (d q : ℕ)
    (hx : θ x ≤ d) (hy : θ y ≤ d) (hz : θ z ≤ q) (hw : θ w ≤ q) :
    Cap θ (d*(M+3*l)*(s.a+s.b+2*p*s.k)+q*s.k+
      θ x*s.i+θ y*s.j+θ z*s.u+θ w*s.v)
      ((bigP p M l).lo ^ s.a * tail (bigP p M l) (bigQ p A B c l) s v) := by
  obtain ⟨hL,hN⟩ := RowCap.rows (K := K) hM p c l hx hy hz hw
  have ht := ((((((Cap.const θ v).times ((hL.delta hN).power s.k)).times
    (hN.lo.power s.b)).times ((Cap.var_bound θ x).power s.i)).times
    ((Cap.var_bound θ y).power s.j)).times ((Cap.var_bound θ z).power s.u)).times
    ((Cap.var_bound θ w).power s.v)
  exact ((hL.lo.power s.a).times ht).mono (by apply le_of_eq; ring)

theorem assemble_box [Fact p.Prime] [CharP K p] (hM : A+B=M)
    (a : Vectors p (M+3*l) → K) :
    InBox (601*p*(M+3*l)) 3200 (assemble (M+3*l) (bigP p M l) (bigQ p A B c l) a) := by
  intro e he
  rw [assemble_apply] at he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (support_sum he)
  let s := label i
  have hbase := column_cap hM c s (a i) (point 1 1 0 0) 1 0 le_rfl le_rfl le_rfl le_rfl e hi
  have hu := column_cap hM c s (a i) (point 0 0 1 0) 0 1 le_rfl le_rfl le_rfl (by decide) e hi
  have hv := column_cap hM c s (a i) (point 0 0 0 1) 0 1 le_rfl le_rfl (by decide) le_rfl e hi
  simp only [point,cost,zero_mul,one_mul,zero_add,add_zero] at hbase hu hv
  obtain ⟨_,_,hmax,hz,hw⟩ := s.limits
  refine ⟨?_,hu.trans_lt hz,hv.trans_lt hw⟩
  have hm := Nat.mul_le_mul_left (M+3*l) hmax.le
  have hp := Nat.mul_le_mul_right (M+3*l) (Fact.out : p.Prime).two_le
  have hsum : 601*p*(M+3*l) = (M+3*l)*(600*p)+p*(M+3*l) := by ring
  have := s.hi
  have := s.hj
  omega

end Singmaster.Collapse
