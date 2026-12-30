module

public import Pascal.Elimination.Base

/-!
# Coefficients in the two positive slots
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n d A : ℕ} {f g : Poly K}

def strip : Poly K →+* Poly K := eval₂Hom C (point (X x) (X y) 0 0)

theorem Control.adds {I : Type*} {S : Finset I} {u : I → Poly K}
    (h : ∀ i ∈ S, Control p m n d A (u i)) : Control p m n d A (∑ i ∈ S, u i) :=
  ⟨Cap.sum (fun i hi => (h i hi).first),Cap.sum (fun i hi => (h i hi).second),
    Cap.sum (fun i hi => (h i hi).rows)⟩

theorem Control.zero : Control p m n d A (0 : Poly K) := by
  constructor <;> intro i hi <;> simp at hi

theorem Control.kill (h : Control p m n 0 A f) :
    pderiv z f = 0 ∧ pderiv w f = 0 :=
  ⟨iter_zero_of_cap (d := 1) z (fun _ hi => Nat.lt_succ_of_le (h.supports hi).1),
    iter_zero_of_cap (d := 1) w (fun _ hi => Nat.lt_succ_of_le (h.supports hi).2)⟩

private theorem mono_fix {i : Exponent} (a : K) (hz : i z = 0) (hw : i w = 0) :
    strip (monomial i a) = monomial i a := by
  rw [strip, monomial_eval, monomial_eq, Finsupp.prod_fintype _ _ (by simp), slot_univ]
  simp [hz,hw,point]

theorem Control.strip_self (h : Control p m n 0 A f) : strip f = f := by
  rw [← support_sum_monomial_coeff f, map_sum]
  exact Finset.sum_congr rfl fun i hi => mono_fix _
    (Nat.eq_zero_of_le_zero (h.supports hi).1) (Nat.eq_zero_of_le_zero (h.supports hi).2)

theorem Control.strip_cap (h : Control p m n d A f) : Control p m n 0 A (strip f) := by
  rw [← support_sum_monomial_coeff f, map_sum]
  apply Control.adds
  intro i hi
  by_cases hz : i z = 0
  · by_cases hw : i w = 0
    · rw [mono_fix _ hz hw]
      constructor <;> intro j hj <;>
        have he : j=i := Finset.mem_singleton.mp (support_monomial_subset (s := i) hj)
      · simp [he,cost,point,hz]
      · simp [he,cost,point,hw]
      · exact he.symm ▸ h.rows i hi
    rw [strip,monomial_eval]
    simp [point,zero_pow hw,Control.zero]
  rw [strip,monomial_eval]
  simp [point,zero_pow hz,Control.zero]

abbrev Axis (d : ℕ) := Fin (d+1) × Fin (d+1)

def profile (d : ℕ) (f : Poly K) (i : Axis d) := strip (part i.1.val i.2.val f)

theorem Control.profile_cap (h : Control p m n d A f) (i : Axis d) :
    Control p m n 0 A (profile d f i) := (h.top _ _).strip_cap

private theorem iter_add (a : Slot) (j : ℕ) (f g : Poly K) :
    (pderiv a)^[j] (f+g) = (pderiv a)^[j] f + (pderiv a)^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, map_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

theorem profile_add (d : ℕ) (f g : Poly K) :
    profile d (f+g) = profile d f + profile d g := by
  funext i
  simp only [profile,part,iter_add,map_add,Pi.add_apply]

theorem profile_zero (d : ℕ) : profile d (0 : Poly K) = 0 := by
  funext i
  simp [profile,part_zero]

theorem profile_sum (d : ℕ) {I : Type*} (S : Finset I) (u : I → Poly K) :
    profile d (∑ i ∈ S, u i) = ∑ i ∈ S, profile d (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [profile_zero]
  | insert i S hi ih => rw [Finset.sum_insert hi,profile_add,ih,Finset.sum_insert hi]

private theorem iter_mul (a : Slot) (j : ℕ) (ha : pderiv a f = 0) (g : Poly K) :
    (pderiv a)^[j] (f*g) = f * (pderiv a)^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, pderiv_mul, ha, zero_mul, zero_add,
      Function.iterate_succ_apply']

theorem Control.profile_mul (d : ℕ) (h : Control p m n 0 A f) (g : Poly K) :
    profile d (f*g) = f • profile d g := by
  funext i
  simp only [profile,part,iter_mul _ _ h.kill.2,iter_mul _ _ h.kill.1,
    map_mul,h.strip_self,Pi.smul_apply,smul_eq_mul]

theorem Control.profile_self (d : ℕ) (h : Control p m n 0 A f) :
    profile d f = f • profile d (1 : Poly K) := by
  simpa only [mul_one] using h.profile_mul d (1 : Poly K)

private theorem last_index {a : Slot} {k : ℕ} (hf : f ≠ 0) (hd : (pderiv a)^[k] f = 0) :
    ∃ i < k, (pderiv a)^[i] f ≠ 0 ∧ pderiv a ((pderiv a)^[i] f) = 0 := by
  induction k with
  | zero => exact (hf hd).elim
  | succ k ih =>
    by_cases hh : (pderiv a)^[k] f = 0
    · obtain ⟨i,hi,hu⟩ := ih hh
      exact ⟨i,by omega,hu⟩
    exact ⟨k,Nat.lt_succ_self _,hh,by rwa [Function.iterate_succ_apply'] at hd⟩

variable [IsDomain K] [CharP K p]

theorem Control.profile_ne (h : Control p m n d A f) (hd : d < p) (hf : f ≠ 0) :
    profile d f ≠ 0 := by
  obtain ⟨j,hj,hj',hw⟩ := last_index hf (iter_zero_of_cap (d := d+1) w
    (fun i hi => Nat.lt_succ_of_le (h.supports hi).2))
  have hy : Control p m n d A ((pderiv w)^[j] f) := h.top 0 j
  obtain ⟨i,hi,hi',hz⟩ := last_index hj' (iter_zero_of_cap (d := d+1) z
    (fun a ha => Nat.lt_succ_of_le (hy.supports ha).1))
  have h' : pderiv w (part i j f) = 0 := by
    rw [part, ((commute_pderiv w z).iterate_right i).eq, hw,
      Function.iterate_fixed (map_zero (pderiv z))]
  have he := ((h.top i j).pure hd hz h').strip_self
  intro hn
  exact hi' (he.symm.trans (congrFun hn (⟨i,hi⟩,⟨j,hj⟩)))

theorem Control.profile_unique (h : Control p m n d A f) (h' : Control p m n d A g)
    (hd : d < p) (he : profile d f = profile d g) : f=g := by
  by_contra hn
  apply (h.minus h').profile_ne hd (sub_ne_zero.mpr hn)
  apply add_right_cancel (b := profile d g)
  rw [← profile_add, sub_add_cancel, zero_add, he]

end Singmaster.Contact.Elimination

end
