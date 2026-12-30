module

public import Pascal.Elimination.Cramer
public import Pascal.Elimination.Project

/-!
# Degree estimates for the determinant and its multipliers
-/

@[expose] public section

noncomputable section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] {p m n d A B r : ℕ} {f g : Poly K}

namespace Control

theorem extend (d : ℕ) (h : Control p m n 0 A f) :
    Control p m n d A f :=
  ⟨h.first.mono (Nat.zero_le _),h.second.mono (Nat.zero_le _),h.rows⟩

theorem one : Control p m n 0 A (1 : Poly K) := by
  simpa using (Control.constant (p := p) (m := m) (n := n) (A := A) (1 : K))

theorem product {I : Type*} {S : Finset I} {F : I → Poly K}
    (h : ∀ i ∈ S, Control p m n 0 A (F i)) :
    Control p m n 0 (A*S.card) (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.mul_succ, Finset.prod_insert hi, mul_comm (F i)]
    exact (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).times
      (h i (Finset.mem_insert_self _ _))

theorem int_mul (a : ℤ) (h : Control p m n 0 A f) :
    Control p m n 0 A ((a : Poly K) * f) := by
  simpa only [map_intCast, Nat.zero_add] using
    (Control.constant (A := 0) (a : K)).times h

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {M : Matrix Q Q (Poly K)}

theorem determinant (h : ∀ i j, Control p m n 0 A (M i j)) :
    Control p m n 0 (A*Fintype.card Q) M.det := by
  rw [Matrix.det_apply']
  apply Control.adds
  intro σ _
  apply int_mul
  simpa only [Finset.card_univ] using product
    (S := Finset.univ) (F := fun i => M (σ i) i) (fun i _ => h (σ i) i)

theorem cramer {b : Q → Poly K} (h : ∀ i j, Control p m n 0 A (M i j))
    (hb : ∀ i, Control p m n 0 A (b i)) (j) :
    Control p m n 0 (A*Fintype.card Q) (M.cramer b j) := by
  rw [Matrix.cramer_apply]
  apply determinant
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact hb i
  exact h i k

end Control

variable [IsDomain K] [Fact p.Prime] [CharP K p]

/-- Any positive-slot-free linear combination can be replaced by one whose
multipliers and value cost at most the size of the coefficient array times A. -/
theorem compress (hd : d < p) (h : Control p m n d A f)
    (hne : g ≠ 0) (hg : Control p m n 0 B g) (hc : Combination p m n B r f g) :
    ∃ v, v ≠ 0 ∧ Control p m n 0 (A*((d+1)*(d+1))) v ∧
      Combination p m n (A*((d+1)*(d+1))) r f v := by
  obtain ⟨S,R,horder,hR,he⟩ := hc.exists_sum
  let F (i : Exponent) := invariantCoeff p i f
  let b := profile d (1 : Poly K)
  have hb : ∀ i, Control p m n 0 A (b i) :=
    fun i => (Control.one.extend d).profile_cap i
  have hrel : g • b = ∑ i ∈ S, R i • profile d (F i) := by
    change g • profile d (1 : Poly K) = _
    rw [← hg.profile_self d, he, profile_sum]
    exact Finset.sum_congr rfl fun i _ => (hR i).profile_mul d (F i)
  obtain ⟨M,hM,hm,hs⟩ :=
    clear_columns (small := Control p m n 0 A) (v := fun i => profile d (F i))
      Control.zero Control.one (fun i _ j => (h.invariant i).profile_cap j) hne hrel
  let T := A * Fintype.card (Axis d)
  have hdet : Control p m n 0 T M.det := Control.determinant hm
  have columns (j : Axis d) : ∃ w : Poly K, Control p m n d (T+A) w ∧
      Combination p m n T r f w ∧
      profile d w = (M.cramer b j) • (fun i => M i j) := by
    by_cases hu : M.cramer b j = 0
    · exact ⟨0,Control.zero,Combination.zero,by rw [hu,zero_smul,profile_zero]⟩
    obtain ⟨i,hi,hcol⟩ := hs j hu
    have hcr : Control p m n 0 T (M.cramer b j) := Control.cramer hm hb j
    refine ⟨M.cramer b j * F i,?_,Combination.term (horder i hi) hcr,?_⟩
    · simpa only [Nat.zero_add] using hcr.times (h.invariant i)
    rw [hcr.profile_mul d, funext hcol]
  choose w hw hcomb hprofile using columns
  have hsum : Control p m n d (T+A) (∑ j, w j) := Control.adds (fun j _ => hw j)
  have hprof : profile d (∑ j, w j) = profile d M.det := by
    rw [hdet.profile_self d, profile_sum]
    change _ = M.det • b
    rw [← Matrix.mulVec_cramer]
    funext i
    rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hprofile, Pi.smul_apply, smul_eq_mul, mul_comm]
  have heq := hsum.profile_unique ((hdet.mono (Nat.le_add_right T A)).extend d) hd hprof
  have hcap : T = A*((d+1)*(d+1)) := by simp [T,Axis]
  rw [← hcap]
  exact ⟨M.det,hM,hdet, heq ▸ Combination.sum (fun j _ => hcomb j)⟩

end Singmaster.Contact.Elimination

end
