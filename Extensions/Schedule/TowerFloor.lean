module

public import Schedule.TowerProducts

/-!
# Domination of the integer thresholds by one exponential
-/

@[expose] public section

namespace Singmaster.Numerals.Tower

open Setup Products Prices Effective

variable {x y i p : ℕ} [Fact (1000000000 ≤ y)] {s : Setup}

def H (y n : ℕ) := n ≤ 2^(y^200)

theorem L.finalBound (h : L y p i) (hi : i ≤ 200) : H y p :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (h.up 200 hi))

theorem L.threshold (h : L y p 2) : L y (expThreshold p) 5 :=
  (lit y 5 (by decide)).prod (h.power 2)

omit [Fact (1000000000 ≤ y)] in
theorem H.join {a b : ℕ} (ha : H y a) (hb : H y b) : H y (max a b) := max_le ha hb

structure Sized (y : ℕ) (s : Setup) : Prop where
  C : L y s.C 1
  D : L y s.D 1
  e : L y s.e 1
  P : L y (4^s.a) 1
  blocks : L y (4^s.count) 1
  r : L y s.size 5
  cost : L y s.scale 1
  words : L y s.words 1
  inner : L y (4^s.make.inner) 1
  bank : L y (4^max (s.baseJ+s.gap+3+s.make.v+2*s.make.R)
      (Prices.aperture (s.baseJ+s.gap) + 2*s.make.packetIndex)) 1

theorem Initial.sized [Fact (1000000000 ≤ x)] (h : Initial x s) :
    Sized (2^(x^90000)) s := by
  refine ⟨h.C.liftAt _ (by decide), h.D.liftAt _ (by decide), h.e.liftAt _ (by decide),
    h.P.liftAt _ (by decide), h.blocks.liftAt _ (by decide), h.size _ (by decide),
    h.scale.liftAt _ (by decide), h.letters.expAt _ (by decide),
    h.inner.fourAt _ (by decide), h.bankIndex.fourAt _ (by decide)⟩

namespace Sized

variable (q : Sized y s)
include q

theorem ratio : L y s.make.ratio 50 := row q.r q.e q.blocks q.C q.D q.P

theorem helper : L y s.make.helper 5 := by
  have hh := ((lit y 100 (by decide)).prod q.words).prod
    ((q.D.plus q.C).plus (lit y 12 (by decide)))
  exact hh.join q.inner

theorem helperCap : L y (5 * (2 * helperExponent 12 s.make.e s.make.helper)^2) 30 := by
  have hr := (((lit y 2 (by decide)).prod (lit y 12 (by decide))).plus
    (lit y 2 (by decide))).prod (((lit y 4 (by decide)).prod q.e).prod q.helper)
  exact ((lit y 5 (by decide)).prod (((lit y 2 (by decide)).prod hr).power 2)).up _ (by decide)

theorem expense : L y s.make.expenseFloor 50 := by
  have hc := (lit y 4 (by decide)).prod q.blocks
  have hr := ((lit y 2 (by decide)).prod (hc.prod (lit y 18 (by decide)))).plus (lit y 4 (by decide))
  have hf := (lit y 9 (by decide)).prod
    ((q.words.prod (hr.plus (lit y 1 (by decide)))).plus
      ((lit y 3 (by decide)).prod (q.words.power 2)))
  have h₁ := (lit y 160 (by decide)).prod hf
  have h₂ := ((lit y 16 (by decide)).prod (((lit y 2 (by decide)).prod
    ((q.D.plus q.C).plus (lit y 2 (by decide)))).plus (lit y 2 (by decide)))).plus
      (lit y 1 (by decide))
  exact ((lit y 24 (by decide)).join (h₁.join h₂)).up _ (by decide)

theorem bankCeiling : L y (s.make.bankThreshold s.baseJ s.gap) 2 :=
  ((lit y 32 (by decide)).prod q.cost).join q.bank

theorem height : L y (heightFloor s.make) 200 := by
  have hp : L y (4^(s.make.n+s.make.j+1)) 3 := by
    rw [Nat.pow_succ, Nat.pow_add]
    exact (q.blocks.prod q.P).prod (lit y 4 (by decide))
  have hm := (lit y 400 (by decide)).prod (q.words.plus (lit y 1 (by decide)))
  have h₁ := (((lit y 84 (by decide)).up 2 (by decide))).threshold
  have h₂ := ((lit y 12 (by decide)).prod q.inner).threshold
  exact ((lit y 24 (by decide)).join
    (hp.join (q.inner.join (q.ratio.join (h₁.join (h₂.join hm)))))).up _ (by decide)

theorem cutoff (hA : L y Contact.Elimination.contactBudget 1) : H y s.cutoff := by
  have h₁ := (lit y 2500 (by decide)).prod hA
  have h₂ := (lit y 2 (by decide)).prod q.r
  exact ((lit y 1000 (by decide)).finalBound (by decide)).join
    ((h₁.finalBound (by decide)).join
      ((h₂.finalBound (by decide)).join
        ((q.helperCap.finalBound (by decide)).join
          ((q.height.finalBound (by decide)).join ((q.bankCeiling.finalBound (by decide)).join
            (q.expense.finalBound (by decide)))))))

end Sized

theorem cutoff [Fact (1000000000 ≤ x)] (hA : L x Contact.Elimination.contactBudget 1025) :
    H (2^(x^90000)) (arithmetic firstD firstU).cutoff := by
  have : Fact (1000000000 ≤ 2^(x^90000)) := large x 90000 (by decide)
  exact (initial hA).sized.cutoff (hA.liftAt _ (by decide))

end Singmaster.Numerals.Tower
