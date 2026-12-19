import equational_theories.Counting
import equational_theories.MagmaLaw
import Mathlib.SetTheory.Cardinal.Finite

open FreeMagma

namespace Law.MagmaLaw

/-- The total order of a law counts binary operations on both sides. -/
def totalOrder {α : Type*} (law : MagmaLaw α) : ℕ := law.lhs.order + law.rhs.order

/-- Laws of total order `n`, before taking any quotient. -/
abbrev OfOrder (α : Type*) (n : ℕ) := {law : MagmaLaw α // totalOrder law = n}

/-- Replacing the equality sign with a binary operation joins the two sides of a law. -/
def joinSidesEquiv {α : Type*} (n : ℕ) :
    Equiv (OfOrder α n) {word : FreeMagma α // word.order = n + 1} where
  toFun law := ⟨law.val.lhs ⋆ law.val.rhs, congrArg (· + 1) law.property⟩
  invFun
    | ⟨.Leaf _, h⟩ => by simp at h
    | ⟨.Fork left right, h⟩ => ⟨⟨left, right⟩, Nat.succ.inj h⟩
  left_inv _ := rfl
  right_inv
    | ⟨.Leaf _, h⟩ => by simp at h
    | ⟨.Fork _ _, _⟩ => rfl

private def wordsEquiv (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Equiv {word : FreeMagma α // word.order = n} ↥(elementsOfNumNodesEq α n) :=
  Equiv.subtypeEquivRight (fun _ ↦ (mem_elementsOfNumNodesEq α).symm)

private theorem card_words (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    Nat.card {word : FreeMagma α // word.order = n} =
      catalan n * Fintype.card α ^ (n + 1) := by
  rw [Nat.card_congr (wordsEquiv α n), Nat.card_eq_fintype_card, Fintype.card_coe,
    elementsOfNumNodesEq_card_eq_catalan_mul_pow]

/-- There are finitely many unlabeled shapes of each total order. -/
theorem finite_shapes (n : ℕ) : Finite (OfOrder Unit n) :=
  Finite.of_equiv _ (((joinSidesEquiv n).trans (wordsEquiv Unit (n + 1))).symm)

/-- Unlabeled shapes of laws of total order `n` are counted by `catalan (n + 1)`. -/
theorem card_shapes (n : ℕ) : Nat.card (OfOrder Unit n) = catalan (n + 1) := by
  rw [Nat.card_congr (joinSidesEquiv n), card_words]
  simp

/-- Exchange the two sides of a law of fixed total order. -/
def symmOfOrder {α : Type*} {n : ℕ} (law : OfOrder α n) : OfOrder α n :=
  ⟨law.val.symm, by simpa only [totalOrder, MagmaLaw.symm, Nat.add_comm] using law.property⟩

@[simp] theorem symmOfOrder_symmOfOrder {α : Type*} {n : ℕ} (law : OfOrder α n) :
    symmOfOrder (symmOfOrder law) = law := Subtype.ext (MagmaLaw.symm_symm _)

private lemma rhs_eq_lhs_of_fixed {n : ℕ} {law : OfOrder Unit n} (fixed : symmOfOrder law = law) :
    law.val.rhs = law.val.lhs := congrArg (fun law : OfOrder Unit n ↦ law.val.lhs) fixed

private def fixedShapeEvenEquiv (k : ℕ) :
    Equiv {law : OfOrder Unit (2 * k) // symmOfOrder law = law}
      {word : FreeMagma Unit // word.order = k} where
  toFun law := ⟨law.val.val.lhs, by
    have ho := law.val.property
    rw [totalOrder, rhs_eq_lhs_of_fixed law.property] at ho
    omega⟩
  invFun word := ⟨⟨⟨word.val, word.val⟩, by
    simp only [totalOrder, word.property]
    omega⟩, Subtype.ext rfl⟩
  left_inv law := by
    apply Subtype.ext
    apply Subtype.ext
    exact MagmaLaw.ext rfl (rhs_eq_lhs_of_fixed law.property).symm
  right_inv _ := rfl

/-- A shape fixed by exchanging the two sides is a pair of equal words. -/
theorem card_fixed_shapes_even (k : ℕ) :
    Nat.card {law : OfOrder Unit (2 * k) // symmOfOrder law = law} = catalan k := by
  rw [Nat.card_congr (fixedShapeEvenEquiv k), card_words]
  simp

/-- No shape of odd total order is fixed by exchanging the two sides. -/
theorem card_fixed_shapes_odd (k : ℕ) :
    Nat.card {law : OfOrder Unit (2 * k + 1) // symmOfOrder law = law} = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun law ↦ ?_⟩
  have ho := law.val.property
  rw [totalOrder, rhs_eq_lhs_of_fixed law.property] at ho
  omega

private def eraseTree {α : Type*} (t : FreeMagma α) : FreeMagma Unit :=
  fmapHom (fun _ => ()) t

private theorem order_eq_forks {α : Type*} (t : FreeMagma α) : t.order = t.forks := by
  induction t with
  | Leaf => rfl
  | Fork l r hl hr => simp only [order, forks, hl, hr, Nat.succ_eq_add_one]

private theorem leafCount {α : Type*} (t : FreeMagma α) :
    t.toList.length = t.order + 1 := by
  rw [toList_length, length_eq_succ_forks, order_eq_forks]

private theorem erase_order {α : Type*} (t : FreeMagma α) :
    (eraseTree t).order = t.order := by
  simp only [order_eq_forks, eraseTree, map_forks]

private theorem split_unique {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (k : a.length = c.length) : a = c ∧ b = d := by
  constructor
  · have e := congrArg (List.take a.length) h
    simpa [k] using e
  · have e := congrArg (List.drop a.length) h
    simpa [k] using e

private theorem tree_unique {α : Type*} (t u : FreeMagma α)
    (hs : eraseTree t = eraseTree u) (hl : t.toList = u.toList) : t = u := by
  induction t generalizing u with
  | Leaf a => cases u <;> first | simpa [toList] using hl | contradiction
  | Fork l r il ir =>
    cases u with
    | Leaf => contradiction
    | Fork p q =>
      change FreeMagma.Fork (eraseTree l) (eraseTree r) = .Fork (eraseTree p) (eraseTree q) at hs
      obtain ⟨hp, hq⟩ := FreeMagma.Fork.inj hs
      have ho := congrArg FreeMagma.order hp
      simp only [erase_order] at ho
      obtain ⟨ha, hb⟩ := split_unique hl (by simp only [leafCount, ho])
      rw [il _ hp ha, ir _ hq hb]

private theorem fill_tree {α : Type*} (s : FreeMagma Unit) (xs : List α)
    (h : xs.length = s.order + 1) : ∃ t, eraseTree t = s ∧ t.toList = xs := by
  induction s generalizing xs with
  | Leaf a =>
    cases a
    cases xs with
    | nil => simp [order] at h
    | cons x xs =>
      have hx : xs = [] := by apply List.length_eq_zero_iff.mp; simpa [order] using h
      subst xs
      exact ⟨.Leaf x, rfl, rfl⟩
  | Fork l r il ir =>
    simp only [order] at h
    obtain ⟨p, hp, ha⟩ := il (xs.take (l.order + 1)) (by simp; omega)
    obtain ⟨q, hq, hb⟩ := ir (xs.drop (l.order + 1)) (by simp; omega)
    refine ⟨.Fork p q, congrArg₂ FreeMagma.Fork hp hq, ?_⟩
    simp only [FreeMagma.toList, ha, hb, List.take_append_drop]

/-- Leaf labels in reading order on the left and reverse reading order on the right. -/
def orderedLabels {α : Type*} (E : MagmaLaw α) : List α :=
  E.lhs.toList ++ E.rhs.toList.reverse

@[simp] theorem orderedLabels_symm {α : Type*} (E : MagmaLaw α) :
    E.symm.orderedLabels = E.orderedLabels.reverse := by simp [orderedLabels, symm]

@[simp] theorem orderedLabels_map {α β : Type*} (f : α → β) (E : MagmaLaw α) :
    (E.map f).orderedLabels = E.orderedLabels.map f := by
  simp [orderedLabels, MagmaLaw.map, List.map_reverse]

private theorem labels_length {α : Type*} (E : MagmaLaw α) :
    E.orderedLabels.length = E.totalOrder + 2 := by
  simp [orderedLabels, totalOrder, leafCount]; omega

/-- Erase each label, retaining the ordered pair of tree shapes. -/
def shape {α : Type*} {n : Nat} (E : OfOrder α n) : OfOrder Unit n :=
  ⟨E.val.map (fun _ => ()), by
    change (eraseTree E.val.lhs).order + (eraseTree E.val.rhs).order = n
    simpa only [erase_order, totalOrder] using E.property⟩

/-- Read the label at a position of a law of total order `n`. -/
def labelAt {α : Type*} {n : Nat} (E : OfOrder α n) (i : Fin (n + 2)) : α :=
  E.val.orderedLabels[i.val]'(by rw [labels_length, E.property]; exact i.isLt)

private theorem encode_bijective {α : Type*} (n : Nat) : Function.Bijective
    (fun E : OfOrder α n => (shape E, labelAt E)) := by
  constructor
  · intro E F h
    have hs := congrArg (fun p : OfOrder Unit n × (Fin (n + 2) → α) => p.1.val) h
    have hp : eraseTree E.val.lhs = eraseTree F.val.lhs := congrArg MagmaLaw.lhs hs
    have hq : eraseTree E.val.rhs = eraseTree F.val.rhs := congrArg MagmaLaw.rhs hs
    have hl : E.val.orderedLabels = F.val.orderedLabels := by
      apply List.ext_getElem
      · simp only [labels_length, E.property, F.property]
      · intro i hi _
        rw [labels_length, E.property] at hi
        exact congrArg (fun p : OfOrder Unit n × (Fin (n + 2) → α) => p.2 ⟨i, hi⟩) h
    have ho := congrArg FreeMagma.order hp
    simp only [erase_order] at ho
    obtain ⟨ha, hb⟩ := split_unique hl (by simp only [leafCount, ho])
    exact Subtype.ext (MagmaLaw.ext (tree_unique _ _ hp ha)
      (tree_unique _ _ hq (by simpa using congrArg List.reverse hb)))
  · rintro ⟨s, f⟩
    let xs := List.ofFn f
    let k := s.val.lhs.order + 1
    have hn := s.property
    change s.val.lhs.order + s.val.rhs.order = n at hn
    obtain ⟨l, hl, ha⟩ := fill_tree s.val.lhs (xs.take k) (by simp [xs, k]; omega)
    obtain ⟨r, hr, hb⟩ := fill_tree s.val.rhs (xs.drop k).reverse (by simp [xs, k]; omega)
    let E : OfOrder α n := ⟨⟨l, r⟩, by
      change l.order + r.order = n
      rw [← erase_order l, ← erase_order r, hl, hr, hn]⟩
    refine ⟨E, Prod.ext (Subtype.ext (MagmaLaw.ext hl hr)) ?_⟩
    have he : E.val.orderedLabels = xs := by
      change l.toList ++ r.toList.reverse = xs
      simp [ha, hb]
    funext i
    simp only [labelAt, he, xs, List.getElem_ofFn]

/-- Separate the two unlabelled sides from their `n + 2` labels. -/
noncomputable def shapeLabelsEquiv (α : Type*) (n : Nat) :
    Equiv (OfOrder α n) (OfOrder Unit n × (Fin (n + 2) → α)) :=
  Equiv.ofBijective _ (encode_bijective n)

/-- Relabel a law while preserving its total order. -/
def mapOfOrder {α β : Type*} {n : Nat} (f : α → β) (E : OfOrder α n) : OfOrder β n :=
  ⟨E.val.map f, by
    change (fmapHom f E.val.lhs).order + (fmapHom f E.val.rhs).order = n
    simpa only [order_eq_forks, map_forks, totalOrder] using E.property⟩

@[simp] theorem shapeLabelsEquiv_map {α β : Type*} {n : Nat}
    (f : α → β) (E : OfOrder α n) :
    shapeLabelsEquiv β n (mapOfOrder f E) = (shape E, f ∘ labelAt E) := by
  change (shape (mapOfOrder f E), labelAt (mapOfOrder f E)) = _
  apply Prod.ext
  · apply Subtype.ext
    change (E.val.map f).map (fun _ => ()) = E.val.map (fun _ => ())
    exact map_comp f (fun _ => ()) E.val
  · funext i
    simp [labelAt, mapOfOrder]

@[simp] theorem shapeLabelsEquiv_symm {α : Type*} {n : Nat} (E : OfOrder α n) :
    shapeLabelsEquiv α n (symmOfOrder E) = (symmOfOrder (shape E), labelAt E ∘ Fin.rev) := by
  change (shape (symmOfOrder E), labelAt (symmOfOrder E)) = _
  apply Prod.ext
  · exact Subtype.ext (map_symm (fun _ => ()) E.val)
  · funext i
    simp only [labelAt, symmOfOrder, orderedLabels_symm, List.getElem_reverse,
      Function.comp_apply, Fin.val_rev, labels_length, E.property, Nat.sub_sub, Nat.add_comm 1]

end Law.MagmaLaw
